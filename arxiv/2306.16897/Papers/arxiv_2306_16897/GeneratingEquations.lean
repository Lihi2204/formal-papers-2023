module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, "On the exact survival
   probability by setting discrete random variables in E. Sparre Andersen's model",
   arXiv:2306.16897, https://arxiv.org/abs/2306.16897, DOI:
   https://doi.org/10.3934/puqr.2023020. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2306_16897.Roots
public import Papers.arxiv_2306_16897.WalkMax

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2306_16897.DeterminantSystem
import Papers.arxiv_2306_16897.SurvivalRecurrence
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Independence.InfinitePi

/-!
# Generating-Function Identities, Survival PGF, and Multiple-Root Equations

Probability-generating function `walkMaxPgf` of the all-time walk maximum, ultimate-survival
generating function `survGenFun`, the main generating-function and net-profit identities, the
homogeneous discrete-time risk specialization, and the simple- and multiple-root linear relations
for the initial walk-maximum masses, proved under standard Lean axioms.

## Source correspondence (`sn-article.tex`)

- Lines 184, 220–234, 735 (`\eqref{eq:gen_eq}`): `walkMaxPgf`, `survGenFun`,
  `walkMaxPgf_eq_tsum_lindley`, `survGenFun_eq_walkMaxPgf_div`,
  `intSurvProb_succ_eq_tendsto_iteratedDeriv_survGenFun`, `tendsto_deriv_stepGenFun_nhdsLT_one`.
- Theorem 1 (`\ref{thm:main_thm}`, `\eqref{eq:1}`, `\eqref{eq:2}`, `\eqref{eq:gen}`,
  lines 277–286 and 576–596): `thm_main_eq1_cleared`, `thm_main_eq1`, `mul_one_sub_survNum_eq`,
  `thm_main_eq2`, `thm_main_eq_gen_cleared`, `thm_main_eq_gen`, `thm_main_thm`.
- Homogeneous risk model (`m = c = 1`, lines 290–294): `homogeneous_prob_zero_pos`,
  `homogeneous_walkMaxPmf_zero_eq`, `homogeneous_intSurvProb_one_eq`, `homogeneous_intSurvProb_rec`.
- Corollary 2 (`\ref{cor:1}`, `\eqref{eq:1_root}`, `\eqref{eq:2_root}`, lines 300–314 and
  600–620): `cor_one_root`, `cor_one_iteratedDeriv_root`, `cor_one_poly_iterate_derivative_root`,
  plus `cor_one_double_index_counterexample` witnessing that the printed `s^{j+j}` exponent on
  line 311 (instead of `s^{j+i}`) evaluates to `2 / 27 ≠ 0` at `s = -1 / 3` (`n = 0 < 2 = r`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16897

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped ENNReal MeasureTheory

section GeneratingDefs

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  ext z; rw [mem_eball_zero_iff, mem_ball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]

private lemma hasFPowerSeriesOnBall_of_bdd {a : ℕ → ℝ} {C : ℝ} (h0 : ∀ i, 0 ≤ a i)
    (hC : ∀ i, a i ≤ C) : HasFPowerSeriesOnBall (fun s : ℂ ↦ ∑' i : ℕ, (a i : ℂ) * s ^ i)
      (FormalMultilinearSeries.ofScalars ℂ fun i ↦ (a i : ℂ)) 0 1 := by
  let p := FormalMultilinearSeries.ofScalars ℂ fun i ↦ (a i : ℂ)
  have hrad : (1 : ℝ≥0∞) ≤ p.radius := by
    simpa using p.le_radius_of_bound C (r := 1) fun i ↦ by
      simp only [p, FormalMultilinearSeries.ofScalars_norm, Complex.norm_real,
        Real.norm_of_nonneg (h0 i), NNReal.coe_one, one_pow, mul_one]; exact hC i
  refine ⟨hrad, zero_lt_one, fun {z} hz ↦ ?_⟩
  rw [mem_eball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one] at hz
  have hz_sum : Summable fun i : ℕ ↦ (a i : ℂ) * z ^ i :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left C)
      fun i ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (h0 i), norm_pow]
                 exact mul_le_mul_of_nonneg_right (hC i) (pow_nonneg (norm_nonneg z) i)
  simpa [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hz_sum.hasSum

/-- Complex probability-generating function of the nonnegative all-time walk maximum. -/
def walkMaxPgf (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (s : ℂ) : ℂ :=
  ∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) * s ^ i

/-- Definitional expansion of `walkMaxPgf`. -/
theorem walkMaxPgf_def (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (s : ℂ) :
    walkMaxPgf P X Y s = ∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) * s ^ i := by rfl

/-- At `s = 0`, `walkMaxPgf P X Y 0` equals the zero-atom mass `walkMaxPmf P X Y 0`. -/
@[simp, grind =]
theorem walkMaxPgf_zero (P : Measure Ω) (X Y : ℕ → Ω → ℕ) :
    walkMaxPgf P X Y 0 = (walkMaxPmf P X Y 0 : ℂ) := by
  rw [walkMaxPgf_def, tsum_eq_single 0]; · simp
  intro i hi; simp [zero_pow hi]

/-- Under strict net profit, `walkMaxPgf P X Y 1 = 1`. -/
theorem walkMaxPgf_one {P : Measure Ω} {X Y : ℕ → Ω → ℕ} (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) : walkMaxPgf P X Y 1 = 1 := by
  rw [walkMaxPgf_def]; simp_rw [one_pow, mul_one, ← Complex.ofReal_tsum]
  rw [tsum_walkMaxPmf_eq_one hX hY hXY hidX hidY hintX hintY hnet, Complex.ofReal_one]

/-- Summability of the defining series of `walkMaxPgf` on the closed unit disk `‖s‖ ≤ 1`. -/
theorem summable_walkMaxPgf_term {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    Summable fun i : ℕ ↦ (walkMaxPmf P X Y i : ℂ) * s ^ i :=
  Summable.of_norm_bounded (summable_walkMaxPmf hX hY) fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walkMaxPmf_nonneg P X Y i), norm_pow]
    exact mul_le_of_le_one_right (walkMaxPmf_nonneg P X Y i) (pow_le_one₀ (norm_nonneg s) hs)

/-- Continuity of `walkMaxPgf P X Y` on `Metric.closedBall (0 : ℂ) 1`. -/
theorem continuousOn_walkMaxPgf_closedBall {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) :
    ContinuousOn (walkMaxPgf P X Y) (Metric.closedBall 0 1) :=
  continuousOn_tsum (fun _ ↦ by fun_prop) (summable_walkMaxPmf hX hY) fun i z hz ↦ by
    rw [mem_closedBall_zero_iff] at hz
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (walkMaxPmf_nonneg P X Y i), norm_pow]
    exact mul_le_of_le_one_right (walkMaxPmf_nonneg P X Y i) (pow_le_one₀ (norm_nonneg z) hz)

/-- Formal power-series representation of `walkMaxPgf P X Y` on the open unit ball. -/
theorem hasFPowerSeriesOnBall_walkMaxPgf (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) :
    HasFPowerSeriesOnBall (walkMaxPgf P X Y)
      (FormalMultilinearSeries.ofScalars ℂ fun i ↦ (walkMaxPmf P X Y i : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_of_bdd (walkMaxPmf_nonneg P X Y) fun i ↦ by
    rw [walkMaxPmf_def]; exact measureReal_mono (Set.subset_univ _) (measure_ne_top P _)

/-- Analyticity of `walkMaxPgf P X Y` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_walkMaxPgf_ball (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) :
    AnalyticOnNhd ℂ (walkMaxPgf P X Y) (Metric.ball 0 1) :=
  eball_zero_one_eq_ball ▸ (hasFPowerSeriesOnBall_walkMaxPgf P X Y).analyticOnNhd

private lemma natPgf_eq_integral {P : Measure Ω} [IsFiniteMeasure P] {W : Ω → ℕ}
    (hW : AEMeasurable W P) {s : ℂ} (hs : ‖s‖ ≤ 1) : natPgf P W s = ∫ ω, s ^ W ω ∂P := by
  have : IsFiniteMeasure (P.map W) := Measure.isFiniteMeasure_map P W
  have hm_pow : Measurable (fun k : ℕ ↦ s ^ k) := measurable_of_countable _
  have hint_map : Integrable (fun k : ℕ ↦ s ^ k) (P.map W) :=
    (integrable_const (1 : ℝ)).mono' hm_pow.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg s) hs))
  rw [← integral_map hW hm_pow.aestronglyMeasurable, MeasureTheory.integral_countable hint_map,
    natPgf_def]
  exact tsum_congr fun k ↦ by
    rw [Complex.real_smul, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hW (measurableSet_singleton k)]; rfl

/-- When `walkSupEnat X Y < ⊤` a.s., `walkMaxPgf` agrees with `natPgf` of `(walkSupEnat).toNat`. -/
theorem walkMaxPgf_eq_natPgf_toNat {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hfin : ∀ᵐ ω ∂P, walkSupEnat X Y ω < ⊤) (s : ℂ) :
    walkMaxPgf P X Y s = natPgf P (fun ω ↦ (walkSupEnat X Y ω).toNat) s := by
  rw [walkMaxPgf_def, natPgf_def]; refine tsum_congr fun i ↦ ?_
  congr 2; rw [walkMaxPmf_def]; refine measureReal_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [hfin] with ω hω
  cases hM : walkSupEnat X Y ω with | top => simp [hM] at hω | coe k => simp

/-- Integral representation of `walkMaxPgf P X Y s` on `‖s‖ ≤ 1` when `walkSupEnat X Y < ⊤` a.s. -/
theorem walkMaxPgf_eq_integral {P : Measure Ω} [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P)
    (hfin : ∀ᵐ ω ∂P, walkSupEnat X Y ω < ⊤) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    walkMaxPgf P X Y s = ∫ ω, s ^ (walkSupEnat X Y ω).toNat ∂P :=
  (walkMaxPgf_eq_natPgf_toNat hfin s).trans <| natPgf_eq_integral
    ((measurable_of_countable ENat.toNat).comp_aemeasurable (aemeasurable_walkSupEnat hX hY)) hs

/-- Lindley generating-function fixed-point equation on `‖s‖ ≤ 1` when `walkSupEnat X Y < ⊤` a.s. -/
theorem walkMaxPgf_eq_tsum_lindley {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hfin : ∀ᵐ ω ∂P, walkSupEnat X Y ω < ⊤) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    walkMaxPgf P X Y s = ∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) *
      ∫ ω, s ^ (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P := by
  have := hX.isProbabilityMeasure
  rw [walkMaxPgf_eq_integral (fun n ↦ (hidX n).aemeasurable_fst)
    (fun n ↦ (hidY n).aemeasurable_fst) hfin hs]
  exact integral_walkSupEnat_toNat_eq_tsum hX hY hXY hidX hidY hfin
    ⟨1, fun _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg s) hs)⟩

/-- Ultimate-time survival probability generating function. -/
def survGenFun (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (s : ℂ) : ℂ :=
  ∑' i : ℕ, (intSurvProb P X Y (i + 1) : ℂ) * s ^ i

/-- Definitional expansion of `survGenFun`. -/
theorem survGenFun_def (P : Measure Ω) (X Y : ℕ → Ω → ℕ) (s : ℂ) :
    survGenFun P X Y s = ∑' i : ℕ, (intSurvProb P X Y (i + 1) : ℂ) * s ^ i := by rfl

/-- At `s = 0`, `survGenFun P X Y 0` equals `(intSurvProb P X Y 1 : ℂ)`. -/
@[simp, grind =]
theorem survGenFun_zero (P : Measure Ω) (X Y : ℕ → Ω → ℕ) :
    survGenFun P X Y 0 = (intSurvProb P X Y 1 : ℂ) := by
  rw [survGenFun_def, tsum_eq_single 0]; · simp
  intro i hi; simp [zero_pow hi]

/-- Formal power-series representation of `survGenFun P X Y` on the open unit ball. -/
theorem hasFPowerSeriesOnBall_survGenFun (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) :
    HasFPowerSeriesOnBall (survGenFun P X Y)
      (FormalMultilinearSeries.ofScalars ℂ fun i ↦ (intSurvProb P X Y (i + 1) : ℂ)) 0 1 :=
  hasFPowerSeriesOnBall_of_bdd (fun i ↦ intSurvProb_nonneg P X Y (i + 1)) fun i ↦ by
    rw [intSurvProb_def]; exact measureReal_mono (Set.subset_univ _) (measure_ne_top P _)

/-- Analyticity of `survGenFun P X Y` on `Metric.ball (0 : ℂ) 1`. -/
theorem analyticOnNhd_survGenFun_ball (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ) :
    AnalyticOnNhd ℂ (survGenFun P X Y) (Metric.ball 0 1) :=
  eball_zero_one_eq_ball ▸ (hasFPowerSeriesOnBall_survGenFun P X Y).analyticOnNhd

/-- Exact `u`-th iterated derivative of `survGenFun` at `0`. -/
theorem iteratedDeriv_survGenFun_zero (P : Measure Ω) [IsFiniteMeasure P] (X Y : ℕ → Ω → ℕ)
    (u : ℕ) : iteratedDeriv u (survGenFun P X Y) 0 =
      (u.factorial : ℂ) * (intSurvProb P X Y (u + 1) : ℂ) := by
  rw [(hasFPowerSeriesOnBall_survGenFun P X Y).iteratedDeriv_eq_tsum_descFactorial_mul_pow
    (y := 0) (by simp) u, tsum_eq_single u fun k hk ↦ ?_]
  · simp [Nat.descFactorial_self]
  · rcases hk.lt_or_gt with hk | hk
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hk]
    · simp [zero_pow (Nat.sub_ne_zero_of_lt hk)]

/-- Limit recovery of `intSurvProb P X Y (u + 1)` from `iteratedDeriv u (survGenFun P X Y)` at `0`.
-/
theorem intSurvProb_succ_eq_tendsto_iteratedDeriv_survGenFun (P : Measure Ω) [IsFiniteMeasure P]
    (X Y : ℕ → Ω → ℕ) (u : ℕ) :
    Tendsto (fun s : ℂ ↦ ((u.factorial : ℂ))⁻¹ * iteratedDeriv u (survGenFun P X Y) s)
      (𝓝 0) (𝓝 (intSurvProb P X Y (u + 1) : ℂ)) := by
  have hana : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k (survGenFun P X Y)) (Metric.ball 0 1) :=
    fun k ↦ Nat.recOn k (by simpa using analyticOnNhd_survGenFun_ball P X Y)
      fun _ ih ↦ by simpa only [iteratedDeriv_succ] using ih.deriv
  have ht := (hana u 0 (mem_ball_self zero_lt_one)).continuousAt.tendsto.const_mul
    (u.factorial : ℂ)⁻¹
  rwa [iteratedDeriv_survGenFun_zero, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 u.factorial_ne_zero)]
    at ht

/-- Relation `survGenFun P X Y s = walkMaxPgf P X Y s / (1 - s)` on the open unit disk `‖s‖ < 1`. -/
theorem survGenFun_eq_walkMaxPgf_div (P : Measure Ω) [IsFiniteMeasure P] {X Y : ℕ → Ω → ℕ}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : ∀ n, AEMeasurable (Y n) P) {s : ℂ} (hs : ‖s‖ < 1) :
    survGenFun P X Y s = walkMaxPgf P X Y s / (1 - s) := by
  have hf_norm := (summable_walkMaxPgf_term hX hY hs.le).norm
  have hg_norm : Summable fun k : ℕ ↦ ‖s ^ k‖ := by
    simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg s) hs
  rw [walkMaxPgf_def, div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hs,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf_norm hg_norm, survGenFun_def]
  refine tsum_congr fun i ↦ ?_
  rw [intSurvProb_succ_eq_sum_walkMaxPmf P hX hY i, Complex.ofReal_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))]

end GeneratingDefs

section MainTheorem

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isProb_map {P : Measure Ω} [IsProbabilityMeasure P] {W : Ω → ℕ}
    (hW : AEMeasurable W P) : IsProbabilityMeasure (P.map W) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hW .univ, Set.preimage_univ, measure_univ]⟩

private lemma integrable_natCast_of_ae_le {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → ℕ} {m : ℕ}
    (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m) : Integrable (fun ω ↦ (Y ω : ℝ)) P :=
  (integrable_const (m : ℝ)).mono'
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp_aemeasurable hY).aestronglyMeasurable
    (hm.mono fun _ hω ↦ by rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hω)

private lemma shiftedStep_props {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ} {m : ℕ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    AEMeasurable (fun ω ↦ X ω + (m - Y ω)) P ∧
      Integrable (fun ω ↦ ((X ω + (m - Y ω) : ℕ) : ℝ)) P ∧
      ∫ ω, ((X ω + (m - Y ω) : ℕ) : ℝ) ∂P = (m : ℝ) - ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P ∧
      ∫ ω, ((X ω + (m - Y ω) : ℕ) : ℝ) ∂P = (m : ℝ) + ∫ ω, ((X ω : ℝ) - (Y ω : ℝ)) ∂P := by
  have hW : AEMeasurable (fun ω ↦ X ω + (m - Y ω)) P :=
    hX.add ((measurable_const.sub measurable_id).comp_aemeasurable hY)
  have hintY := integrable_natCast_of_ae_le hY hm
  have hintYX : Integrable (fun ω ↦ (Y ω : ℝ) - (X ω : ℝ)) P := hintY.sub hintX
  have hintXY : Integrable (fun ω ↦ (X ω : ℝ) - (Y ω : ℝ)) P := hintX.sub hintY
  have hae1 : (fun ω ↦ ((X ω + (m - Y ω) : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ (m : ℝ) - ((Y ω : ℝ) - (X ω : ℝ)) := by
    filter_upwards [hm] with ω hω; push_cast [Nat.cast_sub hω]; ring
  have hae2 : (fun ω ↦ ((X ω + (m - Y ω) : ℕ) : ℝ)) =ᵐ[P]
      fun ω ↦ (m : ℝ) + ((X ω : ℝ) - (Y ω : ℝ)) := hae1.mono fun _ h ↦ by linarith
  refine ⟨hW, ((integrable_const (m : ℝ)).sub hintYX).congr hae1.symm, ?_, ?_⟩
  · rw [integral_congr_ae hae1, integral_sub (integrable_const (m : ℝ)) hintYX,
      integral_const, probReal_univ, one_smul]
  · rw [integral_congr_ae hae2, integral_add (integrable_const (m : ℝ)) hintXY,
      integral_const, probReal_univ, one_smul]

private lemma one_le_of_ae_le_of_net_profit {P : Measure Ω} {X Y : Ω → ℕ} {m : ℕ}
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (hnet : 0 < ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P) : 1 ≤ m := by
  by_contra hm0; obtain rfl : m = 0 := by omega
  have hle : ∫ ω, ((Y ω : ℝ) - (X ω : ℝ)) ∂P ≤ 0 := integral_nonpos_of_ae <|
    hm.mono fun ω hω ↦ by
      change (Y ω : ℝ) - (X ω : ℝ) ≤ 0
      have h0 : Y ω = 0 := by omega
      simp [h0]
  linarith

private lemma integral_sum_finset {P : Measure Ω} (S : Finset ℕ) (f : ℕ → Ω → ℂ)
    (hf : ∀ j ∈ S, Integrable (f j) P) : ∫ ω, (∑ j ∈ S, f j ω) ∂P = ∑ j ∈ S, ∫ ω, f j ω ∂P := by
  classical
  have h : Integrable (fun ω ↦ ∑ j ∈ S, f j ω) P ∧
      ∫ ω, (∑ j ∈ S, f j ω) ∂P = ∑ j ∈ S, ∫ ω, f j ω ∂P := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨hs_int, hs_eq⟩ := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      have ha_int := hf a (Finset.mem_insert_self a s)
      rw [show (fun ω ↦ ∑ j ∈ insert a s, f j ω) = fun ω ↦ f a ω + ∑ j ∈ s, f j ω from
        funext fun _ ↦ Finset.sum_insert ha]
      exact ⟨ha_int.add hs_int, by rw [integral_add ha_int hs_int, hs_eq, Finset.sum_insert ha]⟩
  exact h.2

private lemma integral_lindley_pow_sub_eq {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℕ}
    {m : ℕ} (hXY : IndepFun X Y P) (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (i : ℕ) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    s ^ m * (∫ ω, s ^ (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat ∂P) -
        s ^ i * clearedStepGenFun P X Y m s =
      if i < m then
        ∑ j ∈ Finset.Icc (i + 1) m, (s ^ m - s ^ (m + i - j)) * (stepPmf P X Y (-(j : ℤ)) : ℂ)
      else 0 := by
  let W : Ω → ℕ := fun ω ↦ X ω + (m - Y ω)
  have hW : AEMeasurable W P := hX.add ((measurable_const.sub measurable_id).comp_aemeasurable hY)
  have hmZ : AEMeasurable (fun ω ↦ (X ω : ℤ) - (Y ω : ℤ)) P :=
    ((measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable hX).sub
      ((measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable hY)
  have hmZi : AEMeasurable (fun ω ↦ (i : ℤ) + (X ω : ℤ) - (Y ω : ℤ)) P :=
    (aemeasurable_const.add ((measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable
      hX)).sub ((measurable_of_countable (fun k : ℕ ↦ (k : ℤ))).comp_aemeasurable hY)
  have hint_L : Integrable (fun ω ↦ s ^ (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat) P :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_of_countable (fun z : ℤ ↦ s ^ (max 0 z).toNat)).comp_aemeasurable
        hmZi).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg s) hs))
  have hint_R : Integrable (fun ω ↦ s ^ W ω) P :=
    (integrable_const (1 : ℝ)).mono'
      ((measurable_of_countable (fun k : ℕ ↦ s ^ k)).comp_aemeasurable hW).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg s) hs))
  rw [clearedStepGenFun_eq_natPgf_add hXY hX hY hm s, natPgf_eq_integral hW hs,
    ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (hint_L.const_mul _) (hint_R.const_mul _)]
  split_ifs with hi
  · let indFn : ℕ → ℤ → ℂ := fun j z ↦
      ({-(j : ℤ)} : Set ℤ).indicator (fun _ ↦ s ^ m - s ^ (m + i - j)) z
    let indJ : ℕ → Ω → ℂ := fun j ω ↦ indFn j ((X ω : ℤ) - (Y ω : ℤ))
    have hint_J (j : ℕ) : Integrable (indJ j) P :=
      (integrable_const (2 : ℝ)).mono'
        ((measurable_of_countable (indFn j)).comp_aemeasurable hmZ).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [indJ, indFn]
          by_cases hmem : (X ω : ℤ) - (Y ω : ℤ) = -(j : ℤ)
          · rw [Set.indicator_of_mem hmem]
            exact (norm_sub_le _ _).trans (by
              rw [norm_pow, norm_pow]
              linarith [pow_le_one₀ (norm_nonneg s) hs (n := m),
                pow_le_one₀ (norm_nonneg s) hs (n := m + i - j)])
          · rw [Set.indicator_of_notMem hmem, norm_zero]; norm_num)
    have hae : (fun ω ↦ s ^ m * s ^ (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat -
          s ^ i * s ^ W ω) =ᵐ[P] fun ω ↦ ∑ j ∈ Finset.Icc (i + 1) m, indJ j ω := by
      filter_upwards [hm] with ω hYm
      by_cases hge : 0 ≤ (i : ℤ) + (X ω : ℤ) - (Y ω : ℤ)
      · have hexp : m + (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat = i + W ω := by
          dsimp only [W]; omega
        rw [← pow_add, ← pow_add, hexp, sub_self, eq_comm]
        exact Finset.sum_eq_zero fun j hj ↦ Set.indicator_of_notMem
          (by rw [Finset.mem_Icc] at hj; simp only [Set.mem_singleton_iff]; omega) _
      · push Not at hge
        let j₀ : ℕ := Y ω - X ω
        have hj₀_mem : j₀ ∈ Finset.Icc (i + 1) m := by rw [Finset.mem_Icc]; omega
        have hj₀_eq : (X ω : ℤ) - (Y ω : ℤ) = -(j₀ : ℤ) := by omega
        rw [show (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat = 0 by omega, pow_zero, mul_one,
          ← pow_add, show i + W ω = m + i - j₀ by dsimp only [W, j₀]; omega,
          Finset.sum_eq_single j₀]
        · dsimp only [indJ, indFn]; rw [Set.indicator_of_mem hj₀_eq]
        · intro j _ hne
          exact Set.indicator_of_notMem (by simp only [Set.mem_singleton_iff]; omega) _
        · intro hnot; exact absurd hj₀_mem hnot
    rw [integral_congr_ae hae, integral_sum_finset _ indJ fun j _ ↦ hint_J j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq_ind : indJ j = ((fun ω ↦ (X ω : ℤ) - (Y ω : ℤ)) ⁻¹' {-(j : ℤ)}).indicator
        (fun _ ↦ s ^ m - s ^ (m + i - j)) := rfl
    rw [heq_ind, integral_indicator₀ (hmZ.nullMeasurable (measurableSet_singleton _)),
      integral_const, measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
      Complex.real_smul, mul_comm, stepPmf_def]; rfl
  · have hae0 : (fun ω ↦ s ^ m * s ^ (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat -
        s ^ i * s ^ W ω) =ᵐ[P] fun _ ↦ (0 : ℂ) := hm.mono fun ω hYm ↦ by
      have hexp : m + (max 0 ((i : ℤ) + (X ω : ℤ) - (Y ω : ℤ))).toNat = i + W ω := by
        dsimp only [W]; omega
      dsimp only; rw [← pow_add, ← pow_add, hexp, sub_self]
    rw [integral_congr_ae hae0, integral_zero]

/-- Cleared-denominator main generating-function identity on `‖s‖ ≤ 1`. -/
theorem thm_main_eq1_cleared {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.Icc (i + 1) m,
        (s ^ m - s ^ (m + i - j)) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ) =
      walkMaxPgf P X Y s * (s ^ m - clearedStepGenFun P (X 0) (Y 0) m s) := by
  have := hX.isProbabilityMeasure
  have hmX : ∀ n, AEMeasurable (X n) P := fun n ↦ (hidX n).aemeasurable_fst
  have hmY : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hidY n).aemeasurable_fst
  have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hlind := walkMaxPgf_eq_tsum_lindley hX hY hXY hidX hidY (ae_walkSupEnat_lt_top hX hY hXY
    hidX hidY hintX (integrable_natCast_of_ae_le (hmY 0) hm) hnet) hs
  have hsum1 : Summable fun i : ℕ ↦ (walkMaxPmf P X Y i : ℂ) *
      (s ^ m * ∫ ω, s ^ (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P) :=
    ((summable_walkMaxPmf_mul_integral P hmX hmY (g := fun n : ℕ ↦ s ^ n)
      ⟨1, fun _ ↦ (norm_pow _ _).trans_le (pow_le_one₀ (norm_nonneg s) hs)⟩).mul_left
        (s ^ m)).congr fun _ ↦ by ring
  have hsum2 : Summable fun i : ℕ ↦ (walkMaxPmf P X Y i : ℂ) *
      (s ^ i * clearedStepGenFun P (X 0) (Y 0) m s) :=
    ((summable_walkMaxPgf_term hmX hmY hs).mul_right
      (clearedStepGenFun P (X 0) (Y 0) m s)).congr fun _ ↦ by ring
  have hL : (∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) *
      (s ^ m * ∫ ω, s ^ (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P)) =
      s ^ m * walkMaxPgf P X Y s := by rw [hlind, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  have hR : (∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) * (s ^ i * clearedStepGenFun P (X 0) (Y 0) m s)) =
      walkMaxPgf P X Y s * clearedStepGenFun P (X 0) (Y 0) m s := by
    rw [walkMaxPgf_def, ← tsum_mul_right]; exact tsum_congr fun _ ↦ by ring
  calc
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.Icc (i + 1) m,
        (s ^ m - s ^ (m + i - j)) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ)
      = ∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) *
          (s ^ m * (∫ ω, s ^ (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P) -
            s ^ i * clearedStepGenFun P (X 0) (Y 0) m s) := by
          rw [tsum_eq_sum (s := Finset.range m) fun i hi ↦ by
            rw [Finset.mem_range] at hi
            rw [integral_lindley_pow_sub_eq hXY0 (hmX 0) (hmY 0) hm i hs,
              ite_eq_right_iff.mpr fun h ↦ absurd h hi, mul_zero]]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [integral_lindley_pow_sub_eq hXY0 (hmX 0) (hmY 0) hm i hs,
              ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.1 hi) h]
    _ = walkMaxPgf P X Y s * (s ^ m - clearedStepGenFun P (X 0) (Y 0) m s) := by
          rw [show (∑' i : ℕ, (walkMaxPmf P X Y i : ℂ) *
              (s ^ m * (∫ ω, s ^ (max 0 ((i : ℤ) + (X 0 ω : ℤ) - (Y 0 ω : ℤ))).toNat ∂P) -
                s ^ i * clearedStepGenFun P (X 0) (Y 0) m s)) = _ from
              (tsum_congr fun _ ↦ mul_sub _ _ _).trans (Summable.tsum_sub hsum1 hsum2), hL, hR]
          ring

/-- Laurent generating-function identity on the punctured closed unit disk `0 < ‖s‖ ≤ 1`. -/
theorem thm_main_eq1 {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ ≤ 1) (hs0 : s ≠ 0) :
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.Icc (i + 1) m,
        (1 - s ^ ((i : ℤ) - (j : ℤ))) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ) =
      walkMaxPgf P X Y s * (1 - stepGenFun P (X 0) (Y 0) s) := by
  have := hX.isProbabilityMeasure
  have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  apply mul_left_cancel₀ (pow_ne_zero m hs0)
  calc
    s ^ m * ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.Icc (i + 1) m,
        (1 - s ^ ((i : ℤ) - (j : ℤ))) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ)
      = ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.Icc (i + 1) m,
          (s ^ m - s ^ (m + i - j)) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, mul_comm (s ^ m), mul_assoc, Finset.mul_sum]; congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [← mul_assoc]; congr 1; have hj_le := (Finset.mem_Icc.1 hj).2
          have hpow : s ^ m * s ^ ((i : ℤ) - (j : ℤ)) = s ^ (m + i - j) := by
            rw [← zpow_natCast s m, ← zpow_add₀ hs0,
              show (m : ℤ) + ((i : ℤ) - (j : ℤ)) = ((m + i - j : ℕ) : ℤ) by omega, zpow_natCast]
          rw [mul_sub, mul_one, hpow]
    _ = s ^ m * (walkMaxPgf P X Y s * (1 - stepGenFun P (X 0) (Y 0) s)) := by
          rw [thm_main_eq1_cleared hX hY hXY hidX hidY hm hintX hnet hs,
            clearedStepGenFun_eq_mul_stepGenFun hXY0 (hidX 0).aemeasurable_fst
              (hidY 0).aemeasurable_fst hm hs0]; ring

private lemma one_sub_mul_sum_range_pow {R : Type*} [CommRing R] (s : R) (k : ℕ) :
    (1 - s) * (∑ j ∈ Finset.range k, s ^ j) = 1 - s ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ']; ring

private lemma one_sub_mul_sum_Ico_pow {R : Type*} [CommRing R] (s : R) {a b : ℕ} (hab : a ≤ b) :
    (1 - s) * (∑ k ∈ Finset.Ico a b, s ^ k) = s ^ a - s ^ b := by
  induction b with
  | zero => obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab; simp
  | succ b ih =>
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hle := Nat.lt_succ_iff.1 hlt
      rw [Finset.sum_Ico_succ_top hle, mul_add, ih hle, pow_succ']; ring

private lemma one_sub_mul_sum_stepCdf_eq {P : Measure Ω} [IsFiniteMeasure P] {X Y : Ω → ℕ}
    {m i : ℕ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hm : ∀ᵐ ω ∂P, Y ω ≤ m)
    (hi : i < m) (s : ℂ) :
    (1 - s) * (∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P X Y (-(m : ℤ) + j) : ℂ)) =
      -∑ k ∈ Finset.Icc (i + 1) m, (s ^ m - s ^ (m + i - k)) * (stepPmf P X Y (-(k : ℤ)) : ℂ) := by
  have hcdf (j : ℕ) (hj : j < m - i) : (stepCdf P X Y (-(m : ℤ) + j) : ℂ) =
      ∑ k ∈ Finset.Icc (m - j) m, (stepPmf P X Y (-(k : ℤ)) : ℂ) := by
    rw [stepCdf_eq_sum_stepPmf hX hY hm (-(m : ℤ) + j), Complex.ofReal_sum]
    exact Finset.sum_bij (fun (l : ℤ) _ ↦ (-l).toNat)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl ⊢; omega)
      (fun l₁ hl₁ l₂ hl₂ h ↦ by rw [Finset.mem_Icc] at hl₁ hl₂; omega)
      (fun k hk ↦ ⟨-(k : ℤ), by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
      (fun l hl ↦ by rw [Finset.mem_Icc] at hl; rw [show -((-l).toNat : ℤ) = l by omega])
  have hswap : (∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P X Y (-(m : ℤ) + j) : ℂ)) =
      ∑ k ∈ Finset.Icc (i + 1) m,
        (∑ r ∈ Finset.Ico (m + i - k) m, s ^ r) * (stepPmf P X Y (-(k : ℤ)) : ℂ) := by
    calc
      ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P X Y (-(m : ℤ) + j) : ℂ)
        = ∑ j ∈ Finset.range (m - i), ∑ k ∈ Finset.Icc (m - j) m,
            s ^ (j + i) * (stepPmf P X Y (-(k : ℤ)) : ℂ) :=
          Finset.sum_congr rfl fun j hj ↦ by rw [hcdf j (Finset.mem_range.1 hj), Finset.mul_sum]
      _ = ∑ k ∈ Finset.Icc (i + 1) m, ∑ r ∈ Finset.Ico (m + i - k) m,
            s ^ r * (stepPmf P X Y (-(k : ℤ)) : ℂ) := by
          simp_rw [Finset.sum_sigma']
          exact Finset.sum_bij (fun (p : Σ _ : ℕ, ℕ) _ ↦ ⟨p.2, p.1 + i⟩)
            (fun p hp ↦ by simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc,
                             Finset.mem_Ico] at hp ⊢; omega)
            (fun p₁ _ p₂ _ h ↦ by
              have h1 := congrArg Sigma.fst h; have h2 := congrArg Sigma.snd h
              dsimp only at h1 h2; exact Sigma.ext (by omega) (heq_of_eq h1))
            (fun q hq ↦ by
              simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ico] at hq
              exact ⟨⟨q.2 - i, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range,
                                          Finset.mem_Icc]; omega,
                Sigma.ext rfl (heq_of_eq (by dsimp only; omega))⟩)
            (fun _ _ ↦ rfl)
      _ = ∑ k ∈ Finset.Icc (i + 1) m,
            (∑ r ∈ Finset.Ico (m + i - k) m, s ^ r) * (stepPmf P X Y (-(k : ℤ)) : ℂ) :=
          Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
  rw [hswap, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_ge := (Finset.mem_Icc.1 hk).1
  rw [← mul_assoc, one_sub_mul_sum_Ico_pow s (by omega : m + i - k ≤ m)]; ring

/-- Polynomial numerator identity on `‖s‖ ≤ 1`. -/
theorem mul_one_sub_survNum_eq {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ ≤ 1) :
    (1 - s) * (∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)) =
      walkMaxPgf P X Y s * (clearedStepGenFun P (X 0) (Y 0) m s - s ^ m) := by
  have := hX.isProbabilityMeasure
  rw [Finset.mul_sum]
  have hterms : (∑ i ∈ Finset.range m, (1 - s) * ((walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ))) =
      -∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) * ∑ k ∈ Finset.Icc (i + 1) m,
        (s ^ m - s ^ (m + i - k)) * (stepPmf P (X 0) (Y 0) (-(k : ℤ)) : ℂ) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [mul_left_comm (1 - s), one_sub_mul_sum_stepCdf_eq (hidX 0).aemeasurable_fst
      (hidY 0).aemeasurable_fst hm (Finset.mem_range.1 hi) s, mul_neg]
  rw [hterms, thm_main_eq1_cleared hX hY hXY hidX hidY hm hintX hnet hs]; ring

private lemma tendsto_ofReal_closedBall_one :
    Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝[Metric.closedBall 0 1] 1) :=
  tendsto_nhdsWithin_iff.2 ⟨by simpa using
    (Complex.continuous_ofReal.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds,
    by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
       rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2.le⟩

private lemma tendsto_pgf_sub_pow_div_nhdsLT_one {P : Measure Ω} [IsProbabilityMeasure P]
    {W : Ω → ℕ} (hW : AEMeasurable W P) (hintW : Integrable (fun ω ↦ (W ω : ℝ)) P) (m : ℕ) :
    Tendsto (fun t : ℝ ↦ (TauCeti.Probability.pgf W P t - t ^ m) / (1 - t))
      (𝓝[<] 1) (𝓝 ((m : ℝ) - ∫ ω, (W ω : ℝ) ∂P)) := by
  let ν : Measure ℕ := P.map W
  have : IsProbabilityMeasure ν := isProb_map hW
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hint_map : Integrable (fun k : ℕ ↦ (k : ℝ)) ν :=
    (integrable_map_measure hm_cast.aestronglyMeasurable hW).2 hintW
  have hsum_k : Summable fun k : ℕ ↦ ν.real {k} * (k : ℝ) :=
    (MeasureTheory.summable_measureReal_mul_norm_of_integrable hint_map).congr fun k ↦ by
      rw [Real.norm_of_nonneg (Nat.cast_nonneg k)]
  let g : ℝ → ℝ := fun t ↦ ∑' k : ℕ, ν.real {k} * ∑ j ∈ Finset.range k, t ^ j
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    continuousOn_tsum (fun _ ↦ by fun_prop) hsum_k fun k t ht ↦ by
      rw [Set.mem_Icc] at ht
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ pow_nonneg ht.1 _))]
      exact mul_le_mul_of_nonneg_left
        ((Finset.sum_le_sum fun _ _ ↦ pow_le_one₀ ht.1 ht.2).trans_eq (by simp)) measureReal_nonneg
  have hg1 : g 1 = ∫ ω, (W ω : ℝ) ∂P := by
    dsimp only [g]; simp_rw [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← smul_eq_mul]
    rw [← MeasureTheory.integral_countable hint_map, integral_map hW hm_cast.aestronglyMeasurable]
  have hg_tend : Tendsto g (𝓝[<] 1) (𝓝 (∫ ω, (W ω : ℝ) ∂P)) := hg1 ▸
    (hg_cont.continuousWithinAt ⟨zero_le_one, le_rfl⟩).tendsto.mono_left
      (nhdsWithin_le_iff.2 (Icc_mem_nhdsLT zero_lt_one))
  have hgeom_tend : Tendsto (fun t : ℝ ↦ ∑ j ∈ Finset.range m, t ^ j) (𝓝[<] 1) (𝓝 (m : ℝ)) := by
    have hc : Continuous (fun t : ℝ ↦ ∑ j ∈ Finset.range m, t ^ j) := by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  refine (hgeom_tend.sub hg_tend).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
  have hs1 : Summable fun k : ℕ ↦ ν.real {k} :=
    (TauCeti.Probability.hasSum_pgf ν (t := 1) (by norm_num)).summable.congr fun _ ↦ by simp
  have hst := (TauCeti.Probability.hasSum_pgf ν ht_abs).summable
  have h1 : (∑' k : ℕ, ν.real {k}) = 1 := by
    have h := TauCeti.Probability.pgf_eq_tsum ν (t := 1) (by norm_num)
    simp only [TauCeti.Probability.pgf_one, probReal_univ, one_pow, mul_one] at h; exact h.symm
  have hsub : (1 - t) * g t = 1 - TauCeti.Probability.pgf W P t := by
    dsimp only [g]; rw [← tsum_mul_left, show (fun k : ℕ ↦ (1 - t) * (ν.real {k} *
        ∑ j ∈ Finset.range k, t ^ j)) = fun k : ℕ ↦ ν.real {k} - ν.real {k} * t ^ k from
        funext fun k ↦ by rw [mul_left_comm (1 - t), one_sub_mul_sum_range_pow t k]; ring,
      Summable.tsum_sub hs1 hst, h1, ← TauCeti.Probability.pgf_eq_tsum ν ht_abs,
      TauCeti.Probability.pgf_map hW t]
  have h1t := sub_ne_zero.2 ht.2.ne'
  calc
    (∑ j ∈ Finset.range m, t ^ j) - g t =
        (1 - t ^ m) / (1 - t) - (1 - TauCeti.Probability.pgf W P t) / (1 - t) := by
          rw [← one_sub_mul_sum_range_pow t m, ← hsub, mul_div_cancel_left₀ _ h1t,
            mul_div_cancel_left₀ _ h1t]
    _ = (TauCeti.Probability.pgf W P t - t ^ m) / (1 - t) := by ring

/-- Radial left-derivative identity for `stepGenFun` at `1⁻`. -/
theorem tendsto_deriv_stepGenFun_nhdsLT_one {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℕ} {m : ℕ} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hm : ∀ᵐ ω ∂P, Y ω ≤ m) (hintX : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    Tendsto (fun t : ℝ ↦ deriv (fun r : ℝ ↦ stepGenFun P X Y (r : ℂ)) t)
      (𝓝[<] 1) (𝓝 (((∫ ω, ((X ω : ℝ) - (Y ω : ℝ)) ∂P : ℝ) : ℂ))) := by
  obtain ⟨hW, hintW, _, hmeanW⟩ := shiftedStep_props hX hY hm hintX
  let W : Ω → ℕ := fun ω ↦ X ω + (m - Y ω)
  let ν : Measure ℕ := P.map W
  have : IsProbabilityMeasure ν := isProb_map hW
  have hm_cast : Measurable (fun k : ℕ ↦ (k : ℝ)) := measurable_of_countable _
  have hd_pgf := TauCeti.Probability.tendsto_iteratedDeriv_pgf_nhdsLT_one_of_integrable_pow_natCast
    (ν := ν) (n := 1) (by simpa only [pow_one] using
      (integrable_map_measure hm_cast.aestronglyMeasurable hW).2 hintW)
  simp only [Nat.descFactorial_one] at hd_pgf
  rw [show (∫ k : ℕ, (k : ℝ) ∂ν) = ∫ ω, ((X ω + (m - Y ω) : ℕ) : ℝ) ∂P from
    integral_map hW hm_cast.aestronglyMeasurable] at hd_pgf
  have hpgf_tend : Tendsto (TauCeti.Probability.pgf id ν) (𝓝[<] 1) (𝓝 1) := by
    have ht1 := Complex.continuous_re.continuousAt.tendsto.comp
      (((continuousOn_natPgf_closedBall hW 1 (by simp)).tendsto).comp tendsto_ofReal_closedBall_one)
    rw [Function.comp_def, natPgf_one hW, Complex.one_re] at ht1
    refine ht1.congr' ?_; filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    rw [Function.comp_apply, natPgf_ofReal_eq_pgf hW (by rw [abs_of_pos hr.1]; exact hr.2.le),
      Complex.ofReal_re, TauCeti.Probability.pgf_map hW r]
  have hinv1 : Tendsto (fun t : ℝ ↦ -((m : ℝ) * t ^ (m - 1)) / (t ^ m) ^ 2)
      (𝓝[<] 1) (𝓝 (-(m : ℝ))) := by
    have hc : ContinuousAt (fun t : ℝ ↦ -((m : ℝ) * t ^ (m - 1)) / (t ^ m) ^ 2) 1 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv2 : Tendsto (fun t : ℝ ↦ (t ^ m)⁻¹) (𝓝[<] 1) (𝓝 (1 : ℝ)) := by
    have hc : ContinuousAt (fun t : ℝ ↦ (t ^ m)⁻¹) 1 :=
      ContinuousAt.inv₀ (by fun_prop) (by norm_num)
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hcomb := (hinv1.mul hpgf_tend).add (hinv2.mul hd_pgf)
  rw [mul_one, one_mul, hmeanW, neg_add_cancel_left] at hcomb
  refine (Complex.continuous_ofReal.continuousAt.tendsto.comp hcomb).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
  have heq_loc : (fun r : ℝ ↦ stepGenFun P X Y (r : ℂ)) =ᶠ[𝓝 t]
      fun r : ℝ ↦ Complex.ofRealCLM ((r ^ m)⁻¹ * TauCeti.Probability.pgf id ν r) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with r hr
    rw [stepGenFun_eq_inv_pow_mul_natPgf_add hm (Complex.ofReal_ne_zero.2 hr.1.ne'),
      natPgf_ofReal_eq_pgf hW (by rw [abs_of_pos hr.1]; exact hr.2.le),
      TauCeti.Probability.pgf_map hW r]; simp
  have hd_p : HasDerivAt (TauCeti.Probability.pgf id ν)
      (iteratedDeriv 1 (TauCeti.Probability.pgf id ν) t) t := by
    rw [iteratedDeriv_one]
    exact (TauCeti.Probability.analyticOnNhd_pgf ν t ⟨by linarith [ht.1], ht.2⟩).differentiableAt
      |>.hasDerivAt
  have hd_c := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_pow m t).inv (pow_ne_zero m ht.1.ne')).mul hd_p)
  simpa using (hd_c.congr_of_eventuallyEq heq_loc).deriv.symm

/-- Net-profit linear relation for the initial walk-maximum masses `walkMaxPmf P X Y i` (`i < m`).
-/
theorem thm_main_eq2 {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    ∑ i ∈ Finset.range m, walkMaxPmf P X Y i *
        ∑ j ∈ Finset.Icc (i + 1) m, ((j - i : ℕ) : ℝ) * stepPmf P (X 0) (Y 0) (-(j : ℤ)) =
      ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P := by
  have := hX.isProbabilityMeasure
  have hm1 := one_le_of_ae_le_of_net_profit hm hnet
  have hmX : ∀ n, AEMeasurable (X n) P := fun n ↦ (hidX n).aemeasurable_fst
  have hmY : ∀ n, AEMeasurable (Y n) P := fun n ↦ (hidY n).aemeasurable_fst
  have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  obtain ⟨hW₀, hintW₀, hmeanW₀, _⟩ := shiftedStep_props (hmX 0) (hmY 0) hm hintX
  let W₀ : Ω → ℕ := fun ω ↦ X 0 ω + (m - Y 0 ω)
  let P_num : ℂ → ℂ := fun s ↦ ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
    ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)
  have hL_tend : Tendsto (fun t : ℝ ↦ P_num (t : ℂ)) (𝓝[<] 1) (𝓝 (P_num 1)) := by
    have hc : Continuous (fun t : ℝ ↦ P_num (t : ℂ)) := by fun_prop
    simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds
  have hM_tend : Tendsto (fun t : ℝ ↦ walkMaxPgf P X Y (t : ℂ)) (𝓝[<] 1) (𝓝 1) := by
    simpa [Function.comp_def,
      walkMaxPgf_one hX hY hXY hidX hidY hintX (integrable_natCast_of_ae_le (hmY 0) hm) hnet]
      using ((continuousOn_walkMaxPgf_closedBall hmX hmY 1 (by simp)).tendsto).comp
        tendsto_ofReal_closedBall_one
  have hR_tend : Tendsto (fun t : ℝ ↦ walkMaxPgf P X Y (t : ℂ) *
      (((TauCeti.Probability.pgf W₀ P t - t ^ m) / (1 - t) : ℝ) : ℂ))
      (𝓝[<] 1) (𝓝 (((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ))) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pgf_sub_pow_div_nhdsLT_one hW₀ hintW₀ m)
    rw [hmeanW₀, sub_sub_cancel] at h1; simpa using hM_tend.mul h1
  have hLR_eq : P_num 1 = ((∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P : ℝ) : ℂ) := by
    refine tendsto_nhds_unique hL_tend (hR_tend.congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have hid := mul_one_sub_survNum_eq hX hY hXY hidX hidY hm hintX hnet
      (s := (t : ℂ)) (by rw [Complex.norm_real, Real.norm_of_nonneg ht.1.le]; exact ht.2.le)
    have h1t : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 ht.2.ne')
    rw [clearedStepGenFun_eq_natPgf_add hXY0 (hmX 0) (hmY 0) hm (t : ℂ),
      natPgf_ofReal_eq_pgf hW₀ (by rw [abs_of_pos ht.1]; exact ht.2.le)] at hid
    apply mul_left_cancel₀ h1t; dsimp only [P_num, W₀]; rw [hid]; push_cast
    rw [mul_left_comm (1 - (t : ℂ)), mul_div_cancel₀ _ h1t]
  have hP1_real : ∑ i ∈ Finset.range m, walkMaxPmf P X Y i *
      ∑ j ∈ Finset.range (m - i), stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) =
      ∑ i ∈ Finset.range m, walkMaxPmf P X Y i *
        ∑ j ∈ Finset.Icc (i + 1) m, ((j - i : ℕ) : ℝ) * stepPmf P (X 0) (Y 0) (-(j : ℤ)) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    congr 1; have hi_le := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show n + 1 - i = n - i + 1 by omega,
      ← sum_range_double_eq_sum_Icc hi_le (stepPmf P (X 0) (Y 0))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_one, stepCdf_eq_sum_stepPmf (hmX 0) (hmY 0) hm (-(n + 1 : ℤ) + j)]
    exact Finset.sum_bij (fun (k : ℤ) _ ↦ (k + (n + 1 : ℤ)).toNat)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by rw [Finset.mem_Icc] at hk₁ hk₂; omega)
      (fun r hr ↦ ⟨-(n + 1 : ℤ) + r, by rw [Finset.mem_range] at hr; rw [Finset.mem_Icc]; omega,
        by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Icc] at hk; congr 1; omega)
  have hP1 : P_num 1 = ((∑ i ∈ Finset.range m, walkMaxPmf P X Y i *
      ∑ j ∈ Finset.Icc (i + 1) m, ((j - i : ℕ) : ℝ) *
        stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℝ) : ℂ) := by
    rw [← hP1_real]; dsimp only [P_num]; push_cast; simp
  exact Complex.ofReal_inj.1 (hP1.symm.trans hLR_eq)

/-- Cleared-denominator rational representation of `survGenFun P X Y s` on `‖s‖ < 1`. -/
theorem thm_main_eq_gen_cleared {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ < 1)
    (hne : clearedStepGenFun P (X 0) (Y 0) m s ≠ s ^ m) :
    survGenFun P X Y s = (∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)) /
      (clearedStepGenFun P (X 0) (Y 0) m s - s ^ m) := by
  have := hX.isProbabilityMeasure
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.2 fun h ↦ hs.ne (by rw [← h, norm_one])
  rw [survGenFun_eq_walkMaxPgf_div P (fun n ↦ (hidX n).aemeasurable_fst)
      (fun n ↦ (hidY n).aemeasurable_fst) hs, div_eq_div_iff hs1 (sub_ne_zero.2 hne),
    mul_comm _ (1 - s), mul_one_sub_survNum_eq hX hY hXY hidX hidY hm hintX hnet hs.le]

/-- Rational generating-function formula for `survGenFun P X Y s` on `‖s‖ < 1`. -/
theorem thm_main_eq_gen {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {s : ℂ} (hs : ‖s‖ < 1)
    (hs_ne : s ^ m * (1 - stepGenFun P (X 0) (Y 0) s) ≠ 0) :
    survGenFun P X Y s = (1 / (s ^ m * (stepGenFun P (X 0) (Y 0) s - 1))) *
      ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) := by
  have := hX.isProbabilityMeasure
  have hm1 := one_le_of_ae_le_of_net_profit hm hnet
  have hs0 : s ≠ 0 := fun h0 ↦ hs_ne (by rw [h0, zero_pow (by omega : m ≠ 0), zero_mul])
  have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hcl_eq : clearedStepGenFun P (X 0) (Y 0) m s - s ^ m =
      s ^ m * (stepGenFun P (X 0) (Y 0) s - 1) := by
    rw [clearedStepGenFun_eq_mul_stepGenFun hXY0 (hidX 0).aemeasurable_fst
      (hidY 0).aemeasurable_fst hm hs0]; ring
  have hne : clearedStepGenFun P (X 0) (Y 0) m s ≠ s ^ m := fun heq ↦ hs_ne (by
    have h0 : s ^ m * (stepGenFun P (X 0) (Y 0) s - 1) = 0 := hcl_eq ▸ sub_eq_zero.2 heq
    linear_combination -h0)
  rw [thm_main_eq_gen_cleared hX hY hXY hidX hidY hm hintX hnet hs hne, hcl_eq]; ring

/-- Combined statement of the three main generating-function and net-profit identities. -/
theorem thm_main_thm {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) :
    (∀ s : ℂ, ‖s‖ ≤ 1 → s ≠ 0 → ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.Icc (i + 1) m,
          (1 - s ^ ((i : ℤ) - (j : ℤ))) * (stepPmf P (X 0) (Y 0) (-(j : ℤ)) : ℂ) =
      walkMaxPgf P X Y s * (1 - stepGenFun P (X 0) (Y 0) s)) ∧
    (∑ i ∈ Finset.range m, walkMaxPmf P X Y i *
        ∑ j ∈ Finset.Icc (i + 1) m, ((j - i : ℕ) : ℝ) * stepPmf P (X 0) (Y 0) (-(j : ℤ)) =
      ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) ∧
    (∀ s : ℂ, ‖s‖ < 1 → s ^ m * (1 - stepGenFun P (X 0) (Y 0) s) ≠ 0 → survGenFun P X Y s =
      (1 / (s ^ m * (stepGenFun P (X 0) (Y 0) s - 1))) * ∑ i ∈ Finset.range m,
        (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.range (m - i),
          s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)) :=
  ⟨fun _ hs hs0 ↦ thm_main_eq1 hX hY hXY hidX hidY hm hintX hnet hs hs0,
    thm_main_eq2 hX hY hXY hidX hidY hm hintX hnet,
    fun _ hs hne ↦ thm_main_eq_gen hX hY hXY hidX hidY hm hintX hnet hs hne⟩

end MainTheorem

section HomogeneousModel

variable {Ω : Type*} [MeasurableSpace Ω]

/-- When `E[X₀] < 1` on a probability space, `P.real {ω | X₀ ω = 0} > 0`. -/
theorem homogeneous_prob_zero_pos {P : Measure Ω} [IsProbabilityMeasure P] {X₀ : Ω → ℕ}
    (hintX : Integrable (fun ω ↦ (X₀ ω : ℝ)) P) (hEX : ∫ ω, (X₀ ω : ℝ) ∂P < 1) :
    0 < P.real {ω | X₀ ω = 0} := by
  by_contra hnp
  have hz0 : P.real {ω | X₀ ω = 0} = 0 := le_antisymm (not_lt.1 hnp) measureReal_nonneg
  have hP0 : P {ω | X₀ ω = 0} = 0 := by
    by_contra hne; exact (ENNReal.toReal_ne_zero.2 ⟨hne, measure_ne_top P _⟩) hz0
  have hae1 : (fun _ : Ω ↦ (1 : ℝ)) ≤ᵐ[P] fun ω ↦ (X₀ ω : ℝ) := by
    filter_upwards [ae_iff.2 (by simpa using hP0 : P {ω | ¬ X₀ ω ≠ 0} = 0)] with ω hω
    exact_mod_cast Nat.one_le_iff_ne_zero.2 hω
  linarith [show (1 : ℝ) ≤ ∫ ω, (X₀ ω : ℝ) ∂P by
    simpa [probReal_univ] using integral_mono_ae (integrable_const (1 : ℝ)) hintX hae1]

/-- Initial walk-maximum mass in the homogeneous discrete-time risk model (`Y 0 = 1` a.s.). -/
theorem homogeneous_walkMaxPmf_zero_eq {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hY1 : ∀ᵐ ω ∂P, Y 0 ω = 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hEX : ∫ ω, (X 0 ω : ℝ) ∂P < 1) :
    walkMaxPmf P X Y 0 = intSurvProb P X Y 1 ∧
      walkMaxPmf P X Y 0 = (1 - ∫ ω, (X 0 ω : ℝ) ∂P) / P.real {ω | X 0 ω = 0} := by
  have := hX.isProbabilityMeasure
  have hae_sub : (fun ω ↦ (Y 0 ω : ℝ) - (X 0 ω : ℝ)) =ᵐ[P] fun ω ↦ 1 - (X 0 ω : ℝ) :=
    hY1.mono fun _ h ↦ by simp [h]
  have hint_eq : ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P = 1 - ∫ ω, (X 0 ω : ℝ) ∂P := by
    rw [integral_congr_ae hae_sub,
      integral_sub (integrable_const (1 : ℝ)) hintX, integral_const, probReal_univ, one_smul]
  have heq2 := thm_main_eq2 hX hY hXY hidX hidY (hY1.mono fun _ h ↦ h.le) hintX (by linarith)
  simp only [Finset.range_one, Finset.sum_singleton, zero_add, Finset.Icc_self, Nat.sub_zero,
    Nat.cast_one, one_mul, hint_eq] at heq2
  have hf_eq : stepPmf P (X 0) (Y 0) (-1) = P.real {ω | X 0 ω = 0} := by
    rw [stepPmf_def]; refine measureReal_congr (eventuallyEqSet_iff.2 (hY1.mono fun ω hω ↦ ?_))
    change ((X 0 ω : ℤ) - (Y 0 ω : ℤ) = -1) ↔ X 0 ω = 0; rw [hω]; omega
  rw [hf_eq] at heq2
  exact ⟨walkMaxPmf_zero_eq P X Y, eq_div_of_mul_eq (homogeneous_prob_zero_pos hintX hEX).ne' heq2⟩

/-- Initial survival probability `intSurvProb P X Y 1` in the homogeneous risk model. -/
theorem homogeneous_intSurvProb_one_eq {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hY1 : ∀ᵐ ω ∂P, Y 0 ω = 1) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hEX : ∫ ω, (X 0 ω : ℝ) ∂P < 1) :
    intSurvProb P X Y 1 = (1 - ∫ ω, (X 0 ω : ℝ) ∂P) / P.real {ω | X 0 ω = 0} := by
  obtain ⟨h1, h2⟩ := homogeneous_walkMaxPmf_zero_eq hX hY hXY hidX hidY hY1 hintX hEX
  exact h1.symm.trans h2

/-- Survival recurrence in the homogeneous discrete-time risk model (`Y 0 = 1` a.s.). -/
theorem homogeneous_intSurvProb_rec {P : Measure Ω} {X Y : ℕ → Ω → ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hY1 : ∀ᵐ ω ∂P, Y 0 ω = 1) (u : ℕ) : intSurvProb P X Y u =
      ∑ i ∈ Finset.Icc 1 (u + 1), intSurvProb P X Y i * P.real {ω | X 0 ω = u + 1 - i} := by
  rw [intSurvProb_eq_sum_stepPmf P hX hY hXY hidX hidY (hY1.mono fun _ h ↦ h.le) u]
  refine Finset.sum_congr rfl fun i hi ↦ ?_; congr 1; rw [stepPmf_def]
  have hi_le := (Finset.mem_Icc.1 hi).2
  refine measureReal_congr (eventuallyEqSet_iff.2 (hY1.mono fun ω hω ↦ ?_))
  change ((X 0 ω : ℤ) - (Y 0 ω : ℤ) = (u : ℤ) - (i : ℤ)) ↔ X 0 ω = u + 1 - i; rw [hω]; omega

end HomogeneousModel

section RootEquations

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Vanishing of the cumulative step polynomial at any root `α ≠ 1` in `‖α‖ ≤ 1` of
`clearedStepGenFun P (X 0) (Y 0) m α = α ^ m`. -/
theorem cor_one_root_of_clearedStepGenFun {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {α : ℂ} (hα : ‖α‖ ≤ 1) (hα1 : α ≠ 1)
    (hroot : clearedStepGenFun P (X 0) (Y 0) m α = α ^ m) :
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
      ∑ j ∈ Finset.range (m - i),
        α ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) = 0 := by
  have hid := mul_one_sub_survNum_eq hX hY hXY hidX hidY hm hintX hnet hα
  rw [hroot, sub_self, mul_zero] at hid
  exact (mul_eq_zero.1 hid).resolve_left (sub_ne_zero.2 hα1.symm)

/-- Vanishing of the cumulative step polynomial at any root `α ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}`
of `natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1`. -/
theorem cor_one_root {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {α : ℂ} (hα : ‖α‖ ≤ 1) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hroot : natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1) :
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
      ∑ j ∈ Finset.range (m - i), α ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) = 0 :=
  cor_one_root_of_clearedStepGenFun hX hY hXY hidX hidY hm hintX hnet hα hα1
    ((mul_natPgf_inv_eq_one_iff hm hα0).1 hroot)

/-- Interior-disk iterated-derivative vanishing on `‖α‖ < 1`. -/
theorem cor_one_iteratedDeriv_root_of_lt_one {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {α : ℂ} (hα : ‖α‖ < 1) {n : ℕ}
    (hn : n < analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) α) :
    iteratedDeriv n (fun s : ℂ ↦ ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
      ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)) α =
      0 := by
  have := hX.isProbabilityMeasure
  let P_num : ℂ → ℂ := fun s ↦ ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
    ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)
  let F : ℂ → ℂ := fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m
  have hAnaP : AnalyticAt ℂ P_num α :=
    Finset.analyticAt_fun_sum _ fun _ _ ↦ analyticAt_const.mul
      (Finset.analyticAt_fun_sum _ fun _ _ ↦ (analyticAt_id.pow _).mul analyticAt_const)
  have hAna1 : AnalyticAt ℂ (fun s : ℂ ↦ 1 - s) α := analyticAt_const.sub analyticAt_id
  have hAnaM := analyticOnNhd_walkMaxPgf_ball P X Y α (mem_ball_zero_iff.2 hα)
  have hAnaF : AnalyticAt ℂ F α := (analyticOnNhd_clearedStepGenFun_ball P (X 0) (Y 0) m α
    (mem_ball_zero_iff.2 hα)).sub (analyticAt_id.pow m)
  have h1α : 1 - α ≠ 0 := sub_ne_zero.2 fun h ↦ hα.ne (by rw [← h, norm_one])
  have heq : ((fun s ↦ 1 - s) * P_num) =ᶠ[𝓝 α] (walkMaxPgf P X Y * F) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hα)] with s hs
    exact mul_one_sub_survNum_eq hX hY hXY hidX hidY hm hintX hnet (mem_ball_zero_iff.1 hs).le
  have hord := analyticOrderAt_congr heq
  rw [analyticOrderAt_mul hAna1 hAnaP, analyticOrderAt_mul hAnaM hAnaF,
    hAna1.analyticOrderAt_eq_zero.2 h1α, zero_add] at hord
  have hle_nat : (analyticOrderNatAt F α : ℕ∞) ≤ analyticOrderAt F α := by
    dsimp only [analyticOrderNatAt]; cases analyticOrderAt F α <;> simp
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hAnaP).1
    (hle_nat.trans (hord ▸ le_add_self)) n hn

private lemma analyticOrderNatAt_natPgf_sub_pow_eq_one_of_norm_eq_one {P : Measure Ω}
    [IsProbabilityMeasure P] {W : Ω → ℕ} {m : ℕ} (hW : AEMeasurable W P) (hm1 : 1 ≤ m)
    (hintW : Integrable (fun ω ↦ (W ω : ℝ)) P) (hmean : ∫ ω, (W ω : ℝ) ∂P < (m : ℝ))
    {α : ℂ} (hnorm : ‖α‖ = 1) (hroot : natPgf P W α = α ^ m)
    (hana : AnalyticAt ℂ (fun z ↦ natPgf P W z - z ^ m) α) :
    analyticOrderNatAt (fun z ↦ natPgf P W z - z ^ m) α = 1 := by
  have hα0 : α ≠ 0 := norm_pos_iff.1 (hnorm ▸ zero_lt_one)
  have hαm_ne : α ^ m ≠ 0 := pow_ne_zero m hα0
  have hsing (k : ℕ) : (P.map W).real {k} = P.real {ω | W ω = k} := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hW (measurableSet_singleton k)]; rfl
  have : IsProbabilityMeasure (P.map W) := isProb_map hW
  have hs1 : Summable fun k : ℕ ↦ P.real {ω | W ω = k} :=
    (TauCeti.Probability.hasSum_pgf (P.map W) (t := 1) (by norm_num)).summable.congr fun k ↦ by
      rw [one_pow, mul_one, hsing k]
  have htot1 : (∑' k : ℕ, P.real {ω | W ω = k}) = 1 := by
    have h := TauCeti.Probability.pgf_eq_tsum (P.map W) (t := 1) (by norm_num)
    rw [TauCeti.Probability.pgf_map hW 1, TauCeti.Probability.pgf_one, probReal_univ] at h
    exact (tsum_congr fun k ↦ by rw [one_pow, mul_one, hsing k]).trans h.symm
  have hpow_eq : ∀ k : ℕ, P.real {ω | W ω = k} ≠ 0 → α ^ k = α ^ m := by
    have hinv : (α ^ m)⁻¹ * natPgf P W α = 1 :=
      inv_mul_cancel₀ hαm_ne ▸ congrArg ((α ^ m)⁻¹ * ·) hroot
    rw [natPgf_def, ← tsum_mul_left] at hinv
    have hsum_c := (summable_natPgf_term hW hnorm.le).mul_left (α ^ m)⁻¹
    have hre1 : ∑' k : ℕ, P.real {ω | W ω = k} * ((α ^ m)⁻¹ * α ^ k).re = 1 := by
      have h := congrArg Complex.re hinv; rw [Complex.re_tsum hsum_c, Complex.one_re] at h
      exact (tsum_congr fun k ↦ by
        rw [show (α ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * α ^ k) =
          (P.real {ω | W ω = k} : ℂ) * ((α ^ m)⁻¹ * α ^ k) by ring, Complex.re_ofReal_mul]).trans h
    have hsum_re : Summable fun k : ℕ ↦ P.real {ω | W ω = k} * ((α ^ m)⁻¹ * α ^ k).re :=
      (Complex.reCLM.summable hsum_c).congr fun k ↦ by
        change Complex.re ((α ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * α ^ k)) = _
        rw [show (α ^ m)⁻¹ * ((P.real {ω | W ω = k} : ℂ) * α ^ k) =
          (P.real {ω | W ω = k} : ℂ) * ((α ^ m)⁻¹ * α ^ k) by ring, Complex.re_ofReal_mul]
    have hnonneg (k : ℕ) : 0 ≤ P.real {ω | W ω = k} * (1 - ((α ^ m)⁻¹ * α ^ k).re) := by
      refine mul_nonneg measureReal_nonneg (sub_nonneg.2 ((Complex.re_le_norm _).trans_eq ?_))
      rw [norm_mul, norm_inv, norm_pow, norm_pow, hnorm, one_pow, one_pow, inv_one, mul_one]
    have hsum_d := (hs1.sub hsum_re).congr (g := fun k ↦
      P.real {ω | W ω = k} * (1 - ((α ^ m)⁻¹ * α ^ k).re)) fun _ ↦ by ring
    have htsum0 : ∑' k : ℕ, P.real {ω | W ω = k} * (1 - ((α ^ m)⁻¹ * α ^ k).re) = 0 := by
      rw [show (fun k : ℕ ↦ P.real {ω | W ω = k} * (1 - ((α ^ m)⁻¹ * α ^ k).re)) =
          fun k : ℕ ↦ P.real {ω | W ω = k} - P.real {ω | W ω = k} * ((α ^ m)⁻¹ * α ^ k).re
        from funext fun _ ↦ by ring, Summable.tsum_sub hs1 hsum_re, htot1, hre1, sub_self]
    intro k hk
    have hk0 := le_antisymm ((hsum_d.le_tsum k fun j _ ↦ hnonneg j).trans_eq htsum0) (hnonneg k)
    let u := (α ^ m)⁻¹ * α ^ k
    have hre_k : u.re = 1 := by linarith [(mul_eq_zero.1 hk0).resolve_left hk]
    have hsq := Complex.normSq_eq_norm_sq u
    rw [show ‖u‖ = 1 by dsimp only [u]; rw [norm_mul, norm_inv, norm_pow, norm_pow, hnorm,
      one_pow, one_pow, inv_one, mul_one], one_pow, Complex.normSq_apply, hre_k, mul_one] at hsq
    have hu1 : u = 1 := Complex.ext hre_k (mul_self_eq_zero.1 (by linarith))
    calc α ^ k = α ^ m * u := (mul_inv_cancel_left₀ hαm_ne _).symm
      _ = α ^ m := by rw [hu1, mul_one]
  let F : ℂ → ℂ := fun z ↦ natPgf P W z - z ^ m
  have hFα : F α = 0 := sub_eq_zero.2 hroot
  have hray : Tendsto (fun t : ℝ ↦ (t : ℂ) * α) (𝓝[<] 1) (𝓝[≠] α) :=
    tendsto_nhdsWithin_iff.2 ⟨by
      have hc : Continuous (fun t : ℝ ↦ (t : ℂ) * α) := by fun_prop
      simpa using (hc.continuousAt (x := 1)).tendsto.mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with t ht h_eq
         exact (Set.mem_Iio.1 ht).ne
           (Complex.ofReal_inj.1 (mul_right_cancel₀ hα0 (by simpa using h_eq)))⟩
  have hsl_deriv := (hasDerivAt_iff_tendsto_slope.1 hana.differentiableAt.hasDerivAt).comp hray
  have hsl_L : Tendsto (fun t : ℝ ↦ slope F α ((t : ℂ) * α)) (𝓝[<] 1)
      (𝓝 (-α ^ (m - 1) * (((m : ℝ) - ∫ ω, (W ω : ℝ) ∂P : ℝ) : ℂ))) := by
    refine ((Complex.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_pgf_sub_pow_div_nhdsLT_one hW hintW m)).const_mul (-α ^ (m - 1))).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
    have ht_abs : |t| ≤ 1 := by rw [abs_of_pos ht.1]; exact ht.2.le
    have hnat : natPgf P W ((t : ℂ) * α) = α ^ m * natPgf P W (t : ℂ) := by
      rw [natPgf_def, natPgf_def, ← tsum_mul_left]
      exact tsum_congr fun k ↦ by
        by_cases hk : P.real {ω | W ω = k} = 0 <;> [simp [hk]; (rw [mul_pow, hpow_eq k hk]; ring)]
    have hFt : F ((t : ℂ) * α) = α ^ m * ((TauCeti.Probability.pgf W P t : ℂ) - (t : ℂ) ^ m) := by
      dsimp only [F]; rw [hnat, natPgf_ofReal_eq_pgf hW ht_abs, mul_pow]; ring
    have h1t : (1 : ℂ) - (t : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
      exact Complex.ofReal_ne_zero.2 (sub_ne_zero.2 ht.2.ne')
    have ht1_ne : (t : ℂ) - 1 ≠ 0 := fun h ↦ h1t (by linear_combination -h)
    dsimp only [Function.comp_def]
    rw [slope_def_field, hFα, sub_zero, hFt, show α ^ m = α * α ^ (m - 1) by
      conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ']]; push_cast
    field_simp [hα0, h1t, ht1_ne]; ring
  have hd_ne : deriv F α ≠ 0 := by
    rw [tendsto_nhds_unique hsl_deriv hsl_L]
    exact mul_ne_zero (neg_ne_zero.2 (pow_ne_zero _ hα0))
      (Complex.ofReal_ne_zero.2 (sub_pos.2 hmean).ne')
  simp [analyticOrderNatAt, hana.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hFα hd_ne]

/-- Vanishing of the `n`-th iterated derivative of the cumulative step polynomial at any root
`α ∈ {s : ℂ | ‖s‖ ≤ 1 ∧ s ≠ 0 ∧ s ≠ 1}` of `natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1` at which
`fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m` is analytic. -/
theorem cor_one_iteratedDeriv_root {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {α : ℂ} (hα : ‖α‖ ≤ 1) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hroot : natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1)
    (hana : AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) α) {n : ℕ}
    (hn : n < analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) α) :
    iteratedDeriv n (fun s : ℂ ↦ ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
      ∑ j ∈ Finset.range (m - i), s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ)) α =
      0 := by
  rcases hα.lt_or_eq with hlt | heq_norm
  · exact cor_one_iteratedDeriv_root_of_lt_one hX hY hXY hidX hidY hm hintX hnet hlt hn
  · have := hX.isProbabilityMeasure
    have hm1 := one_le_of_ae_le_of_net_profit hm hnet
    have hmX0 := (hidX 0).aemeasurable_fst; have hmY0 := (hidY 0).aemeasurable_fst
    have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
    obtain ⟨hW₀, hintW₀, hmeanW₀, _⟩ := shiftedStep_props hmX0 hmY0 hm hintX
    have hfun : (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) =
        fun z ↦ natPgf P (fun ω ↦ X 0 ω + (m - Y 0 ω)) z - z ^ m :=
      funext fun z ↦ by rw [clearedStepGenFun_eq_natPgf_add hXY0 hmX0 hmY0 hm z]
    have hcl_root := (mul_natPgf_inv_eq_one_iff hm hα0).1 hroot
    rw [clearedStepGenFun_eq_natPgf_add hXY0 hmX0 hmY0 hm α] at hcl_root; rw [hfun] at hana hn
    have hr1 := analyticOrderNatAt_natPgf_sub_pow_eq_one_of_norm_eq_one hW₀ hm1 hintW₀
      (by linarith : ∫ ω, ((X 0 ω + (m - Y 0 ω) : ℕ) : ℝ) ∂P < (m : ℝ)) heq_norm hcl_root hana
    rw [hr1] at hn; obtain rfl : n = 0 := by omega
    simpa only [iteratedDeriv_zero] using
      cor_one_root hX hY hXY hidX hidY hm hintX hnet hα hα0 hα1 hroot

/-- Polynomial `Polynomial.derivative^[n]` formulation of the multiple-root linear equations. -/
theorem cor_one_poly_iterate_derivative_root {P : Measure Ω} {X Y : ℕ → Ω → ℕ} {m : ℕ}
    (hX : iIndepFun X P) (hY : iIndepFun Y P)
    (hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P)
    (hidX : ∀ n, IdentDistrib (X n) (X 0) P P) (hidY : ∀ n, IdentDistrib (Y n) (Y 0) P P)
    (hm : ∀ᵐ ω ∂P, Y 0 ω ≤ m) (hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P)
    (hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P) {α : ℂ} (hα : ‖α‖ ≤ 1) (hα0 : α ≠ 0)
    (hα1 : α ≠ 1) (hroot : natPgf P (X 0) α * natPgf P (Y 0) α⁻¹ = 1)
    (hana : AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) α) {n : ℕ}
    (hn : n < analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) m z - z ^ m) α) :
    ∑ i ∈ Finset.range m, (walkMaxPmf P X Y i : ℂ) *
      (Polynomial.derivative^[n] (∑ j ∈ Finset.range (m - i),
        Polynomial.C (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) *
          Polynomial.X ^ (j + i))).eval α = 0 := by
  let Q : Polynomial ℂ := ∑ i ∈ Finset.range m, Polynomial.C (walkMaxPmf P X Y i : ℂ) *
    ∑ j ∈ Finset.range (m - i),
      Polynomial.C (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) * Polynomial.X ^ (j + i)
  have hQ_eval : (fun s : ℂ ↦ Q.eval s) = fun s : ℂ ↦ ∑ i ∈ Finset.range m,
      (walkMaxPmf P X Y i : ℂ) * ∑ j ∈ Finset.range (m - i),
        s ^ (j + i) * (stepCdf P (X 0) (Y 0) (-(m : ℤ) + j) : ℂ) := by
    ext s; simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, mul_comm (s ^ _)]
  have h0 := cor_one_iteratedDeriv_root hX hY hXY hidX hidY hm hintX hnet hα hα0 hα1 hroot hana hn
  rw [← hQ_eval, Polynomial.iteratedDeriv Q n] at h0; dsimp only at h0
  rw [← h0, Polynomial.iterate_derivative_sum, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [Polynomial.iterate_derivative_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

private lemma oneSixth_add_fiveSixths : (1 / 6 : ℝ≥0∞) + 5 / 6 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

private lemma threeQuarters_add_oneQuarter_ennreal : (3 / 4 : ℝ≥0∞) + 1 / 4 = 1 := by
  rw [← ENNReal.add_div]; norm_num; exact ENNReal.div_self (by norm_num) (by norm_num)

/-- Canonical `Measure.infinitePi` counterexample (`m = 3`, `X_n ∈ {0, 1}` with weights `1/6, 5/6`,
`Y_n ∈ {1, 3}` with weights `3/4, 1/4`, double root `α = -1/3` of multiplicity `r = 2`) showing
that the printed exponent `s ^ (j + j)` evaluates to `2 / 27 ≠ 0` at `s = α` (`n = 0 < r`). -/
theorem cor_one_double_index_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X Y : ℕ → Ω → ℕ),
      iIndepFun X P ∧ iIndepFun Y P ∧ IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P ∧
      (∀ n, IdentDistrib (X n) (X 0) P P) ∧ (∀ n, IdentDistrib (Y n) (Y 0) P P) ∧
      (∀ᵐ ω ∂P, Y 0 ω ≤ 3) ∧ Integrable (fun ω ↦ (X 0 ω : ℝ)) P ∧
      0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P ∧
      natPgf P (X 0) (-1 / 3 : ℂ) * natPgf P (Y 0) (-1 / 3 : ℂ)⁻¹ = 1 ∧
      analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) 3 z - z ^ 3) (-1 / 3 : ℂ) = 2 ∧
      iteratedDeriv 0 (fun s : ℂ ↦ ∑ i ∈ Finset.range 3, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (3 - i),
          s ^ (j + j) * (stepCdf P (X 0) (Y 0) (-(3 : ℤ) + j) : ℂ)) (-1 / 3 : ℂ) = 2 / 27 ∧
      iteratedDeriv 0 (fun s : ℂ ↦ ∑ i ∈ Finset.range 3, (walkMaxPmf P X Y i : ℂ) *
        ∑ j ∈ Finset.range (3 - i),
          s ^ (j + j) * (stepCdf P (X 0) (Y 0) (-(3 : ℤ) + j) : ℂ)) (-1 / 3 : ℂ) ≠ 0 := by
  let pmfX := twoPointNatPmf 0 1 (by decide) (1 / 6) (5 / 6) oneSixth_add_fiveSixths
  let pmfY := twoPointNatPmf 1 3 (by decide) (3 / 4) (1 / 4) threeQuarters_add_oneQuarter_ennreal
  let PX : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ pmfX.toMeasure
  let PY : Measure (ℕ → ℕ) := Measure.infinitePi fun _ : ℕ ↦ pmfY.toMeasure
  let P : Measure ((ℕ → ℕ) × (ℕ → ℕ)) := PX.prod PY
  let X : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n ω ↦ ω.1 n
  let Y : ℕ → (ℕ → ℕ) × (ℕ → ℕ) → ℕ := fun n ω ↦ ω.2 n
  have hmX (n : ℕ) : Measurable (X n) := (measurable_pi_apply n).comp measurable_fst
  have hmY (n : ℕ) : Measurable (Y n) := (measurable_pi_apply n).comp measurable_snd
  have hmapX (n : ℕ) : P.map (X n) = pmfX.toMeasure := by
    change P.map ((fun x : ℕ → ℕ ↦ x n) ∘ Prod.fst) = pmfX.toMeasure
    rw [← Measure.map_map (measurable_pi_apply n) measurable_fst,
      measurePreserving_fst.map_eq, Measure.infinitePi_map_eval]
  have hmapY (n : ℕ) : P.map (Y n) = pmfY.toMeasure := by
    change P.map ((fun y : ℕ → ℕ ↦ y n) ∘ Prod.snd) = pmfY.toMeasure
    rw [← Measure.map_map (measurable_pi_apply n) measurable_snd,
      measurePreserving_snd.map_eq, Measure.infinitePi_map_eval]
  have hX : iIndepFun X P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦ (hmX n).aemeasurable]
    have h1 : P.map (fun p n ↦ X n p) = PX := measurePreserving_fst.map_eq
    rw [h1, show (fun n ↦ P.map (X n)) = fun _ ↦ pmfX.toMeasure from funext hmapX]
  have hY : iIndepFun Y P := by
    rw [iIndepFun_iff_map_fun_eq_infinitePi_map₀' fun n ↦ (hmY n).aemeasurable]
    have h1 : P.map (fun p n ↦ Y n p) = PY := measurePreserving_snd.map_eq
    rw [h1, show (fun n ↦ P.map (Y n)) = fun _ ↦ pmfY.toMeasure from funext hmapY]
  have hXY : IndepFun (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P :=
    indepFun_prod measurable_id measurable_id
  have hidX (n : ℕ) : IdentDistrib (X n) (X 0) P P :=
    ⟨(hmX n).aemeasurable, (hmX 0).aemeasurable, by rw [hmapX n, hmapX 0]⟩
  have hidY (n : ℕ) : IdentDistrib (Y n) (Y 0) P P :=
    ⟨(hmY n).aemeasurable, (hmY 0).aemeasurable, by rw [hmapY n, hmapY 0]⟩
  have hsuppX (n : ℕ) : ∀ᵐ ω ∂P, X n ω = 0 ∨ X n ω = 1 :=
    (measurePreserving_fst (μ := PX) (ν := PY)).quasiMeasurePreserving.ae
      (ae_mem_twoPoint_infinitePi (by decide) oneSixth_add_fiveSixths n)
  have hsuppY (n : ℕ) : ∀ᵐ ω ∂P, Y n ω = 1 ∨ Y n ω = 3 :=
    (measurePreserving_snd (μ := PX) (ν := PY)).quasiMeasurePreserving.ae
      (ae_mem_twoPoint_infinitePi (by decide) threeQuarters_add_oneQuarter_ennreal n)
  have hm3 : ∀ᵐ ω ∂P, Y 0 ω ≤ 3 := (hsuppY 0).mono fun _ h ↦ by rcases h with h | h <;> omega
  have hXle1 : ∀ᵐ ω ∂P, X 0 ω ≤ 1 := (hsuppX 0).mono fun _ h ↦ by rcases h with h | h <;> omega
  have hm_cast0 : Measurable (fun x : ℕ → ℕ ↦ (x 0 : ℝ)) :=
    (measurable_of_countable (fun k : ℕ ↦ (k : ℝ))).comp (measurable_pi_apply 0)
  obtain ⟨_, hEPX⟩ := twoPointNatPmf_integral_cast (a := 0) (b := 1) (by decide)
    oneSixth_add_fiveSixths
  obtain ⟨_, hEPY⟩ := twoPointNatPmf_integral_cast (a := 1) (b := 3) (by decide)
    threeQuarters_add_oneQuarter_ennreal
  have hintX : Integrable (fun ω ↦ (X 0 ω : ℝ)) P :=
    (integrable_map_measure hm_cast0.aestronglyMeasurable measurable_fst.aemeasurable).1
      (by rwa [measurePreserving_fst.map_eq])
  have hintY : Integrable (fun ω ↦ (Y 0 ω : ℝ)) P :=
    (integrable_map_measure hm_cast0.aestronglyMeasurable measurable_snd.aemeasurable).1
      (by rwa [measurePreserving_snd.map_eq])
  have hEX : ∫ ω, (X 0 ω : ℝ) ∂P = 5 / 6 := by
    have h := integral_map (μ := P) measurable_fst.aemeasurable hm_cast0.aestronglyMeasurable
    rw [measurePreserving_fst.map_eq, hEPX] at h
    exact h.symm.trans (by norm_num [ENNReal.toReal_div])
  have hEY : ∫ ω, (Y 0 ω : ℝ) ∂P = 3 / 2 := by
    have h := integral_map (μ := P) measurable_snd.aemeasurable hm_cast0.aestronglyMeasurable
    rw [measurePreserving_snd.map_eq, hEPY] at h
    exact h.symm.trans (by norm_num [ENNReal.toReal_div])
  have hnet : 0 < ∫ ω, ((Y 0 ω : ℝ) - (X 0 ω : ℝ)) ∂P := by
    rw [integral_sub hintY hintX, hEY, hEX]; norm_num
  have hpX (k : ℕ) : P.real {ω | X 0 ω = k} = (pmfX k).toReal := by
    rw [measureReal_def]; change (P (X 0 ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply (hmX 0) (measurableSet_singleton k), hmapX 0,
      pmfX.toMeasure_apply_singleton k (measurableSet_singleton k)]
  have hpY (k : ℕ) : P.real {ω | Y 0 ω = k} = (pmfY k).toReal := by
    rw [measureReal_def]; change (P (Y 0 ⁻¹' {k})).toReal = _
    rw [← Measure.map_apply (hmY 0) (measurableSet_singleton k), hmapY 0,
      pmfY.toMeasure_apply_singleton k (measurableSet_singleton k)]
  have hcl_poly : ∀ z : ℂ, clearedStepGenFun P (X 0) (Y 0) 3 z - z ^ 3 =
      (z - (-1 / 3 : ℂ)) ^ 2 * (-(3 / 8 : ℂ) * (z - 1)) := fun z ↦ by
    rw [clearedStepGenFun_def, natPgf_eq_sum_of_ae_le hXle1 z]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, hpX, hpY,
      pmfX, pmfY, twoPointNatPmf_apply]; norm_num [ENNReal.toReal_div]; ring
  have hroot : natPgf P (X 0) (-1 / 3 : ℂ) * natPgf P (Y 0) (-1 / 3 : ℂ)⁻¹ = 1 :=
    (mul_natPgf_inv_eq_one_iff hm3 (by norm_num)).2 (sub_eq_zero.1 (by rw [hcl_poly]; norm_num))
  have hord2 : analyticOrderNatAt (fun z ↦ clearedStepGenFun P (X 0) (Y 0) 3 z - z ^ 3)
      (-1 / 3 : ℂ) = 2 := by
    have hA : AnalyticAt ℂ (fun z ↦ clearedStepGenFun P (X 0) (Y 0) 3 z - z ^ 3) (-1 / 3 : ℂ) :=
      (analyticOnNhd_clearedStepGenFun_ball P (X 0) (Y 0) 3 (-1 / 3 : ℂ)
        (by rw [mem_ball_zero_iff]; norm_num)).sub (analyticAt_id.pow 3)
    have heq := hA.analyticOrderAt_eq_natCast (n := 2) |>.2 ⟨fun z ↦ -(3 / 8 : ℂ) * (z - 1),
      by fun_prop, by norm_num, Filter.Eventually.of_forall fun z ↦ by rw [hcl_poly z, smul_eq_mul]⟩
    simp [analyticOrderNatAt, heq]
  have hsup0 : ∀ᵐ ω ∂P, walkSupEnat X Y ω = 0 := by
    filter_upwards [ae_all_iff.2 hsuppX, ae_all_iff.2 hsuppY] with ω hωX hωY
    refine nonpos_iff_eq_zero.1 ((walkSupEnat_le_natCast_iff X Y ω 0).2 fun n ↦ ?_)
    exact (Finset.sum_nonpos fun i _ ↦ by
      rcases hωX i with hx | hx <;> rcases hωY i with hy | hy <;> omega).trans_lt (by norm_num)
  have hpi0 : walkMaxPmf P X Y 0 = 1 := by
    rw [walkMaxPmf_def, ← probReal_univ (μ := P)]
    exact measureReal_congr (eventuallyEqSet_iff.2 (hsup0.mono fun _ h ↦ by simp [h]))
  have hpi_pos {i : ℕ} (hi : i ≠ 0) : walkMaxPmf P X Y i = 0 := by
    have h0 : P {ω | walkSupEnat X Y ω = (i : ℕ∞)} = 0 :=
      measure_mono_null (s := {ω | walkSupEnat X Y ω = (i : ℕ∞)})
        (t := {ω | ¬ walkSupEnat X Y ω = 0})
        (fun ω (hω : walkSupEnat X Y ω = (i : ℕ∞)) (h0 : walkSupEnat X Y ω = 0) ↦
          hi (Nat.cast_eq_zero.1 (h0 ▸ hω).symm)) (ae_iff.1 hsup0)
    rw [walkMaxPmf_def, measureReal_def, h0, ENNReal.toReal_zero]
  have hXY0 : IndepFun (X 0) (Y 0) P := hXY.comp (measurable_pi_apply 0) (measurable_pi_apply 0)
  have hf_pair (a b : ℕ) {j : ℤ}
      (heq_ev : ∀ ω, (X 0 ω = 0 ∨ X 0 ω = 1) → (Y 0 ω = 1 ∨ Y 0 ω = 3) →
        ((X 0 ω : ℤ) - (Y 0 ω : ℤ) = j ↔ X 0 ω = a ∧ Y 0 ω = b)) :
      stepPmf P (X 0) (Y 0) j = (pmfX a).toReal * (pmfY b).toReal := by
    have hset : ({ω | (X 0 ω : ℤ) - (Y 0 ω : ℤ) = j} : Set _) =ᵐ[P] {ω | X 0 ω = a ∧ Y 0 ω = b} :=
      eventuallyEqSet_iff.2 (((hsuppX 0).and (hsuppY 0)).mono fun ω ⟨hx, hy⟩ ↦ heq_ev ω hx hy)
    rw [stepPmf_def, measureReal_congr hset, measureReal_def]
    change (P (X 0 ⁻¹' {a} ∩ Y 0 ⁻¹' {b})).toReal = _
    rw [hXY0.measure_inter_preimage_eq_mul {a} {b} (measurableSet_singleton a)
      (measurableSet_singleton b), ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
    exact congrArg₂ (· * ·) (hpX a) (hpY b)
  have hf3 := hf_pair 0 3 (j := -3) fun _ hx hy ↦ by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  have hf2 := hf_pair 1 3 (j := -2) fun _ hx hy ↦ by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  have hf1 := hf_pair 0 1 (j := -1) fun _ hx hy ↦ by
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> omega
  simp only [pmfX, pmfY, twoPointNatPmf_apply] at hf3 hf2 hf1
  norm_num [ENNReal.toReal_div] at hf3 hf2 hf1
  have hF3 : stepCdf P (X 0) (Y 0) (-3) = 1 / 24 := by
    rw [stepCdf_eq_sum_stepPmf (hmX 0).aemeasurable (hmY 0).aemeasurable hm3]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Icc (-3 : ℤ) (-3) = {-3} by decide, Finset.sum_singleton, hf3]
  have hF2 : stepCdf P (X 0) (Y 0) (-2) = 1 / 4 := by
    rw [stepCdf_eq_sum_stepPmf (hmX 0).aemeasurable (hmY 0).aemeasurable hm3]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Icc (-3 : ℤ) (-2) = {-3, -2} by decide, Finset.sum_pair (by decide), hf3, hf2]
    norm_num
  have hF1 : stepCdf P (X 0) (Y 0) (-1) = 3 / 8 := by
    rw [stepCdf_eq_sum_stepPmf (hmX 0).aemeasurable (hmY 0).aemeasurable hm3]
    simp only [Nat.cast_ofNat]
    rw [show Finset.Icc (-3 : ℤ) (-1) = {-3, -2, -1} by decide, Finset.sum_insert (by decide),
      Finset.sum_pair (by decide), hf3, hf2, hf1]; norm_num
  have heval : iteratedDeriv 0 (fun s : ℂ ↦ ∑ i ∈ Finset.range 3, (walkMaxPmf P X Y i : ℂ) *
      ∑ j ∈ Finset.range (3 - i),
        s ^ (j + j) * (stepCdf P (X 0) (Y 0) (-(3 : ℤ) + j) : ℂ)) (-1 / 3 : ℂ) = 2 / 27 := by
    simp only [iteratedDeriv_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, hpi0, hpi_pos (by decide : 1 ≠ 0), hpi_pos (by decide : 2 ≠ 0),
      Complex.ofReal_zero, zero_mul, add_zero, Complex.ofReal_one, one_mul, Nat.sub_zero,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    rw [show (-(3 : ℤ) + 1) = -2 by norm_num, show (-(3 : ℤ) + 2) = -1 by norm_num,
      hF3, hF2, hF1]; norm_num
  exact ⟨(ℕ → ℕ) × (ℕ → ℕ), inferInstance, P, inferInstance, X, Y, hX, hY, hXY, hidX, hidY,
    hm3, hintX, hnet, hroot, hord2, heval, by rw [heval]; norm_num⟩

end RootEquations

end Papers.arxiv_2306_16897

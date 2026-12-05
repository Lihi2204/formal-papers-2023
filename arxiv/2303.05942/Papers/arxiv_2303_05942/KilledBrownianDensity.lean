module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.EuclideanExit
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Papers.arxiv_2303_05942.BrownianKernelSpectral
public import TauCeti.Probability.BrownianMotion.Filtered

import PaperLib.Probability.Diffusion.FellerDiffusion
import PaperLib.Probability.StochasticCalculus.LevyCharacterization.ExponentialMartingale
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2303_05942.FourierSineDensity
import Papers.arxiv_2303_05942.ReflectedBrownianFold

/-!
# Killed Brownian Motion Sub-Probability Transition Density (`(ee11)`)

Section 3 of Salminen and Vignat (`arXiv:2303.05942v1`, `main.tex:350-365`), establishing the
sub-probability transition density `(ee11)` of Brownian motion killed upon exiting `(-1, +1)`
via complex exponential martingales, optional stopping, and Fourier sine uniqueness, together
with nonnegativity of $p_Y(t; x, y)$ on $[-1, 1]^2$.

## Main declarations

* `Papers.«arxiv-2303.05942».killedBrownianLaw`: sub-probability distribution at time `t` of
  Brownian motion started at `x` and killed upon exiting `(-1, +1)`.
* `Papers.«arxiv-2303.05942».killedBrownian_eq_withDensity`,
  `Papers.«arxiv-2303.05942».killedBrownian_eq_withDensity_of_isBrownianReal`: transition
  density `(ee11)` for filtered pre-Brownian and everywhere-continuous Brownian motions.
* `Papers.«arxiv-2303.05942».pY_nonneg_of_mem_Icc`: nonnegativity $0 \le p_Y(t; x, y)$ on
  $[-1, 1]^2$ for $t > 0$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2303.05942v1`, Section 3,
lines 350–365: `(ee11)` at line 356).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2303_05942

/-- Sub-probability distribution at time `t : ℝ≥0` of Brownian motion started at `x : ℝ` and
killed upon exiting `(-1, +1)`. -/
def killedBrownianLaw {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ) (t : ℝ≥0) : Measure ℝ :=
  (P.restrict {ω | (t : WithTop ℝ≥0) <
      MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω}).map
    (fun ω ↦ x + W t ω)

/-- Definitional unfolding of `killedBrownianLaw`. -/
theorem killedBrownianLaw_def {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ) (t : ℝ≥0) :
    killedBrownianLaw W P x t =
      (P.restrict {ω | (t : WithTop ℝ≥0) <
        MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω}).map
        (fun ω ↦ x + W t ω) := by rfl

/-- Pointwise evaluation of `killedBrownianLaw`. -/
@[simp]
theorem killedBrownianLaw_apply {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (x : ℝ) (t : ℝ≥0) :
    killedBrownianLaw W P x t =
      (P.restrict {ω | (t : WithTop ℝ≥0) <
        MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω}).map
        (fun ω ↦ x + W t ω) := by rfl

private lemma killedBrownianLaw_integral_sin
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) (k : ℕ) :
    ∫ y, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) ∂(killedBrownianLaw W P x t) =
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * (t : ℝ)) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) := by
  have hP_prob : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  let θ : ℝ := (k + 1 : ℝ) * Real.pi / 2
  let lam : ℝ := (k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8
  let c0 : ℂ := Complex.exp (Complex.I * (θ : ℂ) * ((x + 1 : ℝ) : ℂ))
  let Z : ℝ≥0 → Ω → ℂ := fun s ω ↦ c0 * levyComplexExp θ W s ω
  have hZ_im : ∀ (s : ℝ≥0) (ω : Ω),
      (Z s ω).im = Real.exp (lam * (s : ℝ)) * Real.sin (θ * (x + W s ω + 1)) := by
    intro s ω; simp only [Z, c0, levyComplexExp_apply, ← Complex.exp_add]
    have hexp : Complex.I * (θ : ℂ) * ((x + 1 : ℝ) : ℂ) +
        (Complex.I * (θ : ℂ) * (W s ω : ℂ) + (1 / 2 : ℂ) * (θ : ℂ) ^ 2 * (s : ℂ)) =
        ((lam * (s : ℝ) : ℝ) : ℂ) + ((θ * (x + W s ω + 1) : ℝ) : ℂ) * Complex.I := by
      simp only [lam, θ]; push_cast; ring
    rw [hexp, Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_im]; ring
  let M : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Z s ω).im - (Z 0 ω).im
  have hM_eq : ∀ (s : ℝ≥0) (ω : Ω),
      M s ω = Real.exp (lam * (s : ℝ)) * Real.sin (θ * (x + W s ω + 1)) -
        Real.sin (θ * (x + W 0 ω + 1)) := fun s ω ↦ by simp [M, hZ_im]
  have hM_cont : ∀ ω, Continuous (fun s ↦ M s ω) := fun ω ↦ by
    rw [show (fun s : ℝ≥0 ↦ M s ω) = fun s : ℝ≥0 ↦
      Real.exp (lam * (s : ℝ)) * Real.sin (θ * (x + W s ω + 1)) -
        Real.sin (θ * (x + W 0 ω + 1)) from funext fun s ↦ hM_eq s ω]
    have hW_cont := hcont ω; fun_prop
  let C : ℝ≥0 := (2 * Real.exp (lam * ((t : ℝ) + 1))).toNNReal
  have hM_bdd : ∀ s ≤ t + 1, ∀ ω, |M s ω| ≤ (C : ℝ) := by
    intro s hs ω; rw [hM_eq]
    have hlam : 0 ≤ lam := by simp only [lam]; positivity
    have hs_le : (s : ℝ) ≤ (t : ℝ) + 1 := by exact_mod_cast hs
    have h1 : |Real.exp (lam * (s : ℝ)) * Real.sin (θ * (x + W s ω + 1))| ≤
        Real.exp (lam * ((t : ℝ) + 1)) := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _)).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hlam))
    have h2 : |Real.sin (θ * (x + W 0 ω + 1))| ≤ Real.exp (lam * ((t : ℝ) + 1)) :=
      (Real.abs_sin_le_one _).trans (Real.one_le_exp (by positivity))
    rw [Real.coe_toNNReal _ (by positivity)]; exact (abs_sub _ _).trans (by linarith)
  let L : ℂ →L[ℝ] ℝ :=
    { toFun := fun z ↦ (c0 * z).im, map_add' := fun _ _ ↦ by simp [mul_add]
      map_smul' := fun _ _ ↦ by simp [Complex.real_smul, mul_left_comm], cont := by fun_prop }
  have hZ_mart : Martingale (fun s ω ↦ (Z s ω).im) ℱ P := by
    have hlevy := hW.martingale_levyComplexExp θ
    refine ⟨fun s ↦ L.continuous.comp_stronglyMeasurable (hlevy.stronglyAdapted s),
      fun s u hsu ↦ ?_⟩
    filter_upwards [L.comp_condExp_comm (hlevy.integrable u), hlevy.condExp_ae_eq hsu]
      with ω h1 h2
    change P[L ∘ levyComplexExp θ W u | ℱ s] ω = L (levyComplexExp θ W s ω)
    rw [← h1, Function.comp_apply, h2]
  have hY0_meas : Measurable[ℱ 0] (fun ω ↦ (Z 0 ω).im) := by
    rw [show (fun ω ↦ (Z 0 ω).im) = fun ω ↦ Real.sin (θ * (x + W 0 ω + 1)) from
      funext fun ω ↦ by simp [hZ_im]]
    exact (by fun_prop : Measurable fun r : ℝ ↦ Real.sin (θ * (x + r + 1))).comp (hW.adapted 0)
  have hY0_sm : StronglyMeasurable[ℱ 0] (fun ω ↦ (Z 0 ω).im) := hY0_meas.stronglyMeasurable
  have hY0_int : Integrable (fun ω ↦ (Z 0 ω).im) P :=
    Integrable.of_bound (hY0_sm.mono (ℱ.le 0)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, hZ_im]; simp [Real.abs_sin_le_one])
  have hM_mart : Martingale M ℱ P := by
    refine ⟨fun s ↦ (hZ_mart.stronglyAdapted s).sub (hY0_sm.mono (ℱ.mono bot_le)),
      fun s u hsu ↦ ?_⟩
    filter_upwards [condExp_sub (hZ_mart.integrable u) hY0_int (ℱ s),
      hZ_mart.condExp_ae_eq hsu, EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le s)
        (hY0_sm.mono (ℱ.mono bot_le)) hY0_int)] with ω h1 h2 h3
    have h1' : P[M u | ℱ s] ω =
        P[fun ω' ↦ (Z u ω').im | ℱ s] ω - P[fun ω' ↦ (Z 0 ω').im | ℱ s] ω := h1
    rw [h1', h2, h3]
  let τ : Ω → WithTop ℝ≥0 :=
    MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1)
  let σ : Ω → ℝ≥0 := fun ω ↦ (min (τ ω) (t : WithTop ℝ≥0)).untopD t
  have hσ_coe : ∀ ω, (σ ω : WithTop ℝ≥0) = min (τ ω) (t : WithTop ℝ≥0) := fun ω ↦ by
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
      (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (τ ω) (t : WithTop ℝ≥0)))
    simp only [σ, ← ha]; rfl
  have hτ_st : IsStoppingTime ℱ τ := MeasureTheory.Adapted.isStoppingTime_firstExitTime
    (fun s ↦ (hW.adapted s).const_add x) (fun ω ↦ (hcont ω).const_add x) isOpen_Ioo
  have hσ_st : IsStoppingTime ℱ (fun ω ↦ (σ ω : WithTop ℝ≥0)) := by
    rw [show (fun ω ↦ (σ ω : WithTop ℝ≥0)) = fun ω ↦ min (τ ω) (t : WithTop ℝ≥0) from
      funext hσ_coe]
    exact hτ_st.min (isStoppingTime_const ℱ t)
  have host := ProbabilityTheory.integral_stopped_martingale_eq_zero hM_mart (fun _ ↦ sub_self _)
    hM_cont hM_bdd hσ_st
    (fun ω ↦ WithTop.coe_le_coe.mp ((hσ_coe ω).trans_le (min_le_right _ _)))
  let E : Set Ω := {ω | (t : WithTop ℝ≥0) < τ ω}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (MeasureTheory.measurable_firstExitTime
      (fun s ↦ ((hW.adapted s).mono (ℱ.le s) le_rfl).const_add x)
      (fun ω ↦ (hcont ω).const_add x) isOpen_Ioo)
  have hae_stop : (fun ω ↦ M (σ ω) ω) =ᵐ[P]
      fun ω ↦ E.indicator (fun ω' ↦ Real.exp (lam * (t : ℝ)) *
        Real.sin (θ * (x + W t ω' + 1))) ω - Real.sin (θ * (x + 1)) := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0
    rw [hM_eq, h0, add_zero]; congr 1
    by_cases hω : ω ∈ E
    · simp only [E, Set.mem_ofPred_eq] at hω
      rw [Set.indicator_of_mem hω, WithTop.coe_inj.mp ((hσ_coe ω).trans (min_eq_right hω.le))]
    · simp only [E, Set.mem_ofPred_eq, not_lt] at hω
      rw [Set.indicator_of_notMem (not_lt.mpr hω)]
      have hτ_lt : τ ω < ⊤ := lt_of_le_of_lt hω (WithTop.coe_lt_top t)
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hτ_lt.ne
      have hσa : σ ω = a := WithTop.coe_inj.mp ((hσ_coe ω).trans ((min_eq_left hω).trans ha.symm))
      have hfront := MeasureTheory.mem_frontier_of_firstExitTime_lt_top isOpen_Ioo
        ((hcont ω).const_add x) (by simpa [h0] using hx) hτ_lt
      change x + W ((τ ω).untopD 0) ω ∈ frontier (Set.Ioo (-1) 1) at hfront
      rw [← ha, show ((a : WithTop ℝ≥0)).untopD 0 = a from rfl, ← hσa,
        frontier_Ioo (by norm_num : (-1 : ℝ) < 1)] at hfront
      rcases hfront with hleft | hright
      · simp [hleft]
      · have harg : θ * (x + W (σ ω) ω + 1) = ((k + 1 : ℕ) : ℝ) * Real.pi := by
          rw [hright]; simp only [θ]; push_cast; ring
        rw [harg, Real.sin_nat_mul_pi, mul_zero]
  rw [integral_congr_ae hae_stop] at host
  have hadd_meas : Measurable fun ω ↦ x + W t ω :=
    measurable_const.add ((hW.adapted t).mono (ℱ.le t) le_rfl)
  have hsin_meas : Measurable fun ω ↦ Real.sin (θ * (x + W t ω + 1)) :=
    Real.continuous_sin.measurable.comp
      (measurable_const.mul (hadd_meas.add measurable_const))
  have hint_ind : Integrable
      (E.indicator (fun ω ↦ Real.exp (lam * (t : ℝ)) * Real.sin (θ * (x + W t ω + 1)))) P :=
    (Integrable.of_bound (hsin_meas.const_mul _).aestronglyMeasurable
      (Real.exp (lam * (t : ℝ))) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_nonneg _) (Real.abs_sin_le_one _))).indicator
      hE_meas
  rw [integral_sub hint_ind (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_eq_zero, integral_indicator hE_meas, integral_const_mul] at host
  have hmap :
      ∫ y, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) ∂(killedBrownianLaw W P x t) =
        ∫ ω in E, Real.sin (θ * (x + W t ω + 1)) ∂P := by
    have hmeas_sin : AEStronglyMeasurable
        (fun y : ℝ ↦ Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2))
        ((P.restrict E).map (fun ω ↦ x + W t ω)) := by fun_prop
    rw [killedBrownianLaw_apply, integral_map hadd_meas.aemeasurable hmeas_sin]
    refine setIntegral_congr_fun hE_meas fun ω _ ↦ ?_; simp only [θ]; ring_nf
  rw [hmap, show ∫ ω in E, Real.sin (θ * (x + W t ω + 1)) ∂P =
      Real.exp (-lam * (t : ℝ)) *
        (Real.exp (lam * (t : ℝ)) * ∫ ω in E, Real.sin (θ * (x + W t ω + 1)) ∂P) by
      rw [← mul_assoc, ← Real.exp_add]; simp, host]
  simp only [lam, θ]; ring_nf

private lemma continuous_pY_right (x : ℝ) {t : ℝ} (ht : 0 < t) : Continuous (pY t x) := by
  rw [show pY t x = fun y ↦ (1 / 2) * ∑' n : ℕ,
      Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) from
    funext fun y ↦ spectral_rep_KBM x y ht]
  exact continuous_const.mul (continuous_tsum (fun _ ↦ by fun_prop)
    (summable_exp_neg_lambda_mul ht) fun n y ↦
      norm_exp_neg_lambda_mul_trig_le t n (Real.abs_sin_le_one _) (Real.abs_sin_le_one _))

private lemma killedBrownianLaw_compl_Ioo_eq_zero
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (x : ℝ) (t : ℝ≥0) :
    killedBrownianLaw W P x t (Set.Ioo (-1 : ℝ) 1)ᶜ = 0 := by
  have hmeas_add : Measurable fun ω ↦ x + W t ω :=
    measurable_const.add ((hW.adapted t).mono (ℱ.le t) le_rfl)
  rw [killedBrownianLaw_apply,
    Measure.map_apply_of_aemeasurable hmeas_add.aemeasurable measurableSet_Ioo.compl,
    Measure.restrict_apply (hmeas_add measurableSet_Ioo.compl)]
  suffices hemp : (fun ω ↦ x + W t ω) ⁻¹' (Set.Ioo (-1 : ℝ) 1)ᶜ ∩
      {ω | (t : WithTop ℝ≥0) <
        MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω} = ∅ by
    rw [hemp, measure_empty]
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  exact fun hnot htτ ↦ hnot (MeasureTheory.mem_of_lt_firstExitTime htτ)

private lemma setIntegral_two_pY_mul_sin {x : ℝ} {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ∫ y in Set.Ioo (-1 : ℝ) 1,
      (2 * pY t x y) * Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) =
      Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2) := by
  have h_orth : ∀ n : ℕ,
      ∫ y in (-1 : ℝ)..1,
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) =
        if n = k then 1 else 0 := by
    intro n; by_cases hnk : n = k
    · subst hnk; simp only [ite_true]
      have hint : (fun y : ℝ ↦
          Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
            Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2)) =
          fun y : ℝ ↦ 1 / 2 - (1 / 2) *
            Real.cos (((2 * (n + 1) : ℕ) : ℝ) * Real.pi * (y + 1) / 2) := by
        ext y; simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
        have hsq : Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) ^ 2 =
            1 / 2 - Real.cos (2 * ((n : ℝ) + 1) * Real.pi * (y + 1) / 2) / 2 := by
          rw [Real.sin_sq, Real.cos_sq,
            show 2 * ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) =
              2 * ((n : ℝ) + 1) * Real.pi * (y + 1) / 2 by ring]
          ring
        rw [← sq, hsq]; ring
      rw [hint, intervalIntegral.integral_sub
          (Continuous.intervalIntegrable continuous_const (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        intervalIntegral.integral_const_mul, integral_cos_half_pi_mul_eq_zero (by omega)]
      simp; norm_num
    · simp only [hnk, ite_false]
      suffices h : ∀ a b : ℕ, a < b →
          ∫ y in (-1 : ℝ)..1,
            Real.sin ((a + 1 : ℝ) * Real.pi * (y + 1) / 2) *
              Real.sin ((b + 1 : ℝ) * Real.pi * (y + 1) / 2) = 0 by
        rcases lt_or_gt_of_ne hnk with hlt | hgt
        · exact h n k hlt
        · rw [show (fun y : ℝ ↦ Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
              Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) =
            fun y : ℝ ↦ Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) *
              Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) by ext y; ring]
          exact h k n hgt
      intro a b hab
      have hcast : ((b - a : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := Nat.cast_sub hab.le
      have hint : (fun y : ℝ ↦
          Real.sin ((a + 1 : ℝ) * Real.pi * (y + 1) / 2) *
            Real.sin ((b + 1 : ℝ) * Real.pi * (y + 1) / 2)) =
          fun y : ℝ ↦ (1 / 2) *
            (Real.cos (((b - a : ℕ) : ℝ) * Real.pi * (y + 1) / 2) -
              Real.cos (((a + b + 2 : ℕ) : ℝ) * Real.pi * (y + 1) / 2)) := by
        ext y; simp only [hcast, Nat.cast_add, Nat.cast_ofNat]
        set A : ℝ := (a + 1 : ℝ) * Real.pi * (y + 1) / 2
        set B : ℝ := (b + 1 : ℝ) * Real.pi * (y + 1) / 2
        rw [show ((b : ℝ) - (a : ℝ)) * Real.pi * (y + 1) / 2 = B - A by simp only [A, B]; ring,
          show ((a : ℝ) + (b : ℝ) + 2) * Real.pi * (y + 1) / 2 = A + B by simp only [A, B]; ring,
          Real.cos_sub, Real.cos_add]
        ring
      rw [hint, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) (-1) 1)
          (Continuous.intervalIntegrable (by fun_prop) (-1) 1),
        integral_cos_half_pi_mul_eq_zero (Nat.sub_ne_zero_of_lt hab),
        integral_cos_half_pi_mul_eq_zero (by omega)]
      ring
  have hF_eq : ∀ y : ℝ, (2 * pY t x y) * Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) =
      ∑' n : ℕ, Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
        Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
        Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) := by
    intro y
    rw [spectral_rep_KBM x y ht, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      one_mul, ← tsum_mul_right]
  rw [setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ hF_eq y]
  let F : ℕ → ℝ → ℝ := fun n y ↦
    Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2) *
      Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
      Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := fun n ↦
    (by fun_prop : Continuous (F n)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hF_sum : Summable fun n : ℕ ↦ ∫ y in Set.Ioo (-1 : ℝ) 1, ‖F n y‖ := by
    refine ((summable_exp_neg_lambda_mul ht).mul_left 2).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hb : ∀ y ∈ Set.Ioo (-1 : ℝ) 1,
        ‖F n y‖ ≤ Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) := fun y _ ↦ by
      have h1 := norm_exp_neg_lambda_mul_trig_le t n
        (Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * (x + 1) / 2))
        (Real.abs_sin_le_one ((n + 1 : ℝ) * Real.pi * (y + 1) / 2))
      dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h1
    exact (setIntegral_mono_on (hF_int n).norm (integrableOn_const (by simp))
      measurableSet_Ioo hb).trans_eq (by simp; ring)
  rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  have hterm_int : ∀ n : ℕ, ∫ y in Set.Ioo (-1 : ℝ) 1, F n y =
      if n = k then
        Real.exp (-((k + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (x + 1) / 2)
      else 0 := by
    intro n
    rw [show (fun y : ℝ ↦ F n y) = fun y : ℝ ↦
        (Real.exp (-((n + 1 : ℝ) ^ 2 * Real.pi ^ 2 / 8) * t) *
          Real.sin ((n + 1 : ℝ) * Real.pi * (x + 1) / 2)) *
        (Real.sin ((n + 1 : ℝ) * Real.pi * (y + 1) / 2) *
          Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) by ext y; simp only [F]; ring,
      integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), h_orth n]
    by_cases hnk : n = k
    · subst hnk; simp
    · simp [hnk]
  simp_rw [hterm_int]
  rw [tsum_ite_eq]

/-- **Killed Brownian motion sub-probability transition density** for any continuous
`ℱ`-adapted pre-Brownian motion `W` under `P`: for `x ∈ (-1, 1)` and `t > 0`,
`killedBrownianLaw W P x t` has density `2 * pY t x y` with respect to Lebesgue measure
restricted to `(-1, 1)`. -/
theorem killedBrownian_eq_withDensity
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    killedBrownianLaw W P x t =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pY t x y) := by
  have hP_prob : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hfin : IsFiniteMeasure (killedBrownianLaw W P x t) := by
    rw [killedBrownianLaw_apply]; infer_instance
  refine measure_eq_withDensity_of_sin_integral_eq (killedBrownianLaw W P x t)
    (killedBrownianLaw_compl_Ioo_eq_zero hW x t)
    (fun y ↦ 2 * pY t x y) (continuous_const.mul (continuous_pY_right x ht)) fun k ↦ ?_
  rw [killedBrownianLaw_integral_sin hW hcont hx t k,
    setIntegral_two_pY_mul_sin (x := x) (t := (t : ℝ)) ht k]

/-- **Killed Brownian motion sub-probability transition density** for any everywhere-continuous
Brownian motion `hW : IsBrownianReal W P` with measurable marginals. -/
theorem killedBrownian_eq_withDensity_of_isBrownianReal
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    killedBrownianLaw W P x t =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pY t x y) :=
  killedBrownian_eq_withDensity
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      fun s ↦ (hmeas s).stronglyMeasurable)
    hcont hx ht

private lemma killedBrownianLaw_eq_zero_of_notMem_Ioo
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsPreBrownianReal W P) {x : ℝ} (hx : x ∉ Set.Ioo (-1 : ℝ) 1) (t : ℝ≥0) :
    killedBrownianLaw W P x t = 0 := by
  have h0_law : P.map (W 0) = Measure.dirac (0 : ℝ) := by
    simpa [gaussianReal_zero_var] using (hW.hasLaw_eval 0).map_eq
  have hW0_ne : P {ω | W 0 ω ≠ 0} = 0 := by
    have hmeas0 : AEMeasurable (W 0) P := hW.aemeasurable 0
    have h1 := Measure.map_apply_of_aemeasurable hmeas0 (measurableSet_singleton (0 : ℝ)).compl
    rw [h0_law, Measure.dirac_apply' 0 (measurableSet_singleton (0 : ℝ)).compl] at h1
    simpa [Set.preimage, Set.mem_compl_iff, Set.mem_singleton_iff] using h1.symm
  have hsub : {ω | (t : WithTop ℝ≥0) <
      MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω} ⊆
      {ω | W 0 ω ≠ 0} := by
    intro ω hω
    by_contra hW0
    have hW0_eq : W 0 ω = 0 := not_ne_iff.mp hW0
    have hnot : x + W 0 ω ∉ Set.Ioo (-1 : ℝ) 1 := by simpa [hW0_eq] using hx
    have hle : MeasureTheory.firstExitTime (fun s ω ↦ x + W s ω) (Set.Ioo (-1) 1) ω ≤
        ((0 : ℝ≥0) : WithTop ℝ≥0) :=
      MeasureTheory.firstExitTime_le_of_notMem (r := (0 : ℝ≥0)) hnot
    have hlt : (t : WithTop ℝ≥0) < ((0 : ℝ≥0) : WithTop ℝ≥0) := lt_of_lt_of_le hω hle
    exact not_lt.mpr (WithTop.coe_le_coe.mpr (zero_le : (0 : ℝ≥0) ≤ t)) hlt
  rw [killedBrownianLaw_apply, Measure.restrict_eq_zero.mpr (measure_mono_null hsub hW0_ne),
    Measure.map_zero]

/-- Killed Brownian motion sub-probability transition density on the full closed starting interval
`x ∈ [-1, 1]` for any continuous `ℱ`-adapted pre-Brownian motion `W` under `P`. -/
theorem killedBrownian_eq_withDensity_of_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : TauCeti.Probability.IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    killedBrownianLaw W P x t =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pY t x y) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rw [killedBrownianLaw_eq_zero_of_notMem_Ioo hW.toIsPreBrownianReal (by simp) t]
    have hzero : (fun y : ℝ ↦ ENNReal.ofReal (2 * pY t (-1) y)) = 0 := by
      ext y; rw [pY_symm, pY_neg_one_right, mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hzero, withDensity_zero]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [killedBrownianLaw_eq_zero_of_notMem_Ioo hW.toIsPreBrownianReal (by simp) t]
    have hzero : (fun y : ℝ ↦ ENNReal.ofReal (2 * pY t 1 y)) = 0 := by
      ext y; rw [pY_symm, pY_one_right, mul_zero, ENNReal.ofReal_zero, Pi.zero_apply]
    rw [hzero, withDensity_zero]
  exact killedBrownian_eq_withDensity hW hcont ⟨hx_gt, hx_lt⟩ ht

/-- Killed Brownian motion sub-probability transition density on the full closed starting interval
`x ∈ [-1, 1]` for any everywhere-continuous Brownian motion `hW : IsBrownianReal W P` with
measurable marginals. -/
theorem killedBrownian_eq_withDensity_of_isBrownianReal_Icc
    {Ω : Type*} [MeasurableSpace Ω] {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsBrownianReal W P) (hmeas : ∀ t, Measurable (W t))
    (hcont : ∀ ω, Continuous (W · ω))
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) {t : ℝ≥0} (ht : 0 < t) :
    killedBrownianLaw W P x t =
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
        fun y ↦ ENNReal.ofReal (2 * pY t x y) :=
  killedBrownian_eq_withDensity_of_mem_Icc
    (hW.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
      fun s ↦ (hmeas s).stronglyMeasurable)
    hcont hx ht

/-- Nonnegativity `0 ≤ pY t x y` on the closed square `[-1, 1] × [-1, 1]` for every `t > 0`,
deduced from the sub-probability transition density `(ee11)` on canonical Wiener space. -/
theorem pY_nonneg_of_mem_Icc {t x y : ℝ} (ht : 0 < t)
    (hx : x ∈ Set.Icc (-1) 1) (hy : y ∈ Set.Icc (-1) 1) :
    0 ≤ pY t x y := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · rw [pY_symm, pY_neg_one_right]
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · rw [pY_symm, pY_one_right]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_gt
  · rw [pY_neg_one_right]
  rcases eq_or_lt_of_le hy.2 with rfl | hy_lt
  · rw [pY_one_right]
  let t' : ℝ≥0 := ⟨t, ht.le⟩
  have hW_canon : TauCeti.Probability.IsFilteredPreBrownianReal (pathFiltration ℝ)
      (fun (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦ ω s) canonicalWienerMeasure :=
    isPreBrownianReal_eval_canonicalWienerMeasure.isFilteredPreBrownianReal_natural
      fun s ↦ (continuous_eval_const s).stronglyMeasurable
  have hP_prob : IsProbabilityMeasure canonicalWienerMeasure :=
    (hW_canon.hasLaw_eval 0).isProbabilityMeasure
  have hfin : IsFiniteMeasure
      (killedBrownianLaw (fun (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦ ω s) canonicalWienerMeasure x t') := by
    rw [killedBrownianLaw_apply]; infer_instance
  have hnonneg := (continuous_nonneg_of_sin_integral_eq
    (killedBrownianLaw (fun (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) ↦ ω s) canonicalWienerMeasure x t')
    (killedBrownianLaw_compl_Ioo_eq_zero hW_canon x t')
    (fun z ↦ 2 * pY t x z) (continuous_const.mul (continuous_pY_right x ht)) fun k ↦ by
      change ∫ z, Real.sin ((k + 1 : ℝ) * Real.pi * (z + 1) / 2) ∂
          killedBrownianLaw (fun s (ω : C(ℝ≥0, ℝ)) ↦ ω s) canonicalWienerMeasure x t' =
        ∫ z in Set.Ioo (-1 : ℝ) 1,
          (2 * pY (t' : ℝ) x z) * Real.sin ((k + 1 : ℝ) * Real.pi * (z + 1) / 2)
      rw [killedBrownianLaw_integral_sin hW_canon (fun ω ↦ ω.continuous) ⟨hx_gt, hx_lt⟩ t' k,
        setIntegral_two_pY_mul_sin (x := x) (t := (t' : ℝ)) ht k]).2 y ⟨hy_gt, hy_lt⟩
  linarith

end Papers.arxiv_2303_05942

end
end

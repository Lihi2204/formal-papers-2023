module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   "An Optimal Periodic Dividend and Risk Control Problem for an Insurance Company",
   arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.Verification.FeedbackLipschitz
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Papers.arxiv_2312_17131.Verification.BarrierSDEHelpers
import Papers.arxiv_2312_17131.Verification.BrownianPoissonModel
import Papers.arxiv_2312_17131.Verification.PoissonCompensator
import Papers.arxiv_2312_17131.Verification.PoissonMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticProcess.AccessibleStopping
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Process.StochasticInterval

/-!
# Strong Existence for the Periodic Barrier SDE via Picard Iteration

This module proves strong existence of the optimal periodic-classical barrier strategy
`(u^{b_\gamma}, L^{b_\gamma}, X^{b_\gamma})` of Kelbert and Moreno-Franco
(`arXiv:2312.17131v2`) by Picard iteration on `[0, T]`, using the pathwise regularity and `L^2`
Gronwall estimates from `Verification/BarrierSDEHelpers.lean`, under standard Lean axioms.

## Main declarations

* `exists_isPeriodicBarrierStrategy`: strong existence of an admissible periodic-classical barrier
  strategy on a `P`-complete filtered Brownian--Poisson probability space.
* `exists_isPeriodicBarrierStrategy_ambientNullAugmentation`: strong existence on an arbitrary
  Brownian--Poisson probability space after passing to `ℋ.ambientNullAugmentation P`.

## Source correspondence

* `Document_5.tex` (`arXiv:2312.17131v2`): Subsection `\ref{S2.1}`,
  existence of a solution to `\eqref{SDE1}` under `\eqref{opt1}`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2312_17131

section PicardExistence

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private abbrev AdaptedLC (ℋ : Filtration ℝ≥0 mΩ) :=
  {Y : ℝ≥0 → Ω → ℝ // Adapted ℋ Y ∧ ∀ ω t, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Iio t) t}

private noncomputable def barrierA (γ : ℝ≥0) (μ η σ x bγ : ℝ) (T : ℝ≥0) : ℝ :=
  3 * ((|η| + |μ|) ^ 2 * (T : ℝ) ^ 2 + 4 * σ ^ 2 * (T : ℝ) +
    2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) * (max (x - bγ) 0) ^ 2 * (T : ℝ))

section Picard
variable {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0}
  (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
  (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
  (σ μ η x bγ : ℝ) {U : ℝ → ℝ}

private noncomputable def picardStep (hU_cont : Continuous U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) (Y₀ : AdaptedLC ℋ) :
    {Y : ℝ≥0 → Ω → ℝ // Adapted ℋ Y ∧ (∀ ω t, ContinuousWithinAt (fun s ↦ Y s ω) (Set.Iio t) t) ∧
      ∀ᵐ ω ∂P, IsGoodPoissonPath Nγ ω ∧
        Continuous (fun t ↦ hSetup.isFilteredBrownian.itoIntegral
          (fun s ω' ↦ U (Y₀.1 s ω')) t ω) ∧
        ∀ t : ℝ≥0, Y t ω = x + (∫ s in Set.Ioc 0 t, (η - (1 - U (Y₀.1 s ω)) * μ) ∂nnvolume) +
          σ * hSetup.isFilteredBrownian.itoIntegral (fun s ω' ↦ U (Y₀.1 s ω')) t ω -
          ∫ s in Set.Iio t, max (Y₀.1 s ω - bγ) 0 ∂(Nγ ω)} := by
  classical
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let hW := hSetup.isFilteredBrownian
  let uY : ℝ≥0 → Ω → ℝ := fun t ω ↦ U (Y₀.1 t ω)
  let νY : ℝ≥0 → Ω → ℝ := fun t ω ↦ max (Y₀.1 t ω - bγ) 0
  have huY_pred := isStronglyPredictable_leftContinuous_comp ℋ Y₀.2.1 Y₀.2.2 hU_cont
  have huY_bi := brownianIntegrable_of_mem_Icc P huY_pred fun t ω ↦ hU_mem (Y₀.1 t ω)
  have hex := exists_measurable_superset_of_null <| ae_iff.mp ((hSetup.ae_isGoodPoissonPath hγ).and
    ((hW.ae_continuous_itoIntegral hSetup.ae_continuous_W huY_bi).and
      (ae_eq_dividendProcess_leftRiemannPoissonIntegral hγ hSetup (ν := νY) fun ω t ↦
        ((Y₀.2.2 ω t).sub continuousWithinAt_const).max continuousWithinAt_const)))
  let N_Y := hex.choose
  let XcY : ℝ≥0 → Ω → ℝ := fun t ω ↦
    x + (∫ s in Set.Ioc 0 t, (η - (1 - uY s ω) * μ) ∂nnvolume) + σ * hW.itoIntegral uY t ω
  let JminusY : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t = 0 then 0 else liminf
    (fun k : ℕ ↦ leftRiemannPoissonIntegral Nγ νY (t * (1 - 1 / ((k : ℝ≥0) + 2))) ω) atTop
  let Y_next : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N_Y then x else XcY t ω - JminusY t ω
  have hY_good (ω) (hω : ω ∉ N_Y) : IsGoodPoissonPath Nγ ω ∧
      Continuous (fun t ↦ hW.itoIntegral uY t ω) ∧
      ∀ t : ℝ≥0, Y_next t ω = XcY t ω - ∫ s in Set.Iio t, νY s ω ∂(Nγ ω) := by
    have hω_g := not_not.mp fun hc ↦ hω (hex.choose_spec.1 hc)
    refine ⟨hω_g.1, hω_g.2.1, fun t ↦ ?_⟩; dsimp only [Y_next]; rw [ite_eq_right hω]; congr 1
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [JminusY]
    · simp only [JminusY, ite_eq_right ht0]
      refine ((tendsto_const_nhds (x := ∫ r in Set.Iio t, νY r ω ∂(Nγ ω))).congr' ?_).liminf_eq
      filter_upwards [(tendsto_mul_one_sub_nhdsLT t (pos_iff_ne_zero.mpr ht0)).eventually
        (hω_g.1.eventually_dividendProcess_nhdsLT (ν := νY) t)] with k hk
      rw [hω_g.2.2, hk]
  refine ⟨Y_next, fun t ↦ Measurable.ite (ℋ.mono bot_le _ (hComplete N_Y hex.choose_spec.2.1
      hex.choose_spec.2.2)) measurable_const ((adapted_Xc le_rfl huY_pred x η μ σ
      (hW.isStronglyPredictable_itoIntegral hSetup.ae_continuous_W
        huY_bi).isStronglyProgressive.stronglyAdapted.adapted t).sub ?_),
    fun ω t ↦ ?_, Eventually.mono (compl_mem_ae_iff.mpr hex.choose_spec.2.2) hY_good⟩
  · by_cases ht : t = 0
    · simp [JminusY, ht]
    · simp only [JminusY, ite_eq_right ht]
      exact Measurable.liminf fun k ↦ (adapted_leftRiemannPoissonIntegral hSetup
        (fun s ↦ ((Y₀.2.1 s).sub measurable_const).max measurable_const) _).mono
        (ℋ.mono (mul_le_of_le_one_right t.coe_nonneg tsub_le_self)) le_rfl
  · by_cases hω : ω ∈ N_Y
    · exact continuousWithinAt_const.congr
        (fun _ _ ↦ by dsimp only [Y_next]; rw [ite_eq_left hω])
        (by dsimp only [Y_next]; rw [ite_eq_left hω])
    · obtain ⟨hgood, hc_ito, hform⟩ := hY_good ω hω
      let Xtmp : ℝ≥0 → Ω → ℝ := fun r _ ↦ XcY r ω - dividendProcess Nγ νY r ω
      have hsub (r : ℝ≥0) := hgood.surplusLeftLimit_eq_sub_Iio (X := Xtmp) (ν := νY)
        (Xc := fun s ↦ XcY s ω) (t := r) (ω := ω) rfl
      exact (hgood.continuousWithinAt_Iio_surplusLeftLimit (X := Xtmp) (ν := νY)
        (Xc := fun r ↦ XcY r ω) (t := t) (continuous_Xc huY_pred (fun _ _ ↦ hU_mem _)
          x η μ σ hc_ito ω).continuousWithinAt (fun _ _ ↦ rfl)).congr
        (fun s _ ↦ by rw [hform s, hsub s]) (by rw [hform t, hsub t])

private lemma picardStep_bddAbove (hU_cont : Continuous U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) (Y₀ : AdaptedLC ℋ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, BddAbove ((fun t ↦
      |(picardStep hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem Y₀).1 t ω|) '' Set.Icc 0 T) :=
  (picardStep hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem Y₀).2.2.2.mono
    fun ω ⟨hgood, hc_ito, hformula⟩ ↦ by
    simpa only [hformula] using bddAbove_abs_of_continuous_sub_Iio hgood
      (continuous_Xc (isStronglyPredictable_leftContinuous_comp ℋ Y₀.2.1 Y₀.2.2 hU_cont)
        (fun _ _ ↦ hU_mem _) x η μ σ hc_ito ω) (fun s ↦ max (Y₀.1 s ω - bγ) 0) T

private lemma lintegral_sq_sSup_picardStep_sub_le {Ku : ℝ≥0} (hU_lip : LipschitzWith Ku U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) (Y₁ Y₂ : AdaptedLC ℋ) (T : ℝ≥0) {t : ℝ≥0}
    (htT : t ≤ T) :
    let P₁ := picardStep hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem Y₁
    let P₂ := picardStep hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem Y₂
    ∫⁻ ω, ENNReal.ofReal ((sSup ((fun r ↦ |P₁.1 r ω - P₂.1 r ω|) '' Set.Icc 0 t)) ^ 2) ∂P ≤
      ENNReal.ofReal (barrierC γ μ σ Ku T) *
        ∫⁻ ω, ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal ((Y₁.1 s ω - Y₂.1 s ω) ^ 2) ∂nnvolume ∂P := by
  intro P₁ P₂
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let Δu : ℝ≥0 → Ω → ℝ := fun s ω ↦ U (Y₁.1 s ω) - U (Y₂.1 s ω)
  have hu₁ := isStronglyPredictable_leftContinuous_comp ℋ Y₁.2.1 Y₁.2.2 hU_lip.continuous
  have hu₂ := isStronglyPredictable_leftContinuous_comp ℋ Y₂.2.1 Y₂.2.2 hU_lip.continuous
  have hΔu_pred : IsStronglyPredictable ℋ Δu := by
    let : MeasurableSpace (ℝ≥0 × Ω) := ℋ.predictable; exact hu₁.sub hu₂
  refine lintegral_sq_sSup_sde_diff_le hγ hSetup hΔu_pred (fun s ω ↦ (abs_sub _ _).trans (by
      linarith [abs_le_one_of_mem_Icc (hU_mem (Y₁.1 s ω)),
        abs_le_one_of_mem_Icc (hU_mem (Y₂.1 s ω))]))
    (fun s ↦ ((((Y₁.2.1 s).sub measurable_const).max measurable_const).sub
      (((Y₂.2.1 s).sub measurable_const).max measurable_const)).mono
        (ℋ.le_ambientNullAugmentation P s) le_rfl)
    (.of_forall fun ω s ↦ ((Y₁.2.2 ω s).sub continuousWithinAt_const).max continuousWithinAt_const
      |>.sub (((Y₂.2.2 ω s).sub continuousWithinAt_const).max continuousWithinAt_const)) ?_
    (.of_forall fun ω s _ ↦ by
      simpa only [Real.dist_eq, Δu] using hU_lip.dist_le_mul (Y₁.1 s ω) (Y₂.1 s ω))
    (.of_forall fun ω s _ ↦ abs_max_sub_max_le _ _ bγ)
    ((picardStep_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem Y₁ T).mp
      ((picardStep_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem Y₂ T).mono
        fun _ h2 h1 ↦ bddAbove_abs_sub h1 h2)) htT
  filter_upwards [P₁.2.2.2, P₂.2.2.2, hSetup.isFilteredBrownian.itoIntegral_sub_indist
    hSetup.ae_continuous_W (brownianIntegrable_of_mem_Icc P hu₁ fun _ _ ↦ hU_mem _)
    (brownianIntegrable_of_mem_Icc P hu₂ fun _ _ ↦ hU_mem _)] with
    ω ⟨hgood, _, hform1⟩ ⟨_, _, hform2⟩ hito_sub r _
  rw [hform1 r, hform2 r]
  exact abs_sde_diff_le hgood (hito_sub r) (integrableOn_drift hu₁ (fun _ _ ↦ hU_mem _) η μ ω r)
    (integrableOn_drift hu₂ (fun _ _ ↦ hU_mem _) η μ ω r)

private noncomputable def picardSeq (hU_cont : Continuous U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) : ℕ → AdaptedLC ℋ
  | 0 => ⟨fun _ _ ↦ x, fun _ ↦ measurable_const, fun _ _ ↦ continuousWithinAt_const⟩
  | n + 1 =>
    let r := picardStep hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem
      (picardSeq hU_cont hU_mem n)
    ⟨r.1, r.2.1, r.2.2.1⟩

private lemma picardSeq_bddAbove (hU_cont : Continuous U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, BddAbove ((fun t ↦
      |(picardSeq hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem n).1 t ω|) '' Set.Icc 0 T) :=
  match n with
  | 0 => .of_forall fun _ ↦ ⟨|x|, fun _ ⟨_, _, hr⟩ ↦ hr ▸ le_rfl⟩
  | n + 1 => picardStep_bddAbove hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem
      (picardSeq hγ hSetup hComplete σ μ η x bγ hU_cont hU_mem n) T

private lemma picardSeq_l2_bound {Ku : ℝ≥0} (hU_lip : LipschitzWith Ku U)
    (hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1) (T : ℝ≥0) (n : ℕ) {t : ℝ≥0} (htT : t ≤ T) :
    let Xm := picardSeq hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem
    ∫⁻ ω, ENNReal.ofReal
        ((sSup ((fun r ↦ |(Xm (n + 1)).1 r ω - (Xm n).1 r ω|) '' Set.Icc 0 t)) ^ 2) ∂P ≤
      ENNReal.ofReal (barrierA γ μ η σ x bγ T *
        (barrierC γ μ σ Ku T * (t : ℝ)) ^ n / (n.factorial : ℝ)) := by
  intro Xm
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let hW := hSetup.isFilteredBrownian
  have hXm_bdd (k : ℕ) : ∀ᵐ ω ∂P, BddAbove
      ((fun r ↦ |(Xm (k + 1)).1 r ω - (Xm k).1 r ω|) '' Set.Icc 0 T) :=
    (picardSeq_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem (k + 1) T).mp
      ((picardSeq_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem k T).mono
        fun _ h2 h1 ↦ bddAbove_abs_sub h1 h2)
  induction n generalizing t with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
    let u0 : ℝ≥0 → Ω → ℝ := fun _ _ ↦ U x
    have hu0_bdd : ∀ s ω, |u0 s ω| ≤ 1 := fun _ _ ↦ abs_le_one_of_mem_Icc (hU_mem x)
    have hu0_bi := brownianIntegrable_of_isStronglyPredictable_bdd (P := P)
      (show IsStronglyPredictable ℋ u0 from stronglyMeasurable_const) hu0_bdd
    let D : Ω → ℝ := fun _ ↦ (|η| + |μ|) * (T : ℝ)
    let B : Ω → ℝ := fun ω ↦ |σ| * sSup ((fun r ↦ |hW.itoIntegral u0 r ω|) '' Set.Icc 0 T)
    let J : Ω → ℝ := fun ω ↦ ∫ _ in Set.Iic T, |max (x - bγ) 0| ∂(Nγ ω)
    have hB_aem : AEMeasurable (fun ω ↦ ENNReal.ofReal (B ω ^ 2)) P :=
      (((hW.memLp_sSup_abs_itoIntegral hSetup.ae_continuous_W hu0_bi T).const_mul
        |σ|).aestronglyMeasurable.pow 2).aemeasurable.ennreal_ofReal
    have hle : ∀ᵐ ω ∂P, ∀ r ∈ Set.Icc 0 t, |(Xm 1).1 r ω - (Xm 0).1 r ω| ≤ D ω + B ω + J ω := by
      filter_upwards [(picardStep hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem
          (Xm 0)).2.2.2] with ω ⟨hgood, hc_ito, hform⟩ r hr
      have hrT : r ∈ Set.Icc 0 T := ⟨hr.1, hr.2.trans htT⟩
      let D₁ := ∫ _ in Set.Ioc 0 r, (η - (1 - U x) * μ) ∂nnvolume
      let B₁ := σ * hW.itoIntegral u0 r ω; let J₁ := ∫ _ in Set.Iio r, max (x - bγ) 0 ∂(Nγ ω)
      have hD_le : |D₁| ≤ (|η| + |μ|) * (T : ℝ) := by
        rw [show D₁ = (η - (1 - U x) * μ) * (r : ℝ) by
          simp [D₁, Measure.real_def, nnvolume_Ioc, mul_comm], abs_mul, abs_of_nonneg r.coe_nonneg]
        exact mul_le_mul (abs_drift_le (hU_mem x)) (NNReal.coe_le_coe.mpr hrT.2)
          r.coe_nonneg (by positivity)
      have hB_le : |B₁| ≤ B ω := (abs_mul _ _).trans_le <| mul_le_mul_of_nonneg_left
        (le_csSup (isCompact_Icc.image hc_ito.abs).bddAbove ⟨r, hrT, rfl⟩) (abs_nonneg σ)
      have hJ_le : |J₁| ≤ J ω := (by simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun _ : ℝ≥0 ↦ max (x - bγ) 0) :
          |J₁| ≤ ∫ _ in Set.Iio r, |max (x - bγ) 0| ∂(Nγ ω)).trans (setIntegral_mono_set
          (hgood.integrableOn_Iic _ T) (.of_forall fun _ ↦ abs_nonneg _)
          (ae_of_all _ fun _ (hs : _ < r) ↦ hs.le.trans hrT.2))
      change |(Xm 1).1 r ω - x| ≤ _; rw [show (Xm 1).1 r ω = x + D₁ + B₁ - J₁ from hform r,
        show (x + D₁ + B₁ - J₁) - x = (D₁ + B₁) - J₁ by ring]
      linarith [abs_sub (D₁ + B₁) J₁, abs_add_le D₁ B₁]
    have hD0 : ∫⁻ ω, ENNReal.ofReal (D ω ^ 2) ∂P ≤
        ENNReal.ofReal ((|η| + |μ|) ^ 2 * (T : ℝ) ^ 2) := by simp [D, mul_pow]
    have hB0 : ∫⁻ ω, ENNReal.ofReal (B ω ^ 2) ∂P ≤ ENNReal.ofReal (4 * σ ^ 2 * (T : ℝ)) := by
      rw [show (fun ω ↦ ENNReal.ofReal (B ω ^ 2)) = fun ω ↦ ENNReal.ofReal (σ ^ 2) *
          ENNReal.ofReal ((sSup ((fun r ↦ |hW.itoIntegral u0 r ω|) '' Set.Icc 0 T)) ^ 2) by
          ext ω; simp [B, mul_pow, sq_abs, ENNReal.ofReal_mul (sq_nonneg σ)],
        lintegral_const_mul' (ENNReal.ofReal (σ ^ 2)) _ ENNReal.ofReal_ne_top]
      have hu0_en : ∫⁻ ω, (∫⁻ s in Set.Ioc 0 T, ENNReal.ofReal ((u0 s ω) ^ 2) ∂nnvolume) ∂P ≤
          ENNReal.ofReal (T : ℝ) := (lintegral_mono fun ω ↦ setLIntegral_mono' measurableSet_Ioc
        fun s _ ↦ (ENNReal.ofReal_le_ofReal ((sq_abs (u0 s ω)).symm ▸ pow_le_one₀ (abs_nonneg _)
          (hu0_bdd s ω))).trans_eq ENNReal.ofReal_one).trans_eq (by simp [nnvolume_Ioc])
      refine (mul_le_mul_of_nonneg_left ((lintegral_sq_sSup_abs_itoIntegral_le hW
        hSetup.ae_continuous_W hu0_bi T).trans (mul_le_mul_of_nonneg_left hu0_en zero_le))
        zero_le).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg σ),
        ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg σ) (by norm_num))]; congr 1; ring
    have hJ0 : ∫⁻ ω, ENNReal.ofReal (J ω ^ 2) ∂P ≤ ENNReal.ofReal
        (2 * ((γ : ℝ) + (γ : ℝ) ^ 2 * (T : ℝ)) * (max (x - bγ) 0) ^ 2 * (T : ℝ)) := by
      refine (lintegral_sq_poisson_Iic_abs_le hγ hSetup (fun _ ↦ measurable_const)
        (.of_forall fun _ _ ↦ continuousWithinAt_const) T).trans_eq ?_
      simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        nnvolume_Ioc, tsub_zero, measure_univ, mul_one, ← ENNReal.ofReal_coe_nnreal]
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
      exact congrArg ENNReal.ofReal (by ring)
    refine (lintegral_sq_sSup_three_le measurable_const.aemeasurable hB_aem ((hXm_bdd 0).mono
      fun _ h ↦ h.mono (Set.image_mono (Set.Icc_subset_Icc_right htT))) hle hD0 hB0 hJ0).trans_eq ?_
    rw [barrierA, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
  | succ n ih =>
    exact (lintegral_sq_sSup_picardStep_sub_le hγ hSetup hComplete σ μ η x bγ hU_lip hU_mem
        (Xm (n + 1)) (Xm n) T htT).trans (gronwall_step_le
      (StronglyAdapted.isStronglyPredictable_of_isLeftContinuous
        (fun s ↦ (((Xm (n + 1)).2.1 s).sub ((Xm n).2.1 s)).stronglyMeasurable)
        fun ω s ↦ ((Xm (n + 1)).2.2 ω s).sub ((Xm n).2.2 ω s))
      (hXm_bdd n) (by dsimp only [barrierA]; positivity) (barrierC_nonneg γ μ σ Ku T) n ih htT)

end Picard

private lemma sum_half_pow_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ k ≤ 2 - 2 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith [show (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2) ^ k by ring]

/-- **Strong existence of a periodic-classical barrier strategy** (`\eqref{SDE3}`--`\eqref{opt1}`):
on a `P`-complete filtered Brownian--Poisson probability space with positive Poisson rate `\gamma`,
any smooth concave value candidate solving the HJB equation induces an admissible periodic-classical
barrier strategy `(u, \nu, X)` realizing `u_t = \tilde{u}^*(X_{t-})` and
`\nu_t = \max(X_{t-} - b_\gamma, 0)` simultaneously for all `t \ge 0`, `P`-almost surely. -/
theorem exists_isPeriodicBarrierStrategy {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {x : ℝ} (hx : 0 ≤ x) {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    {xγ bγ : ℝ} (hbγ : 0 ≤ bγ) (hxγ_eq : xγ = maxRetentionThreshold σ μ v) :
    ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u ν X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        u t ω = extendedOptimalRetention σ μ v (surplusLeftLimit Nγ X ν t ω) := by
  classical
  have : IsProbabilityMeasure P := (hSetup.isFilteredBrownian.hasLaw_eval 0).isProbabilityMeasure
  let U := extendedOptimalRetention σ μ v
  obtain ⟨Ku, hU_lip⟩ := lipschitzWith_extendedOptimalRetention hδ hσ hη hημ
    (NNReal.coe_pos.mpr hγ) hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne
  have hU_mem : ∀ z, U z ∈ Set.Icc (0 : ℝ) 1 :=
    extendedOptimalRetention_mem_Icc hσ (hη.trans_le hημ) hv_mono hv_conc2
  let Xm := picardSeq hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem
  let d (M n : ℕ) (ω : Ω) :=
    sSup ((fun r ↦ |(Xm (n + 1)).1 r ω - (Xm n).1 r ω|) '' Set.Icc 0 (M : ℝ≥0))
  have hd_bdd (M n : ℕ) : ∀ᵐ ω ∂P, BddAbove
      ((fun r ↦ |(Xm (n + 1)).1 r ω - (Xm n).1 r ω|) '' Set.Icc 0 (M : ℝ≥0)) :=
    (picardSeq_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem (n + 1) M).mp
      ((picardSeq_bddAbove hγ hSetup hComplete σ μ η x bγ hU_lip.continuous hU_mem n M).mono
        fun _ h2 h1 ↦ bddAbove_abs_sub h1 h2)
  have hd_aem (M n : ℕ) := aemeasurable_ofReal_sq_sSup_Icc
    (fun s ↦ ((Xm (n + 1)).2.1 s).sub ((Xm n).2.1 s))
    (.of_forall fun ω s ↦ ((Xm (n + 1)).2.2 ω s).sub ((Xm n).2.2 ω s)) M (hd_bdd M n)
  have hbc (M : ℕ) : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, d M n ω < (1 / 2 : ℝ) ^ n := by
    have hsum : ∑' n : ℕ, P {ω | (1 / 2 : ℝ) ^ n ≤ d M n ω} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ((Real.summable_pow_div_factorial
        (4 * barrierC γ μ σ Ku M * (M : ℝ))).mul_left (barrierA γ μ η σ x bγ M)).tsum_ofReal_ne_top
        (tsum_le_tsum fun n ↦ ?_)
      have h1 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (measure_mono fun _ hω ↦
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) hω 2) :
          P {ω | (1 / 2 : ℝ) ^ n ≤ d M n ω} ≤ P {ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2) ≤
            ENNReal.ofReal (d M n ω ^ 2)}) zero_le).trans ((mul_meas_ge_le_lintegral₀ (hd_aem M n)
          (ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ 2))).trans (picardSeq_l2_bound hγ hSetup hComplete
            σ μ η x bγ hU_lip hU_mem M n le_rfl))) (zero_le : 0 ≤ ENNReal.ofReal ((4 : ℝ) ^ n))
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
        show (4 : ℝ) ^ n * ((1 / 2 : ℝ) ^ 2) ^ n = 1 by rw [← mul_pow]; norm_num,
        ENNReal.ofReal_one, one_mul, ← ENNReal.ofReal_mul (by positivity)] at h1
      exact h1.trans_eq (congrArg ENNReal.ofReal (by simp only [mul_pow, NNReal.coe_natCast]; ring))
    filter_upwards [compl_mem_ae_iff.mpr (measure_limsup_atTop_eq_zero hsum)] with ω hω
    simp only [Set.mem_compl_iff, Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter,
      Set.iSup_eq_iUnion, Set.mem_iInter, Set.mem_iUnion, not_forall, not_exists] at hω
    exact eventually_atTop.mpr ⟨hω.choose, fun i hi ↦ not_le.mp (hω.choose_spec i hi)⟩
  obtain ⟨N_lim, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp
    ((hSetup.ae_isGoodPoissonPath hγ).and ((ae_all_iff.mpr hbc).and
      (ae_all_iff.mpr fun M ↦ ae_all_iff.mpr fun n ↦ hd_bdd M n))))
  let Xm_lim (t : ℝ≥0) (ω : Ω) : ℝ := if ω ∈ N_lim then x else liminf (fun n ↦ (Xm n).1 t ω) atTop
  have hXm_lim_ad : Adapted ℋ Xm_lim := fun t ↦ Measurable.ite (ℋ.mono bot_le _
    (hComplete N_lim hN_meas hN_null)) measurable_const (Measurable.liminf fun n ↦ (Xm n).2.1 t)
  have hpow2 : Tendsto (fun k : ℕ ↦ 2 * (1 / 2 : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hXm_conv (ω) (hω : ω ∉ N_lim) (M : ℕ) : ∃ N₀ : ℕ,
      (∀ r ∈ Set.Icc 0 (M : ℝ≥0), Tendsto (fun m ↦ (Xm m).1 r ω) atTop (𝓝 (Xm_lim r ω))) ∧
      (∀ n ≥ N₀, ∀ r ∈ Set.Icc 0 (M : ℝ≥0), |Xm_lim r ω - (Xm n).1 r ω| ≤ 2 * (1 / 2 : ℝ) ^ n) := by
    have hω_g := not_not.mp fun hc ↦ hω (hN_sub hc)
    obtain ⟨N₀, hN₀⟩ := (hω_g.2.1 M).exists_forall_of_atTop
    have hdiff {n m : ℕ} (hn : N₀ ≤ n) (hnm : n ≤ m) {r : ℝ≥0} (hr : r ∈ Set.Icc 0 (M : ℝ≥0)) :
        |(Xm m).1 r ω - (Xm n).1 r ω| ≤ 2 * (1 / 2 : ℝ) ^ n := by
      rw [← Finset.sum_Ico_sub (fun k ↦ (Xm k).1 r ω) hnm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦ (le_csSup
        (hω_g.2.2 M k) ⟨r, hr, rfl⟩).trans (hN₀ k (hn.trans (Finset.mem_Ico.mp hk).1)).le).trans ?_)
      rw [show ∑ k ∈ Finset.Ico n m, (1 / 2 : ℝ) ^ k = (∑ k ∈ Finset.range (m - n),
          (1 / 2 : ℝ) ^ k) * (1 / 2 : ℝ) ^ n by
        rw [← Nat.Ico_zero_eq_range, Finset.sum_mul]; simp_rw [← pow_add, add_comm _ n]
        rw [Finset.sum_Ico_add (fun k ↦ (1 / 2 : ℝ) ^ k) 0 (m - n) n, zero_add,
          Nat.sub_add_cancel hnm]]
      exact mul_le_mul_of_nonneg_right (by linarith [sum_half_pow_le (m - n),
        show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m - n) by positivity]) (by positivity)
    have htend (r) (hr : r ∈ Set.Icc 0 (M : ℝ≥0)) :
        Tendsto (fun m ↦ (Xm m).1 r ω) atTop (𝓝 (Xm_lim r ω)) := by
      obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff.mpr fun ε hε ↦ by
        obtain ⟨N₁, hN₁⟩ := (hpow2.eventually (Iio_mem_nhds (half_pos hε))).exists_forall_of_atTop
        refine ⟨max N₀ N₁, fun p hp q hq ↦ ?_⟩; rw [Real.dist_eq]
        have hlt := hN₁ (max N₀ N₁) (le_max_right N₀ N₁)
        exact (abs_sub_le _ ((Xm (max N₀ N₁)).1 r ω) _).trans_lt (by
          rw [abs_sub_comm ((Xm (max N₀ N₁)).1 r ω)]
          linarith [hdiff (le_max_left N₀ N₁) hp hr, hdiff (le_max_left N₀ N₁) hq hr])
      rwa [show Xm_lim r ω = L by dsimp only [Xm_lim]; rw [ite_eq_right hω, hL.liminf_eq]]
    exact ⟨N₀, htend, fun n hn r hr ↦ le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      ((htend r hr).sub_const ((Xm n).1 r ω)))
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hdiff hn hm hr⟩)⟩
  have hXm_lim_lc (ω t) : ContinuousWithinAt (fun s ↦ Xm_lim s ω) (Set.Iio t) t := by
    by_cases hω : ω ∈ N_lim
    · exact continuousWithinAt_const.congr (fun _ _ ↦ by dsimp only [Xm_lim]; rw [ite_eq_left hω])
        (by dsimp only [Xm_lim]; rw [ite_eq_left hω])
    · obtain ⟨N₀, _, htail⟩ := hXm_conv ω hω (⌈(t : ℝ)⌉₊ + 1)
      have htM : t ≤ ((⌈(t : ℝ)⌉₊ + 1 : ℕ) : ℝ≥0) :=
        NNReal.coe_le_coe.mp ((Nat.le_ceil (t : ℝ)).trans (by push_cast; linarith))
      rw [Metric.continuousWithinAt_iff]; intro ε hε
      obtain ⟨N₁, hN₁⟩ :=
        (hpow2.eventually (Iio_mem_nhds (by positivity : 0 < ε / 3))).exists_forall_of_atTop
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.continuousWithinAt_iff.mp ((Xm (max N₀ N₁)).2.2 ω t) (ε / 3) (by positivity)
      refine ⟨δ, hδ_pos, fun s hs hdist ↦ ?_⟩; have h2 := hδ hs hdist; rw [Real.dist_eq] at h2 ⊢
      linarith [htail (max N₀ N₁) (le_max_left _ _) s ⟨bot_le, hs.le.trans htM⟩,
        htail (max N₀ N₁) (le_max_left _ _) t ⟨bot_le, htM⟩, hN₁ (max N₀ N₁) (le_max_right _ _),
        abs_sub_le (Xm_lim s ω) ((Xm (max N₀ N₁)).1 s ω) ((Xm (max N₀ N₁)).1 t ω),
        abs_sub_le (Xm_lim s ω) ((Xm (max N₀ N₁)).1 t ω) (Xm_lim t ω),
        abs_sub_comm (Xm_lim t ω) ((Xm (max N₀ N₁)).1 t ω)]
  let u : ℝ≥0 → Ω → ℝ := fun t ω ↦ U (Xm_lim t ω)
  let ν : ℝ≥0 → Ω → ℝ := fun t ω ↦ max (Xm_lim t ω - bγ) 0; let hW := hSetup.isFilteredBrownian
  let X : ℝ≥0 → Ω → ℝ := fun t ω ↦ x + (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ) ∂nnvolume) +
    σ * hW.localItoIntegral u t ω - leftRiemannPoissonIntegral Nγ ν t ω
  have hu_pred :=
    isStronglyPredictable_leftContinuous_comp ℋ hXm_lim_ad hXm_lim_lc hU_lip.continuous
  have hu_mem : ∀ t ω, u t ω ∈ Set.Icc (0 : ℝ) 1 := fun t ω ↦ hU_mem (Xm_lim t ω)
  have hu_bi := brownianIntegrable_of_mem_Icc P hu_pred hu_mem
  have hν_ad : Adapted ℋ ν := fun t ↦ ((hXm_lim_ad t).sub measurable_const).max measurable_const
  have hν_lc : ∀ ω t, ContinuousWithinAt (fun s ↦ ν s ω) (Set.Iio t) t := fun ω t ↦
    ((hXm_lim_lc ω t).sub continuousWithinAt_const).max continuousWithinAt_const
  have hX_ad : Adapted ℋ X := fun t ↦ (adapted_Xc le_rfl hu_pred x η μ σ (fun s ↦
    (hW.isStronglyPredictable_localItoIntegral u).isStronglyProgressive.stronglyAdapted.adapted s)
    t).sub (adapted_leftRiemannPoissonIntegral hSetup hν_ad t)
  have hX_ae : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, X t ω = x + (∫ s in Set.Ioc 0 t, (η - (1 - u s ω) * μ)
      ∂nnvolume) + σ * hW.localItoIntegral u t ω - dividendProcess Nγ ν t ω :=
    (ae_eq_dividendProcess_leftRiemannPoissonIntegral hγ hSetup hν_lc).mono
      fun _ h t ↦ by simp only [X, h t]
  have hsurp_M (M : ℕ) : ∀ᵐ ω ∂P, ∀ r ≤ (M : ℝ≥0), surplusLeftLimit Nγ X ν r ω = Xm_lim r ω := by
    let un (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ U ((Xm n).1 s ω)
    let Δun (n : ℕ) : ℝ≥0 → Ω → ℝ := fun s ω ↦ u s ω - un n s ω
    have hun_pred (n : ℕ) :=
      isStronglyPredictable_leftContinuous_comp ℋ (Xm n).2.1 (Xm n).2.2 hU_lip.continuous
    have hun_bi (n : ℕ) := brownianIntegrable_of_mem_Icc P (hun_pred n) fun _ _ ↦ hU_mem _
    have hΔun_pred (n : ℕ) : IsStronglyPredictable ℋ (Δun n) := by
      let : MeasurableSpace (ℝ≥0 × Ω) := ℋ.predictable; exact hu_pred.sub (hun_pred n)
    have hΔun_bdd (n : ℕ) (s : ℝ≥0) (ω : Ω) : |Δun n s ω| ≤ 1 := abs_le.mpr ⟨by
      linarith [(hu_mem s ω).1, (hU_mem ((Xm n).1 s ω)).2], by
      linarith [(hu_mem s ω).2, (hU_mem ((Xm n).1 s ω)).1]⟩
    have hΔun_bi (n : ℕ) :=
      brownianIntegrable_of_isStronglyPredictable_bdd (P := P) (hΔun_pred n) (hΔun_bdd n)
    have hI_tend : Tendsto (fun n : ℕ ↦ ∫⁻ ω, ENNReal.ofReal
        ((sSup ((fun r ↦ |hW.itoIntegral (Δun n) r ω|) '' Set.Icc 0 (M : ℝ≥0))) ^ 2) ∂P)
        atTop (𝓝 0) := by
      let μM : Measure (ℝ≥0 × Ω) := (nnvolume.restrict (Set.Ioc 0 (M : ℝ≥0))).prod P
      have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 (M : ℝ≥0))) :=
        isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      have hfn_aesm (n : ℕ) : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ (Δun n p.1 p.2) ^ 2) μM :=
        (((hΔun_pred n).mono ℋ.predictable_le_prod).pow 2).aestronglyMeasurable
      have hfn_bd (n : ℕ) : ∀ᵐ p ∂μM, ‖(Δun n p.1 p.2) ^ 2‖ ≤ (1 : ℝ) := .of_forall fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (hΔun_bdd n p.1 p.2)
      have hdom : Tendsto (fun n ↦ ∫ p, (Δun n p.1 p.2) ^ 2 ∂μM) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = ∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂μM by simp]
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hfn_aesm
          (integrable_const 1) hfn_bd ?_
        filter_upwards [compl_mem_ae_iff.mpr (by simp [μM, Measure.prod_prod] :
            μM ((Set.Ioc 0 (M : ℝ≥0))ᶜ ×ˢ Set.univ) = 0), compl_mem_ae_iff.mpr
            (by simp [μM, Measure.prod_prod, hN_null] : μM (Set.univ ×ˢ N_lim) = 0)] with p h1 h2
        obtain ⟨_, htend_p, _⟩ := hXm_conv p.2 (fun h ↦ h2 ⟨Set.mem_univ _, h⟩) M
        simpa [Δun, u, un, U] using ((tendsto_const_nhds (x := u p.1 p.2)).sub
          (hU_lip.continuous.continuousAt.tendsto.comp (htend_p p.1 ⟨bot_le, not_lt.mp
            fun hgt ↦ h1 ⟨fun h ↦ hgt.not_ge h.2, Set.mem_univ _⟩⟩))).pow 2
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        ((ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal hdom) (Or.inr (by simp))).trans_eq
          (by simp) : Tendsto (fun n ↦ (4 : ℝ≥0∞) * ENNReal.ofReal
            (∫ p, (Δun n p.1 p.2) ^ 2 ∂μM)) atTop (𝓝 0)) (fun _ ↦ zero_le) fun n ↦ ?_
      rw [ofReal_integral_eq_lintegral_ofReal (Integrable.of_bound (hfn_aesm n) 1 (hfn_bd n))
          (.of_forall fun _ ↦ sq_nonneg _), show μM = (nnvolume.restrict _).prod P from rfl,
        lintegral_prod_symm _ (hfn_aesm n).aemeasurable.ennreal_ofReal,
        show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num]
      exact lintegral_sq_sSup_abs_itoIntegral_le hW hSetup.ae_continuous_W (hΔun_bi n) (M : ℝ≥0)
    choose nk hnk_ge hnk_le using fun k : ℕ ↦ ((hI_tend.eventually
      (Iio_mem_nhds (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ k)))).and
      (eventually_ge_atTop k)).exists
    have hnk_aem (k : ℕ) : AEMeasurable (fun ω ↦ ENNReal.ofReal ((sSup ((fun r ↦
        |hW.itoIntegral (Δun (nk k)) r ω|) '' Set.Icc 0 (M : ℝ≥0))) ^ 2)) P :=
      ((hW.memLp_sSup_abs_itoIntegral hSetup.ae_continuous_W (hΔun_bi (nk k))
        (M : ℝ≥0)).integrable_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal
    have hsum_nk := ne_top_of_le_ne_top summable_geometric_two.tsum_ofReal_ne_top
      (tsum_le_tsum fun k ↦ (hnk_ge k).le)
    rw [← lintegral_tsum hnk_aem] at hsum_nk
    have hito_lim : ∀ᵐ ω ∂P, Tendsto (fun k ↦ sSup ((fun r ↦
        |hW.itoIntegral (Δun (nk k)) r ω|) '' Set.Icc 0 (M : ℝ≥0))) atTop (𝓝 0) :=
      (ae_lt_top' (AEMeasurable.tsum hnk_aem) hsum_nk).mono fun ω hω ↦ by
        simpa using (((ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
          (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne)).congr fun k ↦
            ENNReal.toReal_ofReal (sq_nonneg _)).sqrt.congr fun k ↦ Real.sqrt_sq
          (Real.sSup_nonneg (Set.forall_mem_image.mpr fun _ _ ↦ abs_nonneg _))
    filter_upwards [compl_mem_ae_iff.mpr hN_null, hSetup.ae_isGoodPoissonPath hγ, hX_ae,
      hW.ae_continuous_itoIntegral hSetup.ae_continuous_W hu_bi,
      hW.localItoIntegral_eq_itoIntegral_indist hSetup.ae_continuous_W hu_bi,
      ae_all_iff.mpr fun m ↦ (picardStep hγ hSetup hComplete σ μ η x bγ hU_lip.continuous
        hU_mem (Xm m)).2.2.2,
      ae_all_iff.mpr fun m ↦ hW.itoIntegral_sub_indist hSetup.ae_continuous_W hu_bi (hun_bi m),
      hito_lim] with ω hω hgood hX_ω hc_ito_lim hito_eq hXm_form hito_sub hito0 r (hr : r ≤ M)
    obtain ⟨_, hconv_ω, _⟩ := hXm_conv ω hω M
    have hnk_top : Tendsto nk atTop atTop := tendsto_atTop_mono hnk_le tendsto_id
    have : IsFiniteMeasure (nnvolume.restrict (Set.Ioc 0 r)) :=
      isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
    have hdrift_tend : Tendsto (fun k ↦ ∫ s in Set.Ioc 0 r, (η - (1 - un (nk k) s ω) * μ)
        ∂nnvolume) atTop (𝓝 (∫ s in Set.Ioc 0 r, (η - (1 - u s ω) * μ) ∂nnvolume)) :=
      tendsto_integral_of_dominated_convergence (fun _ ↦ |η| + |μ|)
        (fun k ↦ (integrableOn_drift (hun_pred (nk k)) (fun _ _ ↦ hU_mem _) η μ ω
          r).aestronglyMeasurable) (integrable_const _)
        (fun _ ↦ .of_forall fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_drift_le (hU_mem _))
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ((tendsto_const_nhds.sub
          (hU_lip.continuous.continuousAt.tendsto.comp
            ((hconv_ω s ⟨hs.1.le, hs.2.trans hr⟩).comp hnk_top))).mul_const μ).const_sub η)
    have hjump_tend : Tendsto (fun k ↦ ∫ s in Set.Iio r, max ((Xm (nk k)).1 s ω - bγ) 0 ∂(Nγ ω))
        atTop (𝓝 (∫ s in Set.Iio r, ν s ω ∂(Nγ ω))) := by
      simp_rw [hgood.integral_Iio_eq_sum]
      refine Finset.induction_on (Finset.range (⌊(Nγ ω).real (Set.Ioc 0 r)⌋₊ + 1))
        tendsto_const_nhds fun j s hj ih ↦ ?_
      simp only [Finset.sum_insert hj]; refine Tendsto.add ?_ ih
      split_ifs with hlt; exacts [(((hconv_ω _ ⟨bot_le, hlt.le.trans hr⟩).comp
        hnk_top).sub_const bγ).max tendsto_const_nhds, tendsto_const_nhds]
    have hito_r_tend : Tendsto (fun k ↦ hW.itoIntegral (un (nk k)) r ω) atTop
        (𝓝 (hW.itoIntegral u r ω)) := by
      have hΔ0 : Tendsto (fun k ↦ hW.itoIntegral (Δun (nk k)) r ω) atTop (𝓝 0) :=
        Metric.tendsto_nhds.mpr fun ε hε ↦ (hito0.eventually (Iio_mem_nhds hε)).mono fun k hk ↦ by
          rw [Real.dist_eq, sub_zero]
          exact (le_csSup (isCompact_Icc.image ((hc_ito_lim.sub (hXm_form (nk k)).2.1).congr
            fun s ↦ (hito_sub (nk k) s).symm).abs).bddAbove ⟨r, ⟨bot_le, hr⟩, rfl⟩).trans_lt hk
      simpa using (tendsto_const_nhds.sub hΔ0).congr fun k ↦ by
        have hsub_k := hito_sub (nk k) r
        change hW.itoIntegral (Δun (nk k)) r ω =
          hW.itoIntegral u r ω - hW.itoIntegral (un (nk k)) r ω at hsub_k; linarith
    have hrhs_tend : Tendsto (fun k ↦ (Xm (nk k + 1)).1 r ω) atTop
        (𝓝 (surplusLeftLimit Nγ X ν r ω)) := by
      rw [hgood.surplusLeftLimit_eq_sub_Iio (Xc := fun s ↦ x + (∫ q in Set.Ioc 0 s,
          (η - (1 - u q ω) * μ) ∂nnvolume) + σ * hW.itoIntegral u s ω)
          (by rw [hX_ω r, hito_eq r]),
        show (fun k ↦ (Xm (nk k + 1)).1 r ω) = fun k ↦ x + (∫ s in Set.Ioc 0 r,
          (η - (1 - un (nk k) s ω) * μ) ∂nnvolume) + σ * hW.itoIntegral (un (nk k)) r ω -
          ∫ s in Set.Iio r, max ((Xm (nk k)).1 s ω - bγ) 0 ∂(Nγ ω)
          from funext fun k ↦ (hXm_form (nk k)).2.2 r]
      exact ((tendsto_const_nhds.add hdrift_tend).add
        (tendsto_const_nhds.mul hito_r_tend)).sub hjump_tend
    exact tendsto_nhds_unique hrhs_tend
      ((hconv_ω r ⟨bot_le, hr⟩).comp (tendsto_atTop_mono (fun k ↦ Nat.le_succ (nk k)) hnk_top))
  have hsurp_eq : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, surplusLeftLimit Nγ X ν t ω = Xm_lim t ω :=
    (ae_all_iff.mpr hsurp_M).mono fun _ hM t ↦ let ⟨M, hM_ge⟩ := exists_nat_ge t; hM M t hM_ge
  have hAdm : IsAdmissibleStrategy ℋ W Nγ P σ μ η x u ν X := by
    have hu_loc := locallyBrownianIntegrable_of_isStronglyPredictable_mem_Icc ℋ P hu_pred hu_mem
    refine ⟨hu_pred, hu_mem, hν_ad, hν_lc, fun _ _ ↦ le_max_right _ _, ⟨hW, hX_ad, hX_ae⟩, ?_⟩
    filter_upwards [hSetup.ae_isGoodPoissonPath hγ, hX_ae,
      hW.ae_continuous_localItoIntegral hSetup.ae_continuous_W hu_loc,
      hW.localItoIntegral_zero_time_ae_eq hSetup.ae_continuous_W hu_loc, hsurp_eq]
      with ω hgood hX_ω hc_loc hloc0 hsurp t ht_ruin
    have hnn_surp : 0 ≤ surplusLeftLimit Nγ X ν t ω := by
      let Xc := fun s ↦ x + (∫ r in Set.Ioc 0 s, (η - (1 - u r ω) * μ) ∂nnvolume) +
        σ * hW.localItoIntegral u s ω
      rcases eq_or_ne t 0 with rfl | ht0
      · rw [hgood.surplusLeftLimit_eq_sub_Iio (Xc := Xc) (hX_ω 0)]
        have hloc_z : hW.localItoIntegral u 0 ω = 0 := hloc0; simpa [Xc, hloc_z] using hx
      · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
        refine ge_of_tendsto' ((hgood.tendsto_surplus_nhdsLT (Xc := Xc) (continuous_Xc hu_pred
            hu_mem x η μ σ hc_loc ω).continuousWithinAt (fun s _ ↦ hX_ω s)).comp
            (tendsto_mul_one_sub_nhdsLT t ht_pos)) fun k ↦
          nonneg_of_lt_ruinTime (mul_pos ht_pos (tsub_pos_of_lt ((div_lt_one (by positivity :
            (0 : ℝ≥0) < (k : ℝ≥0) + 2)).mpr (by exact_mod_cast (by omega : 1 < k + 2)))))
            ((WithTop.coe_lt_coe.mpr (mul_lt_of_lt_one_right ht_pos
              (tsub_lt_self zero_lt_one (by positivity)))).trans_le ht_ruin)
    rw [hsurp t] at hnn_surp ⊢; exact max_le (sub_le_self _ hbγ) hnn_surp
  refine ⟨u, ν, X, ⟨hAdm, ?_, hsurp_eq.mono fun _ hsurp t ↦ by rw [hsurp t]⟩,
    hsurp_eq.mono fun _ hsurp t ↦ by rw [hsurp t]⟩
  filter_upwards [hsurp_eq] with ω hsurp t ht_pos
  rw [hsurp t, hxγ_eq]; exact extendedOptimalRetention_eq_of_pos σ μ v (hsurp t ▸ ht_pos)

/-- **Strong existence of a periodic-classical barrier strategy on the ambient null augmentation**:
for an arbitrary (possibly incomplete) filtered Brownian--Poisson setup, passing to
`ℋ.ambientNullAugmentation P` yields an admissible periodic-classical barrier strategy. -/
theorem exists_isPeriodicBarrierStrategy_ambientNullAugmentation
    {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {Nγ : Ω → Measure ℝ≥0}
    {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω} (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ)
    {x : ℝ} (hx : 0 ≤ x) {v : ℝ → ℝ} (hv_hjb : isHjbSolution δ σ μ η (γ : ℝ) v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    {xγ bγ : ℝ} (hbγ : 0 ≤ bγ) (hxγ_eq : xγ = maxRetentionThreshold σ μ v) :
    ∃ u ν X, IsPeriodicBarrierStrategy (ℋ.ambientNullAugmentation P) W Nγ P
        σ μ η x v xγ bγ u ν X ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
        u t ω = extendedOptimalRetention σ μ v (surplusLeftLimit Nγ X ν t ω) :=
  exists_isPeriodicBarrierStrategy hγ hSetup.ambientNullAugmentation
    (fun _ hAm hA0 ↦ ℋ.measurableSet_ambientNullAugmentation_of_null P 0 hAm hA0)
    hδ hσ hη hημ hx hv_hjb hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne hbγ hxγ_eq

end PicardExistence

end Papers.arxiv_2312_17131

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Muttenthaler, Robert A. Vandermeulen,
   Qiuyi Zhang, Thomas Unterthiner, Klaus-Robert Müller, "Set Learning for Accurate and
   Calibrated Models", arXiv:2307.02245 (v1), https://arxiv.org/abs/2307.02245v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Relative Cross-Entropy and Calibration

Formalizes the relative cross-entropy scoring rule from Section 4 and Appendix D of Muttenthaler
et al., *Set Learning for Accurate and Calibrated Models* (`arXiv:2307.02245v1`), together with:

1. Nonnegativity of relative cross-entropy for underconfident hard labels.
2. Vanishing expected relative cross-entropy for perfectly calibrated predictors.
3. Positive, negative, and calibrated-predictor witnesses verifying non-vacuity.

## Main declarations

- `Papers.arxiv_2307_02245.relativeCrossEntropy`: `EReal`-valued `RC(P, Q) = H(P, Q) - H(Q)`.
- `Papers.arxiv_2307_02245.relativeCrossEntropyReal`: real-valued formula on
  `P.support ⊆ Q.support`.
- `Papers.arxiv_2307_02245.hardRelativeCrossEntropyReal`: `RC(y, Q) = -log Q(y) - H(Q)`.
- `Papers.arxiv_2307_02245.relativeCrossEntropy_pure_left_nonneg`,
  `Papers.arxiv_2307_02245.hardRelativeCrossEntropyReal_nonneg`.
- `Papers.arxiv_2307_02245.IsCalibratedPredictor`,
  `Papers.arxiv_2307_02245.integral_hardRelativeCrossEntropyReal_eq_zero`,
  `Papers.arxiv_2307_02245.pmf_expected_hardRelativeCrossEntropyReal_eq_zero`.

## Source correspondence

- Definition 1, Lemma 1, Lemma 2,
  and Appendix D in `main.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2307_02245

section DefinitionAndHardLabel

/-- Relative cross-entropy `RC(P, Q) = H(P, Q) - H(Q)` in `EReal`. On a
finite type `C`, `pmfShannonEntropy Q` is finite (`≤ log |C|`), so the difference is always
well-defined. -/
def relativeCrossEntropy {C : Type*} (P Q : PMF C) : EReal :=
  (InformationTheory.pmfCrossEntropy P Q : EReal) - (InformationTheory.pmfShannonEntropy Q : EReal)

/-- Definitional unfolding of `relativeCrossEntropy`. -/
lemma relativeCrossEntropy_def {C : Type*} (P Q : PMF C) :
    relativeCrossEntropy P Q =
      (InformationTheory.pmfCrossEntropy P Q : EReal) -
        (InformationTheory.pmfShannonEntropy Q : EReal) := rfl

/-- Real-valued relative cross-entropy `RC(P, Q) = ∑ c, -P(c) log Q(c) - H(Q)`. Callers guard
zero-probability targets via `P.support ⊆ Q.support` (or `Q y ≠ 0` for hard labels). -/
def relativeCrossEntropyReal {C : Type*} [Fintype C] (P Q : PMF C) : ℝ :=
  (∑ c : C, -(P c).toReal * Real.log (Q c).toReal) - InformationTheory.pmfShannonEntropyReal Q

/-- Definitional unfolding of `relativeCrossEntropyReal`. -/
lemma relativeCrossEntropyReal_def {C : Type*} [Fintype C] (P Q : PMF C) :
    relativeCrossEntropyReal P Q =
      (∑ c : C, -(P c).toReal * Real.log (Q c).toReal) -
        InformationTheory.pmfShannonEntropyReal Q := rfl

/-- Hard-label relative cross-entropy `RC(y, Q) = -log Q(y) - H(Q)`. -/
def hardRelativeCrossEntropyReal {C : Type*} [Fintype C] (y : C) (Q : PMF C) : ℝ :=
  -Real.log (Q y).toReal - InformationTheory.pmfShannonEntropyReal Q

/-- Definitional unfolding of `hardRelativeCrossEntropyReal`. -/
lemma hardRelativeCrossEntropyReal_def {C : Type*} [Fintype C] (y : C) (Q : PMF C) :
    hardRelativeCrossEntropyReal y Q =
      -Real.log (Q y).toReal - InformationTheory.pmfShannonEntropyReal Q := rfl

@[simp, grind =]
lemma relativeCrossEntropyReal_pure_left {C : Type*} [Fintype C] (y : C) (Q : PMF C) :
    relativeCrossEntropyReal (PMF.pure y) Q = hardRelativeCrossEntropyReal y Q := by
  classical
  rw [relativeCrossEntropyReal_def, hardRelativeCrossEntropyReal_def,
    Finset.sum_eq_single y (fun c _ hcy ↦ by simp [PMF.pure_apply, hcy])
      (fun hy ↦ absurd (Finset.mem_univ y) hy)]
  simp [PMF.pure_apply]

/-- When `P.support ⊆ Q.support`, `relativeCrossEntropy P Q` coerces from
`relativeCrossEntropyReal P Q`. -/
theorem relativeCrossEntropy_eq_of_support_subset {C : Type*} [Fintype C] {P Q : PMF C}
    (hsub : P.support ⊆ Q.support) :
    relativeCrossEntropy P Q = ((relativeCrossEntropyReal P Q : ℝ) : EReal) := by
  rw [relativeCrossEntropy_def, InformationTheory.pmfCrossEntropy_fintype hsub,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal]
  have hce_nn : 0 ≤ ∑ c : C, -(P c).toReal * Real.log (Q c).toReal := by
    refine Finset.sum_nonneg fun c _ ↦ ?_
    by_cases hpc : P c = 0
    · simp [hpc]
    · have hqc : Q c ≠ 0 := hsub ((P.mem_support_iff c).mpr hpc)
      have hq_pos : 0 < (Q c).toReal := ENNReal.toReal_pos hqc (Q.apply_ne_top c)
      have hq_le : (Q c).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one c)
      nlinarith [ENNReal.toReal_nonneg (a := P c), Real.log_nonpos hq_pos.le hq_le]
  have hsh_nn : 0 ≤ InformationTheory.pmfShannonEntropyReal Q :=
    InformationTheory.pmfShannonEntropyReal_nonneg Q
  rw [EReal.coe_ennreal_ofReal, max_eq_left hce_nn,
    EReal.coe_ennreal_ofReal, max_eq_left hsh_nn, ← EReal.coe_sub, relativeCrossEntropyReal_def]

/-- When `Q y = 0`, `relativeCrossEntropy (PMF.pure y) Q = ⊤`. -/
theorem relativeCrossEntropy_pure_left_eq_top_of_eq_zero {C : Type*} [Finite C]
    {y : C} {Q : PMF C} (hy : Q y = 0) :
    relativeCrossEntropy (PMF.pure y) Q = ⊤ := by
  let _ : Fintype C := Fintype.ofFinite C
  rw [relativeCrossEntropy_def, InformationTheory.pmfCrossEntropy_pure_left, hy, ENNReal.log_zero,
    EReal.neg_bot, EReal.toENNReal_top, EReal.coe_ennreal_top,
    InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal,
    EReal.coe_ennreal_ofReal, max_eq_left (InformationTheory.pmfShannonEntropyReal_nonneg Q)]
  exact EReal.top_sub_coe _

private lemma sum_toReal_erase_eq {C : Type*} [Fintype C] [DecidableEq C] {y : C} (Q : PMF C) :
    ∑ j ∈ Finset.univ.erase y, (Q j).toReal = 1 - (Q y).toReal := by
  have hsum : ∑ j : C, (Q j).toReal = 1 := PMF.sum_toReal_eq_one Q
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (Q j).toReal) (Finset.mem_univ y)] at hsum
  linarith

/-- Lemma 1, real-valued form: for a hard label `y` and positive
predicted probability `Q y ≠ 0`, if `Q y ≤ 1 / |C|`, then `RC(y, Q) ≥ 0`. -/
theorem hardRelativeCrossEntropyReal_nonneg {C : Type*} [Fintype C] (y : C) (Q : PMF C)
    (hy_pos : Q y ≠ 0) (hy_le : (Q y).toReal ≤ (Fintype.card C : ℝ)⁻¹) :
    0 ≤ hardRelativeCrossEntropyReal y Q := by
  classical
  have hcard_pos : 0 < Fintype.card C := Fintype.card_pos_iff.mpr ⟨y⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hcard_pos) with h1 | h2
  · have _ : Subsingleton C := Fintype.card_le_one_iff_subsingleton.mp h1.symm.le
    have hQ : Q = PMF.pure y := by
      ext c
      rw [Subsingleton.elim c y, PMF.pure_apply]
      simp only [↓reduceIte]
      have hs := Q.tsum_coe
      rw [tsum_eq_single y (fun x hx ↦ absurd (Subsingleton.elim x y) hx)] at hs
      exact hs
    rw [hQ, hardRelativeCrossEntropyReal_def, PMF.pure_apply,
      InformationTheory.pmfShannonEntropyReal_pure]
    simp
  · set q : ℝ := (Q y).toReal
    have hq_pos : 0 < q := ENNReal.toReal_pos hy_pos (Q.apply_ne_top y)
    have hC_ge2 : (2 : ℝ) ≤ Fintype.card C := by exact_mod_cast h2
    have hC_pos : (0 : ℝ) < Fintype.card C := by linarith
    have hCm1_pos : (0 : ℝ) < (Fintype.card C : ℝ) - 1 := by linarith
    set α : ℝ := 1 - q
    have hq_le_half : q ≤ 2⁻¹ := le_trans hy_le (by
      rw [inv_le_inv₀ hC_pos (by norm_num)]
      exact hC_ge2)
    have hα_pos : 0 < α := by linarith
    have hsum_off : ∑ j ∈ Finset.univ.erase y, (Q j).toReal = α := sum_toReal_erase_eq Q
    let Qoff : PMF {j : C // j ≠ y} :=
      PMF.ofFintype (fun j ↦ ENNReal.ofReal ((Q j.1).toReal / α)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ div_nonneg ENNReal.toReal_nonneg hα_pos.le)]
        have hsub :
            ∑ j : {j : C // j ≠ y}, (Q j.1).toReal / α =
              (∑ j ∈ Finset.univ.erase y, (Q j).toReal) / α := by
          rw [← Finset.sum_div]
          congr 1
          exact (Finset.sum_subtype (p := fun j : C ↦ j ≠ y) (Finset.univ.erase y)
            (fun _ ↦ by simp) (fun j ↦ (Q j).toReal)).symm
        rw [hsub, hsum_off, div_self hα_pos.ne', ENNReal.ofReal_one])
    have hcard_sub : Fintype.card {j : C // j ≠ y} = Fintype.card C - 1 := by
      rw [Fintype.card_subtype_compl]
      simp [Fintype.card_unique]
    have hmax_ent : InformationTheory.pmfShannonEntropyReal Qoff ≤
        Real.log ((Fintype.card C : ℝ) - 1) := by
      have hle := InformationTheory.pmfShannonEntropyReal_le_log_card Qoff
      rw [hcard_sub, Nat.cast_sub (by omega), Nat.cast_one] at hle
      exact hle
    have hent_off_eq :
        InformationTheory.pmfShannonEntropyReal Qoff =
          α⁻¹ * (∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal) + Real.log α := by
      rw [InformationTheory.pmfShannonEntropyReal_def]
      have hterm : ∀ j : {j : C // j ≠ y},
          Real.negMulLog (Qoff j).toReal =
            α⁻¹ * (Real.negMulLog (Q j.1).toReal + (Q j.1).toReal * Real.log α) := fun j ↦ by
        have hQoff : (Qoff j).toReal = (Q j.1).toReal / α := by
          simp [Qoff, ENNReal.toReal_ofReal (div_nonneg ENNReal.toReal_nonneg hα_pos.le)]
        rw [hQoff]
        by_cases hp0 : (Q j.1).toReal = 0
        · simp [hp0]
        · have hp_pos : 0 < (Q j.1).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hp0)
          simp only [Real.negMulLog, Real.log_div hp_pos.ne' hα_pos.ne']
          field_simp [hα_pos.ne']
          ring
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
      have hsum1 :
          ∑ j : {j : C // j ≠ y}, Real.negMulLog (Q j.1).toReal =
            ∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal :=
        (Finset.sum_subtype (p := fun j : C ↦ j ≠ y) (Finset.univ.erase y)
          (fun _ ↦ by simp) (fun j ↦ Real.negMulLog (Q j).toReal)).symm
      have hsum2 :
          ∑ j : {j : C // j ≠ y}, (Q j.1).toReal * Real.log α = α * Real.log α := by
        rw [← Finset.sum_mul,
          (Finset.sum_subtype (p := fun j : C ↦ j ≠ y) (Finset.univ.erase y)
            (fun _ ↦ by simp) (fun j ↦ (Q j).toReal)).symm,
          hsum_off]
      rw [hsum1, hsum2, mul_add, inv_mul_cancel_left₀ hα_pos.ne']
    have hoff_bound :
        ∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal ≤
          α * (Real.log ((Fintype.card C : ℝ) - 1) - Real.log α) := by
      rw [hent_off_eq] at hmax_ent
      have h1 : α⁻¹ * (∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal) ≤
          Real.log ((Fintype.card C : ℝ) - 1) - Real.log α := by linarith
      calc
        ∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal
            = α * (α⁻¹ * (∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal)) := by
              rw [mul_inv_cancel_left₀ hα_pos.ne']
        _ ≤ α * (Real.log ((Fintype.card C : ℝ) - 1) - Real.log α) :=
              mul_le_mul_of_nonneg_left h1 hα_pos.le
    have hsplit :
        InformationTheory.pmfShannonEntropyReal Q =
          Real.negMulLog q + ∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal := by
      rw [InformationTheory.pmfShannonEntropyReal_def,
        ← Finset.add_sum_erase Finset.univ (fun j ↦ Real.negMulLog (Q j).toReal)
          (Finset.mem_univ y)]
    have hrc_eq :
        hardRelativeCrossEntropyReal y Q =
          -α * Real.log q - ∑ j ∈ Finset.univ.erase y, Real.negMulLog (Q j).toReal := by
      rw [hardRelativeCrossEntropyReal_def, hsplit, Real.negMulLog]
      dsimp only [α]
      ring
    have hratio : q ≤ α / ((Fintype.card C : ℝ) - 1) := by
      rw [le_div_iff₀ hCm1_pos]
      have hqC : q * (Fintype.card C : ℝ) ≤ 1 := by
        calc
          q * (Fintype.card C : ℝ) ≤ (Fintype.card C : ℝ)⁻¹ * (Fintype.card C : ℝ) :=
            mul_le_mul_of_nonneg_right hy_le hC_pos.le
          _ = 1 := inv_mul_cancel₀ hC_pos.ne'
      dsimp only [α]
      linarith
    have hlog_le : Real.log q ≤ Real.log α - Real.log ((Fintype.card C : ℝ) - 1) := by
      rw [← Real.log_div hα_pos.ne' hCm1_pos.ne']
      exact Real.log_le_log hq_pos hratio
    rw [hrc_eq]
    have hmul : α * (Real.log ((Fintype.card C : ℝ) - 1) - Real.log α) ≤ -α * Real.log q := by
      have : Real.log ((Fintype.card C : ℝ) - 1) - Real.log α ≤ -Real.log q := by linarith
      calc
        α * (Real.log ((Fintype.card C : ℝ) - 1) - Real.log α) ≤ α * (-Real.log q) :=
          mul_le_mul_of_nonneg_left this hα_pos.le
        _ = -α * Real.log q := by ring
    linarith

/-- Lemma 1, unconditional `EReal` form: for any hard label `y` and any
`Q : PMF C` (including `Q y = 0`), if `(Q y).toReal ≤ 1 / |C|`, then `0 ≤ RC(y, Q)`. -/
theorem relativeCrossEntropy_pure_left_nonneg {C : Type*} [Fintype C] (y : C) (Q : PMF C)
    (hy_le : (Q y).toReal ≤ (Fintype.card C : ℝ)⁻¹) :
    (0 : EReal) ≤ relativeCrossEntropy (PMF.pure y) Q := by
  by_cases hqy : Q y = 0
  · rw [relativeCrossEntropy_pure_left_eq_top_of_eq_zero hqy]
    exact le_top
  · have hsub : (PMF.pure y).support ⊆ Q.support := by
      intro c hc
      rw [PMF.support_pure, Set.mem_singleton_iff] at hc
      rcases hc with rfl
      exact (Q.mem_support_iff c).mpr hqy
    rw [relativeCrossEntropy_eq_of_support_subset hsub, relativeCrossEntropyReal_pure_left]
    exact EReal.coe_nonneg.mpr (hardRelativeCrossEntropyReal_nonneg y Q hqy hy_le)

end DefinitionAndHardLabel

section PerfectCalibration

variable {X C : Type*}

/-- Predicted probability vector `(yHat x c).toReal` in `C → ℝ`. -/
def predProbVec (yHat : X → PMF C) (x : X) : C → ℝ :=
  fun c ↦ (yHat x c).toReal

/-- Definitional unfolding of `predProbVec`. -/
lemma predProbVec_def (yHat : X → PMF C) (x : X) :
    predProbVec yHat x = fun c ↦ (yHat x c).toReal := rfl

/-- A predictor `yHat : X → PMF C` is perfectly calibrated with respect to a joint probability
measure `μ` on `X × C` (, `\mathbb{E}[e_y \mid \hat{y}(x) = p] = p`)
if `predProbVec yHat` is measurable and on every measurable fiber `{z | predProbVec yHat z.1 ∈ A}`,
the joint probability of `{z.2 = c}` equals the integral of `(yHat z.1 c).toReal`. -/
structure IsCalibratedPredictor [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    (μ : Measure (X × C)) (yHat : X → PMF C) : Prop where
  /-- Measurability of the predicted probability vector map. -/
  measurable_predProb : Measurable (predProbVec yHat)
  /-- Calibration identity `𝔼[e_y | yHat(x)] = yHat(x)`. -/
  measureReal_inter_eq_setIntegral :
    ∀ (A : Set (C → ℝ)), MeasurableSet A → ∀ c : C,
      μ.real ((fun z : X × C ↦ predProbVec yHat z.1) ⁻¹' A ∩ Prod.snd ⁻¹' {c}) =
        ∫ z in (fun z : X × C ↦ predProbVec yHat z.1) ⁻¹' A, (yHat z.1 c).toReal ∂μ

private lemma measurable_neg_log_prob [MeasurableSpace X] [Finite C] [MeasurableSpace C]
    [MeasurableSingletonClass C] {yHat : X → PMF C} (hm : Measurable (predProbVec yHat)) :
    Measurable (fun z : X × C ↦ -Real.log (yHat z.1 z.2).toReal) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hterm : ∀ c : C,
      Measurable (fun z : X × C ↦
        if z.2 = c then -Real.log (predProbVec yHat z.1 c) else 0) := fun c ↦
    Measurable.ite (measurable_snd (measurableSet_singleton c))
      (Real.measurable_log.neg.comp ((measurable_pi_apply c).comp (hm.comp measurable_fst)))
      measurable_const
  have heq : (fun z : X × C ↦ -Real.log (yHat z.1 z.2).toReal) =
      fun z : X × C ↦ ∑ c : C, if z.2 = c then -Real.log (predProbVec yHat z.1 c) else 0 := by
    ext z
    simp [predProbVec_def]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun c _ ↦ hterm c

private lemma measurable_entropy_pred [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    {yHat : X → PMF C} (hm : Measurable (predProbVec yHat)) :
    Measurable (fun z : X × C ↦ InformationTheory.pmfShannonEntropyReal (yHat z.1)) := by
  have heq : (fun z : X × C ↦ InformationTheory.pmfShannonEntropyReal (yHat z.1)) =
      fun z : X × C ↦ ∑ c : C, Real.negMulLog (predProbVec yHat z.1 c) := by
    ext z
    simp [InformationTheory.pmfShannonEntropyReal_def, predProbVec_def]
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun c _ ↦
    Real.continuous_negMulLog.measurable.comp
      ((measurable_pi_apply c).comp (hm.comp measurable_fst))

private lemma neg_log_prob_nonneg (Q : PMF C) (c : C) :
    0 ≤ -Real.log (Q c).toReal := by
  by_cases hc : Q c = 0
  · simp [hc]
  · exact neg_nonneg.mpr (Real.log_nonpos ENNReal.toReal_nonneg
      (ENNReal.toReal_mono ENNReal.one_ne_top (Q.coe_le_one c)))

private lemma map_restrict_eq_withDensity [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × C)} [IsProbabilityMeasure μ]
    {yHat : X → PMF C} (hcal : IsCalibratedPredictor μ yHat) (c : C) :
    (μ.restrict (Prod.snd ⁻¹' {c})).map (fun z : X × C ↦ predProbVec yHat z.1) =
      (μ.map (fun z : X × C ↦ predProbVec yHat z.1)).withDensity
        (fun p : C → ℝ ↦ ENNReal.ofReal (p c)) := by
  let φ : X × C → C → ℝ := fun z ↦ predProbVec yHat z.1
  have hφ : Measurable φ := hcal.measurable_predProb.comp measurable_fst
  ext A hA
  have hs_meas : MeasurableSet (φ ⁻¹' A) := hφ hA
  have hmap_lhs := setLIntegral_map (f := fun p : C → ℝ ↦ ENNReal.ofReal (p c)) (g := φ)
    (s := A) (μ := μ) hA (ENNReal.measurable_ofReal.comp (measurable_pi_apply c)) hφ
  rw [Measure.map_apply hφ hA, Measure.restrict_apply hs_meas, withDensity_apply _ hA, hmap_lhs]
  have hmeas_c : Measurable (fun z : X × C ↦ (yHat z.1 c).toReal) :=
    (measurable_pi_apply c).comp hφ
  have hint_c : IntegrableOn (fun z : X × C ↦ (yHat z.1 c).toReal) (φ ⁻¹' A) μ := by
    refine Integrable.integrableOn ?_
    exact Integrable.of_bound hmeas_c.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.toReal_mono ENNReal.one_ne_top ((yHat z.1).coe_le_one c))
  rw [← ofReal_measureReal (measure_ne_top μ _),
    hcal.measureReal_inter_eq_setIntegral A hA c,
    ofReal_integral_eq_lintegral_ofReal hint_c
      (Filter.Eventually.of_forall fun z ↦ ENNReal.toReal_nonneg)]
  rfl

/-- Under `IsCalibratedPredictor μ yHat`, any outcome assigned zero predicted probability has
`μ`-measure zero. -/
theorem measure_pred_eq_zero_of_isCalibrated [MeasurableSpace X] [Fintype C] [MeasurableSpace C]
    {μ : Measure (X × C)} [IsProbabilityMeasure μ]
    {yHat : X → PMF C} (hcal : IsCalibratedPredictor μ yHat) :
    μ {z : X × C | yHat z.1 z.2 = 0} = 0 := by
  let φ : X × C → C → ℝ := fun z ↦ predProbVec yHat z.1
  have hφ : Measurable φ := hcal.measurable_predProb.comp measurable_fst
  have hzero_c : ∀ c : C, μ (φ ⁻¹' {p : C → ℝ | p c = 0} ∩ Prod.snd ⁻¹' {c}) = 0 := fun c ↦ by
    have hZc : MeasurableSet ({p : C → ℝ | p c = 0}) :=
      (measurable_pi_apply c) (measurableSet_singleton 0)
    have hmap := map_restrict_eq_withDensity hcal c
    have h1 := congrArg (fun m ↦ m {p : C → ℝ | p c = 0}) hmap
    rw [Measure.map_apply hφ hZc, Measure.restrict_apply (hφ hZc), withDensity_apply _ hZc] at h1
    rw [h1]
    refine setLIntegral_eq_zero hZc fun p hp ↦ ?_
    simp [Set.mem_ofPred_eq.mp hp]
  have hsub : {z : X × C | yHat z.1 z.2 = 0} ⊆
      ⋃ c : C, (φ ⁻¹' {p : C → ℝ | p c = 0} ∩ Prod.snd ⁻¹' {c}) := by
    intro z hz
    refine Set.mem_iUnion.mpr ⟨z.2, ?_, rfl⟩
    change (yHat z.1 z.2).toReal = 0
    simp [Set.mem_ofPred_eq.mp hz]
  exact measure_mono_null hsub (measure_iUnion_null hzero_c)

/-- Lemma 2: for any joint probability measure `μ` and any perfectly
calibrated predictor `yHat`, `hardRelativeCrossEntropyReal` is `μ`-integrable and has expected
value `0`. -/
theorem integral_hardRelativeCrossEntropyReal_eq_zero [MeasurableSpace X] [Fintype C]
    [MeasurableSpace C] [MeasurableSingletonClass C]
    {μ : Measure (X × C)} [IsProbabilityMeasure μ]
    {yHat : X → PMF C} (hcal : IsCalibratedPredictor μ yHat) :
    Integrable (fun z : X × C ↦ hardRelativeCrossEntropyReal z.2 (yHat z.1)) μ ∧
      ∫ z : X × C, hardRelativeCrossEntropyReal z.2 (yHat z.1) ∂μ = 0 := by
  let φ : X × C → C → ℝ := fun z ↦ predProbVec yHat z.1
  have hφ : Measurable φ := hcal.measurable_predProb.comp measurable_fst
  have hmeas_ce : Measurable (fun z : X × C ↦ -Real.log (yHat z.1 z.2).toReal) :=
    measurable_neg_log_prob hcal.measurable_predProb
  have hmeas_ent :
      Measurable (fun z : X × C ↦ InformationTheory.pmfShannonEntropyReal (yHat z.1)) :=
    measurable_entropy_pred hcal.measurable_predProb
  have hlint_ce :
      (∫⁻ z : X × C, ENNReal.ofReal (-Real.log (yHat z.1 z.2).toReal) ∂μ) =
        ∫⁻ z : X × C,
          ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal (yHat z.1)) ∂μ := by
    have hpart : (Finset.univ : Finset C).sum (fun c ↦
        ∫⁻ z in Prod.snd ⁻¹' {c}, ENNReal.ofReal (-Real.log (yHat z.1 c).toReal) ∂μ) =
        ∫⁻ z : X × C, ENNReal.ofReal (-Real.log (yHat z.1 z.2).toReal) ∂μ := by
      have hdisj : Pairwise (fun c₁ c₂ : C ↦
          Disjoint (Prod.snd ⁻¹' ({c₁} : Set C) : Set (X × C)) (Prod.snd ⁻¹' {c₂})) := by
        intro c₁ c₂ hne
        rw [Set.disjoint_left]
        intro z hz₁ hz₂
        exact hne (hz₁.symm.trans hz₂)
      have hcov : (⋃ c : C, (Prod.snd ⁻¹' {c} : Set (X × C))) = Set.univ := by
        ext z; simp
      rw [← setLIntegral_univ, ← hcov,
        lintegral_iUnion (fun c ↦ measurable_snd (measurableSet_singleton c)) hdisj,
        tsum_fintype]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      refine setLIntegral_congr_fun (measurable_snd (measurableSet_singleton c)) ?_
      intro z hz
      have hzc : z.2 = c := hz
      dsimp only
      rw [hzc]
    have hterm : ∀ c : C,
        (∫⁻ z in Prod.snd ⁻¹' {c}, ENNReal.ofReal (-Real.log (yHat z.1 c).toReal) ∂μ) =
          ∫⁻ z : X × C, ENNReal.ofReal (Real.negMulLog (yHat z.1 c).toReal) ∂μ := by
      intro c
      have hm1 : Measurable (fun p : C → ℝ ↦ ENNReal.ofReal (p c)) :=
        ENNReal.measurable_ofReal.comp (measurable_pi_apply c)
      have hm2 : Measurable (fun p : C → ℝ ↦ ENNReal.ofReal (-Real.log (p c))) :=
        Real.measurable_log.neg.ennreal_ofReal.comp (measurable_pi_apply c)
      have hLHS :
          (∫⁻ z in Prod.snd ⁻¹' {c}, ENNReal.ofReal (-Real.log (yHat z.1 c).toReal) ∂μ) =
            ∫⁻ p : C → ℝ, ENNReal.ofReal (-Real.log (p c))
              ∂((μ.restrict (Prod.snd ⁻¹' {c})).map φ) := by
        symm
        exact lintegral_map hm2 hφ
      have hWD := lintegral_withDensity_eq_lintegral_mul
        (μ.map φ) hm1 hm2
      have hMap := lintegral_map (μ := μ) (hm1.mul hm2) hφ
      rw [hLHS, map_restrict_eq_withDensity hcal c, hWD, hMap]
      refine lintegral_congr fun z ↦ ?_
      dsimp only [Pi.mul_apply, φ, predProbVec_def]
      by_cases hc : yHat z.1 c = 0
      · simp [hc]
      · have hpos : 0 < (yHat z.1 c).toReal := ENNReal.toReal_pos hc (PMF.apply_ne_top _ c)
        rw [← ENNReal.ofReal_mul hpos.le]
        congr 1
        rw [Real.negMulLog]
        ring
    rw [← hpart]
    simp_rw [hterm]
    rw [← lintegral_finsetSum (s := Finset.univ)
      (f := fun c (z : X × C) ↦ ENNReal.ofReal (Real.negMulLog (yHat z.1 c).toReal))
      fun c _ ↦ Real.continuous_negMulLog.measurable.ennreal_ofReal.comp
        ((measurable_pi_apply c).comp hφ)]
    refine lintegral_congr fun z ↦ ?_
    rw [InformationTheory.pmfShannonEntropyReal_def,
      ENNReal.ofReal_sum_of_nonneg fun c _ ↦
        Real.negMulLog_nonneg ENNReal.toReal_nonneg
          (ENNReal.toReal_mono ENNReal.one_ne_top ((yHat z.1).coe_le_one c))]
  have hbound_ent :
      (∫⁻ z : X × C, ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal (yHat z.1)) ∂μ) ≤
        ENNReal.ofReal (Real.log (Fintype.card C)) := by
    calc
      (∫⁻ z : X × C, ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal (yHat z.1)) ∂μ)
          ≤ ∫⁻ _z : X × C, ENNReal.ofReal (Real.log (Fintype.card C)) ∂μ :=
            lintegral_mono fun z ↦
              ENNReal.ofReal_le_ofReal (InformationTheory.pmfShannonEntropyReal_le_log_card _)
      _ = ENNReal.ofReal (Real.log (Fintype.card C)) := by simp
  have hfin_ent :
      (∫⁻ z : X × C, ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal (yHat z.1)) ∂μ) <
        ⊤ := lt_of_le_of_lt hbound_ent ENNReal.ofReal_lt_top
  have hfin_ce :
      (∫⁻ z : X × C, ENNReal.ofReal (-Real.log (yHat z.1 z.2).toReal) ∂μ) < ⊤ := by
    rw [hlint_ce]
    exact hfin_ent
  have hint_ce : Integrable (fun z : X × C ↦ -Real.log (yHat z.1 z.2).toReal) μ :=
    ⟨hmeas_ce.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun z : X × C ↦ ‖-Real.log (yHat z.1 z.2).toReal‖ₑ) =
          fun z ↦ ENNReal.ofReal (-Real.log (yHat z.1 z.2).toReal) := by
        ext z
        exact Real.eNorm_eq_ofReal (neg_log_prob_nonneg (yHat z.1) z.2)
      rw [heq]
      exact hfin_ce⟩
  have hint_ent :
      Integrable (fun z : X × C ↦ InformationTheory.pmfShannonEntropyReal (yHat z.1)) μ :=
    ⟨hmeas_ent.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun z : X × C ↦ ‖InformationTheory.pmfShannonEntropyReal (yHat z.1)‖ₑ) =
          fun z ↦ ENNReal.ofReal (InformationTheory.pmfShannonEntropyReal (yHat z.1)) := by
        ext z
        exact Real.eNorm_eq_ofReal (InformationTheory.pmfShannonEntropyReal_nonneg _)
      rw [heq]
      exact hfin_ent⟩
  refine ⟨hint_ce.sub hint_ent, ?_⟩
  have h_eq :
      (∫ z : X × C, -Real.log (yHat z.1 z.2).toReal ∂μ) =
        ∫ z : X × C, InformationTheory.pmfShannonEntropyReal (yHat z.1) ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all μ fun z ↦ neg_log_prob_nonneg (yHat z.1) z.2)
        hmeas_ce.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all μ fun z ↦ InformationTheory.pmfShannonEntropyReal_nonneg _)
        hmeas_ent.aestronglyMeasurable,
      hlint_ce]
  have hsub_eq :
      (fun z : X × C ↦ hardRelativeCrossEntropyReal z.2 (yHat z.1)) =
        fun z : X × C ↦
          (-Real.log (yHat z.1 z.2).toReal) -
            InformationTheory.pmfShannonEntropyReal (yHat z.1) := rfl
  rw [hsub_eq, integral_sub hint_ce hint_ent, h_eq, sub_self]

/-- Finite-dataset `PMF` specialization of `IsCalibratedPredictor`: if `D : PMF (X × C)` has
empirical conditional probability `p c` on every fiber `predProbVec yHat x = p`, then `yHat` is
calibrated under `D.toMeasure` (with discrete `⊤` σ-algebra on `X` and `C`). -/
theorem isCalibratedPredictor_of_pmf [Fintype C] (D : PMF (X × C)) (yHat : X → PMF C)
    (hcal : ∀ (p : C → ℝ) (c : C),
      (∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
          (fun w ↦ (D w).toReal) z) =
        p c * ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p}).indicator
          (fun w ↦ (D w).toReal) z) :
    @IsCalibratedPredictor X C ⊤ _ ⊤
      (@PMF.toMeasure (X × C) (@Prod.instMeasurableSpace X C ⊤ ⊤) D) yHat := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace C := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  let μ : Measure (X × C) := D.toMeasure
  have hφ : Measurable (fun z : X × C ↦ predProbVec yHat z.1) :=
    (measurable_from_top (f := predProbVec yHat)).comp measurable_fst
  refine ⟨measurable_from_top, fun A hA c ↦ ?_⟩
  have hL :
      μ.real ((fun z : X × C ↦ predProbVec yHat z.1) ⁻¹' A ∩ Prod.snd ⁻¹' {c}) =
        ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator
          (fun w ↦ (D w).toReal) z := by
    rw [Measure.real]
    dsimp only [μ]
    rw [D.toMeasure_apply
      (MeasurableSet.inter (hφ hA) (measurable_snd (measurableSet_singleton c)))]
    have hts :
        (∑' z : X × C,
          (((fun z : X × C ↦ predProbVec yHat z.1) ⁻¹' A ∩ Prod.snd ⁻¹' {c}).indicator D z)) =
          ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator D z := rfl
    rw [hts, ENNReal.tsum_toReal_eq fun z ↦ by
      by_cases hz : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}
      · simp [Set.indicator_of_mem hz, PMF.apply_ne_top]
      · simp [Set.indicator_of_notMem hz]]
    refine tsum_congr fun z ↦ ?_
    by_cases hz : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  have hR :
      (∫ z in (fun z : X × C ↦ predProbVec yHat z.1) ⁻¹' A, (yHat z.1 c).toReal ∂μ) =
        ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
          (fun w ↦ (yHat w.1 c).toReal * (D w).toReal) z := by
    have hmeas_ind : Measurable (fun z : X × C ↦
        ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator (fun w ↦ (yHat w.1 c).toReal) z) :=
      Measurable.indicator ((measurable_pi_apply c).comp hφ) (hφ hA)
    have hint : Integrable (fun z : X × C ↦
        ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator (fun w ↦ (yHat w.1 c).toReal) z) μ :=
      Integrable.of_bound hmeas_ind.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A}
          · rw [Set.indicator_of_mem hz, Real.norm_of_nonneg ENNReal.toReal_nonneg]
            exact ENNReal.toReal_mono ENNReal.one_ne_top ((yHat z.1).coe_le_one c)
          · simp [Set.indicator_of_notMem hz])
    rw [← integral_indicator (hφ hA)]
    change (∫ z : X × C, ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
      (fun w ↦ (yHat w.1 c).toReal) z ∂D.toMeasure) = _
    rw [PMF.integral_eq_tsum D _ hint]
    refine tsum_congr fun z ↦ ?_
    by_cases hz : predProbVec yHat z.1 ∈ A
    · have hzm : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A} := hz
      simp [Set.indicator_of_mem hzm, mul_comm]
    · have hzm : z ∉ {w : X × C | predProbVec yHat w.1 ∈ A} := hz
      simp [Set.indicator_of_notMem hzm]
  rw [hL, hR]
  have hf_sum : Summable (fun z : X × C ↦ (D z).toReal) := by
    have hnn : ∀ z : X × C, 0 ≤ (D z).toReal := fun _ ↦ ENNReal.toReal_nonneg
    refine summable_of_sum_le (c := 1) hnn fun s ↦ ?_
    have h1 : (∑ z ∈ s, D z) ≤ ∑' z : X × C, D z := sum_le_tsum s
    have hle1 : (∑ z ∈ s, D z) ≤ 1 := h1.trans_eq D.tsum_coe
    rw [← ENNReal.toReal_sum (fun z _ ↦ PMF.apply_ne_top D z)]
    exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
  have hS1 : Summable (fun z : X × C ↦
      ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator
        (fun w ↦ (D w).toReal) z) :=
    hf_sum.of_nonneg_of_le (fun z ↦ Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) z)
      (fun z ↦ by
        by_cases hz : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}
        · simp [Set.indicator_of_mem hz]
        · simp [Set.indicator_of_notMem hz, ENNReal.toReal_nonneg])
  have hS2 : Summable (fun z : X × C ↦
      ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
        (fun w ↦ (yHat w.1 c).toReal * (D w).toReal) z) :=
    hf_sum.of_nonneg_of_le
      (fun z ↦ Set.indicator_nonneg
        (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) z)
      (fun z ↦ by
        by_cases hz : z ∈ {w : X × C | predProbVec yHat w.1 ∈ A}
        · rw [Set.indicator_of_mem hz]
          exact mul_le_of_le_one_left ENNReal.toReal_nonneg
            (ENNReal.toReal_mono ENNReal.one_ne_top ((yHat z.1).coe_le_one c))
        · rw [Set.indicator_of_notMem hz]
          exact ENNReal.toReal_nonneg)
  let g : X × C → C → ℝ := fun z ↦ predProbVec yHat z.1
  rw [← (hS1.hasSum.tsum_fiberwise g).tsum_eq, ← (hS2.hasSum.tsum_fiberwise g).tsum_eq]
  refine tsum_congr fun p ↦ ?_
  by_cases hpA : p ∈ A
  · have h1 :
        (∑' z : g ⁻¹' {p},
          ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator
            (fun w ↦ (D w).toReal) z.1) =
        ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
          (fun w ↦ (D w).toReal) z := by
      have heq :
          (∑' z : g ⁻¹' {p},
            ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator
              (fun w ↦ (D w).toReal) z.1) =
          ∑' z : g ⁻¹' {p},
            ({w : X × C | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
              (fun w ↦ (D w).toReal) z.1 := by
        refine tsum_congr fun z ↦ ?_
        have hgz : predProbVec yHat z.1.1 = p := z.2
        by_cases hzc : z.1.2 = c <;> simp [hgz, hpA, hzc]
      rw [heq, tsum_subtype (g ⁻¹' {p}) fun x ↦
        ({w : X × C | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
          (fun w ↦ (D w).toReal) x]
      refine tsum_congr fun z ↦ ?_
      by_cases hgz : g z = p
      · have hzm : z ∈ g ⁻¹' {p} := hgz
        simp [Set.indicator_of_mem hzm]
      · have hzm : z ∉ g ⁻¹' {p} := hgz
        have hz1 : predProbVec yHat z.1 ≠ p := hgz
        simp [Set.indicator_of_notMem hzm, hz1]
    have h2 :
        (∑' z : g ⁻¹' {p},
          ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
            (fun w ↦ (yHat w.1 c).toReal * (D w).toReal) z.1) =
        p c * ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p}).indicator
          (fun w ↦ (D w).toReal) z := by
      have heq :
          (∑' z : g ⁻¹' {p},
            ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
              (fun w ↦ (yHat w.1 c).toReal * (D w).toReal) z.1) =
          p c * ∑' z : g ⁻¹' {p}, (D z.1).toReal := by
        rw [← tsum_mul_left]
        refine tsum_congr fun z ↦ ?_
        have hgz : predProbVec yHat z.1.1 = p := z.2
        have hpc : (yHat z.1.1 c).toReal = p c := congrFun hgz c
        simp [hgz, hpA, hpc]
      rw [heq]
      congr 1
      rw [tsum_subtype (g ⁻¹' {p}) fun x ↦ (D x).toReal]
      refine tsum_congr fun z ↦ ?_
      by_cases hgz : g z = p
      · have hzm : z ∈ g ⁻¹' {p} := hgz
        have hz1 : predProbVec yHat z.1 = p := hgz
        simp [Set.indicator_of_mem hzm, hz1]
      · have hzm : z ∉ g ⁻¹' {p} := hgz
        have hz1 : predProbVec yHat z.1 ≠ p := hgz
        simp [Set.indicator_of_notMem hzm, hz1]
    rw [h1, h2, hcal p c]
  · have h1 :
        (∑' z : g ⁻¹' {p},
          ({w : X × C | predProbVec yHat w.1 ∈ A ∧ w.2 = c}).indicator
            (fun w ↦ (D w).toReal) z.1) = 0 := by
      refine (tsum_congr fun z ↦ ?_).trans tsum_zero
      have hgz : predProbVec yHat z.1.1 = p := z.2
      simp [hgz, hpA]
    have h2 :
        (∑' z : g ⁻¹' {p},
          ({w : X × C | predProbVec yHat w.1 ∈ A}).indicator
            (fun w ↦ (yHat w.1 c).toReal * (D w).toReal) z.1) = 0 := by
      refine (tsum_congr fun z ↦ ?_).trans tsum_zero
      have hgz : predProbVec yHat z.1.1 = p := z.2
      simp [hgz, hpA]
    rw [h1, h2]

/-- Finite-dataset `PMF` specialization of Lemma 2: under empirical
calibration, `∑' z, (D z).toReal * hardRelativeCrossEntropyReal z.2 (yHat z.1) = 0`. -/
theorem pmf_expected_hardRelativeCrossEntropyReal_eq_zero [Fintype C]
    (D : PMF (X × C)) (yHat : X → PMF C)
    (hcal : ∀ (p : C → ℝ) (c : C),
      (∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
          (fun w ↦ (D w).toReal) z) =
        p c * ∑' z : X × C, ({w : X × C | predProbVec yHat w.1 = p}).indicator
          (fun w ↦ (D w).toReal) z) :
    ∑' z : X × C, (D z).toReal * hardRelativeCrossEntropyReal z.2 (yHat z.1) = 0 := by
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace C := ⊤
  let _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSingletonClass C := ⟨fun _ ↦ trivial⟩
  have hcalM := isCalibratedPredictor_of_pmf D yHat hcal
  obtain ⟨hint, hzero⟩ := integral_hardRelativeCrossEntropyReal_eq_zero hcalM
  rw [PMF.integral_eq_tsum D _ hint] at hzero
  simpa [smul_eq_mul] using hzero

end PerfectCalibration

section Witnesses

/-- Nontrivial binary witness demonstrating both signs of `hardRelativeCrossEntropyReal` (positive
for an underconfident wrong prediction `Q 0 ≤ 1/2`, strictly negative for a confident right
prediction `Q 0 > 1/2`) and a nontrivial calibrated predictor on `Bool × Fin 2`. -/
theorem exists_nontrivial_rc_sign_and_calibrated_witness :
    ∃ (Q : PMF (Fin 2)) (D : PMF (Bool × Fin 2)) (yHat : Bool → PMF (Fin 2)),
      0 < hardRelativeCrossEntropyReal 1 Q ∧
      hardRelativeCrossEntropyReal 0 Q < 0 ∧
      (∀ (p : Fin 2 → ℝ) (c : Fin 2),
        (∑' z : Bool × Fin 2, ({w : Bool × Fin 2 | predProbVec yHat w.1 = p ∧ w.2 = c}).indicator
            (fun w ↦ (D w).toReal) z) =
          p c * ∑' z : Bool × Fin 2, ({w : Bool × Fin 2 | predProbVec yHat w.1 = p}).indicator
            (fun w ↦ (D w).toReal) z) := by
  let Q : PMF (Fin 2) := PMF.ofFintype
    (fun i : Fin 2 ↦ if i = 0 then ENNReal.ofReal (3 / 4 : ℝ) else ENNReal.ofReal (1 / 4 : ℝ)) (by
      rw [Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      norm_num)
  let D : PMF (Bool × Fin 2) := PMF.ofFintype
    (fun z : Bool × Fin 2 ↦ if z.1 = true then
      (if z.2 = 0 then ENNReal.ofReal (3 / 8 : ℝ) else ENNReal.ofReal (1 / 8 : ℝ)) else
      (if z.2 = 0 then ENNReal.ofReal (1 / 4 : ℝ) else ENNReal.ofReal (1 / 4 : ℝ))) (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 8) (by norm_num : (0 : ℝ) ≤ 1 / 8),
        ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      rw [← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 3 / 8 + 1 / 8)
        (by norm_num : (0 : ℝ) ≤ 1 / 4 + 1 / 4)]
      norm_num)
  let yHat : Bool → PMF (Fin 2) := fun b ↦ if b then Q else PMF.uniformFintype (Fin 2)
  have hQ0 : (Q 0).toReal = 3 / 4 := by
    simp only [Q, PMF.ofFintype_apply, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by norm_num)
  have hQ1 : (Q 1).toReal = 1 / 4 := by
    simp only [Q, PMF.ofFintype_apply, Fin.isValue, one_ne_zero, ↓reduceIte]
    exact ENNReal.toReal_ofReal (by norm_num)
  refine ⟨Q, D, yHat, ?_, ?_, ?_⟩
  · rw [hardRelativeCrossEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      Fin.sum_univ_two, hQ0, hQ1]
    simp only [Real.negMulLog]
    have hlog : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · rw [hardRelativeCrossEntropyReal_def, InformationTheory.pmfShannonEntropyReal_def,
      Fin.sum_univ_two, hQ0, hQ1]
    simp only [Real.negMulLog]
    have hlog : Real.log (1 / 4 : ℝ) < Real.log (3 / 4 : ℝ) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  · intro p c
    rw [tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_two, Fin.sum_univ_two]
    have hpT : predProbVec yHat true = ![3 / 4, 1 / 4] := by
      ext i
      fin_cases i
      · simp [predProbVec, yHat, hQ0]
      · simp [predProbVec, yHat, hQ1]
    have hpF : predProbVec yHat false = ![1 / 2, 1 / 2] := by
      ext i
      fin_cases i <;> simp [predProbVec, yHat, PMF.uniformFintype_apply]
    have hne : predProbVec yHat true ≠ predProbVec yHat false := by
      rw [hpT, hpF]
      intro h
      have := congrFun h 0
      norm_num at this
    have hD_t0 : (D (true, 0)).toReal = 3 / 8 := by
      simp only [D, PMF.ofFintype_apply, ↓reduceIte]
      exact ENNReal.toReal_ofReal (by norm_num)
    have hD_t1 : (D (true, 1)).toReal = 1 / 8 := by
      simp only [D, PMF.ofFintype_apply, ↓reduceIte, Fin.isValue, one_ne_zero]
      exact ENNReal.toReal_ofReal (by norm_num)
    have hD_f0 : (D (false, 0)).toReal = 1 / 4 := by
      simp only [D, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte]
      exact ENNReal.toReal_ofReal (by norm_num)
    have hD_f1 : (D (false, 1)).toReal = 1 / 4 := by
      simp only [D, PMF.ofFintype_apply, Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_ne_zero]
      exact ENNReal.toReal_ofReal (by norm_num)
    by_cases h1 : predProbVec yHat true = p <;> by_cases h2 : predProbVec yHat false = p
    · exact absurd (h1.trans h2.symm) hne
    · subst h1
      fin_cases c <;>
        simp [Set.indicator, h2, hD_t0, hD_t1, predProbVec, yHat, hQ0, hQ1] <;> norm_num
    · subst h2
      fin_cases c <;>
        simp [Set.indicator, h1, hD_f0, hD_f1, predProbVec, yHat, PMF.uniformFintype_apply] <;>
        norm_num
    · simp [Set.indicator, h1, h2]

end Witnesses

end Papers.arxiv_2307_02245

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Mutual-Information Generalization Bounds for Interpolating Learning Rules

Formalizes Section 4 of Manoj and Srebro (`arXiv:2302.07263v1`):
strict sub-unity error for interpolating rules on `m ≥ 1` samples, the agnostic mutual-information
and description-length generalization guarantee (, Eq.
`\eqref{eq:from41}`), and the random-label-noise mutual-information, binary-KL, and strong-Pinsker
guarantees (, Parts `\eqref{eq:wellA}` and `\eqref{eq:wellB}`).

## Main declarations
* `popError_lt_one_of_measure_preimage_ne_zero`, `ruleError_lt_one_of_isInterpolatingRule`,
  `one_sub_ruleError_pos_of_isInterpolatingRule`
* `mutualInfoRV_id_le_expected_length`, `neg_log_one_sub_ruleError_le_mutualInfoRV`,
  `agnostic_gen_mi`, `ruleError_le_one_sub_two_rpow`
* `expectedDisagreement`, `expectedDisagreement_pos_of_pos`,
  `expectedDisagreement_lt_one_of_lt_one`, `condMutualInfoRV_label_eq_binEntropy`,
  `binaryKL_le_mutualInfoRV_input`, `mutual_info_uc_kl`, `abs_expectedDisagreement_sub_le`,
  `abs_ruleError_sub_ellSamp_le`, `mutual_info_uc_error`

## Source correspondence
`paper_generalization.tex` (,
, , , ,
, , , ,
, , , `arXiv:2302.07263v1`).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2302_07263

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal

variable {D : Measure ((ℕ → Bool) × Bool)}

/-! ### 1. Countable output support and strict error bounds for interpolating rules -/

section StrictRuleError

private lemma IsInterpolatingRule.measurable {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (h : IsInterpolatingRule D A) : Measurable A :=
  (isInterpolatingRule_iff.1 h).1

private lemma IsInterpolatingRule.ae_interpolates {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (h : IsInterpolatingRule D A) :
    ∀ᵐ S ∂(iidSampleMeasure D m), Interpolates S (A S) := (isInterpolatingRule_iff.1 h).2

private lemma measurable_sample_input {m : ℕ} (i : Fin m) :
    Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).1) :=
  measurable_fst.comp (measurable_pi_apply i)

private lemma measurable_sample_label {m : ℕ} (i : Fin m) :
    Measurable (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i).2) :=
  measurable_snd.comp (measurable_pi_apply i)

private lemma isProbabilityMeasure_map_of_measurable {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] (P : Measure Ω) [IsProbabilityMeasure P] {f : Ω → α} (hf : Measurable f) :
    IsProbabilityMeasure (P.map f) :=
  (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance

private lemma measurable_uncurry_of_countable_right {α γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [Countable γ] [MeasurableSingletonClass γ] [MeasurableSpace δ]
    {g : α → γ → δ} (hg : ∀ c : γ, Measurable fun a : α ↦ g a c) :
    Measurable fun p : α × γ ↦ g p.1 p.2 := fun s hs ↦ by
  rw [show (fun p : α × γ ↦ g p.1 p.2) ⁻¹' s = ⋃ c : γ, ((fun a ↦ g a c) ⁻¹' s) ×ˢ {c} by
    ext ⟨a, c⟩; simp]
  exact MeasurableSet.iUnion fun c ↦ (hg c hs).prod (measurableSet_singleton c)

private lemma integrable_and_integral_log_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f) (c₁ c₂ : ℝ) (hc₁ : 0 < c₁)
    (hmem : ∀ ω, f ω ∈ Icc c₁ c₂) :
    Integrable (fun ω ↦ Real.log (f ω)) P ∧
      ∫ ω, Real.log (f ω) ∂P ≤ Real.log (∫ ω, f ω ∂P) := by
  have hf_int : Integrable f P := Integrable.of_bound hf.aestronglyMeasurable c₂
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hc₁.le.trans (hmem ω).1)]; exact (hmem ω).2)
  have hlog_int : Integrable (fun ω ↦ Real.log (f ω)) P :=
    Integrable.of_bound (Real.measurable_log.comp hf).aestronglyMeasurable
      (max |Real.log c₁| |Real.log c₂|) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_le]
        have h1 := Real.log_le_log hc₁ (hmem ω).1
        have h2 := Real.log_le_log (lt_of_lt_of_le hc₁ (hmem ω).1) (hmem ω).2
        exact ⟨by linarith [neg_abs_le (Real.log c₁), le_max_left |Real.log c₁| |Real.log c₂|],
          by linarith [le_abs_self (Real.log c₂), le_max_right |Real.log c₁| |Real.log c₂|]⟩)
  refine ⟨hlog_int, ?_⟩
  set μ : ℝ := ∫ ω, f ω ∂P
  have hμ : 0 < μ := by
    have hle := integral_mono (integrable_const c₁) hf_int fun ω ↦ (hmem ω).1
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle; linarith
  have hsub_int : Integrable (fun ω ↦ Real.log μ + f ω / μ) P :=
    (integrable_const (Real.log μ)).add (hf_int.div_const μ)
  have hlin_int : Integrable (fun ω ↦ Real.log μ + f ω / μ - 1) P :=
    hsub_int.sub (integrable_const (1 : ℝ))
  have hle : ∫ ω, Real.log (f ω) ∂P ≤ ∫ ω, (Real.log μ + f ω / μ - 1) ∂P :=
    integral_mono hlog_int hlin_int fun ω ↦ by
      have h := Real.log_le_sub_one_of_pos (div_pos (lt_of_lt_of_le hc₁ (hmem ω).1) hμ)
      rw [Real.log_div (lt_of_lt_of_le hc₁ (hmem ω).1).ne' hμ.ne'] at h; linarith
  refine hle.trans_eq ?_
  rw [integral_sub hsub_int (integrable_const (1 : ℝ)),
    integral_add (integrable_const (Real.log μ)) (hf_int.div_const μ),
    integral_div, div_self hμ.ne']
  simp

private lemma measurableSet_evalProgBool_agree (w : List Bool) :
    MeasurableSet {xy : (ℕ → Bool) × Bool | evalProgBool w xy.1 = xy.2} :=
  (((measurable_evalProgBool w).comp measurable_fst).prodMk measurable_snd)
    (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2})

private lemma measurableSet_pred_disagree {f g : (ℕ → Bool) → Bool} (hf : Measurable f)
    (hg : Measurable g) : MeasurableSet {x : ℕ → Bool | f x ≠ g x} :=
  (hf.prodMk hg) (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})

/-- Any program output with positive probability by an interpolating rule on `m ≥ 1` examples has
population error strictly less than `1`. -/
theorem popError_lt_one_of_measure_preimage_ne_zero [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) {w : List Bool}
    (hw : (iidSampleMeasure D m) (A ⁻¹' {w}) ≠ 0) : popError D w < 1 := by
  let P := iidSampleMeasure D m; let i₀ : Fin m := ⟨0, hm⟩
  let G : Set ((ℕ → Bool) × Bool) := {xy | evalProgBool w xy.1 = xy.2}
  have hinter_ne : P (A ⁻¹' {w} ∩ {S | Interpolates S (A S)}) ≠ 0 := fun h0 ↦ hw <|
    measure_mono_null (fun S (hSw : A S = w) ↦ by
      by_cases hI : Interpolates S (A S); exacts [Or.inl ⟨hSw, hI⟩, Or.inr hI])
      (measure_union_null h0 (ae_iff.1 hA.ae_interpolates))
  have hpre_ne : P ((Function.eval i₀) ⁻¹' G) ≠ 0 := fun h0 ↦ hinter_ne <|
    measure_mono_null (fun S ⟨(hSw : A S = w), hI⟩ ↦ by
      change evalProgBool w (S i₀).1 = (S i₀).2; rw [← hSw]; exact hI.evalProgBool_eq i₀) h0
  have hDG_ne : D G ≠ 0 := by
    rwa [← map_eval_iidSampleMeasure (D := D) i₀,
      Measure.map_apply (measurable_pi_apply i₀) (measurableSet_evalProgBool_agree w)]
  have hDG_pos : 0 < D.real G := ENNReal.toReal_pos hDG_ne (measure_ne_top D G)
  linarith [one_sub_popError_eq D w]

/-- Any interpolating learning rule on `m ≥ 1` i.i.d. examples achieves expected population error
strictly less than `1`. -/
theorem ruleError_lt_one_of_isInterpolatingRule [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) :
    ruleError D A < 1 := by
  let P := iidSampleMeasure D m
  have ⟨w₀, hw₀⟩ : ∃ w : List Bool, P (A ⁻¹' {w}) ≠ 0 := by
    by_contra! h
    exact one_ne_zero (measure_univ (μ := P).symm.trans <| by
      rw [show (univ : Set _) = ⋃ w : List Bool, A ⁻¹' {w} by ext S; simp]
      exact measure_iUnion_null h)
  have hw₀_meas : MeasurableSet (A ⁻¹' {w₀}) := hA.measurable (measurableSet_singleton w₀)
  have hw₀_pos : 0 < 1 - popError D w₀ :=
    sub_pos.2 (popError_lt_one_of_measure_preimage_ne_zero hm hA hw₀)
  have hw₀_p : 0 < P.real (A ⁻¹' {w₀}) := ENNReal.toReal_pos hw₀ (measure_ne_top P _)
  have hle : ∫ S, (A ⁻¹' {w₀}).indicator (fun _ ↦ 1 - popError D w₀) S ∂P ≤
      ∫ S, (1 - popError D (A S)) ∂P :=
    integral_mono ((integrable_const _).indicator hw₀_meas)
      ((integrable_const (1 : ℝ)).sub (integrable_popError_comp hA.measurable)) fun S ↦ by
        by_cases hS : S ∈ A ⁻¹' {w₀}
        · rw [Set.indicator_of_mem hS, show A S = w₀ from hS]
        · rw [Set.indicator_of_notMem hS]; exact sub_nonneg.2 (popError_le_one D (A S))
  rw [integral_indicator_const _ hw₀_meas, smul_eq_mul,
    integral_sub (integrable_const (1 : ℝ)) (integrable_popError_comp hA.measurable),
    integral_const, probReal_univ, smul_eq_mul, one_mul, ← ruleError_def] at hle
  linarith [mul_pos hw₀_p hw₀_pos]

/-- Strict positivity of `1 - ruleError D A` for any interpolating rule on `m ≥ 1` examples. -/
theorem one_sub_ruleError_pos_of_isInterpolatingRule [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) :
    0 < 1 - ruleError D A :=
  sub_pos.2 (ruleError_lt_one_of_isInterpolatingRule hm hA)

end StrictRuleError

/-! ### 2. Agnostic mutual-information generalization bound (`lemma:agnostic_gen_mi`) -/

section AgnosticGeneralization

/-- Source coding upper bound `I(S; A(S)) ≤ ln 2 · E[|A(S)|]` for any
interpolating rule with integrable output length. -/
theorem mutualInfoRV_id_le_expected_length [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    InformationTheory.mutualInfoRV id A (iidSampleMeasure D m) ≤
      ENNReal.ofReal (Real.log 2 * ∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) := by
  let P := iidSampleMeasure D m; let μ : Measure (List Bool) := P.map A
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_map_of_measurable P hA.measurable
  have hsupp : ∀ p ∉ ValidOracleProg, μ {p} = 0 := fun p hp ↦ by
    rw [Measure.map_apply hA.measurable (measurableSet_singleton p)]
    exact measure_mono_null (t := {S | ¬Interpolates S (A S)})
      (fun S (hSp : A S = p) hI ↦ hp (hSp ▸ hI.mem_validOracleProg)) (ae_iff.1 hA.ae_interpolates)
  have htsum : ∑' p : List Bool, μ {p} * (p.length : ℝ≥0∞) =
      ENNReal.ofReal (∫ S, ((A S).length : ℝ) ∂P) := by
    simp_rw [mul_comm (μ _), ← lintegral_countable' (μ := μ) fun p : List Bool ↦ (p.length : ℝ≥0∞)]
    rw [lintegral_map (Measurable.of_discrete : Measurable fun p : List Bool ↦ (p.length : ℝ≥0∞))
        hA.measurable,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    exact lintegral_congr fun S ↦ (ENNReal.ofReal_natCast (A S).length).symm
  rw [mutualInfoRV_det_eq_shannonEntropy A hA.measurable P]
  refine (shannonEntropy_le_expected_length isPrefixFree_validOracleProg μ hsupp).trans_eq ?_
  rw [htsum, ENNReal.ofReal_mul (Real.log_pos (by norm_num)).le]

/-- Finiteness of `I(S; A(S))` for any interpolating rule with integrable description length. -/
theorem mutualInfoRV_id_ne_top_of_isInterpolatingRule [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    InformationTheory.mutualInfoRV id A (iidSampleMeasure D m) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mutualInfoRV_id_le_expected_length hA hint)

/-- Real-valued source coding upper bound `I(S; A(S)) / ln 2 ≤ E[|A(S)|]`. -/
theorem toReal_mutualInfoRV_id_div_log_two_le [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    (InformationTheory.mutualInfoRV id A (iidSampleMeasure D m)).toReal / Real.log 2 ≤
      ∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact (div_le_iff₀ hlog).2 <| by
    rw [mul_comm]; exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hlog.le (integral_nonneg fun _ ↦ Nat.cast_nonneg _))
      (mutualInfoRV_id_le_expected_length hA hint)

/-- Coordinatewise mutual-information superadditivity `∑ i, I(S_i; A(S)) ≤ I(S; A(S))`. -/
theorem sum_mutualInfoRV_eval_le_id [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : Measurable A) :
    ∑ i : Fin m, InformationTheory.mutualInfoRV (Function.eval i) A (iidSampleMeasure D m) ≤
      InformationTheory.mutualInfoRV id A (iidSampleMeasure D m) :=
  sum_mutualInfoRV_coord_le m (fun i ↦ (measurable_pi_apply i).aemeasurable) hA.aemeasurable
    (iIndepFun_eval_iidSampleMeasure m)

/-- Coordinatewise variational-KL and Jensen lower bound `-ln(1 - L_D(A)) ≤ I(S_i; A(S))`
(, `paper_generalization.tex:23-36`). -/
theorem neg_log_one_sub_ruleError_le_mutualInfoRV [IsProbabilityMeasure D] {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) (i : Fin m)
    (hfin : InformationTheory.mutualInfoRV (Function.eval i) A (iidSampleMeasure D m) ≠ ∞) :
    -Real.log (1 - ruleError D A) ≤
      (InformationTheory.mutualInfoRV (Function.eval i) A (iidSampleMeasure D m)).toReal := by
  classical
  let P := iidSampleMeasure D m; have hm : 1 ≤ m := Nat.succ_le_of_lt i.pos
  let joint : (Fin m → (ℕ → Bool) × Bool) → ((ℕ → Bool) × Bool) × List Bool := fun S ↦ (S i, A S)
  have hjoint : Measurable joint := (measurable_pi_apply i).prodMk hA.measurable
  let P_i : Measure (((ℕ → Bool) × Bool) × List Bool) := P.map joint
  have hPi_prob : IsProbabilityMeasure P_i := isProbabilityMeasure_map_of_measurable P hjoint
  have hPi_fst : P_i.fst = D := by
    rw [Measure.fst_map_prodMk₀ (measurable_pi_apply i).aemeasurable
      hA.measurable.aemeasurable, map_eval_iidSampleMeasure i]
  have hfin_i : InformationTheory.mutualInfo P_i ≠ ∞ := by rwa [← mutualInfoRV_def]
  set M : ℝ := (InformationTheory.mutualInfo P_i).toReal; set μ : ℝ := 1 - ruleError D A
  have hμ : 0 < μ := one_sub_ruleError_pos_of_isInterpolatingRule hm hA
  have hbound : ∀ ε : ℝ, 0 < ε → -Real.log (μ + ε) ≤ M := fun ε hε ↦ by
    have h1w : ∀ w : List Bool, 0 < 1 - popError D w + ε := fun w ↦ by
      linarith [popError_le_one D w]
    let g : (ℕ → Bool) × Bool → List Bool → ℝ≥0 := fun xy w ↦
      if evalProgBool w xy.1 = xy.2 then Real.toNNReal (1 - popError D w + ε)⁻¹ else 0
    have hg_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ g p.1 p.2 :=
      measurable_uncurry_of_countable_right fun w ↦
        Measurable.ite (measurableSet_evalProgBool_agree w) measurable_const measurable_const
    have hg_norm : ∀ w : List Bool, ∫⁻ xy, (g xy w : ℝ≥0∞) ∂P_i.fst ≤ 1 := fun w ↦ by
      rw [hPi_fst]; let G : Set ((ℕ → Bool) × Bool) := {xy | evalProgBool w xy.1 = xy.2}
      have hG_ind : (fun xy : (ℕ → Bool) × Bool ↦ (g xy w : ℝ≥0∞)) =
          G.indicator (fun _ ↦ ENNReal.ofReal (1 - popError D w + ε)⁻¹) := by
        ext xy; by_cases hxy : evalProgBool w xy.1 = xy.2 <;> simp [G, g, hxy, ENNReal.ofReal]
      rw [hG_ind, lintegral_indicator_const (measurableSet_evalProgBool_agree w),
        ← ofReal_measureReal (measure_ne_top D G), ← one_sub_popError_eq D w,
        ← ENNReal.ofReal_mul (inv_nonneg.2 (h1w w).le)]
      exact (ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ (h1w w)).2 (by linarith))).trans_eq
        ENNReal.ofReal_one
    have hg_pos : ∀ᵐ p ∂P_i, 0 < g p.1 p.2 :=
      (ae_map_iff hjoint.aemeasurable (hg_meas isOpen_Ioi.measurableSet)).2 <|
        hA.ae_interpolates.mono fun S hI ↦ by
          simp [joint, g, hI.evalProgBool_eq i, Real.toNNReal_pos, h1w (A S)]
    have hlog_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ Real.log (g p.1 p.2) :=
      Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hg_meas)
    let f : (Fin m → (ℕ → Bool) × Bool) → ℝ := fun S ↦ 1 - popError D (A S) + ε
    have hf_meas : Measurable f :=
      ((measurable_const.sub ((measurable_popError D).comp hA.measurable)).add measurable_const)
    obtain ⟨hf_log_int, hf_jensen⟩ := integrable_and_integral_log_le P hf_meas ε (1 + ε) hε
      fun S ↦ ⟨by linarith [popError_le_one D (A S)], by linarith [popError_nonneg D (A S)]⟩
    have hlog_ae : (fun S ↦ Real.log (g (joint S).1 (joint S).2)) =ᵐ[P] fun S ↦ -Real.log (f S) :=
      hA.ae_interpolates.mono fun S hI ↦ by
        simp [joint, g, f, hI.evalProgBool_eq i, Real.coe_toNNReal _ (inv_nonneg.2 (h1w (A S)).le)]
    have hg_int : Integrable (fun p ↦ Real.log (g p.1 p.2)) P_i :=
      (integrable_map_measure hlog_meas.aestronglyMeasurable hjoint.aemeasurable).2
        (hf_log_int.neg.congr hlog_ae.symm)
    have hkl := kl_conditional_bound_toReal P_i hg_meas hg_norm hg_pos hg_int hfin_i
    rw [integral_map hjoint.aemeasurable hlog_meas.aestronglyMeasurable,
      integral_congr_ae hlog_ae, integral_neg] at hkl
    have h1p_int : Integrable (fun S ↦ 1 - popError D (A S)) P :=
      (integrable_const (1 : ℝ)).sub (integrable_popError_comp hA.measurable)
    have hf_int_eq : ∫ S, f S ∂P = μ + ε := by
      dsimp only [f]
      rw [integral_add h1p_int (integrable_const ε),
        integral_sub (integrable_const (1 : ℝ)) (integrable_popError_comp hA.measurable),
        ← ruleError_def]
      simp [μ]
    rw [hf_int_eq] at hf_jensen; linarith
  rw [mutualInfoRV_def]; change -Real.log μ ≤ M; by_contra! hlt
  have hμ_lt : μ < Real.exp (-M) := (Real.log_lt_iff_lt_exp hμ).1 (by linarith)
  have h2 : Real.log (μ + (Real.exp (-M) - μ) / 2) < -M :=
    (Real.log_lt_iff_lt_exp (by linarith)).2 (by linarith)
  linarith [hbound ((Real.exp (-M) - μ) / 2) (by linarith)]

/-- **Agnostic mutual-information and description-length generalization bound**
(, `paper_generalization.tex:7-13`). -/
theorem agnostic_gen_mi [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    InformationTheory.mutualInfoRV id A (iidSampleMeasure D m) ≠ ∞ ∧
      -Real.logb 2 (1 - ruleError D A) ≤
        (InformationTheory.mutualInfoRV id A (iidSampleMeasure D m)).toReal / Real.log 2 / m ∧
      (InformationTheory.mutualInfoRV id A (iidSampleMeasure D m)).toReal / Real.log 2 / m ≤
        (∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) / m := by
  let P := iidSampleMeasure D m
  have hfin := mutualInfoRV_id_ne_top_of_isInterpolatingRule hA hint
  have hsum_le := sum_mutualInfoRV_eval_le_id (D := D) hA.measurable
  have hcoord_fin : ∀ i : Fin m, InformationTheory.mutualInfoRV (Function.eval i) A P ≠ ∞ :=
    fun i ↦ ne_top_of_le_ne_top hfin
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hsum_le)
  have hsum_real : (m : ℝ) * (-Real.log (1 - ruleError D A)) ≤
      (InformationTheory.mutualInfoRV id A P).toReal :=
    calc (m : ℝ) * (-Real.log (1 - ruleError D A))
        = ∑ _i : Fin m, (-Real.log (1 - ruleError D A)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, (InformationTheory.mutualInfoRV (Function.eval i) A P).toReal :=
            Finset.sum_le_sum fun i _ ↦
              neg_log_one_sub_ruleError_le_mutualInfoRV hA i (hcoord_fin i)
      _ = (∑ i : Fin m, InformationTheory.mutualInfoRV (Function.eval i) A P).toReal :=
            (ENNReal.toReal_sum fun i _ ↦ hcoord_fin i).symm
      _ ≤ (InformationTheory.mutualInfoRV id A P).toReal := ENNReal.toReal_mono hfin hsum_le
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine ⟨hfin, ?_, div_le_div_of_nonneg_right (toReal_mutualInfoRV_id_div_log_two_le hA hint)
    hm_pos.le⟩
  rw [Real.logb, ← neg_div, le_div_iff₀ hm_pos, div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right hlog]; linarith

/-- Exponential form of Lemma `\ref{lemma:agnostic_gen_mi}` (,
`paper_generalization.tex:43`): `L_D(A) ≤ 1 - 2 ^ (-E[|A(S)|] / m)`. -/
theorem ruleError_le_one_sub_two_rpow [IsProbabilityMeasure D] {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    ruleError D A ≤
      1 - (2 : ℝ) ^ (-(∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) / m) := by
  obtain ⟨_, hlow, hhigh⟩ := agnostic_gen_mi hm hA hint
  have hexp_le : -(∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) / m ≤
      Real.logb 2 (1 - ruleError D A) := by rw [neg_div]; linarith [hlow.trans hhigh]
  have hrpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_le
  rw [Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
    (one_sub_ruleError_pos_of_isInterpolatingRule hm hA)] at hrpow; linarith

end AgnosticGeneralization

/-! ### 3. Random-label-noise generalization bound (`lemma:mutual_info_uc`) -/

section RandomLabelNoiseGeneralization

variable {hStar : (ℕ → Bool) → Bool} {LStar : ℝ}

/-- Expected disagreement `L̃ = E_{S ~ D^m}[P_{X ~ D_X}(A(S)(X) ≠ hStar(X))]` between the output of
learning rule `A` and ground-truth predictor `hStar` (`paper_generalization.tex:95, 116`). -/
noncomputable def expectedDisagreement (D : Measure ((ℕ → Bool) × Bool))
    (hStar : (ℕ → Bool) → Bool) {m : ℕ} (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : ℝ :=
  ∫ S, D.fst.real {x | evalProgBool (A S) x ≠ hStar x} ∂(iidSampleMeasure D m)

lemma expectedDisagreement_def (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool)
    {m : ℕ} (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) :
    expectedDisagreement D hStar A =
      ∫ S, D.fst.real {x | evalProgBool (A S) x ≠ hStar x} ∂(iidSampleMeasure D m) := by rfl

/-- Nonnegativity of `expectedDisagreement`. -/
lemma expectedDisagreement_nonneg (D : Measure ((ℕ → Bool) × Bool)) (hStar : (ℕ → Bool) → Bool)
    {m : ℕ} (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) : 0 ≤ expectedDisagreement D hStar A :=
  integral_nonneg fun _ ↦ measureReal_nonneg

/-- Integrability of samplewise disagreement `S ↦ P_X(A(S)(X) ≠ f(X))` for measurable `A`. -/
lemma integrable_disagreement_comp [IsProbabilityMeasure D] (f : (ℕ → Bool) → Bool) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : Measurable A) :
    Integrable (fun S ↦ D.fst.real {x | evalProgBool (A S) x ≠ f x}) (iidSampleMeasure D m) :=
  Integrable.of_bound (((Measurable.of_discrete : Measurable fun w : List Bool ↦
      D.fst.real {x | evalProgBool w x ≠ f x}).comp hA)).aestronglyMeasurable 1
    (ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _)).trans_eq probReal_univ)

/-- Upper bound `expectedDisagreement D hStar A ≤ 1` under any probability distribution `D`. -/
lemma expectedDisagreement_le_one (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D]
    (hStar : (ℕ → Bool) → Bool) {m : ℕ} (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) :
    expectedDisagreement D hStar A ≤ 1 := by
  by_cases hint : Integrable (fun S ↦ D.fst.real {x | evalProgBool (A S) x ≠ hStar x})
      (iidSampleMeasure D m)
  · rw [expectedDisagreement_def]
    exact (integral_mono hint (integrable_const (1 : ℝ)) fun _ ↦
      (measureReal_mono (subset_univ _)).trans_eq probReal_univ).trans_eq (by simp)
  · rw [expectedDisagreement_def, integral_undef hint]; exact zero_le_one

/-- Membership `expectedDisagreement D hStar A ∈ [0, 1]`. -/
lemma expectedDisagreement_mem_Icc (D : Measure ((ℕ → Bool) × Bool)) [IsProbabilityMeasure D]
    (hStar : (ℕ → Bool) → Bool) {m : ℕ} (A : (Fin m → (ℕ → Bool) × Bool) → List Bool) :
    expectedDisagreement D hStar A ∈ Icc (0 : ℝ) 1 :=
  ⟨expectedDisagreement_nonneg D hStar A, expectedDisagreement_le_one D hStar A⟩

/-- Excess rule error identity in terms of `expectedDisagreement`:
`ruleError D A - ellSamp LStar = (1 - 2 * LStar) * (expectedDisagreement D hStar A - LStar)`. -/
theorem HasRandomLabelNoise.ruleError_sub_ellSamp_eq [IsProbabilityMeasure D]
    (h : HasRandomLabelNoise D hStar LStar) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : Measurable A) :
    ruleError D A - ellSamp LStar = (1 - 2 * LStar) * (expectedDisagreement D hStar A - LStar) :=
  h.ruleError_sub_ellSamp hA

private lemma popErrorFn_eq_zero_of_expectedDisagreement_eq_zero [IsProbabilityMeasure D]
    {f : (ℕ → Bool) → Bool} (hf : Measurable f) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hzero : expectedDisagreement D f A = 0) : popErrorFn D f = 0 := by
  let P := iidSampleMeasure D m; let i₀ : Fin m := ⟨0, hm⟩
  let Good : Set (List Bool) := {w | D.fst {x | evalProgBool w x ≠ f x} = 0}
  have hae_good : ∀ᵐ S ∂P, A S ∈ Good := by
    have hae := (integral_eq_zero_iff_of_nonneg (fun _ ↦ measureReal_nonneg)
      (integrable_disagreement_comp f hA.measurable)).1 hzero
    exact hae.mono fun S hS ↦ (measureReal_eq_zero_iff (μ := D.fst)).1 hS
  have hmap_x : P.map (fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i₀).1) = D.fst := by
    rw [Measure.fst, ← map_eval_iidSampleMeasure (D := D) i₀,
      Measure.map_map measurable_fst (measurable_pi_apply i₀)]; rfl
  let Bad := ⋃ w : Good, {S : Fin m → (ℕ → Bool) × Bool | evalProgBool w.1 (S i₀).1 ≠ f (S i₀).1}
  have hBad_null : P Bad = 0 := measure_iUnion_null fun w ↦ by
    change P ((fun S : Fin m → (ℕ → Bool) × Bool ↦ (S i₀).1) ⁻¹' {x | evalProgBool w.1 x ≠ f x}) = 0
    rw [← Measure.map_apply (measurable_sample_input i₀)
      (measurableSet_pred_disagree (measurable_evalProgBool w.1) hf), hmap_x]
    exact w.2
  have hae_not_bad : ∀ᵐ S ∂P, S ∉ Bad := ae_iff.2 (by convert hBad_null using 2; ext S; simp)
  have hae_y : ∀ᵐ S ∂P, f (S i₀).1 = (S i₀).2 := by
    filter_upwards [hae_good, hae_not_bad, hA.ae_interpolates] with S hgw hnot hI
    exact (by_contra fun hne ↦ hnot (mem_iUnion.2 ⟨⟨A S, hgw⟩, hne⟩) :
      evalProgBool (A S) (S i₀).1 = f (S i₀).1).symm.trans (hI.evalProgBool_eq i₀)
  have herr_meas : MeasurableSet {xy : (ℕ → Bool) × Bool | f xy.1 ≠ xy.2} :=
    ((hf.comp measurable_fst).prodMk measurable_snd)
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})
  have hD_err : D {xy | f xy.1 ≠ xy.2} = 0 := by
    rw [← map_eval_iidSampleMeasure (D := D) i₀,
      Measure.map_apply (measurable_pi_apply i₀) herr_meas]; exact ae_iff.1 hae_y
  simp [popErrorFn_def, Measure.real, hD_err]

/-- When `0 < LStar`, any interpolating rule on `m ≥ 1` examples satisfies
`0 < expectedDisagreement D hStar A`. -/
theorem expectedDisagreement_pos_of_pos [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) (hL0 : 0 < LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) :
    0 < expectedDisagreement D hStar A :=
  (expectedDisagreement_nonneg D hStar A).lt_of_ne' fun hzero ↦ by
    linarith [hNoise.popErrorFn_hStar.symm.trans
      (popErrorFn_eq_zero_of_expectedDisagreement_eq_zero hNoise.measurable_hStar hm hA hzero)]

/-- When `LStar < 1`, any interpolating rule on `m ≥ 1` examples satisfies
`expectedDisagreement D hStar A < 1`. -/
theorem expectedDisagreement_lt_one_of_lt_one [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) (hL1 : LStar < 1) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) :
    expectedDisagreement D hStar A < 1 := by
  refine (expectedDisagreement_le_one D hStar A).lt_of_ne fun hone ↦ ?_
  let f : (ℕ → Bool) → Bool := fun x ↦ !hStar x
  have hf : Measurable f :=
    (Measurable.of_discrete : Measurable Bool.not).comp hNoise.measurable_hStar
  have hset : ∀ w : List Bool, D.fst.real {x | evalProgBool w x ≠ f x} =
      1 - D.fst.real {x | evalProgBool w x ≠ hStar x} := fun w ↦ by
    rw [show {x : ℕ → Bool | evalProgBool w x ≠ f x} =
        {x : ℕ → Bool | evalProgBool w x ≠ hStar x}ᶜ by
      ext x; simp only [f, Set.mem_ofPred_eq, Set.mem_compl_iff]
      cases evalProgBool w x <;> cases hStar x <;> decide,
      probReal_compl_eq_one_sub
        (measurableSet_pred_disagree (measurable_evalProgBool w) hNoise.measurable_hStar)]
  have hzero : expectedDisagreement D f A = 0 := by
    rw [expectedDisagreement_def]; simp_rw [hset]
    rw [integral_sub (integrable_const (1 : ℝ))
      (integrable_disagreement_comp hStar hA.measurable),
      integral_const, probReal_univ, smul_eq_mul, one_mul, ← expectedDisagreement_def, hone,
      sub_self]
  have hpop_eq : popErrorFn D f = 1 - popErrorFn D hStar := by
    rw [one_sub_popErrorFn_eq hNoise.measurable_hStar, popErrorFn_def]
    congr 1; ext ⟨x, y⟩; simp only [f, Set.mem_ofPred_eq]; cases hStar x <;> cases y <;> decide
  linarith [hNoise.popErrorFn_hStar,
    popErrorFn_eq_zero_of_expectedDisagreement_eq_zero hf hm hA hzero, hpop_eq]

/-- Finiteness of `binaryKL LStar L̃` for any interpolating rule under random label noise
(`m ≥ 1`). -/
theorem binaryKL_expectedDisagreement_ne_top [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) :
    InformationTheory.binaryKL ⟨LStar, hNoise.mem_Icc⟩
      ⟨expectedDisagreement D hStar A, expectedDisagreement_mem_Icc D hStar A⟩ ≠ ∞ := by
  set uStar : unitInterval := ⟨LStar, hNoise.mem_Icc⟩
  rcases hNoise.mem_Icc.1.eq_or_lt with hL0 | hL0
  · rw [show uStar = 0 from Subtype.ext hL0.symm, InformationTheory.binaryKL_zero_left
      (expectedDisagreement_lt_one_of_lt_one hNoise (by linarith) hm hA)]
    exact ENNReal.ofReal_ne_top
  · rcases hNoise.mem_Icc.2.eq_or_lt with hL1 | hL1
    · rw [show uStar = 1 from Subtype.ext hL1, InformationTheory.binaryKL_one_left
        (expectedDisagreement_pos_of_pos hNoise hL0 hm hA)]
      exact ENNReal.ofReal_ne_top
    · exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one uStar
        (expectedDisagreement_pos_of_pos hNoise hL0 hm hA)
        (expectedDisagreement_lt_one_of_lt_one hNoise hL1 hm hA)

private lemma HasRandomLabelNoise.map_input_xor_eq [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (i : Fin m) :
    let P := iidSampleMeasure D m
    let η := ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hNoise.mem_Icc⟩
    P.map (fun S ↦ ((S i).1, xor (hStar (S i).1) (S i).2)) = D.fst.prod η ∧
      P.map (fun S ↦ (S i).1) = D.fst ∧
      P.map (fun S ↦ xor (hStar (S i).1) (S i).2) = η := by
  rcases (hasRandomLabelNoise_def D hStar LStar).1 hNoise with ⟨hL, hhStar, hD⟩
  let P := iidSampleMeasure D m
  let η : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hL⟩
  let φ : (ℕ → Bool) × Bool → (ℕ → Bool) × Bool := fun p ↦ (p.1, xor (hStar p.1) p.2)
  have hφ : Measurable φ := measurable_fst.prodMk
    ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hhStar.comp measurable_fst).prodMk measurable_snd))
  have hφ_inv : φ ∘ φ = id := by
    ext ⟨x, b⟩ : 1; refine Prod.ext rfl ?_
    dsimp only [Function.comp_apply, φ, id]; cases hStar x <;> cases b <;> rfl
  have hXZ : P.map (fun S ↦ ((S i).1, xor (hStar (S i).1) (S i).2)) = D.fst.prod η := by
    rw [show (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, xor (hStar (S i).1) (S i).2)) =
        φ ∘ Function.eval i from rfl,
      ← Measure.map_map hφ (measurable_pi_apply i), map_eval_iidSampleMeasure i]
    nth_rw 1 [hD]; rw [Measure.map_map hφ hφ, hφ_inv, Measure.map_id]
  have hZ_meas : Measurable fun S : Fin m → (ℕ → Bool) × Bool ↦ xor (hStar (S i).1) (S i).2 :=
    ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hhStar.comp (measurable_sample_input i)).prodMk (measurable_sample_label i)))
  have hX : P.map (fun S ↦ (S i).1) = D.fst := by
    have h := congrArg Measure.fst hXZ
    rwa [Measure.fst_map_prodMk₀ (measurable_sample_input i).aemeasurable hZ_meas.aemeasurable,
      Measure.fst_prod] at h
  have hZ : P.map (fun S ↦ xor (hStar (S i).1) (S i).2) = η := by
    have h := congrArg Measure.snd hXZ
    rwa [Measure.snd_map_prodMk₀ (measurable_sample_input i).aemeasurable hZ_meas.aemeasurable,
      Measure.snd_prod] at h
  exact ⟨hXZ, hX, hZ⟩

/-- Exact conditional mutual information of the training label with the output program given the
training input (, `paper_generalization.tex:111`):
`I(Y_i; A(S) | X_i) = H_e(LStar)`. -/
theorem condMutualInfoRV_label_eq_binEntropy [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) (i : Fin m) :
    InformationTheory.condMutualInfoRV (fun S ↦ (S i).2) A (fun S ↦ (S i).1)
        (iidSampleMeasure D m) =
      ENNReal.ofReal (Real.binEntropy LStar) := by
  let P := iidSampleMeasure D m
  let η : Measure Bool := ProbabilityTheory.bernoulliMeasure true false ⟨LStar, hNoise.mem_Icc⟩
  obtain ⟨hmap_XZ, hmap_X, hmap_Z⟩ := hNoise.map_input_xor_eq (m := m) i
  let X_i : (Fin m → (ℕ → Bool) × Bool) → (ℕ → Bool) := fun S ↦ (S i).1
  let Y_i : (Fin m → (ℕ → Bool) × Bool) → Bool := fun S ↦ (S i).2
  let Z_i : (Fin m → (ℕ → Bool) × Bool) → Bool := fun S ↦ xor (hStar (S i).1) (S i).2
  have hX : Measurable X_i := measurable_sample_input i
  have hY : Measurable Y_i := measurable_sample_label i
  have hxor : Measurable fun p : Bool × (ℕ → Bool) ↦ xor (hStar p.2) p.1 :=
    (Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hNoise.measurable_hStar.comp measurable_snd).prodMk measurable_fst)
  have hZ : Measurable Z_i := hxor.comp (hY.prodMk hX)
  have hcond_eq : InformationTheory.condMutualInfoRV Y_i A X_i P =
      InformationTheory.condMutualInfoRV Z_i A X_i P := by
    refine le_antisymm ?_ (InformationTheory.condMutualInfoRV_comp_left_le hY.aemeasurable
      hA.measurable.aemeasurable hX.aemeasurable hxor)
    nth_rw 1 [show Y_i = fun S ↦ xor (hStar (X_i S)) (Z_i S) by
      ext S; dsimp only [X_i, Y_i, Z_i]; cases hStar (S i).1 <;> cases (S i).2 <;> rfl]
    exact InformationTheory.condMutualInfoRV_comp_left_le hZ.aemeasurable
      hA.measurable.aemeasurable hX.aemeasurable hxor
  have hI_ZX : InformationTheory.mutualInfoRV Z_i X_i P = 0 :=
    (InformationTheory.mutualInfoRV_eq_zero_iff_indepFun hZ.aemeasurable hX.aemeasurable).2
      (((indepFun_iff_map_prod_eq_prod_map_map hX.aemeasurable hZ.aemeasurable).2
        (by rw [hmap_XZ, hmap_X, hmap_Z])).symm)
  have hchain := InformationTheory.mutualInfoRV_prod_right_eq_add (P := P) hZ.aemeasurable
    hA.measurable.aemeasurable hX.aemeasurable
  rw [hI_ZX, zero_add] at hchain
  let ψ : List Bool × (ℕ → Bool) → Bool := fun px ↦ xor (hStar px.2) (evalProgBool px.1 px.2)
  have hψ : Measurable ψ :=
    (Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hNoise.measurable_hStar.comp measurable_snd).prodMk measurable_uncurry_evalProgBool)
  let Q : Measure (List Bool × (ℕ → Bool)) := P.map fun S ↦ (A S, X_i S)
  have hQ_prob : IsProbabilityMeasure Q :=
    isProbabilityMeasure_map_of_measurable P (hA.measurable.prodMk hX)
  have hae_Z : (fun S ↦ ((A S, X_i S), Z_i S)) =ᵐ[P] fun S ↦ ((A S, X_i S), ψ (A S, X_i S)) :=
    hA.ae_interpolates.mono fun S hI ↦ by dsimp only [ψ, X_i, Z_i]; rw [hI.evalProgBool_eq i]
  have hmap_det : P.map (fun S ↦ ((A S, X_i S), Z_i S)) = Q.map (fun q ↦ (id q, ψ q)) := by
    rw [Measure.map_congr hae_Z]; dsimp only [Q]
    rw [Measure.map_map (measurable_id.prodMk hψ) (hA.measurable.prodMk hX)]; rfl
  have hQ_ψ : Q.map ψ = η := by
    have hae_ψ : (ψ ∘ fun S ↦ (A S, X_i S)) =ᵐ[P] Z_i := hA.ae_interpolates.mono fun S hI ↦ by
      dsimp only [Function.comp_apply, ψ, X_i, Z_i]; rw [hI.evalProgBool_eq i]
    rw [Measure.map_map hψ (hA.measurable.prodMk hX), Measure.map_congr hae_ψ, hmap_Z]
  have hHη : InformationTheory.shannonEntropy η = ENNReal.ofReal (Real.binEntropy LStar) := by
    rw [InformationTheory.shannonEntropy_eq_ofReal_shannonEntropyReal η,
      InformationTheory.shannonEntropyReal_def, Fintype.sum_bool,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_mem_of_notMem ⟨LStar, hNoise.mem_Icc⟩
        (measurableSet_singleton true) rfl Bool.false_ne_true,
      ProbabilityTheory.bernoulliMeasure_real_apply_of_notMem_of_mem ⟨LStar, hNoise.mem_Icc⟩
        (measurableSet_singleton false) Bool.false_ne_true.symm rfl,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  rw [show InformationTheory.condMutualInfoRV (fun S ↦ (S i).2) A (fun S ↦ (S i).1)
        (iidSampleMeasure D m) = InformationTheory.condMutualInfoRV Y_i A X_i P from rfl,
    hcond_eq, ← hchain,
    InformationTheory.mutualInfoRV_comm hZ.aemeasurable (hA.measurable.prodMk hX).aemeasurable,
    InformationTheory.mutualInfoRV_def, hmap_det, ← InformationTheory.mutualInfoRV_def,
    mutualInfoRV_det_eq_shannonEntropy ψ hψ Q, hQ_ψ, hHη]

private lemma binaryKL_le_mutualInfoRV_input_interior [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) (hL0 : 0 < LStar) (hL1 : LStar < 1) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) (i : Fin m) :
    InformationTheory.binaryKL ⟨LStar, hNoise.mem_Icc⟩
        ⟨expectedDisagreement D hStar A, expectedDisagreement_mem_Icc D hStar A⟩ ≤
      InformationTheory.mutualInfoRV (fun S ↦ (S i).1) A (iidSampleMeasure D m) := by
  let P := iidSampleMeasure D m; have hm : 1 ≤ m := Nat.succ_le_of_lt i.pos
  obtain ⟨_, hmap_X, hmap_Z⟩ := hNoise.map_input_xor_eq (m := m) i
  set uStar : unitInterval := ⟨LStar, hNoise.mem_Icc⟩
  set Ltilde : ℝ := expectedDisagreement D hStar A
  have hLt0 : 0 < Ltilde := expectedDisagreement_pos_of_pos hNoise hL0 hm hA
  have hLt1 : Ltilde < 1 := expectedDisagreement_lt_one_of_lt_one hNoise hL1 hm hA
  let X_i : (Fin m → (ℕ → Bool) × Bool) → (ℕ → Bool) := fun S ↦ (S i).1
  let Z_i : (Fin m → (ℕ → Bool) × Bool) → Bool := fun S ↦ xor (hStar (S i).1) (S i).2
  have hX : Measurable X_i := measurable_sample_input i
  have hZ : Measurable Z_i :=
    ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hNoise.measurable_hStar.comp hX).prodMk (measurable_sample_label i)))
  let joint : (Fin m → (ℕ → Bool) × Bool) → (ℕ → Bool) × List Bool := fun S ↦ (X_i S, A S)
  have hjoint : Measurable joint := hX.prodMk hA.measurable
  let Q_i : Measure ((ℕ → Bool) × List Bool) := P.map joint
  have hQi_prob : IsProbabilityMeasure Q_i := isProbabilityMeasure_map_of_measurable P hjoint
  have hQi_fst : Q_i.fst = D.fst := by
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable hA.measurable.aemeasurable, hmap_X]
  set a : ℝ := LStar / Ltilde; set b : ℝ := (1 - LStar) / (1 - Ltilde)
  have ha_pos : 0 < a := div_pos hL0 hLt0
  have hb_pos : 0 < b := div_pos (sub_pos.2 hL1) (sub_pos.2 hLt1)
  set cMin : ℝ := min a b; set cMax : ℝ := max a b
  have hcMin_pos : 0 < cMin := lt_min ha_pos hb_pos
  have hcMax_pos : 0 < cMax := lt_of_lt_of_le hcMin_pos min_le_max
  let d : List Bool → ℝ := fun w ↦ D.fst.real {x | evalProgBool w x ≠ hStar x}
  let Z : List Bool → ℝ := fun w ↦ d w * a + (1 - d w) * b
  have hd_bounds : ∀ w : List Bool, 0 ≤ d w ∧ d w ≤ 1 := fun w ↦
    ⟨measureReal_nonneg, (measureReal_mono (subset_univ _)).trans_eq probReal_univ⟩
  have hZ_bounds : ∀ w : List Bool, Z w ∈ Icc cMin cMax := fun w ↦ by
    obtain ⟨hd0, hd1⟩ := hd_bounds w; dsimp only [Z]
    exact ⟨by nlinarith [min_le_left a b, min_le_right a b],
      by nlinarith [le_max_left a b, le_max_right a b]⟩
  let r : Bool → ℝ := fun bit ↦ if bit then a else b
  have hr_bounds : ∀ bit : Bool, r bit ∈ Icc cMin cMax := fun bit ↦ by
    cases bit <;> simp [r, cMin, cMax]
  let g : (ℕ → Bool) → List Bool → ℝ≥0 := fun x w ↦
    Real.toNNReal (r (xor (evalProgBool w x) (hStar x)) / Z w)
  have hg_coe : ∀ (x : ℕ → Bool) (w : List Bool),
      (g x w : ℝ) = r (xor (evalProgBool w x) (hStar x)) / Z w := fun x w ↦
    Real.coe_toNNReal _ (div_nonneg (hcMin_pos.le.trans (hr_bounds _).1)
      (hcMin_pos.le.trans (hZ_bounds w).1))
  have hg_meas : Measurable fun p : (ℕ → Bool) × List Bool ↦ g p.1 p.2 :=
    measurable_uncurry_of_countable_right fun w ↦
      (((Measurable.of_discrete : Measurable r).comp
        ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
          ((measurable_evalProgBool w).prodMk hNoise.measurable_hStar))).div_const
            (Z w)).real_toNNReal
  have hg_norm : ∀ w : List Bool, ∫⁻ x, (g x w : ℝ≥0∞) ∂Q_i.fst ≤ 1 := fun w ↦ by
    rw [hQi_fst]; have hZ_pos : 0 < Z w := lt_of_lt_of_le hcMin_pos (hZ_bounds w).1
    let B : Set (ℕ → Bool) := {x | evalProgBool w x ≠ hStar x}
    have hB := measurableSet_pred_disagree (measurable_evalProgBool w) hNoise.measurable_hStar
    have hg_split : (fun x : ℕ → Bool ↦ (g x w : ℝ≥0∞)) = fun x ↦
        B.indicator (fun _ ↦ ENNReal.ofReal (a / Z w)) x +
          Bᶜ.indicator (fun _ ↦ ENNReal.ofReal (b / Z w)) x := by
      ext x; by_cases hx : evalProgBool w x ≠ hStar x
      · simp [B, hx, g, r, ENNReal.ofReal]
      · push Not at hx; simp [B, hx, g, r, ENNReal.ofReal]
    rw [hg_split, lintegral_add_left (measurable_const.indicator hB),
      lintegral_indicator_const hB, lintegral_indicator_const hB.compl,
      ← ofReal_measureReal (measure_ne_top D.fst B),
      ← ofReal_measureReal (measure_ne_top D.fst Bᶜ), probReal_compl_eq_one_sub hB,
      ← ENNReal.ofReal_mul (div_nonneg ha_pos.le hZ_pos.le),
      ← ENNReal.ofReal_mul (div_nonneg hb_pos.le hZ_pos.le),
      ← ENNReal.ofReal_add (mul_nonneg (div_nonneg ha_pos.le hZ_pos.le) (hd_bounds w).1)
        (mul_nonneg (div_nonneg hb_pos.le hZ_pos.le) (sub_nonneg.2 (hd_bounds w).2)),
      show a / Z w * d w + b / Z w * (1 - d w) = Z w / Z w by dsimp [Z]; ring,
      div_self hZ_pos.ne', ENNReal.ofReal_one]
  have hg_pos : ∀ᵐ p ∂Q_i, 0 < g p.1 p.2 := ae_of_all _ fun p ↦
    Real.toNNReal_pos.2 (div_pos (lt_of_lt_of_le hcMin_pos (hr_bounds _).1)
      (lt_of_lt_of_le hcMin_pos (hZ_bounds p.2).1))
  have hg_real_meas : Measurable fun p : (ℕ → Bool) × List Bool ↦ (g p.1 p.2 : ℝ) :=
    NNReal.continuous_coe.measurable.comp hg_meas
  have hg_int : Integrable (fun p : (ℕ → Bool) × List Bool ↦ Real.log (g p.1 p.2)) Q_i :=
    (integrable_and_integral_log_le Q_i hg_real_meas (cMin / cMax) (cMax / cMin)
      (div_pos hcMin_pos hcMax_pos) fun p ↦ by
        rw [hg_coe]
        exact ⟨div_le_div₀ (hcMin_pos.le.trans (hr_bounds _).1) (hr_bounds _).1
            (lt_of_lt_of_le hcMin_pos (hZ_bounds p.2).1) (hZ_bounds p.2).2,
          div_le_div₀ hcMax_pos.le (hr_bounds _).2 hcMin_pos (hZ_bounds p.2).1⟩).1
  have hlog_meas : Measurable fun p : (ℕ → Bool) × List Bool ↦ Real.log (g p.1 p.2) :=
    Real.measurable_log.comp hg_real_meas
  have hkl := kl_conditional_bound Q_i hg_meas hg_norm hg_pos hg_int
  rw [integral_map hjoint.aemeasurable hlog_meas.aestronglyMeasurable] at hkl
  have hd_int : Integrable (fun S ↦ d (A S)) P :=
    integrable_disagreement_comp hStar hA.measurable
  have h1d_int : Integrable (fun S ↦ 1 - d (A S)) P := (integrable_const (1 : ℝ)).sub hd_int
  have hZ_val : ∫ S, Z (A S) ∂P = 1 := by
    change ∫ S, (d (A S) * a + (1 - d (A S)) * b) ∂P = 1
    rw [integral_add (hd_int.mul_const a) (h1d_int.mul_const b), integral_mul_const,
      integral_mul_const, integral_sub (integrable_const (1 : ℝ)) hd_int, integral_const,
      probReal_univ, smul_eq_mul, one_mul, show ∫ S, d (A S) ∂P = Ltilde from rfl]
    dsimp only [a, b]
    rw [mul_div_cancel₀ _ hLt0.ne', mul_div_cancel₀ _ (sub_pos.2 hLt1).ne']; ring
  have hZA_meas : Measurable fun S ↦ Z (A S) :=
    (Measurable.of_discrete : Measurable Z).comp hA.measurable
  obtain ⟨hlogZ_int, hlogZ_le⟩ := integrable_and_integral_log_le P hZA_meas cMin cMax hcMin_pos
    fun S ↦ hZ_bounds (A S)
  rw [hZ_val, Real.log_one] at hlogZ_le
  have hrZ_meas : Measurable fun b : Bool ↦ Real.log (r b) := Measurable.of_discrete
  have hrZ_int : Integrable (fun S ↦ Real.log (r (Z_i S))) P :=
    (integrable_map_measure hrZ_meas.aestronglyMeasurable hZ.aemeasurable).1
      (hmap_Z ▸ ProbabilityTheory.integrable_bernoulliMeasure true false uStar _)
  have hrZ_val :
      ∫ S, Real.log (r (Z_i S)) ∂P = LStar * Real.log a + (1 - LStar) * Real.log b := by
    rw [← integral_map hZ.aemeasurable hrZ_meas.aestronglyMeasurable, hmap_Z,
      ProbabilityTheory.integral_bernoulliMeasure]; simp [r, uStar]
  have hdecomp_ae : (fun S ↦ Real.log (g (joint S).1 (joint S).2)) =ᵐ[P]
      fun S ↦ Real.log (r (Z_i S)) - Real.log (Z (A S)) :=
    hA.ae_interpolates.mono fun S hI ↦ by
      dsimp only [joint, X_i, Z_i]
      rw [hg_coe, Real.log_div (lt_of_lt_of_le hcMin_pos (hr_bounds _).1).ne'
          (lt_of_lt_of_le hcMin_pos (hZ_bounds (A S)).1).ne',
        hI.evalProgBool_eq i, Bool.xor_comm]
  have hlower : LStar * Real.log a + (1 - LStar) * Real.log b ≤
      ∫ S, Real.log (g (joint S).1 (joint S).2) ∂P := by
    rw [integral_congr_ae hdecomp_ae, integral_sub hrZ_int hlogZ_int, hrZ_val]; linarith
  rw [InformationTheory.binaryKL_of_pos_of_lt_one uStar hLt0 hLt1,
    InformationTheory.mutualInfoRV_def]
  exact (ENNReal.ofReal_le_ofReal hlower).trans hkl

/-- Variational lower bound on input-to-program mutual information (,
`paper_generalization.tex:136-144`): `binaryKL LStar L̃ ≤ I(X_i; A(S))`. -/
theorem binaryKL_le_mutualInfoRV_input [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ}
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A) (i : Fin m) :
    InformationTheory.binaryKL ⟨LStar, hNoise.mem_Icc⟩
        ⟨expectedDisagreement D hStar A, expectedDisagreement_mem_Icc D hStar A⟩ ≤
      InformationTheory.mutualInfoRV (fun S ↦ (S i).1) A (iidSampleMeasure D m) := by
  let P := iidSampleMeasure D m; have hm : 1 ≤ m := Nat.succ_le_of_lt i.pos
  obtain ⟨_, hmap_X, hmap_Z⟩ := hNoise.map_input_xor_eq (m := m) i
  set uStar : unitInterval := ⟨LStar, hNoise.mem_Icc⟩
  set Ltilde : ℝ := expectedDisagreement D hStar A
  let X_i : (Fin m → (ℕ → Bool) × Bool) → (ℕ → Bool) := fun S ↦ (S i).1
  let Z_i : (Fin m → (ℕ → Bool) × Bool) → Bool := fun S ↦ xor (hStar (S i).1) (S i).2
  have hX : Measurable X_i := measurable_sample_input i
  have hZ : Measurable Z_i :=
    ((Measurable.of_discrete : Measurable fun q : Bool × Bool ↦ xor q.1 q.2).comp
      ((hNoise.measurable_hStar.comp hX).prodMk (measurable_sample_label i)))
  let joint : (Fin m → (ℕ → Bool) × Bool) → (ℕ → Bool) × List Bool := fun S ↦ (X_i S, A S)
  have hjoint : Measurable joint := hX.prodMk hA.measurable
  let Q_i : Measure ((ℕ → Bool) × List Bool) := P.map joint
  have hQi_prob : IsProbabilityMeasure Q_i := isProbabilityMeasure_map_of_measurable P hjoint
  have hQi_fst : Q_i.fst = D.fst := by
    rw [Measure.fst_map_prodMk₀ hX.aemeasurable hA.measurable.aemeasurable, hmap_X]
  have hQi_snd : Q_i.snd = P.map A :=
    Measure.snd_map_prodMk₀ hX.aemeasurable hA.measurable.aemeasurable
  let s_ne : Set ((ℕ → Bool) × List Bool) := {p | evalProgBool p.2 p.1 ≠ hStar p.1}
  have hs_ne : MeasurableSet s_ne :=
    ((measurable_uncurry_evalProgBool.comp measurable_swap).prodMk
      (hNoise.measurable_hStar.comp measurable_fst))
      (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 ≠ q.2})
  have hν_ne : (Q_i.fst.prod Q_i.snd).real s_ne = Ltilde := by
    have hs_lint : (Q_i.fst.prod Q_i.snd) s_ne = ENNReal.ofReal Ltilde := by
      rw [hQi_fst, hQi_snd, Measure.prod_apply_symm hs_ne]
      change ∫⁻ w : List Bool, D.fst {x | evalProgBool w x ≠ hStar x} ∂(P.map A) =
        ENNReal.ofReal (expectedDisagreement D hStar A)
      rw [lintegral_map (Measurable.of_discrete : Measurable fun w : List Bool ↦
            D.fst {x | evalProgBool w x ≠ hStar x}) hA.measurable, expectedDisagreement_def,
        ofReal_integral_eq_lintegral_ofReal (integrable_disagreement_comp hStar hA.measurable)
          (ae_of_all _ fun _ ↦ measureReal_nonneg)]
      exact lintegral_congr fun S ↦ (ofReal_measureReal (measure_ne_top D.fst _)).symm
    rw [Measure.real, hs_lint, ENNReal.toReal_ofReal (expectedDisagreement_nonneg D hStar A)]
  have hbool : ∀ a b : Bool, (xor b a = true ↔ a ≠ b) ∧ (xor b a = false ↔ a = b) := by decide
  rcases hNoise.mem_Icc.1.eq_or_lt with hL0 | hL0
  · have hlt1 : Ltilde < 1 := expectedDisagreement_lt_one_of_lt_one hNoise (by linarith) hm hA
    have hZ0 : P (Z_i ⁻¹' {true}) = 0 := by
      rw [← Measure.map_apply hZ (measurableSet_singleton true), hmap_Z,
        show uStar = 0 from Subtype.ext hL0.symm, ProbabilityTheory.bernoulliMeasure_zero]; simp
    have hQ_ne0 : Q_i s_ne = 0 := by
      rw [Measure.map_apply hjoint hs_ne]
      exact measure_mono_null (fun S (hS : evalProgBool (A S) (S i).1 ≠ hStar (S i).1) ↦ by
        by_cases hI : Interpolates S (A S)
        · refine Or.inl (show xor (hStar (S i).1) (S i).2 = true by
            rw [← hI.evalProgBool_eq i]; exact (hbool _ _).1.2 hS)
        · exact Or.inr hI) (measure_union_null hZ0 (ae_iff.1 hA.ae_interpolates))
    have hμs : Q_i.real s_neᶜ = 1 := by
      rw [probReal_compl_eq_one_sub hs_ne, Measure.real, hQ_ne0, ENNReal.toReal_zero, sub_zero]
    have hνs : (Q_i.fst.prod Q_i.snd).real s_neᶜ = 1 - Ltilde := by
      rw [probReal_compl_eq_one_sub hs_ne, hν_ne]
    rw [show uStar = 0 from Subtype.ext hL0.symm, InformationTheory.binaryKL_zero_left hlt1,
      InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
    change ENNReal.ofReal (-Real.log (1 - Ltilde)) ≤ _; rw [← hνs]
    exact InformationTheory.ofReal_neg_log_measureReal_le_klDiv hs_ne.compl hμs (by linarith)
  · rcases hNoise.mem_Icc.2.eq_or_lt with hL1 | hL1
    · have hpos : 0 < Ltilde := expectedDisagreement_pos_of_pos hNoise hL0 hm hA
      have hZ1 : P (Z_i ⁻¹' {false}) = 0 := by
        rw [← Measure.map_apply hZ (measurableSet_singleton false), hmap_Z,
          show uStar = 1 from Subtype.ext hL1, ProbabilityTheory.bernoulliMeasure_one]; simp
      have hQ_eq0 : Q_i s_neᶜ = 0 := by
        rw [Measure.map_apply hjoint hs_ne.compl]
        exact measure_mono_null (fun S (hS : ¬evalProgBool (A S) (S i).1 ≠ hStar (S i).1) ↦ by
          by_cases hI : Interpolates S (A S)
          · refine Or.inl (show xor (hStar (S i).1) (S i).2 = false by
              rw [← hI.evalProgBool_eq i]; exact (hbool _ _).2.2 (not_not.1 hS))
          · exact Or.inr hI) (measure_union_null hZ1 (ae_iff.1 hA.ae_interpolates))
      have hμs : Q_i.real s_ne = 1 := by
        linarith [probReal_compl_eq_one_sub (μ := Q_i) hs_ne,
          show Q_i.real s_neᶜ = 0 by simp [Measure.real, hQ_eq0]]
      rw [show uStar = 1 from Subtype.ext hL1, InformationTheory.binaryKL_one_left hpos,
        InformationTheory.mutualInfoRV_def, InformationTheory.mutualInfo_def]
      change ENNReal.ofReal (-Real.log Ltilde) ≤ _; rw [← hν_ne]
      exact InformationTheory.ofReal_neg_log_measureReal_le_klDiv hs_ne hμs (by linarith)
    · exact binaryKL_le_mutualInfoRV_input_interior hNoise hL0 hL1 hA i

/-- **Random-label-noise mutual-information KL bound** (, Part
`\eqref{eq:wellA}`, `paper_generalization.tex:91-96`). -/
theorem mutual_info_uc_kl [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    let uStar : unitInterval := ⟨LStar, hNoise.mem_Icc⟩
    let uTilde : unitInterval :=
      ⟨expectedDisagreement D hStar A, expectedDisagreement_mem_Icc D hStar A⟩
    InformationTheory.binaryKL uStar uTilde ≠ ∞ ∧
      (binaryKLBits uStar uTilde).toReal ≤
        ((∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) -
          (m : ℝ) * binEntropyBits LStar) / m := by
  intro uStar uTilde; let P := iidSampleMeasure D m
  have hkl_fin : InformationTheory.binaryKL uStar uTilde ≠ ∞ :=
    binaryKL_expectedDisagreement_ne_top hNoise hm hA
  refine ⟨hkl_fin, ?_⟩
  have hcoord : ∀ i : Fin m, InformationTheory.binaryKL uStar uTilde +
      ENNReal.ofReal (Real.binEntropy LStar) ≤
        InformationTheory.mutualInfoRV (Function.eval i) A P := fun i ↦ by
    have hch := mutual_info_chain (P := P) (measurable_sample_input i).aemeasurable
      (measurable_sample_label i).aemeasurable hA.measurable.aemeasurable
    rw [show (fun S : Fin m → (ℕ → Bool) × Bool ↦ ((S i).1, (S i).2)) = Function.eval i from rfl,
      condMutualInfoRV_label_eq_binEntropy hNoise hA i, add_comm] at hch
    rw [hch]; gcongr; exact binaryKL_le_mutualInfoRV_input hNoise hA i
  have hsum : (m : ℝ≥0∞) * (InformationTheory.binaryKL uStar uTilde +
      ENNReal.ofReal (Real.binEntropy LStar)) ≤
        ENNReal.ofReal (Real.log 2 * ∫ S, ((A S).length : ℝ) ∂P) :=
    calc (m : ℝ≥0∞) * (InformationTheory.binaryKL uStar uTilde +
            ENNReal.ofReal (Real.binEntropy LStar))
        = ∑ _i : Fin m, (InformationTheory.binaryKL uStar uTilde +
            ENNReal.ofReal (Real.binEntropy LStar)) := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ i : Fin m, InformationTheory.mutualInfoRV (Function.eval i) A P :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
      _ ≤ InformationTheory.mutualInfoRV id A P := sum_mutualInfoRV_eval_le_id hA.measurable
      _ ≤ ENNReal.ofReal (Real.log 2 * ∫ S, ((A S).length : ℝ) ∂P) :=
            mutualInfoRV_id_le_expected_length hA hint
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hreal := ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hlog.le (integral_nonneg fun _ ↦ Nat.cast_nonneg _)) hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_add hkl_fin ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Real.binEntropy_nonneg hNoise.mem_Icc.1 hNoise.mem_Icc.2)] at hreal
  rw [binaryKLBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog.le, binEntropyBits_def,
    le_div_iff₀ hm_pos]
  have hdiv_le : (m : ℝ) * ((InformationTheory.binaryKL uStar uTilde).toReal +
      Real.binEntropy LStar) / Real.log 2 ≤ ∫ S, ((A S).length : ℝ) ∂P :=
    (div_le_iff₀ hlog).2 (by linarith)
  linarith [show (InformationTheory.binaryKL uStar uTilde).toReal / Real.log 2 * m +
      m * (Real.binEntropy LStar / Real.log 2) =
      (m : ℝ) * ((InformationTheory.binaryKL uStar uTilde).toReal +
        Real.binEntropy LStar) / Real.log 2 by ring]

/-- Strong-Pinsker disagreement bound `|L̃ - LStar| ≤ 2 R + √(2 LStar R)`
(`paper_generalization.tex:147`). -/
theorem abs_expectedDisagreement_sub_le [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    let R := ((∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) -
      (m : ℝ) * binEntropyBits LStar) / m
    0 ≤ R ∧ |expectedDisagreement D hStar A - LStar| ≤ 2 * R + Real.sqrt (2 * LStar * R) := by
  intro R
  let uStar : unitInterval := ⟨LStar, hNoise.mem_Icc⟩
  let uTilde : unitInterval :=
    ⟨expectedDisagreement D hStar A, expectedDisagreement_mem_Icc D hStar A⟩
  obtain ⟨hfin, hKR⟩ := mutual_info_uc_kl hNoise hm hA hint
  set K : ℝ := (binaryKLBits uStar uTilde).toReal
  refine ⟨ENNReal.toReal_nonneg.trans hKR, ?_⟩
  have hsp := strong_pinsker hfin
  have hsqrt : Real.sqrt (2 * LStar * K) ≤ Real.sqrt (2 * LStar * R) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hKR (mul_nonneg zero_le_two hNoise.mem_Icc.1))
  change |(uTilde : ℝ) - uStar| ≤ 2 * R + Real.sqrt (2 * LStar * R); linarith

/-- Tight excess-error bound `|ruleError D A - ellSamp LStar| ≤ 2 R + √(2 LStar R)`
(`paper_generalization.tex:147`). -/
theorem abs_ruleError_sub_ellSamp_le [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    let R := ((∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) -
      (m : ℝ) * binEntropyBits LStar) / m
    |ruleError D A - ellSamp LStar| ≤ 2 * R + Real.sqrt (2 * LStar * R) := by
  intro R; obtain ⟨_, hdis⟩ := abs_expectedDisagreement_sub_le hNoise hm hA hint
  have hgap := congrArg abs (hNoise.ruleError_sub_ellSamp_eq hA.measurable); rw [abs_mul] at hgap
  have habs1 : |1 - 2 * LStar| ≤ 1 :=
    abs_le.2 ⟨by linarith [hNoise.mem_Icc.2], by linarith [hNoise.mem_Icc.1]⟩
  rw [hgap]; exact ((mul_le_mul_of_nonneg_right habs1 (abs_nonneg _)).trans_eq (one_mul _)).trans
    hdis

/-- **Random-label-noise generalization error bound** (, Part
`\eqref{eq:wellB}`, `paper_generalization.tex:98-100`): with excess per-sample description length
`R = (E[|A(S)|] - m · H(LStar)) / m`, we have `0 ≤ R` and
`|L_D(A) - 2 LStar (1 - LStar)| ≤ 2 (R + √(LStar · R))`. -/
theorem mutual_info_uc_error [IsProbabilityMeasure D]
    (hNoise : HasRandomLabelNoise D hStar LStar) {m : ℕ} (hm : 1 ≤ m)
    {A : (Fin m → (ℕ → Bool) × Bool) → List Bool} (hA : IsInterpolatingRule D A)
    (hint : Integrable (fun S ↦ ((A S).length : ℝ)) (iidSampleMeasure D m)) :
    let R := ((∫ S, ((A S).length : ℝ) ∂(iidSampleMeasure D m)) -
      (m : ℝ) * binEntropyBits LStar) / m
    0 ≤ R ∧ |ruleError D A - ellSamp LStar| ≤ 2 * (R + Real.sqrt (LStar * R)) := by
  intro R; obtain ⟨hR_nn, _⟩ := abs_expectedDisagreement_sub_le hNoise hm hA hint
  have htight : |ruleError D A - ellSamp LStar| ≤ 2 * R + Real.sqrt (2 * LStar * R) :=
    abs_ruleError_sub_ellSamp_le hNoise hm hA hint
  have hsqrt : Real.sqrt (2 * LStar * R) ≤ 2 * Real.sqrt (LStar * R) :=
    calc Real.sqrt (2 * LStar * R)
        ≤ Real.sqrt (4 * (LStar * R)) :=
            Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hNoise.mem_Icc.1 hR_nn])
      _ = Real.sqrt 4 * Real.sqrt (LStar * R) := Real.sqrt_mul (by norm_num) _
      _ = 2 * Real.sqrt (LStar * R) := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hR_nn, by linarith⟩

end RandomLabelNoiseGeneralization

end Papers.arxiv_2302_07263

end

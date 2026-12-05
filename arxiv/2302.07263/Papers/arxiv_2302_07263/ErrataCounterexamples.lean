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

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2302_07263.ErratumAsymmetricModel
public import Papers.arxiv_2302_07263.ErratumGatedBounds
public import Papers.arxiv_2302_07263.GeneralizationBounds
public import Papers.arxiv_2302_07263.HashInterpolation
public import Papers.arxiv_2302_07263.InfoTheoryBounds
public import Papers.arxiv_2302_07263.LearningSetup
public import Papers.arxiv_2302_07263.OracleLanguage

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FinCases

/-!
# Counterexamples for Source Discrepancies in `arXiv:2302.07263v1`

Constructs self-contained counterexamples on canonical carriers for the three source discrepancies
in Manoj and Srebro (`arXiv:2302.07263v1`):

1. **Corollary  (`paper_results.tex:72`)**: `asymmetricNoiseSource` and
   `erratum_firstBitProg` satisfy every standing and local hypothesis including `Y ⟂ X | h★(X)`,
   yet `ruleError` converges to `3 / 16` rather than `ellSamp (1 / 8) = 7 / 32`.
2. **Theorem  (`paper_interpolation.tex:44`)**: no prefix-free
   language (`ValidOracleProg` or arbitrary) admits `O(1)` additive overhead over
   `m H(k / m) + 3 log₂ m + log₂ b`.
3. **Lemma  (`appendix.tex:134-139`)**: the printed numerator
   `(m - k⁺)` yields `3 / 2 ∉ [0, 1]` on a 4-point sample, whereas `(k - k⁺)` yields `1 / 2`.

## Source correspondence
`paper_results.tex` (, lines 72–74),
`paper_interpolation.tex` (, line 44),
`appendix.tex` (, lines 134–139).

## Formalization Notes
* Formal disproofs `erratum_cor_limit_disproof`, `erratum_no_const_overhead_prefix_free`,
  `erratum_no_const_overhead_validOracleProg`, and `erratum_removing_duplicates_printed_numerator`.
-/

public section

namespace Papers.arxiv_2302_07263

open Computability InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### 1. Erratum 1: Conditional independence vs. independent flip noise (`cor:limit`) -/

section ErratumCorLimit

private noncomputable def erratum_d0 (w : List Bool) : ℝ :=
  erratum_uniformSeq.real {x | x 0 = false ∧ evalProgBool w x = true} * 2

private noncomputable def erratum_d1 (w : List Bool) : ℝ :=
  erratum_uniformSeq.real {x | x 0 = true ∧ evalProgBool w x = false} * 2

private lemma erratum_d_mem_Icc (b c : Bool) (w : List Bool) :
    erratum_uniformSeq.real {x | x 0 = b ∧ evalProgBool w x = c} * 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg measureReal_nonneg (by norm_num), by
    have hs : {x : ℕ → Bool | x 0 = b ∧ evalProgBool w x = c} ⊆ {x | x 0 = b} := fun _ h ↦ h.1
    linarith [(measureReal_mono hs (measure_ne_top erratum_uniformSeq _)).trans_eq
      (erratum_uniformSeq_bit0 b).2]⟩

private lemma erratum_d0_mem_Icc (w : List Bool) : erratum_d0 w ∈ Icc (0 : ℝ) 1 :=
  erratum_d_mem_Icc false true w

private lemma erratum_d1_mem_Icc (w : List Bool) : erratum_d1 w ∈ Icc (0 : ℝ) 1 :=
  erratum_d_mem_Icc true false w

private lemma erratum_popError_eq_d0_d1 (w : List Bool) :
    popError asymmetricNoiseSource w =
      (1 / 2 : ℝ) * erratum_d0 w + (1 / 4 : ℝ) * erratum_d1 w + 1 / 8 := by
  rw [popError_def, erratum_popErrorFn (measurable_evalProgBool w), erratum_d0, erratum_d1]; ring

private lemma erratum_prob_agree_eq_d0_d1 (w : List Bool) :
    asymmetricNoiseSource.real {xy | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2} =
      (1 / 2 : ℝ) * (1 - erratum_d0 w) ∧
    asymmetricNoiseSource.real {xy | xy.1 0 = true ∧ xy.2 = false ∧ evalProgBool w xy.1 = xy.2} =
      (1 / 8 : ℝ) * erratum_d1 w ∧
    asymmetricNoiseSource.real {xy | xy.1 0 = true ∧ xy.2 = true ∧ evalProgBool w xy.1 = xy.2} =
      (3 / 8 : ℝ) * (1 - erratum_d1 w) := by
  let S (b f0 y : Bool) : Set ((ℕ → Bool) × Bool) :=
    {xy | xy.1 0 = b ∧ xy.1 ∈ {x | evalProgBool w x = f0} ∧ xy.2 = y}
  have hm (b : Bool) : MeasurableSet {x : ℕ → Bool | evalProgBool w x = b} :=
    (measurable_evalProgBool w) (measurableSet_singleton b)
  have hd : Disjoint (S false false false) (S false true true) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [S, mem_ofPred_eq] at h1 h2; exact Bool.false_ne_true (h1.2.2.symm.trans h2.2.2)
  have hs0 : {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2} =
      S false false false ∪ S false true true := by
    ext ⟨x, y⟩; cases y <;> cases hw : evalProgBool w x <;> simp [S, hw]
  have hs1 (y : Bool) : {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y ∧
      evalProgBool w xy.1 = xy.2} = S true y y := by
    ext ⟨x, y'⟩; cases y <;> cases y' <;> cases hw : evalProgBool w x <;> simp [S, hw]
  refine ⟨?_, ?_, ?_⟩
  · have hStt : MeasurableSet (S false true true) := by
      rw [show S false true true = {xy | xy.1 0 = false} ∩
          (Prod.fst ⁻¹' {x | evalProgBool w x = true} ∩ Prod.snd ⁻¹' {true}) by
        ext ⟨x, z⟩; simp [S]]
      exact (erratum_mset_xy0 false).inter ((measurable_fst (hm true)).inter
        (measurable_snd (measurableSet_singleton true)))
    rw [hs0, measureReal_union hd hStt,
      erratum_asymmetric_real (hm false) false false, erratum_asymmetric_real (hm true) false true]
    norm_num [erratum_d0]
    change erratum_uniformSeq.real {x | x 0 = false ∧ evalProgBool w x = false} = _
    linarith [erratum_split_bit false (measurable_evalProgBool w)]
  · rw [hs1 false, erratum_asymmetric_real (hm false) true false]; norm_num [erratum_d1]
    change erratum_uniformSeq.real {x | x 0 = true ∧ evalProgBool w x = false} * (1 / 4) = _; ring
  · rw [hs1 true, erratum_asymmetric_real (hm true) true true]; norm_num [erratum_d1]
    change erratum_uniformSeq.real {x | x 0 = true ∧ evalProgBool w x = true} * (3 / 4) = _
    linarith [erratum_split_bit true (measurable_evalProgBool w)]

private noncomputable def erratum_dBar0 (m : ℕ) : ℝ :=
  ∫ S, erratum_d0 (mdlProgram S) ∂(iidSampleMeasure asymmetricNoiseSource m)

private noncomputable def erratum_dBar1 (m : ℕ) : ℝ :=
  ∫ S, erratum_d1 (mdlProgram S) ∂(iidSampleMeasure asymmetricNoiseSource m)

private lemma erratum_d_int (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    Integrable (fun S : Fin m → (ℕ → Bool) × Bool ↦ f (mdlProgram S))
      (iidSampleMeasure asymmetricNoiseSource m) :=
  Integrable.of_bound ((Measurable.of_discrete (α := List Bool) (f := f)).comp
    measurable_mdlProgram).aestronglyMeasurable 1
    (ae_of_all _ fun S ↦ by rw [Real.norm_of_nonneg (hf _).1]; exact (hf _).2)

private lemma erratum_dBar_mem_Icc (f : List Bool → ℝ) (hf : ∀ w, f w ∈ Icc (0 : ℝ) 1) (m : ℕ) :
    ∫ S, f (mdlProgram S) ∂(iidSampleMeasure asymmetricNoiseSource m) ∈ Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun _ ↦ (hf _).1, by
    simpa using integral_mono (erratum_d_int f hf m) (integrable_const 1) fun _ ↦ (hf _).2⟩

private lemma erratum_dBar0_mem_Icc (m : ℕ) : erratum_dBar0 m ∈ Icc (0 : ℝ) 1 :=
  erratum_dBar_mem_Icc erratum_d0 erratum_d0_mem_Icc m

private lemma erratum_dBar1_mem_Icc (m : ℕ) : erratum_dBar1 m ∈ Icc (0 : ℝ) 1 :=
  erratum_dBar_mem_Icc erratum_d1 erratum_d1_mem_Icc m

private lemma erratum_not_ae_fiber_null {m : ℕ} (i₀ : Fin m) (b y : Bool)
    (hfib : asymmetricNoiseSource {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} ≠ 0)
    (hae : ∀ᵐ S ∂(iidSampleMeasure asymmetricNoiseSource m),
      erratum_uniformSeq {x : ℕ → Bool | x 0 = b ∧ evalProgBool (mdlProgram S) x = y} = 0) :
    False := by
  let P := iidSampleMeasure asymmetricNoiseSource m
  have haeI := (isInterpolatingRule_iff.1
    (isInterpolatingRule_mdlProgram erratum_labelConsistent_asymmetricNoiseSource m)).2
  let Bad := ⋃ w : {w | erratum_uniformSeq {x | x 0 = b ∧ evalProgBool w x = y} = 0},
    {S : Fin m → (ℕ → Bool) × Bool | (S i₀).1 0 = b ∧ evalProgBool w.1 (S i₀).1 = y}
  have hBad_null : P Bad = 0 := measure_iUnion_null fun w ↦ by
    have hmap : P.map (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) =
        erratum_uniformSeq := by
      rw [← Measure.map_map measurable_fst (measurable_pi_apply i₀), map_eval_iidSampleMeasure i₀]
      have hm_map : Measurable (fun p : (ℕ → Bool) × Bool ↦ (p.1, p.1 0 && p.2)) :=
        measurable_fst.prodMk <| (Measurable.of_discrete (α := Bool × Bool)
          (f := fun q ↦ q.1 && q.2)).comp
          ((((measurable_pi_apply 0 : Measurable fun x : ℕ → Bool ↦ x 0)).comp
            measurable_fst).prodMk measurable_snd)
      change asymmetricNoiseSource.fst = erratum_uniformSeq
      rw [Measure.fst, asymmetricNoiseSource_def, Measure.map_map measurable_fst hm_map,
        show Prod.fst ∘ (fun p : (ℕ → Bool) × Bool ↦ (p.1, p.1 0 && p.2)) = Prod.fst from rfl]
      exact Measure.fst_prod
    rw [show {S | (S i₀).1 0 = b ∧ evalProgBool w.1 (S i₀).1 = y} =
        (Prod.fst ∘ fun f : Fin m → (ℕ → Bool) × Bool ↦ f i₀) ⁻¹'
          ({x : ℕ → Bool | x 0 = b} ∩ evalProgBool w.1 ⁻¹' {y}) by ext S; simp,
      ← Measure.map_apply (measurable_fst.comp (measurable_pi_apply i₀))
        ((erratum_mset_bit0 b).inter ((measurable_evalProgBool w.1) (measurableSet_singleton y))),
      hmap]
    exact w.2
  have hae_not : ∀ᵐ S ∂P, S ∉ Bad := ae_iff.2 (by convert hBad_null using 2; ext S; simp)
  have hae0 : ∀ᵐ S ∂P, ¬((S i₀).1 0 = b ∧ (S i₀).2 = y) := by
    filter_upwards [hae, hae_not, haeI] with S hgw hnot hI
    rintro ⟨hx, hy⟩
    exact hnot (mem_iUnion.2 ⟨⟨mdlProgram S, hgw⟩, hx, by rw [hI.evalProgBool_eq i₀, hy]⟩)
  refine hfib ?_
  have hmfib : MeasurableSet {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} := by
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} =
        {xy : (ℕ → Bool) × Bool | xy.1 0 = b} ∩ Prod.snd ⁻¹' {y} by ext ⟨x, z⟩; simp]
    exact (erratum_mset_xy0 b).inter (measurable_snd (measurableSet_singleton y))
  rw [← map_eval_iidSampleMeasure (D := asymmetricNoiseSource) i₀,
    Measure.map_apply (measurable_pi_apply i₀) hmfib]
  simpa using ae_iff.1 hae0

private lemma erratum_ae_d_eq {m : ℕ} (d : List Bool → ℝ) (hd : ∀ w, d w ∈ Icc (0 : ℝ) 1)
    (c : ℝ) (hc : c = 0 ∨ c = 1)
    (hint : ∫ S, d (mdlProgram S) ∂(iidSampleMeasure asymmetricNoiseSource m) = c) :
    ∀ᵐ S ∂(iidSampleMeasure asymmetricNoiseSource m), d (mdlProgram S) = c := by
  have hm_int := erratum_d_int d hd m
  rcases hc with rfl | rfl
  · exact (integral_eq_zero_iff_of_nonneg (fun S ↦ (hd _).1) hm_int).1 hint
  · refine ((integral_eq_zero_iff_of_nonneg (fun S ↦ sub_nonneg.2 (hd _).2)
      ((integrable_const 1).sub hm_int)).1 ?_).mono fun _ h ↦ by dsimp at h; linarith
    rw [integral_sub (integrable_const 1) hm_int, integral_const, probReal_univ, smul_eq_mul,
      one_mul, hint, sub_self]

private lemma erratum_dBar_strict_bounds {m : ℕ} (hm : 1 ≤ m) :
    erratum_dBar0 m < 1 ∧ 0 < erratum_dBar1 m ∧ erratum_dBar1 m < 1 := by
  have hfib (b y : Bool) (hne : ¬(b = false ∧ y = true)) :
      asymmetricNoiseSource {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} ≠ 0 := by
    have hev := erratum_asymmetric_apply MeasurableSet.univ b y
    rw [inter_univ, (erratum_uniformSeq_bit0 b).1] at hev
    rw [show {xy : (ℕ → Bool) × Bool | xy.1 0 = b ∧ xy.2 = y} =
      {xy | xy.1 0 = b ∧ xy.1 ∈ univ ∧ xy.2 = y} by ext; simp, hev]
    cases b <;> cases y <;> simp_all
  refine ⟨(erratum_dBar0_mem_Icc m).2.lt_of_ne fun h ↦
      erratum_not_ae_fiber_null ⟨0, hm⟩ false false (hfib false false (by decide))
        ((erratum_ae_d_eq _ erratum_d0_mem_Icc 1 (.inr rfl) h).mono fun S hS ↦
          (measureReal_eq_zero_iff (μ := erratum_uniformSeq)).1 (by
            dsimp [erratum_d0] at hS
            linarith [erratum_split_bit false (measurable_evalProgBool (mdlProgram S))])),
    (erratum_dBar1_mem_Icc m).1.lt_of_ne' fun h ↦
      erratum_not_ae_fiber_null ⟨0, hm⟩ true false (hfib true false (by decide))
        ((erratum_ae_d_eq _ erratum_d1_mem_Icc 0 (.inl rfl) h).mono fun S hS ↦
          (measureReal_eq_zero_iff (μ := erratum_uniformSeq)).1 (by
            dsimp [erratum_d1] at hS; linarith)),
    (erratum_dBar1_mem_Icc m).2.lt_of_ne fun h ↦
      erratum_not_ae_fiber_null ⟨0, hm⟩ true true (hfib true true (by decide))
        ((erratum_ae_d_eq _ erratum_d1_mem_Icc 1 (.inr rfl) h).mono fun S hS ↦
          (measureReal_eq_zero_iff (μ := erratum_uniformSeq)).1 (by
            dsimp [erratum_d1] at hS
            linarith [erratum_split_bit true (measurable_evalProgBool (mdlProgram S))]))⟩

private lemma erratum_integral_boolPair (f : Bool → Bool → ℝ) :
    ∫ xy : (ℕ → Bool) × Bool, f (xy.1 0) xy.2 ∂asymmetricNoiseSource =
      (1 / 2 : ℝ) * f false false + (1 / 8 : ℝ) * f true false + (3 / 8 : ℝ) * f true true := by
  let E (b y : Bool) : Set ((ℕ → Bool) × Bool) := {xy | xy.1 0 = b ∧ xy.2 = y}
  have hEm (b y : Bool) : MeasurableSet (E b y) := by
    rw [show E b y = {xy : (ℕ → Bool) × Bool | xy.1 0 = b} ∩ Prod.snd ⁻¹' {y} by
      ext ⟨x, z⟩; simp [E]]
    exact (erratum_mset_xy0 b).inter (measurable_snd (measurableSet_singleton y))
  have hEr (b y : Bool) : asymmetricNoiseSource.real (E b y) =
      if b = false then (if y = false then 1 / 2 else 0)
      else (if y = false then 1 / 8 else 3 / 8) := by
    have h := erratum_asymmetric_real_univ b y; cases b <;> cases y <;> norm_num at h ⊢ <;> exact h
  have hi (b y : Bool) : Integrable ((E b y).indicator fun _ ↦ f b y) asymmetricNoiseSource :=
    (integrable_const (f b y)).indicator (hEm b y)
  have hi23 : Integrable (fun xy ↦ (E true false).indicator (fun _ ↦ f true false) xy +
      (E true true).indicator (fun _ ↦ f true true) xy) asymmetricNoiseSource :=
    (hi _ _).add (hi _ _)
  have hae : (fun xy : (ℕ → Bool) × Bool ↦ f (xy.1 0) xy.2) =ᵐ[asymmetricNoiseSource] fun xy ↦
      (E false false).indicator (fun _ ↦ f false false) xy +
      ((E true false).indicator (fun _ ↦ f true false) xy +
       (E true true).indicator (fun _ ↦ f true true) xy) :=
    ae_iff.2 (measure_mono_null (t := E false true) (fun ⟨x, y⟩ h ↦ by
        by_contra h'; apply h; cases hx : x 0 <;> cases y <;> simp_all [E])
      (by simpa [E] using erratum_asymmetric_apply MeasurableSet.univ false true))
  rw [integral_congr_ae hae, integral_add (hi _ _) hi23, integral_add (hi _ _) (hi _ _),
    integral_indicator_const _ (hEm _ _), integral_indicator_const _ (hEm _ _),
    integral_indicator_const _ (hEm _ _), smul_eq_mul, smul_eq_mul, smul_eq_mul, hEr, hEr, hEr]
  norm_num; ring

private lemma erratum_integral_d0_d1 (m : ℕ) (k0 a0 a1 : ℝ) :
    ∫ S, (k0 + a0 * erratum_d0 (mdlProgram S) + a1 * erratum_d1 (mdlProgram S))
      ∂(iidSampleMeasure asymmetricNoiseSource m) =
      k0 + a0 * erratum_dBar0 m + a1 * erratum_dBar1 m := by
  let P := iidSampleMeasure asymmetricNoiseSource m
  have hm0 := (erratum_d_int erratum_d0 erratum_d0_mem_Icc m).const_mul a0
  have hm1 := (erratum_d_int erratum_d1 erratum_d1_mem_Icc m).const_mul a1
  have h01 : Integrable (fun S ↦ k0 + a0 * erratum_d0 (mdlProgram S)) P :=
    (integrable_const k0).add hm0
  rw [integral_add h01 hm1, integral_add (integrable_const k0) hm0, integral_const,
    probReal_univ, smul_eq_mul, one_mul, integral_const_mul, integral_const_mul]; rfl

private lemma erratum_kl_lower_bound {m : ℕ} (hm : 1 ≤ m) :
    (1 / 2 : ℝ) * (-Real.logb 2 (1 - erratum_dBar0 m)) + (1 / 2 : ℝ) * (binEntropyBits (1 / 4) +
        (binaryKLBits ⟨1 / 4, by norm_num⟩ ⟨erratum_dBar1 m, erratum_dBar1_mem_Icc m⟩).toReal) ≤
      (∫ S, (mdlLength S : ℝ) ∂(iidSampleMeasure asymmetricNoiseSource m)) / m := by
  classical
  let P := iidSampleMeasure asymmetricNoiseSource m
  have hA := isInterpolatingRule_mdlProgram erratum_labelConsistent_asymmetricNoiseSource m
  obtain ⟨hA_meas, hA_ae⟩ := isInterpolatingRule_iff.1 hA
  have hint_len : Integrable (fun S ↦ ((mdlProgram S).length : ℝ)) P := by
    simpa only [mdlLength_def] using integrable_mdlLength
      erratum_labelConsistent_asymmetricNoiseSource hm
      (erratum_integrable_logb_disambigPrefixLen hm)
  have hfin_id := mutualInfoRV_id_ne_top_of_isInterpolatingRule hA hint_len
  have hsum_le := sum_mutualInfoRV_eval_le_id (D := asymmetricNoiseSource) hA_meas
  have hcoord_fin (i : Fin m) : mutualInfoRV (Function.eval i) (mdlProgram (m := m)) P ≠ ∞ :=
    ne_top_of_le_ne_top hfin_id
      ((Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ i)).trans hsum_le)
  obtain ⟨hd0_lt, hd1_pos, hd1_lt⟩ := erratum_dBar_strict_bounds hm
  set μ0 : ℝ := 1 - erratum_dBar0 m; set μ1 : ℝ := erratum_dBar1 m
  have hμ0_pos : 0 < μ0 := sub_pos.2 hd0_lt; have h1μ1_pos : 0 < 1 - μ1 := sub_pos.2 hd1_lt
  let c0 := μ0⁻¹; let c1F := μ1⁻¹; let c1T := (1 - μ1)⁻¹
  have hc0_pos : 0 < c0 := inv_pos.2 hμ0_pos; have hc1F_pos : 0 < c1F := inv_pos.2 hd1_pos
  have hc1T_pos : 0 < c1T := inv_pos.2 h1μ1_pos
  let cMin := min c0 (min c1F c1T); let cMax := max c0 (max c1F c1T)
  let Z (w : List Bool) : ℝ := (1 / 2 : ℝ) * (1 - erratum_d0 w) * c0 +
    (1 / 8 : ℝ) * erratum_d1 w * c1F + (3 / 8 : ℝ) * (1 - erratum_d1 w) * c1T
  have hZ_bounds (w : List Bool) : Z w ∈ Icc (cMin / 8) cMax := by
    obtain ⟨_, _⟩ := erratum_d0_mem_Icc w; obtain ⟨_, _⟩ := erratum_d1_mem_Icc w
    have hc : (1 / 2 : ℝ) * (1 - erratum_d0 w) + (1 / 8 : ℝ) * erratum_d1 w +
        (3 / 8 : ℝ) * (1 - erratum_d1 w) ∈ Icc (1 / 8 : ℝ) 1 := ⟨by linarith, by linarith⟩
    refine ⟨by dsimp [Z]; nlinarith [hc.1, min_le_left c0 (min c1F c1T),
      (min_le_right c0 _).trans (min_le_left c1F c1T),
      (min_le_right c0 _).trans (min_le_right c1F c1T)],
      by dsimp [Z]; nlinarith [hc.2, le_max_left c0 (max c1F c1T),
      (le_max_left c1F c1T).trans (le_max_right c0 _),
      (le_max_right c1F c1T).trans (le_max_right c0 _)]⟩
  have hcMin_pos : 0 < cMin / 8 := div_pos (lt_min hc0_pos (lt_min hc1F_pos hc1T_pos)) (by norm_num)
  have hZ_pos (w : List Bool) : 0 < Z w := lt_of_lt_of_le hcMin_pos (hZ_bounds w).1
  have hZm : Measurable fun S ↦ Z (mdlProgram S) :=
    (Measurable.of_discrete (α := List Bool) (f := Z)).comp hA_meas
  have hZ_int : Integrable (fun S ↦ Z (mdlProgram S)) P := Integrable.of_bound
    hZm.aestronglyMeasurable cMax (ae_of_all _ fun _ ↦
      (Real.norm_of_nonneg (hZ_pos _).le).trans_le (hZ_bounds _).2)
  have hZ_log_int : Integrable (fun S ↦ Real.log (Z (mdlProgram S))) P := Integrable.of_bound
    (Real.measurable_log.comp hZm).aestronglyMeasurable (max |Real.log (cMin / 8)| |Real.log cMax|)
    (ae_of_all _ fun _ ↦ by rw [Real.norm_eq_abs, abs_le]; exact
      ⟨(neg_abs_le _ |>.trans' <| neg_le_neg (le_max_left _ _)).trans (Real.log_le_log hcMin_pos
        (hZ_bounds _).1), (Real.log_le_log (hZ_pos _) (hZ_bounds _).2).trans
        ((le_abs_self _).trans (le_max_right _ _))⟩)
  have hlogZ_le : ∫ S, Real.log (Z (mdlProgram S)) ∂P ≤ 0 := by
    have hZ_exp : ∫ S, Z (mdlProgram S) ∂P = 1 := by
      rw [show (fun S ↦ Z (mdlProgram S)) = fun S ↦ ((1 / 2 : ℝ) * c0 + (3 / 8 : ℝ) * c1T) +
          (-(1 / 2 : ℝ) * c0) * erratum_d0 (mdlProgram S) +
          ((1 / 8 : ℝ) * c1F - (3 / 8 : ℝ) * c1T) * erratum_d1 (mdlProgram S) from
          funext fun S ↦ by dsimp [Z]; ring,
        erratum_integral_d0_d1, show erratum_dBar0 m = 1 - μ0 by dsimp [μ0]; ring]
      change _ + _ * (1 - μ0) + _ * μ1 = 1
      dsimp only [c0, c1F, c1T]; field_simp [hμ0_pos.ne', hd1_pos.ne', h1μ1_pos.ne']; ring
    have hZ_sub : Integrable (fun S ↦ Z (mdlProgram S) - 1) P := hZ_int.sub (integrable_const 1)
    refine (integral_mono hZ_log_int hZ_sub fun S ↦ Real.log_le_sub_one_of_pos (hZ_pos _)).trans_eq
      (by rw [integral_sub hZ_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hZ_exp, sub_self])
  let rBool (q : Bool × Bool) : ℝ := if q.1 = false then c0 else if q.2 = false then c1F else c1T
  have hrBool_pos (q : Bool × Bool) : 0 < rBool q := by dsimp [rBool]; split_ifs <;> assumption
  have hcoord_lb (i : Fin m) : (1 / 2 : ℝ) * (-Real.log μ0) + (1 / 8 : ℝ) * (-Real.log μ1) +
        (3 / 8 : ℝ) * (-Real.log (1 - μ1)) ≤
      (mutualInfoRV (Function.eval i) (mdlProgram (m := m)) P).toReal := by
    let joint (S : Fin m → (ℕ → Bool) × Bool) := (S i, mdlProgram S); let P_i := P.map joint
    have hjoint : Measurable joint := (measurable_pi_apply i).prodMk hA_meas
    let g (xy : (ℕ → Bool) × Bool) (w : List Bool) : ℝ≥0 :=
      if evalProgBool w xy.1 = xy.2 then Real.toNNReal (rBool (xy.1 0, xy.2) / Z w) else 0
    have hg_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ g p.1 p.2 := fun s hs ↦ by
      rw [show (fun p : ((ℕ → Bool) × Bool) × List Bool ↦ g p.1 p.2) ⁻¹' s =
          ⋃ w : List Bool, ((fun xy ↦ g xy w) ⁻¹' s) ×ˢ {w} by ext ⟨xy, w⟩; simp]
      exact MeasurableSet.iUnion fun w ↦ MeasurableSet.prod (Measurable.ite
        ((((measurable_evalProgBool w).comp measurable_fst).prodMk measurable_snd)
          (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2}))
        (((Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦ rBool q / Z w)).comp
          ((measurable_pi_apply 0 |>.comp measurable_fst).prodMk measurable_snd)).real_toNNReal)
        measurable_const hs) (measurableSet_singleton w)
    have hg_norm (w : List Bool) : ∫⁻ xy, (g xy w : ℝ≥0∞) ∂P_i.fst ≤ 1 := by
      rw [Measure.fst_map_prodMk₀ (measurable_pi_apply i).aemeasurable hA_meas.aemeasurable,
        map_eval_iidSampleMeasure i]
      have hag := (((measurable_evalProgBool w).comp measurable_fst).prodMk measurable_snd)
        (MeasurableSet.of_discrete : MeasurableSet {q : Bool × Bool | q.1 = q.2})
      let A0 := {xy : (ℕ → Bool) × Bool | xy.1 0 = false ∧ evalProgBool w xy.1 = xy.2}
      let A1 (y : Bool) :=
        {xy : (ℕ → Bool) × Bool | xy.1 0 = true ∧ xy.2 = y ∧ evalProgBool w xy.1 = xy.2}
      have ht {S : Set _} (hS : MeasurableSet S) {a b : ℝ} (ha : 0 ≤ a)
          (hm : asymmetricNoiseSource.real S = b) :
          ∫⁻ xy, S.indicator (fun _ ↦ ENNReal.ofReal a) xy ∂asymmetricNoiseSource =
            ENNReal.ofReal (a * b) := by
        rw [lintegral_indicator_const hS, ← ofReal_measureReal (measure_ne_top _ S), hm,
          ENNReal.ofReal_mul ha]
      obtain ⟨hp0, hp1F, hp1T⟩ := erratum_prob_agree_eq_d0_d1 w
      obtain ⟨_, _⟩ := erratum_d0_mem_Icc w; obtain ⟨_, _⟩ := erratum_d1_mem_Icc w
      have hZw := hZ_pos w
      have hA0 : MeasurableSet A0 := by
        rw [show A0 = {xy : (ℕ → Bool) × Bool | xy.1 0 = false} ∩
            {xy : (ℕ → Bool) × Bool | evalProgBool w xy.1 = xy.2} by ext ⟨x, z⟩; simp [A0]]
        exact (erratum_mset_xy0 false).inter hag
      have hA1 (y : Bool) : MeasurableSet (A1 y) := by
        rw [show A1 y = {xy : (ℕ → Bool) × Bool | xy.1 0 = true} ∩ (Prod.snd ⁻¹' {y} ∩
            {xy : (ℕ → Bool) × Bool | evalProgBool w xy.1 = xy.2}) by ext ⟨x, z⟩; simp [A1]]
        exact (erratum_mset_xy0 true).inter ((measurable_snd (measurableSet_singleton y)).inter hag)
      rw [show (fun xy : (ℕ → Bool) × Bool ↦ (g xy w : ℝ≥0∞)) = fun xy ↦
            A0.indicator (fun _ ↦ ENNReal.ofReal (c0 / Z w)) xy +
            ((A1 false).indicator (fun _ ↦ ENNReal.ofReal (c1F / Z w)) xy +
             (A1 true).indicator (fun _ ↦ ENNReal.ofReal (c1T / Z w)) xy) by
          ext ⟨x, y⟩; by_cases he : evalProgBool w x = y
          · cases y <;> by_cases h0 : x 0 = false <;>
              simp [g, rBool, A0, A1, he, h0, ENNReal.ofReal]
          · simp [g, A0, A1, he],
        lintegral_add_left (measurable_const.indicator hA0),
        lintegral_add_left (measurable_const.indicator (hA1 false)),
        ht hA0 (by positivity) hp0, ht (hA1 false) (by positivity) hp1F,
        ht (hA1 true) (by positivity) hp1T, ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        show c0 / Z w * (1 / 2 * (1 - erratum_d0 w)) + (c1F / Z w * (1 / 8 * erratum_d1 w) +
          c1T / Z w * (3 / 8 * (1 - erratum_d1 w))) = Z w / Z w by dsimp [Z]; ring,
        div_self hZw.ne', ENNReal.ofReal_one]
    have hg_pos : ∀ᵐ p ∂P_i, 0 < g p.1 p.2 := (ae_map_iff hjoint.aemeasurable
      (hg_meas isOpen_Ioi.measurableSet)).2 <| hA_ae.mono fun S hI ↦ by simp [joint, g,
        hI.evalProgBool_eq i, Real.toNNReal_pos, div_pos (hrBool_pos _) (hZ_pos (mdlProgram S))]
    have hlog_meas : Measurable fun p : ((ℕ → Bool) × Bool) × List Bool ↦ Real.log (g p.1 p.2) :=
      Real.measurable_log.comp (NNReal.continuous_coe.measurable.comp hg_meas)
    have hlog_ae : (fun S ↦ Real.log (g (joint S).1 (joint S).2)) =ᵐ[P]
        fun S ↦ Real.log (rBool ((S i).1 0, (S i).2)) - Real.log (Z (mdlProgram S)) :=
      hA_ae.mono fun S hI ↦ by simp only [joint, g, hI.evalProgBool_eq i, ↓reduceIte,
        Real.coe_toNNReal _ (div_nonneg (hrBool_pos _).le (hZ_pos _).le),
        Real.log_div (hrBool_pos _).ne' (hZ_pos _).ne']
    have hψ_meas : Measurable fun xy : (ℕ → Bool) × Bool ↦ Real.log (rBool (xy.1 0, xy.2)) :=
      (Measurable.of_discrete (α := Bool × Bool) (f := fun q ↦ Real.log (rBool q))).comp
        (((measurable_pi_apply 0).comp measurable_fst).prodMk measurable_snd)
    have hnum_int : Integrable (fun S ↦ Real.log (rBool ((S i).1 0, (S i).2))) P :=
      Integrable.of_bound (hψ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (max |Real.log c0| (max |Real.log c1F| |Real.log c1T|)) (ae_of_all _ fun S ↦ by
          rw [Real.norm_eq_abs]; dsimp [rBool]; split_ifs <;> simp [le_max_of_le_right])
    have hg_int : Integrable (fun p ↦ Real.log (g p.1 p.2)) P_i :=
      (integrable_map_measure hlog_meas.aestronglyMeasurable hjoint.aemeasurable).2
        ((hnum_int.sub hZ_log_int).congr hlog_ae.symm)
    have hkl := kl_conditional_bound_toReal P_i hg_meas hg_norm hg_pos hg_int
      (by rw [← mutualInfoRV_def]; exact hcoord_fin i)
    rw [integral_map hjoint.aemeasurable hlog_meas.aestronglyMeasurable,
      integral_congr_ae hlog_ae, integral_sub hnum_int hZ_log_int] at hkl
    have hnum_exp : ∫ S, Real.log (rBool ((S i).1 0, (S i).2)) ∂P = (1 / 2 : ℝ) * (-Real.log μ0) +
        (1 / 8 : ℝ) * (-Real.log μ1) + (3 / 8 : ℝ) * (-Real.log (1 - μ1)) := by
      have hmap := integral_map (μ := P) (φ := fun S : Fin m → (ℕ → Bool) × Bool ↦ S i)
        (measurable_pi_apply i).aemeasurable hψ_meas.aestronglyMeasurable
      rw [map_eval_iidSampleMeasure i] at hmap
      rw [← hmap, erratum_integral_boolPair (fun b y ↦ Real.log (rBool (b, y)))]
      simp only [rBool, ↓reduceIte, Bool.true_eq_false, c0, c1F, c1T, Real.log_inv]
    rw [hnum_exp] at hkl; dsimp only [P_i, joint] at hkl; rw [← mutualInfoRV_def] at hkl; linarith
  have hsum_real : (m : ℝ) * ((1 / 2 : ℝ) * (-Real.log μ0) + (1 / 8 : ℝ) * (-Real.log μ1) +
      (3 / 8 : ℝ) * (-Real.log (1 - μ1))) ≤ (mutualInfoRV id (mdlProgram (m := m)) P).toReal :=
    ((by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] : (m : ℝ) * _ =
        ∑ _i : Fin m, _).trans_le (Finset.sum_le_sum fun i _ ↦ hcoord_lb i)).trans
      ((ENNReal.toReal_sum fun i _ ↦ hcoord_fin i).symm.trans_le
        (ENNReal.toReal_mono hfin_id hsum_le))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hbkl : (binaryKLBits ⟨1 / 4, by norm_num⟩ ⟨μ1, erratum_dBar1_mem_Icc m⟩).toReal =
      ((1 / 4 : ℝ) * Real.log ((1 / 4 : ℝ) / μ1) +
        (3 / 4 : ℝ) * Real.log ((3 / 4 : ℝ) / (1 - μ1))) / Real.log 2 := by
    have g1 := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hd1_pos)
    have g2 := Real.one_sub_inv_le_log_of_pos (div_pos (by norm_num : (0 : ℝ) < 3 / 4) h1μ1_pos)
    rw [inv_div] at g1 g2
    rw [binaryKLBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog2_pos.le,
      binaryKL_of_pos_of_lt_one ⟨1 / 4, by norm_num⟩ hd1_pos hd1_lt,
      show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, ENNReal.toReal_ofReal (by nlinarith)]
  calc (1 / 2 : ℝ) * (-Real.logb 2 μ0) + (1 / 2 : ℝ) * (binEntropyBits (1 / 4) +
          (binaryKLBits ⟨1 / 4, by norm_num⟩ ⟨μ1, erratum_dBar1_mem_Icc m⟩).toReal)
      = ((1 / 2 : ℝ) * (-Real.log μ0) + (1 / 8 : ℝ) * (-Real.log μ1) +
          (3 / 8 : ℝ) * (-Real.log (1 - μ1))) / Real.log 2 := by
        rw [hbkl, binEntropyBits_def, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
        simp only [Real.negMulLog_def]
        rw [show (1 - (1 / 4 : ℝ)) = 3 / 4 by norm_num, Real.logb,
          Real.log_div (by norm_num) hd1_pos.ne', Real.log_div (by norm_num) h1μ1_pos.ne']; ring
    _ ≤ (mutualInfoRV id (mdlProgram (m := m)) P).toReal / Real.log 2 / m := by
        rw [le_div_iff₀ hm_pos, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog2_pos]; linarith
    _ ≤ (∫ S, (mdlLength S : ℝ) ∂P) / m := by
        simpa only [mdlLength_def] using
          div_le_div_of_nonneg_right (toReal_mutualInfoRV_id_div_log_two_le hA hint_len) hm_pos.le

/-- As `m → ∞`, `ruleError asymmetricNoiseSource (mdlProgram (m := m)) → 3 / 16`. -/
theorem erratum_tendsto_ruleError_asymmetricNoiseSource :
    Filter.Tendsto (fun m : ℕ ↦ ruleError asymmetricNoiseSource (mdlProgram (m := m)))
      Filter.atTop (nhds (3 / 16)) := by
  have hd_tend (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∀ m ≥ M,
      |erratum_dBar0 m| < ε ∧ |erratum_dBar1 m - 1 / 4| < ε := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let η : ℝ := min ((ε / 2) ^ 2 / (2 * Real.log 2)) ((ε / 2) / (2 * Real.log 2))
    obtain ⟨M, hM⟩ := erratum_limsup_expected_mdlLength_div η (by positivity)
    refine ⟨max 1 M, fun m hm ↦ ?_⟩; have hm1 : 1 ≤ m := (le_max_left _ _).trans hm
    have hlow := erratum_kl_lower_bound hm1; have hhigh := hM m ((le_max_right _ _).trans hm)
    obtain ⟨hd0_lt, hd1_pos, hd1_lt⟩ := erratum_dBar_strict_bounds hm1
    let q0 : unitInterval := ⟨erratum_dBar1 m, erratum_dBar1_mem_Icc m⟩
    have hneglog_nn : 0 ≤ -Real.logb 2 (1 - erratum_dBar0 m) := neg_nonneg.2 (Real.logb_nonpos
      (by norm_num) (sub_pos.2 hd0_lt).le (by linarith [(erratum_dBar0_mem_Icc m).1]))
    have hkl_nn : 0 ≤ (binaryKLBits ⟨1 / 4, by norm_num⟩ q0).toReal := ENNReal.toReal_nonneg
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (erratum_dBar0_mem_Icc m).1]
      have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (by linarith : -(2 * η) ≤ Real.logb 2 (1 - erratum_dBar0 m))
      rw [Real.rpow_logb (by norm_num) (by norm_num) (sub_pos.2 hd0_lt),
        show (2 : ℝ) ^ (-(2 * η)) = Real.exp (-(2 * η * Real.log 2)) by
          rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring] at hr
      have hη_le : 2 * η * Real.log 2 ≤ ε / 2 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (min_le_right _ _) (by norm_num)) hlog2.le).trans_eq (by field_simp [hlog2.ne'])
      linarith [Real.add_one_le_exp (-(2 * η * Real.log 2))]
    · have hp' := ENNReal.div_le_div_right (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL
        ⟨1 / 4, by norm_num⟩ q0) (ENNReal.ofReal (Real.log 2))
      rw [← binaryKLBits_def, ← ENNReal.ofReal_div_of_pos hlog2] at hp'
      have hbits_fin : binaryKLBits ⟨1 / 4, by norm_num⟩ q0 ≠ ∞ := by
        rw [binaryKLBits_def, InformationTheory.binaryKL_of_pos_of_lt_one _ hd1_pos hd1_lt]
        exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (by positivity)
      have hsq : (erratum_dBar1 m - 1 / 4) ^ 2 ≤ η * Real.log 2 := by
        have := (div_le_iff₀ hlog2).1 (((ENNReal.ofReal_le_iff_le_toReal hbits_fin).1 hp').trans
          (by linarith : (binaryKLBits ⟨1 / 4, by norm_num⟩ q0).toReal ≤ 2 * η))
        dsimp only [q0] at this
        nlinarith [show ((1 / 4 : ℝ) - erratum_dBar1 m) ^ 2 = (erratum_dBar1 m - 1 / 4) ^ 2 by ring]
      have hη_sq : η * Real.log 2 ≤ (ε / 2) ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_right (min_le_left _ _) hlog2.le).trans_eq (by field_simp [hlog2.ne'])
      exact abs_lt.2 (abs_lt_of_sq_lt_sq' (by nlinarith [sq_pos_of_pos hε]) hε.le)
  rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨M, hM⟩ := hd_tend ε hε
  refine ⟨M, fun m hm ↦ ?_⟩; obtain ⟨h0, h1⟩ := hM m hm
  have hrule_eq : ruleError asymmetricNoiseSource (mdlProgram (m := m)) =
      (1 / 2 : ℝ) * erratum_dBar0 m + (1 / 4 : ℝ) * erratum_dBar1 m + 1 / 8 := by
    rw [ruleError_def, integral_congr_ae (ae_of_all _ fun S ↦ show popError asymmetricNoiseSource
      (mdlProgram S) = 1 / 8 + (1 / 2 : ℝ) * erratum_d0 (mdlProgram S) +
        (1 / 4 : ℝ) * erratum_d1 (mdlProgram S) by rw [erratum_popError_eq_d0_d1]; ring),
      erratum_integral_d0_d1]; ring
  rw [Real.dist_eq, hrule_eq]; exact abs_lt.2 ⟨by linarith [(abs_lt.mp h0).1, (abs_lt.mp h1).1],
    by linarith [(abs_lt.mp h0).2, (abs_lt.mp h1).2]⟩

/-- **Counterexample to the literal statement of Corollary **
(`paper_results.tex:72`, `arXiv:2302.07263v1`): `asymmetricNoiseSource` and
`erratum_firstBitProg` satisfy every standing and local hypothesis of Corollary `cor:limit`,
including `Y ⟂ X | hStar(X)`, yet `ruleError` converges to `3 / 16 ≠ 7 / 32 = ellSamp LStar`. -/
theorem erratum_cor_limit_disproof :
    IsProbabilityMeasure asymmetricNoiseSource ∧
    NonAtomicMarginal asymmetricNoiseSource ∧
    LabelConsistent asymmetricNoiseSource ∧
    (∀ m : ℕ, 1 ≤ m → Integrable (fun S ↦ Real.logb 2 (disambigPrefixLen S : ℝ))
      (iidSampleMeasure asymmetricNoiseSource m)) ∧
    Filter.Tendsto (fun m : ℕ ↦ Real.logb 2 (quenchedPrefixLen asymmetricNoiseSource m) / m)
      Filter.atTop (nhds 0) ∧
    IsTotalProg erratum_firstBitProg ∧
    IsBayesPredictor asymmetricNoiseSource (evalProgBool erratum_firstBitProg) ∧
    popError asymmetricNoiseSource erratum_firstBitProg = 1 / 8 ∧
    ellSamp (popError asymmetricNoiseSource erratum_firstBitProg) = 7 / 32 ∧
    (∀ b : Bool, ∀ E : Set (ℕ → Bool), MeasurableSet E → ∀ y : Bool,
      asymmetricNoiseSource
          {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.1 ∈ E ∧ xy.2 = y} *
        asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b} =
      asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.1 ∈ E} *
        asymmetricNoiseSource {xy | evalProgBool erratum_firstBitProg xy.1 = b ∧ xy.2 = y}) ∧
    ProbabilityTheory.CondIndepFun
      (MeasurableSpace.comap
        (fun xy : (ℕ → Bool) × Bool ↦ evalProgBool erratum_firstBitProg xy.1) inferInstance)
      (Measurable.comap_le ((measurable_evalProgBool erratum_firstBitProg).comp measurable_fst))
      (Prod.fst : (ℕ → Bool) × Bool → ℕ → Bool)
      (Prod.snd : (ℕ → Bool) × Bool → Bool)
      asymmetricNoiseSource ∧
    Filter.Tendsto (fun m : ℕ ↦ ruleError asymmetricNoiseSource (mdlProgram (m := m)))
      Filter.atTop (nhds (3 / 16)) ∧
    ¬ Filter.Tendsto (fun m : ℕ ↦ ruleError asymmetricNoiseSource (mdlProgram (m := m)))
      Filter.atTop (nhds (ellSamp (popError asymmetricNoiseSource erratum_firstBitProg))) := by
  have hell : ellSamp (popError asymmetricNoiseSource erratum_firstBitProg) = 7 / 32 := by
    rw [erratum_popError_firstBitProg, ellSamp_def]; norm_num
  refine ⟨inferInstance, erratum_nonAtomicMarginal_asymmetricNoiseSource,
    erratum_labelConsistent_asymmetricNoiseSource,
    fun m _ ↦ erratum_integrable_logb_disambigPrefixLen ‹_›,
    erratum_tendsto_logb_quenchedPrefixLen_div, erratum_isTotalProg_firstBitProg,
    erratum_isBayesPredictor_firstBitProg, erratum_popError_firstBitProg, hell,
    fun b E hE y ↦ erratum_condFactorization_asymmetricNoiseSource b hE y,
    erratum_condIndepFun_asymmetricNoiseSource,
    erratum_tendsto_ruleError_asymmetricNoiseSource, fun h ↦ ?_⟩
  have hlim := tendsto_nhds_unique erratum_tendsto_ruleError_asymmetricNoiseSource h
  rw [hell] at hlim; norm_num at hlim

end ErratumCorLimit

/-! ### 2. Erratum 2: Impossibility of `O(1)` additive overhead (`thm:short_hash_table`) -/

section ErratumShortHashTable

/-- **Counterexample to `O(1)` additive overhead in Theorem **
(`paper_interpolation.tex:44`, `arXiv:2302.07263v1`): no prefix-free set `P : Set (List Bool)` and
evaluation map `eval` can interpolate every distinct `m`-sample of `b`-bit inputs within length
`m * H(k / m) + 3 * log₂ m + log₂ b + C`. -/
theorem erratum_no_const_overhead_prefix_free (P : Set (List Bool)) (hP : IsPrefixFree P)
    (eval : List Bool → List Bool → Option Bool) :
    ¬ ∃ C : ℝ, ∀ (m b : ℕ), 1 ≤ m → 1 ≤ b →
      ∀ (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool), Function.Injective x →
        ∃ p ∈ P, (∀ i : Fin m, eval p (List.ofFn (x i)) = some (y i)) ∧
          (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits
              (((Finset.univ.filter (fun i : Fin m ↦ y i = true)).card : ℝ) / m) +
              3 * Real.logb 2 m + Real.logb 2 b + C := by
  classical
  rintro ⟨C, hC⟩
  let K : ℕ := ⌈max 0 (C + 5)⌉₊; let M : ℕ := 2 ^ (K + 2) + 1
  let Q (n : ℕ) : Finset (List Bool) := (finite_mem_and_length_le P (n + K)).toFinset
  have hQ_mem {n p} : p ∈ Q n ↔ p ∈ P ∧ p.length ≤ n + K := by simp [Q, Set.Finite.mem_toFinset]
  have hQ_card (n : ℕ) (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ (Q n).card := by
    let Φ : (Fin (2 ^ n) → Bool) → (Q n → Option Bool) := fun u p ↦ eval p.1 (List.ofFn u)
    have hΦ_inj : Function.Injective Φ := fun u₁ u₂ hu ↦ by
      by_contra hne
      rcases hC 2 (2 ^ n) (by omega) Nat.one_le_two_pow ![u₁, u₂] ![true, false] (fun i j hij ↦
        by fin_cases i <;> fin_cases j <;> simp_all) with ⟨p, hpP, heval, hlen⟩
      rw [show (Finset.univ.filter (fun i : Fin 2 ↦ (![true, false] i) = true)).card = 1 by
          decide] at hlen; push_cast at hlen
      rw [one_div, binEntropyBits_two_inv, Real.logb_self_eq_one (by norm_num),
        ← Real.rpow_natCast, Real.logb_rpow (by norm_num) (by norm_num)] at hlen
      have hp_len : p.length ≤ n + K := Nat.cast_le (α := ℝ).mp
        (by push_cast; linarith [(le_max_right 0 (C + 5)).trans (Nat.le_ceil _)])
      have heq := congrFun hu ⟨p, hQ_mem.mpr ⟨hpP, hp_len⟩⟩; dsimp [Φ] at heq
      rw [show eval p (List.ofFn u₁) = some true by simpa using heval 0,
        show eval p (List.ofFn u₂) = some false by simpa using heval 1] at heq; cases heq
    have hcard := Fintype.card_le_of_injective Φ hΦ_inj
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      show Fintype.card (Option Bool) = 3 by decide, Fintype.card_fin] at hcard
    have := (Nat.pow_le_pow_iff_right one_lt_two).mp <| hcard.trans ((Nat.pow_le_pow_left
      (by norm_num : 3 ≤ 4) _).trans_eq (by rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← Nat.pow_mul]))
    have : 2 ^ (n - 1) * 2 = 2 ^ n := by cases n with | zero => omega | succ _ => rfl
    omega
  have hkraft : ∑ p ∈ Q M, (2 : ℝ)⁻¹ ^ p.length ≤ 1 :=
    (hP.anti fun p hp ↦ (hQ_mem.mp (Finset.mem_coe.mp hp)).1).sum_two_inv_pow_length_le_one
  have hgeom (N : ℕ) : ∑ t ∈ Finset.range N, (2 : ℝ)⁻¹ ^ (t + 1) ≤ 1 := by
    induction N with | zero => simp | succ k ih =>
      rw [Finset.sum_range_succ', pow_one, show ∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1 + 1) =
        2⁻¹ * ∑ i ∈ Finset.range k, (2 : ℝ)⁻¹ ^ (i + 1) by rw [Finset.mul_sum]; simp [pow_succ']]
      linarith
  have hdouble : ∑ n ∈ Finset.Icc 1 M, ((Q n).card : ℝ) * (2 : ℝ)⁻¹ ^ (K + n + 1) ≤
      ∑ p ∈ Q M, (2 : ℝ)⁻¹ ^ p.length := by
    have hs1 : ∑ n ∈ Finset.Icc 1 M, ((Q n).card : ℝ) * (2 : ℝ)⁻¹ ^ (K + n + 1) =
        ∑ p ∈ Q M, ∑ n ∈ (Finset.Icc 1 M).filter (p ∈ Q ·), (2 : ℝ)⁻¹ ^ (K + n + 1) := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n hn ↦ ?_
      symm; rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 fun p hp ↦
        hQ_mem.mpr ⟨(hQ_mem.mp hp).1, (hQ_mem.mp hp).2.trans
          (by linarith [(Finset.mem_Icc.mp hn).2])⟩, Finset.sum_const, nsmul_eq_mul]
    rw [hs1]; refine Finset.sum_le_sum fun p _ ↦ ?_
    have hle : ∑ n ∈ (Finset.Icc 1 M).filter (p ∈ Q ·), (2 : ℝ)⁻¹ ^ (K + n + 1) ≤
        ∑ t ∈ Finset.range (K + M + 1), (2 : ℝ)⁻¹ ^ (p.length + t + 1) := by
      refine Finset.sum_le_sum_of_injOn (fun n ↦ K + n - p.length)
        (fun _ h₁ _ h₂ h ↦ by
          have := (hQ_mem.mp (Finset.mem_filter.mp h₁).2).2
          have := (hQ_mem.mp (Finset.mem_filter.mp h₂).2).2; dsimp at h; omega)
        (fun _ ht ↦ by
          rcases Finset.mem_image.mp ht with ⟨_, hn, rfl⟩
          have := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
          exact Finset.mem_range.mpr (by omega))
        (fun n hn ↦ by
          have := (hQ_mem.mp (Finset.mem_filter.mp hn).2).2
          rw [show p.length + (K + n - p.length) + 1 = K + n + 1 by omega])
        (fun _ _ _ ↦ by positivity)
    refine hle.trans (le_trans (le_of_eq (by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [← pow_add]; ring_nf))
      ((mul_le_mul_of_nonneg_left (hgeom (K + M + 1)) (by positivity)).trans_eq (mul_one _)))
  have hgt1 : (1 : ℝ) < ∑ n ∈ Finset.Icc 1 M, ((Q n).card : ℝ) * (2 : ℝ)⁻¹ ^ (K + n + 1) := by
    have hMgt : (1 : ℝ) < (M : ℝ) * (2 : ℝ)⁻¹ ^ (K + 2) := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (K + 2) * (2 : ℝ)⁻¹ ^ (K + 2) by
        rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]]
      exact mul_lt_mul_of_pos_right
        (by exact_mod_cast Nat.lt_succ_self (2 ^ (K + 2))) (by positivity)
    refine hMgt.trans_le ((by simp [Finset.sum_const, Nat.card_Icc] : (M : ℝ) * (2 : ℝ)⁻¹ ^ (K + 2)
      = ∑ _n ∈ Finset.Icc 1 M, (2 : ℝ)⁻¹ ^ (K + 2)).trans_le (Finset.sum_le_sum fun n hn ↦ ?_))
    have hpow : (2 : ℝ)⁻¹ ^ (K + 2) = (2 : ℝ) ^ (n - 1) * (2 : ℝ)⁻¹ ^ (K + n + 1) := by
      have := (Finset.mem_Icc.mp hn).1
      conv_rhs => rw [show K + n + 1 = (K + 2) + (n - 1) by omega, pow_add]
      rw [mul_left_comm, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, mul_one]
    exact hpow.le.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hQ_card n (Finset.mem_Icc.mp hn).1) (by positivity))
  linarith

/-- Specialization of `erratum_no_const_overhead_prefix_free` to `ValidOracleProg` and
`evalOracleProg` on zero-padded finite inputs. -/
theorem erratum_no_const_overhead_validOracleProg :
    ¬ ∃ C : ℝ, ∀ (m b : ℕ), 1 ≤ m → 1 ≤ b →
      ∀ (x : Fin m → (Fin b → Bool)) (y : Fin m → Bool), Function.Injective x →
        ∃ p ∈ ValidOracleProg, (∀ i : Fin m, evalOracleProg p (padZeros (x i)) = Part.some (y i)) ∧
          (p.length : ℝ) ≤ (m : ℝ) * binEntropyBits
              (((Finset.univ.filter (fun i : Fin m ↦ y i = true)).card : ℝ) / m) +
              3 * Real.logb 2 m + Real.logb 2 b + C := by
  classical
  let evalW (p w : List Bool) : Option Bool :=
    if evalOracleProg p (padZeros fun i : Fin w.length ↦ w[i]) = Part.some true then some true
    else if evalOracleProg p (padZeros fun i : Fin w.length ↦ w[i]) = Part.some false
      then some false else none
  intro ⟨C, hC⟩
  refine erratum_no_const_overhead_prefix_free ValidOracleProg isPrefixFree_validOracleProg evalW
    ⟨C, fun m b hm hb x y hx ↦ ?_⟩
  rcases hC m b hm hb x y hx with ⟨p, hp, heval, hlen⟩
  have hpad (i : Fin m) : (padZeros fun j : Fin (List.ofFn (x i)).length ↦ (List.ofFn (x i))[j]) =
      padZeros (x i) := by
    ext k; simp only [padZeros_def, List.length_ofFn]; split_ifs with hk <;> [simp; rfl]
  exact ⟨p, hp, fun i ↦ by simp only [evalW, hpad i, heval i]; cases y i <;> simp, hlen⟩

end ErratumShortHashTable

/-! ### 3. Erratum 3: Printed numerator `(m - k⁺)` vs. `(k - k⁺)` (`lemma:removing_duplicates`) -/

section ErratumRemovingDuplicates

/-- **Counterexample to the printed numerator `(m - k⁺)` in Lemma
** (`appendix.tex:134-139`, `arXiv:2302.07263v1`): on a 4-point
sample `S` with `k = 2` positive labels and duplicate counts `k⁺ = 1`, `k⁻ = 1`, the deduplicated
2-point sample `S'` has `k - k⁺ = 1` positive label, whereas the printed numerator `(m - k⁺)` yields
`(m - k⁺) / (m - (k⁺ + k⁻)) = 3 / 2 ∉ [0, 1]`. -/
theorem erratum_removing_duplicates_printed_numerator :
    let m : ℕ := 4; let k : ℕ := 2; let kPos : ℕ := 1; let kNeg : ℕ := 1
    let S : Fin 4 → (Fin 2 → Bool) × Bool :=
      ![(![false, false], true), (![false, false], true),
        (![true, true], false), (![true, true], false)]
    let S' : Fin 2 → (Fin 2 → Bool) × Bool :=
      ![(![false, false], true), (![true, true], false)]
    (Finset.univ.filter (fun i : Fin 4 ↦ (S i).2 = true)).card = k ∧
    (Finset.univ.filter (fun i : Fin 2 ↦ (S' i).2 = true)).card = k - kPos ∧
    Function.Injective (fun i : Fin 2 ↦ (S' i).1) ∧
    (∀ i : Fin 4, ∃ j : Fin 2, S' j = S i) ∧
    (((m - kPos : ℕ) : ℝ) / ((m - (kPos + kNeg) : ℕ) : ℝ)) = 3 / 2 ∧
    (((m - kPos : ℕ) : ℝ) / ((m - (kPos + kNeg) : ℕ) : ℝ)) ∉ Icc (0 : ℝ) 1 ∧
    (((k - kPos : ℕ) : ℝ) / ((m - (kPos + kNeg) : ℕ) : ℝ)) = 1 / 2 ∧
    ((m - (kPos + kNeg) : ℕ) : ℝ) *
        binEntropyBits (((k - kPos : ℕ) : ℝ) / ((m - (kPos + kNeg) : ℕ) : ℝ)) ≤
      (m : ℝ) * binEntropyBits ((k : ℝ) / m) := by
  refine ⟨by decide, by decide, fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i ↦ by fin_cases i <;> [exact ⟨0, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨1, rfl⟩],
    by norm_num, by norm_num, by norm_num,
    removing_duplicates_entropy_le (by omega) (by omega) (by omega) (by omega)⟩

end ErratumRemovingDuplicates

end Papers.arxiv_2302_07263

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carol Xuan Long, Hsiang Hsu, Wael Alghamdi,
   Flavio P. Calmon, "Arbitrariness Lies Beyond the Fairness-Accuracy Frontier",
   arXiv:2306.09425 (v1), https://arxiv.org/abs/2306.09425. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2306_09425.Defs

import Mathlib.Probability.Moments.SubGaussian

/-!
# Ensemble Score and Prediction Concentration

This module formalizes Section 4 (`Sections/Section4-Disparity-Reduction.tex`) of Long, Hsu,
Alghamdi, and Calmon, *Arbitrariness Lies Beyond the Fairness-Accuracy Frontier*
(`arXiv:2306.09425v1`).

## Main declarations

- `firstEnsemble`, `secondEnsemble`: extraction of the first and second independent `m`-tuples
  of classifiers from a `2m`-tuple `ω : Fin m ⊕ Fin m → H`.
- `uniformSimplexWeights`: uniform weights `λ = (1 / m, ..., 1 / m)` in `StdSimplex ℝ (Fin m)`
  (Remark 1, `Section4-Disparity-Reduction.tex:73-75`).
- `empiricalSetMeasure`: uniform empirical probability measure on a finite sample `D₀ : Finset X`.
- `hasBoundedDifferences_ensembleClassifier_eval`, `integral_ensembleClassifier_eval`,
  `ensemble_single_score_concentration`: coordinatewise bounded differences and McDiarmid
  concentration of a single simplex ensemble around the training-law mean score.
- `ensemble_score_concentration_pointwise`, `ensemble_score_concentration_uniform`,
  `uniform_ensemble_score_concentration`: pointwise and validation-set uniform score
  concentration between two independent ensembles (`\label{Thm:concentration}`,
  `Section4-Disparity-Reduction.tex:28-42`).
- `score_abs_ge_two_mul_delta_of_thresholdPredict_ne`,
  `ensemble_prediction_agreement_of_confident`,
  `ensemble_prediction_agreement_of_pointwise_margin`: deterministic `2δ`-separation and
  high-probability thresholded prediction agreement for confident ensembles
  (`\label{thm::score variation}`, `Section4-Disparity-Reduction.tex:66-71`).

## Source correspondence

- `Sections/Section4-Disparity-Reduction.tex:28-42` (`\label{Thm:concentration}`):
  `ensemble_score_concentration_pointwise`, `ensemble_score_concentration_uniform`
- `Sections/Section4-Disparity-Reduction.tex:66-71` (`\label{thm::score variation}`):
  `score_abs_ge_two_mul_delta_of_thresholdPredict_ne`,
  `ensemble_prediction_agreement_of_confident`,
  `ensemble_prediction_agreement_of_pointwise_margin`
- `Sections/Section4-Disparity-Reduction.tex:73-75` (Remark 1):
  `uniformSimplexWeights`, `uniform_ensemble_score_concentration`

## Formalization notes

See `README.md#formalization-notes` for boundary-condition refinements in Theorem 4.1
and Theorem 4.2.
-/

public section

namespace Papers.arxiv_2306_09425

open MeasureTheory ProbabilityTheory Convexity
open scoped ENNReal

section EnsembleProductDefinitions

/-- The first `m`-tuple of classifier score functions `(h₁, ..., h_m)` extracted from a
`2m`-tuple `ω : Fin m ⊕ Fin m → H` via evaluation `eval : H → X → ℝ`. -/
@[expose] def firstEnsemble {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) : Fin m → X → ℝ :=
  fun j : Fin m ↦ eval (ω (Sum.inl j))

theorem firstEnsemble_def {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) :
    firstEnsemble eval ω = fun j : Fin m ↦ eval (ω (Sum.inl j)) := rfl

@[simp]
theorem firstEnsemble_apply {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) (j : Fin m) :
    firstEnsemble eval ω j = eval (ω (Sum.inl j)) := rfl

/-- The second `m`-tuple of classifier score functions `(h̃₁, ..., h̃_m)` extracted from a
`2m`-tuple `ω : Fin m ⊕ Fin m → H` via evaluation `eval : H → X → ℝ`. -/
@[expose] def secondEnsemble {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) : Fin m → X → ℝ :=
  fun j : Fin m ↦ eval (ω (Sum.inr j))

theorem secondEnsemble_def {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) :
    secondEnsemble eval ω = fun j : Fin m ↦ eval (ω (Sum.inr j)) := rfl

@[simp]
theorem secondEnsemble_apply {H X : Type*} {m : ℕ} (eval : H → X → ℝ)
    (ω : Fin m ⊕ Fin m → H) (j : Fin m) :
    secondEnsemble eval ω j = eval (ω (Sum.inr j)) := rfl

/-- Uniform simplex weights `λ = (1 / m, ..., 1 / m) ∈ Δ_m` for `m ≥ 1` (Remark 1). -/
@[expose] noncomputable def uniformSimplexWeights {m : ℕ} (hm : 1 ≤ m) :
    StdSimplex ℝ (Fin m) where
  weights := Finsupp.equivFunOnFinite.symm fun _ : Fin m ↦ (1 : ℝ) / m
  nonneg j := by
    simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
    positivity
  total := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Finsupp.sum_fintype, hm_ne]

@[simp]
theorem uniformSimplexWeights_weights_apply {m : ℕ} (hm : 1 ≤ m) (j : Fin m) :
    (uniformSimplexWeights hm).weights j = 1 / m := by
  simp [uniformSimplexWeights]

theorem sum_uniformSimplexWeights_sq {m : ℕ} (hm : 1 ≤ m) :
    ∑ j : Fin m, ((uniformSimplexWeights hm).weights j) ^ 2 = 1 / m := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [uniformSimplexWeights_weights_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_ne]

/-- The uniform empirical measure `(1 / |D₀|) ∑_{x ∈ D₀} δ_x` on a finite sample `D₀ : Finset X`. -/
@[expose] noncomputable def empiricalSetMeasure {X : Type*} [MeasurableSpace X] (D₀ : Finset X) :
    Measure X :=
  Measure.uniformOfFinset D₀

theorem empiricalSetMeasure_def {X : Type*} [MeasurableSpace X] (D₀ : Finset X) :
    empiricalSetMeasure D₀ = Measure.uniformOfFinset D₀ := rfl

end EnsembleProductDefinitions

section SingleEnsembleConcentration

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma measurable_ensembleClassifier_eval {H X : Type*} [MeasurableSpace H] {m : ℕ}
    (w : StdSimplex ℝ (Fin m)) (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x)) (x : X) :
    Measurable (fun hs : Fin m → H ↦ ensembleClassifier w (fun j ↦ eval (hs j)) x) := by
  simp only [ensembleClassifier_def]
  refine Finset.measurable_fun_sum Finset.univ fun j _ ↦ ?_
  exact measurable_const.mul ((hmeas x).comp (measurable_pi_apply j))

private lemma measurable_firstEnsemble_score {H X : Type*} [MeasurableSpace H] {m : ℕ}
    (w : StdSimplex ℝ (Fin m)) (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x)) (x : X) :
    Measurable (fun ω : Fin m ⊕ Fin m → H ↦
      ensembleClassifier w (firstEnsemble eval ω) x) := by
  have hproj : Measurable (fun ω : Fin m ⊕ Fin m → H ↦ fun j : Fin m ↦ ω (Sum.inl j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inl j)
  exact (measurable_ensembleClassifier_eval w eval hmeas x).comp hproj

private lemma measurable_secondEnsemble_score {H X : Type*} [MeasurableSpace H] {m : ℕ}
    (w : StdSimplex ℝ (Fin m)) (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x)) (x : X) :
    Measurable (fun ω : Fin m ⊕ Fin m → H ↦
      ensembleClassifier w (secondEnsemble eval ω) x) := by
  have hproj : Measurable (fun ω : Fin m ⊕ Fin m → H ↦ fun j : Fin m ↦ ω (Sum.inr j)) :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (Sum.inr j)
  exact (measurable_ensembleClassifier_eval w eval hmeas x).comp hproj

private lemma measurePreserving_inl_pi {H : Type*} [MeasurableSpace H] (P : Measure H)
    [IsProbabilityMeasure P] (m : ℕ) :
    MeasurePreserving (fun ω : Fin m ⊕ Fin m → H ↦ fun j : Fin m ↦ ω (Sum.inl j))
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)) (Measure.pi (fun _ : Fin m ↦ P)) :=
  measurePreserving_fst.comp (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ P))

private lemma measurePreserving_inr_pi {H : Type*} [MeasurableSpace H] (P : Measure H)
    [IsProbabilityMeasure P] (m : ℕ) :
    MeasurePreserving (fun ω : Fin m ⊕ Fin m → H ↦ fun j : Fin m ↦ ω (Sum.inr j))
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)) (Measure.pi (fun _ : Fin m ↦ P)) :=
  measurePreserving_snd.comp (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin m ↦ P))

/-- Replacing the `i`-th classifier in a simplex ensemble `h^{ens, λ}(x)` changes the score by at
most `λ_i` whenever base classifier scores lie in `[0, 1]`. -/
theorem hasBoundedDifferences_ensembleClassifier_eval {H X : Type*} {m : ℕ}
    (w : StdSimplex ℝ (Fin m)) (eval : H → X → ℝ)
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    HasBoundedDifferences
      (fun hs : Fin m → H ↦ ensembleClassifier w (fun j ↦ eval (hs j)) x)
      (fun j ↦ w.weights j) := by
  classical
  rw [hasBoundedDifferences_iff]
  intro i hs hs' hagree
  have hdiff :
      ensembleClassifier w (fun j ↦ eval (hs j)) x -
          ensembleClassifier w (fun j ↦ eval (hs' j)) x =
        w.weights i * (eval (hs i) x - eval (hs' i) x) := by
    simp only [ensembleClassifier_def, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji
      rw [hagree j hji, sub_self]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hdiff, abs_mul, abs_of_nonneg (w.weights_nonneg i)]
  simpa using mul_le_mul_of_nonneg_left
    (abs_sub_le_one_of_mem_Icc (hIcc (hs i) x) (hIcc (hs' i) x))
    (w.weights_nonneg i)

private lemma integrable_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact integrable_zero Ω ℝ μ
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ ω, ∑ i ∈ s, f i ω ∂μ) = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
      have hs_int : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        integrable_finset_sum_real μ s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      rw [integral_add ha_int hs_int, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Under i.i.d. draws `h₁, ..., h_m ~ P`, the expectation of `h^{ens, λ}(x)` equals the
single-model mean score `μ_x = 𝔼_{h ~ P}[h(x)]`. -/
theorem integral_ensembleClassifier_eval {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] {m : ℕ} (w : StdSimplex ℝ (Fin m))
    (eval : H → X → ℝ) (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    (∫ hs : Fin m → H, ensembleClassifier w (fun j ↦ eval (hs j)) x
        ∂Measure.pi (fun _ : Fin m ↦ P)) =
      ∫ h : H, eval h x ∂P := by
  have hint_coord : ∀ j : Fin m,
      Integrable (fun hs : Fin m → H ↦ w.weights j * eval (hs j) x)
        (Measure.pi (fun _ : Fin m ↦ P)) := by
    intro j
    refine (integrable_const (w.weights j * 1)).mono'
      (measurable_const.mul ((hmeas x).comp (measurable_pi_apply j))).aestronglyMeasurable
      (ae_of_all _ fun hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (w.weights_nonneg j) (hIcc (hs j) x).1)]
    exact mul_le_mul_of_nonneg_left (hIcc (hs j) x).2 (w.weights_nonneg j)
  simp only [ensembleClassifier_def]
  rw [integral_finset_sum_real (Measure.pi (fun _ : Fin m ↦ P)) Finset.univ
    fun j _ ↦ hint_coord j]
  have hcoord_eq : ∀ j : Fin m,
      (∫ hs : Fin m → H, w.weights j * eval (hs j) x ∂Measure.pi (fun _ : Fin m ↦ P)) =
        w.weights j * ∫ h : H, eval h x ∂P := by
    intro j
    rw [integral_const_mul]
    congr 1
    have hmap := integral_map (μ := Measure.pi (fun _ : Fin m ↦ P))
      (measurable_pi_apply j).aemeasurable (hmeas x).aestronglyMeasurable
    rw [(measurePreserving_eval (fun _ : Fin m ↦ P) j).map_eq] at hmap
    exact hmap.symm
  simp_rw [hcoord_eq, ← Finset.sum_mul, w.total_of_fintype, one_mul]

private lemma sum_weights_sq_pos {m : ℕ} (w : StdSimplex ℝ (Fin m)) :
    0 < ∑ j : Fin m, (w.weights j) ^ 2 := by
  have hne : w.weights ≠ 0 := w.weights_ne_zero
  obtain ⟨j, hj⟩ : ∃ j : Fin m, w.weights j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  have hj_pos : 0 < (w.weights j) ^ 2 := sq_pos_of_ne_zero hj
  exact hj_pos.trans_le
    (Finset.single_le_sum (fun k _ ↦ sq_nonneg (w.weights k)) (Finset.mem_univ j))

/-- McDiarmid concentration of a single simplex ensemble `h^{ens, λ}(x)` around its training-law
mean `μ_x = 𝔼_{h ~ P}[h(x)]` when `∑_{j=1}^m λ_j^2 ≤ c / m`. -/
theorem ensemble_single_score_concentration {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c) (w : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m) (x : X) {ν : ℝ} (hν : 0 ≤ ν) :
    (Measure.pi (fun _ : Fin m ↦ P)).real
        {hs : Fin m → H | ν ≤ |ensembleClassifier w (fun j ↦ eval (hs j)) x -
          ∫ h : H, eval h x ∂P|} ≤
      2 * Real.exp (-2 * ν ^ 2 * m / c) := by
  have hbd := hasBoundedDifferences_ensembleClassifier_eval w eval hIcc x
  have hmcd := hbd.measureReal_abs_sub_integral_ge_le (fun _ : Fin m ↦ P)
    (measurable_ensembleClassifier_eval w eval hmeas x) hν
  rw [integral_ensembleClassifier_eval P w eval hmeas hIcc x] at hmcd
  refine hmcd.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have hsum_pos : 0 < ∑ j : Fin m, (w.weights j) ^ 2 := sum_weights_sq_pos w
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hdiv : 2 * ν ^ 2 / (c / m) ≤ 2 * ν ^ 2 / ∑ j : Fin m, (w.weights j) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) hsum_pos hw
  have hrew : 2 * ν ^ 2 / (c / m) = 2 * ν ^ 2 * m / c := by
    field_simp [hc_ne, hm_ne]
  have hneg1 : -2 * ν ^ 2 / ∑ j : Fin m, (w.weights j) ^ 2 =
      -(2 * ν ^ 2 / ∑ j : Fin m, (w.weights j) ^ 2) := by ring
  have hneg2 : -2 * ν ^ 2 * m / c = -(2 * ν ^ 2 * m / c) := by ring
  linarith

end SingleEnsembleConcentration

section ScoreConcentration

/-- **Theorem 4.1 (Pointwise Score Concentration of Ensembles, `\label{Thm:concentration}`)**:
for two independent `m`-model ensembles drawn i.i.d. from `P` with simplex weights `λ, γ ∈ Δ_m`
satisfying `‖λ‖₂², ‖γ‖₂² ≤ c / m`, the probability that their scores at `x` differ by at least
`ν ≥ 0` is at most `4 exp(-ν² m / (2c))`. -/
theorem ensemble_score_concentration_pointwise {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (w w' : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m)
    (hw' : ∑ j : Fin m, (w'.weights j) ^ 2 ≤ c / m)
    (x : X) {ν : ℝ} (hν : 0 ≤ ν) :
    (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ν ≤ |ensembleClassifier w (firstEnsemble eval ω) x -
          ensembleClassifier w' (secondEnsemble eval ω) x|} ≤
      4 * Real.exp (-ν ^ 2 * m / (2 * c)) := by
  let μ2 := Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)
  let μ1 := Measure.pi (fun _ : Fin m ↦ P)
  let mx : ℝ := ∫ h : H, eval h x ∂P
  let A : Set (Fin m ⊕ Fin m → H) :=
    {ω | ν / 2 ≤ |ensembleClassifier w (firstEnsemble eval ω) x - mx|}
  let B : Set (Fin m ⊕ Fin m → H) :=
    {ω | ν / 2 ≤ |ensembleClassifier w' (secondEnsemble eval ω) x - mx|}
  have hsub :
      {ω : Fin m ⊕ Fin m → H | ν ≤ |ensembleClassifier w (firstEnsemble eval ω) x -
        ensembleClassifier w' (secondEnsemble eval ω) x|} ⊆ A ∪ B := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, A, B] at hω ⊢
    by_contra hnot
    push Not at hnot
    have htri :
        |ensembleClassifier w (firstEnsemble eval ω) x -
            ensembleClassifier w' (secondEnsemble eval ω) x| ≤
          |ensembleClassifier w (firstEnsemble eval ω) x - mx| +
            |ensembleClassifier w' (secondEnsemble eval ω) x - mx| := by
      calc
        |ensembleClassifier w (firstEnsemble eval ω) x -
              ensembleClassifier w' (secondEnsemble eval ω) x|
          = |(ensembleClassifier w (firstEnsemble eval ω) x - mx) -
              (ensembleClassifier w' (secondEnsemble eval ω) x - mx)| := by ring_nf
        _ ≤ |ensembleClassifier w (firstEnsemble eval ω) x - mx| +
              |ensembleClassifier w' (secondEnsemble eval ω) x - mx| := abs_sub _ _
    linarith [hnot.1, hnot.2]
  have hA_eq :
      μ2.real A =
        μ1.real {hs : Fin m → H | ν / 2 ≤
          |ensembleClassifier w (fun j ↦ eval (hs j)) x - mx|} := by
    have hmp := measurePreserving_inl_pi P m
    let S : Set (Fin m → H) :=
      {hs | ν / 2 ≤ |ensembleClassifier w (fun j ↦ eval (hs j)) x - mx|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const
        ((measurable_ensembleClassifier_eval w eval hmeas x).sub measurable_const).norm
    exact hmp.measureReal_preimage hS_meas.nullMeasurableSet
  have hB_eq :
      μ2.real B =
        μ1.real {hs : Fin m → H | ν / 2 ≤
          |ensembleClassifier w' (fun j ↦ eval (hs j)) x - mx|} := by
    have hmp := measurePreserving_inr_pi P m
    let S : Set (Fin m → H) :=
      {hs | ν / 2 ≤ |ensembleClassifier w' (fun j ↦ eval (hs j)) x - mx|}
    have hS_meas : MeasurableSet S :=
      measurableSet_le measurable_const
        ((measurable_ensembleClassifier_eval w' eval hmeas x).sub measurable_const).norm
    exact hmp.measureReal_preimage hS_meas.nullMeasurableSet
  have hhalf : 0 ≤ ν / 2 := by linarith
  have hA_le : μ2.real A ≤ 2 * Real.exp (-ν ^ 2 * m / (2 * c)) := by
    rw [hA_eq]
    refine (ensemble_single_score_concentration P eval hmeas hIcc hm hc w hw x hhalf).trans_eq ?_
    congr 2
    ring
  have hB_le : μ2.real B ≤ 2 * Real.exp (-ν ^ 2 * m / (2 * c)) := by
    rw [hB_eq]
    refine (ensemble_single_score_concentration P eval hmeas hIcc hm hc w' hw' x hhalf).trans_eq ?_
    congr 2
    ring
  calc
    μ2.real {ω | ν ≤ |ensembleClassifier w (firstEnsemble eval ω) x -
          ensembleClassifier w' (secondEnsemble eval ω) x|}
      ≤ μ2.real (A ∪ B) := measureReal_mono hsub
    _ ≤ μ2.real A + μ2.real B := measureReal_union_le A B
    _ ≤ 2 * Real.exp (-ν ^ 2 * m / (2 * c)) + 2 * Real.exp (-ν ^ 2 * m / (2 * c)) :=
        add_le_add hA_le hB_le
    _ = 4 * Real.exp (-ν ^ 2 * m / (2 * c)) := by ring

/-- **Theorem 4.1 (Uniform Validation-Set Score Concentration, `\label{Thm:concentration}`)**:
across any finite validation set `D_valid : Finset X`, two independent `m`-model ensembles agree
within `ν ≥ 0` on every `x ∈ D_valid` with probability at least
`1 - 4 |D_valid| exp(-ν² m / (2c))`. -/
theorem ensemble_score_concentration_uniform {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (w w' : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m)
    (hw' : ∑ j : Fin m, (w'.weights j) ^ 2 ≤ c / m)
    (D_valid : Finset X) {ν : ℝ} (hν : 0 ≤ ν) :
    1 - 4 * (D_valid.card : ℝ) * Real.exp (-ν ^ 2 * m / (2 * c)) ≤
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ∀ x ∈ D_valid, |ensembleClassifier w (firstEnsemble eval ω) x -
          ensembleClassifier w' (secondEnsemble eval ω) x| < ν} := by
  let μ2 := Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)
  let E : Set (Fin m ⊕ Fin m → H) :=
    {ω | ∀ x ∈ D_valid, |ensembleClassifier w (firstEnsemble eval ω) x -
      ensembleClassifier w' (secondEnsemble eval ω) x| < ν}
  let B : X → Set (Fin m ⊕ Fin m → H) := fun x ↦
    {ω | ν ≤ |ensembleClassifier w (firstEnsemble eval ω) x -
      ensembleClassifier w' (secondEnsemble eval ω) x|}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ x ∈ D_valid,
        {ω | |ensembleClassifier w (firstEnsemble eval ω) x -
          ensembleClassifier w' (secondEnsemble eval ω) x| < ν} := by
      ext ω
      simp [E]
    rw [hE_eq]
    refine Finset.measurableSet_biInter D_valid fun x _ ↦ ?_
    exact measurableSet_lt
      ((measurable_firstEnsemble_score w eval hmeas x).sub
        (measurable_secondEnsemble_score w' eval hmeas x)).norm
      measurable_const
  have hcompl_eq : Eᶜ = ⋃ x : D_valid, B x.1 := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_lt, Set.mem_iUnion,
      Subtype.exists, E, B]
  have hunion_le : μ2.real Eᶜ ≤ 4 * (D_valid.card : ℝ) * Real.exp (-ν ^ 2 * m / (2 * c)) := by
    rw [hcompl_eq]
    calc
      μ2.real (⋃ x : D_valid, B x.1) ≤ ∑ x : D_valid, μ2.real (B x.1) :=
        measureReal_iUnion_fintype_le _
      _ ≤ ∑ _x : D_valid, 4 * Real.exp (-ν ^ 2 * m / (2 * c)) :=
          Finset.sum_le_sum fun x _ ↦
            ensemble_score_concentration_pointwise P eval hmeas hIcc hm hc w w' hw hw' x.1 hν
      _ = 4 * (D_valid.card : ℝ) * Real.exp (-ν ^ 2 * m / (2 * c)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
          ring
  have hcompl := probReal_compl_eq_one_sub (μ := μ2) hE_meas
  linarith

/-- **Remark 1 Corollary (Uniform-Weight Ensemble Concentration)**: for uniform simplex weights
`w = w' = uniformSimplexWeights hm` (`λ_j = 1 / m`, `‖λ‖₂² = 1 / m`, so `c = 1`), the scores of
two independent uniform ensembles agree within `ν ≥ 0` across `D_valid` with probability at least
`1 - 4 |D_valid| exp(-ν² m / 2)`. -/
theorem uniform_ensemble_score_concentration {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) (D_valid : Finset X) {ν : ℝ} (hν : 0 ≤ ν) :
    1 - 4 * (D_valid.card : ℝ) * Real.exp (-ν ^ 2 * m / 2) ≤
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ∀ x ∈ D_valid,
          |ensembleClassifier (uniformSimplexWeights hm) (firstEnsemble eval ω) x -
            ensembleClassifier (uniformSimplexWeights hm) (secondEnsemble eval ω) x| < ν} := by
  have hw : ∑ j : Fin m, ((uniformSimplexWeights hm).weights j) ^ 2 ≤ (1 : ℝ) / m :=
    (sum_uniformSimplexWeights_sq hm).le
  have hres := ensemble_score_concentration_uniform P eval hmeas hIcc hm zero_lt_one
    (uniformSimplexWeights hm) (uniformSimplexWeights hm) hw hw D_valid hν
  simpa using hres

end ScoreConcentration

section PredictionConcentration

private lemma measurable_decide_half_le {Ω : Type*} [MeasurableSpace Ω]
    {g : Ω → ℝ} (hg : Measurable g) :
    Measurable (fun ω ↦ decide (1 / 2 ≤ g ω)) := by
  classical
  intro s _
  have hpre : (fun ω ↦ decide (1 / 2 ≤ g ω)) ⁻¹' s =
      (if true ∈ s then {ω | 1 / 2 ≤ g ω} else ∅) ∪
        (if false ∈ s then {ω | ¬ 1 / 2 ≤ g ω} else ∅) := by
    ext ω
    simp only [Set.mem_preimage]
    by_cases hgω : (1 / 2 : ℝ) ≤ g ω
    · rw [decide_eq_true hgω]
      simp_all
    · rw [decide_eq_false hgω]
      simp_all
  rw [hpre]
  refine MeasurableSet.union ?_ ?_
  · split_ifs
    · exact measurableSet_le measurable_const hg
    · exact MeasurableSet.empty
  · split_ifs
    · exact (measurableSet_le measurable_const hg).compl
    · exact MeasurableSet.empty

/-- **Deterministic `2δ`-separation lemma**: if scores `a, b` each have distance at least `δ` from
the decision threshold `1 / 2` yet yield different binary predictions `𝟙[1 / 2 ≤ ·]`, then
`|a - b| ≥ 2δ`. -/
theorem score_abs_ge_two_mul_delta_of_thresholdPredict_ne {a b δ : ℝ}
    (ha : δ ≤ |a - 1 / 2|) (hb : δ ≤ |b - 1 / 2|)
    (hne : decide (1 / 2 ≤ a) ≠ decide (1 / 2 ≤ b)) :
    2 * δ ≤ |a - b| := by
  by_cases ha_ge : 1 / 2 ≤ a
  · have hb_lt : b < 1 / 2 := by
      by_contra hb_ge
      push Not at hb_ge
      have h1 : decide (1 / 2 ≤ a) = true := decide_eq_true ha_ge
      have h2 : decide (1 / 2 ≤ b) = true := decide_eq_true hb_ge
      exact hne (h1.trans h2.symm)
    have ha' : δ ≤ a - 1 / 2 := by rwa [abs_of_nonneg (by linarith)] at ha
    have hb' : δ ≤ 1 / 2 - b := by
      rw [abs_of_neg (by linarith), neg_sub] at hb
      exact hb
    have hab : 0 ≤ a - b := by linarith
    rw [abs_of_nonneg hab]
    linarith
  · push Not at ha_ge
    have hb_ge : 1 / 2 ≤ b := by
      by_contra hb_lt
      push Not at hb_lt
      have h1 : decide (1 / 2 ≤ a) = false := decide_eq_false (not_le.mpr ha_ge)
      have h2 : decide (1 / 2 ≤ b) = false := decide_eq_false (not_le.mpr hb_lt)
      exact hne (h1.trans h2.symm)
    have ha' : δ ≤ 1 / 2 - a := by
      rw [abs_of_neg (by linarith), neg_sub] at ha
      exact ha
    have hb' : δ ≤ b - 1 / 2 := by rwa [abs_of_nonneg (by linarith)] at hb
    have hba : 0 ≤ b - a := by linarith
    rw [abs_sub_comm, abs_of_nonneg hba]
    linarith

private lemma ensemble_prediction_agreement_of_sum_margin {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (w w' : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m)
    (hw' : ∑ j : Fin m, (w'.weights j) ^ 2 ≤ c / m)
    (D₀ : Finset X) {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hsum₁ : ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ} ≤
      θ * (D₀.card : ℝ))
    (hsum₂ : ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ} ≤
      θ * (D₀.card : ℝ)) :
    1 - (4 * Real.exp (-2 * δ ^ 2 * m / c) + 2 * θ) * (D₀.card : ℝ) ≤
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ∀ x ∈ D₀,
          thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x =
            thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x} := by
  let μ2 := Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)
  let E : Set (Fin m ⊕ Fin m → H) :=
    {ω | ∀ x ∈ D₀,
      thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x =
        thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x}
  let D_x (x : X) : Set (Fin m ⊕ Fin m → H) :=
    {ω | thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x ≠
      thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x}
  let S_x (x : X) : Set (Fin m ⊕ Fin m → H) :=
    {ω | 2 * δ ≤ |ensembleClassifier w (firstEnsemble eval ω) x -
      ensembleClassifier w' (secondEnsemble eval ω) x|}
  let M₁ (x : X) : Set (Fin m ⊕ Fin m → H) :=
    {ω | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ}
  let M₂ (x : X) : Set (Fin m ⊕ Fin m → H) :=
    {ω | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ}
  have hE_meas : MeasurableSet E := by
    have hE_eq : E = ⋂ x ∈ D₀,
        {ω | thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x =
          thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x} := by
      ext ω
      simp [E]
    rw [hE_eq]
    refine Finset.measurableSet_biInter D₀ fun x _ ↦ ?_
    have hm1 := measurable_decide_half_le (measurable_firstEnsemble_score w eval hmeas x)
    have hm2 := measurable_decide_half_le (measurable_secondEnsemble_score w' eval hmeas x)
    exact measurableSet_eq_fun hm1 hm2
  have hpoint_sub : ∀ x ∈ D₀, D_x x ⊆ (S_x x ∪ M₁ x) ∪ M₂ x := by
    intro x _ ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, D_x, S_x, M₁, M₂] at hω ⊢
    by_cases hm1 : |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ
    · exact Or.inl (Or.inr hm1)
    · by_cases hm2 : |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ
      · exact Or.inr hm2
      · exact Or.inl (Or.inl
          (score_abs_ge_two_mul_delta_of_thresholdPredict_ne
            (not_lt.mp hm1) (not_lt.mp hm2) hω))
  have hpoint_le : ∀ x ∈ D₀,
      μ2.real (D_x x) ≤ 4 * Real.exp (-2 * δ ^ 2 * m / c) + μ2.real (M₁ x) + μ2.real (M₂ x) := by
    intro x hx
    have hconc := ensemble_score_concentration_pointwise P eval hmeas hIcc hm hc w w' hw hw' x
      (by linarith : 0 ≤ 2 * δ)
    have hexp_eq : -(2 * δ) ^ 2 * m / (2 * c) = -2 * δ ^ 2 * m / c := by
      have hc_ne : c ≠ 0 := ne_of_gt hc
      field_simp [hc_ne]
    rw [hexp_eq] at hconc
    have h1 : μ2.real (D_x x) ≤ μ2.real ((S_x x ∪ M₁ x) ∪ M₂ x) :=
      measureReal_mono (hpoint_sub x hx)
    have h2 : μ2.real ((S_x x ∪ M₁ x) ∪ M₂ x) ≤ μ2.real (S_x x ∪ M₁ x) + μ2.real (M₂ x) :=
      measureReal_union_le _ _
    have h3 : μ2.real (S_x x ∪ M₁ x) ≤ μ2.real (S_x x) + μ2.real (M₁ x) :=
      measureReal_union_le _ _
    linarith
  have hcompl_eq : Eᶜ = ⋃ x : D₀, D_x x.1 := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      Subtype.exists, E, D_x]
  have hunion_le : μ2.real Eᶜ ≤ (4 * Real.exp (-2 * δ ^ 2 * m / c) + 2 * θ) * (D₀.card : ℝ) := by
    rw [hcompl_eq]
    have hconst : (∑ _x ∈ D₀, 4 * Real.exp (-2 * δ ^ 2 * m / c)) =
        4 * Real.exp (-2 * δ ^ 2 * m / c) * (D₀.card : ℝ) := by
      simp [mul_comm]
    calc
      μ2.real (⋃ x : D₀, D_x x.1) ≤ ∑ x : D₀, μ2.real (D_x x.1) :=
        measureReal_iUnion_fintype_le _
      _ = ∑ x ∈ D₀, μ2.real (D_x x) := Finset.sum_coe_sort D₀ (fun x ↦ μ2.real (D_x x))
      _ ≤ ∑ x ∈ D₀, (4 * Real.exp (-2 * δ ^ 2 * m / c) + μ2.real (M₁ x) + μ2.real (M₂ x)) :=
        Finset.sum_le_sum hpoint_le
      _ = (∑ _x ∈ D₀, 4 * Real.exp (-2 * δ ^ 2 * m / c)) +
            (∑ x ∈ D₀, μ2.real (M₁ x)) + (∑ x ∈ D₀, μ2.real (M₂ x)) := by
        simp only [Finset.sum_add_distrib]
      _ ≤ 4 * Real.exp (-2 * δ ^ 2 * m / c) * (D₀.card : ℝ) +
            θ * (D₀.card : ℝ) + θ * (D₀.card : ℝ) := by
        linarith [hconst, hsum₁, hsum₂]
      _ = (4 * Real.exp (-2 * δ ^ 2 * m / c) + 2 * θ) * (D₀.card : ℝ) := by ring
  have hcompl := probReal_compl_eq_one_sub (μ := μ2) hE_meas
  linarith

private lemma sum_measureReal_abs_sub_half_lt_le_of_confident {Ω X : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (D₀ : Finset X) {δ θ : ℝ} {h : Ω → X → ℝ}
    (hmeas : ∀ x ∈ D₀, MeasurableSet {ω | |h ω x - 1 / 2| < δ})
    (hconf : ∀ ω, IsConfidentClassifier (empiricalSetMeasure D₀) δ θ (h ω)) :
    ∑ x ∈ D₀, μ.real {ω | |h ω x - 1 / 2| < δ} ≤ θ * (D₀.card : ℝ) := by
  classical
  rcases D₀.eq_empty_or_nonempty with rfl | hD₀
  · simp
  have hcard_pos : (0 : ℝ) < (D₀.card : ℝ) := Nat.cast_pos.mpr (Finset.Nonempty.card_pos hD₀)
  have hint_eq : ∀ x ∈ D₀,
      μ.real {ω | |h ω x - 1 / 2| < δ} =
        ∫ ω, ({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ) ω ∂μ := fun x hx ↦
    (integral_indicator_one (hmeas x hx)).symm
  have hint_ble : ∀ x ∈ D₀,
      Integrable (({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ)) μ := fun x hx ↦
    (integrable_const (1 : ℝ)).indicator (hmeas x hx)
  rw [Finset.sum_congr rfl hint_eq, ← integral_finset_sum_real μ D₀ hint_ble]
  have hpt : ∀ ω : Ω,
      (∑ x ∈ D₀, ({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ) ω) ≤
        θ * (D₀.card : ℝ) := by
    intro ω
    have hsum_card :
        (∑ x ∈ D₀, ({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ) ω) =
          ((D₀.filter fun x ↦ |h ω x - 1 / 2| < δ).card : ℝ) := by
      have hterm : ∀ x ∈ D₀,
          ({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ) ω =
            if |h ω x - 1 / 2| < δ then (1 : ℝ) else 0 := by
        intro x _
        rw [Set.indicator_apply]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
    have hconf_ω : (empiricalSetMeasure D₀).real {x | |h ω x - 1 / 2| < δ} < θ :=
      (isConfidentClassifier_def (empiricalSetMeasure D₀) δ θ (h ω)).mp (hconf ω)
    rw [empiricalSetMeasure_def, Measure.real, Measure.uniformOfFinset_apply,
      ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hconf_ω
    rw [hsum_card]
    exact (div_lt_iff₀ hcard_pos).mp hconf_ω |>.le
  calc
    ∫ ω, (∑ x ∈ D₀, ({ω | |h ω x - 1 / 2| < δ} : Set Ω).indicator (1 : Ω → ℝ) ω) ∂μ
      ≤ ∫ _ω, θ * (D₀.card : ℝ) ∂μ :=
        integral_mono (integrable_finset_sum_real μ D₀ hint_ble) (integrable_const _) hpt
    _ = θ * (D₀.card : ℝ) := by simp

/-- **Theorem 4.2 (Prediction Agreement of Confident Ensembles under Empirical Confidence,
`\label{thm::score variation}`)**: when both ensembled classifiers are
`(empiricalSetMeasure D₀, δ, θ)`-confident in the sense of Definition 5 (`IsConfidentClassifier`),
their thresholded predictions agree across all `x ∈ D₀` with probability at least
`1 - (4 exp(-2δ² m / c) + 2θ) |D₀|`. -/
theorem ensemble_prediction_agreement_of_confident {H X : Type*} [MeasurableSpace H]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (w w' : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m)
    (hw' : ∑ j : Fin m, (w'.weights j) ^ 2 ≤ c / m)
    (D₀ : Finset X) {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hconf₁ : ∀ ω, IsConfidentClassifier (empiricalSetMeasure D₀) δ θ
      (ensembleClassifier w (firstEnsemble eval ω)))
    (hconf₂ : ∀ ω, IsConfidentClassifier (empiricalSetMeasure D₀) δ θ
      (ensembleClassifier w' (secondEnsemble eval ω))) :
    1 - (4 * Real.exp (-2 * δ ^ 2 * m / c) + 2 * θ) * (D₀.card : ℝ) ≤
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ∀ x ∈ D₀,
          thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x =
            thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x} := by
  let μ2 := Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)
  have hm1 : ∀ x ∈ D₀, MeasurableSet
      {ω : Fin m ⊕ Fin m → H | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ} :=
    fun x _ ↦ measurableSet_lt
      ((measurable_firstEnsemble_score w eval hmeas x).sub measurable_const).norm
      measurable_const
  have hm2 : ∀ x ∈ D₀, MeasurableSet
      {ω : Fin m ⊕ Fin m → H | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ} :=
    fun x _ ↦ measurableSet_lt
      ((measurable_secondEnsemble_score w' eval hmeas x).sub measurable_const).norm
      measurable_const
  exact ensemble_prediction_agreement_of_sum_margin P eval hmeas hIcc hm hc w w' hw hw' D₀ hδ
    (sum_measureReal_abs_sub_half_lt_le_of_confident μ2 D₀ hm1 hconf₁)
    (sum_measureReal_abs_sub_half_lt_le_of_confident μ2 D₀ hm2 hconf₂)

/-- **Theorem 4.2 (Pointwise Margin Version, `\label{thm::score variation}`,
`Sections/Section4-Disparity-Reduction.tex:66-71`)**: if for each `x ∈ D₀`, each ensemble lands
inside the `δ`-band `(1 / 2 - δ, 1 / 2 + δ)` with probability at most `θ`, then their thresholded
predictions agree across all `x ∈ D₀` with probability at least
`1 - (4 exp(-2δ² m / c) + 2θ) |D₀|`. -/
theorem ensemble_prediction_agreement_of_pointwise_margin {H X : Type*} [MeasurableSpace H]
    (P : Measure H) [IsProbabilityMeasure P] (eval : H → X → ℝ)
    (hmeas : ∀ x, Measurable (fun h ↦ eval h x))
    (hIcc : ∀ h x, eval h x ∈ Set.Icc (0 : ℝ) 1)
    {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 < c)
    (w w' : StdSimplex ℝ (Fin m))
    (hw : ∑ j : Fin m, (w.weights j) ^ 2 ≤ c / m)
    (hw' : ∑ j : Fin m, (w'.weights j) ^ 2 ≤ c / m)
    (D₀ : Finset X) {δ θ : ℝ} (hδ : 0 ≤ δ)
    (hmargin₁ : ∀ x ∈ D₀,
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ} ≤ θ)
    (hmargin₂ : ∀ x ∈ D₀,
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ} ≤ θ) :
    1 - (4 * Real.exp (-2 * δ ^ 2 * m / c) + 2 * θ) * (D₀.card : ℝ) ≤
      (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
        {ω | ∀ x ∈ D₀,
          thresholdPredict (ensembleClassifier w (firstEnsemble eval ω)) x =
            thresholdPredict (ensembleClassifier w' (secondEnsemble eval ω)) x} := by
  have hsum₁ :
      ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
          {ω | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ} ≤
        θ * (D₀.card : ℝ) := by
    calc
      ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
            {ω | |ensembleClassifier w (firstEnsemble eval ω) x - 1 / 2| < δ}
        ≤ ∑ _x ∈ D₀, θ := Finset.sum_le_sum hmargin₁
      _ = θ * (D₀.card : ℝ) := by simp [mul_comm]
  have hsum₂ :
      ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
          {ω | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ} ≤
        θ * (D₀.card : ℝ) := by
    calc
      ∑ x ∈ D₀, (Measure.pi (fun _ : Fin m ⊕ Fin m ↦ P)).real
            {ω | |ensembleClassifier w' (secondEnsemble eval ω) x - 1 / 2| < δ}
        ≤ ∑ _x ∈ D₀, θ := Finset.sum_le_sum hmargin₂
      _ = θ * (D₀.card : ℝ) := by simp [mul_comm]
  exact ensemble_prediction_agreement_of_sum_margin P eval hmeas hIcc hm hc w w' hw hw' D₀ hδ
    hsum₁ hsum₂

end PredictionConcentration

end Papers.arxiv_2306_09425

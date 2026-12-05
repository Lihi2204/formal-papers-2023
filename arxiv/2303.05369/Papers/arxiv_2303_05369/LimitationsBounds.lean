module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.LimitationsDynamics
public import Papers.arxiv_2303_05369.GeneralBounds
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.Moments.SquaredSubgaussianMGF
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# $\mathcal{O}(1/n)$ Generalization Gap Bounds for the SCO Counter-Example

Formalization of Appendix A.2 (`\label{in-expectation-bound-generalization-error-counter-example}`,
eq. `(38)`, and `\label{tail-bound-generalization-error-counter-example}`, eq. `(39)`,
ll. 550–574) and Appendix E.9 (`\label{pr:example}`, `\label{def:sigmaproof}`, eq. `(51)`,
ll. 1111–1263) of *Data-dependent Generalization Bounds via Variable-Size Compressibility*
(`main.tex`).

## Main declarations

* `Papers.«arxiv-2303.05369».scoQuantV0`, `scoQuantV0_def`, `scoQuantV0_neg`,
  `neg_half_lambda_lt_scoQuantV0`, `abs_scoQuantV0_le`, `scoQuantV1`, `scoQuantV1_def`,
  `scoQuantV1_neg`, `scoQuantV1_sq`, `scoQuantVec0`, `scoQuantVec0_def`, `scoQuantVec0_apply`,
  `scoQuantVec0_ne_zero`, `scoQuantVec0_mem_ball`: quantized surrogate coordinate levels
  $v_0 = \frac{\lambda_n}{2}(-1 + (1 - \eta_n)^{T_n})$ and $v_1 = -\eta_n$, and the all-$v_0$
  surrogate vector.
* `Papers.«arxiv-2303.05369».scoGoodEvent`, `scoGoodEvent_def`, `mem_scoGoodEvent_iff`,
  `measurableSet_scoGoodEvent`, `scoTrainMeasure_compl_scoGoodEvent_le`: bad-coordinate
  concentration event $\{T_n / 2 \le \|\mathbf{B}\|_0 \le T_n\}$ and its exponential tail bound.
* `Papers.«arxiv-2303.05369».scoQuantCoordMeasure`, `scoQuantCoordMeasure_def`,
  `scoQuantProductMeasure`, `scoQuantProductMeasure_def`,
  `scoQuantProductMeasure_isProbabilityMeasure`, `scoQuantProductMeasure_one`,
  `scoExpQuantKernel`, `scoExpQuantKernel_def`, `scoExpQuantKernel_isMarkovKernel`,
  `scoExpQuantKernel_one_of_mem`, `scoExpQuantKernel_of_notMem`, `scoTailQuantKernel`,
  `scoTailQuantKernel_def`, `scoTailQuantKernel_isMarkovKernel`, `scoTailQuantKernel_one_of_mem`,
  `scoTailQuantKernel_of_notMem`, `scoTailPriorKernel`, `scoTailPriorKernel_def`,
  `scoTailPriorKernel_isMarkovKernel`, `scoTailPriorKernel_of_mem`,
  `scoTailPriorKernel_of_notMem`: randomized coordinatewise quantization kernels and
  Gaussian-switched PAC-Bayes prior kernel.
* `Papers.«arxiv-2303.05369».scoLoss_mem_Icc_of_quantSupport`,
  `abs_scoLoss_le_of_quantSupport`: uniform quantization loss range
  $[-1/(4n^2), 2/(5n) + 1/(4n^2)]$ and magnitude bound
  $|\ell(\mathbf{z}, \hat{\mathbf{w}})| \le 2/(5n) + 1/(4n^2)$ (`\label{def:sigmaproof}`).
* `Papers.«arxiv-2303.05369».in_expectation_genError_scoGDAlg_le`: explicit $\mathcal{O}(1/n)$
  in-expectation bound (`\label{in-expectation-bound-generalization-error-counter-example}`,
  eq. `(38)`).
* `Papers.«arxiv-2303.05369».prob_genError_scoGDAlg_gt_le`: explicit $\mathcal{O}(1/n)$
  high-probability tail generalization bound
  (`\label{tail-bound-generalization-error-counter-example}`, eq. `(39)`).
* `Papers.«arxiv-2303.05369».exists_nontrivial_limitationsBounds_witness`: concrete evaluation
  witness at $n = 1$ and $n = 15$.

## Source correspondence

* `\label{in-expectation-bound-generalization-error-counter-example}` (`main.tex`, eq. `(38)`,
  ll. 564–567; proof Appendix E.9.1, ll. 1112–1221): `scoQuantV0`, `scoQuantV1`, `scoGoodEvent`,
  `scoQuantProductMeasure`, `scoExpQuantKernel`, `abs_scoLoss_le_of_quantSupport`,
  `in_expectation_genError_scoGDAlg_le`.
* `\label{tail-bound-generalization-error-counter-example}` (`main.tex`, eq. `(39)`,
  ll. 568–572; proof Appendix E.9.2, ll. 1223–1263): `scoTailQuantKernel`, `scoTailPriorKernel`,
  `prob_genError_scoGDAlg_gt_le`.
* `\label{def:sigmaproof}` (`main.tex`, eq. `(51)`, l. 1151): `scoLoss_mem_Icc_of_quantSupport`,
  `abs_scoLoss_le_of_quantSupport`.

## Formalization notes

* `main.tex` eq. `(51)` (`\label{def:sigmaproof}`, l. 1151) states
  $0 \le \ell(\mathbf{z}, \hat{\mathbf{w}}) < 2/(5n) + 1/(4n^2)$. Because of the linear term
  $\lambda_n \langle \hat{\mathbf{w}}, \mathbf{z} \rangle$, $\ell(\mathbf{z}, \hat{\mathbf{w}})$
  can take negative values down to $-1/(4n^2)$; `scoLoss_mem_Icc_of_quantSupport` establishes the
  exact signed range $[-1/(4n^2), 2/(5n) + 1/(4n^2)]$, which preserves
  $|\ell(\mathbf{z}, \hat{\mathbf{w}})| \le 2/(5n) + 1/(4n^2)$ and sub-Gaussian width
  $2/(5n) + 1/(2n^2) \le 1/n$.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory ProbabilityTheory InformationTheory Set
open scoped ENNReal NNReal InnerProductSpace

section QuantizationAndGoodEvent

/-- Good-coordinate quantized value $v_0 = \frac{\lambda_n}{2}(-1 + (1 - \eta_n)^{T_n})$. -/
noncomputable def scoQuantV0 (n : ℕ) : ℝ := (scoLambda n / 2) * (-1 + (1 - scoEta n) ^ (scoT n))

/-- Definitional unfolding of `scoQuantV0`. -/
theorem scoQuantV0_def (n : ℕ) :
    scoQuantV0 n = (scoLambda n / 2) * (-1 + (1 - scoEta n) ^ (scoT n)) := (rfl)

/-- For `1 ≤ n`, `scoQuantV0 n < 0`. -/
theorem scoQuantV0_neg {n : ℕ} (hn : 1 ≤ n) : scoQuantV0 n < 0 := by
  have hη_pos : 0 < scoEta n := scoEta_pos hn
  have hη_lt : 2 * scoEta n < 1 := two_mul_scoEta_lt_one hn
  have hlam_pos : 0 < scoLambda n := scoLambda_pos hn
  have hpow_lt : (1 - scoEta n) ^ (scoT n) < 1 :=
    pow_lt_one₀ (by linarith) (by linarith) (scoT_pos hn).ne'
  rw [scoQuantV0_def]; nlinarith

/-- For `1 ≤ n`, `-(scoLambda n / 2) < scoQuantV0 n`. -/
theorem neg_half_lambda_lt_scoQuantV0 {n : ℕ} (hn : 1 ≤ n) :
    -(scoLambda n / 2) < scoQuantV0 n := by
  have hη_pos : 0 < scoEta n := scoEta_pos hn
  have hη_lt : 2 * scoEta n < 1 := two_mul_scoEta_lt_one hn
  have hlam_pos : 0 < scoLambda n := scoLambda_pos hn
  have hpow_pos : 0 < (1 - scoEta n) ^ (scoT n) := pow_pos (by linarith) (scoT n)
  rw [scoQuantV0_def]; nlinarith

/-- For `1 ≤ n`, `|scoQuantV0 n| ≤ scoLambda n / 2`. -/
theorem abs_scoQuantV0_le {n : ℕ} (hn : 1 ≤ n) : |scoQuantV0 n| ≤ scoLambda n / 2 := by
  rw [abs_le]
  exact ⟨(neg_half_lambda_lt_scoQuantV0 hn).le,
    (scoQuantV0_neg hn).le.trans (half_pos (scoLambda_pos hn)).le⟩

/-- Bad-coordinate quantized value $v_1 = -\eta_n$. -/
noncomputable def scoQuantV1 (n : ℕ) : ℝ := -scoEta n

/-- Definitional unfolding of `scoQuantV1`. -/
theorem scoQuantV1_def (n : ℕ) : scoQuantV1 n = -scoEta n := (rfl)

/-- For `1 ≤ n`, `scoQuantV1 n < 0`. -/
theorem scoQuantV1_neg {n : ℕ} (hn : 1 ≤ n) : scoQuantV1 n < 0 := neg_lt_zero.mpr (scoEta_pos hn)

/-- Squared value `(scoQuantV1 n) ^ 2 = scoEta n ^ 2`. -/
theorem scoQuantV1_sq (n : ℕ) : (scoQuantV1 n) ^ 2 = scoEta n ^ 2 := by rw [scoQuantV1_def, neg_sq]

/-- All-$v_0$ quantized vector in `EuclideanSpace ℝ (Fin (scoDim n))`. -/
noncomputable def scoQuantVec0 (n : ℕ) : EuclideanSpace ℝ (Fin (scoDim n)) :=
  WithLp.toLp 2 fun _ : Fin (scoDim n) ↦ scoQuantV0 n

/-- Definitional unfolding of `scoQuantVec0`. -/
theorem scoQuantVec0_def (n : ℕ) :
    scoQuantVec0 n = WithLp.toLp 2 fun _ : Fin (scoDim n) ↦ scoQuantV0 n := (rfl)

@[simp, grind =]
theorem scoQuantVec0_apply (n : ℕ) (j : Fin (scoDim n)) : (scoQuantVec0 n) j = scoQuantV0 n := (rfl)

/-- For `1 ≤ n`, `scoQuantVec0 n ≠ 0`. -/
theorem scoQuantVec0_ne_zero {n : ℕ} (hn : 1 ≤ n) : scoQuantVec0 n ≠ 0 := by
  intro h0
  have hj := congrArg (fun x : EuclideanSpace ℝ (Fin (scoDim n)) ↦ x ⟨0, scoDim_pos hn⟩) h0
  simp only [scoQuantVec0_apply, PiLp.zero_apply] at hj
  exact (scoQuantV0_neg hn).ne hj

/-- Good bad-coordinate concentration event $\{T_n / 2 \le \|\mathbf{B}\|_0 \le T_n\}$. -/
def scoGoodEvent (n : ℕ) : Set (Fin n → Fin (scoDim n) → Bool) :=
  {s | (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)}

/-- Definitional unfolding of `scoGoodEvent`. -/
theorem scoGoodEvent_def (n : ℕ) :
    scoGoodEvent n =
      {s | (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ)} :=
  (rfl)

@[simp, grind =]
theorem mem_scoGoodEvent_iff {n : ℕ} {s : Fin n → Fin (scoDim n) → Bool} :
    s ∈ scoGoodEvent n ↔
      (scoT n : ℝ) / 2 ≤ (scoBadCount n s : ℝ) ∧ (scoBadCount n s : ℝ) ≤ (scoT n : ℝ) := Iff.rfl

/-- `scoGoodEvent n` is measurable. -/
theorem measurableSet_scoGoodEvent (n : ℕ) : MeasurableSet (scoGoodEvent n) :=
  MeasurableSet.of_discrete

/-- Upper bound on the failure probability $\mathbb{P}(\mathcal{E} = 1)$ for `1 ≤ n`. -/
theorem scoTrainMeasure_compl_scoGoodEvent_le {n : ℕ} (hn : 1 ≤ n) :
    scoTrainMeasure n (scoGoodEvent n)ᶜ ≤ ENNReal.ofReal (2 * Real.exp (-(scoT n : ℝ) / 36)) := by
  have hge : 1 - 2 * Real.exp (-(scoT n : ℝ) / 36) ≤ (scoTrainMeasure n).real (scoGoodEvent n) :=
    scoBadCount_prob_mem_Icc_ge hn
  have hsum : (scoTrainMeasure n).real (scoGoodEvent n) +
      (scoTrainMeasure n).real (scoGoodEvent n)ᶜ = 1 := by
    have h :=
      measureReal_add_measureReal_compl (μ := scoTrainMeasure n) (measurableSet_scoGoodEvent n)
    simpa [probReal_univ] using h
  have hle : (scoTrainMeasure n).real (scoGoodEvent n)ᶜ ≤ 2 * Real.exp (-(scoT n : ℝ) / 36) := by
    linarith
  have hmeas_eq : scoTrainMeasure n (scoGoodEvent n)ᶜ =
      ENNReal.ofReal ((scoTrainMeasure n).real (scoGoodEvent n)ᶜ) :=
    (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  rw [hmeas_eq]; exact ENNReal.ofReal_le_ofReal hle

/-- Coordinatewise Bernoulli quantization measure on `ℝ` at coordinate `j`. -/
noncomputable def scoQuantCoordMeasure (n : ℕ) (r : ℝ)
    (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) : Measure ℝ :=
  if scoBadCoord n s j then
    ENNReal.ofReal r • Measure.dirac (scoQuantV0 n) +
      ENNReal.ofReal (1 - r) • Measure.dirac (scoQuantV1 n)
  else Measure.dirac (scoQuantV0 n)

/-- Definitional unfolding of `scoQuantCoordMeasure`. -/
theorem scoQuantCoordMeasure_def (n : ℕ) (r : ℝ)
    (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) :
    scoQuantCoordMeasure n r s j =
      if scoBadCoord n s j then
        ENNReal.ofReal r • Measure.dirac (scoQuantV0 n) +
          ENNReal.ofReal (1 - r) • Measure.dirac (scoQuantV1 n)
      else Measure.dirac (scoQuantV0 n) := (rfl)

private lemma scoQuantCoordMeasure_isProbabilityMeasure (n : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Fin n → Fin (scoDim n) → Bool) (j : Fin (scoDim n)) :
    IsProbabilityMeasure (scoQuantCoordMeasure n r s j) := by
  refine ⟨?_⟩; rw [scoQuantCoordMeasure_def]; split_ifs
  · simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hr0 (sub_nonneg.mpr hr1), add_sub_cancel, ENNReal.ofReal_one]
  · simp

/-- Product Bernoulli quantization law on `EuclideanSpace ℝ (Fin (scoDim n))` given `s`:
coordinate `j` equals `scoQuantV0 n` w.p. `r` and `scoQuantV1 n` w.p. `1 - r` on bad coordinates,
and `scoQuantV0 n` w.p. `1` on good coordinates. -/
noncomputable def scoQuantProductMeasure (n : ℕ) (r : ℝ)
    (s : Fin n → Fin (scoDim n) → Bool) : Measure (EuclideanSpace ℝ (Fin (scoDim n))) :=
  (Measure.pi fun j : Fin (scoDim n) ↦ scoQuantCoordMeasure n r s j).map (WithLp.toLp 2)

/-- Definitional unfolding of `scoQuantProductMeasure`. -/
theorem scoQuantProductMeasure_def (n : ℕ) (r : ℝ)
    (s : Fin n → Fin (scoDim n) → Bool) :
    scoQuantProductMeasure n r s =
      (Measure.pi fun j : Fin (scoDim n) ↦ scoQuantCoordMeasure n r s j).map (WithLp.toLp 2) :=
  (rfl)

/-- `scoQuantProductMeasure n r s` is a probability measure whenever `0 ≤ r ≤ 1`. -/
theorem scoQuantProductMeasure_isProbabilityMeasure (n : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (s : Fin n → Fin (scoDim n) → Bool) :
    IsProbabilityMeasure (scoQuantProductMeasure n r s) := by
  have : ∀ j, IsProbabilityMeasure (scoQuantCoordMeasure n r s j) :=
    fun j ↦ scoQuantCoordMeasure_isProbabilityMeasure n hr0 hr1 s j
  rw [scoQuantProductMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (WithLp.measurable_toLp 2 _).aemeasurable).2
    inferInstance

/-- At `r = 1`, `scoQuantProductMeasure n 1 s` collapses to `Measure.dirac (scoQuantVec0 n)`. -/
theorem scoQuantProductMeasure_one (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoQuantProductMeasure n 1 s = Measure.dirac (scoQuantVec0 n) := by
  have hcoord : ∀ j : Fin (scoDim n),
      scoQuantCoordMeasure n 1 s j = Measure.dirac (scoQuantV0 n) := fun j ↦ by
    rw [scoQuantCoordMeasure_def]; split_ifs <;> simp
  have hpi : (Measure.pi fun j : Fin (scoDim n) ↦ scoQuantCoordMeasure n 1 s j) =
      Measure.dirac (fun _ : Fin (scoDim n) ↦ scoQuantV0 n) := by
    simp_rw [hcoord]
    refine Measure.pi_eq (μ := fun _ : Fin (scoDim n) ↦ Measure.dirac (scoQuantV0 n))
      fun A hA ↦ ?_
    by_cases hmem : (fun _ : Fin (scoDim n) ↦ scoQuantV0 n) ∈ Set.univ.pi A
    · have hA_mem : ∀ j, scoQuantV0 n ∈ A j := fun j ↦ hmem j (Set.mem_univ j)
      rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hA), Set.indicator_of_mem hmem,
        Pi.one_apply]
      have hprod : ∀ j, (Measure.dirac (scoQuantV0 n)) (A j) = 1 := fun j ↦ by
        rw [Measure.dirac_apply' _ (hA j), Set.indicator_of_mem (hA_mem j), Pi.one_apply]
      simp [hprod]
    · rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hA), Set.indicator_of_notMem hmem]
      simp only [Set.mem_univ_pi, not_forall] at hmem; obtain ⟨j0, hj0⟩ := hmem
      have h0 : (Measure.dirac (scoQuantV0 n)) (A j0) = 0 := by
        rw [Measure.dirac_apply' _ (hA j0), Set.indicator_of_notMem hj0]
      exact (Finset.prod_eq_zero (Finset.mem_univ j0) h0).symm
  rw [scoQuantProductMeasure_def, hpi, Measure.map_dirac' (WithLp.measurable_toLp 2 _) _]; rfl

/-- Randomized quantization kernel $p_{\hat{\mathbf{W}} \mid S}$ for the in-expectation bound
(Appendix E.9.1): outputs `0` on `(scoGoodEvent n)ᶜ` and `scoQuantProductMeasure n r s` on
`scoGoodEvent n`. -/
noncomputable def scoExpQuantKernel (n : ℕ) (r : ℝ) :
    Kernel (Fin n → Fin (scoDim n) → Bool) (EuclideanSpace ℝ (Fin (scoDim n))) :=
  ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac 0), Measurable.of_discrete⟩

/-- Definitional unfolding of `scoExpQuantKernel`. -/
theorem scoExpQuantKernel_def (n : ℕ) (r : ℝ) :
    scoExpQuantKernel n r =
      ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
        (scoQuantProductMeasure n r s) (Measure.dirac 0), Measurable.of_discrete⟩ := (rfl)

/-- `scoExpQuantKernel n r` is a Markov kernel whenever `0 ≤ r ≤ 1`. -/
theorem scoExpQuantKernel_isMarkovKernel (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (scoExpQuantKernel n r) := by
  refine ⟨fun s ↦ ?_⟩; rw [scoExpQuantKernel_def]
  change IsProbabilityMeasure (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac 0))
  split_ifs; · exact scoQuantProductMeasure_isProbabilityMeasure n hr0 hr1 s
  · infer_instance

/-- Evaluation of `scoExpQuantKernel n 1` when `s ∈ scoGoodEvent n`. -/
theorem scoExpQuantKernel_one_of_mem (n : ℕ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∈ scoGoodEvent n) : scoExpQuantKernel n 1 s = Measure.dirac (scoQuantVec0 n) := by
  rw [scoExpQuantKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n 1 s) (Measure.dirac 0)) = _
  split_ifs; exact scoQuantProductMeasure_one n s

/-- Evaluation of `scoExpQuantKernel n r` when `s ∉ scoGoodEvent n`. -/
theorem scoExpQuantKernel_of_notMem (n : ℕ) (r : ℝ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∉ scoGoodEvent n) : scoExpQuantKernel n r s = Measure.dirac 0 := by
  rw [scoExpQuantKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac 0)) = _
  split_ifs; rfl

/-- Randomized quantization kernel $p_{\hat{\mathbf{W}} \mid S}$ for the tail bound
(Appendix E.9.2): outputs `scoQuantProductMeasure n r s` on `scoGoodEvent n` and `scoGDAlg n s` on
`(scoGoodEvent n)ᶜ`. -/
noncomputable def scoTailQuantKernel (n : ℕ) (r : ℝ) :
    Kernel (Fin n → Fin (scoDim n) → Bool) (EuclideanSpace ℝ (Fin (scoDim n))) :=
  ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac (scoGDAlg n s)), Measurable.of_discrete⟩

/-- Definitional unfolding of `scoTailQuantKernel`. -/
theorem scoTailQuantKernel_def (n : ℕ) (r : ℝ) :
    scoTailQuantKernel n r =
      ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
        (scoQuantProductMeasure n r s) (Measure.dirac (scoGDAlg n s)), Measurable.of_discrete⟩ :=
  (rfl)

/-- `scoTailQuantKernel n r` is a Markov kernel whenever `0 ≤ r ≤ 1`. -/
theorem scoTailQuantKernel_isMarkovKernel (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (scoTailQuantKernel n r) := by
  refine ⟨fun s ↦ ?_⟩; rw [scoTailQuantKernel_def]
  change IsProbabilityMeasure (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac (scoGDAlg n s)))
  split_ifs; · exact scoQuantProductMeasure_isProbabilityMeasure n hr0 hr1 s
  · infer_instance

/-- Evaluation of `scoTailQuantKernel n 1` when `s ∈ scoGoodEvent n`. -/
theorem scoTailQuantKernel_one_of_mem (n : ℕ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∈ scoGoodEvent n) : scoTailQuantKernel n 1 s = Measure.dirac (scoQuantVec0 n) := by
  rw [scoTailQuantKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n 1 s) (Measure.dirac (scoGDAlg n s))) = _
  split_ifs; exact scoQuantProductMeasure_one n s

/-- Evaluation of `scoTailQuantKernel n r` when `s ∉ scoGoodEvent n`. -/
theorem scoTailQuantKernel_of_notMem (n : ℕ) (r : ℝ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∉ scoGoodEvent n) : scoTailQuantKernel n r s = Measure.dirac (scoGDAlg n s) := by
  rw [scoTailQuantKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) (Measure.dirac (scoGDAlg n s))) = _
  split_ifs; rfl

/-- Gaussian-switched PAC-Bayes prior kernel $q_{\hat{\mathbf{W}} \mid S}$ (Appendix E.9.2):
outputs `scoQuantProductMeasure n r s` on `scoGoodEvent n` and the projected isotropic Gaussian
`(multivariateGaussian 0 1).map (scoProj n)` on `(scoGoodEvent n)ᶜ`. -/
noncomputable def scoTailPriorKernel (n : ℕ) (r : ℝ) :
    Kernel (Fin n → Fin (scoDim n) → Bool) (EuclideanSpace ℝ (Fin (scoDim n))) :=
  ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) ((multivariateGaussian 0 1).map (scoProj n)),
    Measurable.of_discrete⟩

/-- Definitional unfolding of `scoTailPriorKernel`. -/
theorem scoTailPriorKernel_def (n : ℕ) (r : ℝ) :
    scoTailPriorKernel n r =
      ⟨fun s ↦ @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
        (scoQuantProductMeasure n r s) ((multivariateGaussian 0 1).map (scoProj n)),
        Measurable.of_discrete⟩ := (rfl)

private lemma measurable_scoProj (n : ℕ) : Measurable (scoProj n) := by
  have hfn : scoProj n = fun x ↦ if ‖x‖ ≤ 1 then x else (‖x‖)⁻¹ • x := funext (scoProj_def n)
  rw [hfn]
  exact Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id
    ((measurable_norm.inv).smul measurable_id)

/-- `scoTailPriorKernel n r` is a Markov kernel whenever `0 ≤ r ≤ 1`. -/
theorem scoTailPriorKernel_isMarkovKernel (n : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsMarkovKernel (scoTailPriorKernel n r) := by
  refine ⟨fun s ↦ ?_⟩; rw [scoTailPriorKernel_def]
  change IsProbabilityMeasure (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) ((multivariateGaussian 0 1).map (scoProj n)))
  split_ifs; · exact scoQuantProductMeasure_isProbabilityMeasure n hr0 hr1 s
  · exact (Measure.isProbabilityMeasure_map_iff (measurable_scoProj n).aemeasurable).2
      inferInstance

/-- Evaluation of `scoTailPriorKernel n r` when `s ∈ scoGoodEvent n`. -/
theorem scoTailPriorKernel_of_mem (n : ℕ) (r : ℝ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∈ scoGoodEvent n) : scoTailPriorKernel n r s = scoQuantProductMeasure n r s := by
  rw [scoTailPriorKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) ((multivariateGaussian 0 1).map (scoProj n))) = _
  split_ifs; rfl

/-- Evaluation of `scoTailPriorKernel n r` when `s ∉ scoGoodEvent n`. -/
theorem scoTailPriorKernel_of_notMem (n : ℕ) (r : ℝ) {s : Fin n → Fin (scoDim n) → Bool}
    (hs : s ∉ scoGoodEvent n) :
    scoTailPriorKernel n r s = (multivariateGaussian 0 1).map (scoProj n) := by
  rw [scoTailPriorKernel_def]
  change (@ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
    (scoQuantProductMeasure n r s) ((multivariateGaussian 0 1).map (scoProj n))) = _
  split_ifs; rfl

end QuantizationAndGoodEvent

section QuantizationLossAndDistortion

private lemma norm_sq_le_of_quant_coord {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} (hs : s ∈ scoGoodEvent n)
    {wh : EuclideanSpace ℝ (Fin (scoDim n))}
    (hcoord : ∀ j : Fin (scoDim n),
      (scoBadCoord n s j = false → wh j = scoQuantV0 n) ∧
      (scoBadCoord n s j = true → wh j = scoQuantV0 n ∨ wh j = scoQuantV1 n)) :
    ‖wh‖ ^ 2 ≤ 2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ j : Fin (scoDim n), (wh j) ^ 2 ≤
      if scoBadCoord n s j = true then scoEta n ^ 2 + scoLambda n ^ 2 / 4
      else scoLambda n ^ 2 / 4 := fun j ↦ by
    have habs0 := abs_scoQuantV0_le hn
    have hv0_sq : (scoQuantV0 n) ^ 2 ≤ scoLambda n ^ 2 / 4 := by
      have hlam_pos := half_pos (scoLambda_pos hn)
      have habs_sq : |scoQuantV0 n| ^ 2 ≤ (scoLambda n / 2) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (scoQuantV0 n)]) habs0
      rw [sq_abs] at habs_sq
      linarith [show (scoLambda n / 2) ^ 2 = scoLambda n ^ 2 / 4 by ring]
    split_ifs with hbadj
    · rcases (hcoord j).2 hbadj with hv0 | hv1
      · rw [hv0]; linarith [sq_nonneg (scoEta n)]
      · rw [hv1, scoQuantV1_sq]; linarith [sq_nonneg (scoLambda n)]
    · rw [(hcoord j).1 (Bool.eq_false_iff.mpr hbadj)]; exact hv0_sq
  have hsum_le : ∑ j : Fin (scoDim n), (wh j) ^ 2 ≤
      (scoBadCount n s : ℝ) * scoEta n ^ 2 + (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) := by
    calc ∑ j : Fin (scoDim n), (wh j) ^ 2
        ≤ ∑ j : Fin (scoDim n),
            (if scoBadCoord n s j = true then scoEta n ^ 2 + scoLambda n ^ 2 / 4
              else scoLambda n ^ 2 / 4) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (scoBadCount n s : ℝ) * (scoEta n ^ 2 + scoLambda n ^ 2 / 4) +
            ((Finset.univ.filter fun j : Fin (scoDim n) ↦ ¬scoBadCoord n s j = true).card : ℝ) *
              (scoLambda n ^ 2 / 4) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ← scoBadCount_def]
      _ ≤ (scoBadCount n s : ℝ) * (scoEta n ^ 2 + scoLambda n ^ 2 / 4) +
            ((scoDim n : ℝ) - (scoBadCount n s : ℝ)) * (scoLambda n ^ 2 / 4) := by
          have hpart : (scoBadCount n s : ℝ) +
              ((Finset.univ.filter fun j : Fin (scoDim n) ↦ ¬scoBadCoord n s j = true).card : ℝ) =
              (scoDim n : ℝ) := by
            rw [scoBadCount_def]
            have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true)
            rw [Finset.card_univ, Fintype.card_fin] at hc
            exact_mod_cast hc
          have hsub_eq : ((Finset.univ.filter fun j : Fin (scoDim n) ↦
              ¬scoBadCoord n s j = true).card : ℝ) = (scoDim n : ℝ) - (scoBadCount n s : ℝ) := by
            linarith
          rw [hsub_eq]
      _ = (scoBadCount n s : ℝ) * scoEta n ^ 2 + (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) := by ring
  have hbad_le : (scoBadCount n s : ℝ) * scoEta n ^ 2 ≤ 2 / (5 * (n : ℝ)) := by
    calc (scoBadCount n s : ℝ) * scoEta n ^ 2 ≤ (scoT n : ℝ) * scoEta n ^ 2 :=
          mul_le_mul_of_nonneg_right (mem_scoGoodEvent_iff.mp hs).2 (sq_nonneg _)
      _ = 2 / (5 * (n : ℝ)) := by
          rw [scoT_def, scoEta_sq hn]; push_cast; field_simp [hn_pos.ne']
  have hgood_eq : (scoDim n : ℝ) * (scoLambda n ^ 2 / 4) = 1 / (4 * (n : ℝ) ^ 2) := by
    calc (scoDim n : ℝ) * (scoLambda n ^ 2 / 4)
        = (scoLambda n ^ 2 * (scoDim n : ℝ)) / 4 := by ring
      _ = ((n : ℝ) ^ 2)⁻¹ / 4 := by rw [scoLambda_sq_mul_scoDim hn]
      _ = 1 / (4 * (n : ℝ) ^ 2) := by ring
  linarith

/-- Uniform signed range bound (`\label{def:sigmaproof}`, eq. `(51)`) for any vector `wh` in the
support of the quantization law when `s ∈ scoGoodEvent n`:
`scoLoss n z wh ∈ [-1 / (4 * n ^ 2), 2 / (5 * n) + 1 / (4 * n ^ 2)]`. -/
theorem scoLoss_mem_Icc_of_quantSupport {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} (hs : s ∈ scoGoodEvent n)
    {wh : EuclideanSpace ℝ (Fin (scoDim n))}
    (hcoord : ∀ j : Fin (scoDim n),
      (scoBadCoord n s j = false → wh j = scoQuantV0 n) ∧
      (scoBadCoord n s j = true → wh j = scoQuantV0 n ∨ wh j = scoQuantV1 n))
    (z : Fin (scoDim n) → Bool) :
    scoLoss n z wh ∈
      Set.Icc (-1 / (4 * (n : ℝ) ^ 2)) (2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hwh_neg : ∀ j : Fin (scoDim n), wh j < 0 := fun j ↦ by
    by_cases hbadj : scoBadCoord n s j = true
    · rcases (hcoord j).2 hbadj with hv0 | hv1
      · rw [hv0]; exact scoQuantV0_neg hn
      · rw [hv1]; exact scoQuantV1_neg hn
    · rw [(hcoord j).1 (Bool.eq_false_iff.mpr hbadj)]; exact scoQuantV0_neg hn
  have hmax0 : max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ wh j) 0 = 0 :=
    max_eq_right (Finset.sup'_le _ _ fun j _ ↦ (hwh_neg j).le)
  have hnorm_sq := norm_sq_le_of_quant_coord hn hs hcoord
  rw [scoLoss_eq_of_pos hn, hmax0, add_zero]
  refine ⟨?_, ?_⟩
  · have hcoord_lo : ∀ j : Fin (scoDim n), -(scoLambda n ^ 2 / 4) ≤
        boolToZeroOne (z j) * (wh j) ^ 2 + scoLambda n * (wh j * boolToZeroOne (z j)) :=
      fun j ↦ by
        cases z j
        · simp only [boolToZeroOne_false, zero_mul, mul_zero, add_zero, Left.neg_nonpos_iff]
          positivity
        · simp only [boolToZeroOne_true, one_mul, mul_one]
          nlinarith [sq_nonneg (wh j + scoLambda n / 2)]
    have hsum_lo : ∑ j : Fin (scoDim n), -(scoLambda n ^ 2 / 4) ≤
        (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (wh j) ^ 2) +
          scoLambda n * (∑ j : Fin (scoDim n), wh j * boolToZeroOne (z j)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hcoord_lo j
    have hconst_eq : ∑ _j : Fin (scoDim n), -(scoLambda n ^ 2 / 4) = -1 / (4 * (n : ℝ) ^ 2) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      calc (scoDim n : ℝ) * -(scoLambda n ^ 2 / 4)
          = -(scoLambda n ^ 2 * (scoDim n : ℝ)) / 4 := by ring
        _ = -((n : ℝ) ^ 2)⁻¹ / 4 := by rw [scoLambda_sq_mul_scoDim hn]
        _ = -1 / (4 * (n : ℝ) ^ 2) := by ring
    linarith
  · have hquad_hi : ∑ j : Fin (scoDim n), boolToZeroOne (z j) * (wh j) ^ 2 ≤ ‖wh‖ ^ 2 := by
      calc ∑ j : Fin (scoDim n), boolToZeroOne (z j) * (wh j) ^ 2
          ≤ ∑ j : Fin (scoDim n), 1 * (wh j) ^ 2 := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_right (boolToZeroOne_mem_Icc (z j)).2 (sq_nonneg _)
        _ = ‖wh‖ ^ 2 := by simp [EuclideanSpace.real_norm_sq_eq]
    have hlin_nonpos : scoLambda n * (∑ j : Fin (scoDim n), wh j * boolToZeroOne (z j)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (scoLambda_pos hn).le
        (Finset.sum_nonpos fun j _ ↦
          mul_nonpos_of_nonpos_of_nonneg (hwh_neg j).le (boolToZeroOne_mem_Icc (z j)).1)
    linarith

/-- Uniform magnitude bound (`\label{def:sigmaproof}`, eq. `(51)`) for any vector `wh` in the
support of the quantization law when `s ∈ scoGoodEvent n`:
`|scoLoss n z wh| ≤ 2 / (5 * n) + 1 / (4 * n ^ 2)`. -/
theorem abs_scoLoss_le_of_quantSupport {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} (hs : s ∈ scoGoodEvent n)
    {wh : EuclideanSpace ℝ (Fin (scoDim n))}
    (hcoord : ∀ j : Fin (scoDim n),
      (scoBadCoord n s j = false → wh j = scoQuantV0 n) ∧
      (scoBadCoord n s j = true → wh j = scoQuantV0 n ∨ wh j = scoQuantV1 n))
    (z : Fin (scoDim n) → Bool) :
    |scoLoss n z wh| ≤ 2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmem := scoLoss_mem_Icc_of_quantSupport hn hs hcoord z
  rw [abs_le]
  refine ⟨?_, hmem.2⟩
  have hpos : 0 ≤ 2 / (5 * (n : ℝ)) := by positivity
  have hneg : -(2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)) ≤ -1 / (4 * (n : ℝ) ^ 2) := by
    linarith [show -1 / (4 * (n : ℝ) ^ 2) = -(1 / (4 * (n : ℝ) ^ 2)) by ring]
  exact hneg.trans hmem.1

private lemma two_mul_exp_neg_div_36_lt_one_of_pos {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.exp (-(scoT n : ℝ) / 36) < 1 ∨ n ≤ 3 := by
  by_cases hn4 : 4 ≤ n
  · left
    have hT : (32 : ℝ) ≤ (scoT n : ℝ) := by
      rw [scoT_def]; exact_mod_cast (show 32 ≤ 2 * n ^ 2 by nlinarith)
    have hexp : 2 < Real.exp ((scoT n : ℝ) / 36) := by
      have h32 : (32 : ℝ) / 36 ≤ (scoT n : ℝ) / 36 := by linarith
      have he := Real.exp_one_gt_d9
      have hpow : (2 : ℝ) ^ 9 < (Real.exp ((32 : ℝ) / 36)) ^ 9 := by
        rw [← Real.exp_nat_mul]
        have h9 : (9 : ℕ) * ((32 : ℝ) / 36) = 8 := by norm_num
        rw [h9]
        have h2e : (2 : ℝ) ^ 9 < (Real.exp 1) ^ 8 := by
          have h1 : (512 : ℝ) < (2.7182818283 : ℝ) ^ 8 := by norm_num
          have h2 : (2.7182818283 : ℝ) ^ 8 < (Real.exp 1) ^ 8 := by gcongr
          linarith [show (2 : ℝ) ^ 9 = 512 by norm_num]
        have h8 : (Real.exp 1) ^ 8 = Real.exp 8 := by
          rw [← Real.exp_nat_mul]; norm_num
        rwa [h8] at h2e
      have h2lt : (2 : ℝ) < Real.exp ((32 : ℝ) / 36) := by
        by_contra hle; push Not at hle
        have hle9 := pow_le_pow_left₀ (Real.exp_pos _).le hle 9
        linarith
      exact h2lt.trans_le (Real.exp_le_exp.mpr h32)
    rw [show -(scoT n : ℝ) / 36 = -((scoT n : ℝ) / 36) by ring, Real.exp_neg,
      ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    exact hexp
  · right; omega

private lemma exists_mem_scoGoodEvent {n : ℕ} (hn : 1 ≤ n) :
    ∃ s : Fin n → Fin (scoDim n) → Bool, s ∈ scoGoodEvent n := by
  by_cases hn4 : 4 ≤ n
  · by_contra hemp
    have hsub : (Set.univ : Set (Fin n → Fin (scoDim n) → Bool)) ⊆ (scoGoodEvent n)ᶜ :=
      fun s _ hs ↦ hemp ⟨s, hs⟩
    have h1 : scoTrainMeasure n (scoGoodEvent n)ᶜ = 1 :=
      le_antisymm prob_le_one (measure_univ (μ := scoTrainMeasure n) ▸ measure_mono hsub)
    have hle := scoTrainMeasure_compl_scoGoodEvent_le hn
    rw [h1, ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
    rcases two_mul_exp_neg_div_36_lt_one_of_pos hn with hlt | hle3
    · linarith
    · omega
  · have hle3 : n ≤ 3 := by omega
    have hcard : scoT n ≤ scoDim n := by
      rw [scoT_def, scoDim_def]
      have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
      nlinarith
    let s : Fin n → Fin (scoDim n) → Bool := fun _ j ↦ decide (scoT n ≤ j.1)
    refine ⟨s, mem_scoGoodEvent_iff.mpr ?_⟩
    have hfilt : (Finset.univ.filter fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true) =
        Finset.univ.filter fun j : Fin (scoDim n) ↦ j.1 < scoT n := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, scoBadCoord_eq_true_iff, s,
        decide_eq_false_iff_not, not_le]
      exact ⟨fun h ↦ h ⟨0, hn⟩, fun h _ ↦ h⟩
    have hcnt : scoBadCount n s = scoT n := by
      rw [scoBadCount_def, hfilt]
      have hmap : (Finset.univ.filter fun j : Fin (scoDim n) ↦ j.1 < scoT n).card =
          (Finset.range (scoT n)).card := by
        refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun a _ b _ hab ↦ Fin.ext hab)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact Finset.mem_range.mpr hj
        · rw [Finset.mem_range] at hk
          exact ⟨⟨k, hk.trans_le hcard⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hk]⟩, rfl⟩
      rw [hmap, Finset.card_range]
    rw [hcnt]
    exact ⟨by linarith, le_rfl⟩

/-- `scoQuantVec0 n ∈ scoHypothesisBall n` for `1 ≤ n`. -/
theorem scoQuantVec0_mem_ball {n : ℕ} (hn : 1 ≤ n) :
    scoQuantVec0 n ∈ scoHypothesisBall n := by
  rw [mem_scoHypothesisBall_iff]
  obtain ⟨s₀, hs₀⟩ := exists_mem_scoGoodEvent hn
  have hsq := norm_sq_le_of_quant_coord hn hs₀ (wh := scoQuantVec0 n)
    (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩)
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hle1 : 2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2) ≤ 1 := by
    have h1 : 2 / (5 * (n : ℝ)) ≤ 2 / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h2 : 1 / (4 * (n : ℝ) ^ 2) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by nlinarith)
    linarith
  nlinarith [norm_nonneg (scoQuantVec0 n)]

end QuantizationLossAndDistortion

section GeneralizationGapBounds

private lemma continuous_finset_sup'_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (H : s.Nonempty) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ s.sup' H fun i ↦ f i a := by
  classical
  induction H using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s has hs ih =>
    simp_rw [Finset.sup'_cons hs]
    exact (hf a (Finset.mem_cons_self a s)).max
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_scoLoss_uncurry (n : ℕ) :
    Measurable (Function.uncurry (scoLoss n)) := by
  refine measurable_from_prod_countable_right (f := Function.uncurry (scoLoss n)) fun z ↦ ?_
  change Measurable fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦ scoLoss n z w
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : (fun w : EuclideanSpace ℝ (Fin (scoDim 0)) ↦ scoLoss 0 z w) = fun _ ↦ 0 := by
      ext w; rw [scoLoss_def]; simp [scoDim_def]
    rw [h0]; exact measurable_const
  · refine Continuous.measurable ?_
    have hfn : (fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦ scoLoss n z w) =
        fun w ↦ (∑ j : Fin (scoDim n), boolToZeroOne (z j) * (w j) ^ 2) +
          scoLambda n * (∑ j : Fin (scoDim n), w j * boolToZeroOne (z j)) +
          max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 := by
      ext w; exact scoLoss_eq_of_pos hn z w
    rw [hfn]
    have hcoord : ∀ j : Fin (scoDim n),
        Continuous (fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦ w j) :=
      fun j ↦ PiLp.continuous_apply 2 (fun _ : Fin (scoDim n) ↦ ℝ) j
    have hsup : Continuous (fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦
        Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) :=
      continuous_finset_sup'_real _ _ fun j _ ↦ hcoord j
    fun_prop

private lemma measurable_genError_scoLoss (n : ℕ) :
    Measurable (Function.uncurry (genError (n := n) (scoDataMeasure n) (scoLoss n))) := by
  refine measurable_from_prod_countable_right
    (f := Function.uncurry (genError (n := n) (scoDataMeasure n) (scoLoss n))) fun s ↦ ?_
  change Measurable fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦
    genError (n := n) (scoDataMeasure n) (scoLoss n) s w
  have hfn : (fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦
      genError (n := n) (scoDataMeasure n) (scoLoss n) s w) =
      fun w ↦ (∑ z : Fin (scoDim n) → Bool,
        (scoDataMeasure n).real {z} • scoLoss n z w) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, scoLoss n (s i) w := by
    ext w; rw [genError_def, popRisk_def, integral_fintype Integrable.of_finite, empRisk_def]
  rw [hfn]
  have hloss_w : ∀ z : Fin (scoDim n) → Bool,
      Measurable (fun w : EuclideanSpace ℝ (Fin (scoDim n)) ↦ scoLoss n z w) := fun z ↦
    (measurable_scoLoss_uncurry n).comp (measurable_const.prodMk measurable_id)
  simp_rw [smul_eq_mul]
  exact (Finset.measurable_sum _ fun z _ ↦ (hloss_w z).const_mul _).sub
    ((Finset.measurable_sum _ fun i _ ↦ hloss_w (s i)).const_mul _)

private lemma measurable_scoGDAlg (n : ℕ) : Measurable (scoGDAlg n) := Measurable.of_discrete

private lemma scoProj_scoGDAlg_eq (n : ℕ) (s : Fin n → Fin (scoDim n) → Bool) :
    scoProj n (scoGDAlg n s) = scoGDAlg n s :=
  scoProj_eq_self_of_norm_le_one (mem_scoHypothesisBall_iff.mp (scoGDAlg_mem_ball n s))

private lemma scoProj_scoQuantVec0_eq {n : ℕ} (hn : 1 ≤ n) :
    scoProj n (scoQuantVec0 n) = scoQuantVec0 n :=
  scoProj_eq_self_of_norm_le_one (mem_scoHypothesisBall_iff.mp (scoQuantVec0_mem_ball hn))

private lemma scoProj_zero_eq (n : ℕ) :
    scoProj n (0 : EuclideanSpace ℝ (Fin (scoDim n))) = 0 :=
  scoProj_eq_self_of_norm_le_one (by simp)

private lemma integral_boolToZeroOne_eval {n : ℕ} (j : Fin (scoDim n)) :
    ∫ z : Fin (scoDim n) → Bool, boolToZeroOne (z j) ∂(scoDataMeasure n) = 1 / 2 := by
  have hmp := measurePreserving_eval (fun _ : Fin (scoDim n) ↦ uniformBoolMeasure) j
  have hmap : (scoDataMeasure n).map (Function.eval j) = uniformBoolMeasure := by
    rw [scoDataMeasure_def]; exact hmp.map_eq
  have heq : (∫ z : Fin (scoDim n) → Bool, boolToZeroOne (z j) ∂(scoDataMeasure n)) =
      ∫ b : Bool, boolToZeroOne b ∂uniformBoolMeasure := by
    rw [← hmap, integral_map (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable]
  rw [heq, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul, boolToZeroOne_true, mul_one, boolToZeroOne_false,
    mul_zero, add_zero, Measure.real, uniformBoolMeasure_singleton]
  norm_num

private lemma integral_finset_sum_finite {ι α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (s : Finset ι)
    (g : ι → α → ℝ) : ∫ a : α, ∑ i ∈ s, g i a ∂μ = ∑ i ∈ s, ∫ a : α, g i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    rw [integral_add Integrable.of_finite Integrable.of_finite, ih]

private lemma genError_scoLoss_eq_of_nonpos {n : ℕ} (hn : 1 ≤ n)
    (s : Fin n → Fin (scoDim n) → Bool)
    {w : EuclideanSpace ℝ (Fin (scoDim n))} (hw : ∀ j, w j ≤ 0) :
    genError (scoDataMeasure n) (scoLoss n) s w =
      ∑ j : Fin (scoDim n), (1 / 2 - empCoordMean n s j) * ((w j) ^ 2 + scoLambda n * w j) := by
  have hmax0 : max (Finset.univ.sup' ⟨⟨0, scoDim_pos hn⟩, Finset.mem_univ _⟩ fun j ↦ w j) 0 = 0 :=
    max_eq_right (Finset.sup'_le _ _ fun j _ ↦ hw j)
  have hpop : popRisk (scoDataMeasure n) (scoLoss n) w =
      (1 / 2 : ℝ) * ∑ j : Fin (scoDim n), ((w j) ^ 2 + scoLambda n * w j) := by
    rw [popRisk_def]
    have hloss : (fun z : Fin (scoDim n) → Bool ↦ scoLoss n z w) =
        fun z ↦ ∑ j : Fin (scoDim n), boolToZeroOne (z j) * ((w j) ^ 2 + scoLambda n * w j) := by
      ext z
      rw [scoLoss_eq_of_pos hn, hmax0, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hloss, integral_finset_sum_finite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const, integral_boolToZeroOne_eval j]
  have hemp : empRisk (scoLoss n) s w =
      ∑ j : Fin (scoDim n), empCoordMean n s j * ((w j) ^ 2 + scoLambda n * w j) := by
    rw [empRisk_scoLoss_eq hn, hmax0, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [genError_def, hpop, hemp, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma abs_genError_sub_scoQuantVec0_le_of_mem {n : ℕ} (hn : 1 ≤ n)
    {s : Fin n → Fin (scoDim n) → Bool} (hs : s ∈ scoGoodEvent n) :
    |genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s) -
      genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n)| ≤ 1 / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlo := (mem_scoGoodEvent_iff.mp hs).1
  have hhi := (mem_scoGoodEvent_iff.mp hs).2
  have hgd_apply := scoGDAlg_apply_of_badCount_mem_Icc hn hlo hhi
  have hη_pos : 0 < scoEta n := scoEta_pos hn
  have hη_lt : 2 * scoEta n < 1 := two_mul_scoEta_lt_one hn
  have hlam_pos : 0 < scoLambda n := scoLambda_pos hn
  have hgd_nonpos : ∀ j : Fin (scoDim n), (scoGDAlg n s) j ≤ 0 := fun j ↦ by
    rw [hgd_apply j]; split_ifs with hbadj
    · linarith
    · have hμ0 := empCoordMean_nonneg n s j; have hμ1 := empCoordMean_le_one n s j
      have hpow : (1 - 2 * scoEta n * empCoordMean n s j) ^ scoT n ≤ 1 :=
        pow_le_one₀ (by nlinarith) (by nlinarith)
      nlinarith
  have hq_nonpos : ∀ j : Fin (scoDim n), (scoQuantVec0 n) j ≤ 0 := fun _ ↦
    (scoQuantV0_neg hn).le
  rw [genError_scoLoss_eq_of_nonpos hn s hgd_nonpos,
    genError_scoLoss_eq_of_nonpos hn s hq_nonpos, ← Finset.sum_sub_distrib]
  let φ : ℝ → ℝ := fun x ↦ x ^ 2 + scoLambda n * x
  have hφ_lo : ∀ x : ℝ, -(scoLambda n ^ 2 / 4) ≤ φ x := fun x ↦ by
    dsimp only [φ]; nlinarith [sq_nonneg (x + scoLambda n / 2)]
  have hφ_hi_of_mem : ∀ x : ℝ, -(scoLambda n / 2) ≤ x → x ≤ 0 → φ x ≤ 0 := fun x hx0 hx1 ↦ by
    dsimp only [φ]; nlinarith
  have hφ_v0_lo : -(scoLambda n ^ 2 / 4) ≤ φ (scoQuantV0 n) := hφ_lo _
  have hφ_v0_hi : φ (scoQuantV0 n) ≤ 0 :=
    hφ_hi_of_mem _ (neg_half_lambda_lt_scoQuantV0 hn).le (scoQuantV0_neg hn).le
  have hterm : ∀ j : Fin (scoDim n),
      |(1 / 2 - empCoordMean n s j) * (φ ((scoGDAlg n s) j) - φ (scoQuantVec0 n j))| ≤
        if scoBadCoord n s j = true then
          (1 / 2) * scoEta n ^ 2 + (1 / 2) * (scoLambda n ^ 2 / 4)
        else
          (1 / 2) * (scoLambda n ^ 2 / 4) := fun j ↦ by
    have hmean_abs : |1 / 2 - empCoordMean n s j| ≤ 1 / 2 := by
      rw [abs_le]
      exact ⟨by linarith [empCoordMean_le_one n s j], by linarith [empCoordMean_nonneg n s j]⟩
    rw [abs_mul, scoQuantVec0_apply]; split_ifs with hbadj
    · have hwj : (scoGDAlg n s) j = -scoEta n := by simp [hgd_apply j, hbadj]
      have hφ_wj_lo : -(scoLambda n ^ 2 / 4) ≤ φ ((scoGDAlg n s) j) := hφ_lo _
      have hφ_wj_hi : φ ((scoGDAlg n s) j) ≤ scoEta n ^ 2 := by
        dsimp only [φ]; rw [hwj]; nlinarith
      have hdiff_abs : |φ ((scoGDAlg n s) j) - φ (scoQuantV0 n)| ≤
          scoEta n ^ 2 + scoLambda n ^ 2 / 4 := by
        rw [abs_le]; constructor <;> linarith [sq_nonneg (scoEta n)]
      calc |1 / 2 - empCoordMean n s j| * |φ ((scoGDAlg n s) j) - φ (scoQuantV0 n)|
          ≤ (1 / 2) * (scoEta n ^ 2 + scoLambda n ^ 2 / 4) :=
            mul_le_mul hmean_abs hdiff_abs (abs_nonneg _) (by norm_num)
        _ = (1 / 2) * scoEta n ^ 2 + (1 / 2) * (scoLambda n ^ 2 / 4) := by ring
    · have hwj_eq : (scoGDAlg n s) j =
          scoLambda n / 2 * (-1 + (1 - 2 * scoEta n * empCoordMean n s j) ^ scoT n) := by
        simp [hgd_apply j, hbadj]
      have hμ0 := empCoordMean_nonneg n s j; have hμ1 := empCoordMean_le_one n s j
      have hpow0 : 0 ≤ (1 - 2 * scoEta n * empCoordMean n s j) ^ scoT n :=
        pow_nonneg (by nlinarith) _
      have hwj_lo : -(scoLambda n / 2) ≤ (scoGDAlg n s) j := by rw [hwj_eq]; nlinarith
      have hφ_wj_lo : -(scoLambda n ^ 2 / 4) ≤ φ ((scoGDAlg n s) j) := hφ_lo _
      have hφ_wj_hi : φ ((scoGDAlg n s) j) ≤ 0 := hφ_hi_of_mem _ hwj_lo (hgd_nonpos j)
      have hdiff_abs : |φ ((scoGDAlg n s) j) - φ (scoQuantV0 n)| ≤ scoLambda n ^ 2 / 4 := by
        rw [abs_le]; constructor <;> linarith
      exact mul_le_mul hmean_abs hdiff_abs (abs_nonneg _) (by norm_num)
  have hsum_abs :
      |∑ j : Fin (scoDim n),
          ((1 / 2 - empCoordMean n s j) * ((scoGDAlg n s j) ^ 2 + scoLambda n * scoGDAlg n s j) -
            (1 / 2 - empCoordMean n s j) *
              ((scoQuantVec0 n j) ^ 2 + scoLambda n * scoQuantVec0 n j))| ≤
        (scoBadCount n s : ℝ) * ((1 / 2) * scoEta n ^ 2) +
          (scoDim n : ℝ) * ((1 / 2) * (scoLambda n ^ 2 / 4)) := by
    calc |∑ j : Fin (scoDim n),
            ((1 / 2 - empCoordMean n s j) * ((scoGDAlg n s j) ^ 2 + scoLambda n * scoGDAlg n s j) -
              (1 / 2 - empCoordMean n s j) *
                ((scoQuantVec0 n j) ^ 2 + scoLambda n * scoQuantVec0 n j))|
        ≤ ∑ j : Fin (scoDim n),
            |(1 / 2 - empCoordMean n s j) * (φ ((scoGDAlg n s) j) - φ (scoQuantVec0 n j))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [φ]; ring_nf
      _ ≤ ∑ j : Fin (scoDim n),
            (if scoBadCoord n s j = true then
              (1 / 2) * scoEta n ^ 2 + (1 / 2) * (scoLambda n ^ 2 / 4)
            else
              (1 / 2) * (scoLambda n ^ 2 / 4)) := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = (scoBadCount n s : ℝ) * ((1 / 2) * scoEta n ^ 2 + (1 / 2) * (scoLambda n ^ 2 / 4)) +
            ((Finset.univ.filter fun j : Fin (scoDim n) ↦ ¬scoBadCoord n s j = true).card : ℝ) *
              ((1 / 2) * (scoLambda n ^ 2 / 4)) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
            ← scoBadCount_def]
      _ = (scoBadCount n s : ℝ) * ((1 / 2) * scoEta n ^ 2) +
            (scoDim n : ℝ) * ((1 / 2) * (scoLambda n ^ 2 / 4)) := by
          have hpart : (scoBadCount n s : ℝ) +
              ((Finset.univ.filter fun j : Fin (scoDim n) ↦ ¬scoBadCoord n s j = true).card : ℝ) =
              (scoDim n : ℝ) := by
            rw [scoBadCount_def]
            have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
              (p := fun j : Fin (scoDim n) ↦ scoBadCoord n s j = true)
            rw [Finset.card_univ, Fintype.card_fin] at hc; exact_mod_cast hc
          linear_combination ((1 / 2) * (scoLambda n ^ 2 / 4)) * hpart
  have hbad_le : (scoBadCount n s : ℝ) * ((1 / 2) * scoEta n ^ 2) ≤ 1 / (5 * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_right hhi (by positivity)).trans_eq
      (by rw [scoT_def, scoEta_sq hn]; push_cast; field_simp [hn_pos.ne'])
  have hgood_le : (scoDim n : ℝ) * ((1 / 2) * (scoLambda n ^ 2 / 4)) ≤ 1 / (8 * (n : ℝ)) := by
    have heq : (scoDim n : ℝ) * ((1 / 2) * (scoLambda n ^ 2 / 4)) = 1 / (8 * (n : ℝ) ^ 2) := by
      calc (scoDim n : ℝ) * ((1 / 2) * (scoLambda n ^ 2 / 4))
          = (scoLambda n ^ 2 * (scoDim n : ℝ)) / 8 := by ring
        _ = ((n : ℝ) ^ 2)⁻¹ / 8 := by rw [scoLambda_sq_mul_scoDim hn]
        _ = 1 / (8 * (n : ℝ) ^ 2) := by ring
    rw [heq]; have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  have h13 : 1 / (5 * (n : ℝ)) + 1 / (8 * (n : ℝ)) ≤ 1 / (2 * (n : ℝ)) := by
    field_simp [hn_pos.ne']; linarith
  linarith

private lemma mgf_genError_scoQuantVec0_le {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} :
    mgf (fun s ↦ genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
      (scoTrainMeasure n) lam ≤ Real.exp (lam ^ 2 * (1 / (4 * (n : ℝ) ^ 3)) / 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  obtain ⟨s₀, hs₀⟩ := exists_mem_scoGoodEvent hn
  let a : ℝ := -1 / (4 * (n : ℝ) ^ 2)
  let b : ℝ := 2 / (5 * (n : ℝ)) + 1 / (4 * (n : ℝ) ^ 2)
  have hb_mem : ∀ᵐ z ∂(scoDataMeasure n), scoLoss n z (scoQuantVec0 n) ∈ Set.Icc a b :=
    ae_of_all _ fun z ↦
      scoLoss_mem_Icc_of_quantSupport hn hs₀ (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩) z
  have hsubg : HasSubgaussianMGF
      (fun s ↦ genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
      ((‖b - a‖₊ / 2) ^ 2 / n) (scoTrainMeasure n) := by
    rw [scoTrainMeasure_def]
    exact genError_hasSubgaussianMGF_of_mem_Icc hn
      ((measurable_scoLoss_uncurry n).comp (measurable_id.prodMk measurable_const)).aemeasurable
      hb_mem
  have hba_nn : 0 ≤ b - a := by dsimp only [a, b]; ring_nf; positivity
  have hba_le : b - a ≤ 1 / (n : ℝ) := by
    dsimp only [a, b]; field_simp [hn_pos.ne']; nlinarith
  have hc_le : (((‖b - a‖₊ / 2) ^ 2 / n : ℝ≥0) : ℝ) ≤ 1 / (4 * (n : ℝ) ^ 3) := by
    push_cast; rw [Real.norm_of_nonneg hba_nn]
    have hsq : ((b - a) / 2) ^ 2 ≤ ((1 / (n : ℝ)) / 2) ^ 2 := by gcongr
    exact (div_le_div_of_nonneg_right hsq hn_pos.le).trans_eq (by field_simp [hn_pos.ne']; ring)
  exact (hsubg.mgf_le lam).trans (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg lam]))

private lemma exp_neg_scoT_div_36_le_three_div {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (-(scoT n : ℝ) / 36) ≤ 3 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hT_eq : -(scoT n : ℝ) / 36 = -((n : ℝ) ^ 2 / 18) := by rw [scoT_def]; push_cast; ring
  rw [hT_eq, Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos _) hn_pos]
  nlinarith [Real.add_one_le_exp ((n : ℝ) ^ 2 / 18), sq_nonneg ((n : ℝ) - 3)]

private lemma five_le_of_two_mul_exp_le_half {n : ℕ} {δ : ℝ} (hδ1 : δ < 1)
    (hn_large : 2 * Real.exp (-(scoT n : ℝ) / 36) ≤ δ / 2) : 5 ≤ n := by
  by_contra hlt; push Not at hlt
  by_cases h0 : n = 0
  · subst h0; simp [scoT_def] at hn_large; linarith
  · have hT32 : (scoT n : ℝ) ≤ 32 := by rw [scoT_def]; push_cast; interval_cases n <;> norm_num
    have hexp_lt3 : Real.exp ((scoT n : ℝ) / 36) < 3 :=
      (Real.exp_le_exp.mpr (by linarith)).trans_lt Real.exp_one_lt_three
    have hge_half : 1 / 2 ≤ 2 * Real.exp (-(scoT n : ℝ) / 36) := by
      rw [show -(scoT n : ℝ) / 36 = -((scoT n : ℝ) / 36) by ring, Real.exp_neg,
        ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
      linarith
    linarith

/-- **Explicit $\mathcal{O}(1/n)$ in-expectation generalization bound for the SCO counter-example**
(`\label{in-expectation-bound-generalization-error-counter-example}`, eq. `(38)`, Appendix E.9.1):
for all `1 ≤ n`,
$$\mathbb{E}_{S \sim \mu_n^{\otimes n}}[\mathrm{gen}(S, \mathbf{W}^{\{T_n\}})]
\le \frac{26}{n}.$$ -/
theorem in_expectation_genError_scoGDAlg_le {n : ℕ} (hn : 1 ≤ n) :
    ∫ s, genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s)
      ∂(scoTrainMeasure n) ≤ 26 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  let S := Fin n → Fin (scoDim n) → Bool
  let W := EuclideanSpace ℝ (Fin (scoDim n))
  let f : S → W → ℝ := fun s w ↦ genError (scoDataMeasure n) (scoLoss n) s (scoProj n w)
  have hf_meas : Measurable (Function.uncurry f) :=
    (measurable_genError_scoLoss n).comp
      (measurable_fst.prodMk ((measurable_scoProj n).comp measurable_snd))
  let P : Measure (S × W) := (scoTrainMeasure n).map (fun s ↦ (s, scoGDAlg n s))
  have hP_map : Measurable (fun s : S ↦ (s, scoGDAlg n s)) :=
    measurable_id.prodMk (measurable_scoGDAlg n)
  have : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff hP_map.aemeasurable).2 inferInstance
  have hP_fst : P.fst = scoTrainMeasure n := by
    ext A hA; rw [Measure.fst_apply hA, Measure.map_apply hP_map (measurable_fst hA)]; rfl
  let p : Kernel S W := scoExpQuantKernel n 1
  have : IsMarkovKernel p := scoExpQuantKernel_isMarkovKernel n zero_le_one le_rfl
  let q₀ : Measure W :=
    (2⁻¹ : ℝ≥0) • Measure.dirac (scoQuantVec0 n) + (2⁻¹ : ℝ≥0) • Measure.dirac 0
  have : IsProbabilityMeasure q₀ := ⟨by simp [q₀, ENNReal.inv_two_add_inv_two]⟩
  let q : Kernel S W := Kernel.const S q₀
  let lam : ℝ := (n : ℝ) ^ 2
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let ε : ℝ := 1 / (2 * (n : ℝ)) + 24 / (n : ℝ)
  have hgen_bd : ∀ s w, |f s w| ≤ 4 := fun s w ↦ by
    linarith [abs_genError_scoLoss_le hn s (scoProj_mem_ball n w),
      div_le_self (by norm_num : (0 : ℝ) ≤ 2) hn_ge]
  have hp_mem : p ∈ tailDistortionSet P f f ε := by
    let μ : Measure ((S × W) × W) := P ⊗ₘ (p.comap Prod.fst measurable_fst)
    have hdiff_int : Integrable
        (Function.uncurry fun (z : S × W) (wh : W) ↦ f z.1 z.2 - f z.1 wh) μ :=
      Integrable.of_bound
        (((hf_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).sub
          (hf_meas.comp (measurable_fst.fst.prodMk measurable_snd))).aestronglyMeasurable) 8
        (ae_of_all _ fun z ↦ by
          dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]
          have h1 := hgen_bd z.1.1 z.1.2; have h2 := hgen_bd z.1.1 z.2
          rw [abs_le] at h1 h2 ⊢; constructor <;> linarith)
    refine mem_tailDistortionSet_iff.mpr ⟨inferInstance, hdiff_int, ?_, ?_, ?_⟩
    · exact Integrable.of_bound hf_meas.aestronglyMeasurable 4
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hgen_bd z.1 z.2)
    · exact Integrable.of_bound hf_meas.aestronglyMeasurable 4
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hgen_bd z.1 z.2)
    · change ∫ z : (S × W) × W,
        Function.uncurry (fun (z : S × W) (wh : W) ↦ f z.1 z.2 - f z.1 wh) z ∂μ ≤ ε
      rw [Measure.integral_compProd hdiff_int]
      have hinner_int : Integrable (fun z : S × W ↦ ∫ wh : W, (f z.1 z.2 - f z.1 wh) ∂(p z.1)) P :=
        hdiff_int.integral_compProd
      change ∫ z : S × W, (∫ wh : W, (f z.1 z.2 - f z.1 wh) ∂(p z.1)) ∂P ≤ ε
      rw [integral_map hP_map.aemeasurable hinner_int.aestronglyMeasurable]
      let g_s : S → ℝ := fun s ↦ ∫ wh : W, (f s (scoGDAlg n s) - f s wh) ∂(p s)
      have hg_s_int : Integrable g_s (scoTrainMeasure n) :=
        (integrable_map_measure hinner_int.aestronglyMeasurable hP_map.aemeasurable).mp hinner_int
      rw [← integral_add_compl (measurableSet_scoGoodEvent n) hg_s_int]
      have hgood_part : ∫ s in scoGoodEvent n, g_s s ∂(scoTrainMeasure n) ≤ 1 / (2 * (n : ℝ)) := by
        have hpt : ∀ s ∈ scoGoodEvent n, g_s s ≤ 1 / (2 * (n : ℝ)) := fun s hs ↦ by
          dsimp only [g_s, p, f]
          rw [scoExpQuantKernel_one_of_mem n hs, integral_dirac _ (scoQuantVec0 n),
            scoProj_scoGDAlg_eq, scoProj_scoQuantVec0_eq hn]
          exact (le_abs_self _).trans (abs_genError_sub_scoQuantVec0_le_of_mem hn hs)
        calc ∫ s in scoGoodEvent n, g_s s ∂(scoTrainMeasure n)
            ≤ ∫ _s in scoGoodEvent n, (1 / (2 * (n : ℝ))) ∂(scoTrainMeasure n) :=
              setIntegral_mono_on hg_s_int.integrableOn (integrableOn_const (by simp))
                (measurableSet_scoGoodEvent n) hpt
          _ = (scoTrainMeasure n).real (scoGoodEvent n) * (1 / (2 * (n : ℝ))) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ 1 * (1 / (2 * (n : ℝ))) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              rw [Measure.real_def, ← ENNReal.toReal_one]
              exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
          _ = 1 / (2 * (n : ℝ)) := one_mul _
      have hbad_part : ∫ s in (scoGoodEvent n)ᶜ, g_s s ∂(scoTrainMeasure n) ≤ 24 / (n : ℝ) := by
        have hpt : ∀ s ∈ (scoGoodEvent n)ᶜ, g_s s ≤ 4 := fun s hs ↦ by
          dsimp only [g_s, p, f]
          rw [scoExpQuantKernel_of_notMem n 1 hs, integral_dirac _ (0 : W), scoProj_zero_eq]
          have hf0 : genError (scoDataMeasure n) (scoLoss n) s 0 = 0 := by
            rw [genError_def, popRisk_def, empRisk_def]; simp [scoLoss_zero]
          have hball := abs_genError_scoLoss_le hn s (scoProj_mem_ball n (scoGDAlg n s))
          rw [abs_le] at hball
          linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hn_ge]
        calc ∫ s in (scoGoodEvent n)ᶜ, g_s s ∂(scoTrainMeasure n)
            ≤ ∫ _s in (scoGoodEvent n)ᶜ, (4 : ℝ) ∂(scoTrainMeasure n) :=
              setIntegral_mono_on hg_s_int.integrableOn (integrableOn_const (by simp))
                (measurableSet_scoGoodEvent n).compl hpt
          _ = (scoTrainMeasure n).real (scoGoodEvent n)ᶜ * 4 := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ (2 * Real.exp (-(scoT n : ℝ) / 36)) * 4 := by
              refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
              rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
                0 ≤ 2 * Real.exp (-(scoT n : ℝ) / 36))]
              exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
                (scoTrainMeasure_compl_scoGoodEvent_le hn)
          _ ≤ (2 * (3 / (n : ℝ))) * 4 := by gcongr; exact exp_neg_scoT_div_36_le_three_div hn
          _ = 24 / (n : ℝ) := by ring
      dsimp only [ε]; linarith
  have hkl_pt : ∀ s : S, klDiv (p s) (q s) = ENNReal.ofReal (Real.log 2) := fun s ↦ by
    by_cases hs : s ∈ scoGoodEvent n
    · dsimp only [p, q, q₀]; rw [scoExpQuantKernel_one_of_mem n hs, Kernel.const_apply]
      exact klDiv_dirac_midpoint_of_ne (scoQuantVec0_ne_zero hn)
    · dsimp only [p, q, q₀]; rw [scoExpQuantKernel_of_notMem n 1 hs, Kernel.const_apply, add_comm]
      exact klDiv_dirac_midpoint_of_ne (scoQuantVec0_ne_zero hn).symm
  have hdiv1 : ∫⁻ s : S, renyiDiv 1 (p s) (q s) ∂P.fst = ENNReal.ofReal (Real.log 2) := by
    simp_rw [renyiDiv_one, hkl_pt]; rw [lintegral_const, measure_univ, mul_one]
  have hexp_int : Integrable (fun z : S × W ↦ Real.exp (lam * f z.1 z.2)) (P.fst ⊗ₘ q) :=
    Integrable.of_bound ((hf_meas.const_mul lam).exp.aestronglyMeasurable) (Real.exp (lam * 4))
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (hgen_bd z.1 z.2)) hlam_pos.le))
  have hexp_moment : ∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q) ≤
      ENNReal.ofReal (Real.exp ((n : ℝ) / 8)) := by
    have hofReal : (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) =
        ENNReal.ofReal (∫ z : S × W, Real.exp (lam * f z.1 z.2) ∂(P.fst ⊗ₘ q)) := by
      have heq : (fun z : S × W ↦ EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal)) =
          fun z : S × W ↦ ENNReal.ofReal (Real.exp (lam * f z.1 z.2)) := by
        ext z; rw [EReal.exp_coe]
      rw [heq, ← ofReal_integral_eq_lintegral_ofReal hexp_int
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
    rw [hofReal]; refine ENNReal.ofReal_le_ofReal ?_
    have hprod : P.fst ⊗ₘ q = (scoTrainMeasure n).prod q₀ := by
      rw [hP_fst]; exact Measure.compProd_const
    rw [hprod] at hexp_int ⊢; rw [integral_prod_symm _ hexp_int]
    let M : W → ℝ := fun wh ↦ ∫ s : S, Real.exp (lam * f s wh) ∂(scoTrainMeasure n)
    change ∫ wh : W, M wh ∂q₀ ≤ Real.exp ((n : ℝ) / 8); dsimp only [q₀]
    have hM_meas : Measurable M := by
      have hfn : M = fun wh : W ↦ ∑ s : S,
          (scoTrainMeasure n).real {s} • Real.exp (lam * f s wh) := by
        ext wh; dsimp only [M]; exact integral_fintype Integrable.of_finite
      rw [hfn]
      exact Finset.measurable_sum _ fun s _ ↦
        (((hf_meas.comp (measurable_const.prodMk measurable_id)).const_mul lam).exp).const_smul
          ((scoTrainMeasure n).real {s})
    have hmgf_int : Integrable M
        ((2⁻¹ : ℝ≥0) • Measure.dirac (scoQuantVec0 n) + (2⁻¹ : ℝ≥0) • Measure.dirac 0) :=
      Integrable.of_bound hM_meas.aestronglyMeasurable (Real.exp (lam * 4))
        (ae_of_all _ fun wh ↦ by
          dsimp only [M]; rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
          calc ∫ s : S, Real.exp (lam * f s wh) ∂(scoTrainMeasure n)
              ≤ ∫ _s : S, Real.exp (lam * 4) ∂(scoTrainMeasure n) :=
                integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                  (integrable_const _) (ae_of_all _ fun s ↦
                    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                      ((le_abs_self _).trans (hgen_bd s wh)) hlam_pos.le))
            _ = Real.exp (lam * 4) := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul])
    rw [integral_add_measure (hmgf_int.left_of_add_measure) (hmgf_int.right_of_add_measure)]
    change ∫ wh : W, M wh ∂(((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac (scoQuantVec0 n)) +
      ∫ wh : W, M wh ∂(((2⁻¹ : ℝ≥0) : ℝ≥0∞) • Measure.dirac 0) ≤ Real.exp ((n : ℝ) / 8)
    rw [integral_smul_measure, integral_smul_measure, integral_dirac _ (scoQuantVec0 n),
      integral_dirac _ (0 : W)]
    simp only [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat, smul_eq_mul]
    have h0_eq : M 0 = 1 := by
      dsimp only [M, f]
      have hf0 : (fun s : S ↦ Real.exp (lam * genError (scoDataMeasure n) (scoLoss n) s
          (scoProj n 0))) = fun _ ↦ 1 := by
        ext s; rw [scoProj_zero_eq, genError_def, popRisk_def, empRisk_def]; simp [scoLoss_zero]
      rw [hf0, integral_const, probReal_univ, one_smul]
    have hv0_le : M (scoQuantVec0 n) ≤ Real.exp ((n : ℝ) / 8) := by
      have hM_eq : M (scoQuantVec0 n) =
          mgf (fun s ↦ genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
            (scoTrainMeasure n) lam := by
        dsimp only [M, f]; simp_rw [scoProj_scoQuantVec0_eq hn]; rfl
      rw [hM_eq]
      refine (mgf_genError_scoQuantVec0_le hn (lam := lam)).trans (Real.exp_le_exp.mpr ?_)
      have heq : lam ^ 2 * (1 / (4 * (n : ℝ) ^ 3)) / 2 = (n : ℝ) / 8 := by
        dsimp only [lam]; field_simp [hn_pos.ne']; ring
      linarith
    linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ (n : ℝ) / 8)]
  have hmain := expectation_le_of_kl P hf_meas hf_meas ε
  have hinst :
      (⨅ (p' : Kernel S W) (_ : p' ∈ tailDistortionSet P f f ε)
        (q' : Kernel S W) (_ : IsMarkovKernel q') (lam' : ℝ) (_ : 0 < lam'),
        ((lam'⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p' q' (fun s wh ↦ lam' * f s wh)) ≤
      ((1 / (n : ℝ) + 1 / (8 * (n : ℝ)) : ℝ) : EReal) := by
    refine iInf_le_of_le p (iInf_le_of_le hp_mem (iInf_le_of_le q
      (iInf_le_of_le inferInstance (iInf_le_of_le lam (iInf_le_of_le hlam_pos ?_)))))
    rw [frakTEReal_of_ne_top _ (by rw [hdiv1]; exact ENNReal.ofReal_ne_top), hdiv1]
    have hlog_le : ENNReal.log (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal)
        ∂(P.fst ⊗ₘ q)) ≤ (((n : ℝ) / 8 : ℝ) : EReal) := by
      refine (ENNReal.log_monotone hexp_moment).trans ?_
      rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
    have hsum_le : ((ENNReal.ofReal (Real.log 2) : EReal) +
        ENNReal.log (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q))) ≤
        ((Real.log 2 + (n : ℝ) / 8 : ℝ) : EReal) := by
      calc ((ENNReal.ofReal (Real.log 2) : EReal) +
            ENNReal.log (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)))
          ≤ (ENNReal.ofReal (Real.log 2) : EReal) + (((n : ℝ) / 8 : ℝ) : EReal) := by gcongr
        _ = ((Real.log 2 + (n : ℝ) / 8 : ℝ) : EReal) := by
            rw [EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)),
              ← EReal.coe_add]
    calc ((lam⁻¹ : ℝ) : EReal) *
          ((ENNReal.ofReal (Real.log 2) : EReal) +
            ENNReal.log (∫⁻ z : S × W, EReal.exp ((lam * f z.1 z.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)))
        ≤ ((lam⁻¹ : ℝ) : EReal) * ((Real.log 2 + (n : ℝ) / 8 : ℝ) : EReal) :=
          mul_le_mul_of_nonneg_left hsum_le (EReal.coe_nonneg.2 (inv_nonneg.2 hlam_pos.le))
      _ = ((lam⁻¹ * (Real.log 2 + (n : ℝ) / 8) : ℝ) : EReal) := by rw [← EReal.coe_mul]
      _ ≤ ((1 / (n : ℝ) + 1 / (8 * (n : ℝ)) : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff]
          have hlog2 : Real.log 2 ≤ 1 :=
            (Real.log_le_log (by norm_num)
              (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])).trans_eq
              (Real.log_exp 1)
          have hinv_le : lam⁻¹ ≤ (n : ℝ)⁻¹ := by dsimp only [lam]; gcongr; nlinarith
          have hterm1 : lam⁻¹ * Real.log 2 ≤ 1 / (n : ℝ) :=
            (mul_le_mul hinv_le hlog2 (Real.log_nonneg (by norm_num))
              (inv_nonneg.2 hn_pos.le)).trans_eq (by ring)
          have hterm2 : lam⁻¹ * ((n : ℝ) / 8) = 1 / (8 * (n : ℝ)) := by
            dsimp only [lam]; field_simp [hn_pos.ne']
          linarith
  have hcombined : ((∫ z : S × W, f z.1 z.2 ∂P : ℝ) : EReal) ≤
      ((1 / (n : ℝ) + 1 / (8 * (n : ℝ)) + ε : ℝ) : EReal) := by
    have h1 : (⨅ (p' : Kernel S W) (_ : p' ∈ tailDistortionSet P f f ε)
        (q' : Kernel S W) (_ : IsMarkovKernel q') (lam' : ℝ) (_ : 0 < lam'),
        ((lam'⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p' q' (fun s wh ↦ lam' * f s wh)) +
        (ε : EReal) ≤
        ((1 / (n : ℝ) + 1 / (8 * (n : ℝ)) : ℝ) : EReal) + (ε : EReal) := by gcongr
    have h2 := hmain.trans h1; rwa [← EReal.coe_add] at h2
  rw [EReal.coe_le_coe_iff] at hcombined
  have hP_int : (∫ z : S × W, f z.1 z.2 ∂P) =
      ∫ s : S, genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s) ∂(scoTrainMeasure n) := by
    change ∫ z : S × W, Function.uncurry f z ∂((scoTrainMeasure n).map fun s ↦ (s, scoGDAlg n s)) =
      ∫ s : S, genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s) ∂(scoTrainMeasure n)
    rw [integral_map hP_map.aemeasurable hf_meas.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
    dsimp only [Function.uncurry, f]; rw [scoProj_scoGDAlg_eq]
  rw [hP_int] at hcombined
  have hfin : 1 / (n : ℝ) + 1 / (8 * (n : ℝ)) + ε ≤ 26 / (n : ℝ) := by
    dsimp only [ε]; field_simp [hn_pos.ne']; linarith
  linarith

/-- **Explicit $\mathcal{O}(1/n)$ high-probability tail generalization bound for the SCO
counter-example** (`\label{tail-bound-generalization-error-counter-example}`, eq. `(39)`,
Appendix E.9.2): for all $\delta \in (0, 1)$ and all sufficiently large $n$ satisfying
$2 e^{-T_n / 36} \le \delta / 2$,
$$\mathbb{P}_{S \sim \mu_n^{\otimes n}}\!\left(\mathrm{gen}(S, \mathbf{W}^{\{T_n\}}) >
\frac{55(1 + \log(2/\delta))}{n}\right) \le \delta.$$ -/
theorem prob_genError_scoGDAlg_gt_le {n : ℕ} {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1) (hn_large : 2 * Real.exp (-(scoT n : ℝ) / 36) ≤ δ / 2) :
    scoTrainMeasure n
      {s | 55 * (1 + Real.log (2 / δ)) / (n : ℝ) <
        genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s)} ≤ ENNReal.ofReal δ := by
  have hn5 : 5 ≤ n := five_le_of_two_mul_exp_le_half hδ1 hn_large
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ge : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hn5_real : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn5
  let S := Fin n → Fin (scoDim n) → Bool
  let W := EuclideanSpace ℝ (Fin (scoDim n))
  let B : Set S := {s | 55 * (1 + Real.log (2 / δ)) / (n : ℝ) <
    genError (scoDataMeasure n) (scoLoss n) s (scoGDAlg n s)}
  have hsub : B ⊆ (scoGoodEvent n)ᶜ ∪ (B ∩ scoGoodEvent n) := fun s hs ↦ by
    by_cases hgood : s ∈ scoGoodEvent n
    · exact Or.inr ⟨hs, hgood⟩
    · exact Or.inl hgood
  have hcompl_le : scoTrainMeasure n (scoGoodEvent n)ᶜ ≤ ENNReal.ofReal (δ / 2) :=
    (scoTrainMeasure_compl_scoGoodEvent_le hn).trans (ENNReal.ofReal_le_ofReal hn_large)
  have hgood_tail : scoTrainMeasure n (B ∩ scoGoodEvent n) ≤ ENNReal.ofReal (δ / 2) := by
    let f : S → W → ℝ := fun s w ↦ genError (scoDataMeasure n) (scoLoss n) s (scoProj n w)
    have hf_meas : Measurable (Function.uncurry f) :=
      (measurable_genError_scoLoss n).comp
        (measurable_fst.prodMk ((measurable_scoProj n).comp measurable_snd))
    let Δ : S → W → ℝ := fun s _ ↦
      @ite _ (s ∈ scoGoodEvent n) (Classical.propDecidable _)
        (55 * (1 + Real.log (2 / δ)) / (n : ℝ)) (4 + 2 / (n : ℝ))
    have hΔ_meas : Measurable (Function.uncurry Δ) := by
      have hfn : Function.uncurry Δ = fun z : S × W ↦
          @ite _ (z.1 ∈ scoGoodEvent n) (Classical.propDecidable _)
            (55 * (1 + Real.log (2 / δ)) / (n : ℝ)) (4 + 2 / (n : ℝ)) := rfl
      rw [hfn]
      exact Measurable.ite ((measurableSet_scoGoodEvent n).preimage measurable_fst)
        measurable_const measurable_const
    let P : Measure (S × W) := (scoTrainMeasure n).map (fun s ↦ (s, scoGDAlg n s))
    have hP_map : Measurable (fun s : S ↦ (s, scoGDAlg n s)) :=
      measurable_id.prodMk (measurable_scoGDAlg n)
    have : IsProbabilityMeasure P :=
      (Measure.isProbabilityMeasure_map_iff hP_map.aemeasurable).2 inferInstance
    have hP_fst : P.fst = scoTrainMeasure n := by
      ext A hA; rw [Measure.fst_apply hA, Measure.map_apply hP_map (measurable_fst hA)]; rfl
    have hevent_eq : (scoTrainMeasure n) (B ∩ scoGoodEvent n) =
        P {z : S × W | Δ z.1 z.2 < f z.1 z.2} := by
      change (scoTrainMeasure n) (B ∩ scoGoodEvent n) =
        ((scoTrainMeasure n).map fun s ↦ (s, scoGDAlg n s))
          {z : S × W | Function.uncurry Δ z < Function.uncurry f z}
      rw [Measure.map_apply hP_map (measurableSet_lt hΔ_meas hf_meas)]
      congr 1; ext s; dsimp only [Function.uncurry, Δ, f]
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, scoProj_scoGDAlg_eq]
      by_cases hs : s ∈ scoGoodEvent n
      · simp only [hs, ↓reduceIte, and_true]; rfl
      · simp only [hs, ↓reduceIte, and_false, false_iff, not_lt]
        have hball := abs_genError_scoLoss_le hn s (scoGDAlg_mem_ball n s)
        rw [abs_le] at hball; linarith
    rw [hevent_eq]
    let ε : ℝ := 1 / (2 * (n : ℝ))
    have hgen_bd : ∀ s w, |f s w| ≤ 4 := fun s w ↦ by
      have h1 := abs_genError_scoLoss_le hn s (scoProj_mem_ball n w)
      linarith [div_le_self (by norm_num : (0 : ℝ) ≤ 2) hn_ge]
    have hΔ_bd : ∀ s w, |Δ s w| ≤
        |55 * (1 + Real.log (2 / δ)) / (n : ℝ)| + (4 + 2 / (n : ℝ)) := fun s w ↦ by
      dsimp only [Δ]; split_ifs
      · linarith [show (0 : ℝ) ≤ 4 + 2 / (n : ℝ) by positivity]
      · rw [abs_of_pos (by positivity)]
        linarith [abs_nonneg (55 * (1 + Real.log (2 / δ)) / (n : ℝ))]
    refine prob_le_of_cond_renyi_kl P hf_meas hΔ_meas hf_meas (δ := δ / 2) (ε := ε)
      (half_pos hδ0) fun ν hν ↦ ?_
    let νm : Measure (S × W) := (ν : Measure (S × W))
    have hkl_full : klDiv νm P ≠ ⊤ :=
      klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P (δ / 2) f Δ hν)
    obtain ⟨hνP, _⟩ := klDiv_ne_top_iff.1 hkl_full
    have hP_ae_alg : ∀ᵐ z ∂P, z.2 = scoGDAlg n z.1 := by
      have hm : MeasurableSet {z : S × W | z.2 = scoGDAlg n z.1} :=
        measurableSet_eq_fun measurable_snd ((measurable_scoGDAlg n).comp measurable_fst)
      exact (ae_map_iff (p := fun z : S × W ↦ z.2 = scoGDAlg n z.1) hP_map.aemeasurable hm).2
        (ae_of_all _ fun _ ↦ rfl)
    have hν_ae_alg : ∀ᵐ z ∂νm, z.2 = scoGDAlg n z.1 := hνP.ae_le hP_ae_alg
    have hν_ae_lt : ∀ᵐ z ∂νm, Δ z.1 z.2 < f z.1 z.2 := (mem_fDeltaSet_iff.1 hν).2.2
    have hν_ae_good : ∀ᵐ z ∂νm, z.1 ∈ scoGoodEvent n := by
      filter_upwards [hν_ae_alg, hν_ae_lt] with z halg hlt
      by_contra hbad; dsimp only [Δ, f] at hlt
      simp only [hbad, ↓reduceIte, halg, scoProj_scoGDAlg_eq] at hlt
      have hball := abs_genError_scoLoss_le hn z.1 (scoGDAlg_mem_ball n z.1)
      rw [abs_le] at hball; linarith
    have hνfst_ae_good : ∀ᵐ s ∂νm.fst, s ∈ scoGoodEvent n := by
      rw [Measure.fst]
      exact (ae_map_iff (p := fun s : S ↦ s ∈ scoGoodEvent n) measurable_fst.aemeasurable
        (measurableSet_scoGoodEvent n)).2 hν_ae_good
    let p : Kernel S W := scoTailQuantKernel n 1
    have : IsMarkovKernel p := scoTailQuantKernel_isMarkovKernel n zero_le_one le_rfl
    let q : Kernel S W := scoTailPriorKernel n 1
    have : IsMarkovKernel q := scoTailPriorKernel_isMarkovKernel n zero_le_one le_rfl
    let lam : ℝ := (n : ℝ) ^ 2 / 48
    have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
    have hp_mem : p ∈ tailDistortionSet νm Δ f ε := by
      let μ : Measure ((S × W) × W) := νm ⊗ₘ (p.comap Prod.fst measurable_fst)
      have hdiff_int : Integrable
          (Function.uncurry fun (z : S × W) (wh : W) ↦ Δ z.1 z.2 - f z.1 wh) μ :=
        Integrable.of_bound
          (((hΔ_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).sub
            (hf_meas.comp (measurable_fst.fst.prodMk measurable_snd))).aestronglyMeasurable)
          ((|55 * (1 + Real.log (2 / δ)) / (n : ℝ)| + (4 + 2 / (n : ℝ))) + 4)
          (ae_of_all _ fun z ↦ by
            dsimp only [Function.uncurry]; rw [Real.norm_eq_abs]
            have h1 := hΔ_bd z.1.1 z.1.2; have h2 := hgen_bd z.1.1 z.2
            rw [abs_le] at h1 h2 ⊢; constructor <;> linarith)
      refine mem_tailDistortionSet_iff.mpr ⟨inferInstance, hdiff_int, ?_, ?_, ?_⟩
      · exact Integrable.of_bound hΔ_meas.aestronglyMeasurable
          (|55 * (1 + Real.log (2 / δ)) / (n : ℝ)| + (4 + 2 / (n : ℝ)))
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hΔ_bd z.1 z.2)
      · exact Integrable.of_bound hf_meas.aestronglyMeasurable 4
          (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact hgen_bd z.1 z.2)
      · change ∫ z : (S × W) × W,
          Function.uncurry (fun (z : S × W) (wh : W) ↦ Δ z.1 z.2 - f z.1 wh) z ∂μ ≤ ε
        rw [Measure.integral_compProd hdiff_int]
        change ∫ z : S × W, (∫ wh : W, (Δ z.1 z.2 - f z.1 wh) ∂(p z.1)) ∂νm ≤ ε
        calc ∫ z : S × W, (∫ wh : W, (Δ z.1 z.2 - f z.1 wh) ∂(p z.1)) ∂νm
            ≤ ∫ _z : S × W, ε ∂νm := by
              refine integral_mono_ae hdiff_int.integral_compProd (integrable_const _) ?_
              filter_upwards [hν_ae_alg, hν_ae_lt, hν_ae_good] with z halg hlt hgood
              dsimp only [p, f]
              rw [scoTailQuantKernel_one_of_mem n hgood, integral_dirac _ (scoQuantVec0 n),
                scoProj_scoQuantVec0_eq hn, halg]
              dsimp only [f] at hlt; rw [halg, scoProj_scoGDAlg_eq] at hlt
              have hdist := (le_abs_self _).trans (abs_genError_sub_scoQuantVec0_le_of_mem hn hgood)
              dsimp only [ε] at hlt hdist ⊢; linarith
          _ = ε := by simp
    have hdiv1 : ∫⁻ s : S, renyiDiv 1 (p s) (q s) ∂νm.fst = 0 := by
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [hνfst_ae_good] with s hs; dsimp only [p, q]
      rw [renyiDiv_one, scoTailQuantKernel_one_of_mem n hs, scoTailPriorKernel_of_mem n 1 hs,
        scoQuantProductMeasure_one n s, klDiv_self]
    have hexp_int : Integrable (fun x : S × W ↦ Real.exp (lam * f x.1 x.2)) (P.fst ⊗ₘ q) :=
      Integrable.of_bound ((hf_meas.const_mul lam).exp.aestronglyMeasurable) (Real.exp (lam * 4))
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (hgen_bd x.1 x.2)) hlam_pos.le))
    have hexp_moment : ∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q) ≤
        ENNReal.ofReal (3 * Real.exp ((n : ℝ) / 18432)) := by
      have hofReal : (∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) =
          ENNReal.ofReal (∫ x : S × W, Real.exp (lam * f x.1 x.2) ∂(P.fst ⊗ₘ q)) := by
        have heq : (fun x : S × W ↦ EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal)) =
            fun x : S × W ↦ ENNReal.ofReal (Real.exp (lam * f x.1 x.2)) := by
          ext x; rw [EReal.exp_coe]
        rw [heq, ← ofReal_integral_eq_lintegral_ofReal hexp_int
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      rw [hofReal]; refine ENNReal.ofReal_le_ofReal ?_
      rw [Measure.integral_compProd hexp_int, hP_fst]
      let h_s : S → ℝ := fun s ↦ ∫ wh : W, Real.exp (lam * f s wh) ∂(q s)
      have hh_s_int : Integrable h_s (scoTrainMeasure n) := by
        rw [← hP_fst]; exact hexp_int.integral_compProd
      rw [← integral_add_compl (measurableSet_scoGoodEvent n) hh_s_int]
      have hgood_exp :
          ∫ s in scoGoodEvent n, h_s s ∂(scoTrainMeasure n) ≤ Real.exp ((n : ℝ) / 18432) := by
        have hsub_int : ∫ s in scoGoodEvent n, h_s s ∂(scoTrainMeasure n) =
            ∫ s in scoGoodEvent n,
              Real.exp (lam * genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
                ∂(scoTrainMeasure n) := by
          refine setIntegral_congr_fun (measurableSet_scoGoodEvent n) fun s hs ↦ ?_
          dsimp only [h_s, q, f]
          rw [scoTailPriorKernel_of_mem n 1 hs, scoQuantProductMeasure_one n s,
            integral_dirac _ (scoQuantVec0 n), scoProj_scoQuantVec0_eq hn]
        have hfull_int : Integrable (fun s : S ↦
            Real.exp (lam * genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n)))
            (scoTrainMeasure n) :=
          Integrable.of_bound (Measurable.of_discrete.aestronglyMeasurable) (Real.exp (lam * 4))
            (ae_of_all _ fun s ↦ by
              rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              have hbd := hgen_bd s (scoQuantVec0 n); dsimp only [f] at hbd
              rw [scoProj_scoQuantVec0_eq hn] at hbd
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
                ((le_abs_self _).trans hbd) hlam_pos.le))
        rw [hsub_int]
        calc ∫ s in scoGoodEvent n,
              Real.exp (lam * genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
                ∂(scoTrainMeasure n)
            ≤ mgf (fun s ↦ genError (scoDataMeasure n) (scoLoss n) s (scoQuantVec0 n))
                (scoTrainMeasure n) lam :=
              setIntegral_le_integral hfull_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
          _ ≤ Real.exp (lam ^ 2 * (1 / (4 * (n : ℝ) ^ 3)) / 2) :=
              mgf_genError_scoQuantVec0_le hn (lam := lam)
          _ ≤ Real.exp ((n : ℝ) / 18432) := by
              refine Real.exp_le_exp.mpr ?_
              have heq : lam ^ 2 * (1 / (4 * (n : ℝ) ^ 3)) / 2 = (n : ℝ) / 18432 := by
                dsimp only [lam]; field_simp [hn_pos.ne']; ring
              linarith
      have hbad_exp : ∫ s in (scoGoodEvent n)ᶜ, h_s s ∂(scoTrainMeasure n) ≤ 2 := by
        have hpt : ∀ s ∈ (scoGoodEvent n)ᶜ, h_s s ≤ Real.exp (lam * (12 / 5)) := fun s hs ↦ by
          dsimp only [h_s, q]; rw [scoTailPriorKernel_of_notMem n 1 hs]
          have hmeas_exp : Measurable (fun wh : W ↦ Real.exp (lam * f s wh)) :=
            ((hf_meas.comp (measurable_const.prodMk measurable_id)).const_mul lam).exp
          rw [integral_map (measurable_scoProj n).aemeasurable hmeas_exp.aestronglyMeasurable]
          calc ∫ x : W, Real.exp (lam * f s (scoProj n x)) ∂(multivariateGaussian 0 1)
              ≤ ∫ _x : W, Real.exp (lam * (12 / 5)) ∂(multivariateGaussian 0 1) := by
                refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                  (integrable_const _) (ae_of_all _ fun x ↦ Real.exp_le_exp.mpr ?_)
                refine mul_le_mul_of_nonneg_left ?_ hlam_pos.le; dsimp only [f]
                have hball := abs_genError_scoLoss_le hn s (scoProj_mem_ball n (scoProj n x))
                rw [abs_le] at hball
                linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
                  (by norm_num : (0 : ℝ) < 5) hn5_real]
            _ = Real.exp (lam * (12 / 5)) := by
                rw [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
        calc ∫ s in (scoGoodEvent n)ᶜ, h_s s ∂(scoTrainMeasure n)
            ≤ ∫ _s in (scoGoodEvent n)ᶜ, Real.exp (lam * (12 / 5)) ∂(scoTrainMeasure n) :=
              setIntegral_mono_on hh_s_int.integrableOn (integrableOn_const (by simp))
                (measurableSet_scoGoodEvent n).compl hpt
          _ = (scoTrainMeasure n).real (scoGoodEvent n)ᶜ * Real.exp (lam * (12 / 5)) := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ (2 * Real.exp (-(scoT n : ℝ) / 36)) * Real.exp (lam * (12 / 5)) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              rw [Measure.real, ← ENNReal.toReal_ofReal (by positivity :
                0 ≤ 2 * Real.exp (-(scoT n : ℝ) / 36))]
              exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
                (scoTrainMeasure_compl_scoGoodEvent_le hn)
          _ ≤ 2 := by
              have hexp_mul : Real.exp (-(scoT n : ℝ) / 36) * Real.exp (lam * (12 / 5)) ≤ 1 := by
                rw [← Real.exp_add, Real.exp_le_one_iff]
                have hT_eq : -(scoT n : ℝ) / 36 + lam * (12 / 5) = -((n : ℝ) ^ 2 / 180) := by
                  rw [scoT_def]; dsimp only [lam]; push_cast; ring
                rw [hT_eq]; linarith [show 0 ≤ (n : ℝ) ^ 2 / 180 by positivity]
              nlinarith
      linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ (n : ℝ) / 18432)]
    refine iInf_le_of_le p (iInf_le_of_le hp_mem (iInf_le_of_le q
      (iInf_le_of_le inferInstance (iInf_le_of_le lam (iInf_le_of_le hlam_pos ?_)))))
    rw [frakTEReal_of_ne_top _ (by rw [hdiv1]; exact ENNReal.zero_ne_top), hdiv1,
      EReal.coe_ennreal_zero, zero_add]
    have hlog_le : ENNReal.log (∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal)
        ∂(P.fst ⊗ₘ q)) ≤ ((2 + (n : ℝ) / 18432 : ℝ) : EReal) := by
      calc ENNReal.log (∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q))
          ≤ ENNReal.log (ENNReal.ofReal (3 * Real.exp ((n : ℝ) / 18432))) :=
            ENNReal.log_monotone hexp_moment
        _ = ((Real.log (3 * Real.exp ((n : ℝ) / 18432)) : ℝ) : EReal) :=
            ENNReal.log_ofReal_of_pos (by positivity)
        _ ≤ ((2 + (n : ℝ) / 18432 : ℝ) : EReal) := by
            rw [EReal.coe_le_coe_iff, Real.log_mul (by norm_num) (Real.exp_pos _).ne',
              Real.log_exp]
            have h3e : (3 : ℝ) < Real.exp 2 := by
              have he := Real.exp_one_gt_two
              have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith
            linarith [(Real.log_lt_log (by norm_num) h3e).trans_eq (Real.log_exp 2)]
    have hΔ_int_eq : ∫ z : S × W, Δ z.1 z.2 ∂νm = 55 * (1 + Real.log (2 / δ)) / (n : ℝ) := by
      calc ∫ z : S × W, Δ z.1 z.2 ∂νm
          = ∫ _z : S × W, (55 * (1 + Real.log (2 / δ)) / (n : ℝ)) ∂νm := by
            refine integral_congr_ae ?_
            filter_upwards [hν_ae_good] with z hz; dsimp only [Δ]; simp [hz]
        _ = 55 * (1 + Real.log (2 / δ)) / (n : ℝ) := by simp
    have hsub1 : ENNReal.log (∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal)
        ∂(P.fst ⊗ₘ q)) - ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) ≤
        ((2 + (n : ℝ) / 18432 : ℝ) : EReal) :=
      (EReal.sub_le_sub le_rfl (EReal.coe_ennreal_nonneg _)).trans
        ((sub_zero _).trans_le hlog_le)
    calc ENNReal.log (∫⁻ x : S × W, EReal.exp ((lam * f x.1 x.2 : ℝ) : EReal) ∂(P.fst ⊗ₘ q)) -
          ((klDiv νm (νm.fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * (∫ z : S × W, Δ z.1 z.2 ∂νm - ε) : ℝ) : EReal)
        ≤ ((2 + (n : ℝ) / 18432 : ℝ) : EReal) -
            ((lam * (∫ z : S × W, Δ z.1 z.2 ∂νm - ε) : ℝ) : EReal) :=
          EReal.sub_le_sub hsub1 le_rfl
      _ = (((2 + (n : ℝ) / 18432) - lam * (∫ z : S × W, Δ z.1 z.2 ∂νm - ε) : ℝ) : EReal) := by
          rw [← EReal.coe_sub]
      _ ≤ (Real.log (δ / 2) : EReal) := by
          rw [EReal.coe_le_coe_iff, hΔ_int_eq, ← inv_div (2 : ℝ) δ, Real.log_inv]
          have hlog_pos : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
          have hdiff_ge : 54 * (1 + Real.log (2 / δ)) / (n : ℝ) ≤
              55 * (1 + Real.log (2 / δ)) / (n : ℝ) - ε := by
            dsimp only [ε]; field_simp [hn_pos.ne']; linarith
          have hlam_ge : (9 / 8) * (n : ℝ) * (1 + Real.log (2 / δ)) ≤
              lam * (55 * (1 + Real.log (2 / δ)) / (n : ℝ) - ε) := by
            calc (9 / 8) * (n : ℝ) * (1 + Real.log (2 / δ))
                = ((n : ℝ) ^ 2 / 48) * (54 * (1 + Real.log (2 / δ)) / (n : ℝ)) := by
                  field_simp [hn_pos.ne']; ring
              _ ≤ lam * (55 * (1 + Real.log (2 / δ)) / (n : ℝ) - ε) :=
                  mul_le_mul_of_nonneg_left hdiff_ge hlam_pos.le
          nlinarith
  calc scoTrainMeasure n B
      ≤ scoTrainMeasure n ((scoGoodEvent n)ᶜ ∪ (B ∩ scoGoodEvent n)) := measure_mono hsub
    _ ≤ scoTrainMeasure n (scoGoodEvent n)ᶜ + scoTrainMeasure n (B ∩ scoGoodEvent n) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal (δ / 2) + ENNReal.ofReal (δ / 2) := add_le_add hcompl_le hgood_tail
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add (half_pos hδ0).le (half_pos hδ0).le, add_halves]

end GeneralizationGapBounds

section Witness

/-- Non-vacuity witness at `n = 1` and `n = 15` exercising `scoQuantV0`, `scoQuantV1`,
`scoQuantVec0`, `scoGoodEvent`, `scoLoss_mem_Icc_of_quantSupport`,
`abs_scoLoss_le_of_quantSupport`, `in_expectation_genError_scoGDAlg_le`, and
`prob_genError_scoGDAlg_gt_le`. -/
theorem exists_nontrivial_limitationsBounds_witness :
    scoQuantV0 1 < 0 ∧
      scoQuantV1 1 = -scoEta 1 ∧
      scoQuantVec0 1 ≠ 0 ∧
      scoQuantVec0 1 ∈ scoHypothesisBall 1 ∧
      (∃ s₀ : Fin 1 → Fin (scoDim 1) → Bool,
        s₀ ∈ scoGoodEvent 1 ∧
        ∀ z : Fin (scoDim 1) → Bool,
          scoLoss 1 z (scoQuantVec0 1) ∈
            Set.Icc (-1 / (4 : ℝ)) (2 / (5 : ℝ) + 1 / (4 : ℝ)) ∧
          |scoLoss 1 z (scoQuantVec0 1)| ≤ 2 / (5 : ℝ) + 1 / (4 : ℝ)) ∧
      (∫ s, genError (scoDataMeasure 1) (scoLoss 1) s (scoGDAlg 1 s)
        ∂(scoTrainMeasure 1) ≤ 26) ∧
      (2 * Real.exp (-(scoT 15 : ℝ) / 36) ≤ (1 / 2 : ℝ) / 2 ∧
        scoTrainMeasure 15
          {s | 55 * (1 + Real.log (2 / (1 / 2 : ℝ))) / (15 : ℝ) <
            genError (scoDataMeasure 15) (scoLoss 15) s (scoGDAlg 15 s)} ≤
          ENNReal.ofReal (1 / 2)) := by
  obtain ⟨s₀, hs₀⟩ := exists_mem_scoGoodEvent (n := 1) (by decide)
  have h15_cond : 2 * Real.exp (-(scoT 15 : ℝ) / 36) ≤ (1 / 2 : ℝ) / 2 := by
    have hT15 : -(scoT 15 : ℝ) / 36 = -(25 / 2 : ℝ) := by rw [scoT_def]; norm_num
    rw [hT15, Real.exp_neg, ← div_eq_mul_inv]
    have h2_12 : (2 : ℝ) ^ 12 < Real.exp (25 / 2 : ℝ) := by
      have he := Real.exp_one_gt_two
      have h12 : (2 : ℝ) ^ 12 < (Real.exp 1) ^ 12 := by gcongr
      have hpow12 : (Real.exp 1) ^ 12 = Real.exp 12 := by rw [← Real.exp_nat_mul]; norm_num
      exact (hpow12 ▸ h12).trans (Real.exp_lt_exp.mpr (by norm_num))
    rw [div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [show (2 : ℝ) ^ 12 = 4096 by norm_num]
  have hwit_z : ∀ z : Fin (scoDim 1) → Bool,
      scoLoss 1 z (scoQuantVec0 1) ∈ Set.Icc (-1 / (4 : ℝ)) (2 / (5 : ℝ) + 1 / (4 : ℝ)) ∧
      |scoLoss 1 z (scoQuantVec0 1)| ≤ 2 / (5 : ℝ) + 1 / (4 : ℝ) := fun z ↦
    ⟨by simpa using scoLoss_mem_Icc_of_quantSupport (n := 1) (by decide) hs₀
          (wh := scoQuantVec0 1) (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩) z,
      by simpa using abs_scoLoss_le_of_quantSupport (n := 1) (by decide) hs₀
          (wh := scoQuantVec0 1) (fun _ ↦ ⟨fun _ ↦ rfl, fun _ ↦ Or.inl rfl⟩) z⟩
  exact ⟨scoQuantV0_neg (by decide), scoQuantV1_def 1, scoQuantVec0_ne_zero (by decide),
    scoQuantVec0_mem_ball (by decide), ⟨s₀, ⟨hs₀, hwit_z⟩⟩,
    by simpa using in_expectation_genError_scoGDAlg_le (n := 1) (by decide),
    ⟨h15_cond, prob_genError_scoGDAlg_gt_le (n := 15) (δ := 1 / 2)
      (by norm_num) (by norm_num) h15_cond⟩⟩

end Witness

end Papers.arxiv_2303_05369

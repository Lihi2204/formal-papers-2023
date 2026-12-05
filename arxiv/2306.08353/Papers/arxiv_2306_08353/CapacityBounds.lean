module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_08353.ChannelMutualInfo

import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# VDFAP Channel Capacity Upper and Lower Bounds (`arXiv:2306.08353v1`, Section V & VI-B)

This module formalizes the Gaussian maximum-entropy upper bounds, weak-stability lower bounds,
strict positivity, zero-drift divergence, power/distance monotonicity, and operating-point capacity
sandwich of Section V (`section5.tex`) and Section VI-B (`section6.tex`, lines 85–108) of Lee, Lo,
Wu, and Hsieh (`arXiv:2306.08353v1`) under standard Lean axioms:

- Output-density constraint set `vdfapOutputConstraintSet`, Euclidean Gaussian maximum-entropy
  attainment `sSup_shannonDiffEntropy_vdfapOutputConstraintSet`, relaxed output-constrained
  capacity `vdfapRelaxedCapacity`, general-`d` capacity upper bound `vdfapCapacity_le_upperBound`,
  closed-form 3D (`d = 2`) upper bound `vdfapCapacity_two_le_upperBoundTwo`, and zero-drift
  divergence `tendsto_vdfapCapacityUpperBoundTwo_zero_drift`,
- Weak-stability input admissibility `vdfapMeasure_mem_vdfapInputConstraintSet`, convolution law
  `vdfapChannelKernel_comp_vdfapMeasure`, general-`d` capacity lower bound
  `lowerBound_le_vdfapCapacity`, closed-form `d = 2` lower bound
  `vdfapCapacityLowerBoundTwo_le_vdfapCapacity` and attainment at `λ' = |u| P / 2`, strict
  positivity `vdfapCapacityLowerBoundTwo_pos` and `vdfapCapacity_two_pos`, power monotonicity
  `vdfapCapacity_mono_power`, weak-stability data-processing distance antitonicity
  `channelMutualInfo_vdfapChannelKernel_anti_distance` and `vdfapCapacity_anti_distance`, and the
  operating-point sandwich `vdfapCapacity_two_operating_point_bounds` at `(u = -1, λ = 1, P = 1)`.

## Main declarations

- `Papers.arxiv_2306_08353.vdfapOutputConstraintSet`,
  `Papers.arxiv_2306_08353.shannonDiffEntropy_le_gaussian_of_secondMoment_le`,
  `Papers.arxiv_2306_08353.sSup_shannonDiffEntropy_vdfapOutputConstraintSet`
- `Papers.arxiv_2306_08353.vdfapRelaxedCapacity`,
  `Papers.arxiv_2306_08353.vdfapRelaxedCapacity_eq`,
  `Papers.arxiv_2306_08353.vdfapCapacity_le_vdfapRelaxedCapacity`,
  `Papers.arxiv_2306_08353.vdfapCapacity_le_upperBound`
- `Papers.arxiv_2306_08353.vdfapCapacityUpperBoundTwo`,
  `Papers.arxiv_2306_08353.vdfapCapacity_two_le_upperBoundTwo`,
  `Papers.arxiv_2306_08353.tendsto_vdfapCapacityUpperBoundTwo_zero_drift`
- `Papers.arxiv_2306_08353.diffEntropy_sub_le_vdfapCapacity`,
  `Papers.arxiv_2306_08353.lowerBound_le_vdfapCapacity`
- `Papers.arxiv_2306_08353.vdfapCapacityLowerBoundTwo`,
  `Papers.arxiv_2306_08353.toReal_channelMutualInfo_vdfapMeasure_achieves_lowerBoundTwo`,
  `Papers.arxiv_2306_08353.vdfapCapacityLowerBoundTwo_le_vdfapCapacity`,
  `Papers.arxiv_2306_08353.vdfapCapacityLowerBoundTwo_pos`,
  `Papers.arxiv_2306_08353.vdfapCapacity_two_pos`,
  `Papers.arxiv_2306_08353.vdfapCapacity_mono_power`,
  `Papers.arxiv_2306_08353.channelMutualInfo_vdfapChannelKernel_anti_distance`,
  `Papers.arxiv_2306_08353.vdfapCapacity_anti_distance`,
  `Papers.arxiv_2306_08353.vdfapCapacity_two_operating_point_bounds`

## Source correspondence

- `section5.tex`, lines 881–965 (Theorem 2, Corollary 2, and Gaussian maximum-entropy upper-bound
  derivation): `vdfapOutputConstraintSet`,
  `shannonDiffEntropy_le_gaussian_of_secondMoment_le`,
  `isotropicGaussianPDF_mem_vdfapOutputConstraintSet`,
  `sSup_shannonDiffEntropy_vdfapOutputConstraintSet`, `bddAbove_vdfapCapacity_image`,
  `vdfapRelaxedCapacity`, `vdfapRelaxedCapacity_eq`, `vdfapCapacity_le_vdfapRelaxedCapacity`,
  `vdfapCapacity_le_upperBound`, `vdfapCapacityUpperBoundTwo`,
  `vdfapCapacity_two_le_upperBoundTwo`.
- `section5.tex`, lines 231–265 and 473–555 (Theorem 1, Corollary 1, and weak-stability lower-bound
  derivation): `vdfapMeasure_mem_vdfapInputConstraintSet`,
  `vdfapChannelKernel_comp_vdfapMeasure`, `diffEntropy_sub_le_vdfapCapacity`,
  `nonempty_and_bddAbove_vdfapLowerBound_image`, `lowerBound_le_vdfapCapacity`,
  `vdfapCapacityLowerBoundTwo`, `vdfapCapacityLowerBoundTwo_eq_h0_sub`,
  `vdfapCapacityLowerBoundTwo_eq_sSup`,
  `toReal_channelMutualInfo_vdfapMeasure_achieves_lowerBoundTwo`,
  `vdfapCapacityLowerBoundTwo_le_vdfapCapacity`, `vdfapCapacityLowerBoundTwo_pos`,
  `vdfapCapacity_two_pos`.
- `section6.tex`, lines 85–108: `tendsto_vdfapCapacityUpperBoundTwo_zero_drift`,
  `vdfapCapacity_mono_power`, `channelMutualInfo_vdfapChannelKernel_anti_distance`,
  `vdfapCapacity_anti_distance`, `vdfapCapacity_two_operating_point_bounds`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace MeasureTheory ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section V-B: Gaussian Maximum-Entropy Relaxation and Capacity Upper Bounds -/

section UpperBound

/-- Family of probability densities `q` on `EuclideanSpace ℝ (Fin d)` with finite second moment,
integrable `q log q`, and total second moment `densitySecondMoment q ≤ Q`. -/
def vdfapOutputConstraintSet (d : ℕ) (Q : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {q | HasFiniteSecondMoment q ∧
    Integrable (fun y ↦ q y * Real.log (q y)) volume ∧ densitySecondMoment q ≤ Q}

/-- Definitional unfolding of `vdfapOutputConstraintSet`. -/
theorem vdfapOutputConstraintSet_def (d : ℕ) (Q : ℝ) :
    vdfapOutputConstraintSet d Q =
      {q | HasFiniteSecondMoment q ∧
        Integrable (fun y ↦ q y * Real.log (q y)) volume ∧ densitySecondMoment q ≤ Q} := by rfl

@[simp, grind =]
theorem mem_vdfapOutputConstraintSet_iff {d : ℕ} {Q : ℝ} {q : EuclideanSpace ℝ (Fin d) → ℝ} :
    q ∈ vdfapOutputConstraintSet d Q ↔ HasFiniteSecondMoment q ∧
      Integrable (fun y ↦ q y * Real.log (q y)) volume ∧ densitySecondMoment q ≤ Q := Iff.rfl

/-- Pointwise Euclidean Gaussian maximum-entropy inequality
`h(f) ≤ (d / 2) log (2π e (Q / d))` for any probability density `f` on `ℝ^d` (`d > 0`) with
integrable `f log f` and `densitySecondMoment f ≤ Q`. -/
theorem shannonDiffEntropy_le_gaussian_of_secondMoment_le {d : ℕ} (hd : 0 < d) {Q : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : HasFiniteSecondMoment f)
    (hlog : Integrable (fun y ↦ f y * Real.log (f y)) volume) (hm2 : densitySecondMoment f ≤ Q) :
    shannonDiffEntropy f ≤ (d : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (Q / (d : ℝ))) := by
  have hdim : 0 < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hm2_pos : 0 < densitySecondMoment f := densitySecondMoment_pos hdim hf
  have hbase := shannonDiffEntropy_le_gaussian_of_secondMoment hdim hf hlog
  rw [finrank_euclideanSpace_fin] at hbase
  exact hbase.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm2 hd_pos.le) (by positivity)))
    (by positivity))

/-- The isotropic Gaussian density `isotropicGaussianPDF (Q / d)` on `ℝ^d` belongs to
`vdfapOutputConstraintSet d Q` whenever `0 < d` and `0 < Q`. -/
theorem isotropicGaussianPDF_mem_vdfapOutputConstraintSet {d : ℕ} (hd : 0 < d) {Q : ℝ}
    (hQ : 0 < Q) : (isotropicGaussianPDF (Q / (d : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      vdfapOutputConstraintSet d Q := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hσ : 0 < Q / (d : ℝ) := div_pos hQ hd_pos
  have hf2 : HasFiniteSecondMoment
      (isotropicGaussianPDF (Q / (d : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    hasFiniteSecondMoment_isotropicGaussianPDF hσ
  refine mem_vdfapOutputConstraintSet_iff.mpr ⟨hf2, ?_, ?_⟩
  · refine integrable_mul_log_of_hasFiniteSecondMoment_of_le
      (contDiff_isotropicGaussianPDF (Q / (d : ℝ)) (k := 1)).continuous
      (isotropicGaussianPDF_pos hσ)
      (isotropicGaussianPDF (Q / (d : ℝ)) (0 : EuclideanSpace ℝ (Fin d))) (fun y ↦ ?_) hf2
    rw [isotropicGaussianPDF_apply hσ y, isotropicGaussianPDF_apply hσ 0, norm_zero]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg ‖y‖]) (by positivity))) (by positivity)
  · rw [densitySecondMoment_isotropicGaussianPDF hσ, finrank_euclideanSpace_fin,
      mul_div_cancel₀ _ hd_pos.ne']

/-- Attainment at `isotropicGaussianPDF (Q / d)` and closed form `(d / 2) log (2π e (Q / d))` of
the supremum of Shannon differential entropy over `vdfapOutputConstraintSet d Q` (`0 < d`,
`0 < Q`). -/
theorem sSup_shannonDiffEntropy_vdfapOutputConstraintSet {d : ℕ} (hd : 0 < d) {Q : ℝ}
    (hQ : 0 < Q) : sSup (shannonDiffEntropy '' vdfapOutputConstraintSet d Q) =
        shannonDiffEntropy (isotropicGaussianPDF (Q / (d : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) ∧
      sSup (shannonDiffEntropy '' vdfapOutputConstraintSet d Q) =
        (d : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (Q / (d : ℝ))) := by
  have hσ : 0 < Q / (d : ℝ) := div_pos hQ (Nat.cast_pos.mpr hd)
  have hmem := isotropicGaussianPDF_mem_vdfapOutputConstraintSet hd hQ
  have heq : sSup (shannonDiffEntropy '' vdfapOutputConstraintSet d Q) =
      shannonDiffEntropy (isotropicGaussianPDF (Q / (d : ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) := by
    refine IsLUB.csSup_eq ⟨?_, fun _ hb ↦ hb ⟨_, hmem, rfl⟩⟩ ⟨_, ⟨_, hmem, rfl⟩⟩
    rintro _ ⟨q, hq, rfl⟩; obtain ⟨hq2, hqlog, hqm⟩ := mem_vdfapOutputConstraintSet_iff.mp hq
    rw [shannonDiffEntropy_isotropicGaussianPDF hσ, finrank_euclideanSpace_fin]
    exact shannonDiffEntropy_le_gaussian_of_secondMoment_le hd hq2 hqlog hqm
  exact ⟨heq, heq.trans <| by
    rw [shannonDiffEntropy_isotropicGaussianPDF hσ, finrank_euclideanSpace_fin]⟩

private lemma vdfapOutputPDF_mem_vdfapOutputConstraintSet (d : ℕ) {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) {μ : Measure (EuclideanSpace ℝ (Fin d))}
    (hμ : μ ∈ vdfapInputConstraintSet d P) :
    vdfapOutputPDF d u lam μ ∈ vdfapOutputConstraintSet d (P + lam * (d : ℝ) / |u|) :=
  have ⟨_, hμ2, _⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  mem_vdfapOutputConstraintSet_iff.mpr ⟨hasFiniteSecondMoment_vdfapOutputPDF d hu hlam hμ2,
    integrable_mul_log_vdfapOutputPDF d hu hlam hμ2,
    densitySecondMoment_vdfapOutputPDF_le d hu hlam hμ⟩

/-- Boundedness above of the mutual-information image over `vdfapInputConstraintSet d P` when
`0 < d`, `u ≠ 0`, and `lam > 0`. -/
theorem bddAbove_vdfapCapacity_image {d : ℕ} (hd : 0 < d) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (P : ℝ) :
    BddAbove ((fun μ ↦ (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam)).toReal)
      '' vdfapInputConstraintSet d P) := by
  refine ⟨(d : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * ((P + lam * (d : ℝ) / |u|) / (d : ℝ))) -
    shannonDiffEntropy (vdfapPDF d u lam), ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩; dsimp only; obtain ⟨_, hμ2, _⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  rw [toReal_channelMutualInfo_vdfapChannelKernel d hu hlam hμ2]
  obtain ⟨hq2, hqlog, hqm⟩ :=
    mem_vdfapOutputConstraintSet_iff.mp (vdfapOutputPDF_mem_vdfapOutputConstraintSet d hu hlam hμ)
  exact sub_le_sub_right (shannonDiffEntropy_le_gaussian_of_secondMoment_le hd hq2 hqlog hqm) _

/-- Relaxed output-constrained capacity `sup_{q ∈ vdfapOutputConstraintSet d Q} (h(q) - h(N))`
obtained by replacing the input convolution constraint with total output second moment `Q`. -/
def vdfapRelaxedCapacity (d : ℕ) (u lam Q : ℝ) : ℝ :=
  sSup ((fun q ↦ shannonDiffEntropy q - shannonDiffEntropy (vdfapPDF d u lam)) ''
    vdfapOutputConstraintSet d Q)

/-- Definitional unfolding of `vdfapRelaxedCapacity`. -/
theorem vdfapRelaxedCapacity_def (d : ℕ) (u lam Q : ℝ) :
    vdfapRelaxedCapacity d u lam Q =
      sSup ((fun q ↦ shannonDiffEntropy q - shannonDiffEntropy (vdfapPDF d u lam)) ''
        vdfapOutputConstraintSet d Q) := by rfl

/-- Exact Gaussian closed form `(d / 2) log (2π e (Q / d)) - h(N)` of `vdfapRelaxedCapacity` for
`0 < d` and `0 < Q`. -/
theorem vdfapRelaxedCapacity_eq {d : ℕ} (hd : 0 < d) (u lam : ℝ) {Q : ℝ} (hQ : 0 < Q) :
    vdfapRelaxedCapacity d u lam Q =
      (d : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (Q / (d : ℝ))) -
        shannonDiffEntropy (vdfapPDF d u lam) := by
  rw [vdfapRelaxedCapacity_def]
  have hσ : 0 < Q / (d : ℝ) := div_pos hQ (Nat.cast_pos.mpr hd)
  have hmem := isotropicGaussianPDF_mem_vdfapOutputConstraintSet hd hQ
  refine IsLUB.csSup_eq ⟨?_, fun b hb ↦ ?_⟩ ⟨_, ⟨_, hmem, rfl⟩⟩
  · rintro _ ⟨q, hq, rfl⟩; obtain ⟨hq2, hqlog, hqm⟩ := mem_vdfapOutputConstraintSet_iff.mp hq
    exact sub_le_sub_right (shannonDiffEntropy_le_gaussian_of_secondMoment_le hd hq2 hqlog hqm) _
  · have hval := hb ⟨_, hmem, rfl⟩; dsimp only at hval
    rwa [shannonDiffEntropy_isotropicGaussianPDF hσ, finrank_euclideanSpace_fin] at hval

/-- Output-constraint relaxation bound
`vdfapCapacity d u lam P ≤ vdfapRelaxedCapacity d u lam (P + λ d / |u|)` for `0 < d`, `u ≠ 0`,
`lam > 0`, and `0 ≤ P`. -/
theorem vdfapCapacity_le_vdfapRelaxedCapacity {d : ℕ} (hd : 0 < d) {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 ≤ P) :
    vdfapCapacity d u lam P ≤ vdfapRelaxedCapacity d u lam (P + lam * (d : ℝ) / |u|) := by
  have hQ : 0 < P + lam * (d : ℝ) / |u| :=
    add_pos_of_nonneg_of_pos hP (div_pos (mul_pos hlam (Nat.cast_pos.mpr hd)) (abs_pos.mpr hu))
  rw [vdfapCapacity_eq_sSup_diffEntropy d hu hlam P, vdfapRelaxedCapacity_eq hd u lam hQ]
  refine csSup_le (Set.Nonempty.image _ ⟨_, dirac_zero_mem_vdfapInputConstraintSet d hP⟩)
    fun _ ⟨μ, hμ, hEq⟩ ↦ hEq ▸ ?_
  obtain ⟨hq2, hqlog, hqm⟩ :=
    mem_vdfapOutputConstraintSet_iff.mp (vdfapOutputPDF_mem_vdfapOutputConstraintSet d hu hlam hμ)
  exact sub_le_sub_right (shannonDiffEntropy_le_gaussian_of_secondMoment_le hd hq2 hqlog hqm) _

/-- **General-`d` VDFAP Channel Capacity Upper Bound**: for `0 < d`, `u ≠ 0`, `lam > 0`, and
`0 ≤ P`, `C^{(d)}(u, λ, P) ≤ (d / 2) log (2π e (P / d + λ / |u|)) - h(VDFAP^{(d)}(u, λ))`. -/
theorem vdfapCapacity_le_upperBound {d : ℕ} (hd : 0 < d) {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 ≤ P) : vdfapCapacity d u lam P ≤
      (d : ℝ) / 2 * Real.log (2 * π * Real.exp 1 * (P / (d : ℝ) + lam / |u|)) -
        shannonDiffEntropy (vdfapPDF d u lam) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hQ : 0 < P + lam * (d : ℝ) / |u| :=
    add_pos_of_nonneg_of_pos hP (div_pos (mul_pos hlam hd_pos) (abs_pos.mpr hu))
  have hdiv : (P + lam * (d : ℝ) / |u|) / (d : ℝ) = P / (d : ℝ) + lam / |u| := by
    field_simp [hd_pos.ne', (abs_pos.mpr hu).ne']
  exact (vdfapCapacity_le_vdfapRelaxedCapacity hd hu hlam hP).trans_eq
    (by rw [vdfapRelaxedCapacity_eq hd u lam hQ, hdiv])

/-- Closed-form analytical upper bound on the 3D (`d = 2`) VDFAP channel capacity in nats. -/
def vdfapCapacityUpperBoundTwo (u lam P : ℝ) : ℝ :=
  Real.log (P / (2 * lam ^ 2) + 1 / (lam * |u|)) + Real.log (1 + lam * |u|) - 2 +
    lam * |u| * Real.exp (lam * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
        3 * Real.cauchyExpIntegral (-lam * |u|))

/-- Definitional unfolding of `vdfapCapacityUpperBoundTwo`. -/
theorem vdfapCapacityUpperBoundTwo_def (u lam P : ℝ) :
    vdfapCapacityUpperBoundTwo u lam P =
      Real.log (P / (2 * lam ^ 2) + 1 / (lam * |u|)) + Real.log (1 + lam * |u|) - 2 +
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) := by rfl

/-- **Closed-Form Upper Bound on VDFAP Capacity for `d = 2`**: for `u ≠ 0`, `lam > 0`, and `0 ≤ P`,
`vdfapCapacity 2 u lam P ≤ vdfapCapacityUpperBoundTwo u lam P`. -/
theorem vdfapCapacity_two_le_upperBoundTwo {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (hP : 0 ≤ P) : vdfapCapacity 2 u lam P ≤ vdfapCapacityUpperBoundTwo u lam P := by
  have hau : 0 < |u| := abs_pos.mpr hu
  refine (vdfapCapacity_le_upperBound two_pos hu hlam hP).trans_eq ?_
  rw [vdfapCapacityUpperBoundTwo_def, shannonDiffEntropy_vdfapPDF_two hu hlam]
  have hinner_pos : 0 < P / (2 * lam ^ 2) + 1 / (lam * |u|) :=
    add_pos_of_nonneg_of_pos (div_nonneg hP (by positivity)) (div_pos one_pos (mul_pos hlam hau))
  have hfac : 2 * π * Real.exp 1 * (P / (2 : ℝ) + lam / |u|) =
      (2 * π) * Real.exp 1 * lam ^ 2 * (P / (2 * lam ^ 2) + 1 / (lam * |u|)) := by
    field_simp [hlam.ne', hau.ne']
  rw [Nat.cast_ofNat, div_self two_ne_zero, one_mul, hfac,
    Real.log_mul (by positivity) hinner_pos.ne', Real.log_mul (by positivity) (pow_pos hlam 2).ne',
    Real.log_mul (by positivity) (exp_pos 1).ne',
    Real.log_mul (by positivity : (2 * π : ℝ) ≠ 0) (exp_pos 3).ne',
    Real.log_pow, Nat.cast_ofNat, Real.log_exp, Real.log_exp]; ring

/-- Zero-drift divergence of the closed-form 3D upper bound: for fixed `lam > 0` and `0 ≤ P`,
`vdfapCapacityUpperBoundTwo u lam P → +∞` as `u → 0` through nonzero drifts. -/
theorem tendsto_vdfapCapacityUpperBoundTwo_zero_drift {lam P : ℝ} (hlam : 0 < lam) (hP : 0 ≤ P) :
    Tendsto (fun u : ℝ ↦ vdfapCapacityUpperBoundTwo u lam P) (𝓝[≠] 0) atTop := by
  have h0 : Tendsto (fun u : ℝ ↦ lam * |u|) (𝓝 0) (𝓝 0) := by
    simpa using (by fun_prop : Continuous fun u : ℝ ↦ lam * |u|).tendsto 0
  have hs_tendsto : Tendsto (fun u : ℝ ↦ lam * |u|) (𝓝[≠] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0.mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with u hu; exact mul_pos hlam (abs_pos.mpr hu)⟩
  have hlow : Tendsto (fun u : ℝ ↦ -Real.log (lam * |u|) - 3) (𝓝[≠] 0) atTop :=
    (Filter.tendsto_neg_atBot_atTop.comp
      (Real.tendsto_log_nhdsGT_zero.comp hs_tendsto)).atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlow
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [vdfapCapacityUpperBoundTwo_def, show -lam * |u| = -(lam * |u|) by ring]
  set s : ℝ := lam * |u|; have hs : 0 < s := mul_pos hlam (abs_pos.mpr hu)
  have hs1 : 0 < s + 1 := by linarith
  obtain ⟨hl1_pos, hl1_lt⟩ := luke_cauchyExpIntegral_bounds hs1
  have hu1_pos : 0 < -Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) := by
    have hmul : 0 < (s + 1) * (-Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1))) := by
      linarith [(div_pos hs1 (by linarith : 0 < s + 1 + 1)).trans hl1_pos]
    exact pos_of_mul_pos_right hmul hs1.le
  have hlt1 : (s + 1 + 1) / (s + 1 + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have hlog1 : -Real.log s ≤ Real.log (P / (2 * lam ^ 2) + 1 / s) := by
    rw [← Real.log_inv, ← one_div]
    exact Real.log_le_log (one_div_pos.mpr hs)
      (le_add_of_nonneg_left (div_nonneg hP (by positivity)))
  have hexp_eq : s * Real.exp s *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - s) - 3 * Real.cauchyExpIntegral (-s)) =
      s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) +
        (-3 * s * Real.exp s * Real.cauchyExpIntegral (-s)) := by
    rw [Real.exp_add s 1, show -1 - s = -(s + 1) by ring]; ring
  rw [hexp_eq]; nlinarith [(luke_cauchyExpIntegral_bounds hs).1, div_pos hs hs1,
    Real.log_nonneg (show 1 ≤ 1 + s by linarith)]

end UpperBound

/-! ### Section V-A & VI-B: Weak-Stability Lower Bounds, Strict Positivity, and Operating Point -/

section LowerBound

/-- Admissibility of the VDFAP input distribution `vdfapMeasure d u lam'` inside
`vdfapInputConstraintSet d P` whenever `0 < d`, `u ≠ 0`, and `lam' ∈ (0, |u| * P / d]`. -/
theorem vdfapMeasure_mem_vdfapInputConstraintSet {d : ℕ} (hd : 0 < d) {u P lam' : ℝ}
    (hu : u ≠ 0) (hlam' : lam' ∈ Set.Ioc 0 (|u| * P / (d : ℝ))) :
    vdfapMeasure d u lam' ∈ vdfapInputConstraintSet d P := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd; have hau : 0 < |u| := abs_pos.mpr hu
  refine mem_vdfapInputConstraintSet_iff.mpr ⟨isProbabilityMeasure_vdfapMeasure d hu hlam'.1,
    memLp_id_vdfapMeasure d hu hlam'.1 (by simp), ?_⟩
  rw [integral_norm_sq_vdfapMeasure d hu hlam'.1]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlam'.2 hd_pos.le)
    hau.le).trans_eq (by field_simp [hd_pos.ne', hau.ne'])

/-- Weak-stability output law `(vdfapChannelKernel d u lam) ∘ₘ (vdfapMeasure d u lam') =`
`vdfapMeasure d u (lam + lam')` for `u ≠ 0`, `lam > 0`, and `lam' > 0`. -/
theorem vdfapChannelKernel_comp_vdfapMeasure (d : ℕ) {u lam lam' : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : 0 < lam') :
    (vdfapChannelKernel d u lam) ∘ₘ (vdfapMeasure d u lam') = vdfapMeasure d u (lam + lam') := by
  rw [vdfapChannelKernel_comp_eq_conv, vdfapMeasure_conv d hu hlam' hlam, add_comm lam' lam]

private lemma toReal_channelMutualInfo_vdfapMeasure (d : ℕ) {u lam lam' : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : 0 < lam') :
    (InformationTheory.channelMutualInfo (vdfapMeasure d u lam')
        (vdfapChannelKernel d u lam)).toReal =
      shannonDiffEntropy (vdfapPDF d u (lam + lam')) - shannonDiffEntropy (vdfapPDF d u lam) := by
  have _ : IsProbabilityMeasure (vdfapMeasure d u lam') :=
    isProbabilityMeasure_vdfapMeasure d hu hlam'
  have hwd : volume.withDensity
        (fun y ↦ ENNReal.ofReal (vdfapOutputPDF d u lam (vdfapMeasure d u lam') y)) =
      volume.withDensity (fun y ↦ ENNReal.ofReal (vdfapPDF d u (lam + lam') y)) := by
    rw [← vdfapChannelKernel_comp_eq_withDensity_outputPDF d hu hlam (vdfapMeasure d u lam'),
      vdfapChannelKernel_comp_vdfapMeasure d hu hlam hlam', vdfapMeasure_def]
  have hf_c := continuous_vdfapOutputPDF d hu hlam (vdfapMeasure d u lam')
  have hg_c := continuous_vdfapPDF d hu (add_pos hlam hlam')
  have hpdf_eq : vdfapOutputPDF d u lam (vdfapMeasure d u lam') = vdfapPDF d u (lam + lam') := by
    have hrn1 := Measure.rnDeriv_withDensity volume hf_c.measurable.ennreal_ofReal
    have hrn2 := Measure.rnDeriv_withDensity volume hg_c.measurable.ennreal_ofReal
    rw [hwd] at hrn1; refine (hf_c.ae_eq_iff_eq volume hg_c).mp ?_
    filter_upwards [hrn1.symm.trans hrn2] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (vdfapOutputPDF_pos d hu hlam (vdfapMeasure d u lam') y).le
      (vdfapPDF_nonneg d hu (add_pos hlam hlam') y)).mp hy
  rw [toReal_channelMutualInfo_vdfapChannelKernel d hu hlam
    (memLp_id_vdfapMeasure d hu hlam' (by simp)), hpdf_eq]

/-- Pointwise weak-stability lower bound
`h(VDFAP^{(d)}(u, λ + λ')) - h(VDFAP^{(d)}(u, λ)) ≤ vdfapCapacity d u lam P` for every
`lam' ∈ (0, |u| * P / d]` (`0 < d`, `u ≠ 0`, `lam > 0`). -/
theorem diffEntropy_sub_le_vdfapCapacity {d : ℕ} (hd : 0 < d) {u lam P lam' : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hlam' : lam' ∈ Set.Ioc 0 (|u| * P / (d : ℝ))) :
    shannonDiffEntropy (vdfapPDF d u (lam + lam')) - shannonDiffEntropy (vdfapPDF d u lam) ≤
      vdfapCapacity d u lam P := by
  rw [vdfapCapacity_def, ← toReal_channelMutualInfo_vdfapMeasure d hu hlam hlam'.1]
  exact le_csSup (bddAbove_vdfapCapacity_image hd hu hlam P)
    ⟨vdfapMeasure d u lam', vdfapMeasure_mem_vdfapInputConstraintSet hd hu hlam', rfl⟩

/-- Nonemptiness and boundedness above of the weak-stability output differential-entropy image over
`Set.Ioc 0 (|u| * P / d)` when `0 < d`, `u ≠ 0`, `lam > 0`, and `0 < P`. -/
theorem nonempty_and_bddAbove_vdfapLowerBound_image {d : ℕ} (hd : 0 < d) {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    ((fun lam' : ℝ ↦ shannonDiffEntropy (vdfapPDF d u (lam + lam'))) ''
        Set.Ioc 0 (|u| * P / (d : ℝ))).Nonempty ∧
      BddAbove ((fun lam' : ℝ ↦ shannonDiffEntropy (vdfapPDF d u (lam + lam'))) ''
        Set.Ioc 0 (|u| * P / (d : ℝ))) :=
  ⟨(Set.nonempty_Ioc.mpr (div_pos (mul_pos (abs_pos.mpr hu) hP) (Nat.cast_pos.mpr hd))).image _,
    ⟨vdfapCapacity d u lam P + shannonDiffEntropy (vdfapPDF d u lam), fun _ ⟨_, hlam', hEq⟩ ↦
      hEq ▸ sub_le_iff_le_add.mp (diffEntropy_sub_le_vdfapCapacity hd hu hlam hlam')⟩⟩

/-- **General-`d` VDFAP Channel Capacity Lower Bound**: for `0 < d`, `u ≠ 0`, `lam > 0`, and
`0 < P`, `sup_{λ' ∈ (0, |u| P / d]} h(VDFAP^{(d)}(u, λ + λ')) - h(VDFAP^{(d)}(u, λ))` is at most
`vdfapCapacity d u lam P`. -/
theorem lowerBound_le_vdfapCapacity {d : ℕ} (hd : 0 < d) {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    sSup ((fun lam' : ℝ ↦ shannonDiffEntropy (vdfapPDF d u (lam + lam'))) ''
        Set.Ioc 0 (|u| * P / (d : ℝ))) -
      shannonDiffEntropy (vdfapPDF d u lam) ≤ vdfapCapacity d u lam P :=
  sub_le_iff_le_add.mpr <| csSup_le (nonempty_and_bddAbove_vdfapLowerBound_image hd hu hlam hP).1
    fun _ ⟨_, hlam', hEq⟩ ↦
      hEq ▸ sub_le_iff_le_add.mp (diffEntropy_sub_le_vdfapCapacity hd hu hlam hlam')

/-- Closed-form analytical lower bound on the 3D (`d = 2`) VDFAP channel capacity in nats. -/
def vdfapCapacityLowerBoundTwo (u lam P : ℝ) : ℝ :=
  2 * Real.log (1 + P * |u| / (2 * lam)) - Real.log (1 + P * |u| ^ 2 / (2 * (1 + lam * |u|))) +
    lam * |u| * Real.exp (lam * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
        3 * Real.cauchyExpIntegral (-lam * |u|)) -
    (lam + P * |u| / 2) * |u| * Real.exp ((lam + P * |u| / 2) * |u|) *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - (lam + P * |u| / 2) * |u|) -
        3 * Real.cauchyExpIntegral (-((lam + P * |u| / 2) * |u|)))

/-- Definitional unfolding of `vdfapCapacityLowerBoundTwo`. -/
theorem vdfapCapacityLowerBoundTwo_def (u lam P : ℝ) :
    vdfapCapacityLowerBoundTwo u lam P =
      2 * Real.log (1 + P * |u| / (2 * lam)) -
        Real.log (1 + P * |u| ^ 2 / (2 * (1 + lam * |u|))) +
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) -
        (lam + P * |u| / 2) * |u| * Real.exp ((lam + P * |u| / 2) * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - (lam + P * |u| / 2) * |u|) -
            3 * Real.cauchyExpIntegral (-((lam + P * |u| / 2) * |u|))) := by rfl

/-- Representation of `vdfapCapacityLowerBoundTwo` as the ancillary scale-entropy increment
`h_0(|u| (λ + |u| P / 2)) - h_0(|u| λ)` for `u ≠ 0`, `lam > 0`, and `0 ≤ P`. -/
theorem vdfapCapacityLowerBoundTwo_eq_h0_sub {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (hP : 0 ≤ P) : vdfapCapacityLowerBoundTwo u lam P =
      vdfapAncillaryH0 (|u| * (lam + |u| * P / 2)) - vdfapAncillaryH0 (|u| * lam) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  set s₁ : ℝ := |u| * lam; set s₂ : ℝ := |u| * (lam + |u| * P / 2)
  have hs₁ : 0 < s₁ := mul_pos hau hlam
  have hs₂ : 0 < s₂ := mul_pos hau (add_pos_of_pos_of_nonneg hlam (by positivity))
  have h1s₁ : 0 < 1 + s₁ := by linarith
  have h1s₂ : 0 < 1 + s₂ := by linarith
  have hrat1 : 1 + P * |u| / (2 * lam) = s₂ / s₁ := by
    dsimp [s₁, s₂]; field_simp [hlam.ne', hau.ne']
  have hrat2 : 1 + P * |u| ^ 2 / (2 * (1 + lam * |u|)) = (1 + s₂) / (1 + s₁) := by
    dsimp [s₁, s₂]; have hd1 : 1 + lam * |u| ≠ 0 := by linarith
    field_simp [hd1, h1s₁.ne']; ring
  rw [vdfapCapacityLowerBoundTwo_def, hrat1, hrat2, Real.log_div hs₂.ne' hs₁.ne',
    Real.log_div h1s₂.ne' h1s₁.ne', vdfapAncillaryH0_eq, vdfapAncillaryH0_eq]
  dsimp [s₁, s₂]
  rw [show -(|u| * lam) = -lam * |u| by ring, show |u| * lam = lam * |u| by ring,
    show |u| * (lam + |u| * P / 2) = (lam + P * |u| / 2) * |u| by ring]; ring

/-- Exact identity between `vdfapCapacityLowerBoundTwo u lam P` and the `d = 2` weak-stability
supremum over `lam' ∈ (0, |u| * P / 2]` for `u ≠ 0`, `lam > 0`, and `0 < P`. -/
theorem vdfapCapacityLowerBoundTwo_eq_sSup {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam)
    (hP : 0 < P) : vdfapCapacityLowerBoundTwo u lam P =
      sSup ((fun lam' : ℝ ↦ shannonDiffEntropy (vdfapPDF 2 u (lam + lam'))) ''
        Set.Ioc 0 (|u| * P / (2 : ℝ))) - shannonDiffEntropy (vdfapPDF 2 u lam) := by
  have hau : 0 < |u| := abs_pos.mpr hu; set lam_max : ℝ := |u| * P / (2 : ℝ)
  have hlam_max : 0 < lam_max := div_pos (mul_pos hau hP) two_pos
  have hsup : sSup ((fun lam' : ℝ ↦ shannonDiffEntropy (vdfapPDF 2 u (lam + lam'))) ''
      Set.Ioc 0 lam_max) = shannonDiffEntropy (vdfapPDF 2 u (lam + lam_max)) := by
    refine IsLUB.csSup_eq ⟨?_, fun _ hb ↦ hb ⟨lam_max, ⟨hlam_max, le_rfl⟩, rfl⟩⟩
      ⟨_, ⟨lam_max, ⟨hlam_max, le_rfl⟩, rfl⟩⟩
    rintro _ ⟨lam', hlam', rfl⟩; dsimp only
    rw [shannonDiffEntropy_vdfapPDF_two_eq_h0 hu (add_pos hlam hlam'.1),
      shannonDiffEntropy_vdfapPDF_two_eq_h0 hu (add_pos hlam hlam_max)]
    linarith [strictMonoOn_vdfapAncillaryH0.monotoneOn (mul_pos hau (add_pos hlam hlam'.1))
      (mul_pos hau (add_pos hlam hlam_max))
      (mul_le_mul_of_nonneg_left (add_le_add_right hlam'.2 lam) hau.le)]
  rw [hsup, shannonDiffEntropy_vdfapPDF_two_eq_h0 hu (add_pos hlam hlam_max),
    shannonDiffEntropy_vdfapPDF_two_eq_h0 hu hlam,
    vdfapCapacityLowerBoundTwo_eq_h0_sub hu hlam hP.le]; dsimp [lam_max]; ring

/-- Attainment of `vdfapCapacityLowerBoundTwo u lam P` as the exact mutual information of the
power-saturating VDFAP input distribution `vdfapMeasure 2 u (|u| * P / 2)`. -/
theorem toReal_channelMutualInfo_vdfapMeasure_achieves_lowerBoundTwo {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    vdfapMeasure 2 u (|u| * P / 2) ∈ vdfapInputConstraintSet 2 P ∧
      (InformationTheory.channelMutualInfo (vdfapMeasure 2 u (|u| * P / 2))
          (vdfapChannelKernel 2 u lam)).toReal = vdfapCapacityLowerBoundTwo u lam P := by
  have hpos : 0 < |u| * P / (2 : ℝ) := div_pos (mul_pos (abs_pos.mpr hu) hP) two_pos
  refine ⟨vdfapMeasure_mem_vdfapInputConstraintSet two_pos hu ⟨hpos, le_rfl⟩, ?_⟩
  rw [toReal_channelMutualInfo_vdfapMeasure 2 hu hlam hpos,
    shannonDiffEntropy_vdfapPDF_two_eq_h0 hu (add_pos hlam hpos),
    shannonDiffEntropy_vdfapPDF_two_eq_h0 hu hlam,
    vdfapCapacityLowerBoundTwo_eq_h0_sub hu hlam hP.le]; ring

/-- **Closed-Form Lower Bound on VDFAP Capacity for `d = 2`**: for `u ≠ 0`, `lam > 0`, and `0 < P`,
`vdfapCapacityLowerBoundTwo u lam P ≤ vdfapCapacity 2 u lam P`. -/
theorem vdfapCapacityLowerBoundTwo_le_vdfapCapacity {u lam P : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    vdfapCapacityLowerBoundTwo u lam P ≤ vdfapCapacity 2 u lam P :=
  vdfapCapacityLowerBoundTwo_eq_sSup hu hlam hP ▸ lowerBound_le_vdfapCapacity two_pos hu hlam hP

/-- **Strict Positivity of the `d = 2` VDFAP Capacity Lower Bound**: for `u ≠ 0`, `lam > 0`, and
`0 < P`, `0 < vdfapCapacityLowerBoundTwo u lam P`. -/
theorem vdfapCapacityLowerBoundTwo_pos {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    0 < vdfapCapacityLowerBoundTwo u lam P := by
  have hau : 0 < |u| := abs_pos.mpr hu
  have hadd : 0 < |u| * P / 2 := div_pos (mul_pos hau hP) two_pos
  rw [vdfapCapacityLowerBoundTwo_eq_h0_sub hu hlam hP.le, sub_pos]
  exact strictMonoOn_vdfapAncillaryH0 (mul_pos hau hlam) (mul_pos hau (add_pos hlam hadd))
    (mul_lt_mul_of_pos_left (lt_add_of_pos_right lam hadd) hau)

/-- Strict positivity `0 < vdfapCapacity 2 u lam P` for `u ≠ 0`, `lam > 0`, and `0 < P`. -/
theorem vdfapCapacity_two_pos {u lam P : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) (hP : 0 < P) :
    0 < vdfapCapacity 2 u lam P :=
  (vdfapCapacityLowerBoundTwo_pos hu hlam hP).trans_le
    (vdfapCapacityLowerBoundTwo_le_vdfapCapacity hu hlam hP)

/-- Monotonicity of VDFAP channel capacity `C^{(d)}(u, λ, P)` with respect to the second-moment
input power budget `P`: for `0 < d`, `u ≠ 0`, `lam > 0`, and `0 ≤ P₁ ≤ P₂`,
`vdfapCapacity d u lam P₁ ≤ vdfapCapacity d u lam P₂`. -/
theorem vdfapCapacity_mono_power {d : ℕ} (hd : 0 < d) {u lam P₁ P₂ : ℝ} (hu : u ≠ 0)
    (hlam : 0 < lam) (hP₁ : 0 ≤ P₁) (hP : P₁ ≤ P₂) :
    vdfapCapacity d u lam P₁ ≤ vdfapCapacity d u lam P₂ := by
  rw [vdfapCapacity_def, vdfapCapacity_def]
  refine csSup_le_csSup (bddAbove_vdfapCapacity_image hd hu hlam P₂)
    ⟨_, ⟨Measure.dirac 0, dirac_zero_mem_vdfapInputConstraintSet d hP₁, rfl⟩⟩
    (Set.image_mono fun μ hμ ↦ ?_)
  obtain ⟨hp, h2, hm⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  exact mem_vdfapInputConstraintSet_iff.mpr ⟨hp, h2, hm.trans hP⟩

/-- Data-processing antitonicity of VDFAP mutual information with respect to transmitter-receiver
separation `lam`: for `u ≠ 0`, `0 < lam₁ ≤ lam₂`, and any input probability measure `μ`,
`channelMutualInfo μ (vdfapChannelKernel d u lam₂) ≤`
`channelMutualInfo μ (vdfapChannelKernel d u lam₁)`. -/
theorem channelMutualInfo_vdfapChannelKernel_anti_distance (d : ℕ) {u lam₁ lam₂ : ℝ}
    (hu : u ≠ 0) (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam₂) ≤
      InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam₁) := by
  rcases eq_or_lt_of_le hlam with rfl | hlt
  · exact le_rfl
  · let Δ : ℝ := lam₂ - lam₁
    have hΔ : 0 < Δ := sub_pos.mpr hlt
    have hsum : lam₁ + Δ = lam₂ := add_sub_cancel lam₁ lam₂
    let κ₁ := vdfapChannelKernel d u lam₁
    let κ₂ := vdfapChannelKernel d u lam₂
    let η := vdfapChannelKernel d u Δ
    have : IsMarkovKernel κ₁ := isMarkovKernel_vdfapChannelKernel d hu hlam₁
    have : IsMarkovKernel κ₂ := isMarkovKernel_vdfapChannelKernel d hu (lt_trans hlam₁ hlt)
    have : IsMarkovKernel η := isMarkovKernel_vdfapChannelKernel d hu hΔ
    have : IsProbabilityMeasure (vdfapMeasure d u lam₁) :=
      isProbabilityMeasure_vdfapMeasure d hu hlam₁
    have : IsProbabilityMeasure (vdfapMeasure d u Δ) :=
      isProbabilityMeasure_vdfapMeasure d hu hΔ
    have : IsProbabilityMeasure (vdfapMeasure d u lam₂) :=
      isProbabilityMeasure_vdfapMeasure d hu (lt_trans hlam₁ hlt)
    have hdeg_meas : ∀ ν : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure ν →
        η ∘ₘ (κ₁ ∘ₘ ν) = κ₂ ∘ₘ ν := fun ν _ ↦ by
      rw [vdfapChannelKernel_comp_eq_conv, vdfapChannelKernel_comp_eq_conv,
        vdfapChannelKernel_comp_eq_conv]
      refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
      rw [charFun_conv, charFun_conv, charFun_conv, mul_assoc, ← charFun_conv,
        vdfapMeasure_conv d hu hlam₁ hΔ, hsum]
    have hdeg_pt : ∀ x, η ∘ₘ (κ₁ x) = κ₂ x := fun x ↦ by
      have h := hdeg_meas (Measure.dirac x) inferInstance
      rwa [Measure.dirac_bind (Kernel.measurable κ₁) x,
        Measure.dirac_bind (Kernel.measurable κ₂) x] at h
    have hdeg_out : η ∘ₘ (κ₁ ∘ₘ μ) = κ₂ ∘ₘ μ := hdeg_meas μ inferInstance
    rw [InformationTheory.channelMutualInfo_eq_lintegral_klDiv μ κ₂,
      InformationTheory.channelMutualInfo_eq_lintegral_klDiv μ κ₁]
    refine lintegral_mono fun x ↦ ?_
    rw [← hdeg_pt x, ← hdeg_out]
    exact InformationTheory.klDiv_comp_right_le (κ₁ x) (κ₁ ∘ₘ μ) η

/-- Antitonicity of VDFAP channel capacity `C^{(d)}(u, λ, P)` with respect to transmitter-receiver
separation `lam`: for `0 < d`, `u ≠ 0`, `0 < lam₁ ≤ lam₂`, and `0 ≤ P`,
`vdfapCapacity d u lam₂ P ≤ vdfapCapacity d u lam₁ P`. -/
theorem vdfapCapacity_anti_distance {d : ℕ} (hd : 0 < d) {u lam₁ lam₂ P : ℝ} (hu : u ≠ 0)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hP : 0 ≤ P) :
    vdfapCapacity d u lam₂ P ≤ vdfapCapacity d u lam₁ P := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  rw [vdfapCapacity_def, vdfapCapacity_def]
  refine csSup_le ⟨_, ⟨Measure.dirac 0, dirac_zero_mem_vdfapInputConstraintSet d hP, rfl⟩⟩ ?_
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨hp, hμ2, _⟩ := mem_vdfapInputConstraintSet_iff.mp hμ
  have hle : (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam₂)).toReal ≤
      (InformationTheory.channelMutualInfo μ (vdfapChannelKernel d u lam₁)).toReal :=
    (ENNReal.toReal_le_toReal
      (channelMutualInfo_vdfapChannelKernel_ne_top d hu hlam₂ hμ2)
      (channelMutualInfo_vdfapChannelKernel_ne_top d hu hlam₁ hμ2)).mpr
      (channelMutualInfo_vdfapChannelKernel_anti_distance d hu hlam₁ hlam μ)
  exact hle.trans (le_csSup (bddAbove_vdfapCapacity_image hd hu hlam₁ P) ⟨μ, hμ, rfl⟩)

/-- Non-vacuity and two-sided capacity sandwich at the normalized operating point
`(u = -1, λ = 1, P = 1)`. -/
theorem vdfapCapacity_two_operating_point_bounds :
    0 < vdfapCapacityLowerBoundTwo (-1) 1 1 ∧
      vdfapCapacityLowerBoundTwo (-1) 1 1 ≤ vdfapCapacity 2 (-1) 1 1 ∧
      vdfapCapacity 2 (-1) 1 1 ≤ vdfapCapacityUpperBoundTwo (-1) 1 1 :=
  ⟨vdfapCapacityLowerBoundTwo_pos (by norm_num) one_pos one_pos,
    vdfapCapacityLowerBoundTwo_le_vdfapCapacity (by norm_num) one_pos one_pos,
    vdfapCapacity_two_le_upperBoundTwo (by norm_num) one_pos zero_le_one⟩

end LowerBound

end Papers.arxiv_2306_08353
end

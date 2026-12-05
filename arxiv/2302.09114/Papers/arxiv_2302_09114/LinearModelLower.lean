module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Sypherd, Nathan Stromberg, Richard
   Nock, Visar Berisha, Lalitha Sankar, "Smoothly Giving up: Robustness for Simple Models",
   arXiv:2302.09114 (v1), https://arxiv.org/abs/2302.09114v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ConditionalProbability
public import Papers.arxiv_2302_09114.LinearModelUpper

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Uniform Lower Bounds for Linear Models

Formalization of Section 4 (`Theorem \ref{thm:lowerbound}`, `\eqref{eq:lowerboundassumps0}`–%
`\eqref{eq:cerainlowerbound}`), Appendix A.3 (`\ref{appendix:uniformlowerbound}`,
`\eqref{eq:lowerboundupperbound}`–`\eqref{eq:lowerboundmonotonictyassumption}`) of Tyler Sypherd,
Nathan Stromberg, Richard Nock, Visar Berisha, and Lalitha Sankar, *Smoothly Giving up: Robustness
for Simple Models* (`arXiv:2302.09114v1`):

1. **Skew-symmetric class-conditional decomposition**: `IsSkewSymmetricClassCond`, impossibility of
   $X^{[1]}, X^{[-1]} \in [0, 1]^d$ when $\mathbb{E}[X^{[1]}] \neq \mathbf{0}$
   (`not_mem_Icc_of_skewSymmetric_mean_ne_zero`), `skewSymmNoisyGrad`, and
   `noisyAlphaRiskGrad_eq_skewSymmNoisyGrad`.
2. **Coefficient $\chi = C_{p, r\sqrt{d}, \alpha}$ and strict monotonicity**: `chiCoeff`, closed
   forms
   (`chiCoeff_one`, `chiCoeff_top`, `chiCoeff_ofReal`), `SmallRadiusAlphaCond`,
   `strictMonoOn_chiCoeff`, and `abs_chiIntegrand_le_chiCoeff`.
3. **Uniform gradient lower bound and errata disproofs**: three errata disproofs for
   `Theorem \ref{thm:lowerbound}`, repaired bounds (`theorem_3_repaired_lower_bound`,
   `theorem_3_repaired_lower_bound_cond`), and witnesses (`theorem_3_nonvacuity_witness`,
   `theorem_3_cond_nonvacuity_witness`).

## Main declarations

- `IsSkewSymmetricClassCond`, `IsSkewSymmetricClassCond_def`, `IsSkewSymmetricClassCond.symm`,
  `not_mem_Icc_of_skewSymmetric_mean_ne_zero`, `skewSymmNoisyGrad`, `skewSymmNoisyGrad_def`,
  `noisyAlphaRiskGrad_eq_skewSymmNoisyGrad`.
- `chiCoeff`, `chiCoeff_def`, `chiCoeff_one`, `chiCoeff_top`, `chiCoeff_ofReal`,
  `SmallRadiusAlphaCond`, `SmallRadiusAlphaCond_def`, `strictMonoOn_chiCoeff`,
  `abs_chiIntegrand_le_chiCoeff`.
- `chiTypo`, `chiTypo_def`, `theorem_3_erratum_missing_one_sub_two_p`,
  `theorem_3_erratum_typo_chi_not_monotone`, `theorem_3_erratum_typo_chi_two_lt_one_witness`,
  `theorem_3_erratum_typo_chi_smallRadius_witness`, `theorem_3_erratum_unbounded_support_fails`.
- `theorem_3_repaired_lower_bound`, `theorem_3_repaired_lower_bound_cond`,
  `theorem_3_nonvacuity_witness`, `theorem_3_cond_nonvacuity_witness`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09114v1`):

- Section 4 (`Theorem \ref{thm:lowerbound}`) & Appendix A.3 (`\ref{appendix:uniformlowerbound}`):
  `IsSkewSymmetricClassCond`, `not_mem_Icc_of_skewSymmetric_mean_ne_zero`, `skewSymmNoisyGrad`,
  `noisyAlphaRiskGrad_eq_skewSymmNoisyGrad`, `chiCoeff`, `SmallRadiusAlphaCond`,
  `strictMonoOn_chiCoeff`, `abs_chiIntegrand_le_chiCoeff`, `theorem_3_repaired_lower_bound`,
  `theorem_3_repaired_lower_bound_cond`, `theorem_3_nonvacuity_witness`,
  `theorem_3_cond_nonvacuity_witness`.

## Formalization Notes

Three formal discrepancies occur in `Theorem \ref{thm:lowerbound}`
(`\eqref{eq:lowerboundassumps0}`–`\eqref{eq:cerainlowerbound}`) and Appendix A.3
(`arXiv:2302.09114v1`):

1. **Missing $(1 - 2p)$ factor on $\|\mathbb{E}[X^{[1]}]\|_2$ in `\eqref{eq:lowerboundresult}`**:
   Appendix A.3 (lines 2029–2030) splits $-1 = -p - (1 - p)$ and factors
   $-(1 - p)(\cdots - 1)$ with a sign flip; the true identity
   $p(A - 1) - (1 - p)(B - 1) = pA - (1 - p)B + (1 - 2p)$ yields
   $(1 - 2p)\|\mathbb{E}[X^{[1]}]\|_2$ in `\eqref{eq:lowerboundresult}` and removes $(1 - 2p)$ from
   `\eqref{eq:lowerboundassumps0}` (`theorem_3_erratum_missing_one_sub_two_p`,
   `theorem_3_repaired_lower_bound`).
2. **Sign omission in `\eqref{eq:cerainlowerbound}` for $\alpha \in (1, \infty)$**:
   Line 712 omits the negation inside the first sigmoid argument (`chiTypo`), causing a downward
   jump at $\alpha = 1^+$ and failing monotonicity for every $p > 0$ and $x > 0$
   (`theorem_3_erratum_typo_chi_not_monotone`, `theorem_3_erratum_typo_chi_two_lt_one_witness`,
   `theorem_3_erratum_typo_chi_smallRadius_witness`); Appendix A.3 `\eqref{eq:lowerboundcera}`
   (`chiCoeff`) restores strict monotonicity (`strictMonoOn_chiCoeff`).
3. **Unstated feature norm bound and $[0, 1]^d$ incompatibility with skew-symmetry**:
   Section 4 assumes $X \in [0, 1]^d$, which cannot hold for both classes under skew-symmetry and
   $\mathbb{E}[X^{[1]}] \neq \mathbf{0}$ (`not_mem_Icc_of_skewSymmetric_mean_ne_zero`), while
   `Theorem \ref{thm:lowerbound}` omits $\|X^{[1]}\|_2 \le \sqrt{d}$, without which even the
   repaired lower bound fails (`theorem_3_erratum_unbounded_support_fails`). Including
   $\|X^{[1]}\|_2 \le \sqrt{d}$ a.s. yields a sound theorem under standard Lean axioms
   (`theorem_3_repaired_lower_bound`, `theorem_3_nonvacuity_witness`).
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2302_09114

/-! ### Skew-symmetric class-conditional decomposition and conditioning bridge -/

section SkewSymmetricDecomposition

/-- Skew-symmetric class-conditional distribution condition $X_1 \stackrel{\mathrm{d}}{=} -X_2$
between random vectors `X₁` under `μ₁` and `X₂` under `μ₂`. -/
def IsSkewSymmetricClassCond {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} (μ₁ : Measure Ω₁) (X₁ : Ω₁ → EuclideanSpace ℝ (Fin d))
    (μ₂ : Measure Ω₂) (X₂ : Ω₂ → EuclideanSpace ℝ (Fin d)) : Prop :=
  Measure.map X₁ μ₁ = Measure.map (fun ω ↦ -X₂ ω) μ₂

/-- Definitional expansion of `IsSkewSymmetricClassCond`. -/
theorem IsSkewSymmetricClassCond_def {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} (μ₁ : Measure Ω₁) (X₁ : Ω₁ → EuclideanSpace ℝ (Fin d))
    (μ₂ : Measure Ω₂) (X₂ : Ω₂ → EuclideanSpace ℝ (Fin d)) :
    IsSkewSymmetricClassCond μ₁ X₁ μ₂ X₂ ↔
      Measure.map X₁ μ₁ = Measure.map (fun ω ↦ -X₂ ω) μ₂ := by
  rfl

/-- Symmetry of `IsSkewSymmetricClassCond` for a.e.-measurable random vectors. -/
theorem IsSkewSymmetricClassCond.symm {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {d : ℕ} {μ₁ : Measure Ω₁} {X₁ : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {μ₂ : Measure Ω₂} {X₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hX₁ : AEMeasurable X₁ μ₁) (hX₂ : AEMeasurable X₂ μ₂)
    (hskew : IsSkewSymmetricClassCond μ₁ X₁ μ₂ X₂) :
    IsSkewSymmetricClassCond μ₂ X₂ μ₁ X₁ := by
  rw [IsSkewSymmetricClassCond_def] at hskew ⊢
  have hX₂_neg : AEMeasurable (fun ω ↦ -X₂ ω) μ₂ := hX₂.neg
  have hmap := congrArg (Measure.map (Neg.neg : EuclideanSpace ℝ (Fin d) → _)) hskew
  rw [AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX₁,
    AEMeasurable.map_map_of_aemeasurable measurable_neg.aemeasurable hX₂_neg] at hmap
  simpa [Function.comp_def] using hmap.symm

/-- If $X_1 \stackrel{\mathrm{d}}{=} -X_2$ with $\mathbb{E}[X_1] \neq \mathbf{0}$ and
$X_1 \in [0, 1]^d$ almost surely, then $X_2$ cannot also satisfy $X_2 \in [0, 1]^d$ almost
surely. -/
theorem not_mem_Icc_of_skewSymmetric_mean_ne_zero
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {d : ℕ}
    {μ₁ : Measure Ω₁} {X₁ : Ω₁ → EuclideanSpace ℝ (Fin d)}
    {μ₂ : Measure Ω₂} {X₂ : Ω₂ → EuclideanSpace ℝ (Fin d)}
    (hskew : IsSkewSymmetricClassCond μ₁ X₁ μ₂ X₂)
    (hX₁_int : Integrable X₁ μ₁) (hX₂_meas : AEMeasurable X₂ μ₂)
    (hmean : ∫ ω, X₁ ω ∂μ₁ ≠ 0)
    (hX₁_mem : ∀ᵐ ω ∂μ₁, ∀ i : Fin d, X₁ ω i ∈ Set.Icc 0 1) :
    ¬ ∀ᵐ ω ∂μ₂, ∀ i : Fin d, X₂ ω i ∈ Set.Icc 0 1 := by
  intro hX₂_mem
  let S : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i : Fin d, x i ∈ Set.Icc (-1) 0}
  have hS_meas : MeasurableSet S := by
    have hEq : S = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1) 0 := by
      ext x; simp [S]
    rw [hEq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i).measurable
  have h_ae_neg : ∀ᵐ ω ∂μ₂, (-X₂ ω) ∈ S := by
    filter_upwards [hX₂_mem] with ω hω i
    have h01 := hω i
    simp only [PiLp.neg_apply, Set.mem_Icc] at h01 ⊢
    exact ⟨by linarith [h01.2], by linarith [h01.1]⟩
  have hX₁_nonpos : ∀ᵐ ω ∂μ₁, X₁ ω ∈ S :=
    ae_of_ae_map hX₁_int.aestronglyMeasurable.aemeasurable
      (hskew ▸ (ae_map_iff hX₂_meas.neg hS_meas).mpr h_ae_neg)
  have hX₁_zero : X₁ =ᵐ[μ₁] 0 := by
    filter_upwards [hX₁_mem, hX₁_nonpos] with ω hω1 hω2
    ext i
    have hi1 := hω1 i
    have hi2 := hω2 i
    simp only [Set.mem_Icc] at hi1 hi2
    change (X₁ ω) i = 0
    linarith [hi1.1, hi2.2]
  exact hmean ((integral_congr_ae hX₁_zero).trans (by simp))

/-- Positive-class conditional gradient formula for the noisy $\alpha$-risk under a skew-symmetric
data distribution. -/
noncomputable def skewSymmNoisyGrad {Ω₁ : Type*} [MeasurableSpace Ω₁] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ₁ : Measure Ω₁) (X₁ : Ω₁ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∫ ω, (p * Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (X₁ ω) θ) -
    (1 - p) * Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (-X₁ ω) θ)) • X₁ ω ∂μ₁

/-- Definitional expansion of `skewSymmNoisyGrad`. -/
theorem skewSymmNoisyGrad_def {Ω₁ : Type*} [MeasurableSpace Ω₁] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) (μ₁ : Measure Ω₁) (X₁ : Ω₁ → EuclideanSpace ℝ (Fin d))
    (θ : EuclideanSpace ℝ (Fin d)) :
    skewSymmNoisyGrad α p μ₁ X₁ θ =
      ∫ ω, (p * Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (inner ℝ (X₁ ω) θ) -
        (1 - p) * Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (inner ℝ (-X₁ ω) θ)) • X₁ ω ∂μ₁ := by
  rfl

private lemma continuous_skewIntegrand {d : ℕ} (α : ℝ≥0∞) (p : ℝ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      (p * Real.sigmoid (inner ℝ (-x) θ) ^ (1 - α⁻¹.toReal) * Real.sigmoid (inner ℝ x θ) -
        (1 - p) * Real.sigmoid (inner ℝ x θ) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (inner ℝ (-x) θ)) • x) := by
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sigmoid (inner ℝ x θ)) :=
    continuous_sigmoid.comp (continuous_id.inner continuous_const)
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ Real.sigmoid (inner ℝ (-x) θ)) :=
    continuous_sigmoid.comp (continuous_neg.inner continuous_const)
  have hp1 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sigmoid (inner ℝ (-x) θ) ^ (1 - α⁻¹.toReal)) :=
    h2.rpow_const fun _ ↦ Or.inl (Real.sigmoid_pos _).ne'
  have hp2 : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      Real.sigmoid (inner ℝ x θ) ^ (1 - α⁻¹.toReal)) :=
    h1.rpow_const fun _ ↦ Or.inl (Real.sigmoid_pos _).ne'
  exact (((continuous_const.mul hp1).mul h1).sub
    ((continuous_const.mul hp2).mul h2)).smul continuous_id

private lemma integrable_noisyGradIntegrand {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω)) μ := by
  have hcont_deriv : Continuous (ProbabilityTheory.marginAlphaLossDeriv α) :=
    continuous_iff_continuousAt.mpr fun z ↦
      (ProbabilityTheory.hasDerivAt_marginAlphaLossDeriv α z).continuousAt
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(Real.sqrt d * ‖θ‖))
    (b := Real.sqrt d * ‖θ‖)).exists_bound_of_continuousOn hcont_deriv.continuousOn
  have hinner (ϑ : EuclideanSpace ℝ (Fin d)) :
      AEStronglyMeasurable (fun ω ↦ inner ℝ (Y ω • X ω) ϑ) μ :=
    (continuous_id.inner continuous_const).comp_aestronglyMeasurable
      (hY_meas.aestronglyMeasurable.smul hX_meas.aestronglyMeasurable)
  have hmeas : AEStronglyMeasurable (fun ω ↦
      ((1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
        p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) •
        (Y ω • X ω)) μ := by
    have h2 : AEStronglyMeasurable (fun ω ↦
        ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)) μ := by
      simpa only [inner_neg_left, ← inner_neg_right] using
        hcont_deriv.comp_aestronglyMeasurable (hinner (-θ))
    exact (((hcont_deriv.comp_aestronglyMeasurable (hinner θ)).const_mul (1 - p)).sub
      (h2.const_mul p)).smul (hY_meas.aestronglyMeasurable.smul hX_meas.aestronglyMeasurable)
  refine (integrable_const ((|1 - p| + |p|) * max C 0 * Real.sqrt d)).mono' hmeas ?_
  filter_upwards [hX_norm] with ω hω
  have hy1 : |Y ω| = 1 := by rcases hY_pm ω with h | h <;> rw [h] <;> norm_num
  have hyx_norm : ‖Y ω • X ω‖ ≤ Real.sqrt d := by
    rw [norm_smul, Real.norm_eq_abs, hy1, one_mul]; exact hω
  have h_in (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ ≤ Real.sqrt d) :
      |ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ u θ)| ≤ max C 0 := by
    have hmem : inner ℝ u θ ∈ Set.Icc (-(Real.sqrt d * ‖θ‖)) (Real.sqrt d * ‖θ‖) := by
      rw [Set.mem_Icc, ← abs_le, ← Real.norm_eq_abs]
      exact (norm_inner_le_norm u θ).trans (mul_le_mul_of_nonneg_right hu (norm_nonneg θ))
    exact (hC _ hmem).trans (le_max_left C 0)
  have hb1 := h_in (Y ω • X ω) hyx_norm
  have hb2 := h_in (-(Y ω • X ω)) (by simpa [norm_neg] using hyx_norm)
  rw [norm_smul, Real.norm_eq_abs]
  have hscal : |(1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
      p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)| ≤
      (|1 - p| + |p|) * max C 0 := by
    calc
      |(1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ) -
          p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)| ≤
        |(1 - p) * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ)| +
          |p * ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)| :=
        abs_sub _ _
      _ = |1 - p| * |ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (Y ω • X ω) θ)| +
          |p| * |ProbabilityTheory.marginAlphaLossDeriv α (inner ℝ (-(Y ω • X ω)) θ)| := by
        rw [abs_mul, abs_mul]
      _ ≤ |1 - p| * max C 0 + |p| * max C 0 := by gcongr
      _ = (|1 - p| + |p|) * max C 0 := by ring
  exact mul_le_mul hscal hyx_norm (norm_nonneg _) (by positivity)

/-- Conditioning reduction on a joint probability space: when the class conditionals
$X \mid (Y = 1)$ and $X \mid (Y = -1)$ are skew-symmetric, `noisyAlphaRiskGrad` equals
`skewSymmNoisyGrad` over the positive-class conditional measure `μ[|Y ⁻¹' {1}]`. -/
theorem noisyAlphaRiskGrad_eq_skewSymmNoisyGrad
    {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (α : ℝ≥0∞) (p : ℝ) {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (hpos₁ : 0 < μ.real (Y ⁻¹' {1})) (hpos₂ : 0 < μ.real (Y ⁻¹' {-1}))
    (hskew : IsSkewSymmetricClassCond (μ[|Y ⁻¹' {1}]) X (μ[|Y ⁻¹' {-1}]) X)
    (θ : EuclideanSpace ℝ (Fin d)) :
    noisyAlphaRiskGrad α p μ X Y θ = skewSymmNoisyGrad α p (μ[|Y ⁻¹' {1}]) X θ := by
  let s₁ : Set Ω := Y ⁻¹' {1}
  let s₂ : Set Ω := Y ⁻¹' {-1}
  have hs₁ : MeasurableSet s₁ := hY_meas (MeasurableSet.singleton 1)
  have hs₂ : MeasurableSet s₂ := hY_meas (MeasurableSet.singleton (-1))
  have hdisj : Disjoint s₁ s₂ := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [s₁, s₂, Set.mem_preimage, Set.mem_singleton_iff] at h1 h2; linarith
  have huniv : s₁ ∪ s₂ = Set.univ := Set.eq_univ_iff_forall.mpr fun ω ↦ by
    simpa [s₁, s₂] using hY_pm ω
  let F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
    (p * Real.sigmoid (inner ℝ (-x) θ) ^ (1 - α⁻¹.toReal) * Real.sigmoid (inner ℝ x θ) -
      (1 - p) * Real.sigmoid (inner ℝ x θ) ^ (1 - α⁻¹.toReal) *
        Real.sigmoid (inner ℝ (-x) θ)) • x
  have hg_int := integrable_noisyGradIntegrand α p hX_meas hX_norm hY_meas hY_pm θ
  have hsplit : noisyAlphaRiskGrad α p μ X Y θ =
      (∫ ω in s₁, F (X ω) ∂μ) + ∫ ω in s₂, F (-X ω) ∂μ := by
    rw [noisyAlphaRiskGrad_def, ← setIntegral_univ, ← huniv,
      setIntegral_union hdisj hs₂ hg_int.integrableOn hg_int.integrableOn]
    congr 1
    · refine setIntegral_congr_fun hs₁ fun ω (hy : Y ω = 1) ↦ ?_
      dsimp only [F]
      simp only [hy, one_smul, ProbabilityTheory.marginAlphaLossDeriv_def, inner_neg_left, neg_neg]
      congr 1; ring
    · refine setIntegral_congr_fun hs₂ fun ω (hy : Y ω = -1) ↦ ?_
      dsimp only [F]
      rw [hy, neg_one_smul]
      simp only [ProbabilityTheory.marginAlphaLossDeriv_def, inner_neg_left, neg_neg]
      congr 1; ring
  have h_cond₁ : ∫ ω in s₁, F (X ω) ∂μ = μ.real s₁ • ∫ ω, F (X ω) ∂(μ[|s₁]) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
      smul_smul, mul_inv_cancel₀ hpos₁.ne', one_smul]
  have h_cond₂ : ∫ ω in s₂, F (-X ω) ∂μ = μ.real s₂ • ∫ ω, F (-X ω) ∂(μ[|s₂]) := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← Measure.real_def,
      smul_smul, mul_inv_cancel₀ hpos₂.ne', one_smul]
  have hF_cont : Continuous F := continuous_skewIntegrand α p θ
  have hX₁_meas : AEMeasurable X (μ[|s₁]) :=
    hX_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous
  have hX₂_meas : AEMeasurable (fun ω ↦ -X ω) (μ[|s₂]) :=
    (hX_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous).neg
  have h_skew_int : ∫ ω, F (-X ω) ∂(μ[|s₂]) = ∫ ω, F (X ω) ∂(μ[|s₁]) := by
    rw [← integral_map hX₂_meas hF_cont.aestronglyMeasurable, ← hskew,
      integral_map hX₁_meas hF_cont.aestronglyMeasurable]
  have hsum_real : μ.real s₁ + μ.real s₂ = 1 := by
    rw [← measureReal_union hdisj hs₂, huniv, probReal_univ]
  rw [hsplit, h_cond₁, h_cond₂, h_skew_int, ← add_smul, hsum_real, one_smul,
    skewSymmNoisyGrad_def]

end SkewSymmetricDecomposition

/-! ### Lower-bound coefficient function and monotonicity -/

section ChiCoefficient

/-- The lower-bound error coefficient
`χ = C_{p, x, α} := p (σ(-x)^{1 - 1/α} σ(x) - 1) - (1 - p) (σ(x)^{1 - 1/α} σ(-x) - 1)`. -/
noncomputable def chiCoeff (p x : ℝ) (α : ℝ≥0∞) : ℝ :=
  p * (Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid x - 1) -
    (1 - p) * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1)

/-- Definitional expansion of `chiCoeff`. -/
theorem chiCoeff_def (p x : ℝ) (α : ℝ≥0∞) :
    chiCoeff p x α =
      p * (Real.sigmoid (-x) ^ (1 - α⁻¹.toReal) * Real.sigmoid x - 1) -
        (1 - p) * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1) := by
  rfl

/-- Closed form of `chiCoeff` at $\alpha = 1$: `Real.sigmoid x - p`. -/
@[simp, grind =]
theorem chiCoeff_one (p x : ℝ) : chiCoeff p x 1 = Real.sigmoid x - p := by
  rw [chiCoeff_def]
  simp only [inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero, one_mul, Real.sigmoid_neg]
  ring

/-- Closed form of `chiCoeff` at $\alpha = \top$: `(1 - 2 * p) * (1 - deriv Real.sigmoid x)`. -/
@[simp, grind =]
theorem chiCoeff_top (p x : ℝ) :
    chiCoeff p x ⊤ = (1 - 2 * p) * (1 - deriv Real.sigmoid x) := by
  rw [chiCoeff_def, Real.deriv_sigmoid]
  simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_one, Real.sigmoid_neg]
  ring

/-- Closed form of `chiCoeff` at finite positive $\alpha = \mathrm{ENNReal.ofReal}\;a$. -/
theorem chiCoeff_ofReal {p x a : ℝ} (ha : 0 < a) :
    chiCoeff p x (ENNReal.ofReal a) =
      p * (Real.sigmoid (-x) ^ (1 - a⁻¹) * Real.sigmoid x - 1) -
        (1 - p) * (Real.sigmoid x ^ (1 - a⁻¹) * Real.sigmoid (-x) - 1) := by
  rw [chiCoeff_def, ENNReal.toReal_inv, ENNReal.toReal_ofReal ha.le]

/-- Small-radius condition guaranteeing strict monotonicity of `chiCoeff` in
$\alpha \in [1, \infty]$: for all $\alpha \in [1, \infty]$,
$e^{r \sqrt{d} / \alpha} \log(e^{r \sqrt{d}} + 1) < (p^{-1} - 1) \log(e^{-r \sqrt{d}} + 1)$. -/
def SmallRadiusAlphaCond (p r : ℝ) (d : ℕ) : Prop :=
  ∀ α ∈ Set.Ici (1 : ℝ≥0∞),
    Real.exp (r * Real.sqrt d * α⁻¹.toReal) * Real.log (Real.exp (r * Real.sqrt d) + 1) <
      (p⁻¹ - 1) * Real.log (Real.exp (-(r * Real.sqrt d)) + 1)

/-- Definitional expansion of `SmallRadiusAlphaCond`. -/
theorem SmallRadiusAlphaCond_def (p r : ℝ) (d : ℕ) :
    SmallRadiusAlphaCond p r d ↔
      ∀ α ∈ Set.Ici (1 : ℝ≥0∞),
        Real.exp (r * Real.sqrt d * α⁻¹.toReal) * Real.log (Real.exp (r * Real.sqrt d) + 1) <
          (p⁻¹ - 1) * Real.log (Real.exp (-(r * Real.sqrt d)) + 1) := by
  rfl

private lemma exp_lt_inv_sub_one_of_smallRadiusAlphaCond {d : ℕ} (hd : 0 < d) {r p : ℝ}
    (hr : 0 < r) (hsmall : SmallRadiusAlphaCond p r d) :
    Real.exp (r * Real.sqrt d) < p⁻¹ - 1 := by
  let M := r * Real.sqrt d
  have hM : 0 < M := mul_pos hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have h1 := hsmall 1 (Set.mem_Ici.mpr le_rfl)
  simp only [inv_one, ENNReal.toReal_one, mul_one] at h1
  have hlog_neg_pos : 0 < Real.log (Real.exp (-M) + 1) :=
    Real.log_pos (by linarith [Real.exp_pos (-M)])
  have hlog_lt : Real.log (Real.exp (-M) + 1) < Real.log (Real.exp M + 1) :=
    Real.log_lt_log (by positivity) (by linarith [Real.exp_lt_exp.mpr (by linarith : -M < M)])
  exact lt_of_mul_lt_mul_right ((mul_lt_mul_of_pos_left hlog_lt (Real.exp_pos M)).trans h1)
    hlog_neg_pos.le

private lemma exponent_strictMonoOn :
    StrictMonoOn (fun α : ℝ≥0∞ ↦ 1 - α⁻¹.toReal) (Set.Ici 1) := by
  intro α₁ hα₁ α₂ _ hlt
  dsimp only
  rcases eq_or_ne α₂ ⊤ with rfl | htop₂
  · have ha₁ : 0 < α₁.toReal :=
      ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hα₁).ne' hlt.ne_top
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, ENNReal.toReal_inv]
    linarith [inv_pos.mpr ha₁]
  · have htop₁ : α₁ ≠ ⊤ := (hlt.trans_le le_top).ne_top
    have ha₁ : 0 < α₁.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hα₁).ne' htop₁
    have htoReal_lt : α₁.toReal < α₂.toReal := (ENNReal.toReal_lt_toReal htop₁ htop₂).mpr hlt
    rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
    linarith [inv_strictAnti₀ ha₁ htoReal_lt]

private lemma exponent_mem_Icc {α : ℝ≥0∞} (hα : 1 ≤ α) :
    1 - α⁻¹.toReal ∈ Set.Icc (0 : ℝ) 1 := by
  rcases eq_or_ne α ⊤ with rfl | htop
  · simp
  · have ha₁ : 1 ≤ α.toReal := by simpa using ENNReal.toReal_mono htop hα
    rw [Set.mem_Icc, ENNReal.toReal_inv]
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ ha₁),
      sub_le_self 1 (inv_nonneg.mpr (zero_le_one.trans ha₁))⟩

private lemma sigmoid_eq_sigmoid_neg_mul_exp (z : ℝ) :
    Real.sigmoid z = Real.sigmoid (-z) * Real.exp z := by
  calc
    Real.sigmoid z = Real.sigmoid z * (Real.exp (-z) * Real.exp z) := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = Real.sigmoid (-z) * Real.exp z := by rw [← mul_assoc, Real.sigmoid_mul_rexp_neg]

private lemma log_sigmoid_neg_eq (M : ℝ) :
    Real.log (Real.sigmoid (-M)) = -Real.log (Real.exp M + 1) := by
  rw [Real.sigmoid_def, neg_neg, Real.log_inv, add_comm]

private lemma log_sigmoid_eq (M : ℝ) :
    Real.log (Real.sigmoid M) = -Real.log (Real.exp (-M) + 1) := by
  rw [Real.sigmoid_def, Real.log_inv, add_comm]

/-- Under $0 < p < 1/2$, $d > 0$, $r > 0$, and `SmallRadiusAlphaCond p r d`, the coefficient
`α ↦ chiCoeff p (r * Real.sqrt d) α` is strictly increasing on $[1, \infty]$. -/
theorem strictMonoOn_chiCoeff {d : ℕ} (hd : 0 < d) {r p : ℝ}
    (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1 / 2) (hsmall : SmallRadiusAlphaCond p r d) :
    StrictMonoOn (chiCoeff p (r * Real.sqrt d)) (Set.Ici 1) := by
  let M := r * Real.sqrt d
  have hM : 0 < M := mul_pos hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  let g : ℝ → ℝ := fun q ↦
    p * (Real.sigmoid (-M) ^ q * Real.sigmoid M - 1) -
      (1 - p) * (Real.sigmoid M ^ q * Real.sigmoid (-M) - 1)
  have h1 := hsmall 1 (Set.mem_Ici.mpr le_rfl)
  simp only [inv_one, ENNReal.toReal_one, mul_one] at h1
  have hlog_pos : 0 < Real.log (Real.exp M + 1) := Real.log_pos (by linarith [Real.exp_pos M])
  have hg_deriv (q : ℝ) :
      HasDerivAt g (p * (Real.sigmoid (-M) ^ q * Real.log (Real.sigmoid (-M)) * Real.sigmoid M) -
        (1 - p) * (Real.sigmoid M ^ q * Real.log (Real.sigmoid M) * Real.sigmoid (-M))) q :=
    ((((Real.hasStrictDerivAt_const_rpow (Real.sigmoid_pos (-M)) q).hasDerivAt.mul_const
        (Real.sigmoid M)).sub_const 1).const_mul p).sub
      ((((Real.hasStrictDerivAt_const_rpow (Real.sigmoid_pos M) q).hasDerivAt.mul_const
        (Real.sigmoid (-M))).sub_const 1).const_mul (1 - p))
  have hg_strictMono : StrictMonoOn g (Set.Icc 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1)
      (continuous_iff_continuousAt.mpr fun q ↦ (hg_deriv q).continuousAt).continuousOn
      fun q hq ↦ ?_
    rw [interior_Icc] at hq
    rw [(hg_deriv q).deriv, log_sigmoid_neg_eq, log_sigmoid_eq]
    have hsig_eq : Real.sigmoid M = Real.sigmoid (-M) * Real.exp M :=
      sigmoid_eq_sigmoid_neg_mul_exp M
    have hrpow_eq : Real.sigmoid M ^ q = Real.sigmoid (-M) ^ q * Real.exp (M * q) := by
      rw [hsig_eq, Real.mul_rpow (Real.sigmoid_pos (-M)).le (Real.exp_pos M).le, ← Real.exp_mul M q]
    have hexp_split : Real.exp M = Real.exp (M * q) * Real.exp (M * (1 - q)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hsig_split :
        Real.sigmoid M = Real.sigmoid (-M) * (Real.exp (M * q) * Real.exp (M * (1 - q))) := by
      rw [hsig_eq, hexp_split]
    have hfac :
        p * (Real.sigmoid (-M) ^ q * (-Real.log (Real.exp M + 1)) * Real.sigmoid M) -
            (1 - p) * (Real.sigmoid M ^ q * (-Real.log (Real.exp (-M) + 1)) *
              Real.sigmoid (-M)) =
          p * Real.sigmoid (-M) ^ q * Real.sigmoid (-M) * Real.exp (M * q) *
            ((p⁻¹ - 1) * Real.log (Real.exp (-M) + 1) -
              Real.exp (M * (1 - q)) * Real.log (Real.exp M + 1)) := by
      rw [hrpow_eq]; nth_rw 1 [hsig_split]; field_simp [hp0.ne']; ring
    rw [hfac]
    have hpos_pref : 0 < p * Real.sigmoid (-M) ^ q * Real.sigmoid (-M) * Real.exp (M * q) := by
      have hspos : 0 < Real.sigmoid (-M) := Real.sigmoid_pos (-M); positivity
    have hpos_br : 0 < (p⁻¹ - 1) * Real.log (Real.exp (-M) + 1) -
        Real.exp (M * (1 - q)) * Real.log (Real.exp M + 1) := by
      have hmul_le := mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [hq.1, hM] : M * (1 - q) ≤ M)) hlog_pos.le
      linarith
    exact mul_pos hpos_pref hpos_br
  intro α₁ hα₁ α₂ hα₂ hlt
  exact hg_strictMono (exponent_mem_Icc hα₁) (exponent_mem_Icc hα₂)
    (exponent_strictMonoOn hα₁ hα₂ hlt)

private lemma lt_sigmoid_neg_of_exp_lt {p M : ℝ} (hexp : Real.exp M < p⁻¹ - 1) :
    p < Real.sigmoid (-M) := by
  have hpos : 0 < 1 + Real.exp M := by positivity
  simpa [Real.sigmoid_def, inv_inv] using inv_strictAnti₀ hpos (by linarith : 1 + Real.exp M < p⁻¹)

private lemma chiIntegrand_nonneg_of_nonpos {p M q z : ℝ}
    (hp0 : 0 < p) (hexp : Real.exp M < p⁻¹ - 1)
    (hq0 : 0 ≤ q) (hzM : -M ≤ z) (hz0 : z ≤ 0) :
    0 ≤ p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1) := by
  let a := Real.sigmoid (-z); let b := Real.sigmoid z
  have ha0 : 0 < a := Real.sigmoid_pos (-z); have hb0 : 0 < b := Real.sigmoid_pos z
  have hab1 : a + b = 1 := by simp only [a, b, Real.sigmoid_neg]; ring
  have hba : b ≤ a := Real.sigmoid_le (by linarith)
  have hp_lt_b : p < b := (lt_sigmoid_neg_of_exp_lt hexp).trans_le (Real.sigmoid_le hzM)
  have ha_lt_1mp : a < 1 - p := by linarith
  have hbqa : b ^ q * a < 1 :=
    by nlinarith [Real.rpow_le_one hb0.le (Real.sigmoid_le_one z) hq0, Real.sigmoid_lt_one (-z)]
  have haqb : a ^ q * b < 1 :=
    by nlinarith [Real.rpow_le_one ha0.le (Real.sigmoid_le_one (-z)) hq0, Real.sigmoid_lt_one z]
  have hpow_le : b ^ q ≤ a ^ q := Real.rpow_le_rpow hb0.le hba hq0
  have haq_le_one : a ^ q ≤ 1 := Real.rpow_le_one ha0.le (Real.sigmoid_le_one (-z)) hq0
  have hcore : 0 ≤ a * (1 - b ^ q * a) - b * (1 - a ^ q * b) := by
    have hid : a * (1 - b ^ q * a) - b * (1 - a ^ q * b) =
        a ^ 2 * (1 - b ^ q) - b ^ 2 * (1 - a ^ q) := by
      calc a * (1 - b ^ q * a) - b * (1 - a ^ q * b) =
            (a - b) * (a + b) - a ^ 2 * b ^ q + b ^ 2 * a ^ q := by rw [hab1]; ring
        _ = _ := by ring
    rw [hid]
    linarith [mul_le_mul (by nlinarith : b ^ 2 ≤ a ^ 2) (by linarith : 1 - a ^ q ≤ 1 - b ^ q)
      (by linarith) (sq_nonneg a)]
  have hcomp : a * (1 - b ^ q * a) - b * (1 - a ^ q * b) ≤
      (1 - p) * (1 - b ^ q * a) - p * (1 - a ^ q * b) :=
    by linarith [mul_le_mul_of_nonneg_right ha_lt_1mp.le (by linarith : 0 ≤ 1 - b ^ q * a),
      mul_le_mul_of_nonneg_right hp_lt_b.le (by linarith : 0 ≤ 1 - a ^ q * b)]
  have heq : p * (a ^ q * b - 1) - (1 - p) * (b ^ q * a - 1) =
      (1 - p) * (1 - b ^ q * a) - p * (1 - a ^ q * b) := by ring
  rw [heq]; exact hcore.trans hcomp

private lemma chiIntegrand_neg_le_pos {p q z : ℝ} (hz : 0 ≤ z) (hq1 : q ≤ 1) :
    p * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1) -
        (1 - p) * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) ≤
      p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
        (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1) := by
  let a := Real.sigmoid (-z); let b := Real.sigmoid z
  have ha0 : 0 < a := Real.sigmoid_pos (-z); have hb0 : 0 < b := Real.sigmoid_pos z
  have hab : a ≤ b := Real.sigmoid_le (by linarith)
  have hmul : a ^ q * b ^ q * a ^ (1 - q) ≤ a ^ q * b ^ q * b ^ (1 - q) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha0.le hab (sub_nonneg.mpr hq1))
      (mul_nonneg (Real.rpow_nonneg ha0.le q) (Real.rpow_nonneg hb0.le q))
  have ha_id : a ^ q * a ^ (1 - q) = a := by rw [← Real.rpow_add ha0, add_sub_cancel, Real.rpow_one]
  have hb_id : b ^ q * b ^ (1 - q) = b := by rw [← Real.rpow_add hb0, add_sub_cancel, Real.rpow_one]
  have hcmp : b ^ q * a ≤ a ^ q * b := by
    calc b ^ q * a = a ^ q * b ^ q * a ^ (1 - q) := by
          calc b ^ q * a = b ^ q * (a ^ q * a ^ (1 - q)) := by rw [ha_id]
            _ = _ := by ring
      _ ≤ a ^ q * b ^ q * b ^ (1 - q) := hmul
      _ = a ^ q * b := by
          calc a ^ q * b ^ q * b ^ (1 - q) = a ^ q * (b ^ q * b ^ (1 - q)) := by ring
            _ = _ := by rw [hb_id]
  change p * (b ^ q * a - 1) - (1 - p) * (a ^ q * b - 1) ≤
    p * (a ^ q * b - 1) - (1 - p) * (b ^ q * a - 1)
  linarith

private lemma chiIntegrand_monoOn_Icc {p M q : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hexp : Real.exp M < p⁻¹ - 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    MonotoneOn (fun z : ℝ ↦
      p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
        (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1)) (Set.Icc 0 M) := by
  let f : ℝ → ℝ := fun z ↦
    p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1)
  have hderiv (z : ℝ) : HasDerivAt f
      (p * (Real.sigmoid (-z) ^ q * Real.sigmoid z * (Real.sigmoid (-z) - q * Real.sigmoid z)) +
        (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) *
          (Real.sigmoid z - q * Real.sigmoid (-z)))) z := by
    have hs : HasDerivAt Real.sigmoid (Real.sigmoid z * Real.sigmoid (-z)) z := by
      simpa [← Real.sigmoid_neg] using Real.hasDerivAt_sigmoid z
    have hsn : HasDerivAt (fun x ↦ Real.sigmoid (-x)) (-Real.sigmoid z * Real.sigmoid (-z)) z :=
      ((Real.hasDerivAt_sigmoid (-z)).comp z (hasDerivAt_neg z)).congr_deriv
        (by rw [Real.sigmoid_neg]; ring)
    have hrp : HasDerivAt (fun x ↦ Real.sigmoid x ^ q)
        (q * Real.sigmoid z ^ q * Real.sigmoid (-z)) z := by
      have hz := Real.sigmoid_pos z
      refine ((Real.hasStrictDerivAt_rpow_const_of_ne hz.ne' q).hasDerivAt.comp z
        (Real.hasDerivAt_sigmoid z)).congr_deriv ?_
      rw [Real.rpow_sub_one hz.ne', ← Real.sigmoid_neg]; field_simp [hz.ne']
    have hrpn : HasDerivAt (fun x ↦ Real.sigmoid (-x) ^ q)
        (-q * Real.sigmoid (-z) ^ q * Real.sigmoid z) z := by
      have hz := Real.sigmoid_pos (-z)
      refine ((Real.hasStrictDerivAt_rpow_const_of_ne hz.ne' q).hasDerivAt.comp z
        hsn).congr_deriv ?_
      rw [Real.rpow_sub_one hz.ne']; field_simp [hz.ne']
    exact (((hrpn.mul hs).sub_const 1).const_mul p |>.sub
      (((hrp.mul hsn).sub_const 1).const_mul (1 - p))).congr_deriv (by ring)
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 M)
    (continuous_iff_continuousAt.mpr fun z ↦ (hderiv z).continuousAt).continuousOn
    (fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt) fun z hz ↦ ?_
  rw [interior_Icc] at hz; rw [(hderiv z).deriv]
  let a := Real.sigmoid (-z); let b := Real.sigmoid z
  have ha0 : 0 < a := Real.sigmoid_pos (-z); have hb0 : 0 < b := Real.sigmoid_pos z
  have hab1 : a + b = 1 := by simp only [a, b, Real.sigmoid_neg]; ring
  have hab : a ≤ b := Real.sigmoid_le (by linarith [hz.1])
  have hp_lt_a : p < a :=
    (lt_sigmoid_neg_of_exp_lt hexp).trans_le (Real.sigmoid_le (by linarith [hz.2]))
  have hb_lt_1mp : b < 1 - p := by linarith
  have hbqa : 0 ≤ b - q * a := by nlinarith
  by_cases hcase : 0 ≤ a - q * b
  · exact add_nonneg
      (mul_nonneg hp0.le (mul_nonneg (mul_nonneg (Real.rpow_nonneg ha0.le _) hb0.le) hcase))
      (mul_nonneg (by linarith) (mul_nonneg (mul_nonneg (Real.rpow_nonneg hb0.le _) ha0.le) hbqa))
  · push Not at hcase
    have hneg : a ^ q * b * (a - q * b) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (Real.rpow_pos_of_pos ha0 _) hb0) hcase
    have hpos2 : 0 ≤ b ^ q * a * (b - q * a) :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hb0.le _) ha0.le) hbqa
    have h1 := mul_le_mul_of_nonpos_right hp_lt_a.le hneg.le
    have h2 := mul_le_mul_of_nonneg_right hb_lt_1mp.le hpos2
    have hcomb : a * (a ^ q * b * (a - q * b)) + b * (b ^ q * a * (b - q * a)) =
        a * b * ((a ^ q - b ^ q) * (a - b) + (1 - q) * (a ^ q * b + b ^ q * a)) := by ring
    have hrhs : 0 ≤ a * b * ((a ^ q - b ^ q) * (a - b) + (1 - q) * (a ^ q * b + b ^ q * a)) :=
      mul_nonneg (mul_nonneg ha0.le hb0.le) (add_nonneg
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [Real.rpow_le_rpow ha0.le hab hq0])
          (by linarith))
        (mul_nonneg (by linarith) (add_nonneg (mul_nonneg (Real.rpow_nonneg ha0.le _) hb0.le)
          (mul_nonneg (Real.rpow_nonneg hb0.le _) ha0.le))))
    linarith

/-- Pointwise integrand bound for `chiCoeff`: when $0 < p < 1/2$, $M > 0$, $e^M < p^{-1} - 1$,
$\alpha \ge 1$, and $|z| \le M$, the scalar integrand in `skewSymmNoisyGrad` shifted by $1 - 2p$
is bounded in absolute value by `chiCoeff p M α`. -/
theorem abs_chiIntegrand_le_chiCoeff {p M z : ℝ} {α : ℝ≥0∞}
    (hp0 : 0 < p) (hp1 : p < 1 / 2) (hM : 0 < M) (hexp : Real.exp M < p⁻¹ - 1)
    (hα : 1 ≤ α) (hz : |z| ≤ M) :
    |p * (Real.sigmoid (-z) ^ (1 - α⁻¹.toReal) * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ (1 - α⁻¹.toReal) * Real.sigmoid (-z) - 1)| ≤
        chiCoeff p M α := by
  let q := 1 - α⁻¹.toReal
  have hq0 := (exponent_mem_Icc hα).1; have hq1 := (exponent_mem_Icc hα).2
  have hz_mem := abs_le.mp hz
  have hmono := chiIntegrand_monoOn_Icc hp0 hp1 hexp hq0 hq1
  change |p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1)| ≤
    p * (Real.sigmoid (-M) ^ q * Real.sigmoid M - 1) -
      (1 - p) * (Real.sigmoid M ^ q * Real.sigmoid (-M) - 1)
  have hnonneg : 0 ≤ p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1) := by
    rcases le_or_gt z 0 with hz0 | hz0
    · exact chiIntegrand_nonneg_of_nonpos hp0 hexp hq0 hz_mem.1 hz0
    · have hneg := chiIntegrand_nonneg_of_nonpos (z := -z) hp0 hexp hq0
        (by linarith [hz_mem.2]) (by linarith)
      have hsym := chiIntegrand_neg_le_pos (p := p) hz0.le hq1
      simp only [neg_neg] at hneg hsym; exact hneg.trans hsym
  have hle : p * (Real.sigmoid (-z) ^ q * Real.sigmoid z - 1) -
      (1 - p) * (Real.sigmoid z ^ q * Real.sigmoid (-z) - 1) ≤
      p * (Real.sigmoid (-M) ^ q * Real.sigmoid M - 1) -
        (1 - p) * (Real.sigmoid M ^ q * Real.sigmoid (-M) - 1) := by
    rcases le_or_gt 0 z with hz0 | hz0
    · exact hmono ⟨hz0, hz_mem.2⟩ ⟨hM.le, le_rfl⟩ hz_mem.2
    · have hsym := chiIntegrand_neg_le_pos (p := p) (by linarith : 0 ≤ -z) hq1
      simp only [neg_neg] at hsym
      have hpos_le := hmono (a := -z) (b := M) ⟨by linarith, by linarith [hz_mem.1]⟩
        ⟨hM.le, le_rfl⟩ (by linarith [hz_mem.1])
      simp only [neg_neg] at hpos_le; exact hsym.trans hpos_le
  rwa [abs_of_nonneg hnonneg]

end ChiCoefficient

/-! ### Uniform lower bound, source discrepancy disproofs, and non-vacuity witnesses -/

section UniformLowerBound

private noncomputable def bernoulliBoolMeasure (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliBoolMeasure {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (bernoulliBoolMeasure q) := by
  refine ⟨?_⟩
  simp only [bernoulliBoolMeasure, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add hq0 (sub_nonneg.mpr hq1), add_sub_cancel, ENNReal.ofReal_one]

private lemma integral_bernoulliBoolMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (f : Bool → E) :
    ∫ b, f b ∂(bernoulliBoolMeasure q) = q • f true + (1 - q) • f false := by
  have h1 : Integrable f (ENNReal.ofReal q • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - q) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliBoolMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hq0, ENNReal.toReal_ofReal (sub_nonneg.mpr hq1)]

private lemma exp_one_tenth_bounds :
    (11 / 10 : ℝ) < Real.exp (1 / 10) ∧ Real.exp (1 / 10) < (10 / 9 : ℝ) := by
  have h1 : (11 / 10 : ℝ) < Real.exp (1 / 10) := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 / 10 : ℝ) ≠ 0)]
  have hneg : (9 / 10 : ℝ) < Real.exp (-(1 / 10)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(1 / 10 : ℝ) ≠ 0)]
  have h2 : Real.exp (1 / 10) < (10 / 9 : ℝ) := by
    rw [← inv_inv (Real.exp (1 / 10)), ← Real.exp_neg]
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 9 / 10) hneg
  exact ⟨h1, h2⟩

private lemma sigmoid_one_tenth_bounds :
    (11 / 21 : ℝ) < Real.sigmoid (1 / 10) ∧ Real.sigmoid (1 / 10) < (10 / 19 : ℝ) := by
  have ⟨hexp1, hexp2⟩ := exp_one_tenth_bounds
  have hneg1 : (9 / 10 : ℝ) < Real.exp (-(1 / 10)) := by
    rw [Real.exp_neg]; simpa using inv_strictAnti₀ (Real.exp_pos (1 / 10)) hexp2
  have hneg2 : Real.exp (-(1 / 10)) < (10 / 11 : ℝ) := by
    rw [Real.exp_neg]; simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 11 / 10) hexp1
  have hl : (11 / 21 : ℝ) < Real.sigmoid (1 / 10) := by
    rw [Real.sigmoid_def]
    simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-(1 / 10)))
      (by linarith : 1 + Real.exp (-(1 / 10)) < 21 / 11)
  have hu : Real.sigmoid (1 / 10) < (10 / 19 : ℝ) := by
    rw [Real.sigmoid_def]
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 19 / 10)
      (by linarith : 19 / 10 < 1 + Real.exp (-(1 / 10)))
  exact ⟨hl, hu⟩

private lemma deriv_sigmoid_one_tenth_gt :
    (99 / 399 : ℝ) < deriv Real.sigmoid (1 / 10) := by
  have ⟨hs1, hs2⟩ := sigmoid_one_tenth_bounds
  rw [Real.deriv_sigmoid]; nlinarith

private lemma smallRadiusAlphaCond_one_tenth_two_fifths :
    SmallRadiusAlphaCond (2 / 5) (1 / 10) 1 := by
  intro α hα
  have hinv_le : α⁻¹.toReal ≤ 1 := by
    rcases eq_or_ne α ⊤ with rfl | htop
    · simp
    · rw [ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop hα)
  have ⟨_, hexp2⟩ := exp_one_tenth_bounds
  have hexp_neg : (9 / 10 : ℝ) < Real.exp (-(1 / 10)) := by
    rw [Real.exp_neg]; simpa using inv_strictAnti₀ (Real.exp_pos (1 / 10)) hexp2
  have hexp_le : Real.exp ((1 / 10 : ℝ) * Real.sqrt (1 : ℕ) * α⁻¹.toReal) ≤ Real.exp (1 / 10) :=
    Real.exp_le_exp.mpr (by simp only [Nat.cast_one, Real.sqrt_one, mul_one]; nlinarith)
  have hlog_pos : 0 < Real.log (Real.exp (1 / 10) + 1) :=
    Real.log_pos (by linarith [Real.exp_pos (1 / 10)])
  have hlog_eq : Real.log (Real.exp (1 / 10) + 1) =
      (1 / 10 : ℝ) + Real.log (Real.exp (-(1 / 10)) + 1) := by
    have hfac : Real.exp (1 / 10) + 1 = Real.exp (1 / 10) * (Real.exp (-(1 / 10)) + 1) := by
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, add_comm]
    rw [hfac, Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  have hlog_neg_lb : (9 / 19 : ℝ) < Real.log (Real.exp (-(1 / 10)) + 1) := by
    have hlog19 : (9 / 19 : ℝ) ≤ Real.log (19 / 10) := by
      linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 19 / 10)]
    exact hlog19.trans_lt (Real.log_lt_log (by norm_num) (by linarith))
  have hLHS_lt : Real.exp ((1 / 10 : ℝ) * Real.sqrt (1 : ℕ) * α⁻¹.toReal) *
        Real.log (Real.exp ((1 / 10 : ℝ) * Real.sqrt (1 : ℕ)) + 1) <
      (10 / 9 : ℝ) * ((1 / 10 : ℝ) + Real.log (Real.exp (-(1 / 10)) + 1)) := by
    simp only [Nat.cast_one, Real.sqrt_one, mul_one] at hlog_eq ⊢
    calc Real.exp ((1 / 10 : ℝ) * α⁻¹.toReal) * Real.log (Real.exp (1 / 10) + 1) ≤
          Real.exp (1 / 10) * Real.log (Real.exp (1 / 10) + 1) :=
        mul_le_mul_of_nonneg_right (by simpa using hexp_le) hlog_pos.le
      _ < (10 / 9 : ℝ) * Real.log (Real.exp (1 / 10) + 1) := mul_lt_mul_of_pos_right hexp2 hlog_pos
      _ = _ := by rw [hlog_eq]
  have hRHS_gt : (10 / 9 : ℝ) * ((1 / 10 : ℝ) + Real.log (Real.exp (-(1 / 10)) + 1)) <
      ((2 / 5 : ℝ)⁻¹ - 1) * Real.log (Real.exp (-((1 / 10 : ℝ) * Real.sqrt (1 : ℕ))) + 1) := by
    simp only [Nat.cast_one, Real.sqrt_one, mul_one]; linarith
  exact hLHS_lt.trans hRHS_gt

private lemma smallRadiusAlphaCond_one_tenth_one_fifth :
    SmallRadiusAlphaCond (1 / 5) (1 / 10) 1 := by
  intro α hα
  have hsmall := smallRadiusAlphaCond_one_tenth_two_fifths α hα
  have hlog_pos : 0 < Real.log (Real.exp (-((1 / 10 : ℝ) * Real.sqrt (1 : ℕ))) + 1) :=
    Real.log_pos (by linarith [Real.exp_pos (-((1 / 10 : ℝ) * Real.sqrt (1 : ℕ)))])
  have hcoeff :
      ((2 / 5 : ℝ)⁻¹ - 1) * Real.log (Real.exp (-((1 / 10 : ℝ) * Real.sqrt (1 : ℕ))) + 1) <
        ((1 / 5 : ℝ)⁻¹ - 1) * Real.log (Real.exp (-((1 / 10 : ℝ) * Real.sqrt (1 : ℕ))) + 1) := by
    nlinarith
  exact hsmall.trans hcoeff

private lemma norm_single_zero (c : ℝ) : ‖EuclideanSpace.single (0 : Fin 1) c‖ = |c| := by
  rw [EuclideanSpace.norm_eq]; simp [Real.sqrt_sq_eq_abs]

/-- Erratum disproof 1: without the $(1 - 2p)$ factor multiplying $\|\mathbb{E}[X^{[1]}]\|_2$,
the lower bound fails even when every stated hypothesis holds. Witnessed at $d = 1$, $r = 1/10$,
$p = 2/5$, $\alpha = 1$, $\theta = 1/10$, and $X_1 \in \{-1, +1\}$ with
$\mathbb{P}[X_1 = 1] = (\sigma(1/10) - 2/5)/(1/5)$. -/
theorem theorem_3_erratum_missing_one_sub_two_p :
    ∃ (d : ℕ) (r p : ℝ) (α : ℝ≥0∞) (μ₁ μ₂ : Measure Bool)
      (X₁ X₂ : Bool → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)),
      0 < d ∧ 0 < r ∧ 0 < p ∧ p < 1 / 2 ∧ α ∈ Set.Ici (1 : ℝ≥0∞) ∧
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      AEStronglyMeasurable X₁ μ₁ ∧ AEStronglyMeasurable X₂ μ₂ ∧
      (∀ᵐ ω ∂μ₁, ‖X₁ ω‖ ≤ Real.sqrt d) ∧ (∀ᵐ ω ∂μ₂, ‖X₂ ω‖ ≤ Real.sqrt d) ∧
      IsSkewSymmetricClassCond μ₁ X₁ μ₂ X₂ ∧
      ∫ ω, X₁ ω ∂μ₁ ≠ 0 ∧
      (1 - 2 * p) * (1 - deriv Real.sigmoid (r * Real.sqrt d)) <
        ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ ∧
      SmallRadiusAlphaCond p r d ∧
      θ ∈ paramBall d r ∧
      skewSymmNoisyGrad α p μ₁ X₁ θ = 0 ∧
      0 < ‖∫ ω, X₁ ω ∂μ₁‖ - chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
  let s := Real.sigmoid (1 / 10); let q := (s - 2 / 5) / (1 / 5)
  have ⟨hs1, hs2⟩ := sigmoid_one_tenth_bounds
  have hq0 : 0 ≤ q := by dsimp only [q]; linarith
  have hq1 : q ≤ 1 := by dsimp only [q]; linarith
  let μ₁ := bernoulliBoolMeasure q
  let X₁ : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ if b then EuclideanSpace.single 0 1 else EuclideanSpace.single 0 (-1)
  let X₂ : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ -X₁ b
  let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 10)
  have hprob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  have hmean_val : ∫ ω, X₁ ω ∂μ₁ = EuclideanSpace.single 0 (2 * q - 1) := by
    rw [integral_bernoulliBoolMeasure hq0 hq1]; simp only [X₁, ↓reduceIte, Bool.false_eq_true]
    ext i; fin_cases i; simp [smul_eq_mul]; ring
  have hq_gt : 5 / 21 < 2 * q - 1 := by dsimp only [q]; linarith
  have hmean_norm : ‖∫ ω, X₁ ω ∂μ₁‖ = 2 * q - 1 := by
    rw [hmean_val, norm_single_zero, abs_of_pos (by linarith)]
  have hnorm_int : ∫ ω, ‖X₁ ω‖ ∂μ₁ = 1 := by
    rw [integral_bernoulliBoolMeasure hq0 hq1]
    simp only [X₁, ↓reduceIte, Bool.false_eq_true, norm_single_zero, abs_one, abs_neg, smul_eq_mul,
      mul_one]; ring
  have hmean_ne : ∫ ω, X₁ ω ∂μ₁ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hmean_norm; linarith
  have hnorm_le : ∀ b : Bool, ‖X₁ b‖ ≤ Real.sqrt (1 : ℕ) := fun b ↦ by cases b <;> simp [X₁]
  have hassump0 : (1 - 2 * (2 / 5 : ℝ)) * (1 - deriv Real.sigmoid ((1 / 10) * Real.sqrt (1 : ℕ))) <
      ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
    rw [hmean_norm, hnorm_int, div_one]; simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    nlinarith [deriv_sigmoid_one_tenth_gt]
  have hgrad_zero : skewSymmNoisyGrad 1 (2 / 5) μ₁ X₁ θ = 0 := by
    rw [skewSymmNoisyGrad_def, integral_bernoulliBoolMeasure hq0 hq1]
    have hin_pos : inner ℝ (X₁ true) θ = 1 / 10 := by
      simp [X₁, θ, EuclideanSpace.inner_single_left]
    have hin_neg : inner ℝ (X₁ false) θ = -(1 / 10) := by
      simp [X₁, θ, EuclideanSpace.inner_single_left]
    simp only [inv_one, ENNReal.toReal_one, sub_self, Real.rpow_zero, inner_neg_left,
      hin_pos, hin_neg, neg_neg, Real.sigmoid_neg]
    dsimp only [X₁]; simp only [↓reduceIte, Bool.false_eq_true]
    ext i; fin_cases i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hs_pos : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    have hs_neg : (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 = -1 := by simp
    change q * ((2 / 5 * 1 * s - (1 - 2 / 5) * 1 * (1 - s)) *
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) +
      (1 - q) * ((2 / 5 * 1 * (1 - s) - (1 - 2 / 5) * 1 * s) *
        (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0) = 0
    rw [hs_pos, hs_neg]; dsimp only [q]; ring
  have hcontra_pos : 0 < ‖∫ ω, X₁ ω ∂μ₁‖ -
      chiCoeff (2 / 5) ((1 / 10) * Real.sqrt (1 : ℕ)) 1 * ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
    rw [hmean_norm, hnorm_int, mul_one, Nat.cast_one, Real.sqrt_one, mul_one, chiCoeff_one]
    change 0 < (2 * q - 1) - (s - 2 / 5); dsimp only [q]; linarith
  refine ⟨1, 1 / 10, 2 / 5, 1, μ₁, μ₁, X₁, X₂, θ,
    Nat.one_pos, by norm_num, by norm_num, by norm_num, Set.mem_Ici.mpr le_rfl, hprob, hprob,
    continuous_of_discreteTopology.aestronglyMeasurable,
    continuous_of_discreteTopology.aestronglyMeasurable,
    Eventually.of_forall hnorm_le, Eventually.of_forall fun b ↦ by simpa [X₂] using hnorm_le b,
    by rw [IsSkewSymmetricClassCond_def]; simp [X₂],
    hmean_ne, hassump0, smallRadiusAlphaCond_one_tenth_two_fifths,
    by rw [mem_paramBall_iff, norm_single_zero]; norm_num, hgrad_zero, hcontra_pos⟩

/-- Typo formula for $\chi$ stated in the main body of the paper, omitting the negation inside the
first sigmoid argument for $\alpha \in (1, \infty)$. -/
noncomputable def chiTypo (p x : ℝ) (α : ℝ≥0∞) : ℝ :=
  if α = 1 then Real.sigmoid x - p
  else if α = ⊤ then (1 - 2 * p) * (1 - deriv Real.sigmoid x)
  else p * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1) -
    (1 - p) * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1)

/-- Definitional expansion of `chiTypo`. -/
theorem chiTypo_def (p x : ℝ) (α : ℝ≥0∞) :
    chiTypo p x α =
      if α = 1 then Real.sigmoid x - p
      else if α = ⊤ then (1 - 2 * p) * (1 - deriv Real.sigmoid x)
      else p * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1) -
        (1 - p) * (Real.sigmoid x ^ (1 - α⁻¹.toReal) * Real.sigmoid (-x) - 1) := by
  rfl

/-- Erratum disproof 2 (universal form): for every $0 < p$ and $0 < x$, `chiTypo p x` has a
downward jump discontinuity at $\alpha = 1$ (converging to $(1 - 2p)\sigma(x) < \sigma(x) - p$ as
$\alpha \to 1^+$) and therefore fails to be monotone on $[1, \infty]$. -/
theorem theorem_3_erratum_typo_chi_not_monotone {p x : ℝ} (hp0 : 0 < p) (hx : 0 < x) :
    (∃ α ∈ Set.Ioi (1 : ℝ≥0∞), chiTypo p x α < chiTypo p x 1) ∧
      ¬ MonotoneOn (chiTypo p x) (Set.Ici 1) := by
  have h1 : chiTypo p x 1 = Real.sigmoid x - p := by simp [chiTypo_def]
  have hlim_lt : (1 - 2 * p) * Real.sigmoid x < chiTypo p x 1 := by
    rw [h1]; have hsig_gt : 1 / 2 < Real.sigmoid x := by simpa using Real.sigmoid_lt hx
    nlinarith
  have htend : Tendsto (fun a : ℝ ↦ chiTypo p x (ENNReal.ofReal a))
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 - 2 * p) * Real.sigmoid x)) := by
    have hq : Tendsto (fun a : ℝ ↦ 1 - a⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 0) :=
      ((continuousAt_const.sub (continuousAt_inv₀ one_ne_zero)).tendsto.mono_left
        nhdsWithin_le_nhds).trans (by simp)
    have hrpow : Tendsto (fun a : ℝ ↦ Real.sigmoid x ^ (1 - a⁻¹)) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
      simpa only [Function.comp_def, Real.rpow_zero] using
        (Real.continuousAt_const_rpow (Real.sigmoid_pos x).ne').tendsto.comp hq
    have hmain : Tendsto (fun a : ℝ ↦
        (1 - 2 * p) * (1 - Real.sigmoid x ^ (1 - a⁻¹) * Real.sigmoid (-x)))
        (𝓝[>] (1 : ℝ)) (𝓝 ((1 - 2 * p) * Real.sigmoid x)) := by
      have hsub : (1 - 2 * p) * (1 - 1 * Real.sigmoid (-x)) = (1 - 2 * p) * Real.sigmoid x := by
        rw [one_mul, Real.sigmoid_neg]; ring
      rw [← hsub]
      exact tendsto_const_nhds.mul (tendsto_const_nhds.sub (hrpow.mul tendsto_const_nhds))
    have hev : (fun a : ℝ ↦ (1 - 2 * p) * (1 - Real.sigmoid x ^ (1 - a⁻¹) * Real.sigmoid (-x))) =ᶠ[
        𝓝[>] (1 : ℝ)] fun a : ℝ ↦ chiTypo p x (ENNReal.ofReal a) := by
      filter_upwards [self_mem_nhdsWithin] with a (ha1 : 1 < a)
      have ha0 : 0 < a := zero_lt_one.trans ha1
      have hne1 : ENNReal.ofReal a ≠ 1 := fun h ↦ by
        have h' := congrArg ENNReal.toReal h
        rw [ENNReal.toReal_ofReal ha0.le, ENNReal.toReal_one] at h'; linarith
      rw [chiTypo_def]
      simp only [hne1, ↓reduceIte, ENNReal.ofReal_ne_top, ENNReal.toReal_inv,
        ENNReal.toReal_ofReal ha0.le]
      ring
    exact hmain.congr' hev
  have hgt : ∀ᶠ a : ℝ in 𝓝[>] (1 : ℝ), a ∈ Set.Ioi (1 : ℝ) := self_mem_nhdsWithin
  obtain ⟨a, ha1, ha_lt⟩ := (hgt.and (htend.eventually_lt_const hlim_lt)).exists
  have hα_gt : (1 : ℝ≥0∞) < ENNReal.ofReal a := by
    simpa [ENNReal.ofReal_one] using
      (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans ha1)).mpr ha1
  refine ⟨⟨ENNReal.ofReal a, hα_gt, ha_lt⟩, fun hmono ↦ ?_⟩
  linarith [hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hα_gt.le) hα_gt.le]

/-- Concrete witness for the typo formula at $\alpha = 2$:
`chiTypo (1 / 4) 1 2 < chiTypo (1 / 4) 1 1`. -/
theorem theorem_3_erratum_typo_chi_two_lt_one_witness :
    chiTypo (1 / 4) 1 2 < chiTypo (1 / 4) 1 1 := by
  have hexp1_gt : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
  have hexp_neg1_lt : Real.exp (-1) < (1 / 2 : ℝ) := by
    rw [Real.exp_neg]; simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) hexp1_gt
  have hexp1_lt : Real.exp 1 < (3 : ℝ) := by
    have h6 : (5 / 6 : ℝ) ^ 6 ≤ Real.exp (-1) := by
      have : Real.exp (-1) = Real.exp (-1 / 6) ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
      rw [this]; exact pow_le_pow_left₀ (by norm_num)
        (by linarith [Real.add_one_le_exp (-1 / 6 : ℝ)]) 6
    have hlt : (Real.exp (-1))⁻¹ < (1 / 3 : ℝ)⁻¹ :=
      inv_strictAnti₀ (by norm_num : (0 : ℝ) < 1 / 3)
        (lt_of_lt_of_le (by norm_num : (1 / 3 : ℝ) < (5 / 6 : ℝ) ^ 6) h6)
    rw [Real.exp_neg, inv_inv] at hlt
    linarith [show (1 / 3 : ℝ)⁻¹ = 3 by norm_num]
  have hsig1_gt : (2 / 3 : ℝ) < Real.sigmoid 1 := by
    rw [Real.sigmoid_def]
    simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-1))
      (by linarith : 1 + Real.exp (-1) < 3 / 2)
  have hsigneg1_gt : (1 / 4 : ℝ) < Real.sigmoid (-1) := by
    rw [Real.sigmoid_def, neg_neg]
    simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + Real.exp 1)
      (by linarith : 1 + Real.exp 1 < 4)
  have hrpow_gt : (4 / 5 : ℝ) < Real.sigmoid 1 ^ (1 / 2 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by norm_num) (by linarith : ((4 / 5 : ℝ) ^ 2) < Real.sigmoid 1)
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hpow : ((4 / 5 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = 4 / 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hpow]; exact h1
  have hc1 : (5 / 12 : ℝ) < chiTypo (1 / 4) 1 1 := by simp only [chiTypo_def, ↓reduceIte]; linarith
  have hc2 : chiTypo (1 / 4) 1 2 < (2 / 5 : ℝ) := by
    have hexp : (1 - (2 : ℝ≥0∞)⁻¹.toReal) = 1 / 2 := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num
    rw [chiTypo_def]
    simp only [show (2 : ℝ≥0∞) ≠ 1 by norm_num, ↓reduceIte, show (2 : ℝ≥0∞) ≠ ⊤ by simp, hexp]
    have hprod := mul_lt_mul hrpow_gt hsigneg1_gt.le (by norm_num)
      (Real.rpow_nonneg (Real.sigmoid_nonneg 1) _)
    linarith
  linarith

/-- Concrete small-radius witness for the typo formula under `SmallRadiusAlphaCond`:
`chiTypo (2 / 5) (1 / 10) (ENNReal.ofReal (11 / 10)) < chiTypo (2 / 5) (1 / 10) 1`. -/
theorem theorem_3_erratum_typo_chi_smallRadius_witness :
    SmallRadiusAlphaCond (2 / 5) (1 / 10) 1 ∧
      chiTypo (2 / 5) (1 / 10) (ENNReal.ofReal (11 / 10)) < chiTypo (2 / 5) (1 / 10) 1 := by
  refine ⟨smallRadiusAlphaCond_one_tenth_two_fifths, ?_⟩
  have ⟨hs1, hs2⟩ := sigmoid_one_tenth_bounds
  have hrpow_gt : (9 / 10 : ℝ) < Real.sigmoid (1 / 10) ^ (1 / 11 : ℝ) := by
    have h1 := Real.rpow_lt_rpow (by positivity)
      (by linarith [show ((9 / 10 : ℝ) ^ (11 : ℕ)) < 11 / 21 by norm_num] :
        ((9 / 10 : ℝ) ^ (11 : ℕ)) < Real.sigmoid (1 / 10)) (by norm_num : (0 : ℝ) < 1 / 11)
    have hid : ((9 / 10 : ℝ) ^ (11 : ℕ)) ^ (1 / 11 : ℝ) = 9 / 10 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [← hid]; exact h1
  have hsigneg_gt : (9 / 19 : ℝ) < Real.sigmoid (-(1 / 10)) := by
    rw [Real.sigmoid_neg]; linarith
  have hne1 : ENNReal.ofReal (11 / 10) ≠ 1 := fun h ↦ by
    have h' := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_one] at h'; norm_num at h'
  have hexp : 1 - (ENNReal.ofReal (11 / 10))⁻¹.toReal = 1 / 11 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hc1 : (13 / 105 : ℝ) < chiTypo (2 / 5) (1 / 10) 1 := by
    simp only [chiTypo_def, ↓reduceIte]; linarith
  have hc2 : chiTypo (2 / 5) (1 / 10) (ENNReal.ofReal (11 / 10)) < (109 / 950 : ℝ) := by
    rw [chiTypo_def]; simp only [hne1, ↓reduceIte, ENNReal.ofReal_ne_top, hexp]
    have hprod := mul_lt_mul hrpow_gt hsigneg_gt.le (by norm_num)
      (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)
    linarith
  linarith

/-- Erratum disproof 3: without the feature norm bound $\|X_1\|_2 \le \sqrt{d}$, even the repaired
lower bound fails. Witnessed at $d = 1$, $r = 1/10$, $p = 1/5$, $\alpha = \top$, $\theta = 1/10$,
and $X_1 \in \{-50, +50\}$ with $\mathbb{P}[X_1 = 50] = 19/20$. -/
theorem theorem_3_erratum_unbounded_support_fails :
    ∃ (d : ℕ) (r p : ℝ) (α : ℝ≥0∞) (μ₁ μ₂ : Measure Bool)
      (X₁ X₂ : Bool → EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin d)),
      0 < d ∧ 0 < r ∧ 0 < p ∧ p < 1 / 2 ∧ α ∈ Set.Ici (1 : ℝ≥0∞) ∧
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      AEStronglyMeasurable X₁ μ₁ ∧ AEStronglyMeasurable X₂ μ₂ ∧
      IsSkewSymmetricClassCond μ₁ X₁ μ₂ X₂ ∧
      ∫ ω, X₁ ω ∂μ₁ ≠ 0 ∧
      1 - deriv Real.sigmoid (r * Real.sqrt d) <
        ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ ∧
      SmallRadiusAlphaCond p r d ∧
      θ ∈ paramBall d r ∧
      ‖skewSymmNoisyGrad α p μ₁ X₁ θ‖ <
        (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ -
          chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
  let μ₁ := bernoulliBoolMeasure (19 / 20)
  let X₁ : Bool → EuclideanSpace ℝ (Fin 1) :=
    fun b ↦ if b then EuclideanSpace.single 0 50 else EuclideanSpace.single 0 (-50)
  let X₂ : Bool → EuclideanSpace ℝ (Fin 1) := fun b ↦ -X₁ b
  let θ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 / 10)
  have hq0 : (0 : ℝ) ≤ 19 / 20 := by norm_num
  have hq1 : (19 / 20 : ℝ) ≤ 1 := by norm_num
  have hprob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_bernoulliBoolMeasure hq0 hq1
  have hmean_val : ∫ ω, X₁ ω ∂μ₁ = EuclideanSpace.single 0 45 := by
    rw [integral_bernoulliBoolMeasure hq0 hq1]; simp only [X₁, ↓reduceIte, Bool.false_eq_true]
    ext i; fin_cases i; simp [smul_eq_mul]; norm_num
  have hmean_norm : ‖∫ ω, X₁ ω ∂μ₁‖ = 45 := by rw [hmean_val, norm_single_zero]; norm_num
  have hnorm_int : ∫ ω, ‖X₁ ω‖ ∂μ₁ = 50 := by
    rw [integral_bernoulliBoolMeasure hq0 hq1]
    simp only [X₁, ↓reduceIte, Bool.false_eq_true, norm_single_zero, smul_eq_mul]; norm_num
  have hmean_ne : ∫ ω, X₁ ω ∂μ₁ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hmean_norm; norm_num at hmean_norm
  have hassump0 : 1 - deriv Real.sigmoid ((1 / 10) * Real.sqrt (1 : ℕ)) <
      ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
    rw [hmean_norm, hnorm_int]; simp only [Nat.cast_one, Real.sqrt_one, mul_one]
    linarith [deriv_sigmoid_one_tenth_gt]
  have hgrad_val : skewSymmNoisyGrad ⊤ (1 / 5) μ₁ X₁ θ =
      (-27 * (Real.sigmoid 5 * Real.sigmoid (-5))) • EuclideanSpace.single 0 1 := by
    rw [skewSymmNoisyGrad_def, integral_bernoulliBoolMeasure hq0 hq1]
    have hin_pos : inner ℝ (X₁ true) θ = 5 := by
      simp [X₁, θ, EuclideanSpace.inner_single_left]; norm_num
    have hin_neg : inner ℝ (X₁ false) θ = -5 := by
      simp [X₁, θ, EuclideanSpace.inner_single_left]; norm_num
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_one, inner_neg_left,
      hin_pos, hin_neg, neg_neg]
    dsimp only [X₁]; simp only [↓reduceIte, Bool.false_eq_true]
    ext i; fin_cases i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs50 : (EuclideanSpace.single (0 : Fin 1) (50 : ℝ)) 0 = 50 := by simp
    have hsn50 : (EuclideanSpace.single (0 : Fin 1) (-50 : ℝ)) 0 = -50 := by simp
    have hs1 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1 := by simp
    change (19 / 20 : ℝ) * ((1 / 5 * Real.sigmoid (-5) * Real.sigmoid 5 -
        (1 - 1 / 5) * Real.sigmoid 5 * Real.sigmoid (-5)) *
        (EuclideanSpace.single (0 : Fin 1) (50 : ℝ)) 0) +
      (1 - 19 / 20) * ((1 / 5 * Real.sigmoid 5 * Real.sigmoid (-5) -
        (1 - 1 / 5) * Real.sigmoid (-5) * Real.sigmoid 5) *
        (EuclideanSpace.single (0 : Fin 1) (-50 : ℝ)) 0) =
      (-27 * (Real.sigmoid 5 * Real.sigmoid (-5))) *
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0
    rw [hs50, hsn50, hs1]; ring
  have hexp5_gt : (32 : ℝ) < Real.exp 5 := by
    have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
    have hpow := pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num : 5 ≠ 0)
    have heq : Real.exp 1 ^ 5 = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num
    linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
  have hdsig5_lt : Real.sigmoid 5 * Real.sigmoid (-5) < 1 / 32 := by
    have h2 : Real.sigmoid (-5) < 1 / 32 := by
      rw [Real.sigmoid_def, neg_neg]
      simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 32) (by linarith : 32 < 1 + Real.exp 5)
    nlinarith [Real.sigmoid_lt_one 5, Real.sigmoid_pos 5, Real.sigmoid_pos (-5)]
  have hgrad_norm_lt : ‖skewSymmNoisyGrad ⊤ (1 / 5) μ₁ X₁ θ‖ < 1 := by
    rw [hgrad_val, norm_smul, norm_single_zero, abs_one, mul_one, Real.norm_eq_abs, abs_mul,
      show |(-27 : ℝ)| = 27 by norm_num,
      abs_of_pos (mul_pos (Real.sigmoid_pos 5) (Real.sigmoid_pos (-5)))]
    linarith
  have hrhs_gt : 3 < (1 - 2 * (1 / 5 : ℝ)) * ‖∫ ω, X₁ ω ∂μ₁‖ -
      chiCoeff (1 / 5) ((1 / 10) * Real.sqrt (1 : ℕ)) ⊤ * ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
    rw [hmean_norm, hnorm_int, Nat.cast_one, Real.sqrt_one, mul_one, chiCoeff_top]
    nlinarith [deriv_sigmoid_one_tenth_gt]
  refine ⟨1, 1 / 10, 1 / 5, ⊤, μ₁, μ₁, X₁, X₂, θ,
    Nat.one_pos, by norm_num, by norm_num, by norm_num, Set.mem_Ici.mpr le_top, hprob, hprob,
    continuous_of_discreteTopology.aestronglyMeasurable,
    continuous_of_discreteTopology.aestronglyMeasurable,
    by rw [IsSkewSymmetricClassCond_def]; simp [X₂],
    hmean_ne, hassump0, smallRadiusAlphaCond_one_tenth_one_fifth,
    by rw [mem_paramBall_iff, norm_single_zero]; norm_num,
    hgrad_norm_lt.trans (by linarith : (1 : ℝ) < _)⟩

private lemma integrable_skewIntegrand {Ω₁ : Type*} [MeasurableSpace Ω₁] {d : ℕ}
    (α : ℝ≥0∞) (hα : 1 ≤ α) (p : ℝ) {μ₁ : Measure Ω₁} [IsFiniteMeasure μ₁]
    {X₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X₁ μ₁)
    (hX_norm : ∀ᵐ ω ∂μ₁, ‖X₁ ω‖ ≤ Real.sqrt d) (θ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ω ↦
      (p * Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) * Real.sigmoid (inner ℝ (X₁ ω) θ) -
        (1 - p) * Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (inner ℝ (-X₁ ω) θ)) • X₁ ω) μ₁ := by
  refine (integrable_const ((|p| + |1 - p|) * Real.sqrt d)).mono'
    ((continuous_skewIntegrand α p θ).comp_aestronglyMeasurable hX_meas) ?_
  filter_upwards [hX_norm] with ω hω
  have hq0 := (exponent_mem_Icc hα).1
  have hr1 : Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) ≤ 1 :=
    Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hq0
  have hr2 : Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) ≤ 1 :=
    Real.rpow_le_one (Real.sigmoid_nonneg _) (Real.sigmoid_le_one _) hq0
  have ht1 : |Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (X₁ ω) θ)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)
      (Real.sigmoid_nonneg _))]
    exact (mul_le_mul hr1 (Real.sigmoid_le_one _) (Real.sigmoid_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have ht2 : |Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (-X₁ ω) θ)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.sigmoid_nonneg _) _)
      (Real.sigmoid_nonneg _))]
    exact (mul_le_mul hr2 (Real.sigmoid_le_one _) (Real.sigmoid_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  have hA : |p * Real.sigmoid (inner ℝ (-X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (X₁ ω) θ)| ≤ |p| := by
    rw [mul_assoc p, abs_mul]
    exact (mul_le_mul_of_nonneg_left ht1 (abs_nonneg p)).trans_eq (mul_one _)
  have hB : |(1 - p) * Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
      Real.sigmoid (inner ℝ (-X₁ ω) θ)| ≤ |1 - p| := by
    rw [mul_assoc (1 - p), abs_mul]
    exact (mul_le_mul_of_nonneg_left ht2 (abs_nonneg (1 - p))).trans_eq (mul_one _)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul ((abs_sub _ _).trans (add_le_add hA hB)) hω (norm_nonneg _) (by positivity)

/-- Repaired uniform lower bound on the positive-class conditional gradient `skewSymmNoisyGrad`:
under $d > 0$, $r > 0$, $0 < p < 1/2$, $\|X_1\|_2 \le \sqrt{d}$ a.s.,
$\mathbb{E}[X_1] \neq \mathbf{0}$, $1 - \sigma'(r\sqrt{d}) < \|\mathbb{E}[X_1]\|_2 /
\mathbb{E}[\|X_1\|_2]$, and `SmallRadiusAlphaCond p r d`, we have strict monotonicity of
`chiCoeff p (r * Real.sqrt d)` on $[1, \infty]$ and for every $\alpha \in [1, \infty]$ and
$\theta \in \mathbb{B}_d(r)$:
$(1 - 2p)\|\mathbb{E}[X_1]\|_2 - \chi \mathbb{E}[\|X_1\|_2] \le \|\mathrm{grad}\|_2$ and
$(1 - 2p)(\|\mathbb{E}[X_1]\|_2 - (1 - \sigma'(r\sqrt{d}))\mathbb{E}[\|X_1\|_2]) > 0$. -/
theorem theorem_3_repaired_lower_bound {Ω₁ : Type*} [MeasurableSpace Ω₁] {d : ℕ}
    (hd : 0 < d) {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {X₁ : Ω₁ → EuclideanSpace ℝ (Fin d)} (hX_meas : AEStronglyMeasurable X₁ μ₁)
    (hX_norm : ∀ᵐ ω ∂μ₁, ‖X₁ ω‖ ≤ Real.sqrt d)
    (hmean : ∫ ω, X₁ ω ∂μ₁ ≠ 0)
    (hassump0 : 1 - deriv Real.sigmoid (r * Real.sqrt d) <
      ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁)
    (hsmall : SmallRadiusAlphaCond p r d) :
    StrictMonoOn (chiCoeff p (r * Real.sqrt d)) (Set.Ici 1) ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞), ∀ θ ∈ paramBall d r,
        (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ -
            chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ ≤
          ‖skewSymmNoisyGrad α p μ₁ X₁ θ‖) ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞),
        (1 - 2 * p) * (‖∫ ω, X₁ ω ∂μ₁‖ -
            (1 - deriv Real.sigmoid (r * Real.sqrt d)) * ∫ ω, ‖X₁ ω‖ ∂μ₁) ≤
          (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ -
            chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁) ∧
      0 < (1 - 2 * p) * (‖∫ ω, X₁ ω ∂μ₁‖ -
        (1 - deriv Real.sigmoid (r * Real.sqrt d)) * ∫ ω, ‖X₁ ω‖ ∂μ₁) := by
  have hmono := strictMonoOn_chiCoeff hd hr hp0 hp1 hsmall
  have hexp_lt := exp_lt_inv_sub_one_of_smallRadiusAlphaCond hd hr hsmall
  have hM : 0 < r * Real.sqrt d := mul_pos hr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd))
  have hX_int : Integrable X₁ μ₁ := (integrable_const (Real.sqrt d)).mono' hX_meas hX_norm
  have hX_norm_int : Integrable (fun ω ↦ ‖X₁ ω‖) μ₁ := hX_int.norm
  have hnorm_pos : 0 < ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
    refine lt_of_le_of_ne (integral_nonneg fun ω ↦ norm_nonneg (X₁ ω)) (fun heq ↦ ?_)
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun ω ↦ norm_nonneg (X₁ ω)) hX_norm_int).mp heq.symm
    exact hmean ((integral_congr_ae (hae_zero.mono fun ω hω ↦ norm_eq_zero.mp hω)).trans
      (by simp))
  have h12p : 0 < 1 - 2 * p := by linarith
  have hpos_top : 0 < (1 - 2 * p) * (‖∫ ω, X₁ ω ∂μ₁‖ -
      (1 - deriv Real.sigmoid (r * Real.sqrt d)) * ∫ ω, ‖X₁ ω‖ ∂μ₁) :=
    mul_pos h12p (sub_pos.mpr ((lt_div_iff₀ hnorm_pos).mp hassump0))
  refine ⟨hmono, ?_, ?_, hpos_top⟩
  · intro α hα θ hθ
    let c : Ω₁ → ℝ := fun ω ↦
      p * (Real.sigmoid (-(inner ℝ (X₁ ω) θ)) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (inner ℝ (X₁ ω) θ) - 1) -
        (1 - p) * (Real.sigmoid (inner ℝ (X₁ ω) θ) ^ (1 - α⁻¹.toReal) *
          Real.sigmoid (-(inner ℝ (X₁ ω) θ)) - 1)
    have hcoeff_ae : ∀ᵐ ω ∂μ₁, |c ω| ≤ chiCoeff p (r * Real.sqrt d) α := by
      filter_upwards [hX_norm] with ω hω
      have hinner_le : |inner ℝ (X₁ ω) θ| ≤ r * Real.sqrt d := by
        rw [← Real.norm_eq_abs]
        exact (norm_inner_le_norm _ _).trans ((mul_le_mul hω (mem_paramBall_iff.mp hθ)
          (norm_nonneg θ) (Real.sqrt_nonneg d)).trans_eq (mul_comm _ _))
      exact abs_chiIntegrand_le_chiCoeff hp0 hp1 hM hexp_lt hα hinner_le
    have hgrad_int := integrable_skewIntegrand α hα p hX_meas hX_norm θ
    have hsmul_int : Integrable (fun ω ↦ (1 - 2 * p) • X₁ ω) μ₁ := hX_int.smul (1 - 2 * p)
    have hc_int : Integrable (fun ω ↦ c ω • X₁ ω) μ₁ := by
      refine (hgrad_int.add hsmul_int).congr (Eventually.of_forall fun ω ↦ ?_)
      simp only [Pi.add_apply, c, inner_neg_left, ← add_smul]; congr 1; ring
    have hsum_eq : skewSymmNoisyGrad α p μ₁ X₁ θ + (1 - 2 * p) • ∫ ω, X₁ ω ∂μ₁ =
        ∫ ω, c ω • X₁ ω ∂μ₁ := by
      rw [skewSymmNoisyGrad_def, ← integral_smul, ← integral_add hgrad_int hsmul_int]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      simp only [c, inner_neg_left, ← add_smul]; congr 1; ring
    have hnorm_sum_le : ‖skewSymmNoisyGrad α p μ₁ X₁ θ + (1 - 2 * p) • ∫ ω, X₁ ω ∂μ₁‖ ≤
        chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ := by
      rw [hsum_eq]
      calc
        ‖∫ ω, c ω • X₁ ω ∂μ₁‖ ≤ ∫ ω, ‖c ω • X₁ ω‖ ∂μ₁ := norm_integral_le_integral_norm _
        _ = ∫ ω, |c ω| * ‖X₁ ω‖ ∂μ₁ :=
          integral_congr_ae (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [norm_smul, Real.norm_eq_abs])
        _ ≤ ∫ ω, chiCoeff p (r * Real.sqrt d) α * ‖X₁ ω‖ ∂μ₁ := by
          refine integral_mono_ae (hc_int.norm.congr (Eventually.of_forall fun ω ↦ by
            dsimp only; rw [norm_smul, Real.norm_eq_abs])) (hX_norm_int.const_mul _) ?_
          filter_upwards [hcoeff_ae] with ω hω
          exact mul_le_mul_of_nonneg_right hω (norm_nonneg _)
        _ = chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ := integral_const_mul _ _
    have hrev : (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ - ‖skewSymmNoisyGrad α p μ₁ X₁ θ‖ ≤
        ‖skewSymmNoisyGrad α p μ₁ X₁ θ + (1 - 2 * p) • ∫ ω, X₁ ω ∂μ₁‖ := by
      have htri := norm_sub_le (skewSymmNoisyGrad α p μ₁ X₁ θ + (1 - 2 * p) • ∫ ω, X₁ ω ∂μ₁)
        (skewSymmNoisyGrad α p μ₁ X₁ θ)
      rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h12p] at htri; linarith
    linarith
  · intro α hα
    have hle_top : chiCoeff p (r * Real.sqrt d) α ≤ chiCoeff p (r * Real.sqrt d) ⊤ := by
      rcases eq_or_lt_of_le (le_top : α ≤ ⊤) with rfl | hlt
      · exact le_rfl
      · exact (hmono hα (Set.mem_Ici.mpr le_top) hlt).le
    rw [chiCoeff_top] at hle_top; nlinarith [hnorm_pos.le]

/-- Joint probability-space version of the repaired uniform lower bound for `noisyAlphaRiskGrad`,
derived via the skew-symmetric conditional reduction `noisyAlphaRiskGrad_eq_skewSymmNoisyGrad`. -/
theorem theorem_3_repaired_lower_bound_cond {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (hd : 0 < d) {r p : ℝ} (hr : 0 < r) (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → EuclideanSpace ℝ (Fin d)} (hX_meas : AEMeasurable X μ)
    (hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt d)
    {Y : Ω → ℝ} (hY_meas : Measurable Y) (hY_pm : ∀ ω, Y ω = 1 ∨ Y ω = -1)
    (hpos₁ : 0 < μ.real (Y ⁻¹' {1})) (hpos₂ : 0 < μ.real (Y ⁻¹' {-1}))
    (hskew : IsSkewSymmetricClassCond (μ[|Y ⁻¹' {1}]) X (μ[|Y ⁻¹' {-1}]) X)
    (hmean : ∫ ω, X ω ∂(μ[|Y ⁻¹' {1}]) ≠ 0)
    (hassump0 : 1 - deriv Real.sigmoid (r * Real.sqrt d) <
      ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ / ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]))
    (hsmall : SmallRadiusAlphaCond p r d) :
    StrictMonoOn (chiCoeff p (r * Real.sqrt d)) (Set.Ici 1) ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞), ∀ θ ∈ paramBall d r,
        (1 - 2 * p) * ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
            chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) ≤
          ‖noisyAlphaRiskGrad α p μ X Y θ‖) ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞),
        (1 - 2 * p) * (‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
            (1 - deriv Real.sigmoid (r * Real.sqrt d)) * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}])) ≤
          (1 - 2 * p) * ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
            chiCoeff p (r * Real.sqrt d) α * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}])) ∧
      0 < (1 - 2 * p) * (‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
        (1 - deriv Real.sigmoid (r * Real.sqrt d)) * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}])) := by
  have hs₁ : μ (Y ⁻¹' {1}) ≠ 0 := fun h0 ↦ by simp [Measure.real_def, h0] at hpos₁
  have hprob₁ : IsProbabilityMeasure (μ[|Y ⁻¹' {1}]) :=
    ProbabilityTheory.cond_isProbabilityMeasure hs₁
  have hmain := theorem_3_repaired_lower_bound hd hr hp0 hp1
    (hX_meas.mono_ac ProbabilityTheory.cond_absolutelyContinuous).aestronglyMeasurable
    (ProbabilityTheory.cond_absolutelyContinuous hX_norm) hmean hassump0 hsmall
  refine ⟨hmain.1, fun α hα θ hθ ↦ ?_, hmain.2.2.1, hmain.2.2.2⟩
  rw [noisyAlphaRiskGrad_eq_skewSymmNoisyGrad α p hX_meas hX_norm hY_meas hY_pm
    hpos₁ hpos₂ hskew θ]
  exact hmain.2.1 α hα θ hθ

private noncomputable def pythagPos : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, 3 / 5]

private noncomputable def pythagNeg : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![4 / 5, -(3 / 5)]

private lemma norm_pythagPos : ‖pythagPos‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [pythagPos]; norm_num

private lemma norm_pythagNeg : ‖pythagNeg‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [pythagNeg]; norm_num

private lemma norm_pythagMean :
    ‖(WithLp.toLp 2 ![4 / 5, 0] : EuclideanSpace ℝ (Fin 2))‖ = 4 / 5 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs]
  rw [show |(4 / 5 : ℝ)| ^ 2 + |(0 : ℝ)| ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma linearIndependent_pythag : LinearIndependent ℝ ![pythagPos, pythagNeg] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hg
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) hg
  simp [Fin.sum_univ_two, pythagPos, pythagNeg] at h0 h1
  intro i; fin_cases i
  · change g 0 = 0; linarith
  · change g 1 = 0; linarith

private lemma two_dim_witness_bounds :
    1 - deriv Real.sigmoid ((1 / 10 : ℝ) * Real.sqrt (2 : ℕ)) < 4 / 5 ∧
      SmallRadiusAlphaCond (1 / 10) (1 / 10) 2 := by
  let M : ℝ := (1 / 10 : ℝ) * Real.sqrt (2 : ℕ)
  have hsqrt2_lt : Real.sqrt (2 : ℕ) < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hM_pos : 0 < M := mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hM_lt : M < 1 / 5 :=
    (mul_lt_mul_of_pos_left hsqrt2_lt (by norm_num : (0 : ℝ) < 1 / 10)).trans_eq (by norm_num)
  have hexp_neg_gt : (4 / 5 : ℝ) < Real.exp (-M) :=
    (by linarith [Real.add_one_lt_exp (by norm_num : -(1 / 5 : ℝ) ≠ 0)] :
      (4 / 5 : ℝ) < Real.exp (-(1 / 5))).trans (Real.exp_lt_exp.mpr (by linarith))
  have hexp_neg_lt : Real.exp (-M) < 1 := by simpa using Real.exp_lt_exp.mpr (by linarith : -M < 0)
  have hexp_lt : Real.exp M < 5 / 4 := by
    rw [← inv_inv (Real.exp M), ← Real.exp_neg]
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 4 / 5) hexp_neg_gt
  have hsig_gt : (1 / 2 : ℝ) < Real.sigmoid M := by
    rw [Real.sigmoid_def]
    simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + Real.exp (-M)) (by linarith)
  have hsig_lt : Real.sigmoid M < 5 / 9 := by
    rw [Real.sigmoid_def]
    simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 9 / 5) (by linarith)
  refine ⟨by change 1 - deriv Real.sigmoid M < 4 / 5; rw [Real.deriv_sigmoid]; nlinarith,
    fun α hα ↦ ?_⟩
  have hinv_le : α⁻¹.toReal ≤ 1 := by
    rcases eq_or_ne α ⊤ with rfl | htop
    · simp
    · rw [ENNReal.toReal_inv]
      exact inv_le_one_of_one_le₀ (by simpa using ENNReal.toReal_mono htop hα)
  have hexp_le : Real.exp (M * α⁻¹.toReal) ≤ Real.exp M := Real.exp_le_exp.mpr (by nlinarith)
  have hlog_pos : 0 < Real.log (Real.exp M + 1) := Real.log_pos (by linarith [Real.exp_pos M])
  have hlog_eq : Real.log (Real.exp M + 1) = M + Real.log (Real.exp (-M) + 1) := by
    have hfac : Real.exp M + 1 = Real.exp M * (Real.exp (-M) + 1) := by
      rw [mul_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, add_comm]
    rw [hfac, Real.log_mul (Real.exp_pos M).ne' (by positivity), Real.log_exp]
  have hlog_neg_lb : (4 / 9 : ℝ) < Real.log (Real.exp (-M) + 1) :=
    (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 9 / 5)] :
      (4 / 9 : ℝ) ≤ Real.log (9 / 5)).trans_lt (Real.log_lt_log (by norm_num) (by linarith))
  have hp_inv : ((1 / 10 : ℝ)⁻¹ - 1) = 9 := by norm_num
  change Real.exp (M * α⁻¹.toReal) * Real.log (Real.exp M + 1) <
    ((1 / 10 : ℝ)⁻¹ - 1) * Real.log (Real.exp (-M) + 1)
  calc Real.exp (M * α⁻¹.toReal) * Real.log (Real.exp M + 1) ≤
        Real.exp M * Real.log (Real.exp M + 1) := mul_le_mul_of_nonneg_right hexp_le hlog_pos.le
    _ < (5 / 4 : ℝ) * Real.log (Real.exp M + 1) := mul_lt_mul_of_pos_right hexp_lt hlog_pos
    _ = (5 / 4 : ℝ) * (M + Real.log (Real.exp (-M) + 1)) := by rw [hlog_eq]
    _ < ((1 / 10 : ℝ)⁻¹ - 1) * Real.log (Real.exp (-M) + 1) := by rw [hp_inv]; linarith

/-- Two-dimensional non-Dirac positive-class witness for `theorem_3_repaired_lower_bound`
($d = 2$, $r = 1/10$, $p = 1/10$, uniform distribution over the linearly independent vectors
$(4/5, 3/5)$ and $(4/5, -3/5)$ in $[-1, 1]^2$, exhibiting a strict Jensen moment gap
$\|\mathbb{E}[X_1]\|_2 = 4/5 < 1 = \mathbb{E}[\|X_1\|_2]$ and a uniform strictly positive lower
bound on `skewSymmNoisyGrad`). -/
theorem theorem_3_nonvacuity_witness :
    ∃ (r p : ℝ) (μ₁ : Measure Bool) (X₁ : Bool → EuclideanSpace ℝ (Fin 2)),
      0 < r ∧ 0 < p ∧ p < 1 / 2 ∧ IsProbabilityMeasure μ₁ ∧
      0 < μ₁.real {true} ∧ 0 < μ₁.real {false} ∧
      LinearIndependent ℝ ![X₁ true, X₁ false] ∧ AEStronglyMeasurable X₁ μ₁ ∧
      (∀ᵐ ω ∂μ₁, ∀ i : Fin 2, (X₁ ω).ofLp i ∈ Set.Icc (-1) 1) ∧
      (∀ᵐ ω ∂μ₁, ‖X₁ ω‖ ≤ Real.sqrt (2 : ℕ)) ∧
      ∫ ω, X₁ ω ∂μ₁ ≠ 0 ∧ ‖∫ ω, X₁ ω ∂μ₁‖ < ∫ ω, ‖X₁ ω‖ ∂μ₁ ∧
      1 - deriv Real.sigmoid (r * Real.sqrt (2 : ℕ)) <
        ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ ∧
      SmallRadiusAlphaCond p r 2 ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞), ∀ θ ∈ paramBall 2 r,
        0 < (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ -
          chiCoeff p (r * Real.sqrt (2 : ℕ)) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ ∧
        (1 - 2 * p) * ‖∫ ω, X₁ ω ∂μ₁‖ -
            chiCoeff p (r * Real.sqrt (2 : ℕ)) α * ∫ ω, ‖X₁ ω‖ ∂μ₁ ≤
          ‖skewSymmNoisyGrad α p μ₁ X₁ θ‖) := by
  let μ₁ : Measure Bool := bernoulliBoolMeasure (1 / 2)
  let X₁ : Bool → EuclideanSpace ℝ (Fin 2) := fun b ↦ if b then pythagPos else pythagNeg
  have hprob : IsProbabilityMeasure μ₁ :=
    isProbabilityMeasure_bernoulliBoolMeasure (by norm_num) (by norm_num)
  have hhalf : ENNReal.ofReal (1 - 2⁻¹ : ℝ) = (2⁻¹ : ℝ≥0∞) := by
    rw [show (1 - 2⁻¹ : ℝ) = 2⁻¹ by norm_num, ← one_div, ENNReal.ofReal_div_of_pos (by norm_num)]
    simp
  have hpos_t : 0 < μ₁.real {true} := by
    rw [Measure.real_def]; simp [μ₁, bernoulliBoolMeasure, hhalf, one_div]
  have hpos_f : 0 < μ₁.real {false} := by
    rw [Measure.real_def]; simp [μ₁, bernoulliBoolMeasure, hhalf, one_div]
  have hX_norm : ∀ᵐ ω ∂μ₁, ‖X₁ ω‖ ≤ Real.sqrt (2 : ℕ) :=
    Eventually.of_forall fun b ↦ by cases b <;> simp [X₁, norm_pythagPos, norm_pythagNeg]
  have hmean : ∫ ω, X₁ ω ∂μ₁ = WithLp.toLp 2 ![4 / 5, 0] := by
    rw [integral_bernoulliBoolMeasure (by norm_num) (by norm_num)]
    ext i; fin_cases i <;> simp [X₁, pythagPos, pythagNeg] <;> norm_num
  have hmean_norm : ‖∫ ω, X₁ ω ∂μ₁‖ = 4 / 5 := by rw [hmean, norm_pythagMean]
  have hnorm_int : ∫ ω, ‖X₁ ω‖ ∂μ₁ = 1 := by
    rw [integral_bernoulliBoolMeasure (by norm_num) (by norm_num)]
    simp [X₁, norm_pythagPos, norm_pythagNeg]
  have hmean_ne : ∫ ω, X₁ ω ∂μ₁ ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hmean_norm; norm_num at hmean_norm
  have ⟨hd_sig, hsmall⟩ := two_dim_witness_bounds
  have hassump0 : 1 - deriv Real.sigmoid ((1 / 10 : ℝ) * Real.sqrt (2 : ℕ)) <
      ‖∫ ω, X₁ ω ∂μ₁‖ / ∫ ω, ‖X₁ ω‖ ∂μ₁ := by rw [hmean_norm, hnorm_int, div_one]; exact hd_sig
  have hmain := theorem_3_repaired_lower_bound (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 1 / 10)
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1 / 2)
    continuous_of_discreteTopology.aestronglyMeasurable hX_norm hmean_ne hassump0 hsmall
  refine ⟨1 / 10, 1 / 10, μ₁, X₁, by norm_num, by norm_num, by norm_num, hprob, hpos_t, hpos_f,
    by simpa [X₁] using linearIndependent_pythag,
    continuous_of_discreteTopology.aestronglyMeasurable,
    Eventually.of_forall fun b i ↦ by
      cases b <;> fin_cases i <;> simp [X₁, pythagPos, pythagNeg] <;> norm_num,
    hX_norm, hmean_ne, by rw [hmean_norm, hnorm_int]; norm_num, hassump0, hsmall,
    fun α hα θ hθ ↦ ⟨lt_of_lt_of_le hmain.2.2.2 (hmain.2.2.1 α hα), hmain.2.1 α hα θ hθ⟩⟩

/-- Two-dimensional joint probability-space non-vacuity witness for
`theorem_3_repaired_lower_bound_cond` ($d = 2$, $r = 1/10$, $p = 1/10$, uniform distribution over
four points in $[-1, 1]^2 \times \{-1, +1\}$ with non-Dirac positive-class conditional over the
linearly independent vectors $(4/5, 3/5)$ and $(4/5, -3/5)$, strict Jensen moment gap
$\|\mathbb{E}[X \mid Y = 1]\|_2 = 4/5 < 1 = \mathbb{E}[\|X\|_2 \mid Y = 1]$, and uniform strictly
positive lower bound on `noisyAlphaRiskGrad`). -/
theorem theorem_3_cond_nonvacuity_witness :
    ∃ (r p : ℝ) (μ : Measure (Fin 4)) (X : Fin 4 → EuclideanSpace ℝ (Fin 2)) (Y : Fin 4 → ℝ),
      0 < r ∧ 0 < p ∧ p < 1 / 2 ∧ IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧
      (∀ᵐ ω ∂μ, ∀ i : Fin 2, (X ω).ofLp i ∈ Set.Icc (-1) 1) ∧
      (∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt (2 : ℕ)) ∧
      Measurable Y ∧ (∀ ω, Y ω = 1 ∨ Y ω = -1) ∧
      0 < μ.real (Y ⁻¹' {1}) ∧ 0 < μ.real (Y ⁻¹' {-1}) ∧
      0 < (μ[|Y ⁻¹' {1}]).real {0} ∧ 0 < (μ[|Y ⁻¹' {1}]).real {1} ∧
      LinearIndependent ℝ ![X 0, X 1] ∧
      IsSkewSymmetricClassCond (μ[|Y ⁻¹' {1}]) X (μ[|Y ⁻¹' {-1}]) X ∧
      ∫ ω, X ω ∂(μ[|Y ⁻¹' {1}]) ≠ 0 ∧
      ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ < ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) ∧
      1 - deriv Real.sigmoid (r * Real.sqrt (2 : ℕ)) <
        ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ / ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) ∧
      SmallRadiusAlphaCond p r 2 ∧
      (∀ α ∈ Set.Ici (1 : ℝ≥0∞), ∀ θ ∈ paramBall 2 r,
        0 < (1 - 2 * p) * ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
          chiCoeff p (r * Real.sqrt (2 : ℕ)) α * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) ∧
        (1 - 2 * p) * ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ -
            chiCoeff p (r * Real.sqrt (2 : ℕ)) α * ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) ≤
          ‖noisyAlphaRiskGrad α p μ X Y θ‖) := by
  let μ : Measure (Fin 4) :=
    (4⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1 + Measure.dirac 2 + Measure.dirac 3)
  let ν₁ : Measure (Fin 4) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
  let ν₂ : Measure (Fin 4) := (2⁻¹ : ℝ≥0∞) • (Measure.dirac 2 + Measure.dirac 3)
  let X : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![pythagPos, pythagNeg, -pythagPos, -pythagNeg]
  let Y : Fin 4 → ℝ := ![1, 1, -1, -1]
  have h2inv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel (by simp) (by simp)
  have h4_eq : (4 : ℝ≥0∞)⁻¹ = 2⁻¹ * 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]
  have h2_mul_4inv : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by rw [h4_eq, ← mul_assoc, h2inv, one_mul]
  have hprob : IsProbabilityMeasure μ := by
    refine ⟨?_⟩; simp only [μ, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [show (1 + 1 + 1 + 1 : ℝ≥0∞) = 4 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hpre₁ : Y ⁻¹' {1} = ({0, 1} : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num [Y]
  have hpre₂ : Y ⁻¹' {-1} = ({2, 3} : Set (Fin 4)) := by ext i; fin_cases i <;> norm_num [Y]
  have hμ₁_val : μ (Y ⁻¹' {1}) = 2⁻¹ := by
    rw [hpre₁]; simp only [μ, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    norm_num [h4_eq]; rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hμ₂_val : μ (Y ⁻¹' {-1}) = 2⁻¹ := by
    rw [hpre₂]; simp only [μ, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.of_discrete]
    norm_num [h4_eq]; rw [mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  have hpos₁ : 0 < μ.real (Y ⁻¹' {1}) := by rw [Measure.real_def, hμ₁_val]; norm_num
  have hpos₂ : 0 < μ.real (Y ⁻¹' {-1}) := by rw [Measure.real_def, hμ₂_val]; norm_num
  have hcond₁ : μ[|Y ⁻¹' {1}] = ν₁ := by
    rw [ProbabilityTheory.cond, hμ₁_val, inv_inv, hpre₁, Measure.ext_iff_singleton]
    intro i; fin_cases i <;>
      simp [μ, ν₁, smul_apply, add_apply, Measure.restrict_apply, h2_mul_4inv]
  have hcond₂ : μ[|Y ⁻¹' {-1}] = ν₂ := by
    rw [ProbabilityTheory.cond, hμ₂_val, inv_inv, hpre₂, Measure.ext_iff_singleton]
    intro i; fin_cases i <;>
      simp [μ, ν₂, smul_apply, add_apply, Measure.restrict_apply, h2_mul_4inv]
  have hskew : IsSkewSymmetricClassCond (μ[|Y ⁻¹' {1}]) X (μ[|Y ⁻¹' {-1}]) X := by
    rw [IsSkewSymmetricClassCond_def, hcond₁, hcond₂, Measure.ext_iff]; intro s hs
    classical simp [ν₁, ν₂, Measure.map_apply Measurable.of_discrete hs,
      Measure.dirac_apply' _ (Measurable.of_discrete hs), Set.indicator_apply, X]
  have hX_norm : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ Real.sqrt (2 : ℕ) :=
    Eventually.of_forall fun i ↦ by fin_cases i <;> simp [X, norm_pythagPos, norm_pythagNeg]
  have hY_pm : ∀ ω : Fin 4, Y ω = 1 ∨ Y ω = -1 := fun i ↦ by fin_cases i <;> simp [Y]
  have hmean : ∫ ω, X ω ∂(μ[|Y ⁻¹' {1}]) = WithLp.toLp 2 ![4 / 5, 0] := by
    rw [hcond₁, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    ext i; fin_cases i <;> simp [X, pythagPos, pythagNeg]; norm_num
  have hmean_norm : ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ = 4 / 5 := by rw [hmean, norm_pythagMean]
  have hnorm_int : ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) = 1 := by
    rw [hcond₁, integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp)), integral_dirac, integral_dirac, ENNReal.toReal_inv,
      ENNReal.toReal_ofNat]
    simp [X, norm_pythagPos, norm_pythagNeg]; norm_num
  have hmean_ne : ∫ ω, X ω ∂(μ[|Y ⁻¹' {1}]) ≠ 0 := fun h ↦ by
    rw [h, norm_zero] at hmean_norm; norm_num at hmean_norm
  have ⟨hd_sig, hsmall⟩ := two_dim_witness_bounds
  have hassump0 : 1 - deriv Real.sigmoid ((1 / 10 : ℝ) * Real.sqrt (2 : ℕ)) <
      ‖∫ ω, X ω ∂(μ[|Y ⁻¹' {1}])‖ / ∫ ω, ‖X ω‖ ∂(μ[|Y ⁻¹' {1}]) := by
    rw [hmean_norm, hnorm_int, div_one]; exact hd_sig
  have hmain := theorem_3_repaired_lower_bound_cond (r := 1 / 10) (p := 1 / 10) (by decide : 0 < 2)
    (by norm_num) (by norm_num) (by norm_num) Measurable.of_discrete.aemeasurable hX_norm
    Measurable.of_discrete hY_pm hpos₁ hpos₂ hskew hmean_ne hassump0 hsmall
  refine ⟨1 / 10, 1 / 10, μ, X, Y, by norm_num, by norm_num, by norm_num, hprob,
    Measurable.of_discrete.aemeasurable, Eventually.of_forall fun ω i ↦ by
      fin_cases ω <;> fin_cases i <;> simp [X, pythagPos, pythagNeg] <;> norm_num,
    hX_norm, Measurable.of_discrete, hY_pm, hpos₁, hpos₂,
    by rw [hcond₁, Measure.real_def]; simp [ν₁, smul_apply, add_apply],
    by rw [hcond₁, Measure.real_def]; simp [ν₁, smul_apply, add_apply],
    by simpa [X] using linearIndependent_pythag, hskew, hmean_ne,
    by rw [hmean_norm, hnorm_int]; norm_num, hassump0, hsmall,
    fun α hα θ hθ ↦ ⟨lt_of_lt_of_le hmain.2.2.2 (hmain.2.2.1 α hα), hmain.2.1 α hα θ hθ⟩⟩

end UniformLowerBound

end Papers.arxiv_2302_09114

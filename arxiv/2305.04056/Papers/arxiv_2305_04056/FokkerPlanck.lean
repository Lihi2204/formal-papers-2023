module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04056.Defs
public import Papers.arxiv_2305_04056.SamplePathEquivalence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Algebra.Support

import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Delay Fokker–Planck Operators and Weak Delay Fokker–Planck Equation

Formalization of the Delay Fokker–Planck differential operators and the weak form of Theorem 2.1
(`\label{NewThm}`, `paper.tex:128-144`) for `arXiv:2305.04056v1` inside
`namespace Papers.arxiv_2305_04056` under standard Lean axioms (see `FokkerPlanckPDE.lean` for
the strong density PDE, diffusion-covariance invariance, and non-vacuous Gaussian witness):

1. **Differential & Flux Operators**: `eucPartialDeriv`, `delayFpeWeakGen`,
   `delayFpeDriftFlux`, `delayFpeDiffFlux`, and `delayFpeRhs`.
2. **Weak Delay Fokker–Planck Equation**: `weakDelayFokkerPlanck_integral` and
   `weakDelayFokkerPlanck_deriv` via the multidimensional Itô formula.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

/-! ### 1. Differential Operators and Weak / Strong Delay Fokker–Planck Definitions -/

/-- Partial derivative `∂_i ψ(y)` of `ψ : EuclideanSpace ℝ (Fin N) → ℝ` along the `i`-th
coordinate basis vector `EuclideanSpace.single i (1 : ℝ)`. -/
def eucPartialDeriv {N : ℕ} (i : Fin N) (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ))

/-- Function-level unfolding identity for `eucPartialDeriv`. -/
theorem eucPartialDeriv_def {N : ℕ} (i : Fin N) (ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    eucPartialDeriv i ψ = fun y ↦ fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Pointwise evaluation identity for `eucPartialDeriv`. -/
@[simp]
theorem eucPartialDeriv_apply {N : ℕ} (i : Fin N) (ψ : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    eucPartialDeriv i ψ y = fderiv ℝ ψ y (EuclideanSpace.single i (1 : ℝ)) := by rfl

/-- Weak Delay Fokker–Planck generator `L_{f, G} F (y, yD, s)` acting on a `C²` test function
`F : EuclideanSpace ℝ (Fin N) → ℝ`. -/
def delayFpeWeakGen {N M q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (yD : Fin q → EuclideanSpace ℝ (Fin N)) (s : ℝ≥0) : ℝ :=
  (∑ i : Fin N, (f y yD s).ofLp i * eucPartialDeriv i F y) +
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      (G y yD s * (G y yD s)ᵀ) i j * eucPartialDeriv i (eucPartialDeriv j F) y

/-- Unfolding identity for `delayFpeWeakGen`. -/
theorem delayFpeWeakGen_def {N M q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (yD : Fin q → EuclideanSpace ℝ (Fin N)) (s : ℝ≥0) :
    delayFpeWeakGen f G F y yD s =
      (∑ i : Fin N, (f y yD s).ofLp i * eucPartialDeriv i F y) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          (G y yD s * (G y yD s)ᵀ) i j * eucPartialDeriv i (eucPartialDeriv j F) y := by rfl

/-- Integrated drift probability flux `∫ f_i(y, yD, s) P(y, s; yD, s - τ) dyD`. -/
def delayFpeDriftFlux {N q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ yD : Fin q → EuclideanSpace ℝ (Fin N), (f y yD s.toNNReal).ofLp i * pJoint s y yD

/-- Unfolding identity for `delayFpeDriftFlux`. -/
theorem delayFpeDriftFlux_def {N q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (i : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    delayFpeDriftFlux f pJoint s i y =
      ∫ yD : Fin q → EuclideanSpace ℝ (Fin N),
        (f y yD s.toNNReal).ofLp i * pJoint s y yD := by rfl

/-- Integrated diffusion-covariance probability flux
`∫ (G Gᵀ)_{ij}(y, yD, s) P(y, s; yD, s - τ) dyD`. -/
def delayFpeDiffFlux {N M q : ℕ}
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ yD : Fin q → EuclideanSpace ℝ (Fin N),
    (G y yD s.toNNReal * (G y yD s.toNNReal)ᵀ) i j * pJoint s y yD

/-- Unfolding identity for `delayFpeDiffFlux`. -/
theorem delayFpeDiffFlux_def {N M q : ℕ}
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    delayFpeDiffFlux G pJoint s i j y =
      ∫ yD : Fin q → EuclideanSpace ℝ (Fin N),
        (G y yD s.toNNReal * (G y yD s.toNNReal)ᵀ) i j * pJoint s y yD := by rfl

/-- Right-hand side of the strong Delay Fokker–Planck PDE:
`-∑_i ∂_{y_i} J_i(y, s) + (1/2) ∑_{i, j} ∂_{y_i} ∂_{y_j} D_{ij}(y, s)`. -/
def delayFpeRhs {N M q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(∑ i : Fin N, eucPartialDeriv i (delayFpeDriftFlux f pJoint s i) y) +
    (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
      eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint s i j)) y

/-- Unfolding identity for `delayFpeRhs`. -/
theorem delayFpeRhs_def {N M q : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (pJoint : ℝ → EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ)
    (s : ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    delayFpeRhs f G pJoint s y =
      -(∑ i : Fin N, eucPartialDeriv i (delayFpeDriftFlux f pJoint s i) y) +
        (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
          eucPartialDeriv i (eucPartialDeriv j (delayFpeDiffFlux G pJoint s i j)) y := by rfl

/-! ### 2. Weak Delay Fokker–Planck Equation -/

section WeakDelayFokkerPlanck

private lemma euclideanSpace_eq_sum_single {N : ℕ} (v : EuclideanSpace ℝ (Fin N)) :
    v = ∑ i : Fin N, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma fderiv_euclidean_eq_sum {N : ℕ} (L : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    L v = ∑ i : Fin N, v.ofLp i * L (EuclideanSpace.single i (1 : ℝ)) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Second coordinate partial derivative of a `C²` function in terms of its second Fréchet
derivative. -/
theorem eucPartialDeriv_eucPartialDeriv_eq {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F) (i j : Fin N) (y : EuclideanSpace ℝ (Fin N)) :
    eucPartialDeriv i (eucPartialDeriv j F) y =
      fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i (1 : ℝ))
        (EuclideanSpace.single j (1 : ℝ)) := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) y :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) y
  have hclm : HasFDerivAt
      (fun z ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)) (fderiv ℝ F z))
      ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).comp
        (fderiv ℝ (fderiv ℝ F) y)) y :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).hasFDerivAt.comp y
      hdiff.hasFDerivAt
  have heq : eucPartialDeriv j F =
      fun z ↦ ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ)) (fderiv ℝ F z) :=
    rfl
  rw [eucPartialDeriv_apply, heq, hclm.fderiv]
  rfl

private lemma ito_generator_eq_delayFpeWeakGen {N M q : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F)
    (f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N))
    (G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ)
    (y : EuclideanSpace ℝ (Fin N)) (yD : Fin q → EuclideanSpace ℝ (Fin N)) (s : ℝ≥0) :
    fderiv ℝ F y (f y yD s) +
      (1 / 2 : ℝ) * ∑ k : Fin M, fderiv ℝ (fderiv ℝ F) y
        (WithLp.toLp 2 fun i ↦ G y yD s i k) (WithLp.toLp 2 fun i ↦ G y yD s i k) =
      delayFpeWeakGen f G F y yD s := by
  rw [delayFpeWeakGen_def, fderiv_euclidean_eq_sum (fderiv ℝ F y) (f y yD s)]
  congr 1
  · congr 1
    have hterm (k : Fin M) :
        fderiv ℝ (fderiv ℝ F) y
            (WithLp.toLp 2 fun i ↦ G y yD s i k) (WithLp.toLp 2 fun i ↦ G y yD s i k) =
          ∑ i : Fin N, ∑ j : Fin N, (G y yD s i k * G y yD s j k) *
            eucPartialDeriv i (eucPartialDeriv j F) y := by
      rw [fderiv_euclidean_eq_sum (fderiv ℝ (fderiv ℝ F) y
        (WithLp.toLp 2 fun i ↦ G y yD s i k))]
      have hf1 : ∀ j : Fin N,
          fderiv ℝ (fderiv ℝ F) y (WithLp.toLp 2 fun i ↦ G y yD s i k)
            (EuclideanSpace.single j (1 : ℝ)) =
          ∑ i : Fin N, G y yD s i k * eucPartialDeriv i (eucPartialDeriv j F) y := by
        intro j
        have hlin : fderiv ℝ (fderiv ℝ F) y (WithLp.toLp 2 fun i ↦ G y yD s i k) =
            ∑ i : Fin N, G y yD s i k •
              fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i (1 : ℝ)) := by
          conv_lhs => rw [euclideanSpace_eq_sum_single (WithLp.toLp 2 fun i ↦ G y yD s i k)]
          simp only [map_sum, map_smul]
        rw [hlin, sum_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_apply, smul_eq_mul, eucPartialDeriv_eucPartialDeriv_eq hF]
      have hsub :
          (∑ j : Fin N, (WithLp.toLp 2 fun i ↦ G y yD s i k).ofLp j *
            (fderiv ℝ (fderiv ℝ F) y (WithLp.toLp 2 fun i ↦ G y yD s i k))
              (EuclideanSpace.single j (1 : ℝ))) =
          ∑ j : Fin N, ∑ i : Fin N,
            G y yD s j k * (G y yD s i k * eucPartialDeriv i (eucPartialDeriv j F) y) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hf1 j, Finset.mul_sum]
      rw [hsub, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.mul_apply]
    simp only [Matrix.transpose_apply]

private lemma brownianIntegrable_ite_le_of_memLp_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0} {K : Ω → ℝ} (hK : MemLp K 2 P)
    (hbdd : ∀ᵐ ω ∂P, ∀ s ≤ T, |H s ω| ≤ K ω) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then H s ω else 0) := by
  refine ⟨(hH.ite_le_const T).isStronglyPredictable, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hK_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (K p.2) ^ 2) ((timeMeasure S).prod P) :=
    hK.integrable_sq.comp_snd (timeMeasure S)
  have hK_lp : MemLp (fun p : ℝ≥0 × Ω ↦ K p.2) 2 ((timeMeasure S).prod P) :=
    (memLp_two_iff_integrable_sq (hK.aestronglyMeasurable.comp_snd)).mpr hK_prod
  have hsm : AEStronglyMeasurable
      (Function.uncurry fun s ω ↦ if s ≤ T then H s ω else 0) ((timeMeasure S).prod P) :=
    ((hH.ite_le_const T).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine hK_lp.mono' hsm ?_
  have hnull : ((timeMeasure S).prod P)
      {p : ℝ≥0 × Ω | ¬ ∀ s ≤ T, |H s p.2| ≤ K p.2} = 0 := by
    rw [show {p : ℝ≥0 × Ω | ¬ ∀ s ≤ T, |H s p.2| ≤ K p.2} =
        Set.univ ×ˢ {ω : Ω | ¬ ∀ s ≤ T, |H s ω| ≤ K ω} by ext ⟨s, ω⟩; simp,
      Measure.prod_prod, ae_iff.mp hbdd, mul_zero]
  filter_upwards [ae_iff.mpr hnull] with p hp
  dsimp only [Function.uncurry, Real.norm_eq_abs]
  by_cases hpT : p.1 ≤ T
  · rw [ite_eq_left hpT]; exact hp p.1 hpT
  · rw [ite_eq_right hpT, abs_zero]
    exact (abs_nonneg (H 0 p.2)).trans (hp 0 bot_le)

private lemma ae_continuous_delayedEval_of_sol {N M q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ delayedEval τ φ Y t ω) := by
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  filter_upwards [hY'.2.1, hY'.2.2.1] with ω hc h0
  exact delayedEval_continuous τ hc hφ h0

/-- First coordinate partial derivative of a `C²` function is `C¹`. -/
theorem contDiff_eucPartialDeriv_one {N : ℕ} {F : EuclideanSpace ℝ (Fin N) → ℝ}
    (hF : ContDiff ℝ 2 F) (j : Fin N) :
    ContDiff ℝ 1 (eucPartialDeriv j F) :=
  (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).contDiff.comp
    (hF.fderiv_right (m := 1) (by norm_num))

/-- Joint continuity of the weak Delay Fokker–Planck generator `delayFpeWeakGen f G F` when `f` and
`G` are jointly continuous and `F` is `C²`. -/
theorem continuous_delayFpeWeakGen {N M q : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F) :
    Continuous fun p :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
      delayFpeWeakGen f G F p.1 p.2.1 p.2.2 := by
  simp_rw [delayFpeWeakGen_def]
  refine (continuous_finsetSum Finset.univ fun i _ ↦ ?_).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_))
  · have hfi := (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf_cont
    have hDi : Continuous (eucPartialDeriv i F) := (contDiff_eucPartialDeriv_one hF i).continuous
    exact hfi.mul (hDi.comp continuous_fst)
  · have hGmul : Continuous fun p :
        EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (G p.1 p.2.1 p.2.2 * (G p.1 p.2.1 p.2.2)ᵀ) i j := by
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
      exact continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp ((continuous_apply i).comp hG_cont)).mul
          ((continuous_apply k).comp ((continuous_apply j).comp hG_cont))
    have hDij : Continuous (eucPartialDeriv i (eucPartialDeriv j F)) :=
      (((contDiff_eucPartialDeriv_one hF j).fderiv_right
        (m := 0) (by norm_num)).continuous).clm_apply continuous_const
    exact hGmul.mul (hDij.comp continuous_fst)

private lemma norm_euclideanSingle_le_one {N : ℕ} (i : Fin N) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]
  simp [EuclideanSpace.single]

/-- Uniform bounds on all first and second partial derivatives of a compactly supported `C²`
function `F : EuclideanSpace ℝ (Fin N) → ℝ`. -/
theorem eucPartialDeriv_norm_bound {N : ℕ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F) (hF_supp : HasCompactSupport F) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      (∀ i y, |eucPartialDeriv i F y| ≤ C₁) ∧
      (∀ i j y, |eucPartialDeriv i (eucPartialDeriv j F) y| ≤ C₂) := by
  obtain ⟨C₁', hC₁'⟩ :=
    ((hF.fderiv_right (m := 1) (by norm_num)).continuous).bounded_above_of_compact_support
      (hF_supp.fderiv (𝕜 := ℝ))
  obtain ⟨C₂', hC₂'⟩ :=
    (((hF.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuous).bounded_above_of_compact_support
      ((hF_supp.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ))
  refine ⟨max C₁' 0, max C₂' 0, le_max_right _ _, le_max_right _ _, fun i y ↦ ?_, fun i j y ↦ ?_⟩
  · rw [eucPartialDeriv_apply]
    calc |fderiv ℝ F y (EuclideanSpace.single i (1 : ℝ))|
        ≤ ‖fderiv ℝ F y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖ := (fderiv ℝ F y).le_opNorm _
      _ ≤ C₁' * 1 := mul_le_mul (hC₁' y) (norm_euclideanSingle_le_one i) (norm_nonneg _)
          ((norm_nonneg _).trans (hC₁' y))
      _ ≤ max C₁' 0 := by linarith [le_max_left C₁' 0]
  · rw [eucPartialDeriv_eucPartialDeriv_eq hF]
    have h1 := norm_euclideanSingle_le_one i
    have h2 := norm_euclideanSingle_le_one j
    have hnn : 0 ≤ ‖fderiv ℝ (fderiv ℝ F) y‖ := norm_nonneg (fderiv ℝ (fderiv ℝ F) y)
    have hc := hC₂' y
    calc |fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))|
        ≤ ‖fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i (1 : ℝ))‖ *
            ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          (fderiv ℝ (fderiv ℝ F) y (EuclideanSpace.single i (1 : ℝ))).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) y‖ * ‖EuclideanSpace.single i (1 : ℝ)‖) *
            ‖EuclideanSpace.single j (1 : ℝ)‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ F) y).le_opNorm _) (norm_nonneg _)
      _ ≤ C₂' * 1 * 1 := by
          refine mul_le_mul (mul_le_mul hc h1 (norm_nonneg _) (hnn.trans hc)) h2
            (norm_nonneg _) (mul_nonneg (hnn.trans hc) zero_le_one)
      _ ≤ max C₂' 0 := by linarith [le_max_left C₂' 0]

private lemma delayFpeWeakGen_abs_le {N M q : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {F : EuclideanSpace ℝ (Fin N) → ℝ} {C₁ C₂ kf kg : ℝ}
    (hkf : 0 ≤ kf) (hkg : 0 ≤ kg)
    (hD₁ : ∀ i y, |eucPartialDeriv i F y| ≤ C₁)
    (hD₂ : ∀ i j y, |eucPartialDeriv i (eucPartialDeriv j F) y| ≤ C₂)
    {y : EuclideanSpace ℝ (Fin N)} {yD : Fin q → EuclideanSpace ℝ (Fin N)} {s : ℝ≥0}
    (hf_le : ∀ i, |(f y yD s).ofLp i| ≤ kf) (hG_le : ∀ i k, |G y yD s i k| ≤ kg) :
    |delayFpeWeakGen f G F y yD s| ≤
      (N : ℝ) * C₁ * kf + (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (M : ℝ) * C₂ * kg ^ 2 := by
  rw [delayFpeWeakGen_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · calc |∑ i : Fin N, (f y yD s).ofLp i * eucPartialDeriv i F y|
        ≤ ∑ i : Fin N, |(f y yD s).ofLp i * eucPartialDeriv i F y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, kf * C₁ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]; exact mul_le_mul (hf_le i) (hD₁ i y) (abs_nonneg _) hkf
      _ = (N : ℝ) * C₁ * kf := by simp; ring
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * |∑ i : Fin N, ∑ j : Fin N,
            (G y yD s * (G y yD s)ᵀ) i j * eucPartialDeriv i (eucPartialDeriv j F) y|
        ≤ (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
            |(G y yD s * (G y yD s)ᵀ) i j * eucPartialDeriv i (eucPartialDeriv j F) y| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ (1 / 2 : ℝ) * ∑ _ : Fin N, ∑ _ : Fin N, ((M : ℝ) * kg ^ 2) * C₂ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul ?_ (hD₂ i j y) (abs_nonneg _) (by positivity)
          rw [Matrix.mul_apply]
          calc |∑ k : Fin M, G y yD s i k * (G y yD s)ᵀ k j|
              ≤ ∑ k : Fin M, |G y yD s i k * G y yD s j k| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _ : Fin M, kg ^ 2 := Finset.sum_le_sum fun k _ ↦ by
                rw [abs_mul, pow_two]; exact mul_le_mul (hG_le i k) (hG_le j k) (abs_nonneg _) hkg
            _ = (M : ℝ) * kg ^ 2 := by simp
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (M : ℝ) * C₂ * kg ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma integrable_delayFpeWeakGen_prod {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    {Kf KG : Ω → ℝ} (hKf_int : Integrable Kf P) (hKG_lp : MemLp KG 2 P)
    (hKf_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hKG_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F) (hF_supp : HasCompactSupport F)
    {t : ℝ≥0} (ht : t ≤ T) :
    Integrable
      (Function.uncurry fun s ω ↦ delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s)
      ((nnvolume.restrict (Iic t)).prod P) := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨C₁, C₂, -, -, hD₁, hD₂⟩ := eucPartialDeriv_norm_bound hF hF_supp
  let μt := nnvolume.restrict (Iic t)
  have hμt_fin : IsFiniteMeasure μt :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Iic]; exact ENNReal.coe_lt_top⟩
  have hpredY := isStronglyPredictable_predictableLeftSample fun s ↦ (hY'.1 s).stronglyMeasurable
  have hpredD := isStronglyPredictable_predictableLeftSample
    fun s ↦ (delayedEval_adapted τ φ hY'.1 s).stronglyMeasurable
  have hgen_cont := continuous_delayFpeWeakGen hf_cont hG_cont hF
  let g_pls : ℝ≥0 × Ω → ℝ := fun p ↦
    delayFpeWeakGen f G F (predictableLeftSample Y p.1 p.2)
      (predictableLeftSample (delayedEval τ φ Y) p.1 p.2) p.1
  have hpls_meas : Measurable g_pls :=
    hgen_cont.measurable.comp ((hpredY.mono ℱ.predictable_le_prod).measurable.prodMk
      ((hpredD.mono ℱ.predictable_le_prod).measurable.prodMk measurable_fst))
  have hae_eq : (Function.uncurry fun s ω ↦
      delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s) =ᵐ[μt.prod P] g_pls := by
    have hcont_both := (hY'.2.1).and (ae_continuous_delayedEval_of_sol hY hφ)
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hcont_both] with ⟨s, ω⟩ ⟨hcY, hcD⟩
    dsimp only [Function.uncurry, g_pls]
    rw [predictableLeftSample_eq_of_continuous hcY s, predictableLeftSample_eq_of_continuous hcD s]
  have haes : AEStronglyMeasurable
      (Function.uncurry fun s ω ↦ delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s)
      (μt.prod P) := hpls_meas.aestronglyMeasurable.congr hae_eq.symm
  let bound : Ω → ℝ := fun ω ↦
    (N : ℝ) * C₁ * |Kf ω| + (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (M : ℝ) * C₂ * (KG ω) ^ 2
  have hbound_int : Integrable bound P :=
    (hKf_int.abs.const_mul _).add (hKG_lp.integrable_sq.const_mul _)
  refine (hbound_int.comp_snd μt).mono' haes ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Iic),
    Measure.quasiMeasurePreserving_snd.ae (hKf_bdd.and hKG_bdd)] with ⟨s, ω⟩ hs ⟨hfω, hGω⟩
  have hsT : s ≤ T := (mem_Iic.mp hs).trans ht
  rw [Function.uncurry_apply_pair, Real.norm_eq_abs]
  exact delayFpeWeakGen_abs_le (abs_nonneg _) (abs_nonneg _) hD₁ hD₂
    (fun i ↦ (hfω s hsT i).trans (le_abs_self _))
    (fun i k ↦ (hGω s hsT i k).trans (le_abs_self _)) |>.trans_eq (by simp [bound, sq_abs])

/-- **Weak Delay Fokker–Planck equation (integral form, `Theorem 2.1`, `paper.tex:128-144`)**:
for any `C²` compactly supported test function `F : EuclideanSpace ℝ (Fin N) → ℝ` and `t ≤ T`,
`E[F(Y_t)] - E[F(Y_0)] = ∫_0^t E[L_{f, G} F(Y_s, Y_{s-τ}, s)] ds`. -/
theorem weakDelayFokkerPlanck_integral {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    (hf_bound : ∃ Kf : Ω → ℝ, Integrable Kf P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_supp : HasCompactSupport F) {t : ℝ≥0} (ht : t ≤ T) :
    (∫ ω, F (Y t ω) ∂P) - ∫ ω, F (Y 0 ω) ∂P =
      ∫ s in Iic t, ∫ ω, delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s ∂P ∂nnvolume := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_int, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  obtain ⟨C₀, hC₀⟩ := hF.continuous.bounded_above_of_compact_support hF_supp
  obtain ⟨C₁, C₂, -, -, hD₁, hD₂⟩ := eucPartialDeriv_norm_bound hF hF_supp
  let b : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N) := fun s ω ↦
    f (Y s ω) (delayedEval τ φ Y s ω) s
  let σ : Fin M → ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N) := fun k s ω ↦
    WithLp.toLp 2 fun i ↦ G (Y s ω) (delayedEval τ φ Y s ω) s i k
  have hIto := hB.ito_formula_contDiff_vector hcB hF (T := T) (X := Y) (σ := σ) (b := b)
    hY'.1 hY'.2.1 (fun k j ↦ hY'.2.2.2.1 j k) hY'.2.2.2.2.1 hY'.2.2.2.2.2
  let H : Fin M → ℝ≥0 → Ω → ℝ := fun k s ω ↦
    fderiv ℝ F (predictableLeftSample Y s ω) (σ k s ω)
  let H_trunc : Fin M → ℝ≥0 → Ω → ℝ := fun k s ω ↦ if s ≤ T then H k s ω else 0
  have hH_lbi (k : Fin M) : LocallyBrownianIntegrable ℱ P (H k) :=
    locallyBrownianIntegrable_fderiv_comp hF hY'.1 hY'.2.1 (fun j ↦ hY'.2.2.2.1 j k)
  have hH_bi (k : Fin M) : BrownianIntegrable ℱ P (H_trunc k) := by
    refine brownianIntegrable_ite_le_of_memLp_bound (hH_lbi k) (hKG_lp.abs.const_mul ((N : ℝ) * C₁))
      ?_
    filter_upwards [hKG_bdd] with ω hω s hs
    rw [show H k s ω = ∑ i : Fin N, (σ k s ω).ofLp i *
        eucPartialDeriv i F (predictableLeftSample Y s ω) from
      fderiv_euclidean_eq_sum _ _]
    calc |∑ i : Fin N, (σ k s ω).ofLp i * eucPartialDeriv i F (predictableLeftSample Y s ω)|
        ≤ ∑ i : Fin N, |(σ k s ω).ofLp i * eucPartialDeriv i F (predictableLeftSample Y s ω)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin N, |KG ω| * C₁ := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul]
          exact mul_le_mul ((hω s hs i k).trans (le_abs_self _)) (hD₁ i _) (abs_nonneg _)
            (abs_nonneg _)
      _ = (N : ℝ) * C₁ * |KG ω| := by simp; ring
  have hM_eq (k : Fin M) :
      (hB.coord_isFilteredPreBrownianReal k).localItoIntegral (H k) t =ᵐ[P]
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc k) t := by
    have hstop :=
      (hB.coord_isFilteredPreBrownianReal k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
        (hcB k) (hH_lbi k) (isStoppingTime_const ℱ T)
        (by simpa only [WithTop.coe_le_coe] using hH_bi k)
    filter_upwards [hstop.ae_eq_eval t] with ω hω
    simpa only [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
      (WithTop.coe_le_coe.mpr ht), WithTop.coe_le_coe] using hω
  have hM_int : Integrable (fun ω ↦ multiLocalItoIntegral hB H t ω) P ∧
      ∫ ω, multiLocalItoIntegral hB H t ω ∂P = 0 := by
    have hae : (fun ω ↦ multiLocalItoIntegral hB H t ω) =ᵐ[P] fun ω ↦
        ∑ k : Fin M, (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc k) t ω := by
      filter_upwards [ae_all_iff.mpr hM_eq] with ω hω
      rw [multiLocalItoIntegral_apply]
      exact Finset.sum_congr rfl fun k _ ↦ hω k
    have hint_k (k : Fin M) : Integrable
        ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc k) t) P :=
      ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hH_bi k) t).integrable
        one_le_two
    have hsum_int : Integrable (fun ω ↦ ∑ k : Fin M,
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc k) t ω) P :=
      integrable_finsetSum Finset.univ fun k _ ↦ hint_k k
    refine ⟨hsum_int.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun k _ ↦ hint_k k]
    exact Finset.sum_eq_zero fun k _ ↦
      (hB.coord_isFilteredPreBrownianReal k).integral_itoIntegral_eq_zero (hcB k) (hH_bi k) t
  have hprod_int := integrable_delayFpeWeakGen_prod hB hY hφ hf_cont hG_cont hKf_int hKG_lp
    hKf_bdd hKG_bdd hF hF_supp ht
  have hint_time : Integrable
      (fun ω ↦ ∫ s in Iic t, delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s ∂nnvolume)
      P :=
    hprod_int.integral_prod_right
  have hswap := integral_integral_swap hprod_int
  have hFt (u : ℝ≥0) : Integrable (fun ω ↦ F (Y u ω)) P :=
    Integrable.of_bound
      (hF.continuous.measurable.comp ((hY'.1 u).mono (ℱ.le u) le_rfl)).aestronglyMeasurable C₀
      (.of_forall fun ω ↦ hC₀ (Y u ω))
  have h_ae_id : (fun ω ↦ F (Y t ω) - F (Y 0 ω)) =ᵐ[P] fun ω ↦
      multiLocalItoIntegral hB H t ω +
        ∫ s in Iic t, delayFpeWeakGen f G F (Y s ω) (delayedEval τ φ Y s ω) s ∂nnvolume := by
    filter_upwards [hIto] with ω hω
    rw [hω t ht]
    congr 1
    exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦
      ito_generator_eq_delayFpeWeakGen hF f G (Y s ω) (delayedEval τ φ Y s ω) s
  rw [← integral_sub (hFt t) (hFt 0), integral_congr_ae h_ae_id,
    integral_add hM_int.1 hint_time, hM_int.2, zero_add]
  exact hswap.symm

private lemma setIntegral_nnvolume_Iic_eq_intervalIntegral (g : ℝ → ℝ) (t : ℝ≥0) :
    (∫ s in Iic t, g (s : ℝ) ∂nnvolume) = ∫ s in (0 : ℝ)..(t : ℝ), g s := by
  rw [intervalIntegral.integral_of_le (NNReal.coe_nonneg t)]
  have hIoc_sub : Ioc (0 : ℝ) (t : ℝ) ⊆ Ici 0 := fun _ hx ↦ hx.1.le
  have hres : (volume : Measure ℝ).restrict (Ioc 0 (t : ℝ)) =
      (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Ioc 0 (t : ℝ)) := by
    rw [TauCeti.map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_self_of_subset_left hIoc_sub]
  have he : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
    NNReal.isEmbedding_coe.measurableEmbedding (NNReal.range_coe ▸ measurableSet_Ici)
  have hmap := he.setIntegral_map (μ := nnvolume) g (Ioc (0 : ℝ) (t : ℝ))
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc (0 : ℝ) (t : ℝ) = Ioc 0 t := by
    ext s; simp [NNReal.coe_pos, NNReal.coe_le_coe]
  have hnn : nnvolume.restrict (Iic t) = nnvolume.restrict (Ioc 0 t) := by
    rw [← Set.Icc_bot, ← restrict_Ioc_eq_restrict_Icc]; rfl
  rw [hres, hmap, hpre, ← hnn]

/-- **Weak Delay Fokker–Planck equation (time-derivative form, `Theorem 2.1`,
`paper.tex:128-144`)**: for any `C²` compactly supported test function
`F : EuclideanSpace ℝ (Fin N) → ℝ` and `t ∈ (0, T)`,
`d/dt E[F(Y_t)] = E[L_{f, G} F(Y_t, Y_{t-τ}, t)]`. -/
theorem weakDelayFokkerPlanck_deriv {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun t ↦ B k t ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    (hf_bound : ∃ Kf : Ω → ℝ, Integrable Kf P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : ContDiff ℝ 2 F)
    (hF_supp : HasCompactSupport F) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (T : ℝ)) :
    HasDerivAt (fun s : ℝ ↦ ∫ ω, F (Y s.toNNReal ω) ∂P)
      (∫ ω, delayFpeWeakGen f G F (Y t.toNNReal ω) (delayedEval τ φ Y t.toNNReal ω) t.toNNReal ∂P)
      t := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_int, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  obtain ⟨C₁, C₂, -, -, hD₁, hD₂⟩ := eucPartialDeriv_norm_bound hF hF_supp
  let g_clamped (s : ℝ) (ω : Ω) : ℝ :=
    let u := min s.toNNReal T
    delayFpeWeakGen f G F (Y u ω) (delayedEval τ φ Y u ω) u
  let g_mean (s : ℝ) : ℝ := ∫ ω, g_clamped s ω ∂P
  have hgen_cont := continuous_delayFpeWeakGen hf_cont hG_cont hF
  have hg_cont : Continuous g_mean := by
    let bound : Ω → ℝ := fun ω ↦
      (N : ℝ) * C₁ * |Kf ω| + (1 / 2 : ℝ) * (N : ℝ) ^ 2 * (M : ℝ) * C₂ * (KG ω) ^ 2
    have hbound_int : Integrable bound P :=
      (hKf_int.abs.const_mul _).add (hKG_lp.integrable_sq.const_mul _)
    rw [continuous_iff_continuousAt]
    intro s₀
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · refine Eventually.of_forall fun s ↦ ?_
      let u := min s.toNNReal T
      have hY_sm := (hY'.1 u).mono (ℱ.le u) le_rfl
      have hD_sm := (delayedEval_adapted τ φ hY'.1 u).mono (ℱ.le u) le_rfl
      exact (hgen_cont.measurable.comp
        (hY_sm.prodMk (hD_sm.prodMk measurable_const))).aestronglyMeasurable
    · refine Eventually.of_forall fun s ↦ ?_
      filter_upwards [hKf_bdd, hKG_bdd] with ω hfω hGω
      rw [Real.norm_eq_abs]
      exact delayFpeWeakGen_abs_le (abs_nonneg _) (abs_nonneg _) hD₁ hD₂
        (fun i ↦ (hfω _ (min_le_right _ _) i).trans (le_abs_self _))
        (fun i k ↦ (hGω _ (min_le_right _ _) i k).trans (le_abs_self _)) |>.trans_eq
        (by simp [bound, sq_abs])
    · filter_upwards [hY'.2.1, ae_continuous_delayedEval_of_sol hY hφ] with ω hcY hcD
      have hu_cont : Continuous (fun s : ℝ ↦ min s.toNNReal T) :=
        continuous_real_toNNReal.min continuous_const
      exact (hgen_cont.comp ((hcY.comp hu_cont).prodMk
        ((hcD.comp hu_cont).prodMk hu_cont))).continuousAt
  have h_eq_on : ∀ s ∈ Ioo (0 : ℝ) (T : ℝ),
      (∫ ω, F (Y s.toNNReal ω) ∂P) = (∫ ω, F (Y 0 ω) ∂P) + ∫ u in (0 : ℝ)..s, g_mean u := by
    intro s hs
    have hsT : s.toNNReal ≤ T := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal s hs.1.le]
      exact hs.2.le
    have hint_g := weakDelayFokkerPlanck_integral hB hcB hY hφ hf_cont hG_cont
      ⟨Kf, hKf_int, hKf_bdd⟩ ⟨KG, hKG_lp, hKG_bdd⟩ hF hF_supp hsT
    have hcongr : (∫ u in Iic s.toNNReal,
        ∫ ω, delayFpeWeakGen f G F (Y u ω) (delayedEval τ φ Y u ω) u ∂P ∂nnvolume) =
        ∫ u in Iic s.toNNReal, g_mean (u : ℝ) ∂nnvolume := by
      refine setIntegral_congr_fun measurableSet_Iic fun u hu ↦ ?_
      have huT : u ≤ T := (mem_Iic.mp hu).trans hsT
      dsimp only [g_mean, g_clamped]
      rw [Real.toNNReal_coe, min_eq_left huT]
    rw [hcongr, setIntegral_nnvolume_Iic_eq_intervalIntegral g_mean s.toNNReal,
      Real.coe_toNNReal s hs.1.le] at hint_g
    linarith
  have hderiv := ((intervalIntegral.integral_hasDerivAt_right
    (hg_cont.intervalIntegrable 0 t)
    hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hg_cont.continuousAt).const_add (∫ ω, F (Y 0 ω) ∂P)).congr_of_eventuallyEq
      (Eventually.mono (isOpen_Ioo.mem_nhds ht) h_eq_on)
  have htT : t.toNNReal ≤ T := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht.1.le]
    exact ht.2.le
  simpa only [g_mean, g_clamped, min_eq_left htT] using hderiv

end WeakDelayFokkerPlanck

end Papers.arxiv_2305_04056

end


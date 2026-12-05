module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Knaup, Panagiotis Tsiotras,
   "Covariance Steering for Systems Subject to Unknown Parameters", arXiv:2303.10293 (v1),
   https://arxiv.org/abs/2303.10293. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2303_10293.SequentialConvexProgramming

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.OrderClosed

/-!
# Formulation Adjustment Counterexamples

Provides compiling Lean 4 counterexamples on genuine regular covariance steering problems
(`CovarianceSteeringProblem.IsRegular`) from `single_column.tex`
(`arXiv:2303.10293v1`) documenting five formulation adjustments:

1. **Unsquared $\ell_2$ proximal penalty (Section 3.2, Eq. 20, Problem 21, Theorem 1)**: with
   $\Delta_R > 0$, `convexCostUnsquared` (built from `stageProxPenaltyUnsquared`) fails Fréchet
   differentiability at the reference fixed point, invalidating smooth KKT stationarity transfer
   at the fixed point (repaired by `convexCost` using `stageProxPenaltySq`).
2. **Zero state reference variance singularity (Section 3.2, Eq. 18, Problem 21, Theorem 1)**:
   when $\lambda_{x, i_x, k} = \alpha_{x, i_x}^\top \hat{\Sigma}[x_k, x_k] \alpha_{x, i_x} = 0$
   on a propagated moment pyramid, the square-root constraint `stateChanceCon` fails
   differentiability, `stateChanceConLin` fails `FirstOrderAgree`, and the linearized formula
   diverges to $+\infty$ as $\lambda_{x, i_x, k} \to 0^+$ along positive-variance perturbations.
3. **Zero input reference variance singularity (Section 3.2, Eq. 19, Problem 21, Theorem 1)**:
   even when $\hat{L}_k \neq 0$, $\lambda_{u, i_u, k} = \alpha_{u, i_u}^\top \hat{L}_k
   \hat{\Sigma}[x_k, x_k] \hat{L}_k^\top \alpha_{u, i_u}$ can vanish on a regular problem with a
   well-posed propagated ensemble, causing `inputChanceCon` to lose differentiability,
   `inputChanceConLin` to fail `FirstOrderAgree`, and `inputChanceConLin` to blow up to $+\infty$
   as $\lambda_{u, i_u, k} \to 0^+$.
4. **Unhatted $\mu$ in linearized mean operator (Appendix C, Eq. (C.14), the first display system
   of Appendix C)**: retaining
   $(L_{k-\ell_j} - \hat{L}_{k-\ell_j}) \mu[x_{k-\ell_j} p_{j_1} \dots p_{j_{\ell_j+1}}]$
   with unhatted $\mu$ yields a bilinear rather than affine map and disagrees with `meanStepLin`.
5. **Missing right-hand transpose in linearized state covariance (Appendix C, Eq. (C.16), the
   third display system of Appendix C)**: writing
   $\bar{B}\,\mathrm{lin}(v_{k-\ell_k}, \Sigma[p_{i_{\ell_i}}, x_{k-\ell_k} p_{j_{\ell_j}}])\bar{A}$
   without the transpose on $\bar{A}^\top$ disagrees with `stateCovStepLin` even at the
   linearization point whenever $\bar{A}$ is non-symmetric.

## Main declarations

- `Papers.arxiv_2303_10293.erratum_unsquared_penalty_not_differentiable`
- `Papers.arxiv_2303_10293.erratum_zero_ref_variance_singularity`
- `Papers.arxiv_2303_10293.erratum_zero_input_ref_variance_singularity`
- `Papers.arxiv_2303_10293.erratum_appendixC_eqC1_not_affine`
- `Papers.arxiv_2303_10293.erratum_appendixC_eqC3_missing_transpose`

## Source correspondence

Counterexamples to literal expressions in `single_column.tex`
(`arXiv:2303.10293v1`), Section 3.2, Eqs. (18)–(20), Problem (21), Theorem 1, and Appendix C,
Eqs. (C.14) and (C.16). Every theorem in this module exhibits a formal counterexample recorded in
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Topology Papers.arxiv_2303_10293

namespace Papers.arxiv_2303_10293

private def erratumDyn : LinearParametricDynamics 2 1 1 1 where
  aBar := Matrix.of fun i j ↦ if i = 0 ∨ j = 1 then 1 else 0
  bBar := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  dBar := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  aTilde _ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  bTilde _ := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  dTilde _ := 0

private noncomputable def erratumProb : CovarianceSteeringProblem 1 2 1 1 1 1 1 where
  dyn := erratumDyn
  mu0 := 0
  sigma0 := Matrix.diagonal ![0, 1]
  muF := 0
  sigmaF := 1
  cost := ⟨1, 1⟩
  chance :=
    { alphaX := fun _ ↦ ![1, 0]
      betaX := fun _ ↦ 1
      deltaX := fun _ ↦ 1 / 2
      alphaU := fun _ ↦ ![1]
      betaU := fun _ ↦ 1
      deltaU := fun _ ↦ 1 / 2 }

private lemma erratumProb_isRegular : erratumProb.IsRegular := by
  rw [CovarianceSteeringProblem.isRegular_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, Matrix.PosDef.one,
    Matrix.PosSemidef.one, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · intro _; norm_num [erratumProb]
  · intro _; norm_num [erratumProb]
  · intro _; simp [erratumProb]; norm_num
  · intro _; simp [erratumProb]; norm_num

private def erratumHatPol : AffineFeedbackPolicy 1 2 1 where
  gain _ := 0
  feedforward _ := 0

private def erratumHatPyr : MomentPyramid 1 2 1 where
  mean _ _ := 0
  stateCov _ _ _ := Matrix.diagonal ![0, 1]
  paramCov _ _ _ := 0

private lemma not_differentiableAt_sqrt_zero : ¬ DifferentiableAt ℝ Real.sqrt 0 := by
  intro hd
  have hcongr : Set.EqOn Real.sqrt (fun _ ↦ 0) (Set.Iic 0) :=
    fun _ ht ↦ Real.sqrt_eq_zero_of_nonpos ht
  have hwa : HasDerivWithinAt Real.sqrt 0 (Set.Iic 0) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr hcongr
      (hcongr (le_rfl : (0 : ℝ) ≤ 0))
  have hd0 : deriv Real.sqrt 0 = 0 :=
    (uniqueDiffWithinAt_Iic 0).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt hwa
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
    nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  have htend := hd.hasDerivAt.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0),
      1 ≤ t⁻¹ • (Real.sqrt (0 + t) - Real.sqrt 0) := by
    have hmem : Set.Ioo (-1 : ℝ) (1 / 4) ∩ Set.Ioi 0 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
      Filter.inter_mem
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by norm_num) (by norm_num)))
        self_mem_nhdsWithin
    refine Filter.eventually_of_mem hmem fun t ⟨⟨_, ht4⟩, ht0⟩ ↦ ?_
    rw [zero_add, Real.sqrt_zero, sub_zero, smul_eq_mul]
    have hsq : √t * √t = t := Real.mul_self_sqrt ht0.le
    have hpos : 0 < √t := Real.sqrt_pos.mpr ht0
    have hlt : √t < 1 / 2 := by nlinarith
    have hle : t ≤ √t := by nlinarith
    exact (le_inv_mul_iff₀ ht0).mpr (by linarith)
  have h10 : (1 : ℝ) ≤ deriv Real.sqrt 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds htend hev
  linarith

/-- When the proximal weight $\Delta_R$ is strictly positive, the unsquared Euclidean proximal
penalty `stageProxPenaltyUnsquared` renders `convexCostUnsquared` non-differentiable at the
reference point `packDecision polHat pyrHat` on a regular covariance steering problem, whereas
the squared penalty `stageProxPenaltySq` in `convexCost` preserves differentiability and
first-order agreement (`firstOrderAgree_convexCost`). -/
theorem erratum_unsquared_penalty_not_differentiable :
    ∃ (prob : CovarianceSteeringProblem 1 2 1 1 1 1 1)
      (polHat : AffineFeedbackPolicy 1 2 1) (pyrHat : MomentPyramid 1 2 1) (ΔR : ℝ),
      prob.IsRegular ∧ 0 < ΔR ∧
      ¬ DifferentiableAt ℝ (fun z : DecisionVec 1 2 1 1 ↦
        convexCostUnsquared prob.cost ΔR polHat pyrHat (unpackPolicy z) (unpackPyramid z))
        (packDecision polHat pyrHat) := by
  refine ⟨erratumProb, erratumHatPol, erratumHatPyr, 1, erratumProb_isRegular, one_pos, ?_⟩
  intro hdiff
  let polDir : AffineFeedbackPolicy 1 2 1 := ⟨0, fun _ _ ↦ 1⟩
  let z₀ := packDecision erratumHatPol erratumHatPyr
  let d : DecisionVec 1 2 1 1 := packDecision polDir 0
  let φ : ℝ → ℝ := fun t ↦
    convexCostUnsquared erratumProb.cost 1 erratumHatPol erratumHatPyr
      (unpackPolicy (z₀ + t • d)) (unpackPyramid (z₀ + t • d))
  have hφ_diff : DifferentiableAt ℝ φ 0 := by
    have hline : DifferentiableAt ℝ (fun t : ℝ ↦ z₀ + t • d) 0 := by fun_prop
    have hdiff0 : DifferentiableAt ℝ (fun z : DecisionVec 1 2 1 1 ↦
        convexCostUnsquared erratumProb.cost 1 erratumHatPol erratumHatPyr
          (unpackPolicy z) (unpackPyramid z)) (z₀ + (0 : ℝ) • d) := by
      simpa [z₀] using hdiff
    exact DifferentiableAt.comp
      (g := fun z : DecisionVec 1 2 1 1 ↦
        convexCostUnsquared erratumProb.cost 1 erratumHatPol erratumHatPyr
          (unpackPolicy z) (unpackPyramid z))
      0 hdiff0 hline
  have hφ_eq : ∀ t : ℝ, φ t = 1 + t ^ 2 + |t| := by
    intro t
    set polT : AffineFeedbackPolicy 1 2 1 := erratumHatPol + t • polDir
    have hz : z₀ + t • d = packDecision polT erratumHatPyr := by
      simp [z₀, d, polT, ← packDecision_smul, ← packDecision_add]
    have hgain : polT.gain 0 = 0 := by simp [polT, erratumHatPol, polDir]
    have hff : polT.feedforward 0 = fun _ ↦ t := by
      ext i; simp [polT, erratumHatPol, polDir]
    have hmean : erratumHatPyr.stageMean 0 = 0 := by
      rw [MomentPyramid.stageMean_def]; rfl
    have hcov : erratumHatPyr.stageCov 0 = Matrix.diagonal ![0, 1] := by
      rw [MomentPyramid.stageCov_def]; rfl
    have hlinB : linBilinear (· *ᵥ ·) (erratumHatPol.gain 0) (erratumHatPyr.stageMean 0)
        (polT.gain 0) (erratumHatPyr.stageMean 0) = 0 := by
      rw [linBilinear_def, hgain, hmean]
      simp [erratumHatPol]
    have hlinT : linTrilinear (fun X Y Z ↦ X * Y * Z)
        (erratumHatPol.gain 0) (erratumHatPyr.stageCov 0) (erratumHatPol.gain 0)ᵀ
        (polT.gain 0) (erratumHatPyr.stageCov 0) (polT.gain 0)ᵀ = 0 := by
      rw [linTrilinear_def, hgain]
      simp [erratumHatPol]
    have hpen : stageProxPenaltyUnsquared 1 erratumHatPol polT 0 = |t| := by
      rw [stageProxPenaltyUnsquared_def, hff, hgain]
      simp [erratumHatPol, Real.sqrt_sq_eq_abs]
    have htr : (Matrix.diagonal ![(0 : ℝ), 1]).trace = 1 := by
      rw [Matrix.trace_diagonal, Fin.sum_univ_two]
      norm_num
    have hdot : (fun _ : Fin 1 ↦ t) ⬝ᵥ (fun _ : Fin 1 ↦ t) = t ^ 2 := by
      simp [dotProduct]; ring
    have htr0 : ((0 : Matrix (Fin 1) (Fin 1) ℝ) * 1).trace = 0 := by simp
    dsimp only [φ]
    rw [hz, unpackPolicy_packDecision, unpackPyramid_packDecision, convexCostUnsquared_def,
      Fin.sum_univ_one]
    dsimp only [erratumProb]
    rw [hlinB, hlinT, hpen, hmean, hcov, hff, add_zero, Matrix.mulVec_zero, dotProduct_zero,
      Matrix.one_mulVec, hdot, Matrix.mul_one, htr, htr0]
    ring
  have hab_diff : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    have hpoly : DifferentiableAt ℝ (fun t : ℝ ↦ 1 + t ^ 2) 0 := by fun_prop
    have hsub : DifferentiableAt ℝ (fun t : ℝ ↦ φ t - (1 + t ^ 2)) 0 :=
      hφ_diff.fun_sub hpoly
    have heq : (fun t : ℝ ↦ φ t - (1 + t ^ 2)) = (abs : ℝ → ℝ) := by
      ext t; rw [hφ_eq]; ring
    rwa [heq] at hsub
  have h1 : deriv (abs : ℝ → ℝ) 0 = 1 := by
    have hcongr : Set.EqOn (abs : ℝ → ℝ) id (Set.Ici (0 : ℝ)) :=
      fun _ (ht : (0 : ℝ) ≤ _) ↦ abs_of_nonneg ht
    have hwa := (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.congr hcongr
      (hcongr (le_rfl : (0 : ℝ) ≤ 0))
    exact (uniqueDiffWithinAt_Ici 0).eq_deriv _ hab_diff.hasDerivAt.hasDerivWithinAt hwa
  have hm1 : deriv (abs : ℝ → ℝ) 0 = -1 := by
    have hcongr : Set.EqOn (abs : ℝ → ℝ) Neg.neg (Set.Iic (0 : ℝ)) :=
      fun _ (ht : _ ≤ (0 : ℝ)) ↦ abs_of_nonpos ht
    have hwa := (hasDerivAt_neg (x := (0 : ℝ))).hasDerivWithinAt.congr hcongr
      (hcongr (le_rfl : (0 : ℝ) ≤ 0))
    exact (uniqueDiffWithinAt_Iic 0).eq_deriv _ hab_diff.hasDerivAt.hasDerivWithinAt hwa
  linarith

section SingularityCounterexample

private abbrev SingularitySample : Type := (Unit ⊕ Fin 2 ⊕ Fin 1) → Bool

private noncomputable def singCoinMeasure : Measure Bool :=
  ((1 / 2 : ℝ≥0∞) • Measure.dirac true) + ((1 / 2 : ℝ≥0∞) • Measure.dirac false)

private lemma singCoinMeasure_univ : singCoinMeasure Set.univ = 1 := by
  simp only [singCoinMeasure, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem
    (Set.mem_univ _)]
  norm_num [ENNReal.inv_two_add_inv_two]

private local instance instIsProbSingCoin : IsProbabilityMeasure singCoinMeasure :=
  ⟨singCoinMeasure_univ⟩

private noncomputable def singularityMeasure : Measure SingularitySample :=
  Measure.pi fun _ ↦ singCoinMeasure

private local instance instIsProbSingularity : IsProbabilityMeasure singularityMeasure :=
  Measure.pi.instIsProbabilityMeasure _

private def singSignBool (b : Bool) : ℝ := if b then 1 else -1

private lemma integral_singCoinMeasure (f : Bool → ℝ) :
    ∫ b, f b ∂singCoinMeasure = (f true + f false) / 2 := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    Integrable.of_finite.smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    Integrable.of_finite.smul_measure (by norm_num)
  rw [singCoinMeasure, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv]
  ring

private lemma integral_singularity_eval (idx : Unit ⊕ Fin 2 ⊕ Fin 1) (f : Bool → ℝ) :
    ∫ ω : SingularitySample, f (ω idx) ∂singularityMeasure = (f true + f false) / 2 := by
  have hmp :=
    MeasureTheory.measurePreserving_eval (fun _ : Unit ⊕ Fin 2 ⊕ Fin 1 ↦ singCoinMeasure) idx
  have hmap : ∫ x, f x ∂(singularityMeasure.map (Function.eval idx)) =
      ∫ ω : SingularitySample, f (ω idx) ∂singularityMeasure :=
    integral_map (measurable_pi_apply idx).aemeasurable
      (measurable_of_countable f).aestronglyMeasurable
  rw [← hmap, singularityMeasure, hmp.map_eq, integral_singCoinMeasure]

private noncomputable def singularityDyn : LinearParametricDynamics 2 1 1 1 where
  aBar := 0
  bBar := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  dBar := Matrix.of fun i _ ↦ if i = 1 then 1 else 0
  aTilde _ := Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0
  bTilde _ := 0
  dTilde _ := 0

private noncomputable def singularityProb : CovarianceSteeringProblem 2 2 1 1 1 1 1 where
  dyn := singularityDyn
  mu0 := 0
  sigma0 := Matrix.diagonal ![0, 1]
  muF := 0
  sigmaF := 1
  cost := ⟨1, 1⟩
  chance :=
    { alphaX := fun _ ↦ ![1, 0]
      betaX := fun _ ↦ 1
      deltaX := fun _ ↦ 1 / 2
      alphaU := fun _ ↦ ![1]
      betaU := fun _ ↦ 1
      deltaU := fun _ ↦ 1 / 2 }

private lemma singularityProb_isRegular : singularityProb.IsRegular := by
  rw [CovarianceSteeringProblem.isRegular_iff]
  refine ⟨Matrix.PosSemidef.diagonal fun i ↦ ?_, Matrix.PosDef.one,
    Matrix.PosSemidef.one, Matrix.PosDef.one, ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> simp
  · intro _; norm_num [singularityProb]
  · intro _; norm_num [singularityProb]
  · intro _; simp [singularityProb]; norm_num
  · intro _; simp [singularityProb]; norm_num

private noncomputable def singularityEns :
    StochasticSteeringEnsemble SingularitySample 2 2 1 1 where
  prob := singularityMeasure
  x0 ω := ![0, singSignBool (ω (Sum.inl ()))]
  w k ω := ![singSignBool (ω (Sum.inr (Sum.inl k)))]
  p j ω := singSignBool (ω (Sum.inr (Sum.inr j)))

private local instance instIsProbSingularityEns : IsProbabilityMeasure singularityEns.prob :=
  instIsProbSingularity

private def singularityAtom (idx : Unit ⊕ Fin 2 ⊕ Fin 1) (b : Bool) :
    EnsembleComponentType 2 1 idx :=
  match idx with
  | Sum.inl () => ![0, singSignBool b]
  | Sum.inr (Sum.inl _) => ![singSignBool b]
  | Sum.inr (Sum.inr _) => singSignBool b

private lemma singularityEns_isWellPosed :
    IsWellPosedEnsemble singularityEns singularityProb.mu0 singularityProb.sigma0 := by
  rw [isWellPosedEnsemble_def]
  have hsign : Measurable singSignBool := measurable_of_countable singSignBool
  have hx0_meas : Measurable singularityEns.x0 := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    · exact measurable_const
    · exact hsign.comp (measurable_pi_apply (Sum.inl ()))
  have hw_meas : ∀ k : Fin 2, Measurable (singularityEns.w k) := fun k ↦ by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    fin_cases i
    exact hsign.comp (measurable_pi_apply (Sum.inr (Sum.inl k)))
  have hp_meas : ∀ j : Fin 1, Measurable (singularityEns.p j) := fun j ↦
    hsign.comp (measurable_pi_apply (Sum.inr (Sum.inr j)))
  refine ⟨instIsProbSingularityEns, hx0_meas, hw_meas, hp_meas,
    fun _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete, fun _ _ ↦ MemLp.of_discrete,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; revert i; rw [Fin.forall_fin_two]; constructor
    · simp [vecMean_apply, singularityEns, singularityProb]
    · simp only [vecMean_apply, singularityEns, singularityProb, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      rw [integral_singularity_eval (Sum.inl ()) singSignBool]
      dsimp only [singSignBool]; norm_num
  · ext i j; revert j; rw [Fin.forall_fin_two]; revert i; rw [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [singularityEns, singularityProb]
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [singularityEns, singularityProb]
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp [singularityEns, singularityProb]
    · rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
      simp only [Pi.mul_apply, singularityEns, singularityProb, Fin.isValue,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.diagonal_apply_eq]
      rw [integral_singularity_eval (Sum.inl ()) (fun b ↦ singSignBool b * singSignBool b),
        integral_singularity_eval (Sum.inl ()) singSignBool]
      dsimp only [singSignBool]; norm_num
  · intro k; ext i; revert i; rw [Fin.forall_fin_one]
    simp only [vecMean_apply, singularityEns, Fin.isValue, Matrix.cons_val_zero, Pi.zero_apply]
    rw [integral_singularity_eval (Sum.inr (Sum.inl k)) singSignBool]
    dsimp only [singSignBool]; norm_num
  · intro k; ext i j; revert j; rw [Fin.forall_fin_one]; revert i; rw [Fin.forall_fin_one]
    rw [vecCov_apply, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
    simp only [Pi.mul_apply, singularityEns, Fin.isValue, Matrix.cons_val_zero, Matrix.one_apply_eq]
    rw [integral_singularity_eval (Sum.inr (Sum.inl k))
        (fun b ↦ singSignBool b * singSignBool b),
      integral_singularity_eval (Sum.inr (Sum.inl k)) singSignBool]
    dsimp only [singSignBool]; norm_num
  · intro j
    simp only [singularityEns]
    rw [integral_singularity_eval (Sum.inr (Sum.inr j)) singSignBool]
    dsimp only [singSignBool]; norm_num
  · dsimp only [singularityEns]
    have hcomp : iIndepFun (fun idx (ω : SingularitySample) ↦ singularityAtom idx (ω idx))
        singularityMeasure :=
      iIndepFun_pi (μ := fun _ : Unit ⊕ Fin 2 ⊕ Fin 1 ↦ singCoinMeasure) (X := singularityAtom)
        (fun idx ↦ (measurable_of_countable (singularityAtom idx)).aemeasurable)
    convert hcomp using 1
    funext idx ω
    rcases idx with ⟨⟩ | k | j <;> rfl

private lemma paramRawMoment_singularity_nil : paramRawMoment singularityEns [] = 1 := by
  simp [paramRawMoment_def, singularityEns, paramWordProd_nil]

private lemma paramRawMoment_singularity_one : paramRawMoment singularityEns [0] = 0 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_singleton]
  dsimp only [singularityEns]
  rw [integral_singularity_eval (Sum.inr (Sum.inr 0)) singSignBool]
  dsimp only [singSignBool]; norm_num

private lemma paramRawMoment_singularity_two : paramRawMoment singularityEns [0, 0] = 1 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_cons, paramWordProd_nil, mul_one]
  dsimp only [singularityEns]
  rw [integral_singularity_eval (Sum.inr (Sum.inr 0)) (fun b ↦ singSignBool b * singSignBool b)]
  dsimp only [singSignBool]; norm_num

private lemma paramRawMoment_singularity_three :
    paramRawMoment singularityEns [0, 0, 0] = 0 := by
  rw [paramRawMoment_def]
  simp_rw [paramWordProd_cons, paramWordProd_nil, mul_one]
  dsimp only [singularityEns]
  rw [integral_singularity_eval (Sum.inr (Sum.inr 0))
    (fun b ↦ singSignBool b * (singSignBool b * singSignBool b))]
  dsimp only [singSignBool]; norm_num

private lemma paramCrossCov_singularity_nil_left (β : List (Fin 1)) :
    paramCrossCov singularityEns [] β = 0 := by
  rw [paramCrossCov_def, funext (paramWordProd_nil singularityEns.p)]
  exact covariance_const_left 1

private lemma paramCrossCov_singularity_nil_right (α : List (Fin 1)) :
    paramCrossCov singularityEns α [] = 0 := by
  rw [paramCrossCov_def, funext (paramWordProd_nil singularityEns.p)]
  exact covariance_const_right 1

private lemma paramCrossCov_singularity_one_one :
    paramCrossCov singularityEns [0] [0] = 1 := by
  rw [paramCrossCov_def, covariance_eq_sub MemLp.of_discrete MemLp.of_discrete]
  simp only [Pi.mul_apply, ← paramWordProd_append, List.singleton_append, ← paramRawMoment_def,
    paramRawMoment_singularity_two, paramRawMoment_singularity_one]
  norm_num

private lemma singularity_stage1_eq (pol : AffineFeedbackPolicy 2 2 1)
    (hff : pol.feedforward 0 = 0) :
    let pyr := propagateMoments singularityProb singularityEns pol
    pyr.stageMean 1 = 0 ∧
    pyr.stageCov 1 = Matrix.diagonal ![(pol.gain 0 0 1) ^ 2, 1] := by
  set pyr := propagateMoments singularityProb singularityEns pol
  have hs0 : pyr.stage 0 = initStageMoments singularityEns singularityProb.mu0
      singularityProb.sigma0 := propagateMoments_stage_zero _ _ _
  have hs1 : pyr.stage 1 = stepStageMoments singularityDyn singularityEns (pol.gain 0)
      (pol.feedforward 0) 0 (pyr.stage 0) :=
    propagateMoments_stage_succ singularityProb singularityEns pol 0
  have hcast : castSuccWord (0 : Fin 2) (nilWordUpTo 1 1) = nilWordUpTo 1 2 := rfl
  have hsnoc : snocWord (0 : Fin 2) (nilWordUpTo 1 1) 0 = ⟨[0], by decide⟩ := rfl
  constructor
  · rw [MomentPyramid.stageMean_def, ← MomentPyramid.stage_mean]
    change (pyr.stage 1).mean (nilWordUpTo 1 1) = 0
    rw [hs1, stepStageMoments_mean, meanStep_def, hs0]
    simp only [initStageMoments_mean, initStateParamMean_def, hcast, hsnoc, coe_nilWordUpTo,
      paramRawMoment_singularity_nil, paramRawMoment_singularity_one, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, singularityProb, hff]
    simp
  · rw [MomentPyramid.stageCov_def, ← MomentPyramid.stage_stateCov]
    change (pyr.stage 1).stateCov (nilWordUpTo 1 1) (nilWordUpTo 1 1) =
      Matrix.diagonal ![(pol.gain 0 0 1) ^ 2, 1]
    rw [hs1, stepStageMoments_stateCov, stateCovStep_def, hs0]
    simp only [coe_nilWordUpTo, List.nil_append, List.singleton_append, List.append_nil,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hcast, hsnoc,
      initStageMoments_stateCov, initStageMoments_paramCov, initStateParamCov_def,
      initStateParamCrossCov_def, paramRawMoment_singularity_nil, paramRawMoment_singularity_one,
      paramRawMoment_singularity_two, paramCrossCov_singularity_nil_left,
      paramCrossCov_singularity_nil_right, paramCrossCov_singularity_one_one, singularityProb]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hff, singularityDyn,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Pi.zero_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Matrix.diagonal_apply, Matrix.vecMulVec_apply, Matrix.mulVec_zero, secondMomentMatrix_apply,
        Fin.sum_univ_two, Fin.sum_univ_one, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one,
        and_self, and_false, false_and] <;> ring

private lemma tendsto_singularity_blowup :
    Filter.Tendsto (fun lam : ℝ ↦ (1 + lam) / √lam - 1) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  let M : ℝ := max B 0 + 2
  have hM : 0 < M := by dsimp [M]; positivity
  have hδ : 0 < 1 / M ^ 2 := by positivity
  have hmem : Set.Ioo (0 : ℝ) (1 / M ^ 2) ∈ 𝓝[>] (0 : ℝ) :=
    Filter.mem_of_superset
      (Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ)) self_mem_nhdsWithin)
      fun _ ⟨hx1, hx2⟩ ↦ ⟨hx2, hx1⟩
  refine Filter.eventually_of_mem hmem fun lam ⟨h0, hlt⟩ ↦ ?_
  have hsq_pos : 0 < √lam := Real.sqrt_pos.mpr h0
  have hsq_lt : √lam < 1 / M := by
    have h1 : (√lam) ^ 2 < (1 / M) ^ 2 := by
      rw [Real.sq_sqrt h0.le, one_div, inv_pow]
      simpa [one_div] using hlt
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h1
  have hdiv : M < 1 / √lam := (lt_one_div hsq_pos hM).mp hsq_lt
  have hdiv2 : 1 / √lam ≤ (1 + lam) / √lam := by
    apply div_le_div_of_nonneg_right _ hsq_pos.le
    linarith
  dsimp [M] at hdiv
  have hmax : B ≤ max B 0 := le_max_left B 0
  linarith

private noncomputable def singularityHatPol : AffineFeedbackPolicy 2 2 1 where
  gain k := if k = 0 then 0 else Matrix.of fun _ j ↦ if j = 1 then 1 else 0
  feedforward _ := 0

private noncomputable def singularityHatPolU : AffineFeedbackPolicy 2 2 1 where
  gain _ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  feedforward _ := 0

private noncomputable def singularityPosPol : AffineFeedbackPolicy 2 2 1 where
  gain k :=
    if k = 0 then Matrix.of fun _ j ↦ if j = 1 then 2 else 0
    else Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  feedforward _ := 0

/-- On a regular two-stage covariance steering problem (`singularityProb`) paired with a
well-posed ensemble (`singularityEns`), when the propagated stage-1 state reference variance
`stateChanceRefVar` vanishes at `pyrHat = propagateMoments prob ens polHat`, `stateChanceCon` fails
differentiability at `packDecision polHat pyrHat`, `stateChanceConLin` fails `FirstOrderAgree` at
that reference point, and `stateChanceConLin` diverges to $+\infty$ as the reference variance tends
to $0^+$ along the ray toward a strictly positive-variance propagated pyramid `pyrPos`. -/
theorem erratum_zero_ref_variance_singularity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (prob : CovarianceSteeringProblem 2 2 1 1 1 1 1)
      (ens : StochasticSteeringEnsemble Ω 2 2 1 1)
      (polHat polPos : AffineFeedbackPolicy 2 2 1)
      (pyrHat pyrPos : MomentPyramid 2 2 1),
      prob.IsRegular ∧
      IsWellPosedEnsemble ens prob.mu0 prob.sigma0 ∧
      pyrHat = propagateMoments prob ens polHat ∧
      pyrPos = propagateMoments prob ens polPos ∧
      stateChanceRefVar prob.chance pyrHat 0 1 = 0 ∧
      0 < stateChanceRefVar prob.chance pyrPos 0 1 ∧
      ¬ DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
        stateChanceCon prob.chance (unpackPyramid z) 0 1) (packDecision polHat pyrHat) ∧
      ¬ FirstOrderAgree
        (fun z : DecisionVec 2 2 1 1 ↦
          stateChanceConLin prob.chance pyrHat (unpackPyramid z) 0 1)
        (fun z : DecisionVec 2 2 1 1 ↦
          stateChanceCon prob.chance (unpackPyramid z) 0 1)
        (packDecision polHat pyrHat) ∧
      (∀ lam : ℝ, 0 < lam →
        0 < stateChanceRefVar prob.chance (pyrHat + lam • (pyrPos - pyrHat)) 0 1) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          stateChanceConLin prob.chance (pyrHat + lam • (pyrPos - pyrHat)) pyrPos 0 1)
        (𝓝[>] 0) Filter.atTop := by
  let pyrHat := propagateMoments singularityProb singularityEns singularityHatPol
  let pyrPos := propagateMoments singularityProb singularityEns singularityPosPol
  have h1Hat := singularity_stage1_eq singularityHatPol rfl
  have h1Pos := singularity_stage1_eq singularityPosPol rfl
  have hmHat : pyrHat.stageMean 1 = 0 := h1Hat.1
  have hcHat : pyrHat.stageCov 1 = Matrix.diagonal ![0, 1] := by
    have h0 : singularityHatPol.gain 0 0 1 = 0 := by simp [singularityHatPol]
    simpa [h0] using h1Hat.2
  have hmPos : pyrPos.stageMean 1 = 0 := h1Pos.1
  have hcPos : pyrPos.stageCov 1 = Matrix.diagonal ![4, 1] := by
    have h2 : singularityPosPol.gain 0 0 1 = 2 := by simp [singularityPosPol]
    simpa [h2, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1Pos.2
  have hvar0 : stateChanceRefVar singularityProb.chance pyrHat 0 1 = 0 := by
    rw [stateChanceRefVar_def, hcHat]
    simp [singularityProb, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hvarPos : stateChanceRefVar singularityProb.chance pyrPos 0 1 = 4 := by
    rw [stateChanceRefVar_def, hcPos]
    simp [singularityProb, dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal]
  have hray_mean : ∀ lam : ℝ, (pyrHat + lam • (pyrPos - pyrHat)).stageMean 1 = 0 := fun lam ↦ by
    rw [MomentPyramid.stageMean_def]
    simp only [MomentPyramid.add_mean, MomentPyramid.smul_mean, MomentPyramid.sub_mean]
    change pyrHat.stageMean 1 + lam • (pyrPos.stageMean 1 - pyrHat.stageMean 1) = 0
    rw [hmHat, hmPos]
    simp
  have hray_var : ∀ lam : ℝ,
      stateChanceRefVar singularityProb.chance (pyrHat + lam • (pyrPos - pyrHat)) 0 1 =
        4 * lam := fun lam ↦ by
    rw [stateChanceRefVar_def, MomentPyramid.stageCov_def]
    simp only [MomentPyramid.add_stateCov, MomentPyramid.smul_stateCov, MomentPyramid.sub_stateCov]
    change singularityProb.chance.alphaX 0 ⬝ᵥ
        ((pyrHat.stageCov 1 + lam • (pyrPos.stageCov 1 - pyrHat.stageCov 1)) *ᵥ
          singularityProb.chance.alphaX 0) = 4 * lam
    rw [hcHat, hcPos]
    simp [singularityProb, dotProduct, Fin.sum_univ_two, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.mulVec_diagonal]; ring
  have hnotdiff : ¬ DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
      stateChanceCon singularityProb.chance (unpackPyramid z) 0 1)
      (packDecision singularityHatPol pyrHat) := by
    intro hdiff
    let z₀ := packDecision singularityHatPol pyrHat
    let d : DecisionVec 2 2 1 1 := packDecision 0 (pyrPos - pyrHat)
    let ψ : ℝ → ℝ := fun t ↦
      stateChanceCon singularityProb.chance (unpackPyramid (z₀ + t • d)) 0 1
    have hψ_diff : DifferentiableAt ℝ ψ 0 := by
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ z₀ + t • d) 0 := by fun_prop
      have hdiff0 : DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
          stateChanceCon singularityProb.chance (unpackPyramid z) 0 1) (z₀ + (0 : ℝ) • d) := by
        simpa [z₀] using hdiff
      exact hdiff0.comp 0 hline
    have hψ_eq : ∀ t : ℝ, ψ t = 2 * √t - 1 := fun t ↦ by
      have hunp : unpackPyramid (z₀ + t • d) = pyrHat + t • (pyrPos - pyrHat) := by
        rw [unpackPyramid_add, unpackPyramid_smul]
        simp [z₀, d]
      dsimp only [ψ]
      rw [hunp, stateChanceCon_def]
      dsimp only
      have hsc := hray_var t
      rw [stateChanceRefVar_def] at hsc
      rw [hray_mean t, hsc, dotProduct_zero, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      dsimp only [singularityProb]
      rw [ChanceConstrained.cantelliReliabilityIndex_one_half]
      ring
    have hsqrt_diff : DifferentiableAt ℝ Real.sqrt 0 := by
      have hhalf : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * (ψ t + 1)) 0 :=
        (hψ_diff.add_const 1).const_mul (1 / 2)
      have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (ψ t + 1)) = Real.sqrt := by
        ext t; rw [hψ_eq]; ring
      rwa [heq] at hhalf
    exact not_differentiableAt_sqrt_zero hsqrt_diff
  refine ⟨SingularitySample, inferInstance, singularityProb, singularityEns,
    singularityHatPol, singularityPosPol, pyrHat, pyrPos, singularityProb_isRegular,
    singularityEns_isWellPosed, rfl, rfl, hvar0, by rw [hvarPos]; norm_num, hnotdiff,
    fun hfoa ↦ hnotdiff hfoa.2.1, fun lam hlam ↦ by rw [hray_var lam]; positivity, ?_⟩
  have hev : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      stateChanceConLin singularityProb.chance (pyrHat + lam • (pyrPos - pyrHat)) pyrPos 0 1 =
        (1 + lam) / √lam - 1 := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_
    rw [stateChanceConLin_def]
    dsimp only
    rw [hray_var lam, hmPos, dotProduct_zero]
    have hsc4 : singularityProb.chance.alphaX 0 ⬝ᵥ
        (pyrPos.stageCov 1 *ᵥ singularityProb.chance.alphaX 0) = 4 := hvarPos
    rw [hsc4, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    dsimp only [singularityProb]
    rw [ChanceConstrained.cantelliReliabilityIndex_one_half]
    have hsq_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hlam.le]
    ring
  exact tendsto_singularity_blowup.congr' (hev.mono fun _ h ↦ h.symm)

/-- Even with a nonzero feedback gain matrix `polHat.gain 1 ≠ 0` on a regular two-stage problem
paired with a well-posed ensemble, `inputChanceRefVar` can vanish at the propagated stage-1
moment pyramid when the range of `(polHat.gain 1)ᵀ` lies in the kernel of `pyrHat.stageCov 1`;
at such a point `inputChanceCon` fails differentiability, `inputChanceConLin` fails
`FirstOrderAgree`, and `inputChanceConLin` diverges to $+\infty$ as `inputChanceRefVar → 0⁺`. -/
theorem erratum_zero_input_ref_variance_singularity :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω)
      (prob : CovarianceSteeringProblem 2 2 1 1 1 1 1)
      (ens : StochasticSteeringEnsemble Ω 2 2 1 1)
      (polHat polPos : AffineFeedbackPolicy 2 2 1)
      (pyrHat pyrPos : MomentPyramid 2 2 1),
      prob.IsRegular ∧
      IsWellPosedEnsemble ens prob.mu0 prob.sigma0 ∧
      pyrHat = propagateMoments prob ens polHat ∧
      pyrPos = propagateMoments prob ens polPos ∧
      polHat.gain 1 ≠ 0 ∧
      inputChanceRefVar prob.chance polHat pyrHat 0 1 = 0 ∧
      0 < inputChanceRefVar prob.chance polPos pyrPos 0 1 ∧
      ¬ DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
        inputChanceCon prob.chance (unpackPolicy z) (unpackPyramid z) 0 1)
        (packDecision polHat pyrHat) ∧
      ¬ FirstOrderAgree
        (fun z : DecisionVec 2 2 1 1 ↦
          inputChanceConLin prob.chance polHat pyrHat (unpackPolicy z) (unpackPyramid z) 0 1)
        (fun z : DecisionVec 2 2 1 1 ↦
          inputChanceCon prob.chance (unpackPolicy z) (unpackPyramid z) 0 1)
        (packDecision polHat pyrHat) ∧
      (∀ lam : ℝ, 0 < lam →
        0 < inputChanceRefVar prob.chance polHat (pyrHat + lam • (pyrPos - pyrHat)) 0 1) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          inputChanceConLin prob.chance polHat (pyrHat + lam • (pyrPos - pyrHat))
            polPos pyrPos 0 1)
        (𝓝[>] 0) Filter.atTop := by
  let pyrHat := propagateMoments singularityProb singularityEns singularityHatPolU
  let pyrPos := propagateMoments singularityProb singularityEns singularityPosPol
  have h1Hat := singularity_stage1_eq singularityHatPolU rfl
  have h1Pos := singularity_stage1_eq singularityPosPol rfl
  have hmHat : pyrHat.stageMean 1 = 0 := h1Hat.1
  have hcHat : pyrHat.stageCov 1 = Matrix.diagonal ![0, 1] := by
    have h0 : singularityHatPolU.gain 0 0 1 = 0 := by simp [singularityHatPolU]
    simpa [h0] using h1Hat.2
  have hmPos : pyrPos.stageMean 1 = 0 := h1Pos.1
  have hcPos : pyrPos.stageCov 1 = Matrix.diagonal ![4, 1] := by
    have h2 : singularityPosPol.gain 0 0 1 = 2 := by simp [singularityPosPol]
    simpa [h2, show (2 : ℝ) ^ 2 = 4 by norm_num] using h1Pos.2
  have hgain_ne : singularityHatPolU.gain 1 ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    simp [singularityHatPolU] at h00
  have hgain_pos_eq : singularityPosPol.gain 1 = singularityHatPolU.gain 1 := by
    ext i j; fin_cases j <;> simp [singularityPosPol, singularityHatPolU]
  have hquad : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      singularityProb.chance.alphaU 0 ⬝ᵥ
        ((singularityHatPolU.gain 1 * M * (singularityHatPolU.gain 1)ᵀ) *ᵥ
          singularityProb.chance.alphaU 0) = M 0 0 := fun M ↦ by
    simp [singularityProb, singularityHatPolU, dotProduct, Matrix.mulVec, Matrix.mul_apply]
  have hvar0 : inputChanceRefVar singularityProb.chance singularityHatPolU pyrHat 0 1 = 0 := by
    rw [inputChanceRefVar_def]
    dsimp only
    rw [hquad, hcHat]
    simp
  have hvarPos : inputChanceRefVar singularityProb.chance singularityPosPol pyrPos 0 1 = 4 := by
    rw [inputChanceRefVar_def]
    dsimp only
    rw [hgain_pos_eq, hquad, hcPos]
    simp
  have hray_mean : ∀ lam : ℝ, (pyrHat + lam • (pyrPos - pyrHat)).stageMean 1 = 0 := fun lam ↦ by
    rw [MomentPyramid.stageMean_def]
    simp only [MomentPyramid.add_mean, MomentPyramid.smul_mean, MomentPyramid.sub_mean]
    change pyrHat.stageMean 1 + lam • (pyrPos.stageMean 1 - pyrHat.stageMean 1) = 0
    rw [hmHat, hmPos]
    simp
  have hray_cov00 : ∀ lam : ℝ,
      (pyrHat + lam • (pyrPos - pyrHat)).stageCov 1 0 0 = 4 * lam := fun lam ↦ by
    rw [MomentPyramid.stageCov_def]
    simp only [MomentPyramid.add_stateCov, MomentPyramid.smul_stateCov, MomentPyramid.sub_stateCov]
    change (pyrHat.stageCov 1 + lam • (pyrPos.stageCov 1 - pyrHat.stageCov 1)) 0 0 = 4 * lam
    rw [hcHat, hcPos]
    simp; ring
  have hray_var : ∀ lam : ℝ,
      inputChanceRefVar singularityProb.chance singularityHatPolU
        (pyrHat + lam • (pyrPos - pyrHat)) 0 1 = 4 * lam := fun lam ↦ by
    rw [inputChanceRefVar_def]
    dsimp only
    rw [hquad, hray_cov00 lam]
  have hnotdiff : ¬ DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
      inputChanceCon singularityProb.chance (unpackPolicy z) (unpackPyramid z) 0 1)
      (packDecision singularityHatPolU pyrHat) := by
    intro hdiff
    let z₀ := packDecision singularityHatPolU pyrHat
    let d : DecisionVec 2 2 1 1 := packDecision 0 (pyrPos - pyrHat)
    let ψ : ℝ → ℝ := fun t ↦
      inputChanceCon singularityProb.chance (unpackPolicy (z₀ + t • d))
        (unpackPyramid (z₀ + t • d)) 0 1
    have hψ_diff : DifferentiableAt ℝ ψ 0 := by
      have hline : DifferentiableAt ℝ (fun t : ℝ ↦ z₀ + t • d) 0 := by fun_prop
      have hdiff0 : DifferentiableAt ℝ (fun z : DecisionVec 2 2 1 1 ↦
          inputChanceCon singularityProb.chance (unpackPolicy z) (unpackPyramid z) 0 1)
          (z₀ + (0 : ℝ) • d) := by
        simpa [z₀] using hdiff
      exact hdiff0.comp 0 hline
    have hψ_eq : ∀ t : ℝ, ψ t = 2 * √t - 1 := fun t ↦ by
      have hpol : unpackPolicy (z₀ + t • d) = singularityHatPolU := by
        rw [unpackPolicy_add, unpackPolicy_smul]
        simp [z₀, d]
      have hunp : unpackPyramid (z₀ + t • d) = pyrHat + t • (pyrPos - pyrHat) := by
        rw [unpackPyramid_add, unpackPyramid_smul]
        simp [z₀, d]
      dsimp only [ψ]
      rw [hpol, hunp, inputChanceCon_def]
      dsimp only
      have hff0 : singularityHatPolU.feedforward 1 = 0 := rfl
      rw [hray_mean t, hquad, hray_cov00 t, Matrix.mulVec_zero, add_zero, hff0, dotProduct_zero,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
        show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      dsimp only [singularityProb]
      rw [ChanceConstrained.cantelliReliabilityIndex_one_half]
      ring
    have hsqrt_diff : DifferentiableAt ℝ Real.sqrt 0 := by
      have hhalf : DifferentiableAt ℝ (fun t : ℝ ↦ (1 / 2 : ℝ) * (ψ t + 1)) 0 :=
        (hψ_diff.add_const 1).const_mul (1 / 2)
      have heq : (fun t : ℝ ↦ (1 / 2 : ℝ) * (ψ t + 1)) = Real.sqrt := by
        ext t; rw [hψ_eq]; ring
      rwa [heq] at hhalf
    exact not_differentiableAt_sqrt_zero hsqrt_diff
  refine ⟨SingularitySample, inferInstance, singularityProb, singularityEns,
    singularityHatPolU, singularityPosPol, pyrHat, pyrPos, singularityProb_isRegular,
    singularityEns_isWellPosed, rfl, rfl, hgain_ne, hvar0, by rw [hvarPos]; norm_num, hnotdiff,
    fun hfoa ↦ hnotdiff hfoa.2.1, fun lam hlam ↦ by rw [hray_var lam]; positivity, ?_⟩
  have hev : ∀ᶠ lam : ℝ in 𝓝[>] 0,
      inputChanceConLin singularityProb.chance singularityHatPolU
        (pyrHat + lam • (pyrPos - pyrHat)) singularityPosPol pyrPos 0 1 =
        (1 + lam) / √lam - 1 := by
    refine Filter.eventually_of_mem self_mem_nhdsWithin fun lam (hlam : 0 < lam) ↦ ?_
    rw [inputChanceConLin_def]
    dsimp only
    rw [hray_var lam, hray_mean lam, hmPos]
    have hlinB : linBilinear (· *ᵥ ·) (singularityHatPolU.gain 1) 0
        (singularityPosPol.gain 1) 0 = 0 := by
      rw [linBilinear_def]; simp
    have hlinT : linTrilinear (fun X Y Z ↦ X * Y * Z)
        (singularityHatPolU.gain 1) ((pyrHat + lam • (pyrPos - pyrHat)).stageCov 1)
        (singularityHatPolU.gain 1)ᵀ
        (singularityPosPol.gain 1) (pyrPos.stageCov 1) (singularityPosPol.gain 1)ᵀ =
        singularityHatPolU.gain 1 * pyrPos.stageCov 1 * (singularityHatPolU.gain 1)ᵀ := by
      rw [← hgain_pos_eq]
      exact linTrilinear_self_middle (fun X Y Z ↦ X * Y * Z)
        (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
        (fun X Y₁ Y₂ Z ↦ by simp [Matrix.mul_add, Matrix.add_mul])
        (fun X Y Z ↦ by simp)
        (singularityPosPol.gain 1) ((pyrHat + lam • (pyrPos - pyrHat)).stageCov 1)
        (pyrPos.stageCov 1) (singularityPosPol.gain 1)ᵀ
    have hff0 : singularityPosPol.feedforward 1 = 0 := rfl
    rw [hlinB, hlinT, hff0, add_zero, dotProduct_zero, hquad, hcPos]
    simp only [singularityProb, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
      ChanceConstrained.cantelliReliabilityIndex_one_half,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsq_pos : 0 < √lam := Real.sqrt_pos.mpr hlam
    field_simp [hsq_pos.ne']
    rw [Real.sq_sqrt hlam.le]
    ring
  exact tendsto_singularity_blowup.congr' (hev.mono fun _ h ↦ h.symm)

end SingularityCounterexample

/-- Replacing the reference cross-moment `muExtHat j'` by the decision variable `muExt j'` in
the gain-perturbation product `(L - LHat) *ᵥ muExt j'` of the single-step mean linearization
produces a bilinear map that disagrees with `meanStepLin` away from the reference point and
fails `IsContinuousAffine` on `DecisionVec`. -/
theorem erratum_appendixC_eqC1_not_affine :
    ∃ (prob : CovarianceSteeringProblem 1 2 1 1 1 1 1)
      (LHat L : Matrix (Fin 1) (Fin 2) ℝ) (v : Fin 1 → ℝ)
      (muCurrHat muCurr : Fin 2 → ℝ) (muExtHat muExt : Fin 1 → (Fin 2 → ℝ))
      (pMomCurr : ℝ) (pMomExt : Fin 1 → ℝ),
      prob.IsRegular ∧
      (let unhattedStep := fun (L' : Matrix (Fin 1) (Fin 2) ℝ) (v' : Fin 1 → ℝ)
          (muC : Fin 2 → ℝ) (muE : Fin 1 → (Fin 2 → ℝ)) ↦
        prob.dyn.aBar *ᵥ muC +
          prob.dyn.bBar *ᵥ linBilinear (· *ᵥ ·) LHat muCurrHat L' muC +
          pMomCurr • (prob.dyn.bBar *ᵥ v') +
          ∑ j' : Fin 1, (prob.dyn.aTilde j' *ᵥ muE j' +
            prob.dyn.bTilde j' *ᵥ (LHat *ᵥ (muE j' - muExtHat j') +
              (L' - LHat) *ᵥ muE j' + LHat *ᵥ muExtHat j') +
            pMomExt j' • (prob.dyn.bTilde j' *ᵥ v'))
      unhattedStep L v muCurr muExt ≠
        meanStepLin prob.dyn LHat muCurrHat muExtHat L v muCurr muExt pMomCurr pMomExt ∧
      ¬ IsContinuousAffine (fun z : DecisionVec 1 2 1 1 ↦
        unhattedStep ((unpackPolicy z).gain 0) ((unpackPolicy z).feedforward 0)
          ((unpackPyramid z).mean 0 (nilWordUpTo 1 1))
          (fun j' ↦ (unpackPyramid z).mean 0 (snocWord 0 (nilWordUpTo 1 0) j')) 1)) := by
  let L : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let mu : Fin 1 → (Fin 2 → ℝ) := fun _ ↦ ![1, 0]
  refine ⟨erratumProb, 0, L, 0, 0, 0, 0, mu, 0, 0, erratumProb_isRegular, ?_⟩
  let unhattedStep := fun (L' : Matrix (Fin 1) (Fin 2) ℝ) (v' : Fin 1 → ℝ)
      (muC : Fin 2 → ℝ) (muE : Fin 1 → (Fin 2 → ℝ)) ↦
    erratumProb.dyn.aBar *ᵥ muC +
      erratumProb.dyn.bBar *ᵥ linBilinear (· *ᵥ ·) (0 : Matrix (Fin 1) (Fin 2) ℝ) 0 L' muC +
      (0 : ℝ) • (erratumProb.dyn.bBar *ᵥ v') +
      ∑ j' : Fin 1, (erratumProb.dyn.aTilde j' *ᵥ muE j' +
        erratumProb.dyn.bTilde j' *ᵥ ((0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ
            (muE j' - (0 : Fin 1 → Fin 2 → ℝ) j') +
          (L' - 0) *ᵥ muE j' + (0 : Matrix (Fin 1) (Fin 2) ℝ) *ᵥ (0 : Fin 1 → Fin 2 → ℝ) j') +
        (0 : Fin 1 → ℝ) j' • (erratumProb.dyn.bTilde j' *ᵥ v'))
  change unhattedStep L 0 0 mu ≠ meanStepLin erratumProb.dyn 0 0 0 L 0 0 mu 0 0 ∧
    ¬ IsContinuousAffine (fun z : DecisionVec 1 2 1 1 ↦
      unhattedStep ((unpackPolicy z).gain 0) ((unpackPolicy z).feedforward 0)
        ((unpackPyramid z).mean 0 (nilWordUpTo 1 1))
        (fun j' ↦ (unpackPyramid z).mean 0 (snocWord 0 (nilWordUpTo 1 0) j')) 1)
  constructor
  · intro heq
    have h1 := congr_fun heq 1
    rw [meanStepLin_def] at h1
    simp [unhattedStep, linBilinear_def, erratumProb, erratumDyn, L, mu, Matrix.mulVec, dotProduct,
      Matrix.mul_apply] at h1
  · intro haff
    rcases haff with ⟨ℓ, c, h⟩
    let pol₁ : AffineFeedbackPolicy 1 2 1 := ⟨fun _ ↦ L, 0⟩
    let pyr₁ : MomentPyramid 1 2 1 :=
      ⟨fun _ α i ↦ if α.val = [0] ∧ i = 0 then 1 else 0, 0, 0⟩
    let z₁ : DecisionVec 1 2 1 1 := packDecision pol₁ pyr₁
    let z₂ : DecisionVec 1 2 1 1 := (2 : ℝ) • z₁
    have hz0 := h 0
    simp only [unpackPolicy_zero, unpackPyramid_zero, map_zero, zero_add] at hz0
    have hlhs0 : unhattedStep ((0 : AffineFeedbackPolicy 1 2 1).gain 0)
        ((0 : AffineFeedbackPolicy 1 2 1).feedforward 0)
        ((0 : MomentPyramid 1 2 1).mean 0 (nilWordUpTo 1 1))
        (fun j' ↦ (0 : MomentPyramid 1 2 1).mean 0 (snocWord 0 (nilWordUpTo 1 0) j')) 1 = 0 := by
      simp [unhattedStep, linBilinear_def]
    have hc0 : c = 0 := by rw [hlhs0] at hz0; exact hz0.symm
    have hz1 := h z₁
    simp only [z₁, unpackPolicy_packDecision, unpackPyramid_packDecision, hc0, add_zero] at hz1
    have hlhs1 : unhattedStep (pol₁.gain 0) (pol₁.feedforward 0)
        (pyr₁.mean 0 (nilWordUpTo 1 1))
        (fun j' ↦ pyr₁.mean 0 (snocWord 0 (nilWordUpTo 1 0) j')) 1 = 2 := by
      simp [unhattedStep, linBilinear_def, erratumProb, erratumDyn, pol₁, pyr₁, L, Matrix.mulVec,
        dotProduct, Matrix.mul_apply]
      norm_num
    rw [hlhs1] at hz1
    have hz2 := h z₂
    simp only [z₂, z₁, unpackPolicy_smul, unpackPyramid_smul, unpackPolicy_packDecision,
      unpackPyramid_packDecision, map_smul, smul_eq_mul, hc0, add_zero, ← hz1] at hz2
    have hlhs2 : unhattedStep (((2 : ℝ) • pol₁).gain 0) (((2 : ℝ) • pol₁).feedforward 0)
        (((2 : ℝ) • pyr₁).mean 0 (nilWordUpTo 1 1))
        (fun j' ↦ ((2 : ℝ) • pyr₁).mean 0 (snocWord 0 (nilWordUpTo 1 0) j')) 1 = 6 := by
      simp [unhattedStep, linBilinear_def, erratumProb, erratumDyn, pol₁, pyr₁, L, Matrix.mulVec,
        dotProduct, Matrix.mul_apply]
      norm_num
    rw [hlhs2] at hz2
    norm_num at hz2

/-- On a regular covariance steering problem whose nominal state transition matrix `aBar` is
non-symmetric, omitting the right-hand transpose in the feedforward cross-covariance block
`bBar * Matrix.vecMulVec v sigPX * aBarᵀ` of `quadCovBlockLin` and `stateCovStepLin` alters the
resulting matrix even at the linearization reference point itself. -/
theorem erratum_appendixC_eqC3_missing_transpose :
    ∃ (prob : CovarianceSteeringProblem 1 2 1 1 1 1 1)
      (sigPX : Fin 2 → ℝ) (v : Fin 1 → ℝ),
      prob.IsRegular ∧
      prob.dyn.bBar * Matrix.vecMulVec v sigPX * prob.dyn.aBar ≠
        prob.dyn.bBar * Matrix.vecMulVec v sigPX * prob.dyn.aBarᵀ := by
  refine ⟨erratumProb, ![0, 1], ![1], erratumProb_isRegular, ?_⟩
  intro heq
  have h10 := congr_fun (congr_fun heq 1) 0
  simp [erratumProb, erratumDyn, Matrix.mul_apply, Fin.sum_univ_two] at h10

end Papers.arxiv_2303_10293

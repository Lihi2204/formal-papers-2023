module

/- Source paper attribution (adapted work):
   Title: Function Approximation with Randomly Initialized Neural Networks for Approximate
          Model Reference Adaptive Control
   Creators: Tyler Lekang, Andrew Lamperski
   Source: arXiv:2303.16251 (v1, 2023-03-28), https://arxiv.org/abs/2303.16251
   Copyright: Copyright © 2023 Tyler Lekang, Andrew Lamperski
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
            https://creativecommons.org/licenses/by/4.0/
            (https://creativecommons.org/licenses/by/4.0/legalcode)
   Warranty disclaimer: Adapted and provided without warranties (CC BY 4.0 Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: No endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import Papers.arxiv_2303_16251.Background
public import Papers.arxiv_2303_16251.MollifierKernel

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mollified Approximations and Error Bounds

Formalizes mollified single-hidden-layer neural network approximations, mollified coefficient
height bounds, augmented-input root-mean-square norms, approximation error bounds in
$L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$, the large-$\lambda$ convergence corollary, and a
genuine-carrier counterexample on unexpanded feasible input sets for `arXiv:2303.16251v1`.

## Main declarations

* Mollified coefficients and height bound: `Papers.arxiv_2303_16251.mollifiedCoeff`,
  `continuous_mollifiedCoeff`, `hasCompactSupport_mollifiedCoeff`, `integrable_mollifiedCoeff`,
  `mollifiedCoeffMax`, `abs_mollifiedCoeff_le_mollifiedCoeffMax`, `setIntegral_mollifiedCoeff`.
* Mollified approximation, moments, and $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ membership:
  `Papers.arxiv_2303_16251.mollifiedApprox`, `mollifiedApprox_eq_integralRep`,
  `IsLambdaExpansion.setIntegral_mollifiedDelta_sub_mul_eq_supportCube`,
  `integrableOn_mollifiedCoeff_mul_act`, `mollifiedApprox_eq_sum_setIntegral`,
  `baseApprox_eq_sum_setIntegral`, `augInputNorm`, `augInputL2Norm`,
  `memLp_augInputNorm_uniformProb`, `one_le_augInputL2Norm`, `memLp_neuronBasis_uniformProb`,
  `memLp_baseApprox_uniformProb`, `memLp_mollifiedApprox_uniformProb`.
* Mollification error bounds and large-$\lambda$ convergence:
  `abs_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn`,
  `abs_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn`,
  `l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn`,
  `l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn`,
  `l2UnifNorm_baseApprox_sub_mollifiedApprox_le`, `lambdaExpandedSet_anti`,
  `tendsto_l2UnifNorm_baseApprox_sub_mollifiedApprox_atTop`,
  `exists_counterexample_mollifiedApprox_unexpanded_feasibleInputSet`.

## Source correspondence

* `\label{sec:apx:mollApx}` and `\label{sec:apx:moll}` (`mollified.tex:50–152`): `mollifiedCoeff`
  (`\label{eq:apx:gLam}`), `mollifiedApprox` (`\label{eq:apx:mollApx}`),
  `mollifiedApprox_eq_integralRep` (`\label{eq:apx:intRep}`), `baseApprox_eq_sum_setIntegral`
  (`\label{eq:apx:baseIntRep}`, `\label{eq:apx:baseIntRepLam}`, `appendix.tex:440–448`).
* `\label{eq:apx:Cgl}` (`random.tex:70–73`) and `\label{eq:apx:EB}` (`mollified.tex:154–161`):
  `mollifiedCoeffMax`, `abs_mollifiedCoeff_le_mollifiedCoeffMax`, `augInputNorm`, `augInputL2Norm`.
* `\label{thm:apx:moll}` (`mollified.tex:166–192`, `\label{eq:apx:epslSupBound}`,
  `\label{eq:apx:epslL2Bound}`) and `\label{app:apx:mollProof}` (`appendix.tex:438–518`,
  `\label{eq:appApx:absDifffNflN}`): pointwise and $L^2(\mathcal{B}, \bar\mu_{\mathcal{B}})$ error
  bounds, `lambdaExpandedSet_anti`, and `tendsto_l2UnifNorm_baseApprox_sub_mollifiedApprox_atTop`.

## Formalization notes

* In `\label{thm:apx:moll}` (`mollified.tex:166–178`) and `\label{app:apx:mollProof}`
  (`appendix.tex:488–510`), bounding $|\sigma(\gamma_i^\top X) - \sigma(\phi^\top X)|$ for
  $\phi \in \Upsilon_{i,\lambda} \subseteq \Upsilon_\lambda$ requires bounded oscillation or
  Lipschitz growth on `feasibleInputSet Υlam B` rather than the unexpanded `feasibleInputSet Υ B`
  from `\label{sigAsmpt}`. The error bounds are proved on `feasibleInputSet Υlam B`, and
  `exists_counterexample_mollifiedApprox_unexpanded_feasibleInputSet` shows on genuine Euclidean
  carriers that both conclusions fail strictly when growth holds only on `feasibleInputSet Υ B`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2303_16251

/-! ### 1. Mollified Coefficient Function and Uniform Height Bound -/

/-- Mollified coefficient function `φ ↦ ∑ i, θ i * mollifiedDelta lam (φ - γ i)`. -/
def mollifiedCoeff {n N : ℕ} (lam : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (φ : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin N, θ i * mollifiedDelta lam (φ - γ i)
theorem mollifiedCoeff_def {n N : ℕ} (lam : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedCoeff lam θ γ = fun φ ↦ ∑ i : Fin N, θ i * mollifiedDelta lam (φ - γ i) := by rfl
@[simp, grind =] theorem mollifiedCoeff_apply {n N : ℕ} (lam : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedCoeff lam θ γ φ = ∑ i : Fin N, θ i * mollifiedDelta lam (φ - γ i) := by rfl

/-- `mollifiedCoeff lam θ γ` is continuous on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop] theorem continuous_mollifiedCoeff {n N : ℕ} (lam : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : Continuous (mollifiedCoeff lam θ γ) := by
  rw [mollifiedCoeff_def]; fun_prop

/-- `mollifiedCoeff lam θ γ` is Borel measurable on `EuclideanSpace ℝ (Fin (n + 1))`. -/
@[fun_prop] theorem measurable_mollifiedCoeff {n N : ℕ} (lam : ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : Measurable (mollifiedCoeff lam θ γ) :=
  (continuous_mollifiedCoeff lam θ γ).measurable

/-- For `0 < lam`, `mollifiedCoeff lam θ γ` has compact support. -/
theorem hasCompactSupport_mollifiedCoeff {n N : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : HasCompactSupport (mollifiedCoeff lam θ γ) := by
  rw [show mollifiedCoeff lam θ γ = ∑ i ∈ Finset.univ,
    (fun _ : EuclideanSpace ℝ (Fin (n + 1)) ↦ θ i) • (fun φ ↦ mollifiedDelta lam (φ - γ i)) by
      ext φ; simp [mollifiedCoeff_apply]]
  exact HasCompactSupport.finset_sum fun i _ ↦
    (hasCompactSupport_mollifiedDelta_sub hlam (γ i)).smul_left

/-- For `0 < lam`, `mollifiedCoeff lam θ γ` is Lebesgue integrable on `ℝ^{n+1}`. -/
theorem integrable_mollifiedCoeff {n N : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) : Integrable (mollifiedCoeff lam θ γ) volume :=
  (continuous_mollifiedCoeff lam θ γ).integrable_of_hasCompactSupport
    (hasCompactSupport_mollifiedCoeff hlam θ γ)

/-- For `0 < lam`, `mollifiedCoeff lam θ γ` is Lebesgue integrable on every subset `Υlam`. -/
theorem integrableOn_mollifiedCoeff {n N : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    IntegrableOn (mollifiedCoeff lam θ γ) Υlam volume :=
  (integrable_mollifiedCoeff hlam θ γ).integrableOn

/-- Uniform height upper bound `(∑ i, |θ i|) * (bumpNormConst * lam / exp 1) ^ (n + 1)` on
`mollifiedCoeff`. -/
def mollifiedCoeffMax (n : ℕ) {N : ℕ} (lam : ℝ) (θ : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, |θ i|) * (bumpNormConst * lam / Real.exp 1) ^ (n + 1)
theorem mollifiedCoeffMax_def (n : ℕ) {N : ℕ} (lam : ℝ) (θ : Fin N → ℝ) :
    mollifiedCoeffMax n lam θ =
      (∑ i : Fin N, |θ i|) * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) := by rfl

/-- For `0 < lam`, `mollifiedCoeffMax n lam θ` is nonnegative. -/
theorem mollifiedCoeffMax_nonneg (n : ℕ) {N : ℕ} {lam : ℝ} (hlam : 0 < lam) (θ : Fin N → ℝ) :
    0 ≤ mollifiedCoeffMax n lam θ := by
  rw [mollifiedCoeffMax_def]
  exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i))
    (pow_nonneg (div_nonneg (mul_nonneg bumpNormConst_pos.le hlam.le) (Real.exp_pos 1).le) (n + 1))

/-- Monotonicity of `mollifiedCoeffMax` under `∑ i, |θ i| ≤ SN` when `0 < lam`. -/
theorem mollifiedCoeffMax_le_of_sum_abs_le (n : ℕ) {N : ℕ} {lam SN : ℝ} {θ : Fin N → ℝ}
    (hlam : 0 < lam) (hθ : ∑ i : Fin N, |θ i| ≤ SN) :
    mollifiedCoeffMax n lam θ ≤ SN * (bumpNormConst * lam / Real.exp 1) ^ (n + 1) := by
  rw [mollifiedCoeffMax_def]
  exact mul_le_mul_of_nonneg_right hθ
    (pow_nonneg (div_nonneg (mul_nonneg bumpNormConst_pos.le hlam.le) (Real.exp_pos 1).le) (n + 1))

/-- Pointwise bound `|mollifiedCoeff lam θ γ φ| ≤ mollifiedCoeffMax n lam θ` for `0 < lam`. -/
theorem abs_mollifiedCoeff_le_mollifiedCoeffMax {n N : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (φ : EuclideanSpace ℝ (Fin (n + 1))) :
    |mollifiedCoeff lam θ γ φ| ≤ mollifiedCoeffMax n lam θ := by
  rw [mollifiedCoeff_apply, mollifiedCoeffMax_def, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (mollifiedDelta_nonneg hlam (φ - γ i))]
  exact mul_le_mul_of_nonneg_left (mollifiedDelta_le hlam (φ - γ i)) (abs_nonneg (θ i))

/-- Over any `λ`-expansion `Υlam` of `Υ` with `0 < lam` and `γ i ∈ Υ`, `mollifiedCoeff` integrates
to `∑ i, θ i`. -/
theorem setIntegral_mollifiedCoeff {n N : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hExp : IsLambdaExpansion lam Υ Υlam)
    (hlam : 0 < lam) (θ : Fin N → ℝ) {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hγ : ∀ i : Fin N, γ i ∈ Υ) :
    ∫ φ in Υlam, mollifiedCoeff lam θ γ φ = ∑ i : Fin N, θ i := by
  simp_rw [mollifiedCoeff_apply]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    (integrableOn_mollifiedDelta_sub hlam (γ i) Υlam).const_mul (θ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul, hExp.setIntegral_mollifiedDelta_sub hlam (hγ i), mul_one]

/-! ### 2. Mollified Approximation, Augmented Input Moments, and `L²` Membership -/

/-- Mollified single-hidden-layer neural network approximation over `Υlam`. -/
def mollifiedApprox {n N : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ) (σ : ℝ → ℝ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ φ in Υlam, mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ
theorem mollifiedApprox_def {n N : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ)
    (σ : ℝ → ℝ) (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    mollifiedApprox Υlam lam σ θ γ =
      fun x ↦ ∫ φ in Υlam, mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ := by rfl
@[simp, grind =] theorem mollifiedApprox_apply {n N : ℕ}
    (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) :
    mollifiedApprox Υlam lam σ θ γ x =
      ∫ φ in Υlam, mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ := by rfl

/-- `mollifiedApprox` coincides with `integralRep` applied to `mollifiedCoeff`. -/
theorem mollifiedApprox_eq_integralRep {n N : ℕ} (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (lam : ℝ) (σ : ℝ → ℝ) (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    mollifiedApprox Υlam lam σ θ γ x = integralRep Υlam σ (mollifiedCoeff lam θ γ) x := by
  rw [mollifiedApprox_apply, integralRep_def]

/-- `mollifiedApprox Υlam lam σ θ γ` is Borel measurable whenever `σ` is measurable. -/
@[fun_prop] theorem measurable_mollifiedApprox {n N : ℕ}
    (Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))) (lam : ℝ) {σ : ℝ → ℝ} (hσ : Measurable σ)
    (θ : Fin N → ℝ) (γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))) :
    Measurable (mollifiedApprox Υlam lam σ θ γ) := by
  rw [mollifiedApprox_def]
  have hjoint : Measurable
      (Function.uncurry fun (φ : EuclideanSpace ℝ (Fin (n + 1))) (x : EuclideanSpace ℝ (Fin n)) ↦
        mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ) :=
    ((measurable_mollifiedCoeff lam θ γ).comp measurable_fst).mul
      (hσ.comp (continuous_fst.inner (continuous_augInput.comp continuous_snd)).measurable)
  exact (hjoint.stronglyMeasurable.integral_prod_left (μ := volume.restrict Υlam)).measurable

/-- Integrating against `mollifiedDelta lam (· - γ₀)` over `Υlam` restricts to
`mollifiedSupportCube lam γ₀`. -/
theorem IsLambdaExpansion.setIntegral_mollifiedDelta_sub_mul_eq_supportCube {n : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hExp : IsLambdaExpansion lam Υ Υlam)
    (hlam : 0 < lam) {γ₀ : EuclideanSpace ℝ (Fin (n + 1))} (hγ₀ : γ₀ ∈ Υ)
    (g : EuclideanSpace ℝ (Fin (n + 1)) → ℝ) :
    ∫ φ in Υlam, mollifiedDelta lam (φ - γ₀) * g φ =
      ∫ φ in mollifiedSupportCube lam γ₀, mollifiedDelta lam (φ - γ₀) * g φ := by
  have hsub : mollifiedSupportCube lam γ₀ ⊆ Υlam := (isLambdaExpansion_iff.mp hExp) γ₀ hγ₀
  exact (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    MeasurableSet.univ (Set.subset_univ Υlam) fun φ hφ ↦ by
      rw [mollifiedDelta_sub_eq_zero_of_not_mem hlam fun hm ↦ hφ.2 (hsub hm), zero_mul]).symm.trans
    (MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      MeasurableSet.univ (Set.subset_univ _) fun φ hφ ↦ by
        rw [mollifiedDelta_sub_eq_zero_of_not_mem hlam hφ.2, zero_mul])

private lemma integrable_mollifiedDelta_sub_mul_act_of_support_bound {n : ℕ} {lam M : ℝ}
    {σ : ℝ → ℝ} {γ₀ : EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hσ : Measurable σ)
    (hM : ∀ φ ∈ mollifiedSupportCube lam γ₀, |σ ⟪φ, augInput x⟫_ℝ| ≤ M) :
    Integrable (fun φ ↦ mollifiedDelta lam (φ - γ₀) * σ ⟪φ, augInput x⟫_ℝ) volume := by
  have hmeas : Measurable fun φ ↦ mollifiedDelta lam (φ - γ₀) * σ ⟪φ, augInput x⟫_ℝ :=
    ((measurable_mollifiedDelta lam).comp (continuous_sub_right γ₀).measurable).mul
      (hσ.comp (continuous_id.inner continuous_const).measurable)
  refine Integrable.mono' ((integrable_mollifiedDelta_sub hlam γ₀).mul_const M)
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun φ ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifiedDelta_nonneg hlam (φ - γ₀))]
  by_cases hφ : φ ∈ mollifiedSupportCube lam γ₀
  · exact mul_le_mul_of_nonneg_left (hM φ hφ) (mollifiedDelta_nonneg hlam (φ - γ₀))
  · rw [mollifiedDelta_sub_eq_zero_of_not_mem hlam hφ, zero_mul, zero_mul]

private lemma support_act_bound_of_isBoundedOscOn {n : ℕ} {lam Dσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} {γ₀ φ : EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hExp : IsLambdaExpansion lam Υ Υlam) (hγ₀ : γ₀ ∈ Υ) (hx : x ∈ B)
    (hOsc : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ)
    (hφ : φ ∈ mollifiedSupportCube lam γ₀) :
    |σ ⟪γ₀, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ| ≤ Dσ :=
  (isBoundedOscOn_iff.mp hOsc).2 _ (inner_augInput_mem_feasibleInputSet (hExp.subset hlam hγ₀) hx)
    _ (inner_augInput_mem_feasibleInputSet ((isLambdaExpansion_iff.mp hExp) γ₀ hγ₀ hφ) hx)

private lemma support_act_bound_of_isLipschitzActOn {n : ℕ} {lam Lσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} {γ₀ φ : EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hExp : IsLambdaExpansion lam Υ Υlam) (hγ₀ : γ₀ ∈ Υ) (hx : x ∈ B)
    (hLip : IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ)
    (hφ : φ ∈ mollifiedSupportCube lam γ₀) :
    |σ ⟪γ₀, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ| ≤
      (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * ‖augInput x‖ := by
  have h1 := (isLipschitzActOn_iff.mp hLip).2
    _ (inner_augInput_mem_feasibleInputSet (hExp.subset hlam hγ₀) hx)
    _ (inner_augInput_mem_feasibleInputSet ((isLambdaExpansion_iff.mp hExp) γ₀ hγ₀ hφ) hx)
  have h2 : |⟪γ₀, augInput x⟫_ℝ - ⟪φ, augInput x⟫_ℝ| ≤
      (Real.sqrt (n + 1 : ℝ) / lam) * ‖augInput x‖ := by
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm (γ₀ - φ) (augInput x)).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le_of_mem_mollifiedSupportCube hlam hφ)
        (norm_nonneg (augInput x)))
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (isLipschitzActOn_iff.mp hLip).1.le)).trans_eq
    (by ring)

private lemma integrable_mollifiedDelta_sub_mul_act_of_growth {n : ℕ} {lam Dσ Lσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} {γ₀ : EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam) (hγ₀ : γ₀ ∈ Υ)
    (hx : x ∈ B) (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) :
    Integrable (fun φ ↦ mollifiedDelta lam (φ - γ₀) * σ ⟪φ, augInput x⟫_ℝ) volume := by
  rcases hσ_growth with hOsc | hLip
  · refine integrable_mollifiedDelta_sub_mul_act_of_support_bound hlam hσ
      (M := |σ ⟪γ₀, augInput x⟫_ℝ| + Dσ) fun φ hφ ↦ ?_
    linarith [support_act_bound_of_isBoundedOscOn hlam hExp hγ₀ hx hOsc hφ,
      abs_sub_abs_le_abs_sub (σ ⟪φ, augInput x⟫_ℝ) (σ ⟪γ₀, augInput x⟫_ℝ),
      abs_sub_comm (σ ⟪γ₀, augInput x⟫_ℝ) (σ ⟪φ, augInput x⟫_ℝ)]
  · refine integrable_mollifiedDelta_sub_mul_act_of_support_bound hlam hσ
      (M := |σ ⟪γ₀, augInput x⟫_ℝ| + (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * ‖augInput x‖)
      fun φ hφ ↦ ?_
    linarith [support_act_bound_of_isLipschitzActOn hlam hExp hγ₀ hx hLip hφ,
      abs_sub_abs_le_abs_sub (σ ⟪φ, augInput x⟫_ℝ) (σ ⟪γ₀, augInput x⟫_ℝ),
      abs_sub_comm (σ ⟪γ₀, augInput x⟫_ℝ) (σ ⟪φ, augInput x⟫_ℝ)]

/-- Under bounded oscillation or Lipschitz growth on `feasibleInputSet Υlam B`,
`φ ↦ mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ` is integrable on `Υlam`. -/
theorem integrableOn_mollifiedCoeff_mul_act {n N : ℕ} {lam Dσ Lσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (θ : Fin N → ℝ) {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B) :
    IntegrableOn (fun φ ↦ mollifiedCoeff lam θ γ φ * σ ⟪φ, augInput x⟫_ℝ) Υlam volume := by
  simp_rw [mollifiedCoeff_apply, Finset.sum_mul, mul_assoc]
  exact (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_mollifiedDelta_sub_mul_act_of_growth hlam hσ hExp (hγ i) hx
      hσ_growth).const_mul (θ i)).integrableOn

/-- Finite-sum decomposition of `mollifiedApprox` over individual neuron integrals. -/
theorem mollifiedApprox_eq_sum_setIntegral {n N : ℕ} {lam Dσ Lσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (θ : Fin N → ℝ) {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ B) :
    mollifiedApprox Υlam lam σ θ γ x =
      ∑ i : Fin N, θ i * ∫ φ in Υlam, mollifiedDelta lam (φ - γ i) * σ ⟪φ, augInput x⟫_ℝ := by
  rw [mollifiedApprox_apply]
  simp_rw [mollifiedCoeff_apply, Finset.sum_mul, mul_assoc]
  rw [MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
    ((integrable_mollifiedDelta_sub_mul_act_of_growth hlam hσ hExp (hγ i) hx
      hσ_growth).const_mul (θ i)).integrableOn]
  exact Finset.sum_congr rfl fun i _ ↦ MeasureTheory.integral_const_mul (θ i) _

/-- Rewrites `baseApprox σ θ γ x` over `Υlam` via the unit-mass property of `mollifiedDelta`. -/
theorem baseApprox_eq_sum_setIntegral {n N : ℕ} {lam : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} (hExp : IsLambdaExpansion lam Υ Υlam)
    (hlam : 0 < lam) (σ : ℝ → ℝ) (θ : Fin N → ℝ)
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (x : EuclideanSpace ℝ (Fin n)) :
    baseApprox σ θ γ x =
      ∑ i : Fin N, θ i * ∫ φ in Υlam, mollifiedDelta lam (φ - γ i) * σ ⟪γ i, augInput x⟫_ℝ := by
  rw [baseApprox_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_mul_const, hExp.setIntegral_mollifiedDelta_sub hlam (hγ i), one_mul]

/-- Euclidean norm `E(x) = ‖augInput x‖` of the augmented input vector associated with `x`. -/
def augInputNorm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖augInput x‖
theorem augInputNorm_def {n : ℕ} :
    (@augInputNorm n) = fun x : EuclideanSpace ℝ (Fin n) ↦ ‖augInput x‖ := by rfl
@[simp, grind =] theorem augInputNorm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    augInputNorm x = ‖augInput x‖ := by rfl

/-- `augInputNorm` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem continuous_augInputNorm {n : ℕ} : Continuous (@augInputNorm n) := by
  rw [augInputNorm_def]; exact continuous_augInput.norm

/-- `augInputNorm` is Borel measurable on `EuclideanSpace ℝ (Fin n)`. -/
@[fun_prop] theorem measurable_augInputNorm {n : ℕ} : Measurable (@augInputNorm n) :=
  continuous_augInputNorm.measurable

/-- Root-mean-square augmented input norm `E_B = ‖augInputNorm‖_B` under `uniformProb B`. -/
def augInputL2Norm {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) : ℝ := l2UnifNorm B augInputNorm
theorem augInputL2Norm_def {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    augInputL2Norm B = l2UnifNorm B augInputNorm := by rfl

/-- `augInputL2Norm B` is always nonnegative. -/
theorem augInputL2Norm_nonneg {n : ℕ} (B : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ augInputL2Norm B := by rw [augInputL2Norm_def]; exact l2UnifNorm_nonneg B augInputNorm

private lemma exists_augInputNorm_bound_of_isBounded {n : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB_bd : Bornology.IsBounded B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ B, augInputNorm x ≤ M := by
  obtain ⟨R, hR⟩ := hB_bd.subset_closedBall 0
  set R₀ : ℝ := max 0 R
  refine ⟨Real.sqrt (R₀ ^ 2 + 1), Real.sqrt_nonneg _, fun x hx ↦ ?_⟩
  have hx_le : ‖x‖ ≤ R₀ :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx : ‖x‖ ≤ R).trans
      (le_max_right 0 R)
  rw [augInputNorm_apply, norm_augInput_eq_sqrt]; exact Real.sqrt_le_sqrt (by gcongr)

/-- On any measurable bounded input set `B`, `augInputNorm` belongs to `L²(uniformProb B)`. -/
theorem memLp_augInputNorm_uniformProb {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) :
    MemLp (@augInputNorm n) 2 (uniformProb B) := by
  obtain ⟨M, _, hM⟩ := exists_augInputNorm_bound_of_isBounded hB_bd
  refine memLp_uniformProb_of_abs_le (C := M) hB
    measurable_augInputNorm.aestronglyMeasurable fun x hx ↦ ?_
  rw [augInputNorm_apply, abs_of_nonneg (norm_nonneg (augInput x)), ← augInputNorm_apply]
  exact hM x hx

/-- On any measurable bounded input set `B` of nonzero Lebesgue volume, `1 ≤ augInputL2Norm B`. -/
theorem one_le_augInputL2Norm {n : ℕ} {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (h0 : volume B ≠ 0) :
    1 ≤ augInputL2Norm B := by
  rw [augInputL2Norm_def, show (1 : ℝ) = |(1 : ℝ)| by norm_num,
    ← l2UnifNorm_const h0 hB_bd.measure_lt_top.ne 1, ← one_mul (l2UnifNorm B augInputNorm)]
  refine l2UnifNorm_le_mul_of_abs_le hB zero_le_one (memLp_augInputNorm_uniformProb hB hB_bd)
    fun x _ ↦ ?_
  rw [abs_one, one_mul, augInputNorm_apply, abs_of_nonneg (norm_nonneg (augInput x))]
  exact one_le_norm_augInput x

/-- Under bounded oscillation or Lipschitz growth on `feasibleInputSet Υ B`, `neuronBasis σ γ₀`
belongs to `L²(uniformProb B)` for every `γ₀ ∈ Υ`. -/
theorem memLp_neuronBasis_uniformProb {n : ℕ} {Dσ Lσ : ℝ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ} {γ₀ : EuclideanSpace ℝ (Fin (n + 1))}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hσ : Measurable σ) (hγ₀ : γ₀ ∈ Υ)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υ B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υ B) Lσ) :
    MemLp (neuronBasis σ γ₀) 2 (uniformProb B) := by
  rcases B.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact memLp_uniformProb_of_abs_le (C := 0) MeasurableSet.empty
      (measurable_neuronBasis hσ γ₀).aestronglyMeasurable fun _ hx ↦ hx.elim
  · rcases hσ_growth with hOsc | hLip
    · refine memLp_uniformProb_of_abs_le (C := |σ ⟪γ₀, augInput x₀⟫_ℝ| + Dσ) hB
        (measurable_neuronBasis hσ γ₀).aestronglyMeasurable fun x hx ↦ ?_
      rw [neuronBasis_apply]
      linarith [(isBoundedOscOn_iff.mp hOsc).2 _ (inner_augInput_mem_feasibleInputSet hγ₀ hx)
        _ (inner_augInput_mem_feasibleInputSet hγ₀ hx₀),
        abs_sub_abs_le_abs_sub (σ ⟪γ₀, augInput x⟫_ℝ) (σ ⟪γ₀, augInput x₀⟫_ℝ)]
    · obtain ⟨R, hR⟩ := hB_bd.subset_closedBall x₀
      set R₀ : ℝ := max 0 R
      refine memLp_uniformProb_of_abs_le
        (C := |σ ⟪γ₀, augInput x₀⟫_ℝ| + Lσ * (‖paramWeight γ₀‖ * R₀)) hB
        (measurable_neuronBasis hσ γ₀).aestronglyMeasurable fun x hx ↦ ?_
      rw [neuronBasis_apply]
      have hx_dist : ‖x - x₀‖ ≤ R₀ :=
        (by simpa [Metric.mem_closedBall, dist_eq_norm] using hR hx : ‖x - x₀‖ ≤ R).trans
          (le_max_right 0 R)
      have h1 := (isLipschitzActOn_iff.mp hLip).2 _ (inner_augInput_mem_feasibleInputSet hγ₀ hx)
        _ (inner_augInput_mem_feasibleInputSet hγ₀ hx₀)
      have h2 : |⟪γ₀, augInput x⟫_ℝ - ⟪γ₀, augInput x₀⟫_ℝ| ≤ ‖paramWeight γ₀‖ * R₀ := by
        rw [inner_augInput_sub]
        exact (abs_real_inner_le_norm (paramWeight γ₀) (x - x₀)).trans
          (mul_le_mul_of_nonneg_left hx_dist (norm_nonneg (paramWeight γ₀)))
      linarith [h1.trans (mul_le_mul_of_nonneg_left h2 (isLipschitzActOn_iff.mp hLip).1.le),
        abs_sub_abs_le_abs_sub (σ ⟪γ₀, augInput x⟫_ℝ) (σ ⟪γ₀, augInput x₀⟫_ℝ)]

/-- Under bounded oscillation or Lipschitz growth on `feasibleInputSet Υ B`, `baseApprox σ θ γ`
belongs to `L²(uniformProb B)` whenever `γ i ∈ Υ`. -/
theorem memLp_baseApprox_uniformProb {n N : ℕ} {Dσ Lσ : ℝ} {B : Set (EuclideanSpace ℝ (Fin n))}
    {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ} (hB : MeasurableSet B)
    (hB_bd : Bornology.IsBounded B) (hσ : Measurable σ) (θ : Fin N → ℝ)
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υ B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υ B) Lσ) :
    MemLp (baseApprox σ θ γ) 2 (uniformProb B) := by
  rw [show baseApprox σ θ γ = fun x ↦ ∑ i ∈ Finset.univ, θ i * neuronBasis σ (γ i) x by
    ext x; simp [baseApprox_apply]]
  exact MeasureTheory.memLp_finsetSum Finset.univ fun i _ ↦
    (memLp_neuronBasis_uniformProb hB hB_bd hσ (hγ i) hσ_growth).const_mul (θ i)

/-! ### 3. Pointwise and `L²(B, μ̄_B)` Mollification Error Bounds and Large-`λ` Limit -/

private lemma abs_baseApprox_sub_mollifiedApprox_le_of_support_bound {n N : ℕ} {lam SN C : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {σ : ℝ → ℝ} {θ : Fin N → ℝ}
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {x : EuclideanSpace ℝ (Fin n)}
    (hlam : 0 < lam) (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hC0 : 0 ≤ C)
    (hmoll_sum : mollifiedApprox Υlam lam σ θ γ x =
      ∑ i : Fin N, θ i * ∫ φ in Υlam, mollifiedDelta lam (φ - γ i) * σ ⟪φ, augInput x⟫_ℝ)
    (hsup : ∀ i : Fin N, ∀ φ ∈ mollifiedSupportCube lam (γ i),
      |σ ⟪γ i, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ| ≤ C) :
    |baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x| ≤ SN * C := by
  have hint_moll : ∀ i : Fin N,
      IntegrableOn (fun φ ↦ mollifiedDelta lam (φ - γ i) * σ ⟪φ, augInput x⟫_ℝ) Υlam volume :=
    fun i ↦ (integrable_mollifiedDelta_sub_mul_act_of_support_bound hlam hσ
      (M := |σ ⟪γ i, augInput x⟫_ℝ| + C) fun φ hφ ↦ by
        linarith [hsup i φ hφ, abs_sub_abs_le_abs_sub (σ ⟪φ, augInput x⟫_ℝ)
          (σ ⟪γ i, augInput x⟫_ℝ), abs_sub_comm (σ ⟪γ i, augInput x⟫_ℝ)
          (σ ⟪φ, augInput x⟫_ℝ)]).integrableOn
  have hdiff_eq : baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x = ∑ i : Fin N, θ i *
      ∫ φ in Υlam,
        mollifiedDelta lam (φ - γ i) * (σ ⟪γ i, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ) := by
    rw [baseApprox_eq_sum_setIntegral hExp hlam σ θ hγ x, hmoll_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sub, ← MeasureTheory.integral_sub
      ((integrableOn_mollifiedDelta_sub hlam (γ i) Υlam).mul_const _) (hint_moll i)]
    exact congrArg (θ i * ·) (MeasureTheory.integral_congr_ae <|
      Filter.Eventually.of_forall fun φ ↦ by dsimp only; ring)
  rw [hdiff_eq]
  have hterm : ∀ i : Fin N, |θ i * ∫ φ in Υlam,
      mollifiedDelta lam (φ - γ i) * (σ ⟪γ i, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ)| ≤
      |θ i| * C := fun i ↦ by
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (θ i))
    have hle : |∫ φ in Υlam,
        mollifiedDelta lam (φ - γ i) * (σ ⟪γ i, augInput x⟫_ℝ - σ ⟪φ, augInput x⟫_ℝ)| ≤
        ∫ φ in Υlam, mollifiedDelta lam (φ - γ i) * C := by
      rw [← Real.norm_eq_abs]
      refine MeasureTheory.norm_integral_le_of_norm_le
        ((integrableOn_mollifiedDelta_sub hlam (γ i) Υlam).mul_const C)
        (Filter.Eventually.of_forall fun φ ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mollifiedDelta_nonneg hlam (φ - γ i))]
      by_cases hφ : φ ∈ mollifiedSupportCube lam (γ i)
      · exact mul_le_mul_of_nonneg_left (hsup i φ hφ) (mollifiedDelta_nonneg hlam (φ - γ i))
      · rw [mollifiedDelta_sub_eq_zero_of_not_mem hlam hφ, zero_mul, zero_mul]
    exact hle.trans_eq <| by
      rw [MeasureTheory.integral_mul_const, hExp.setIntegral_mollifiedDelta_sub hlam (hγ i),
        one_mul]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ hterm i)).trans <|
    (Finset.sum_mul _ _ C).symm.trans_le (mul_le_mul_of_nonneg_right hθ hC0)

/-- Pointwise mollification error bound `|baseApprox - mollifiedApprox| ≤ SN * Dσ` on `B` under
bounded oscillation on `feasibleInputSet Υlam B`. -/
theorem abs_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn {n N : ℕ} {lam SN Dσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hlam : 0 < lam) (hσ : Measurable σ)
    (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hOsc : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ)
    (hx : x ∈ B) :
    |baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x| ≤ SN * Dσ :=
  abs_baseApprox_sub_mollifiedApprox_le_of_support_bound hlam hσ hExp hγ hθ
    (isBoundedOscOn_iff.mp hOsc).1.le
    (mollifiedApprox_eq_sum_setIntegral (Lσ := 1) hlam hσ hExp θ hγ (Or.inl hOsc) hx)
    fun i _ hφ ↦ support_act_bound_of_isBoundedOscOn hlam hExp (hγ i) hx hOsc hφ

/-- Pointwise mollification error bound
`|baseApprox - mollifiedApprox| ≤ SN * (Lσ * √(n + 1) / lam) * augInputNorm x` on `B` under
Lipschitz activation growth on `feasibleInputSet Υlam B`. -/
theorem abs_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn {n N : ℕ} {lam SN Lσ : ℝ}
    {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))} {B : Set (EuclideanSpace ℝ (Fin n))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    {x : EuclideanSpace ℝ (Fin n)} (hlam : 0 < lam) (hσ : Measurable σ)
    (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hLip : IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ)
    (hx : x ∈ B) :
    |baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x| ≤
      SN * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * augInputNorm x := by
  have hC0 : 0 ≤ (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * augInputNorm x := by
    rw [augInputNorm_apply]
    exact mul_nonneg
      (div_nonneg (mul_nonneg (isLipschitzActOn_iff.mp hLip).1.le (Real.sqrt_nonneg _)) hlam.le)
      (norm_nonneg (augInput x))
  rw [mul_assoc]
  exact abs_baseApprox_sub_mollifiedApprox_le_of_support_bound hlam hσ hExp hγ hθ hC0
    (mollifiedApprox_eq_sum_setIntegral (Dσ := 1) hlam hσ hExp θ hγ (Or.inr hLip) hx)
    fun i _ hφ ↦ (augInputNorm_apply x).symm ▸
      support_act_bound_of_isLipschitzActOn hlam hExp (hγ i) hx hLip hφ

/-- Under bounded oscillation or Lipschitz growth on `feasibleInputSet Υlam B`,
`mollifiedApprox Υlam lam σ θ γ` belongs to `L²(uniformProb B)`. -/
theorem memLp_mollifiedApprox_uniformProb {n N : ℕ} {lam Dσ Lσ : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hlam : 0 < lam)
    (hσ : Measurable σ) (hExp : IsLambdaExpansion lam Υ Υlam) (θ : Fin N → ℝ)
    {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) :
    MemLp (mollifiedApprox Υlam lam σ θ γ) 2 (uniformProb B) := by
  have hbase := memLp_baseApprox_uniformProb hB hB_bd hσ θ
    (fun i ↦ hExp.subset hlam (hγ i)) hσ_growth
  have hae : AEStronglyMeasurable
      (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) (uniformProb B) :=
    ((measurable_baseApprox hσ θ γ).sub
      (measurable_mollifiedApprox Υlam lam hσ θ γ)).aestronglyMeasurable
  rw [show mollifiedApprox Υlam lam σ θ γ =
    fun x ↦ baseApprox σ θ γ x - (baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) from
      funext fun _ ↦ (sub_sub_cancel _ _).symm]
  refine hbase.sub ?_
  rcases hσ_growth with hOsc | hLip
  · exact memLp_uniformProb_of_abs_le (C := (∑ i : Fin N, |θ i|) * Dσ) hB hae fun x hx ↦
      abs_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn hlam hσ hExp hγ le_rfl hOsc hx
  · obtain ⟨M, _, hM⟩ := exists_augInputNorm_bound_of_isBounded hB_bd
    have hK0 : 0 ≤ (∑ i : Fin N, |θ i|) * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) :=
      mul_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i))
        (div_nonneg (mul_nonneg (isLipschitzActOn_iff.mp hLip).1.le (Real.sqrt_nonneg _)) hlam.le)
    exact memLp_uniformProb_of_abs_le
      (C := (∑ i : Fin N, |θ i|) * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * M) hB hae fun x hx ↦
      (abs_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn hlam hσ hExp hγ le_rfl hLip
        hx).trans (mul_le_mul_of_nonneg_left (hM x hx) hK0)

/-- `L²(B, μ̄_B)` mollification error bound `‖baseApprox - mollifiedApprox‖_B ≤ SN * Dσ` under
bounded oscillation on `feasibleInputSet Υlam B`. -/
theorem l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn {n N : ℕ} {lam SN Dσ : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hB : MeasurableSet B) (hlam : 0 < lam) (hσ : Measurable σ)
    (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hOsc : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ) :
    l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) ≤ SN * Dσ :=
  l2UnifNorm_le_of_abs_le hB
    (mul_nonneg ((Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i)).trans hθ)
      (isBoundedOscOn_iff.mp hOsc).1.le)
    fun _ hx ↦ abs_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn hlam hσ hExp hγ hθ hOsc hx

/-- `L²(B, μ̄_B)` mollification error bound
`‖baseApprox - mollifiedApprox‖_B ≤ SN * (Lσ * √(n + 1) / lam) * augInputL2Norm B` under Lipschitz
activation growth on `feasibleInputSet Υlam B`. -/
theorem l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn {n N : ℕ} {lam SN Lσ : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hlam : 0 < lam) (hσ : Measurable σ)
    (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hLip : IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) :
    l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) ≤
      SN * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B := by
  have hC0 : 0 ≤ SN * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) :=
    mul_nonneg ((Finset.sum_nonneg fun i _ ↦ abs_nonneg (θ i)).trans hθ)
      (div_nonneg (mul_nonneg (isLipschitzActOn_iff.mp hLip).1.le (Real.sqrt_nonneg _)) hlam.le)
  rw [augInputL2Norm_def]
  refine l2UnifNorm_le_mul_of_abs_le hB hC0 (memLp_augInputNorm_uniformProb hB hB_bd) fun x hx ↦ ?_
  rw [augInputNorm_apply, abs_of_nonneg (norm_nonneg (augInput x)), ← augInputNorm_apply]
  exact abs_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn hlam hσ hExp hγ hθ hLip hx

/-- Combined disjunctive `L²(B, μ̄_B)` mollification error bound under bounded oscillation or
Lipschitz activation growth on `feasibleInputSet Υlam B`. -/
theorem l2UnifNorm_baseApprox_sub_mollifiedApprox_le {n N : ℕ} {lam SN Dσ Lσ : ℝ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ Υlam : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hlam : 0 < lam) (hσ : Measurable σ)
    (hExp : IsLambdaExpansion lam Υ Υlam) (hγ : ∀ i : Fin N, γ i ∈ Υ)
    (hθ : ∑ i : Fin N, |θ i| ≤ SN)
    (hσ_growth : IsBoundedOscOn σ (feasibleInputSet Υlam B) Dσ ∨
      IsLipschitzActOn σ (feasibleInputSet Υlam B) Lσ) :
    l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) ≤ SN * Dσ ∨
      l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam lam σ θ γ x) ≤
        SN * (Lσ * Real.sqrt (n + 1 : ℝ) / lam) * augInputL2Norm B :=
  hσ_growth.imp
    (l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isBoundedOscOn hB hlam hσ hExp hγ hθ)
    (l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn hB hB_bd hlam hσ hExp hγ hθ)

/-- Antitonicity of `lambdaExpandedSet` for `0 < lam₁ ≤ lam₂`. -/
theorem lambdaExpandedSet_anti {n : ℕ} {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂)
    (Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    lambdaExpandedSet lam₂ Υ ⊆ lambdaExpandedSet lam₁ Υ := by
  intro γ hγ; rw [mem_lambdaExpandedSet_iff] at hγ ⊢; rcases hγ with ⟨γ₀, hγ₀, hcoord⟩
  exact ⟨γ₀, hγ₀, fun k ↦ (hcoord k).trans (one_div_le_one_div_of_le hlam₁ hle)⟩

/-- As `lam → ∞`, `l2UnifNorm B (baseApprox - mollifiedApprox)` converges to `0` under Lipschitz
growth on `feasibleInputSet (lambdaExpandedSet lam₀ Υ) B` for some `lam₀ > 0`. -/
theorem tendsto_l2UnifNorm_baseApprox_sub_mollifiedApprox_atTop {n N : ℕ}
    {B : Set (EuclideanSpace ℝ (Fin n))} {Υ : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {σ : ℝ → ℝ} {θ : Fin N → ℝ} {γ : Fin N → EuclideanSpace ℝ (Fin (n + 1))} {SN lam₀ Lσ : ℝ}
    (hB : MeasurableSet B) (hB_bd : Bornology.IsBounded B) (hσ : Measurable σ)
    (hγ : ∀ i : Fin N, γ i ∈ Υ) (hθ : ∑ i : Fin N, |θ i| ≤ SN) (hlam₀ : 0 < lam₀)
    (hLip : IsLipschitzActOn σ (feasibleInputSet (lambdaExpandedSet lam₀ Υ) B) Lσ) :
    Filter.Tendsto (fun lam : ℝ ↦ l2UnifNorm B
      (fun x ↦ baseApprox σ θ γ x - mollifiedApprox (lambdaExpandedSet lam Υ) lam σ θ γ x))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ l2UnifNorm_nonneg B _)
    (g := fun lam : ℝ ↦ (SN * Lσ * Real.sqrt (n + 1 : ℝ) * augInputL2Norm B) / lam) ?_
    (tendsto_const_nhds.div_atTop Filter.tendsto_id)
  filter_upwards [Filter.eventually_ge_atTop lam₀] with lam hlam_ge
  have hLip_lam : IsLipschitzActOn σ (feasibleInputSet (lambdaExpandedSet lam Υ) B) Lσ :=
    hLip.mono_set (feasibleInputSet_mono (lambdaExpandedSet_anti hlam₀ hlam_ge Υ) Subset.rfl)
  exact (l2UnifNorm_baseApprox_sub_mollifiedApprox_le_of_isLipschitzActOn hB hB_bd
    (lt_of_lt_of_le hlam₀ hlam_ge) hσ isLambdaExpansion_lambdaExpandedSet hγ hθ
    hLip_lam).trans_eq (by ring)

/-! ### 4. Counterexample on Unexpanded Feasible Input Sets -/

/-- Genuine-carrier counterexample showing that assuming bounded oscillation and Lipschitz growth
only on the unexpanded feasible input set `feasibleInputSet Υ B` does not suffice to bound the
mollification error over `lambdaExpandedSet 1 Υ`. -/
theorem exists_counterexample_mollifiedApprox_unexpanded_feasibleInputSet :
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1
    let γ₀ : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![1]) 0
    let Υ : Set (EuclideanSpace ℝ (Fin (1 + 1))) := {γ₀}
    let Υlam := lambdaExpandedSet 1 Υ; let θ : Fin 1 → ℝ := ![1]; let γ := fun _ : Fin 1 ↦ γ₀
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ B ∧ Convex ℝ B ∧ IsCompact B ∧ volume B ≠ 0 ∧
      volume B ≠ ⊤ ∧ IsAdmissibleParamSet Υ ∧ IsLambdaExpansion 1 Υ Υlam ∧
      (∀ i : Fin 1, γ i ∈ Υ) ∧ (∑ i : Fin 1, |θ i| ≤ (1 : ℝ)) ∧
      ∃ σ : ℝ → ℝ, Continuous σ ∧ IsNonlinearAct σ ∧
        IsBoundedOscOn σ (feasibleInputSet Υ B) 1 ∧ IsLipschitzActOn σ (feasibleInputSet Υ B) 1 ∧
        1 * 1 < l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam 1 σ θ γ x) ∧
        1 * (1 * Real.sqrt (1 + 1 : ℝ) / 1) * augInputL2Norm B <
          l2UnifNorm B (fun x ↦ baseApprox σ θ γ x - mollifiedApprox Υlam 1 σ θ γ x) := by
  intro B γ₀ Υ Υlam θ γ
  have hB_meas : MeasurableSet B := (isCompact_closedBall _ _).isClosed.measurableSet
  have hB_bd : Bornology.IsBounded B := Metric.isBounded_closedBall
  have hB_pos : 0 < volume B := Metric.measure_closedBall_pos volume _ zero_lt_one
  have hB_top : volume B ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have hΥ_adm : IsAdmissibleParamSet Υ := isAdmissibleParamSet_iff.mpr
    ⟨(Set.finite_singleton γ₀).isBounded, fun φ hφ hzero ↦ by
      rw [Set.mem_singleton_iff] at hφ; subst hφ; rw [paramWeight_paramVec] at hzero
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hzero; norm_num at h1⟩
  have hfeas_le : ∀ u ∈ feasibleInputSet Υ B, u ≤ 1 := by
    intro u hu; rw [mem_feasibleInputSet_iff] at hu; rcases hu with ⟨φ, hφ, x, hx, rfl⟩
    rw [Set.mem_singleton_iff] at hφ; subst hφ; dsimp only [B] at hx
    have hx_norm : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hx0 : |x 0| ≤ 1 :=
      (Real.norm_eq_abs (x 0)).symm.trans_le ((PiLp.norm_apply_le x 0).trans hx_norm)
    rw [inner_paramVec_augInput, add_zero, PiLp.inner_apply, Fin.sum_univ_one]
    simpa using (le_abs_self (x 0)).trans hx0
  let σ₁ : ℝ → ℝ := fun u ↦ Real.relu (u - 1)
  have hσ₁_meas : Measurable σ₁ := measurable_relu.comp (measurable_id.sub measurable_const)
  have hσ₁_lip : IsLipschitzActOn σ₁ (feasibleInputSet Υlam B) 1 :=
    isLipschitzActOn_iff.mpr ⟨zero_lt_one, fun u _ v _ ↦ by
      simpa only [σ₁, one_mul, sub_sub_sub_cancel_right] using
        Real.abs_relu_sub_relu_le (u - 1) (v - 1)⟩
  let q₀ : EuclideanSpace ℝ (Fin (1 + 1)) := paramVec (WithLp.toLp 2 ![7 / 4]) (3 / 4)
  let Q : Set (EuclideanSpace ℝ (Fin (1 + 1))) := mollifiedSupportCube 8 q₀
  have hQ_coord : ∀ φ ∈ Q, (3 / 2 : ℝ) ≤ φ 0 ∧ φ 0 < 2 ∧ (1 / 2 : ℝ) ≤ φ 1 ∧ φ 1 < 1 := by
    intro φ hφ; rw [mem_mollifiedSupportCube_iff] at hφ
    have h0 : φ 0 ∈ Set.Ioo (q₀ 0 - 1 / 8) (q₀ 0 + 1 / 8) := hφ 0
    have h1 : φ 1 ∈ Set.Ioo (q₀ 1 - 1 / 8) (q₀ 1 + 1 / 8) := hφ 1
    rw [show q₀ 0 = 7 / 4 by simpa using paramVec_castSucc (WithLp.toLp 2 ![7 / 4]) (3 / 4) 0,
      Set.mem_Ioo] at h0
    rw [show q₀ 1 = 3 / 4 from paramVec_last (WithLp.toLp 2 ![7 / 4]) (3 / 4), Set.mem_Ioo] at h1
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hQ_cube : Q ⊆ mollifiedSupportCube 1 γ₀ := fun φ hφ ↦ by
    obtain ⟨h0a, h0b, h1a, h1b⟩ := hQ_coord φ hφ
    rw [mem_mollifiedSupportCube_iff]; intro k; fin_cases k
    · change φ 0 ∈ Set.Ioo (γ₀ 0 - 1 / 1) (γ₀ 0 + 1 / 1)
      rw [show γ₀ 0 = 1 by simpa using paramVec_castSucc (WithLp.toLp 2 ![1]) 0 0, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
    · change φ 1 ∈ Set.Ioo (γ₀ 1 - 1 / 1) (γ₀ 1 + 1 / 1)
      rw [show γ₀ 1 = 0 from paramVec_last (WithLp.toLp 2 ![1]) 0, Set.mem_Ioo]
      exact ⟨by linarith, by linarith⟩
  have hQ_Υlam : Q ⊆ Υlam := hQ_cube.trans
    ((isLambdaExpansion_iff.mp isLambdaExpansion_lambdaExpandedSet) γ₀ (Set.mem_singleton γ₀))
  set p₀ : ℝ := ∫ φ in Q, mollifiedDelta 1 (φ - γ₀)
  have hp₀_pos : 0 < p₀ := by
    rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun φ ↦ mollifiedDelta_nonneg zero_lt_one (φ - γ₀))
      (integrableOn_mollifiedDelta_sub zero_lt_one γ₀ Q),
      support_mollifiedDelta_sub zero_lt_one γ₀, Set.inter_eq_right.mpr hQ_cube]
    exact (isOpen_mollifiedSupportCube 8 q₀).measure_pos volume
      ⟨q₀, mem_mollifiedSupportCube_self (by norm_num) q₀⟩
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 4]
  let B₁ : Set (EuclideanSpace ℝ (Fin 1)) := mollifiedSupportCube 4 x₁
  have hB₁_coord : ∀ x ∈ B₁, (1 / 2 : ℝ) < x 0 ∧ x 0 < 1 := fun x hx ↦ by
    have h0 := (mem_mollifiedSupportCube_iff.mp hx) 0
    rw [show x₁ 0 = 3 / 4 from rfl, Set.mem_Ioo] at h0; exact ⟨by linarith, by linarith⟩
  have hB₁_sub : B₁ ⊆ B := fun x hx ↦ by
    obtain ⟨hxa, hxb⟩ := hB₁_coord x hx; dsimp only [B]; rw [Metric.mem_closedBall, dist_zero_right]
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; nlinarith
  have hmoll_lb : ∀ x ∈ B₁, p₀ / 4 ≤ mollifiedApprox Υlam 1 σ₁ θ γ x := fun x hx ↦ by
    have hxB : x ∈ B := hB₁_sub hx; obtain ⟨hxa, _⟩ := hB₁_coord x hx
    rw [mollifiedApprox_eq_sum_setIntegral (Dσ := 1) zero_lt_one hσ₁_meas
      isLambdaExpansion_lambdaExpandedSet θ (fun _ ↦ Set.mem_singleton γ₀) (Or.inr hσ₁_lip) hxB,
      Fin.sum_univ_one, show θ 0 = 1 from rfl, one_mul]
    have hint_Υlam :
        IntegrableOn (fun φ ↦ mollifiedDelta 1 (φ - γ₀) * σ₁ ⟪φ, augInput x⟫_ℝ) Υlam volume :=
      (integrable_mollifiedDelta_sub_mul_act_of_growth (Dσ := 1) zero_lt_one hσ₁_meas
        isLambdaExpansion_lambdaExpandedSet (Set.mem_singleton γ₀) hxB
        (Or.inr hσ₁_lip)).integrableOn
    have hmono_set := MeasureTheory.setIntegral_mono_set hint_Υlam
      (Filter.Eventually.of_forall fun φ ↦
        mul_nonneg (mollifiedDelta_nonneg zero_lt_one (φ - γ₀)) (Real.relu_nonneg _))
      (Filter.Eventually.of_forall hQ_Υlam)
    have hmono_on : ∫ φ in Q, mollifiedDelta 1 (φ - γ₀) * (1 / 4 : ℝ) ≤
        ∫ φ in Q, mollifiedDelta 1 (φ - γ₀) * σ₁ ⟪φ, augInput x⟫_ℝ := by
      refine MeasureTheory.setIntegral_mono_on
        ((integrableOn_mollifiedDelta_sub zero_lt_one γ₀ Q).mul_const (1 / 4))
        (hint_Υlam.mono_set hQ_Υlam) (isOpen_mollifiedSupportCube 8 q₀).measurableSet fun φ hφ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (mollifiedDelta_nonneg zero_lt_one (φ - γ₀))
      obtain ⟨h0a, _, h1a, _⟩ := hQ_coord φ hφ
      have hinner : (5 / 4 : ℝ) ≤ ⟪φ, augInput x⟫_ℝ := by
        rw [inner_augInput_eq, PiLp.inner_apply, Fin.sum_univ_one, paramWeight_apply, paramBias_def]
        change (5 / 4 : ℝ) ≤ x 0 * φ 0 + φ 1; nlinarith
      dsimp only [σ₁]; rw [Real.relu_of_nonneg (by linarith)]; linarith
    have hconst : ∫ φ in Q, mollifiedDelta 1 (φ - γ₀) * (1 / 4 : ℝ) = p₀ / 4 := by
      rw [MeasureTheory.integral_mul_const]; ring
    linarith
  have hc₀_pos : 0 < l2UnifNorm B (mollifiedApprox Υlam 1 σ₁ θ γ) := by
    rw [l2UnifNorm_def, Real.sqrt_pos, MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (memLp_mollifiedApprox_uniformProb (Dσ := 1) hB_meas hB_bd zero_lt_one hσ₁_meas
        isLambdaExpansion_lambdaExpandedSet θ (fun _ ↦ Set.mem_singleton γ₀)
        (Or.inr hσ₁_lip)).integrable_sq]
    have hμB₁_pos : 0 < (uniformProb B) B₁ := by
      rw [uniformProb_def, ProbabilityTheory.cond_apply hB_meas, Set.inter_eq_right.mpr hB₁_sub]
      exact ENNReal.mul_pos (ENNReal.inv_pos.mpr hB_top).ne'
        ((isOpen_mollifiedSupportCube 4 x₁).measure_pos volume
          ⟨x₁, mem_mollifiedSupportCube_self (by norm_num) x₁⟩).ne'
    exact hμB₁_pos.trans_le (MeasureTheory.measure_mono fun x hx ↦
      (sq_pos_of_pos (lt_of_lt_of_le (by positivity) (hmoll_lb x hx))).ne')
  set c₀ : ℝ := l2UnifNorm B (mollifiedApprox Υlam 1 σ₁ θ γ)
  set K : ℝ := max (1 * 1) (1 * (1 * Real.sqrt (1 + 1 : ℝ) / 1) * augInputL2Norm B) + 1
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 * 1)
    ((le_max_left (1 * 1) _).trans (le_add_of_nonneg_right zero_le_one))
  set M : ℝ := K / c₀
  have hM_pos : 0 < M := div_pos hK_pos hc₀_pos
  refine ⟨Metric.mem_closedBall_self zero_le_one, convex_closedBall _ _, isCompact_closedBall _ _,
    hB_pos.ne', hB_top, hΥ_adm, isLambdaExpansion_lambdaExpandedSet,
    fun _ ↦ Set.mem_singleton γ₀, by simp [θ], fun u ↦ M * σ₁ u, ?_⟩
  have hσ_zero : ∀ u ∈ feasibleInputSet Υ B, M * σ₁ u = 0 := fun u hu ↦ by
    simp [σ₁, Real.relu_of_nonpos (by linarith [hfeas_le u hu] : u - 1 ≤ 0)]
  have hnorm_eq : l2UnifNorm B (fun x ↦ baseApprox (fun u ↦ M * σ₁ u) θ γ x -
      mollifiedApprox Υlam 1 (fun u ↦ M * σ₁ u) θ γ x) = K := by
    have heq_on : Set.EqOn (fun x ↦ baseApprox (fun u ↦ M * σ₁ u) θ γ x -
        mollifiedApprox Υlam 1 (fun u ↦ M * σ₁ u) θ γ x)
        (fun x ↦ (-M) * mollifiedApprox Υlam 1 σ₁ θ γ x) B := fun x hx ↦ by
      dsimp only; rw [baseApprox_apply, Fin.sum_univ_one,
        hσ_zero _ (inner_augInput_mem_feasibleInputSet (Set.mem_singleton γ₀) hx), mul_zero,
        zero_sub, mollifiedApprox_apply, mollifiedApprox_apply, ← MeasureTheory.integral_const_mul,
        ← MeasureTheory.integral_neg]
      exact MeasureTheory.integral_congr_ae
        (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring)
    rw [l2UnifNorm_congr_on hB_meas heq_on, l2UnifNorm_const_mul, abs_neg, abs_of_pos hM_pos]
    exact div_mul_cancel₀ K hc₀_pos.ne'
  refine ⟨by fun_prop, ?_, isBoundedOscOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_zero u hu, hσ_zero v hv]; norm_num⟩,
    isLipschitzActOn_iff.mpr ⟨zero_lt_one, fun u hu v hv ↦ by
      rw [hσ_zero u hu, hσ_zero v hv, sub_self, abs_zero, one_mul]; exact abs_nonneg _⟩,
    hnorm_eq.symm ▸ lt_of_le_of_lt (le_max_left _ _) (lt_add_one _),
    hnorm_eq.symm ▸ lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)⟩
  rw [isNonlinearAct_iff]; rintro ⟨m, d, h⟩
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [σ₁] at h0 h1 h2; rw [Real.relu_of_nonpos (by norm_num)] at h0 h1
  rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.relu_of_nonneg zero_le_one] at h2; linarith

end Papers.arxiv_2303_16251

end

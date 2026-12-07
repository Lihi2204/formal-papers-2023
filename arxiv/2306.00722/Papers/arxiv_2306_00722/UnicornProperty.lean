module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sjors Heefer, Christian Pfeifer, Antonio
   Reggio, Andrea Fuster, "A Cosmological Unicorn Solution to Finsler Gravity", arXiv:2306.00722
   (v2), https://arxiv.org/abs/2306.00722v2, DOI: https://doi.org/10.1103/PhysRevD.108.064051.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00722.FundamentalTensor

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2306_00722.Cosmology

/-!
# Unicorn Property of Elgendi and Modified Unicorn Spacetime Metrics

Third velocity derivatives of the geodesic spray, vanishing of the Landsberg curvature tensor,
non-Berwaldness when $f'(x^0) \neq 0$, and the unicorn property for both the modified unicorn
metrics and Elgendi's original $(\alpha, \beta)$-unicorn metrics from Heefer, Pfeifer, Reggio,
and Fuster, *A Cosmological Unicorn Solution to Finsler Gravity* (`arXiv:2306.00722v2`), Sec. 4.1
(Eq. (16)) and Sec. 4.3 (Eqs. (27)--(30)), proved under standard Lean axioms.

## Source correspondence

- `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`):
  - Sec. 4.1, Eqs. (14)--(17) (lines 278--303): `elgendiSmoothDomain`,
    `geodesicSpray_elgendiAlphaBetaMetric_zero`, `geodesicSpray_elgendiAlphaBetaMetric_succ`,
    `isLandsbergAt_elgendiAlphaBetaMetric`, `isUnicornAt_elgendiAlphaBetaMetric`,
    `isLandsbergAt_elgendiUnicornMetric`, `isUnicornAt_elgendiUnicornMetric`.
  - Sec. 4.3, Eqs. (27)--(30) (lines 428--442): `spatialAbsSqrt`, `firstVelDerivSqrtAbs`,
    `secondVelDerivSqrtAbs`, `thirdVelDerivSqrtAbs`, `unicornSymmDeltaHessian`,
    `sprayThirdVelDeriv_modifiedUnicornMetric_succ`, `euler_contraction_eq28_eq29`,
    `euler_contraction_eq29_eq_zero`, `landsbergCurvature_modifiedUnicornMetric_eq_zero`,
    `isLandsbergAt_modifiedUnicornMetric`, `isUnicornAt_modifiedUnicornMetric_iff`,
    `isUnicornAt_vacuumUnicornMetric`.

## Formalization Notes

- In `Revision4__journal_proofs_corrections_.tex` (`arXiv:2306.00722v2`), Sec. 4.3, Eq. (27)
  (line 431), $\bar\partial_\mu\bar\partial_\nu\bar\partial_\sigma G^i$ omits the overall
  $y$-locally constant prefactor
  $2\,\mathrm{sgn}(y^0)\,\mathrm{sgn}(\phi(\hat{y}))\,\frac{f'(x^0)}{f(x^0)}$ inherited from
  Eqs. (25)--(26). `sprayThirdVelDeriv_eq27_prefactor_counterexample` exhibits a concrete
  cosmological vacuum configuration ($\phi = \mathrm{cosmologicalSpatialForm}$, $f = \exp$,
  $x = 0$, $y = (2, 1, 1, 0)$) where Eq. (27) without this prefactor differs from
  $\bar\partial_1^3 G^2$ by a factor of $-2$. `sprayThirdVelDeriv_modifiedUnicornMetric_succ`
  restores the exact prefactor; Landsberg vanishing $S_{\mu\nu\sigma} = 0$ is unaffected.
-/

public section

open Filter Set Matrix
open scoped Topology ContDiff

namespace Papers.arxiv_2306_00722

/-! ### 1. Higher Velocity Derivatives of `√|ϕ(ŷ)|` and Homogeneity Contractions -/

section SpatialSqrtDerivatives

private lemma hasFDerivAt_congr_fun_deriv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f₁ f₂ : E → F} {L₁ L₂ : E →L[ℝ] F} {x : E}
    (h : HasFDerivAt f₁ L₁ x) (hf : ∀ z, f₂ z = f₁ z) (hL : ∀ v, L₂ v = L₁ v) :
    HasFDerivAt f₂ L₂ x := by
  rwa [show f₂ = f₁ from funext hf, show L₂ = L₁ from ContinuousLinearMap.ext hL]

private lemma sign_eq_one_or_neg_one {r : ℝ} (hr : r ≠ 0) :
    Real.sign r = 1 ∨ Real.sign r = -1 :=
  (lt_or_gt_of_ne hr).elim (fun h ↦ Or.inr (Real.sign_of_neg h))
    (fun h ↦ Or.inl (Real.sign_of_pos h))

private lemma sign_sq_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ^ 2 = 1 := by
  rcases sign_eq_one_or_neg_one hr with h | h <;> rw [h] <;> norm_num

private lemma sign_ne_zero_of_ne_zero {r : ℝ} (hr : r ≠ 0) : Real.sign r ≠ 0 := by
  rcases sign_eq_one_or_neg_one hr with h | h <;> rw [h] <;> norm_num

private lemma sign_mul_abs_eq (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    [rw [Real.sign_of_neg h, abs_of_neg h]; simp; rw [Real.sign_of_pos h, abs_of_pos h]] <;> ring

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with h | rfl | h <;>
    [rw [Real.sign_of_neg h, abs_of_neg h]; simp; rw [Real.sign_of_pos h, abs_of_pos h]] <;> ring

private lemma single_succ_succ (i j : Fin 3) :
    (EuclideanSpace.single i.succ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) j.succ =
      if j = i then 1 else 0 := by simp [Fin.succ_inj]

private lemma isOpen_quad_ne_zero (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    IsOpen {w : EuclideanSpace ℝ (Fin 4) | ϕ (spatialVec w) ≠ 0} :=
  isOpen_compl_singleton.preimage ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec)

private lemma eventually_sign_eq {f : EuclideanSpace ℝ (Fin 4) → ℝ} (hc : Continuous f)
    {y : EuclideanSpace ℝ (Fin 4)} (hy : f y ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (f w) = Real.sign (f y) := by
  rcases lt_or_gt_of_ne hy with h | h
  · filter_upwards [(isOpen_gt' (0 : ℝ)).preimage hc |>.mem_nhds h] with w hw
    rw [Real.sign_of_neg hw, Real.sign_of_neg h]
  · filter_upwards [(isOpen_lt' (0 : ℝ)).preimage hc |>.mem_nhds h] with w hw
    rw [Real.sign_of_pos hw, Real.sign_of_pos h]

private lemma eventually_sign_quad_eq {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (ϕ (spatialVec w)) = Real.sign (ϕ (spatialVec y)) :=
  eventually_sign_eq ((continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec) hϕy

private lemma eventually_sign_coord0_eq {y : EuclideanSpace ℝ (Fin 4)} (hy0 : y 0 ≠ 0) :
    ∀ᶠ w in 𝓝 y, Real.sign (w 0) = Real.sign (y 0) :=
  eventually_sign_eq (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous hy0

/-- Spatial norm-like radical `√|ϕ(ŷ)|`. -/
noncomputable def spatialAbsSqrt (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : ℝ := Real.sqrt |ϕ (spatialVec y)|

/-- Definitional formula for `spatialAbsSqrt`. -/
theorem spatialAbsSqrt_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (y : EuclideanSpace ℝ (Fin 4)) :
    spatialAbsSqrt ϕ y = Real.sqrt |ϕ (spatialVec y)| := by rfl

/-- First velocity partial derivative `∂̄_μ √|ϕ(ŷ)|`. -/
noncomputable def firstVelDerivSqrtAbs (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) : ℝ :=
  fderiv ℝ (spatialAbsSqrt ϕ) y (EuclideanSpace.single μ 1)

/-- Definitional formula for `firstVelDerivSqrtAbs`. -/
theorem firstVelDerivSqrtAbs_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ : Fin 4) :
    firstVelDerivSqrtAbs ϕ y μ =
      fderiv ℝ (spatialAbsSqrt ϕ) y (EuclideanSpace.single μ 1) := by rfl

/-- Second velocity partial derivative `∂̄_μ ∂̄_ν √|ϕ(ŷ)|`. -/
noncomputable def secondVelDerivSqrtAbs (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) : ℝ :=
  fderiv ℝ (fun w ↦ firstVelDerivSqrtAbs ϕ w ν) y (EuclideanSpace.single μ 1)

/-- Definitional formula for `secondVelDerivSqrtAbs`. -/
theorem secondVelDerivSqrtAbs_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν : Fin 4) :
    secondVelDerivSqrtAbs ϕ y μ ν =
      fderiv ℝ (fun w ↦ firstVelDerivSqrtAbs ϕ w ν) y (EuclideanSpace.single μ 1) := by rfl

/-- Third velocity partial derivative `∂̄_μ ∂̄_ν ∂̄_σ √|ϕ(ŷ)|`. -/
noncomputable def thirdVelDerivSqrtAbs (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν σ : Fin 4) : ℝ :=
  fderiv ℝ (fun w ↦ secondVelDerivSqrtAbs ϕ w ν σ) y (EuclideanSpace.single μ 1)

/-- Definitional formula for `thirdVelDerivSqrtAbs`. -/
theorem thirdVelDerivSqrtAbs_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (μ ν σ : Fin 4) :
    thirdVelDerivSqrtAbs ϕ y μ ν σ =
      fderiv ℝ (fun w ↦ secondVelDerivSqrtAbs ϕ w ν σ) y (EuclideanSpace.single μ 1) := by rfl

/-- Symmetrized Kronecker--Hessian term
`3 δ^{i+1}_{(μ} ∂̄_ν ∂̄_{σ)} √|ϕ(ŷ)|` appearing in Eqs. (27)--(28). -/
noncomputable def unicornSymmDeltaHessian (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) (μ ν σ : Fin 4) : ℝ :=
  (if i.succ = μ then 1 else 0) * secondVelDerivSqrtAbs ϕ y ν σ +
    (if i.succ = ν then 1 else 0) * secondVelDerivSqrtAbs ϕ y μ σ +
    (if i.succ = σ then 1 else 0) * secondVelDerivSqrtAbs ϕ y μ ν

/-- Definitional formula for `unicornSymmDeltaHessian`. -/
theorem unicornSymmDeltaHessian_def (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) (i : Fin 3) (μ ν σ : Fin 4) :
    unicornSymmDeltaHessian ϕ y i μ ν σ =
      (if i.succ = μ then 1 else 0) * secondVelDerivSqrtAbs ϕ y ν σ +
        (if i.succ = ν then 1 else 0) * secondVelDerivSqrtAbs ϕ y μ σ +
        (if i.succ = σ then 1 else 0) * secondVelDerivSqrtAbs ϕ y μ ν := by rfl

private lemma hasFDerivAt_spatialAbsSqrt {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    HasFDerivAt (spatialAbsSqrt ϕ)
      (Real.sign (ϕ (spatialVec y)) •
        ∑ j : Fin 3, unicornSpatialGrad ϕ y j • EuclideanSpace.proj (𝕜 := ℝ) j.succ) y := by
  have heq : spatialAbsSqrt ϕ =ᶠ[𝓝 y]
      fun w ↦ Real.sign (ϕ (spatialVec y)) * unicornSignedRoot ϕ w := by
    filter_upwards [eventually_sign_quad_eq hϕy] with w hw
    rw [spatialAbsSqrt_def, ← sign_mul_unicornSignedRoot ϕ w, hw]
  exact heq.hasFDerivAt_iff.mpr
    ((hasFDerivAt_unicornSignedRoot hϕy).const_smul (Real.sign (ϕ (spatialVec y))))

/-- Time-velocity derivative `∂̄_0 √|ϕ(ŷ)| = 0` when `ϕ(ŷ) ≠ 0`. -/
theorem firstVelDerivSqrtAbs_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    firstVelDerivSqrtAbs ϕ y 0 = 0 := by
  rw [firstVelDerivSqrtAbs_def, (hasFDerivAt_spatialAbsSqrt hϕy).fderiv]; simp

/-- Spatial-velocity derivative `∂̄_{j+1} √|ϕ(ŷ)| = sgn(ϕ(ŷ)) u_j(y)` when `ϕ(ŷ) ≠ 0`. -/
theorem firstVelDerivSqrtAbs_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (j : Fin 3) :
    firstVelDerivSqrtAbs ϕ y j.succ =
      Real.sign (ϕ (spatialVec y)) * unicornSpatialGrad ϕ y j := by
  rw [firstVelDerivSqrtAbs_def, (hasFDerivAt_spatialAbsSqrt hϕy).fderiv]
  simp [Finset.sum_ite_eq']

private lemma hasFDerivAt_firstVelDerivSqrtAbs_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    HasFDerivAt (fun w ↦ firstVelDerivSqrtAbs ϕ w 0)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
    (Filter.Eventually.mono ((isOpen_quad_ne_zero ϕ).mem_nhds hϕy) fun _ hw ↦
      firstVelDerivSqrtAbs_zero hw)

private lemma hasFDerivAt_firstVelDerivSqrtAbs_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (l : Fin 3) :
    HasFDerivAt (fun w ↦ firstVelDerivSqrtAbs ϕ w l.succ)
      ((spatialAbsSqrt ϕ y)⁻¹ •
        ∑ k : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
          unicornSpatialGrad ϕ y k * unicornSpatialGrad ϕ y l) •
          EuclideanSpace.proj (𝕜 := ℝ) k.succ) y := by
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have heq : (fun w ↦ firstVelDerivSqrtAbs ϕ w l.succ) =ᶠ[𝓝 y]
      fun w ↦ Real.sign (ϕ (spatialVec y)) * unicornSpatialGrad ϕ w l := by
    filter_upwards [(isOpen_quad_ne_zero ϕ).mem_nhds hϕy, eventually_sign_quad_eq hϕy]
      with w hw hsign; rw [firstVelDerivSqrtAbs_succ hw, hsign]
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv
    ((hasFDerivAt_unicornSpatialGrad hϕy l).const_smul (Real.sign (ϕ (spatialVec y))))
    (fun _ ↦ rfl) fun v ↦ ?_
  have hsymm : ∀ k : Fin 3, spatialQuadMatrix ϕ l k = spatialQuadMatrix ϕ k l :=
    fun k ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) k l
  rw [spatialAbsSqrt_def, ← sign_mul_unicornSignedRoot]
  simp only [FunLike.coe_smul, Pi.smul_apply, hsymm, inv_eq_one_div, smul_eq_mul,
    Fin.sum_univ_three]
  rcases sign_eq_one_or_neg_one hϕy with hε | hε <;> rw [hε] <;> field_simp [hs_ne]

/-- `∂̄_μ ∂̄_ν √|ϕ(ŷ)| = 0` whenever `μ = 0` or `ν = 0`. -/
theorem secondVelDerivSqrtAbs_of_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) {μ ν : Fin 4}
    (h0 : μ = 0 ∨ ν = 0) : secondVelDerivSqrtAbs ϕ y μ ν = 0 := by
  rw [secondVelDerivSqrtAbs_def]
  rcases h0 with rfl | rfl
  · refine Fin.cases ?_ (fun l ↦ ?_) ν
    · rw [(hasFDerivAt_firstVelDerivSqrtAbs_zero hϕy).fderiv]; simp
    · rw [(hasFDerivAt_firstVelDerivSqrtAbs_succ hϕy l).fderiv]; simp
  · rw [(hasFDerivAt_firstVelDerivSqrtAbs_zero hϕy).fderiv]; simp

/-- Spatial Hessian `∂̄_{k+1} ∂̄_{l+1} √|ϕ(ŷ)| = (sgn(ϕ(ŷ)) ϕ_{kl} - u_k u_l) / √|ϕ(ŷ)|`. -/
theorem secondVelDerivSqrtAbs_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (k l : Fin 3) :
    secondVelDerivSqrtAbs ϕ y k.succ l.succ =
      (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
        unicornSpatialGrad ϕ y k * unicornSpatialGrad ϕ y l) / spatialAbsSqrt ϕ y := by
  rw [secondVelDerivSqrtAbs_def, (hasFDerivAt_firstVelDerivSqrtAbs_succ hϕy l).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    single_succ_succ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]; ring

/-- Symmetry `∂̄_μ ∂̄_ν √|ϕ(ŷ)| = ∂̄_ν ∂̄_μ √|ϕ(ŷ)|` for `ϕ(ŷ) ≠ 0`. -/
theorem secondVelDerivSqrtAbs_symm {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (μ ν : Fin 4) :
    secondVelDerivSqrtAbs ϕ y μ ν = secondVelDerivSqrtAbs ϕ y ν μ := by
  refine Fin.cases ?_ (fun k ↦ ?_) μ <;> refine Fin.cases ?_ (fun l ↦ ?_) ν
  · rfl
  · simp [secondVelDerivSqrtAbs_of_zero hϕy]
  · simp [secondVelDerivSqrtAbs_of_zero hϕy]
  · rw [secondVelDerivSqrtAbs_succ hϕy k l, secondVelDerivSqrtAbs_succ hϕy l k,
      Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) l k]; ring

private lemma hasFDerivAt_secondVelDerivSqrtAbs_of_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) {ν σ : Fin 4}
    (h0 : ν = 0 ∨ σ = 0) :
    HasFDerivAt (fun w ↦ secondVelDerivSqrtAbs ϕ w ν σ)
      (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y :=
  (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) y).congr_of_eventuallyEq
    (Filter.Eventually.mono ((isOpen_quad_ne_zero ϕ).mem_nhds hϕy) fun _ hw ↦
      secondVelDerivSqrtAbs_of_zero hw h0)

private lemma hasFDerivAt_secondVelDerivSqrtAbs_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (k l : Fin 3) :
    HasFDerivAt (fun w ↦ secondVelDerivSqrtAbs ϕ w k.succ l.succ)
      ((-Real.sign (ϕ (spatialVec y)) / |ϕ (spatialVec y)|) •
        ∑ j : Fin 3,
          (unicornSpatialGrad ϕ y j * (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
              unicornSpatialGrad ϕ y k * unicornSpatialGrad ϕ y l) +
            unicornSpatialGrad ϕ y k * (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ l j -
              unicornSpatialGrad ϕ y l * unicornSpatialGrad ϕ y j) +
            unicornSpatialGrad ϕ y l * (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j k -
              unicornSpatialGrad ϕ y j * unicornSpatialGrad ϕ y k)) •
          EuclideanSpace.proj (𝕜 := ℝ) j.succ) y := by
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have heq : (fun w ↦ secondVelDerivSqrtAbs ϕ w k.succ l.succ) =ᶠ[𝓝 y]
      fun w ↦ Real.sign (ϕ (spatialVec y)) * ((unicornSignedRoot ϕ w)⁻¹ *
        (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
          unicornSpatialGrad ϕ w k * unicornSpatialGrad ϕ w l)) := by
    filter_upwards [(isOpen_quad_ne_zero ϕ).mem_nhds hϕy, eventually_sign_quad_eq hϕy]
      with w hw hsign
    have hs_w := unicornSignedRoot_ne_zero hw
    rw [secondVelDerivSqrtAbs_succ hw k l, hsign, spatialAbsSqrt_def,
      ← sign_mul_unicornSignedRoot ϕ w, hsign, inv_eq_one_div]
    rcases sign_eq_one_or_neg_one hϕy with hε | hε <;> rw [hε] <;> field_simp [hs_w]
  have hd_inv := (hasDerivAt_inv hs_ne).comp_hasFDerivAt y (hasFDerivAt_unicornSignedRoot hϕy)
  have hd_h := (hasFDerivAt_const (𝕜 := ℝ)
      (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l) y).sub
    ((hasFDerivAt_unicornSpatialGrad hϕy k).mul (hasFDerivAt_unicornSpatialGrad hϕy l))
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv ((hd_inv.mul hd_h).const_smul (Real.sign (ϕ (spatialVec y))))
    (fun _ ↦ rfl) fun v ↦ ?_
  have hsymm : ∀ j : Fin 3, spatialQuadMatrix ϕ k j = spatialQuadMatrix ϕ j k :=
    fun j ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) j k
  rw [← unicornSignedRoot_sq ϕ y]
  simp only [Function.comp_apply, Pi.sub_apply, Pi.mul_apply, add_apply, sub_apply, zero_apply,
    FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply, hsymm, inv_eq_one_div, smul_eq_mul,
    Fin.sum_univ_three]
  field_simp [hs_ne]; ring

/-- `∂̄_μ ∂̄_ν ∂̄_σ √|ϕ(ŷ)| = 0` whenever `0` appears among `μ, ν, σ`. -/
theorem thirdVelDerivSqrtAbs_of_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) {μ ν σ : Fin 4}
    (h0 : μ = 0 ∨ ν = 0 ∨ σ = 0) : thirdVelDerivSqrtAbs ϕ y μ ν σ = 0 := by
  rw [thirdVelDerivSqrtAbs_def]
  rcases h0 with rfl | hνσ
  · refine Fin.cases ?_ (fun k ↦ ?_) ν
    · rw [(hasFDerivAt_secondVelDerivSqrtAbs_of_zero hϕy (Or.inl rfl)).fderiv]; simp
    · refine Fin.cases ?_ (fun l ↦ ?_) σ
      · rw [(hasFDerivAt_secondVelDerivSqrtAbs_of_zero hϕy (Or.inr rfl)).fderiv]; simp
      · rw [(hasFDerivAt_secondVelDerivSqrtAbs_succ hϕy k l).fderiv]; simp
  · rw [(hasFDerivAt_secondVelDerivSqrtAbs_of_zero hϕy hνσ).fderiv]; simp

/-- Spatial third velocity derivative of `√|ϕ(ŷ)|`:
`∂̄_{j+1} ∂̄_{k+1} ∂̄_{l+1} √|ϕ(ŷ)|` equals
`-(sgn(ϕ(ŷ)) / |ϕ(ŷ)|) (u_j h_{kl} + u_k h_{lj} + u_l h_{jk})`. -/
theorem thirdVelDerivSqrtAbs_succ {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (j k l : Fin 3) :
    thirdVelDerivSqrtAbs ϕ y j.succ k.succ l.succ =
      (-Real.sign (ϕ (spatialVec y)) / |ϕ (spatialVec y)|) *
        (unicornSpatialGrad ϕ y j *
            (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
              unicornSpatialGrad ϕ y k * unicornSpatialGrad ϕ y l) +
          unicornSpatialGrad ϕ y k *
            (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ l j -
              unicornSpatialGrad ϕ y l * unicornSpatialGrad ϕ y j) +
          unicornSpatialGrad ϕ y l *
            (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ j k -
              unicornSpatialGrad ϕ y j * unicornSpatialGrad ϕ y k)) := by
  rw [thirdVelDerivSqrtAbs_def, (hasFDerivAt_secondVelDerivSqrtAbs_succ hϕy k l).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply,
    single_succ_succ, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- `unicornSymmDeltaHessian ϕ y i μ ν σ = 0` whenever `0` appears among `μ, ν, σ`. -/
theorem unicornSymmDeltaHessian_of_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (i : Fin 3) {μ ν σ : Fin 4}
    (h0 : μ = 0 ∨ ν = 0 ∨ σ = 0) : unicornSymmDeltaHessian ϕ y i μ ν σ = 0 := by
  rw [unicornSymmDeltaHessian_def]
  rcases h0 with rfl | rfl | rfl <;>
    simp [Fin.succ_ne_zero, secondVelDerivSqrtAbs_of_zero hϕy]

/-- Euler `1`-homogeneity identity `∑ i, (∂̄_{i+1} √|ϕ(ŷ)|) y^{i+1} = √|ϕ(ŷ)|`. -/
theorem sum_firstVelDerivSqrtAbs_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ * y i.succ = spatialAbsSqrt ϕ y := by
  have h1 := sum_unicornSpatialGrad_mul_spatial hϕy
  simp_rw [firstVelDerivSqrtAbs_succ hϕy, Fin.sum_univ_three] at h1 ⊢
  rw [spatialAbsSqrt_def, ← sign_mul_unicornSignedRoot]
  linear_combination Real.sign (ϕ (spatialVec y)) * h1

private lemma sum_firstVelDerivSqrtAbs_mul_kronecker {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (α : Fin 4) :
    ∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ * (if i.succ = α then 1 else 0) =
      firstVelDerivSqrtAbs ϕ y α :=
  Fin.cases (by simp [Fin.succ_ne_zero, firstVelDerivSqrtAbs_zero hϕy])
    (fun _ ↦ by simp [Fin.succ_inj]) α

/-- **Eq. (28) to Eq. (29)** (Sec. 4.3, lines 435--437): contracting
`(∂̄_μ ∂̄_ν ∂̄_σ √|ϕ|) y^{i+1} + 3 δ^{i+1}_{(μ} ∂̄_ν ∂̄_{σ)} √|ϕ|` against `∂̄_{i+1} √|ϕ|`. -/
theorem euler_contraction_eq28_eq29 {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (μ ν σ : Fin 4) :
    (∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ *
        (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ)) =
      spatialAbsSqrt ϕ y * thirdVelDerivSqrtAbs ϕ y μ ν σ +
        (firstVelDerivSqrtAbs ϕ y μ * secondVelDerivSqrtAbs ϕ y ν σ +
          firstVelDerivSqrtAbs ϕ y ν * secondVelDerivSqrtAbs ϕ y μ σ +
          firstVelDerivSqrtAbs ϕ y σ * secondVelDerivSqrtAbs ϕ y μ ν) := by
  have heul := sum_firstVelDerivSqrtAbs_mul_spatial hϕy
  have hkμ := sum_firstVelDerivSqrtAbs_mul_kronecker hϕy μ
  have hkν := sum_firstVelDerivSqrtAbs_mul_kronecker hϕy ν
  have hkσ := sum_firstVelDerivSqrtAbs_mul_kronecker hϕy σ
  simp only [unicornSymmDeltaHessian_def, Fin.sum_univ_three] at heul hkμ hkν hkσ ⊢
  linear_combination thirdVelDerivSqrtAbs ϕ y μ ν σ * heul +
    secondVelDerivSqrtAbs ϕ y ν σ * hkμ + secondVelDerivSqrtAbs ϕ y μ σ * hkν +
    secondVelDerivSqrtAbs ϕ y μ ν * hkσ

/-- **Eq. (29) to Eq. (30)** (Sec. 4.3, lines 437--440):
`√|ϕ| ∂̄_μ ∂̄_ν ∂̄_σ √|ϕ| + 3 ∂̄_{(μ} √|ϕ| ∂̄_ν ∂̄_{σ)} √|ϕ| = 0`. -/
theorem euler_contraction_eq29_eq_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (μ ν σ : Fin 4) :
    spatialAbsSqrt ϕ y * thirdVelDerivSqrtAbs ϕ y μ ν σ +
      (firstVelDerivSqrtAbs ϕ y μ * secondVelDerivSqrtAbs ϕ y ν σ +
        firstVelDerivSqrtAbs ϕ y ν * secondVelDerivSqrtAbs ϕ y μ σ +
        firstVelDerivSqrtAbs ϕ y σ * secondVelDerivSqrtAbs ϕ y μ ν) = 0 := by
  refine Fin.cases ?_ (fun j ↦ ?_) μ
  · simp [thirdVelDerivSqrtAbs_of_zero hϕy (Or.inl rfl), firstVelDerivSqrtAbs_zero hϕy,
      secondVelDerivSqrtAbs_of_zero hϕy (Or.inl rfl)]
  · refine Fin.cases ?_ (fun k ↦ ?_) ν
    · simp [thirdVelDerivSqrtAbs_of_zero hϕy (Or.inr (Or.inl rfl)), firstVelDerivSqrtAbs_zero hϕy,
        secondVelDerivSqrtAbs_of_zero hϕy (Or.inl rfl),
        secondVelDerivSqrtAbs_of_zero hϕy (Or.inr rfl)]
    · refine Fin.cases ?_ (fun l ↦ ?_) σ
      · simp [thirdVelDerivSqrtAbs_of_zero hϕy (Or.inr (Or.inr rfl)),
          firstVelDerivSqrtAbs_zero hϕy, secondVelDerivSqrtAbs_of_zero hϕy (Or.inr rfl)]
      · have hsqrt_ne : spatialAbsSqrt ϕ y ≠ 0 := by
          rw [spatialAbsSqrt_def]; exact (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
        have hsq : |ϕ (spatialVec y)| = spatialAbsSqrt ϕ y ^ 2 := by
          rw [spatialAbsSqrt_def, Real.sq_sqrt (abs_nonneg _)]
        have hsymm : spatialQuadMatrix ϕ j l = spatialQuadMatrix ϕ l j :=
          Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) l j
        rw [thirdVelDerivSqrtAbs_succ hϕy j k l, firstVelDerivSqrtAbs_succ hϕy j,
          firstVelDerivSqrtAbs_succ hϕy k, firstVelDerivSqrtAbs_succ hϕy l,
          secondVelDerivSqrtAbs_succ hϕy k l, secondVelDerivSqrtAbs_succ hϕy j l,
          secondVelDerivSqrtAbs_succ hϕy j k, hsymm, hsq]
        field_simp [hsqrt_ne]; ring

/-- **Combined Eqs. (28)--(30)** (Sec. 4.3, lines 435--440):
`∑ i, (∂̄_{i+1} √|ϕ|) ((∂̄_μ ∂̄_ν ∂̄_σ √|ϕ|) y^{i+1} + 3 δ^{i+1}_{(μ} ∂̄_ν ∂̄_{σ)} √|ϕ|) = 0`. -/
theorem sum_firstVelDerivSqrtAbs_mul_third_deriv_term_eq_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (μ ν σ : Fin 4) :
    (∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ *
      (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ)) = 0 := by
  rw [euler_contraction_eq28_eq29 hϕy, euler_contraction_eq29_eq_zero hϕy]

private lemma sum_h_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (a : Fin 3) :
    ∑ i : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ a i -
      unicornSpatialGrad ϕ y a * unicornSpatialGrad ϕ y i) * y i.succ = 0 := by
  have hsqrt_ne : Real.sqrt |ϕ (spatialVec y)| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr hϕy)).ne'
  have h1 : ∑ i : Fin 3, spatialQuadMatrix ϕ a i * y i.succ =
      Real.sqrt |ϕ (spatialVec y)| * unicornSpatialGrad ϕ y a := by
    rw [unicornSpatialGrad_def, mul_div_cancel₀ _ hsqrt_ne]
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy
  simp only [Fin.sum_univ_three] at h1 hC1 ⊢; rw [unicornSignedRoot_def] at hC1
  linear_combination Real.sign (ϕ (spatialVec y)) * h1 - unicornSpatialGrad ϕ y a * hC1

/-- Spatial trace identity over `i : Fin 3`:
`∑ i, ((∂̄_{i+1} ∂̄_{k+1} ∂̄_{l+1} √|ϕ|) y^{i+1} + 3 δ^{i+1}_{(i+1} ∂̄_{k+1} ∂̄_{l+1)} √|ϕ|) =
4 ∂̄_{k+1} ∂̄_{l+1} √|ϕ|`. -/
theorem sum_trace_third_deriv_term_eq_four_mul {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (k l : Fin 3) :
    (∑ i : Fin 3, (thirdVelDerivSqrtAbs ϕ y i.succ k.succ l.succ * y i.succ +
        unicornSymmDeltaHessian ϕ y i i.succ k.succ l.succ)) =
      4 * secondVelDerivSqrtAbs ϕ y k.succ l.succ := by
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy; have hhl := sum_h_mul_spatial hϕy l
  have hhk : ∑ i : Fin 3, (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ i k -
      unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y k) * y i.succ = 0 := by
    rw [← sum_h_mul_spatial hϕy k]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) k i]; ring
  let c := -Real.sign (ϕ (spatialVec y)) / |ϕ (spatialVec y)|
  let hkl := Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l -
    unicornSpatialGrad ϕ y k * unicornSpatialGrad ϕ y l
  have heuler : ∑ i : Fin 3, thirdVelDerivSqrtAbs ϕ y i.succ k.succ l.succ * y i.succ =
      -secondVelDerivSqrtAbs ϕ y k.succ l.succ := by
    rw [show ∑ i : Fin 3, thirdVelDerivSqrtAbs ϕ y i.succ k.succ l.succ * y i.succ =
        c * hkl * unicornSignedRoot ϕ y from by
      simp_rw [thirdVelDerivSqrtAbs_succ hϕy _ k l, Fin.sum_univ_three] at hC1 hhl hhk ⊢
      linear_combination (c * hkl) * hC1 + (c * unicornSpatialGrad ϕ y k) * hhl +
        (c * unicornSpatialGrad ϕ y l) * hhk]
    rw [secondVelDerivSqrtAbs_succ hϕy k l, spatialAbsSqrt_def, ← sign_mul_unicornSignedRoot ϕ y]
    dsimp only [c, hkl]; rw [← unicornSignedRoot_sq ϕ y]
    rcases sign_eq_one_or_neg_one hϕy with hε | hε <;> rw [hε] <;> field_simp [hs_ne]
  have hdelta : ∑ i : Fin 3, unicornSymmDeltaHessian ϕ y i i.succ k.succ l.succ =
      5 * secondVelDerivSqrtAbs ϕ y k.succ l.succ := by
    simp only [unicornSymmDeltaHessian_def, Fin.succ_inj, ite_true, one_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
      ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ]
    rw [secondVelDerivSqrtAbs_symm hϕy l.succ k.succ]; ring
  rw [Finset.sum_add_distrib, heuler, hdelta]; ring

/-- Contracting `∂̄_{k+1} ∂̄_{l+1} √|ϕ(ŷ)|` against `sgn(ϕ(ŷ)) (spatialQuadMatrix ϕ)⁻¹_{kl}`
yields `(3 - 1) / √|ϕ(ŷ)| = 2 / √|ϕ(ŷ)|`. -/
theorem sum_sign_inv_spatialQuadMatrix_secondVelDerivSqrtAbs {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate) (hϕy : ϕ (spatialVec y) ≠ 0) :
    (∑ k : Fin 3, ∑ l : Fin 3,
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k l *
        secondVelDerivSqrtAbs ϕ y k.succ l.succ) = 2 / spatialAbsSqrt ϕ y := by
  have hu : IsUnit (spatialQuadMatrix ϕ).det :=
    Matrix.isUnit_iff_isUnit_det _ |>.mp ((isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ)
  have htr : ∑ k : Fin 3, ∑ l : Fin 3,
      Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k l *
        (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l) = 3 := by
    rw [show ∑ k : Fin 3, ∑ l : Fin 3,
        Real.sign (ϕ (spatialVec y)) * (spatialQuadMatrix ϕ)⁻¹ k l *
          (Real.sign (ϕ (spatialVec y)) * spatialQuadMatrix ϕ k l) =
        Real.sign (ϕ (spatialVec y)) ^ 2 *
          ∑ k : Fin 3, ((spatialQuadMatrix ϕ)⁻¹ * spatialQuadMatrix ϕ) k k from by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) l k]; ring,
      sign_sq_of_ne_zero hϕy, one_mul, Matrix.nonsing_inv_mul _ hu]; simp
  have hquad := sum_inv_spatialQuadMatrix_unicornSpatialGrad_quad hϕ hϕy
  simp_rw [secondVelDerivSqrtAbs_succ hϕy, mul_div_assoc', ← Finset.sum_div]
  congr 1; simp only [Fin.sum_univ_three] at htr hquad ⊢; linear_combination htr - hquad

/-- For any nondegenerate spatial form `ϕ` and `y` with `ϕ(ŷ) ≠ 0`, some spatial Hessian entry
`∂̄_{k+1} ∂̄_{l+1} √|ϕ(ŷ)|` is nonzero. -/
theorem exists_secondVelDerivSqrtAbs_ne_zero {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (hϕ : ϕ.Nondegenerate) (hϕy : ϕ (spatialVec y) ≠ 0) :
    ∃ k l : Fin 3, secondVelDerivSqrtAbs ϕ y k.succ l.succ ≠ 0 := by
  by_contra! hzero; have hsum := sum_sign_inv_spatialQuadMatrix_secondVelDerivSqrtAbs hϕ hϕy
  simp only [hzero, mul_zero, Finset.sum_const_zero] at hsum
  have hpos : 0 < 2 / spatialAbsSqrt ϕ y :=
    div_pos zero_lt_two (by rw [spatialAbsSqrt_def]; exact Real.sqrt_pos.mpr (abs_pos.mpr hϕy))
  linarith

end SpatialSqrtDerivatives

/-! ### 2. Modified Unicorn Metric: Third Spray Derivatives, Landsberg Vanishing, and Unicorn -/

section ModifiedUnicornProperty

private lemma thirdVelDeriv_quad_zero_and_spatial {F : EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4) → ℝ} (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {x y : EuclideanSpace ℝ (Fin 4)} {c₁ c₂ : ℝ}
    (hG : ∀ᶠ w in 𝓝 y, geodesicSpray F x w 0 = c₁ * w 0 ^ 2 + c₂ * ϕ (spatialVec w))
    (μ ν σ : Fin 4) : sprayThirdVelDeriv F x y 0 μ ν σ = 0 := by
  let pL := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4)
  let eσ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single σ 1
  have hsp : ∀ w, HasFDerivAt spatialVec spatialVecCLM w := fun w ↦ by
    rw [show spatialVec = ⇑spatialVecCLM from funext fun z ↦ (spatialVecCLM_apply z).symm]
    exact spatialVecCLM.hasFDerivAt (x := w)
  let d₁CLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (2 * c₁ * eσ 0) • pL 0 + ∑ k : Fin 3,
      (c₂ * ∑ i : Fin 3, 2 * spatialQuadMatrix ϕ i k * eσ i.succ) • pL k.succ
  have hd1_ev : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ 0) σ x w = d₁CLM w := by
    filter_upwards [eventually_eventually_nhds.mpr hG] with w hw
    have hp0 := (pL 0).hasFDerivAt (x := w)
    have hw0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ c₁ * z 0 ^ 2)
        ((2 * c₁ * w 0) • pL 0) w :=
      hasFDerivAt_congr_fun_deriv ((hp0.mul hp0).const_smul c₁)
        (fun _ ↦ by
          simp only [pL, Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply, smul_eq_mul]; ring)
        fun _ ↦ by simp only [pL, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
          smul_eq_mul]; ring
    have hϕw : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ c₂ * ϕ (spatialVec z))
        (c₂ • (∑ i : Fin 3, (2 * ∑ j : Fin 3, spatialQuadMatrix ϕ i j * w j.succ) •
          pL i.succ)) w :=
      hasFDerivAt_congr_fun_deriv
        (((hasFDerivAt_quadraticForm_fin3 ϕ (spatialVec w)).comp w (hsp w)).const_smul c₂)
        (fun _ ↦ rfl) fun _ ↦ by
          simp only [pL, ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
            FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, spatialVecCLM_apply,
            spatialVec_apply, PiLp.proj_apply, smul_eq_mul]
    rw [coordDerivY_def, Filter.EventuallyEq.fderiv_eq hw, (hw0.fun_add hϕw).fderiv]
    simp only [d₁CLM, eσ, pL, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
      smul_eq_mul, Fin.sum_univ_three]; ring
  have hd2_ev : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ 0) σ z' w₂) ν x w =
      d₁CLM (EuclideanSpace.single ν 1) := by
    filter_upwards [eventually_eventually_nhds.mpr hd1_ev] with w hw
    rw [coordDerivY_def, Filter.EventuallyEq.fderiv_eq hw, d₁CLM.fderiv]
  rw [sprayThirdVelDeriv_def, coordDerivY_def, Filter.EventuallyEq.fderiv_eq hd2_ev]; simp

private lemma differentiableAt_firstVelDerivSqrtAbs {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {w : EuclideanSpace ℝ (Fin 4)} (hϕw : ϕ (spatialVec w) ≠ 0) (α : Fin 4) :
    DifferentiableAt ℝ (fun z ↦ firstVelDerivSqrtAbs ϕ z α) w :=
  Fin.cases (hasFDerivAt_firstVelDerivSqrtAbs_zero hϕw).differentiableAt
    (fun l ↦ (hasFDerivAt_firstVelDerivSqrtAbs_succ hϕw l).differentiableAt) α

private lemma differentiableAt_secondVelDerivSqrtAbs {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {w : EuclideanSpace ℝ (Fin 4)} (hϕw : ϕ (spatialVec w) ≠ 0) (α β : Fin 4) :
    DifferentiableAt ℝ (fun z ↦ secondVelDerivSqrtAbs ϕ z α β) w :=
  Fin.cases (hasFDerivAt_secondVelDerivSqrtAbs_of_zero hϕw (Or.inl rfl)).differentiableAt
    (fun k ↦ Fin.cases
      (hasFDerivAt_secondVelDerivSqrtAbs_of_zero hϕw (Or.inr rfl)).differentiableAt
      (fun l ↦ (hasFDerivAt_secondVelDerivSqrtAbs_succ hϕw k l).differentiableAt) β) α

private lemma thirdVelDeriv_bilinear_add_sqrtAbs {F : EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4) → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hϕy : ϕ (spatialVec y) ≠ 0) (i : Fin 3) {A B : ℝ}
    (hG : ∀ᶠ w in 𝓝 y,
      geodesicSpray F x w i.succ = A * (w 0 * w i.succ) + B * (spatialAbsSqrt ϕ w * w i.succ))
    (μ ν σ : Fin 4) :
    sprayThirdVelDeriv F x y i.succ μ ν σ =
      B * (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ) := by
  let pL := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4)
  have hp_single : ∀ α τ : Fin 4,
      pL α (EuclideanSpace.single τ (1 : ℝ)) = if α = τ then 1 else 0 := fun α τ ↦ by
    change (EuclideanSpace.single τ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) α =
      if α = τ then 1 else 0; simp
  let δ₀σ : ℝ := if (0 : Fin 4) = σ then 1 else 0; let δiσ : ℝ := if i.succ = σ then 1 else 0
  let δ₀ν : ℝ := if (0 : Fin 4) = ν then 1 else 0; let δiν : ℝ := if i.succ = ν then 1 else 0
  let g₁ : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦
    A * (δ₀σ * w i.succ + w 0 * δiσ) +
      B * (firstVelDerivSqrtAbs ϕ w σ * w i.succ + δiσ * spatialAbsSqrt ϕ w)
  let g₂ : EuclideanSpace ℝ (Fin 4) → ℝ := fun w ↦
    A * (δ₀σ * δiν + δ₀ν * δiσ) +
      B * (secondVelDerivSqrtAbs ϕ w ν σ * w i.succ +
        δiν * firstVelDerivSqrtAbs ϕ w σ + δiσ * firstVelDerivSqrtAbs ϕ w ν)
  have hd1_ev : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ i.succ) σ x w = g₁ w := by
    filter_upwards [eventually_eventually_nhds.mpr hG, (isOpen_quad_ne_zero ϕ).mem_nhds hϕy]
      with w hw hϕw
    have hd : HasFDerivAt
        (fun z ↦ A * (z 0 * z i.succ) + B * (spatialAbsSqrt ϕ z * z i.succ))
        (A • (w 0 • pL i.succ + w i.succ • pL 0) +
          B • (spatialAbsSqrt ϕ w • pL i.succ + w i.succ • fderiv ℝ (spatialAbsSqrt ϕ) w)) w :=
      hasFDerivAt_congr_fun_deriv
        (((((pL 0).hasFDerivAt (x := w)).mul ((pL i.succ).hasFDerivAt (x := w))).const_smul A).add
          ((((hasFDerivAt_spatialAbsSqrt hϕw).differentiableAt.hasFDerivAt).mul
            ((pL i.succ).hasFDerivAt (x := w))).const_smul B))
        (fun _ ↦ by
          simp only [pL, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply, smul_eq_mul])
        fun _ ↦ by simp only [pL, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
          smul_eq_mul]
    rw [coordDerivY_def, Filter.EventuallyEq.fderiv_eq hw, hd.fderiv]
    simp only [g₁, δ₀σ, δiσ, firstVelDerivSqrtAbs_def, add_apply, FunLike.coe_smul, Pi.smul_apply,
      pL, hp_single, smul_eq_mul]; ring
  have hd2_ev : ∀ᶠ w in 𝓝 y,
      coordDerivY (fun z' w₂ ↦
        coordDerivY (fun z'' w₁ ↦ geodesicSpray F z'' w₁ i.succ) σ z' w₂) ν x w = g₂ w := by
    filter_upwards [eventually_eventually_nhds.mpr hd1_ev, (isOpen_quad_ne_zero ϕ).mem_nhds hϕy]
      with w hw hϕw
    have hd : HasFDerivAt g₁
        (A • (δ₀σ • pL i.succ + δiσ • pL 0) +
          B • (firstVelDerivSqrtAbs ϕ w σ • pL i.succ +
            w i.succ • fderiv ℝ (fun z ↦ firstVelDerivSqrtAbs ϕ z σ) w +
            δiσ • fderiv ℝ (spatialAbsSqrt ϕ) w)) w :=
      hasFDerivAt_congr_fun_deriv
        ((((((pL i.succ).hasFDerivAt (x := w)).const_smul δ₀σ).add
            (((pL 0).hasFDerivAt (x := w)).const_smul δiσ)).const_smul A).add
          ((((differentiableAt_firstVelDerivSqrtAbs hϕw σ).hasFDerivAt.mul
              ((pL i.succ).hasFDerivAt (x := w))).add
            ((hasFDerivAt_spatialAbsSqrt hϕw).differentiableAt.hasFDerivAt.const_smul
              δiσ)).const_smul B))
        (fun _ ↦ by
          simp only [g₁, pL, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply,
            smul_eq_mul]; ring)
        fun _ ↦ by simp only [pL, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
          smul_eq_mul]
    rw [coordDerivY_def, Filter.EventuallyEq.fderiv_eq hw, hd.fderiv]
    simp only [g₂, δ₀σ, δiσ, δ₀ν, δiν, secondVelDerivSqrtAbs_def, firstVelDerivSqrtAbs_def,
      add_apply, FunLike.coe_smul, Pi.smul_apply, pL, hp_single, smul_eq_mul]; ring
  have hd : HasFDerivAt g₂
      (0 + B • (secondVelDerivSqrtAbs ϕ y ν σ • pL i.succ +
        y i.succ • fderiv ℝ (fun z ↦ secondVelDerivSqrtAbs ϕ z ν σ) y +
        δiν • fderiv ℝ (fun z ↦ firstVelDerivSqrtAbs ϕ z σ) y +
        δiσ • fderiv ℝ (fun z ↦ firstVelDerivSqrtAbs ϕ z ν) y)) y :=
    hasFDerivAt_congr_fun_deriv
      ((hasFDerivAt_const (𝕜 := ℝ) (A * (δ₀σ * δiν + δ₀ν * δiσ)) y).add
        (((((differentiableAt_secondVelDerivSqrtAbs hϕy ν σ).hasFDerivAt.mul
            ((pL i.succ).hasFDerivAt (x := y))).add
          ((differentiableAt_firstVelDerivSqrtAbs hϕy σ).hasFDerivAt.const_smul δiν)).add
          ((differentiableAt_firstVelDerivSqrtAbs hϕy ν).hasFDerivAt.const_smul δiσ)).const_smul
            B))
      (fun _ ↦ by
        simp only [g₂, pL, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, PiLp.proj_apply,
          smul_eq_mul])
      fun _ ↦ by simp only [pL, add_apply, FunLike.coe_smul, Pi.smul_apply, PiLp.proj_apply,
        smul_eq_mul]
  rw [sprayThirdVelDeriv_def, coordDerivY_def, Filter.EventuallyEq.fderiv_eq hd2_ev, hd.fderiv]
  simp only [unicornSymmDeltaHessian_def, thirdVelDerivSqrtAbs_def, secondVelDerivSqrtAbs_def,
    δiν, δiσ, add_apply, zero_apply, FunLike.coe_smul, Pi.smul_apply, pL, hp_single, smul_eq_mul]
  ring

/-- `∂̄_μ ∂̄_ν ∂̄_σ G^0(x, y) = 0` for `modifiedUnicornMetric` on `unicornSmoothDomain ϕ`. -/
theorem sprayThirdVelDeriv_modifiedUnicornMetric_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (μ ν σ : Fin 4) :
    sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y 0 μ ν σ = 0 := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  refine thirdVelDeriv_quad_zero_and_spatial ϕ (c₁ := deriv f (x 0) / f (x 0))
    (c₂ := -(deriv f (x 0) / f (x 0)) * Real.sign (ϕ (spatialVec y))) ?_ μ ν σ
  filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_quad_eq hϕy]
    with w hw hsign
  rw [geodesicSpray_modifiedUnicornMetric_zero hf_diff hf hϕ hw,
    ← sign_mul_self_eq_abs (ϕ (spatialVec w)), hsign]; ring

/-- **Repaired Eq. (27)** (Sec. 4.3, line 431): spatial third velocity derivative of the geodesic
spray for `modifiedUnicornMetric`, with the omitted prefactor
`2 sgn(y^0) sgn(ϕ(ŷ)) (f'(x^0) / f(x^0))` restored. -/
theorem sprayThirdVelDeriv_modifiedUnicornMetric_succ {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) (μ ν σ : Fin 4) :
    sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y i.succ μ ν σ =
      (2 * Real.sign (y 0) * Real.sign (ϕ (spatialVec y)) * (deriv f (x 0) / f (x 0))) *
        (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ) := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩
  refine thirdVelDeriv_bilinear_add_sqrtAbs hϕy i (A := 2 * (deriv f (x 0) / f (x 0))) ?_ μ ν σ
  filter_upwards [(isOpen_unicornSmoothDomain ϕ).mem_nhds hy, eventually_sign_coord0_eq hy0,
    eventually_sign_quad_eq hϕy] with w hw hsign0 hsignϕ
  have hw0 : Real.sign (y 0) * |w 0| = w 0 := by rw [← hsign0, sign_mul_abs_eq]
  rw [geodesicSpray_modifiedUnicornMetric_succ hf_diff hf hϕ hw i, unicornDenom_def, hsign0,
    hsignϕ, ← spatialAbsSqrt_def]
  linear_combination 2 * (deriv f (x 0) / f (x 0)) * w i.succ * hw0

/-- `∂̄_μ ∂̄_ν ∂̄_σ G^{i+1}(x, y) = 0` whenever `0` appears among `μ, ν, σ`. -/
theorem sprayThirdVelDeriv_modifiedUnicornMetric_succ_of_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (i : Fin 3) {μ ν σ : Fin 4}
    (h0 : μ = 0 ∨ ν = 0 ∨ σ = 0) :
    sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y i.succ μ ν σ = 0 := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  rw [sprayThirdVelDeriv_modifiedUnicornMetric_succ hf_diff hf hϕ hy i μ ν σ,
    thirdVelDerivSqrtAbs_of_zero hϕy h0, unicornSymmDeltaHessian_of_zero hϕy i h0]; ring

/-- Counterexample witnessing the omitted prefactor in Eq. (27) of `arXiv:2306.00722v2`: for
`ϕ = cosmologicalSpatialForm`, `f = exp`, `x = 0`, `y = (2, 1, 1, 0)`, `i = 1`, `μ = ν = σ = 1`,
`∂̄_1³ G^2` differs from `(∂̄_1³ √|ϕ|) y^2 + 3 δ^2_1 ∂̄_1² √|ϕ|` by a factor of `-2`. -/
theorem sprayThirdVelDeriv_eq27_prefactor_counterexample :
    ∃ (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) (f : ℝ → ℝ) (x y : EuclideanSpace ℝ (Fin 4))
      (i : Fin 3) (μ ν σ : Fin 4),
      (-ϕ).PosDef ∧ ϕ.Nondegenerate ∧ ContDiff ℝ (⊤ : ℕ∞) f ∧ (∀ t, 0 < f t) ∧
      y ∈ unicornSmoothDomain ϕ ∧
      sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y i.succ μ ν σ ≠
        thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ := by
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![2, 1, 1, 0]
  have hy0 : y 0 = 2 := rfl; have hy1 : y 1 = 1 := rfl; have hy2 : y 2 = 1 := rfl
  have hnormSq : spatialNormSq y = 2 := by rw [spatialNormSq_def, hy1, hy2]; norm_num [y]
  have hϕy_val : cosmologicalSpatialForm (spatialVec y) = -2 := by
    rw [cosmologicalSpatialForm_spatialVec, hnormSq]
  have hϕy : cosmologicalSpatialForm (spatialVec y) ≠ 0 := by linarith
  have hden : unicornDenom cosmologicalSpatialForm y ≠ 0 := by
    rw [unicornDenom_cosmologicalSpatialForm, spatialNorm_def, hnormSq, hy0, abs_of_pos two_pos]
    intro h; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hy_dom : y ∈ unicornSmoothDomain cosmologicalSpatialForm :=
    mem_unicornSmoothDomain_iff.mpr ⟨by linarith, hϕy, hden⟩
  refine ⟨cosmologicalSpatialForm, Real.exp, 0, y, 1, 1, 1, 1, neg_cosmologicalSpatialForm_posDef,
    nondegenerate_cosmologicalSpatialForm, Real.contDiff_exp, Real.exp_pos, hy_dom, ?_⟩
  have hexp0 : Real.exp ((0 : EuclideanSpace ℝ (Fin 4)) 0) = 1 := by simp
  have hderiv0 : deriv Real.exp ((0 : EuclideanSpace ℝ (Fin 4)) 0) = 1 := by
    rw [Real.deriv_exp, hexp0]
  rw [sprayThirdVelDeriv_modifiedUnicornMetric_succ Real.differentiable_exp.differentiableAt
    (Real.exp_ne_zero _) nondegenerate_cosmologicalSpatialForm hy_dom 1 1 1 1, hy0, hϕy_val,
    hexp0, hderiv0, Real.sign_of_pos two_pos, Real.sign_of_neg (by norm_num : (-2 : ℝ) < 0)]
  have hM0 : ∀ k : Fin 3, spatialQuadMatrix cosmologicalSpatialForm 0 k =
      if k = 0 then -1 else 0 := fun k ↦ by
    fin_cases k <;> simp [spatialQuadMatrix_apply, QuadraticMap.polarBilin_apply_apply,
      QuadraticMap.polar, cosmologicalSpatialForm_apply]; norm_num
  have hu0 : unicornSpatialGrad cosmologicalSpatialForm y 0 = -1 / Real.sqrt 2 := by
    rw [unicornSpatialGrad_def, hϕy_val, show |(-2 : ℝ)| = 2 by norm_num, Fin.sum_univ_three,
      hM0 0, hM0 1, hM0 2]
    change ((-1 : ℝ) * y 1 + 0 * y 2 + 0 * y 3) / Real.sqrt 2 = -1 / Real.sqrt 2; rw [hy1]; ring
  have ht3 : thirdVelDerivSqrtAbs cosmologicalSpatialForm y (0 : Fin 3).succ
      (0 : Fin 3).succ (0 : Fin 3).succ ≠ 0 := by
    have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hM00 : spatialQuadMatrix cosmologicalSpatialForm 0 0 = -1 := by simp
    rw [thirdVelDerivSqrtAbs_succ hϕy 0 0 0, hϕy_val, Real.sign_of_neg (by norm_num),
      show |(-2 : ℝ)| = 2 by norm_num, hM00, hu0]
    field_simp [hsqrt2_ne]; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have hR_ne : thirdVelDerivSqrtAbs cosmologicalSpatialForm y 1 1 1 * y (1 : Fin 3).succ +
      unicornSymmDeltaHessian cosmologicalSpatialForm y 1 1 1 1 ≠ 0 := by
    rw [show unicornSymmDeltaHessian cosmologicalSpatialForm y 1 1 1 1 = 0 by
        simp [unicornSymmDeltaHessian_def], add_zero,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl, show y (1 : Fin 3).succ = 1 from hy2, mul_one]
    exact ht3
  intro heq; exact hR_ne (by linarith)

/-- Vanishing of the Landsberg curvature tensor `S_{μνσ}(x, y) = 0` for `modifiedUnicornMetric` on
`unicornSmoothDomain ϕ` (Sec. 4.3, Eqs. (28)--(30)). -/
theorem landsbergCurvature_modifiedUnicornMetric_eq_zero {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) (μ ν σ : Fin 4) :
    landsbergCurvature (modifiedUnicornMetric f ϕ) x y μ ν σ = 0 := by
  have hϕy := (mem_unicornSmoothDomain_iff.mp hy).2.1
  rw [landsbergCurvature_def, Fin.sum_univ_succ,
    sprayThirdVelDeriv_modifiedUnicornMetric_zero hf_diff hf hϕ hy μ ν σ, mul_zero, zero_add]
  have hlow : ∀ i : Fin 3,
      loweredVel (modifiedUnicornMetric f ϕ) x y i.succ =
        (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) * spatialAbsSqrt ϕ y) *
          firstVelDerivSqrtAbs ϕ y i.succ := fun i ↦ by
    rw [loweredVel_modifiedUnicornMetric_succ f ϕ x hy i, firstVelDerivSqrtAbs_succ hϕy i,
      spatialAbsSqrt_def, ← sign_mul_unicornSignedRoot ϕ y]
    linear_combination -f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) *
      unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y i * sign_sq_of_ne_zero hϕy
  rw [show ∑ i : Fin 3, loweredVel (modifiedUnicornMetric f ϕ) x y i.succ *
        sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y i.succ μ ν σ =
      (f (x 0) ^ 2 * Real.exp (2 * |y 0| / unicornDenom ϕ y) * spatialAbsSqrt ϕ y *
        (2 * Real.sign (y 0) * Real.sign (ϕ (spatialVec y)) * (deriv f (x 0) / f (x 0)))) *
        ∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ *
          (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ)
      from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hlow i, sprayThirdVelDeriv_modifiedUnicornMetric_succ hf_diff hf hϕ hy i μ ν σ]; ring,
    sum_firstVelDerivSqrtAbs_mul_third_deriv_term_eq_zero hϕy, mul_zero, mul_zero]

/-- `modifiedUnicornMetric f ϕ` is Landsberg on `unicornSmoothDomain ϕ` (Sec. 4.3, line 441). -/
theorem isLandsbergAt_modifiedUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsLandsbergAt (modifiedUnicornMetric f ϕ) x y :=
  isLandsbergAt_iff.mpr (landsbergCurvature_modifiedUnicornMetric_eq_zero hf_diff hf hϕ hy)

/-- `modifiedUnicornMetric f ϕ` is weakly Landsberg on `unicornSmoothDomain ϕ`. -/
theorem isWeaklyLandsbergAt_modifiedUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsWeaklyLandsbergAt (modifiedUnicornMetric f ϕ) x y :=
  (isLandsbergAt_modifiedUnicornMetric hf_diff hf hϕ hy).isWeaklyLandsbergAt

/-- When `deriv f (x 0) ≠ 0`, `modifiedUnicornMetric f ϕ` is not Berwald on
`unicornSmoothDomain ϕ` (Sec. 4.3, line 428). -/
theorem not_isBerwaldAt_modifiedUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hderiv : deriv f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    ¬IsBerwaldAt (modifiedUnicornMetric f ϕ) x y := by
  rcases mem_unicornSmoothDomain_iff.mp hy with ⟨hy0, hϕy, _⟩; intro hB
  obtain ⟨k, l, hkl⟩ := exists_secondVelDerivSqrtAbs_ne_zero hϕ hϕy
  have htr : ∑ i : Fin 3,
      sprayThirdVelDeriv (modifiedUnicornMetric f ϕ) x y i.succ i.succ k.succ l.succ =
      (2 * Real.sign (y 0) * Real.sign (ϕ (spatialVec y)) * (deriv f (x 0) / f (x 0))) *
        (4 * secondVelDerivSqrtAbs ϕ y k.succ l.succ) := by
    rw [← sum_trace_third_deriv_term_eq_four_mul hϕy k l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦
      sprayThirdVelDeriv_modifiedUnicornMetric_succ hf_diff hf hϕ hy i i.succ k.succ l.succ
  simp only [isBerwaldAt_iff.mp hB, Finset.sum_const_zero] at htr
  have hpref : 2 * Real.sign (y 0) * Real.sign (ϕ (spatialVec y)) *
      (deriv f (x 0) / f (x 0)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (sign_ne_zero_of_ne_zero hy0))
      (sign_ne_zero_of_ne_zero hϕy)) (div_ne_zero hderiv hf)
  exact mul_ne_zero hpref (mul_ne_zero (by norm_num) hkl) htr.symm

/-- Sharp Berwald equivalence for `modifiedUnicornMetric` on `unicornSmoothDomain ϕ`. -/
theorem isBerwaldAt_modifiedUnicornMetric_iff {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsBerwaldAt (modifiedUnicornMetric f ϕ) x y ↔ deriv f (x 0) = 0 := by
  refine ⟨fun hB ↦ by_contra fun hne ↦
    not_isBerwaldAt_modifiedUnicornMetric hf_diff hf hne hϕ hy hB, fun h0 ↦ ?_⟩
  rw [isBerwaldAt_iff]; intro ρ μ ν σ
  refine Fin.cases (sprayThirdVelDeriv_modifiedUnicornMetric_zero hf_diff hf hϕ hy μ ν σ)
    (fun i ↦ ?_) ρ
  rw [sprayThirdVelDeriv_modifiedUnicornMetric_succ hf_diff hf hϕ hy i μ ν σ, h0, zero_div,
    mul_zero, zero_mul]

/-- **Modified Unicorn Theorem** (Sec. 4.3, lines 428--442): whenever `deriv f (x 0) ≠ 0`,
`modifiedUnicornMetric f ϕ` is a Landsberg, non-Berwald metric on `unicornSmoothDomain ϕ`. -/
theorem isUnicornAt_modifiedUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hderiv : deriv f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsUnicornAt (modifiedUnicornMetric f ϕ) x y :=
  isUnicornAt_iff.mpr ⟨isLandsbergAt_modifiedUnicornMetric hf_diff hf hϕ hy,
    not_isBerwaldAt_modifiedUnicornMetric hf_diff hf hderiv hϕ hy⟩

/-- Sharp unicorn equivalence for `modifiedUnicornMetric` on `unicornSmoothDomain ϕ`. -/
theorem isUnicornAt_modifiedUnicornMetric_iff {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : f (x 0) ≠ 0)
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ unicornSmoothDomain ϕ) :
    IsUnicornAt (modifiedUnicornMetric f ϕ) x y ↔ deriv f (x 0) ≠ 0 := by
  rw [isUnicornAt_iff, isBerwaldAt_modifiedUnicornMetric_iff hf_diff hf hϕ hy]
  exact and_iff_right (isLandsbergAt_modifiedUnicornMetric hf_diff hf hϕ hy)

private lemma hasDerivAt_vacuumScale (c₁ c₂ t : ℝ) :
    HasDerivAt (fun s ↦ c₁ * Real.exp (c₂ * s)) (c₁ * (Real.exp (c₂ * t) * c₂)) t :=
  (Real.hasDerivAt_exp (c₂ * t) |>.comp t
    (by simpa using (hasDerivAt_id t).const_mul c₂)).const_mul c₁

/-- Every `vacuumUnicornMetric c₁ c₂ ϕ` with `c₁ ≠ 0` is Landsberg on `unicornSmoothDomain ϕ`. -/
theorem isLandsbergAt_vacuumUnicornMetric {c₁ c₂ : ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hc₁ : c₁ ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) : IsLandsbergAt (vacuumUnicornMetric c₁ c₂ ϕ) x y := by
  rw [show vacuumUnicornMetric c₁ c₂ ϕ = modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ
    from funext₂ (vacuumUnicornMetric_def c₁ c₂ ϕ)]
  exact isLandsbergAt_modifiedUnicornMetric (hasDerivAt_vacuumScale c₁ c₂ (x 0)).differentiableAt
    (mul_ne_zero hc₁ (Real.exp_ne_zero _)) hϕ hy

/-- Every `vacuumUnicornMetric c₁ c₂ ϕ` with `c₁ ≠ 0` is weakly Landsberg on
`unicornSmoothDomain ϕ`. -/
theorem isWeaklyLandsbergAt_vacuumUnicornMetric {c₁ c₂ : ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hc₁ : c₁ ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) :
    IsWeaklyLandsbergAt (vacuumUnicornMetric c₁ c₂ ϕ) x y :=
  (isLandsbergAt_vacuumUnicornMetric hc₁ hϕ hy).isWeaklyLandsbergAt

/-- Every non-static (`c₂ ≠ 0`) `vacuumUnicornMetric c₁ c₂ ϕ` with `c₁ ≠ 0` is a unicorn metric
on `unicornSmoothDomain ϕ` (Sec. 4.3, Eq. (39)). -/
theorem isUnicornAt_vacuumUnicornMetric {c₁ c₂ : ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ unicornSmoothDomain ϕ) : IsUnicornAt (vacuumUnicornMetric c₁ c₂ ϕ) x y := by
  rw [show vacuumUnicornMetric c₁ c₂ ϕ = modifiedUnicornMetric (fun t ↦ c₁ * Real.exp (c₂ * t)) ϕ
    from funext₂ (vacuumUnicornMetric_def c₁ c₂ ϕ)]
  have hd := hasDerivAt_vacuumScale c₁ c₂ (x 0)
  refine isUnicornAt_modifiedUnicornMetric hd.differentiableAt
    (mul_ne_zero hc₁ (Real.exp_ne_zero _)) ?_ hϕ hy
  rw [hd.deriv]; exact mul_ne_zero hc₁ (mul_ne_zero (Real.exp_ne_zero _) hc₂)

end ModifiedUnicornProperty

/-! ### 3. Elgendi's Original `(α, β)`-Unicorn Metric (Sec. 4.1, Eqs. (14)--(17)) -/

section ElgendiAlphaBetaUnicorn

/-- Open regularity domain `{y ∈ ℝ⁴ | 0 < ϕ(ŷ) ∧ a y^0 + √(ϕ(ŷ)) ≠ 0}` for Elgendi's
`(α, β)`-unicorn metric (Sec. 4.1, Eqs. (14)--(16)). -/
def elgendiSmoothDomain (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  {y | 0 < ϕ (spatialVec y) ∧ a * y 0 + Real.sqrt (ϕ (spatialVec y)) ≠ 0}

/-- Definitional formula for `elgendiSmoothDomain`. -/
theorem elgendiSmoothDomain_def (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    elgendiSmoothDomain a ϕ =
      {y | 0 < ϕ (spatialVec y) ∧ a * y 0 + Real.sqrt (ϕ (spatialVec y)) ≠ 0} := by rfl

/-- Membership characterization of `elgendiSmoothDomain`. -/
@[simp, grind =]
theorem mem_elgendiSmoothDomain_iff {a : ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} :
    y ∈ elgendiSmoothDomain a ϕ ↔
      0 < ϕ (spatialVec y) ∧ a * y 0 + Real.sqrt (ϕ (spatialVec y)) ≠ 0 := by rfl

/-- `elgendiSmoothDomain a ϕ` is open in `EuclideanSpace ℝ (Fin 4)`. -/
theorem isOpen_elgendiSmoothDomain (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ)) :
    IsOpen (elgendiSmoothDomain a ϕ) := by
  have hquad := (continuous_quadraticForm_fin3 ϕ).comp continuous_spatialVec
  exact ((isOpen_lt' (0 : ℝ)).preimage hquad).inter (isOpen_compl_singleton.preimage
    ((continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous).add
      (Real.continuous_sqrt.comp hquad)))

private lemma unicornSignedRoot_of_pos {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {w : EuclideanSpace ℝ (Fin 4)} (hw : 0 < ϕ (spatialVec w)) :
    unicornSignedRoot ϕ w = Real.sqrt (ϕ (spatialVec w)) := by
  rw [unicornSignedRoot_def, Real.sign_of_pos hw, abs_of_pos hw, one_mul]

private lemma sqrt_alpha_sq_sub_beta_sq {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {z w : EuclideanSpace ℝ (Fin 4)} (hf : 0 ≤ f (z 0)) (hw : 0 ≤ ϕ (spatialVec w)) :
    Real.sqrt ((f (z 0) * Real.sqrt (w 0 ^ 2 + ϕ (spatialVec w))) ^ 2 - (f (z 0) * w 0) ^ 2) =
      f (z 0) * Real.sqrt (ϕ (spatialVec w)) := by
  rw [show (f (z 0) * Real.sqrt (w 0 ^ 2 + ϕ (spatialVec w))) ^ 2 - (f (z 0) * w 0) ^ 2 =
      (f (z 0) * Real.sqrt (ϕ (spatialVec w))) ^ 2 from by
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) hw), Real.sq_sqrt hw]
    ring, Real.sqrt_sq (mul_nonneg hf (Real.sqrt_nonneg _))]

private lemma halfSq_elgendi_eq (a : ℝ) (f : ℝ → ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    {z w : EuclideanSpace ℝ (Fin 4)} (hf : 0 < f (z 0)) (hw : 0 ≤ ϕ (spatialVec w)) :
    FinslerGeometry.halfSq (elgendiAlphaBetaMetric a f ϕ z) w =
      f (z 0) ^ 2 * unicornHalfSqKernel (a * w 0) (Real.sqrt (ϕ (spatialVec w))) := by
  rw [FinslerGeometry.halfSq_apply, elgendiAlphaBetaMetric_def, unicornHalfSqKernel_def]
  dsimp only
  rw [sqrt_alpha_sq_sub_beta_sq hf.le hw,
    show a * (f (z 0) * w 0) + f (z 0) * Real.sqrt (ϕ (spatialVec w)) =
      f (z 0) * (a * w 0 + Real.sqrt (ϕ (spatialVec w))) by ring,
    show a * (f (z 0) * w 0) = f (z 0) * (a * w 0) by ring,
    mul_div_mul_left _ _ hf.ne', mul_pow, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (a * w 0 / (a * w 0 + Real.sqrt (ϕ (spatialVec w)))) =
      2 * (a * w 0) / (a * w 0 + Real.sqrt (ϕ (spatialVec w))) by norm_num [mul_div_assoc]]; ring

private noncomputable def elgendiVelGradBase (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  let t := a * y 0; let s := unicornSignedRoot ϕ y
  (Real.exp (2 * t / (t + s)) * a * (t + 2 * s)) • EuclideanSpace.proj (𝕜 := ℝ) 0 +
    ∑ j : Fin 3, (Real.exp (2 * t / (t + s)) * s * unicornSpatialGrad ϕ y j) •
      EuclideanSpace.proj (𝕜 := ℝ) j.succ

private lemma hasFDerivAt_halfSq_elgendi (a : ℝ) {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {z y : EuclideanSpace ℝ (Fin 4)}
    (hfz : 0 < f (z 0)) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    HasFDerivAt (FinslerGeometry.halfSq (elgendiAlphaBetaMetric a f ϕ z))
      (f (z 0) ^ 2 • elgendiVelGradBase a ϕ y) y := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, _⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by rwa [unicornSignedRoot_of_pos hϕy]
  have heq : FinslerGeometry.halfSq (elgendiAlphaBetaMetric a f ϕ z) =ᶠ[𝓝 y]
      fun w ↦ f (z 0) ^ 2 * unicornHalfSqKernel (a * w 0) (unicornSignedRoot ϕ w) := by
    filter_upwards [(isOpen_elgendiSmoothDomain a ϕ).mem_nhds hy] with w hw
    have hw_pos := (mem_elgendiSmoothDomain_iff.mp hw).1
    rw [halfSq_elgendi_eq a f ϕ hfz hw_pos.le, unicornSignedRoot_of_pos hw_pos]
  have hpair := (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).const_smul a).prodMk
    (hasFDerivAt_unicornSignedRoot hϕy.ne')
  rw [heq.hasFDerivAt_iff]
  refine hasFDerivAt_congr_fun_deriv
    (((hasFDerivAt_unicornHalfSqKernel hD).comp y hpair).const_smul (f (z 0) ^ 2))
    (fun _ ↦ rfl) fun _ ↦ by
      simp only [elgendiVelGradBase, ContinuousLinearMap.comp_apply, add_apply, FunLike.coe_smul,
        Pi.smul_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', PiLp.proj_apply, smul_eq_mul, Fin.sum_univ_three]; ring

private noncomputable def elgendiReducedMetric (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    let t := a * y 0; let s := unicornSignedRoot ϕ y; let D := t + s
    Fin.cases (Fin.cases (a ^ 2 * (t ^ 2 + 4 * t * s + 5 * s ^ 2) / D ^ 2)
      (fun j ↦ (2 * a * s ^ 2 / D ^ 2) * unicornSpatialGrad ϕ y j) ν)
      (fun i ↦ Fin.cases ((2 * a * s ^ 2 / D ^ 2) * unicornSpatialGrad ϕ y i)
        (fun j ↦ spatialQuadMatrix ϕ i j -
          (2 * t * s / D ^ 2) * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y j) ν) μ

private noncomputable def elgendiReducedMetricInv (a : ℝ) (ϕ : QuadraticForm ℝ (Fin 3 → ℝ))
    (y : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν ↦
    let t := a * y 0; let s := unicornSignedRoot ϕ y; let D := t + s
    Fin.cases (Fin.cases ((t ^ 2 + s ^ 2) / (a ^ 2 * D ^ 2))
      (fun j ↦ -(2 * s / (a * D ^ 2)) * y j.succ) ν)
      (fun i ↦ Fin.cases (-(2 * s / (a * D ^ 2)) * y i.succ)
        (fun j ↦ (spatialQuadMatrix ϕ)⁻¹ i j +
          (2 * (t + 2 * s) / (s * D ^ 2)) * y i.succ * y j.succ) ν) μ

private lemma fundamentalMatrix_elgendi (a : ℝ) {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (hf : 0 < f (x 0)) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    FinslerGeometry.fundamentalMatrix (elgendiAlphaBetaMetric a f ϕ x) y =
      (f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y))) •
        elgendiReducedMetric a ϕ y := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, _⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by rwa [unicornSignedRoot_of_pos hϕy]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy.ne'
  have hpair := (((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := y)).const_smul a).prodMk
    (hasFDerivAt_unicornSignedRoot hϕy.ne')
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 4)
  let E := Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y))
  let d₀ := E • (elgendiReducedMetric a ϕ y 0 0 • p 0 +
    ∑ i : Fin 3, elgendiReducedMetric a ϕ y i.succ 0 • p i.succ)
  let ds : Fin 3 → EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := fun j ↦
    E • (elgendiReducedMetric a ϕ y 0 j.succ • p 0 +
      ∑ i : Fin 3, elgendiReducedMetric a ϕ y i.succ j.succ • p i.succ)
  have hd₀ : HasFDerivAt (fun w ↦ a * ((a * w 0 + 2 * unicornSignedRoot ϕ w) *
      Real.exp (2 * (a * w 0) / (a * w 0 + unicornSignedRoot ϕ w)))) d₀ y :=
    hasFDerivAt_congr_fun_deriv (((hasFDerivAt_unicornHalfSqKernel_dt hD).comp y
      hpair).const_smul a) (fun _ ↦ rfl) fun _ ↦ by
        simp only [d₀, E, p, elgendiReducedMetric, of_apply, Fin.cases_zero, Fin.cases_succ,
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, FunLike.coe_smul,
          Pi.smul_apply, PiLp.proj_apply, smul_eq_mul, Fin.sum_univ_three]; ring
  have hds : ∀ j : Fin 3, HasFDerivAt (fun w ↦ (unicornSignedRoot ϕ w *
      Real.exp (2 * (a * w 0) / (a * w 0 + unicornSignedRoot ϕ w))) *
        unicornSpatialGrad ϕ w j) (ds j) y := fun j ↦ by
    have hsymm : ∀ i : Fin 3, spatialQuadMatrix ϕ j i = spatialQuadMatrix ϕ i j :=
      fun i ↦ Matrix.IsSymm.apply (isSymm_spatialQuadMatrix ϕ) i j
    refine hasFDerivAt_congr_fun_deriv (((hasFDerivAt_unicornHalfSqKernel_ds hD).comp y
      hpair).mul (hasFDerivAt_unicornSpatialGrad hϕy.ne' j)) (fun _ ↦ rfl) fun _ ↦ ?_
    simp only [ds, E, p, elgendiReducedMetric, of_apply, Fin.cases_zero, Fin.cases_succ,
      Function.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_apply, FunLike.coe_smul,
      Pi.smul_apply, PiLp.proj_apply, Real.sign_of_pos hϕy, one_mul, hsymm, inv_eq_one_div,
      smul_eq_mul, Fin.sum_univ_three]; field_simp [hD, hs_ne]; ring
  have heq : fderiv ℝ (FinslerGeometry.halfSq (elgendiAlphaBetaMetric a f ϕ x)) =ᶠ[𝓝 y]
      fun w ↦ f (x 0) ^ 2 • ((a * ((a * w 0 + 2 * unicornSignedRoot ϕ w) *
        Real.exp (2 * (a * w 0) / (a * w 0 + unicornSignedRoot ϕ w)))) • p 0 +
        ∑ j : Fin 3, ((unicornSignedRoot ϕ w *
          Real.exp (2 * (a * w 0) / (a * w 0 + unicornSignedRoot ϕ w))) *
            unicornSpatialGrad ϕ w j) • p j.succ) := by
    filter_upwards [(isOpen_elgendiSmoothDomain a ϕ).mem_nhds hy] with w hw
    rw [(hasFDerivAt_halfSq_elgendi a hf hw).fderiv]; ext v
    simp only [elgendiVelGradBase, p, FunLike.coe_smul, Pi.smul_apply, add_apply, PiLp.proj_apply,
      smul_eq_mul, Fin.sum_univ_three]; ring
  have hd_all := heq.hasFDerivAt_iff.mpr (((hd₀.smul_const (p 0)).add
    (HasFDerivAt.fun_sum fun j _ ↦ (hds j).smul_const (p j.succ))).const_smul (f (x 0) ^ 2))
  ext μ ν
  rw [FinslerGeometry.fundamentalMatrix_apply, FinslerGeometry.fundamentalTensor_apply,
    hd_all.fderiv, Matrix.smul_apply, smul_eq_mul]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;>
    simp [d₀, ds, E, p, mul_assoc, Finset.sum_ite_eq']

private lemma sum_spatialQuadMatrix_mul_spatial {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {w : EuclideanSpace ℝ (Fin 4)} (hw : 0 < ϕ (spatialVec w)) (i : Fin 3) :
    ∑ j : Fin 3, spatialQuadMatrix ϕ i j * w j.succ =
      unicornSignedRoot ϕ w * unicornSpatialGrad ϕ w i := by
  rw [unicornSignedRoot_of_pos hw, unicornSpatialGrad_def, abs_of_pos hw,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr hw).ne']

private lemma elgendiReducedMetric_mul_inv {a : ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {y : EuclideanSpace ℝ (Fin 4)} (ha : a ≠ 0) (hϕ : ϕ.Nondegenerate)
    (hy : y ∈ elgendiSmoothDomain a ϕ) :
    elgendiReducedMetric a ϕ y * elgendiReducedMetricInv a ϕ y = 1 := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, _⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by rwa [unicornSignedRoot_of_pos hϕy]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy.ne'
  have hMM : spatialQuadMatrix ϕ * (spatialQuadMatrix ϕ)⁻¹ = 1 := Matrix.mul_nonsing_inv _
    (Matrix.isUnit_iff_isUnit_det _ |>.mp ((isUnit_spatialQuadMatrix_iff ϕ).mpr hϕ))
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy.ne'
  have hinv_symm : (spatialQuadMatrix ϕ)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_spatialQuadMatrix ϕ).eq]
  have hC2 : ∀ j : Fin 3, ∑ k : Fin 3, unicornSpatialGrad ϕ y k * (spatialQuadMatrix ϕ)⁻¹ k j =
      y j.succ / unicornSignedRoot ϕ y := fun j ↦ by
    have h := sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy.ne' j
    rw [Real.sign_of_pos hϕy] at h; rw [← h]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.IsSymm.apply hinv_symm j k]; ring
  let D := a * y 0 + unicornSignedRoot ϕ y; let s := unicornSignedRoot ϕ y
  let α := 2 * (a * y 0) * s / D ^ 2; let β := 2 * (a * y 0 + 2 * s) / (s * D ^ 2)
  ext μ ν; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun i ↦ ?_) μ <;> refine Fin.cases ?_ (fun j ↦ ?_) ν <;>
    simp only [elgendiReducedMetric, elgendiReducedMetricInv, of_apply, Fin.cases_zero,
      Fin.cases_succ, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm,
      Fin.succ_inj, ite_false, ite_true]
  · rw [show ∑ k : Fin 3, (2 * a * s ^ 2 / D ^ 2 * unicornSpatialGrad ϕ y k) *
        (-(2 * s / (a * D ^ 2)) * y k.succ) =
        -((2 * a * s ^ 2 / D ^ 2) * (2 * s / (a * D ^ 2))) * s from by
      simp only [Fin.sum_univ_three] at hC1 ⊢
      linear_combination -((2 * a * s ^ 2 / D ^ 2) * (2 * s / (a * D ^ 2))) * hC1]
    dsimp only [s, D]; field_simp [ha, hD]; ring
  · have h2 := hC2 j; let c := 2 * a * s ^ 2 / D ^ 2
    rw [show ∑ k : Fin 3, (c * unicornSpatialGrad ϕ y k) *
        ((spatialQuadMatrix ϕ)⁻¹ k j + β * y k.succ * y j.succ) =
        c * (y j.succ / s) + c * β * y j.succ * s from by
      simp only [Fin.sum_univ_three] at hC1 h2 ⊢
      linear_combination c * h2 + c * β * y j.succ * hC1]
    dsimp only [c, s, D, β]; field_simp [ha, hD, hs_ne]; ring
  · have h3 := sum_spatialQuadMatrix_mul_spatial hϕy i; let b := -(2 * s / (a * D ^ 2))
    rw [show ∑ k : Fin 3, (spatialQuadMatrix ϕ i k -
          α * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y k) * (b * y k.succ) =
        b * (s * unicornSpatialGrad ϕ y i) - b * α * unicornSpatialGrad ϕ y i * s from by
      simp only [Fin.sum_univ_three] at hC1 h3 ⊢
      linear_combination b * h3 - b * α * unicornSpatialGrad ϕ y i * hC1]
    dsimp only [b, s, D, α]; field_simp [ha, hD]; ring
  · have h4 : ∑ k : Fin 3, spatialQuadMatrix ϕ i k * (spatialQuadMatrix ϕ)⁻¹ k j =
        if i = j then 1 else 0 := by rw [← Matrix.mul_apply, hMM, Matrix.one_apply]
    have h2 := hC2 j; have h3 := sum_spatialQuadMatrix_mul_spatial hϕy i
    rw [show ∑ k : Fin 3, (spatialQuadMatrix ϕ i k -
          α * unicornSpatialGrad ϕ y i * unicornSpatialGrad ϕ y k) *
          ((spatialQuadMatrix ϕ)⁻¹ k j + β * y k.succ * y j.succ) =
        (if i = j then 1 else 0) + β * y j.succ * (s * unicornSpatialGrad ϕ y i) -
          α * unicornSpatialGrad ϕ y i * (y j.succ / s) -
          α * β * unicornSpatialGrad ϕ y i * y j.succ * s from by
      simp only [Fin.sum_univ_three] at hC1 h4 h2 h3 ⊢
      linear_combination h4 + β * y j.succ * h3 - α * unicornSpatialGrad ϕ y i * h2 -
        α * β * unicornSpatialGrad ϕ y i * y j.succ * hC1]
    dsimp only [s, D, α, β]; field_simp [ha, hD, hs_ne]; ring

private lemma sprayRHS_elgendi_apply (a : ℝ) {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hy : y ∈ elgendiSmoothDomain a ϕ) (v : EuclideanSpace ℝ (Fin 4)) :
    FinslerGeometry.sprayRHS (elgendiAlphaBetaMetric a f ϕ) x y v =
      2 * f (x 0) * deriv f (x 0) * (y 0 * elgendiVelGradBase a ϕ y v -
        unicornHalfSqKernel (a * y 0) (unicornSignedRoot ϕ y) * v 0) := by
  have hϕy := (mem_elgendiSmoothDomain_iff.mp hy).1
  have hf_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin 4) in 𝓝 x, 0 < f (z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.tendsto.eventually
      (hf_diff.continuousAt.eventually (lt_mem_nhds hf))
  have hf0 := hf_diff.hasDerivAt.comp_hasFDerivAt x
    ((EuclideanSpace.proj (𝕜 := ℝ) 0).hasFDerivAt (x := x))
  have hsc : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 4) ↦ f (z 0) ^ 2)
      ((2 * f (x 0) * deriv f (x 0)) • EuclideanSpace.proj (𝕜 := ℝ) 0) x :=
    hasFDerivAt_congr_fun_deriv (hf0.mul hf0) (fun z ↦ sq (f (z 0))) fun _ ↦ by
      simp only [Function.comp_apply, FunLike.coe_smul, Pi.smul_apply, add_apply, PiLp.proj_apply,
        smul_eq_mul]; ring
  have hpos_eq : (fun z ↦ FinslerGeometry.halfSq (elgendiAlphaBetaMetric a f ϕ z) y) =ᶠ[𝓝 x]
      unicornHalfSqKernel (a * y 0) (unicornSignedRoot ϕ y) •
        fun z : EuclideanSpace ℝ (Fin 4) ↦ f (z 0) ^ 2 := by
    filter_upwards [hf_ev] with z hz
    rw [halfSq_elgendi_eq a f ϕ hz hϕy.le, unicornSignedRoot_of_pos hϕy]
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  have hvel_eq :
      (fun z ↦ FinslerGeometry.velDerivHalfSq (elgendiAlphaBetaMetric a f ϕ) z y) =ᶠ[𝓝 x]
      fun z ↦ f (z 0) ^ 2 • elgendiVelGradBase a ϕ y := by
    filter_upwards [hf_ev] with z hz; ext w
    rw [FinslerGeometry.velDerivHalfSq_apply, (hasFDerivAt_halfSq_elgendi a hz hy).fderiv]
  rw [FinslerGeometry.sprayRHS_apply, hvel_eq.fderiv_eq,
    (hsc.smul_const (elgendiVelGradBase a ϕ y)).fderiv, FinslerGeometry.posDerivHalfSq_apply,
    hpos_eq.fderiv_eq,
    (hsc.const_smul (unicornHalfSqKernel (a * y 0) (unicornSignedRoot ϕ y))).fderiv]
  simp only [ContinuousLinearMap.smulRight_apply, FunLike.coe_smul, Pi.smul_apply,
    PiLp.proj_apply, smul_eq_mul]; ring

private lemma fundamentalMatrix_elgendi_inv {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf : 0 < f (x 0)) (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    (FinslerGeometry.fundamentalMatrix (elgendiAlphaBetaMetric a f ϕ x) y)⁻¹ =
      (f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y)))⁻¹ •
        elgendiReducedMetricInv a ϕ y := by
  let c := f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y))
  have hc : c ≠ 0 := mul_ne_zero (pow_ne_zero 2 hf.ne') (Real.exp_ne_zero _)
  rw [fundamentalMatrix_elgendi a hf hy]
  exact Matrix.inv_eq_right_inv (by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
    elgendiReducedMetric_mul_inv ha hϕ hy, one_smul])

private lemma sprayRHS_elgendi_zero (a : ℝ) {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hy : y ∈ elgendiSmoothDomain a ϕ) :
    FinslerGeometry.sprayRHS (elgendiAlphaBetaMetric a f ϕ) x y (EuclideanSpace.single 0 1) =
      2 * f (x 0) * deriv f (x 0) * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y)) *
        ((1 / 2 : ℝ) * ((a * y 0) ^ 2 + 2 * (a * y 0) * unicornSignedRoot ϕ y -
          unicornSignedRoot ϕ y ^ 2) + y 0 * a * (a * y 0 + 2 * unicornSignedRoot ϕ y) -
          (a * y 0) * (a * y 0 + 2 * unicornSignedRoot ϕ y)) := by
  have h00 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 0 = 1 := by simp
  have h0s : ∀ j : Fin 3,
      (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by simp
  rw [sprayRHS_elgendi_apply a hf_diff hf hy]
  simp only [elgendiVelGradBase, unicornHalfSqKernel_def, add_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, h00, h0s, smul_eq_mul,
    mul_zero, Finset.sum_const_zero, add_zero]; ring

private lemma sprayRHS_elgendi_succ (a : ℝ) {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hy : y ∈ elgendiSmoothDomain a ϕ) (k : Fin 3) :
    FinslerGeometry.sprayRHS (elgendiAlphaBetaMetric a f ϕ) x y
        (EuclideanSpace.single k.succ 1) =
      2 * f (x 0) * deriv f (x 0) * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y)) *
        (y 0 * unicornSignedRoot ϕ y * unicornSpatialGrad ϕ y k) := by
  have hs0 : (EuclideanSpace.single k.succ (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) 0 = 0 := by simp
  rw [sprayRHS_elgendi_apply a hf_diff hf hy]
  simp only [elgendiVelGradBase, unicornHalfSqKernel_def, add_apply, FunLike.coe_smul,
    Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply, PiLp.proj_apply, hs0, single_succ_succ,
    smul_eq_mul]; simp [Finset.sum_ite_eq']; ring

/-- Simplified time component `G^0(x, y) = ((y^0)² - ϕ(ŷ) / a²) (f'(x^0) / f(x^0))` of the
geodesic spray of `elgendiAlphaBetaMetric` (Sec. 4.1, Eq. (16a)). -/
theorem geodesicSpray_elgendiAlphaBetaMetric_zero_simplified {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    geodesicSpray (elgendiAlphaBetaMetric a f ϕ) x y 0 =
      (y 0 ^ 2 - ϕ (spatialVec y) / a ^ 2) * (deriv f (x 0) / f (x 0)) := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, _⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by
    rwa [unicornSignedRoot_of_pos hϕy]
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy.ne'
  have hs2 : unicornSignedRoot ϕ y ^ 2 = ϕ (spatialVec y) := by
    rw [unicornSignedRoot_sq, abs_of_pos hϕy]
  rw [geodesicSpray_apply, fundamentalMatrix_elgendi_inv ha hf hϕ hy, Fin.sum_univ_succ,
    sprayRHS_elgendi_zero a hf_diff hf hy]
  simp only [Matrix.smul_apply, smul_eq_mul, elgendiReducedMetricInv, of_apply, Fin.cases_zero,
    Fin.cases_succ, sprayRHS_elgendi_succ a hf_diff hf hy]
  let s := unicornSignedRoot ϕ y; let D := a * y 0 + s
  let E := Real.exp (2 * (a * y 0) / D)
  let c := (f (x 0) ^ 2 * E)⁻¹ * (-(2 * s / (a * D ^ 2))) *
    (2 * f (x 0) * deriv f (x 0) * E * (y 0 * s))
  rw [show ∑ k : Fin 3, (f (x 0) ^ 2 * E)⁻¹ * (-(2 * s / (a * D ^ 2)) * y k.succ) *
      (2 * f (x 0) * deriv f (x 0) * E * (y 0 * s * unicornSpatialGrad ϕ y k)) = c * s from by
    simp only [Fin.sum_univ_three] at hC1 ⊢; linear_combination c * hC1]
  dsimp only [c, s, D, E] at *; rw [← hs2]; field_simp [ha, hf.ne', hD, Real.exp_ne_zero _]; ring

/-- **Eq. (16a)** (Sec. 4.1, line 288): exact time component of the geodesic spray of
`elgendiAlphaBetaMetric` in terms of `α` and `β`. -/
theorem geodesicSpray_elgendiAlphaBetaMetric_zero {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    let α := f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))
    let β := f (x 0) * y 0
    geodesicSpray (elgendiAlphaBetaMetric a f ϕ) x y 0 =
      ((2 * f (x 0) ^ 2 * y 0 ^ 2 - α ^ 2) / f (x 0) ^ 2 +
        ((a ^ 2 - 1) / a ^ 2) * ((α ^ 2 - β ^ 2) / f (x 0) ^ 2)) *
        (deriv f (x 0) / f (x 0)) := by
  dsimp only; have hϕy := (mem_elgendiSmoothDomain_iff.mp hy).1
  rw [geodesicSpray_elgendiAlphaBetaMetric_zero_simplified ha hf_diff hf hϕ hy, mul_pow,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) hϕy.le), mul_pow]; field_simp [ha, hf.ne']; ring

/-- Simplified spatial component
`G^{i+1}(x, y) = 2 (y^0 + √(ϕ(ŷ)) / a) (f'(x^0) / f(x^0)) y^{i+1}` of the geodesic spray of
`elgendiAlphaBetaMetric`. -/
theorem geodesicSpray_elgendiAlphaBetaMetric_succ_simplified {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) (i : Fin 3) :
    geodesicSpray (elgendiAlphaBetaMetric a f ϕ) x y i.succ =
      2 * (y 0 + Real.sqrt (ϕ (spatialVec y)) / a) * (deriv f (x 0) / f (x 0)) * y i.succ := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, _⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by rwa [unicornSignedRoot_of_pos hϕy]
  have hs_ne : unicornSignedRoot ϕ y ≠ 0 := unicornSignedRoot_ne_zero hϕy.ne'
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy.ne'
  have hC2 := sum_sign_inv_spatialQuadMatrix_mul_unicornSpatialGrad hϕ hϕy.ne' i
  rw [Real.sign_of_pos hϕy] at hC2; simp_rw [one_mul] at hC2
  rw [geodesicSpray_apply, fundamentalMatrix_elgendi_inv ha hf hϕ hy, Fin.sum_univ_succ,
    sprayRHS_elgendi_zero a hf_diff hf hy, ← unicornSignedRoot_of_pos hϕy]
  simp only [Matrix.smul_apply, smul_eq_mul, elgendiReducedMetricInv, of_apply, Fin.cases_zero,
    Fin.cases_succ, sprayRHS_elgendi_succ a hf_diff hf hy]
  let s := unicornSignedRoot ϕ y; let D := a * y 0 + s
  let E := Real.exp (2 * (a * y 0) / D)
  let c := (f (x 0) ^ 2 * E)⁻¹ * (2 * f (x 0) * deriv f (x 0) * E * (y 0 * s))
  let β := 2 * (a * y 0 + 2 * s) / (s * D ^ 2) * y i.succ
  rw [show ∑ k : Fin 3, (f (x 0) ^ 2 * E)⁻¹ * ((spatialQuadMatrix ϕ)⁻¹ i k + β * y k.succ) *
      (2 * f (x 0) * deriv f (x 0) * E * (y 0 * s * unicornSpatialGrad ϕ y k)) =
      c * (y i.succ / s) + c * β * s from by
    simp only [Fin.sum_univ_three] at hC1 hC2 ⊢; linear_combination c * hC2 + c * β * hC1]
  dsimp only [c, β, s, D, E]; field_simp [ha, hf.ne', hD, hs_ne, Real.exp_ne_zero _]; ring

/-- **Eqs. (16b)--(16c)** (Sec. 4.1, lines 289--294): exact spatial components
`G^{i+1} = P y^{i+1}` of the geodesic spray of `elgendiAlphaBetaMetric` in terms of `α` and `β`.
-/
theorem geodesicSpray_elgendiAlphaBetaMetric_succ {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) (i : Fin 3) :
    let α := f (x 0) * Real.sqrt (y 0 ^ 2 + ϕ (spatialVec y))
    let β := f (x 0) * y 0
    geodesicSpray (elgendiAlphaBetaMetric a f ϕ) x y i.succ =
      2 * (y 0 + (1 / (a * f (x 0))) * Real.sqrt (α ^ 2 - β ^ 2)) *
        (deriv f (x 0) / f (x 0)) * y i.succ := by
  dsimp only; have hϕy := (mem_elgendiSmoothDomain_iff.mp hy).1
  rw [geodesicSpray_elgendiAlphaBetaMetric_succ_simplified ha hf_diff hf hϕ hy i,
    sqrt_alpha_sq_sub_beta_sq hf.le hϕy.le]; field_simp [ha, hf.ne']

private lemma sprayThirdVelDeriv_elgendi_zero {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) (μ ν σ : Fin 4) :
    sprayThirdVelDeriv (elgendiAlphaBetaMetric a f ϕ) x y 0 μ ν σ = 0 := by
  refine thirdVelDeriv_quad_zero_and_spatial ϕ (c₁ := deriv f (x 0) / f (x 0))
    (c₂ := -(deriv f (x 0) / f (x 0)) / a ^ 2) ?_ μ ν σ
  filter_upwards [(isOpen_elgendiSmoothDomain a ϕ).mem_nhds hy] with w hw
  rw [geodesicSpray_elgendiAlphaBetaMetric_zero_simplified ha hf_diff hf hϕ hw]; ring

private lemma sprayThirdVelDeriv_elgendi_succ {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) (i : Fin 3) (μ ν σ : Fin 4) :
    sprayThirdVelDeriv (elgendiAlphaBetaMetric a f ϕ) x y i.succ μ ν σ =
      (2 / a * (deriv f (x 0) / f (x 0))) *
        (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ) := by
  have hϕy := (mem_elgendiSmoothDomain_iff.mp hy).1
  refine thirdVelDeriv_bilinear_add_sqrtAbs hϕy.ne' i
    (A := 2 * (deriv f (x 0) / f (x 0))) ?_ μ ν σ
  filter_upwards [(isOpen_elgendiSmoothDomain a ϕ).mem_nhds hy] with w hw
  rw [geodesicSpray_elgendiAlphaBetaMetric_succ_simplified ha hf_diff hf hϕ hw i,
    spatialAbsSqrt_def, abs_of_pos (mem_elgendiSmoothDomain_iff.mp hw).1]; ring

/-- Vanishing of `S_{μνσ}(x, y) = 0` for `elgendiAlphaBetaMetric` on `elgendiSmoothDomain a ϕ`
(Sec. 4.1, line 295). -/
theorem landsbergCurvature_elgendiAlphaBetaMetric_eq_zero {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) (μ ν σ : Fin 4) :
    landsbergCurvature (elgendiAlphaBetaMetric a f ϕ) x y μ ν σ = 0 := by
  rcases mem_elgendiSmoothDomain_iff.mp hy with ⟨hϕy, hden⟩
  have hD : a * y 0 + unicornSignedRoot ϕ y ≠ 0 := by rwa [unicornSignedRoot_of_pos hϕy]
  have hC1 := sum_unicornSpatialGrad_mul_spatial hϕy.ne'
  have hlow : ∀ i : Fin 3, loweredVel (elgendiAlphaBetaMetric a f ϕ) x y i.succ =
      (f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y)) *
        unicornSignedRoot ϕ y) * firstVelDerivSqrtAbs ϕ y i.succ := fun i ↦ by
    rw [loweredVel_def, fundamentalMatrix_elgendi a hf hy, Fin.sum_univ_succ,
      firstVelDerivSqrtAbs_succ hϕy.ne' i, Real.sign_of_pos hϕy, one_mul]
    simp only [Matrix.smul_apply, smul_eq_mul, elgendiReducedMetric, of_apply, Fin.cases_zero,
      Fin.cases_succ]
    have ha1 := sum_spatialQuadMatrix_mul_spatial hϕy i
    let s := unicornSignedRoot ϕ y; let D := a * y 0 + s
    let E := f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / D)
    let γ := 2 * (a * y 0) * s / D ^ 2 * unicornSpatialGrad ϕ y i
    rw [show ∑ j : Fin 3, E * (spatialQuadMatrix ϕ i j - γ * unicornSpatialGrad ϕ y j) *
        y j.succ = E * (s * unicornSpatialGrad ϕ y i) - E * γ * s from by
      simp only [Fin.sum_univ_three] at ha1 hC1 ⊢; linear_combination E * ha1 - E * γ * hC1]
    dsimp only [E, γ, s, D]; field_simp [hD]; ring
  rw [landsbergCurvature_def, Fin.sum_univ_succ,
    sprayThirdVelDeriv_elgendi_zero ha hf_diff hf hϕ hy μ ν σ, mul_zero, zero_add,
    show ∑ i : Fin 3, loweredVel (elgendiAlphaBetaMetric a f ϕ) x y i.succ *
        sprayThirdVelDeriv (elgendiAlphaBetaMetric a f ϕ) x y i.succ μ ν σ =
      (f (x 0) ^ 2 * Real.exp (2 * (a * y 0) / (a * y 0 + unicornSignedRoot ϕ y)) *
        unicornSignedRoot ϕ y * (2 / a * (deriv f (x 0) / f (x 0)))) *
        ∑ i : Fin 3, firstVelDerivSqrtAbs ϕ y i.succ *
          (thirdVelDerivSqrtAbs ϕ y μ ν σ * y i.succ + unicornSymmDeltaHessian ϕ y i μ ν σ)
      from by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
        rw [hlow i, sprayThirdVelDeriv_elgendi_succ ha hf_diff hf hϕ hy i μ ν σ]; ring,
    sum_firstVelDerivSqrtAbs_mul_third_deriv_term_eq_zero hϕy.ne', mul_zero, mul_zero]

/-- Elgendi's `(α, β)`-metric is Landsberg on `elgendiSmoothDomain a ϕ` (Sec. 4.1, line 295). -/
theorem isLandsbergAt_elgendiAlphaBetaMetric {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    IsLandsbergAt (elgendiAlphaBetaMetric a f ϕ) x y :=
  isLandsbergAt_iff.mpr (landsbergCurvature_elgendiAlphaBetaMetric_eq_zero ha hf_diff hf hϕ hy)

/-- Sharp Berwald equivalence for `elgendiAlphaBetaMetric` on `elgendiSmoothDomain a ϕ`. -/
theorem isBerwaldAt_elgendiAlphaBetaMetric_iff {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    IsBerwaldAt (elgendiAlphaBetaMetric a f ϕ) x y ↔ deriv f (x 0) = 0 := by
  have hϕy := (mem_elgendiSmoothDomain_iff.mp hy).1.ne'
  refine ⟨fun hB ↦ by_contra fun hderiv ↦ ?_, fun h0 ↦ ?_⟩
  · obtain ⟨k, l, hkl⟩ := exists_secondVelDerivSqrtAbs_ne_zero hϕ hϕy
    have htr : ∑ i : Fin 3,
        sprayThirdVelDeriv (elgendiAlphaBetaMetric a f ϕ) x y i.succ i.succ k.succ l.succ =
        (2 / a * (deriv f (x 0) / f (x 0))) * (4 * secondVelDerivSqrtAbs ϕ y k.succ l.succ) := by
      rw [← sum_trace_third_deriv_term_eq_four_mul hϕy k l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦
        sprayThirdVelDeriv_elgendi_succ ha hf_diff hf hϕ hy i i.succ k.succ l.succ
    simp only [isBerwaldAt_iff.mp hB, Finset.sum_const_zero] at htr
    exact mul_ne_zero (mul_ne_zero (div_ne_zero two_ne_zero ha) (div_ne_zero hderiv hf.ne'))
      (mul_ne_zero (by norm_num) hkl) htr.symm
  · rw [isBerwaldAt_iff]; intro ρ μ ν σ
    refine Fin.cases (sprayThirdVelDeriv_elgendi_zero ha hf_diff hf hϕ hy μ ν σ) (fun i ↦ ?_) ρ
    rw [sprayThirdVelDeriv_elgendi_succ ha hf_diff hf hϕ hy i μ ν σ, h0, zero_div, mul_zero,
      zero_mul]

/-- Sharp unicorn equivalence for `elgendiAlphaBetaMetric` on `elgendiSmoothDomain a ϕ`. -/
theorem isUnicornAt_elgendiAlphaBetaMetric_iff {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    IsUnicornAt (elgendiAlphaBetaMetric a f ϕ) x y ↔ deriv f (x 0) ≠ 0 := by
  rw [isUnicornAt_iff, isBerwaldAt_elgendiAlphaBetaMetric_iff ha hf_diff hf hϕ hy]
  exact and_iff_right (isLandsbergAt_elgendiAlphaBetaMetric ha hf_diff hf hϕ hy)

/-- **Elgendi's Unicorn Theorem** (Sec. 4.1, lines 295--296): when `deriv f (x 0) ≠ 0`,
`elgendiAlphaBetaMetric a f ϕ` is Landsberg and non-Berwald on `elgendiSmoothDomain a ϕ`. -/
theorem isUnicornAt_elgendiAlphaBetaMetric {a : ℝ} {f : ℝ → ℝ}
    {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)} {x y : EuclideanSpace ℝ (Fin 4)}
    (ha : a ≠ 0) (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hderiv : deriv f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain a ϕ) :
    IsUnicornAt (elgendiAlphaBetaMetric a f ϕ) x y :=
  (isUnicornAt_elgendiAlphaBetaMetric_iff ha hf_diff hf hϕ hy).mpr hderiv

private lemma sprayThirdVelDeriv_and_loweredVel_congr {F₁ F₂ : EuclideanSpace ℝ (Fin 4) →
    EuclideanSpace ℝ (Fin 4) → ℝ} {x y : EuclideanSpace ℝ (Fin 4)}
    (hF : (fun p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) ↦ F₁ p.1 p.2) =ᶠ[𝓝 (x, y)]
      fun p ↦ F₂ p.1 p.2) :
    (∀ ρ μ ν σ : Fin 4, sprayThirdVelDeriv F₁ x y ρ μ ν σ = sprayThirdVelDeriv F₂ x y ρ μ ν σ) ∧
      (∀ ρ : Fin 4, loweredVel F₁ x y ρ = loweredVel F₂ x y ρ) := by
  obtain ⟨U, hU, hUo, hxy⟩ := mem_nhds_iff.mp hF
  obtain ⟨P, Q, hPo, hQo, hxP, hyQ, hPQU⟩ := isOpen_prod_iff.mp hUo x y hxy
  have hPQ : ∀ z ∈ P, ∀ w ∈ Q, F₁ z w = F₂ z w := fun z hz w hw ↦ hU (hPQU (mk_mem_prod hz hw))
  have hhalf_w : ∀ z ∈ P, ∀ w ∈ Q,
      FinslerGeometry.halfSq (F₁ z) =ᶠ[𝓝 w] FinslerGeometry.halfSq (F₂ z) := fun z hz w hw ↦
    Filter.Eventually.mono (hQo.mem_nhds hw) fun w' hw' ↦ by
      simp only [FinslerGeometry.halfSq_apply, hPQ z hz w' hw']
  have hfm : ∀ z ∈ P, ∀ w ∈ Q,
      FinslerGeometry.fundamentalMatrix (F₁ z) w = FinslerGeometry.fundamentalMatrix (F₂ z) w :=
    fun z hz w hw ↦ by
      have hf1 : fderiv ℝ (FinslerGeometry.halfSq (F₁ z)) =ᶠ[𝓝 w]
          fderiv ℝ (FinslerGeometry.halfSq (F₂ z)) :=
        Filter.Eventually.mono (hQo.mem_nhds hw) fun w' hw' ↦ (hhalf_w z hz w' hw').fderiv_eq
      ext α β; simp only [FinslerGeometry.fundamentalMatrix_apply,
        FinslerGeometry.fundamentalTensor_apply, hf1.fderiv_eq]
  have hspray : ∀ w ∈ Q, geodesicSpray F₁ x w = geodesicSpray F₂ x w := fun w hw ↦ by
    have hpos : (fun z ↦ FinslerGeometry.halfSq (F₁ z) w) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.halfSq (F₂ z) w :=
      Filter.Eventually.mono (hPo.mem_nhds hxP) fun z hz ↦ by
        simp only [FinslerGeometry.halfSq_apply, hPQ z hz w hw]
    have hvel : (fun z ↦ FinslerGeometry.velDerivHalfSq F₁ z w) =ᶠ[𝓝 x]
        fun z ↦ FinslerGeometry.velDerivHalfSq F₂ z w :=
      Filter.Eventually.mono (hPo.mem_nhds hxP) fun z hz ↦ by
        ext v; simp only [FinslerGeometry.velDerivHalfSq_apply, (hhalf_w z hz w hw).fderiv_eq]
    ext μ; rw [geodesicSpray_apply, geodesicSpray_apply, hfm x hxP w hw]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    simp only [FinslerGeometry.sprayRHS_apply, FinslerGeometry.posDerivHalfSq_apply,
      hvel.fderiv_eq, hpos.fderiv_eq]
  refine ⟨fun ρ μ ν σ ↦ ?_, fun ρ ↦ by rw [loweredVel_def, loweredVel_def, hfm x hxP y hyQ]⟩
  have hd1 : ∀ w ∈ Q, coordDerivY (fun z'' w₁ ↦ geodesicSpray F₁ z'' w₁ ρ) σ x w =
      coordDerivY (fun z'' w₁ ↦ geodesicSpray F₂ z'' w₁ ρ) σ x w := fun w hw ↦
    coordDerivY_congr_nhds (Filter.Eventually.mono (hQo.mem_nhds hw) fun w' hw' ↦
      congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v ρ) (hspray w' hw'))
  have hd2 : ∀ w ∈ Q,
      coordDerivY (fun z' w₂ ↦ coordDerivY (fun z'' w₁ ↦ geodesicSpray F₁ z'' w₁ ρ) σ z' w₂)
        ν x w =
      coordDerivY (fun z' w₂ ↦ coordDerivY (fun z'' w₁ ↦ geodesicSpray F₂ z'' w₁ ρ) σ z' w₂)
        ν x w := fun w hw ↦
    coordDerivY_congr_nhds (Filter.Eventually.mono (hQo.mem_nhds hw) fun w' hw' ↦ hd1 w' hw')
  rw [sprayThirdVelDeriv_def, sprayThirdVelDeriv_def]
  exact coordDerivY_congr_nhds (Filter.Eventually.mono (hQo.mem_nhds hyQ) fun w hw ↦ hd2 w hw)

private lemma elgendiUnicorn_congr_alphaBeta {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hy : y ∈ elgendiSmoothDomain 1 ϕ) :
    (∀ ρ μ ν σ : Fin 4,
      sprayThirdVelDeriv (elgendiUnicornMetric f ϕ) x y ρ μ ν σ =
        sprayThirdVelDeriv (elgendiAlphaBetaMetric 1 f ϕ) x y ρ μ ν σ) ∧
      (∀ ρ : Fin 4,
        loweredVel (elgendiUnicornMetric f ϕ) x y ρ =
          loweredVel (elgendiAlphaBetaMetric 1 f ϕ) x y ρ) := by
  have hf_ev : ∀ᶠ z : EuclideanSpace ℝ (Fin 4) in 𝓝 x, 0 < f (z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.continuousAt.tendsto.eventually
      (hf_diff.continuousAt.eventually (lt_mem_nhds hf))
  refine sprayThirdVelDeriv_and_loweredVel_congr ?_
  filter_upwards [hf_ev.prod_nhds ((isOpen_elgendiSmoothDomain 1 ϕ).mem_nhds hy)] with p hp
  exact (elgendiAlphaBetaMetric_one_eq f ϕ p.1 p.2 hp.1
    (mem_elgendiSmoothDomain_iff.mp hp.2).1.le
    (by simpa only [one_mul] using (mem_elgendiSmoothDomain_iff.mp hp.2).2)).symm

/-- Specialization at `a = 1`: `elgendiUnicornMetric` (Eq. (17)) is Landsberg on
`elgendiSmoothDomain 1 ϕ`. -/
theorem isLandsbergAt_elgendiUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain 1 ϕ) :
    IsLandsbergAt (elgendiUnicornMetric f ϕ) x y := by
  obtain ⟨h3, hlow⟩ := elgendiUnicorn_congr_alphaBeta hf_diff hf hy
  rw [isLandsbergAt_iff]; intro μ ν σ
  rw [landsbergCurvature_def, ← landsbergCurvature_elgendiAlphaBetaMetric_eq_zero one_ne_zero
    hf_diff hf hϕ hy μ ν σ, landsbergCurvature_def]; simp_rw [h3, hlow]

/-- Specialization at `a = 1`: when `deriv f (x 0) ≠ 0`, `elgendiUnicornMetric` (Eq. (17)) is a
unicorn metric on `elgendiSmoothDomain 1 ϕ` (Sec. 4.1, lines 295--302). -/
theorem isUnicornAt_elgendiUnicornMetric {f : ℝ → ℝ} {ϕ : QuadraticForm ℝ (Fin 3 → ℝ)}
    {x y : EuclideanSpace ℝ (Fin 4)} (hf_diff : DifferentiableAt ℝ f (x 0)) (hf : 0 < f (x 0))
    (hderiv : deriv f (x 0) ≠ 0) (hϕ : ϕ.Nondegenerate) (hy : y ∈ elgendiSmoothDomain 1 ϕ) :
    IsUnicornAt (elgendiUnicornMetric f ϕ) x y := by
  obtain ⟨h3, _⟩ := elgendiUnicorn_congr_alphaBeta hf_diff hf hy
  have hU := isUnicornAt_elgendiAlphaBetaMetric one_ne_zero hf_diff hf hderiv hϕ hy
  refine isUnicornAt_iff.mpr ⟨isLandsbergAt_elgendiUnicornMetric hf_diff hf hϕ hy, fun hB ↦ ?_⟩
  exact (isUnicornAt_iff.mp hU).2 (isBerwaldAt_iff.mpr fun ρ μ ν σ ↦ by
    rw [← h3 ρ μ ν σ, isBerwaldAt_iff.mp hB])

end ElgendiAlphaBetaUnicorn

end Papers.arxiv_2306_00722

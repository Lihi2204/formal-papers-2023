module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08251.OptimalControlExistence
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# Pontryagin Maximum Principle for the HIV/AIDS Optimal Control Problem

This module completes the formalization of Section 8, Theorem 6 of `arXiv:2304.08251v1`
(*Stability analysis and optimal control of an HIV/AIDS epidemic model* by Nouar Chorfi,
Salem Abdelmalek, and Samir Bendoukha).

Using a $C^1$ inverse spline on $(0, \infty)$ to extend the controlled HIV/AIDS vector field
smoothly across $N = 0$ and lifting the Lagrange objective into a 5-dimensional Mayer state space
`WithLp 2 (EuclideanSpace ℝ (Fin 4) × ℝ)`, we apply the nonlinear free-endpoint Pontryagin Maximum
Principle (`Dynamics.pontryagin_maximum_principle_freeEndpoint`) to prove under standard
Lean axioms that any optimal admissible control-state pair $(u^*, x^*)$ admits a unique adjoint
co-state trajectory $\lambda : [0, T] \to \mathbb{R}^4$ satisfying the adjoint ODE system (5.01),
the terminal transversality condition (5.02) $\lambda(T) = 0$, and the explicit box-projected
optimality characterization (5.1)–(5.3) almost everywhere on $[0, T]$.

## Main results

* `Papers.arxiv_2304_08251.optimal_control_necessary_conditions` (Theorem 6, equations
  (5.01)–(5.3))
* `Papers.arxiv_2304_08251.exists_optimal_control_with_adjoint_and_characterization`
  (Combined Lemma 2 + Theorem 6)
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2304_08251

/-! ### Smooth $C^1$ Inverse Spline -/

private noncomputable def smoothInv (c r : ℝ) : ℝ :=
  if c ≤ r then r⁻¹ else c⁻¹ - (r - c) / c ^ 2

private noncomputable def smoothInvDeriv (c r : ℝ) : ℝ :=
  -((max c r) ^ 2)⁻¹

private lemma smoothInv_eq_inv {c r : ℝ} (hr : c ≤ r) : smoothInv c r = r⁻¹ :=
  ite_eq_left_iff.mpr fun h ↦ (h hr).elim

private lemma smoothInvDeriv_eq_of_le {c r : ℝ} (hr : c ≤ r) :
    smoothInvDeriv c r = -(r ^ 2)⁻¹ := by
  simp only [smoothInvDeriv, max_eq_right hr]

private lemma smoothInvDeriv_eq_of_lt {c r : ℝ} (hr : r < c) :
    smoothInvDeriv c r = -(c ^ 2)⁻¹ := by
  simp only [smoothInvDeriv, max_eq_left hr.le]

private lemma hasDerivAt_smoothInv {c : ℝ} (hc : 0 < c) (r : ℝ) :
    HasDerivAt (smoothInv c) (smoothInvDeriv c r) r := by
  rcases lt_trichotomy c r with hlt | rfl | hgt
  · rw [smoothInvDeriv_eq_of_le hlt.le]
    refine (hasDerivAt_inv (hc.trans hlt).ne').congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hlt] with y hy
    exact smoothInv_eq_inv (le_of_lt hy)
  · rw [smoothInvDeriv_eq_of_le le_rfl]
    have hlin : HasDerivAt (fun y : ℝ ↦ c⁻¹ - (y - c) / c ^ 2) (-(c ^ 2)⁻¹) c := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) / c ^ 2) (1 / c ^ 2) c :=
        ((hasDerivAt_id c).sub_const c).div_const (c ^ 2)
      simpa only [zero_sub, one_div] using h1.const_sub c⁻¹
    have hright : HasDerivWithinAt (smoothInv c) (-(c ^ 2)⁻¹) (Ici c) c :=
      (hasDerivAt_inv hc.ne').hasDerivWithinAt.congr (fun _ hy ↦ smoothInv_eq_inv hy)
        (smoothInv_eq_inv le_rfl)
    have hleft : HasDerivWithinAt (smoothInv c) (-(c ^ 2)⁻¹) (Iic c) c := by
      refine hlin.hasDerivWithinAt.congr (fun y hy ↦ ?_) (by simp [smoothInv])
      by_cases hcy : c ≤ y
      · have hyc : y = c := le_antisymm hy hcy
        subst hyc; simp [smoothInv]
      · exact ite_eq_right_iff.mpr fun h ↦ (hcy h).elim
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hasDerivWithinAt_univ.mp hunion
  · rw [smoothInvDeriv_eq_of_lt hgt]
    have hlin : HasDerivAt (fun y : ℝ ↦ c⁻¹ - (y - c) / c ^ 2) (-(c ^ 2)⁻¹) r := by
      have h1 : HasDerivAt (fun y : ℝ ↦ (y - c) / c ^ 2) (1 / c ^ 2) r :=
        ((hasDerivAt_id r).sub_const c).div_const (c ^ 2)
      simpa only [zero_sub, one_div] using h1.const_sub c⁻¹
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hgt] with y hy
    exact ite_eq_right_iff.mpr fun h ↦ (not_le_of_gt hy h).elim

private lemma continuous_smoothInv {c : ℝ} (hc : 0 < c) : Continuous (smoothInv c) :=
  continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_smoothInv hc r).continuousAt

private lemma continuous_smoothInvDeriv {c : ℝ} (hc : 0 < c) :
    Continuous (smoothInvDeriv c) :=
  (((continuous_const.max continuous_id).pow 2).inv₀ fun r ↦
    pow_ne_zero 2 (lt_of_lt_of_le hc (le_max_left c r)).ne').neg

/-! ### Augmented 5D Mayer State Space and Smooth Control Vector Field -/

private abbrev AugState := WithLp 2 (EuclideanSpace ℝ (Fin 4) × ℝ)
private abbrev UBox := {v : Fin 3 → ℝ // v ∈ controlValueBox}

private noncomputable def coordCLM (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma coordCLM_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordCLM i x = x i := rfl

private noncomputable def totalPopCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3

private lemma totalPopCLM_apply (x : EuclideanSpace ℝ (Fin 4)) :
    totalPopCLM x = totalPop x := by
  simp only [totalPopCLM, add_apply, coordCLM_apply, totalPop_apply]

private noncomputable def weightedInfCLM (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (β₁ * c₁) • coordCLM 1 + (β₂ * c₂) • coordCLM 2 + (β₃ * c₃) • coordCLM 3

private lemma weightedInfCLM_apply (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    weightedInfCLM β₁ β₂ β₃ c₁ c₂ c₃ x = weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x := by
  simp only [weightedInfCLM, add_apply, smul_apply, coordCLM_apply, smul_eq_mul,
    weightedInfectious_apply]

private lemma continuous_hivState_local :
    Continuous (fun q : ℝ × ℝ × ℝ × ℝ ↦ hivState q.1 q.2.1 q.2.2.1 q.2.2.2) := by
  have hfn : (fun q : ℝ × ℝ × ℝ × ℝ ↦ hivState q.1 q.2.1 q.2.2.1 q.2.2.2) =
      fun q ↦ (EuclideanSpace.equiv (Fin 4) ℝ).symm ![q.1, q.2.1, q.2.2.1, q.2.2.2] := by
    ext q i
    fin_cases i <;> simp
  rw [hfn]
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
  · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

private noncomputable def augEquiv : AugState ≃L[ℝ] (EuclideanSpace ℝ (Fin 4) × ℝ) :=
  WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 4)) ℝ

private noncomputable def augFst : AugState →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).comp augEquiv.toContinuousLinearMap

private noncomputable def augSnd : AugState →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).comp augEquiv.toContinuousLinearMap

private noncomputable def augInl : EuclideanSpace ℝ (Fin 4) →L[ℝ] AugState :=
  augEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)

private noncomputable def augInr : ℝ →L[ℝ] AugState :=
  augEquiv.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 4)) ℝ)

private lemma augFst_apply (p : AugState) : augFst p = (WithLp.ofLp p).1 := rfl
private lemma augSnd_apply (p : AugState) : augSnd p = (WithLp.ofLp p).2 := rfl
private lemma augInl_apply (x : EuclideanSpace ℝ (Fin 4)) :
    augInl x = WithLp.toLp 2 (x, (0 : ℝ)) := rfl
private lemma augInr_apply (z : ℝ) :
    augInr z = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), z) := rfl

private lemma toLp_eq_augInl_add_augInr (x : EuclideanSpace ℝ (Fin 4)) (z : ℝ) :
    (WithLp.toLp 2 (x, z) : AugState) = augInl x + augInr z := by
  apply WithLp.ofLp_injective
  apply Prod.ext <;> simp [augInl_apply, augInr_apply]

private lemma augFst_augInl (x : EuclideanSpace ℝ (Fin 4)) : augFst (augInl x) = x := rfl
private lemma augFst_augInr (z : ℝ) : augFst (augInr z) = 0 := rfl

private lemma norm_toLp_le (x : EuclideanSpace ℝ (Fin 4)) (z : ℝ) :
    ‖(WithLp.toLp 2 (x, z) : AugState)‖ ≤ ‖x‖ + ‖z‖ := by
  have h1 : ‖augInl x‖ ≤ ‖x‖ := by
    have h : ‖augInl x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [augInl_apply, WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (augInl x), norm_nonneg x]
  have h2 : ‖augInr z‖ ≤ ‖z‖ := by
    have h : ‖augInr z‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [augInr_apply, WithLp.prod_norm_sq_eq_of_L2]; simp
    nlinarith [norm_nonneg (augInr z), norm_nonneg z]
  rw [toLp_eq_augInl_add_augInr]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private noncomputable def smoothInfectionForce (β₁ β₂ β₃ c₁ c₂ c₃ c u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (1 - u₁) * weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x * smoothInv c (totalPop x)

private lemma smoothInfectionForce_eq_of_le (β₁ β₂ β₃ c₁ c₂ c₃ c u₁ : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : c ≤ totalPop x) :
    smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c u₁ x =
      infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x := by
  simp only [smoothInfectionForce, smoothInv_eq_inv hx, infectionForce_apply,
    weightedInfectious_apply, div_eq_mul_inv]

private noncomputable def smoothControlledHivField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) : EuclideanSpace ℝ (Fin 4) :=
  let βm := smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c (u 0) x
  hivState
    (Q₀ - βm * x 0 - μ * x 0)
    (βm * x 0 - (u 1 * θ + μ + δ) * x 1)
    (u 1 * θ * x 1 - (δ + μ + u 2 * π) * x 2)
    (δ * x 1 + δ * x 2 + u 2 * π * x 2 - (α + μ) * x 3)

private lemma smoothControlledHivField_eq_of_le (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c : ℝ)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : c ≤ totalPop x) (u : Fin 3 → ℝ) :
    smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c x u =
      controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ x u := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, smoothControlledHivField,
      controlledHivField_apply_zero, controlledHivField_apply_one, controlledHivField_apply_two,
      controlledHivField_apply_three, hivState_apply_zero, hivState_apply_one,
      hivState_apply_two, hivState_apply_three,
      smoothInfectionForce_eq_of_le β₁ β₂ β₃ c₁ c₂ c₃ c (u 0) hx]

private noncomputable def augField (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c : ℝ)
    (q : AugState × UBox) : AugState :=
  WithLp.toLp 2
    (smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c (augFst q.1) q.2.1,
      controlRunningCost a b₁ b₂ b₃ (augFst q.1) q.2.1)

private noncomputable def smoothInfMulZeroFDeriv (β₁ β₂ β₃ c₁ c₂ c₃ c u₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (1 - u₁) •
    ((weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x * x 0) •
        (smoothInvDeriv c (totalPop x) • totalPopCLM) +
      (smoothInv c (totalPop x)) •
        (weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ x • coordCLM 0 +
          x 0 • weightedInfCLM β₁ β₂ β₃ c₁ c₂ c₃))

private lemma hasFDerivAt_smoothInfMulZero (β₁ β₂ β₃ c₁ c₂ c₃ : ℝ) {c : ℝ} (hc : 0 < c)
    (u₁ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦ smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c u₁ y * y 0)
      (smoothInfMulZeroFDeriv β₁ β₂ β₃ c₁ c₂ c₃ c u₁ x) x := by
  have hW : HasFDerivAt (weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃)
      (weightedInfCLM β₁ β₂ β₃ c₁ c₂ c₃) x := by
    have heq : weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ = weightedInfCLM β₁ β₂ β₃ c₁ c₂ c₃ :=
      funext fun y ↦ (weightedInfCLM_apply β₁ β₂ β₃ c₁ c₂ c₃ y).symm
    rw [heq]; exact (weightedInfCLM β₁ β₂ β₃ c₁ c₂ c₃).hasFDerivAt
  have hx0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) (coordCLM 0) x :=
    (coordCLM 0).hasFDerivAt
  have htot : HasFDerivAt totalPop totalPopCLM x := by
    have heq : totalPop = totalPopCLM := funext fun y ↦ (totalPopCLM_apply y).symm
    rw [heq]; exact totalPopCLM.hasFDerivAt
  have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ smoothInv c (totalPop y))
      (smoothInvDeriv c (totalPop x) • totalPopCLM) x :=
    (hasDerivAt_smoothInv hc (totalPop x)).comp_hasFDerivAt x htot
  have hscaled := ((hW.mul hx0).mul hinv).const_mul (1 - u₁)
  refine (hscaled.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [smoothInfectionForce, Pi.mul_apply]; ring
  · ext v
    simp only [smoothInfMulZeroFDeriv, Pi.mul_apply, smul_apply, add_apply, smul_eq_mul]

private noncomputable def smoothStateFDeriv (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  let dg := smoothInfMulZeroFDeriv β₁ β₂ β₃ c₁ c₂ c₃ c (u 0) x
  ((-dg) - μ • coordCLM 0).smulRight (hivState 1 0 0 0) +
    (dg - (u 1 * θ + μ + δ) • coordCLM 1).smulRight (hivState 0 1 0 0) +
    ((u 1 * θ) • coordCLM 1 - (δ + μ + u 2 * π) • coordCLM 2).smulRight (hivState 0 0 1 0) +
    (δ • coordCLM 1 + (δ + u 2 * π) • coordCLM 2 - (α + μ) • coordCLM 3).smulRight
      (hivState 0 0 0 1)

private noncomputable def augFieldFDeriv (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c : ℝ)
    (q : AugState × UBox) : AugState →L[ℝ] AugState :=
  (augInl.comp (smoothStateFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c (augFst q.1) q.2.1) +
    augInr.comp (a • coordCLM 1)).comp augFst

private lemma hasFDerivAt_controlRunningCost_state (a b₁ b₂ b₃ : ℝ)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ controlRunningCost a b₁ b₂ b₃ y u)
      (a • coordCLM 1) x := by
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) (coordCLM 1) x :=
    (coordCLM 1).hasFDerivAt
  have hsum := (((h1.const_mul a).add (hasFDerivAt_const (b₁ * (u 0) ^ 2) x)).add
    (hasFDerivAt_const (b₂ * (u 1) ^ 2) x)).add (hasFDerivAt_const (b₃ * (u 2) ^ 2) x)
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · simp only [Pi.add_apply, controlRunningCost_apply]
  · ext v; simp

private lemma hasFDerivAt_smoothControlledHivField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ : ℝ) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin 4)) (u : Fin 3 → ℝ) :
    HasFDerivAt (fun y ↦ smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c y u)
      (smoothStateFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c x u) x := by
  have hg := hasFDerivAt_smoothInfMulZero β₁ β₂ β₃ c₁ c₂ c₃ hc (u 0) x
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0) (coordCLM 0) x :=
    (coordCLM 0).hasFDerivAt
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1) (coordCLM 1) x :=
    (coordCLM 1).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 2) (coordCLM 2) x :=
    (coordCLM 2).hasFDerivAt
  have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 3) (coordCLM 3) x :=
    (coordCLM 3).hasFDerivAt
  have hf0 := ((hasFDerivAt_const Q₀ x).sub hg).sub (h0.const_mul μ)
  have hf1 := hg.sub (h1.const_mul (u 1 * θ + μ + δ))
  have hf2 := (h1.const_mul (u 1 * θ)).sub (h2.const_mul (δ + μ + u 2 * π))
  have hf3 := (((h1.const_mul δ).add (h2.const_mul δ)).add
    (h2.const_mul (u 2 * π))).sub (h3.const_mul (α + μ))
  have hcomb := (((hf0.smul_const (hivState 1 0 0 0)).add
    (hf1.smul_const (hivState 0 1 0 0))).add
    (hf2.smul_const (hivState 0 0 1 0))).add
    (hf3.smul_const (hivState 0 0 0 1))
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_fderiv ?_
  · ext i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, smoothControlledHivField,
        Pi.add_apply, Pi.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hivState_apply_zero, hivState_apply_one, hivState_apply_two, hivState_apply_three] <;>
      ring
  · ext v i
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, smoothStateFDeriv,
        add_apply, sub_apply, smul_apply, neg_apply, zero_apply,
        ContinuousLinearMap.smulRight_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        hivState_apply_zero, hivState_apply_one, hivState_apply_two, hivState_apply_three] <;>
      ring

private lemma hasFDerivAt_augField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c)
    (p : AugState) (u : UBox) :
    HasFDerivAt (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      (augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c (p, u)) p := by
  have hstate := (hasFDerivAt_smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ hc
    (augFst p) u.1).comp p augFst.hasFDerivAt
  have hcost := (hasFDerivAt_controlRunningCost_state a b₁ b₂ b₃ (augFst p) u.1).comp
    p augFst.hasFDerivAt
  have htot := (augInl.hasFDerivAt.comp p hstate).add (augInr.hasFDerivAt.comp p hcost)
  refine (htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)).congr_fderiv ?_
  · simp only [augField, Pi.add_apply, Function.comp_apply, toLp_eq_augInl_add_augInr]
  · ext v
    simp [augFieldFDeriv]

private lemma continuous_augField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c) := by
  have hx : Continuous fun q : AugState × UBox ↦ augFst q.1 :=
    augFst.continuous.comp continuous_fst
  have hu : Continuous fun q : AugState × UBox ↦ q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hu0 : Continuous fun q : AugState × UBox ↦ q.2.1 0 := (continuous_apply 0).comp hu
  have hu1 : Continuous fun q : AugState × UBox ↦ q.2.1 1 := (continuous_apply 1).comp hu
  have hu2 : Continuous fun q : AugState × UBox ↦ q.2.1 2 := (continuous_apply 2).comp hu
  have hx0 : Continuous fun q : AugState × UBox ↦ augFst q.1 0 := (coordCLM 0).continuous.comp hx
  have hx1 : Continuous fun q : AugState × UBox ↦ augFst q.1 1 := (coordCLM 1).continuous.comp hx
  have hx2 : Continuous fun q : AugState × UBox ↦ augFst q.1 2 := (coordCLM 2).continuous.comp hx
  have hx3 : Continuous fun q : AugState × UBox ↦ augFst q.1 3 := (coordCLM 3).continuous.comp hx
  have hW : Continuous fun q : AugState × UBox ↦
      weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (augFst q.1) :=
    (continuous_weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃).comp hx
  have hS : Continuous fun q : AugState × UBox ↦ smoothInv c (totalPop (augFst q.1)) :=
    (continuous_smoothInv hc).comp (continuous_totalPop.comp hx)
  have hβm : Continuous fun q : AugState × UBox ↦
      smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1) :=
    ((continuous_const.sub hu0).mul hW).mul hS
  have hf0 : Continuous fun q : AugState × UBox ↦
      Q₀ - smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1) * augFst q.1 0 -
        μ * augFst q.1 0 :=
    (continuous_const.sub (hβm.mul hx0)).sub (continuous_const.mul hx0)
  have hf1 : Continuous fun q : AugState × UBox ↦
      smoothInfectionForce β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1) * augFst q.1 0 -
        (q.2.1 1 * θ + μ + δ) * augFst q.1 1 :=
    (hβm.mul hx0).sub
      ((((hu1.mul continuous_const).add continuous_const).add continuous_const).mul hx1)
  have hf2 : Continuous fun q : AugState × UBox ↦
      q.2.1 1 * θ * augFst q.1 1 - (δ + μ + q.2.1 2 * π) * augFst q.1 2 :=
    ((hu1.mul continuous_const).mul hx1).sub
      ((continuous_const.add (hu2.mul continuous_const)).mul hx2)
  have hf3 : Continuous fun q : AugState × UBox ↦
      δ * augFst q.1 1 + δ * augFst q.1 2 + q.2.1 2 * π * augFst q.1 2 -
        (α + μ) * augFst q.1 3 :=
    (((continuous_const.mul hx1).add (continuous_const.mul hx2)).add
      ((hu2.mul continuous_const).mul hx2)).sub (continuous_const.mul hx3)
  have hstate : Continuous fun q : AugState × UBox ↦
      smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c (augFst q.1) q.2.1 :=
    continuous_hivState_local.comp (hf0.prodMk (hf1.prodMk (hf2.prodMk hf3)))
  have hcost : Continuous fun q : AugState × UBox ↦
      controlRunningCost a b₁ b₂ b₃ (augFst q.1) q.2.1 := by
    have heq : (fun q : AugState × UBox ↦ controlRunningCost a b₁ b₂ b₃ (augFst q.1) q.2.1) =
        fun q ↦ a * augFst q.1 1 + b₁ * (q.2.1 0) ^ 2 + b₂ * (q.2.1 1) ^ 2 +
          b₃ * (q.2.1 2) ^ 2 :=
      funext fun q ↦ controlRunningCost_apply _ _ _ _ _ _
    rw [heq]
    exact (((continuous_const.mul hx1).add (continuous_const.mul (hu0.pow 2))).add
      (continuous_const.mul (hu1.pow 2))).add (continuous_const.mul (hu2.pow 2))
  have htot : augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c =
      fun q ↦ augInl (smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c
        (augFst q.1) q.2.1) + augInr (controlRunningCost a b₁ b₂ b₃ (augFst q.1) q.2.1) :=
    funext fun q ↦ toLp_eq_augInl_add_augInr _ _
  rw [htot]
  exact (augInl.continuous.comp hstate).add (augInr.continuous.comp hcost)

private lemma continuous_augFieldFDeriv
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c) := by
  have hx : Continuous fun q : AugState × UBox ↦ augFst q.1 :=
    augFst.continuous.comp continuous_fst
  have hu : Continuous fun q : AugState × UBox ↦ q.2.1 :=
    continuous_subtype_val.comp continuous_snd
  have hu0 : Continuous fun q : AugState × UBox ↦ q.2.1 0 := (continuous_apply 0).comp hu
  have hu1 : Continuous fun q : AugState × UBox ↦ q.2.1 1 := (continuous_apply 1).comp hu
  have hu2 : Continuous fun q : AugState × UBox ↦ q.2.1 2 := (continuous_apply 2).comp hu
  have hx0 : Continuous fun q : AugState × UBox ↦ augFst q.1 0 := (coordCLM 0).continuous.comp hx
  have hW : Continuous fun q : AugState × UBox ↦
      weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃ (augFst q.1) :=
    (continuous_weightedInfectious β₁ β₂ β₃ c₁ c₂ c₃).comp hx
  have hS : Continuous fun q : AugState × UBox ↦ smoothInv c (totalPop (augFst q.1)) :=
    (continuous_smoothInv hc).comp (continuous_totalPop.comp hx)
  have hSd : Continuous fun q : AugState × UBox ↦ smoothInvDeriv c (totalPop (augFst q.1)) :=
    (continuous_smoothInvDeriv hc).comp (continuous_totalPop.comp hx)
  have hdg : Continuous fun q : AugState × UBox ↦
      smoothInfMulZeroFDeriv β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1) :=
    (continuous_const.sub hu0).smul
      (((hW.mul hx0).smul (hSd.smul continuous_const)).add
        (hS.smul ((hW.smul continuous_const).add (hx0.smul continuous_const))))
  let smulR := fun e : EuclideanSpace ℝ (Fin 4) ↦
    (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4))).flip e
  have h0 : Continuous fun q : AugState × UBox ↦
      ((-smoothInfMulZeroFDeriv β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1)) -
        μ • coordCLM 0).smulRight (hivState 1 0 0 0) :=
    (smulR (hivState 1 0 0 0)).continuous.comp (hdg.neg.sub continuous_const)
  have h1 : Continuous fun q : AugState × UBox ↦
      (smoothInfMulZeroFDeriv β₁ β₂ β₃ c₁ c₂ c₃ c (q.2.1 0) (augFst q.1) -
        (q.2.1 1 * θ + μ + δ) • coordCLM 1).smulRight (hivState 0 1 0 0) :=
    (smulR (hivState 0 1 0 0)).continuous.comp
      (hdg.sub ((((hu1.mul continuous_const).add continuous_const).add continuous_const).smul
        continuous_const))
  have h2 : Continuous fun q : AugState × UBox ↦
      ((q.2.1 1 * θ) • coordCLM 1 -
        (δ + μ + q.2.1 2 * π) • coordCLM 2).smulRight (hivState 0 0 1 0) :=
    (smulR (hivState 0 0 1 0)).continuous.comp
      (((hu1.mul continuous_const).smul continuous_const).sub
        ((continuous_const.add (hu2.mul continuous_const)).smul continuous_const))
  have h3 : Continuous fun q : AugState × UBox ↦
      (δ • coordCLM 1 + (δ + q.2.1 2 * π) • coordCLM 2 -
        (α + μ) • coordCLM 3).smulRight (hivState 0 0 0 1) :=
    (smulR (hivState 0 0 0 1)).continuous.comp
      ((continuous_const.add
        ((continuous_const.add (hu2.mul continuous_const)).smul continuous_const)).sub
        continuous_const)
  have hstate : Continuous fun q : AugState × UBox ↦
      smoothStateFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c (augFst q.1) q.2.1 :=
    ((h0.add h1).add h2).add h3
  have hcompL : Continuous
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) ↦ augInl.comp L) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 4))
      (EuclideanSpace ℝ (Fin 4)) AugState augInl).continuous
  have hcompR : Continuous
      (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] AugState ↦ L.comp augFst) :=
    ((ContinuousLinearMap.compL ℝ AugState (EuclideanSpace ℝ (Fin 4)) AugState).flip
      augFst).continuous
  exact hcompR.comp ((hcompL.comp hstate).add continuous_const)

private lemma contDiff_augField_state
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c) (u : UBox) :
    ContDiff ℝ 1
      (fun p : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (p, u)) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p ↦ (hasFDerivAt_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc p u
    ).differentiableAt, ?_⟩
  have heq : fderiv ℝ
      (fun p : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (p, u)) =
      fun p ↦ augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c (p, u) :=
    funext fun p ↦ (hasFDerivAt_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc p u).fderiv
  rw [heq]
  exact (continuous_augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hc).comp
    (continuous_id.prodMk continuous_const)

private lemma continuous_fderiv_augField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c) :
    Continuous (fun q : AugState × UBox ↦
      fderiv ℝ (fun p ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (p, q.2)) q.1) := by
  have heq : (fun q : AugState × UBox ↦
      fderiv ℝ (fun p ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (p, q.2)) q.1) =
      augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c :=
    funext fun q ↦
      (hasFDerivAt_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc q.1 q.2).fderiv
  rw [heq]
  exact continuous_augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hc

/-! ### Adjoint Computation on the Augmented Space -/

private lemma augSnd_adjoint_fderiv_augField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c)
    (p w : AugState) (u : UBox) :
    augSnd ((fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      p).adjoint w) = 0 := by
  have hfd := (hasFDerivAt_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc p u).fderiv
  have h0 : fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u)) p
      (augInr 1) = 0 := by
    rw [hfd]; simp [augFieldFDeriv, augFst_augInr]
  have hinner : inner ℝ ((fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      p).adjoint w) (augInr 1) = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_right]
  rw [augInr_apply, WithLp.prod_inner_apply] at hinner
  rw [augSnd_apply]
  simpa only [inner_zero_right, zero_add, RCLike.inner_apply, conj_trivial, one_mul] using hinner

private lemma augFst_adjoint_fderiv_augField_eq_adjointVectorField
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c : ℝ} (hc : 0 < c)
    {p w : AugState} (hx : c < totalPop (augFst p)) (hw2 : augSnd w = -1) (u : UBox) :
    augFst ((fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      p).adjoint w) =
      adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (augFst p) (-augFst w) u.1 := by
  let x := augFst p
  let lam := -augFst w
  have hN : totalPop x ≠ 0 := (hc.trans hx).ne'
  refine ext_inner_right ℝ fun h ↦ ?_
  have hL : inner ℝ (augFst ((fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      p).adjoint w)) h =
      inner ℝ ((fderiv ℝ
      (fun q : AugState ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u))
      p).adjoint w) (augInl h) := by
    rw [augInl_apply, WithLp.prod_inner_apply]; simp [augFst_apply]
  rw [hL, ContinuousLinearMap.adjoint_inner_left]
  have hfd_aug := hasFDerivAt_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc p u
  have hfd_state := hasFDerivAt_smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ hc x u.1
  have hcost_x := hasFDerivAt_controlRunningCost_state a b₁ b₂ b₃ x u.1
  have hham_smooth : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        controlRunningCost a b₁ b₂ b₃ y u.1 +
          inner ℝ lam (smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c y u.1))
      (a • coordCLM 1 +
        (innerSL ℝ lam).comp (smoothStateFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c x u.1)) x :=
    hcost_x.add ((innerSL ℝ lam).hasFDerivAt.comp x hfd_state)
  have hham_eq_ev :
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        controlRunningCost a b₁ b₂ b₃ y u.1 +
          inner ℝ lam (smoothControlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c y u.1))
        =ᶠ[𝓝 x]
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ y lam u.1) := by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 4) | c < totalPop y} :=
      isOpen_lt continuous_const continuous_totalPop
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [smoothControlledHivField_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ _ (le_of_lt hy) u.1,
      controlHamiltonian_def, Dynamics.pontryaginHamiltonian_apply, real_inner_comm]
  have hham_grad := hasGradientAt_iff_hasFDerivAt.mp
    (hasGradientAt_controlHamiltonian_state_eq_neg_adjointVectorField
      Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hN lam u.1)
  have hfd_eq := (hham_smooth.congr_of_eventuallyEq hham_eq_ev.symm).unique hham_grad
  have hval := congrArg (fun L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ ↦ L h) hfd_eq
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, inner_neg_left] at hval
  rw [hfd_aug.fderiv]
  have happly : augFieldFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a c (p, u) (augInl h) =
      WithLp.toLp 2 (smoothStateFDeriv β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ c x u.1 h,
        (a • coordCLM 1) h) := by
    rw [toLp_eq_augInl_add_augInr]
    simp only [augFieldFDeriv, ContinuousLinearMap.comp_apply, add_apply, augFst_augInl, x]
  rw [happly, WithLp.prod_inner_apply]
  have hw1 : (WithLp.ofLp w).1 = -lam := by simp [lam, augFst_apply]
  have hw2' : (WithLp.ofLp w).2 = -1 := hw2
  rw [hw1, hw2', inner_neg_left, RCLike.inner_apply, conj_trivial]
  linarith

private lemma gradient_augSnd (p : AugState) :
    gradient augSnd p = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ)) := by
  have hg : HasGradientAt augSnd (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), (1 : ℝ))) p := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine augSnd.hasFDerivAt.congr_fderiv ?_
    ext v
    simp only [InnerProductSpace.toDual_apply_apply, WithLp.prod_inner_apply, inner_zero_left,
      zero_add, RCLike.inner_apply, conj_trivial, mul_one, augSnd_apply]
  exact hg.gradient

private lemma continuous_clm_adjoint_augState :
    Continuous
      (ContinuousLinearMap.adjoint : (AugState →L[ℝ] AugState) → (AugState →L[ℝ] AugState)) :=
  ContinuousLinearMap.adjoint.isometry.continuous

private lemma intervalIntegrable_clm_comp_apply
    {T : ℝ} {A : AugState × UBox → (AugState →L[ℝ] AugState)}
    (hA : Continuous A)
    {y p : ℝ → AugState} {u : ℝ → UBox}
    (hy : ContinuousOn y (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable (fun s ↦ A (y s, u s) (p s)) volume t T := by
  have : CompactSpace UBox :=
    isCompact_iff_compactSpace.mp (flemingRishel_C2_convex_compact_closed 0).2.1
  have hpair : AEStronglyMeasurable (fun s ↦ (y s, u s)) (volume.restrict (Icc 0 T)) :=
    (hy.aestronglyMeasurable measurableSet_Icc).prodMk hu
  have hL_meas : AEStronglyMeasurable (fun s ↦ A (y s, u s)) (volume.restrict (Icc 0 T)) :=
    hA.comp_aestronglyMeasurable hpair
  have h_meas : AEStronglyMeasurable (fun s ↦ A (y s, u s) (p s)) (volume.restrict (Icc 0 T)) :=
    (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := AugState)
      (F := AugState)).continuous.comp_aestronglyMeasurable
      (hL_meas.prodMk (hp.aestronglyMeasurable measurableSet_Icc))
  have hcomp : IsCompact ((y '' Icc 0 T) ×ˢ (univ : Set UBox)) :=
    (isCompact_Icc.image_of_continuousOn hy).prod isCompact_univ
  obtain ⟨C_L, hC_L⟩ := hcomp.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨C_p, hC_p⟩ := isCompact_Icc.exists_bound_of_continuousOn hp
  have hint_all : IntegrableOn (fun s ↦ A (y s, u s) (p s)) (Icc 0 T) := by
    refine IntegrableOn.of_bound measure_Icc_lt_top h_meas (max 0 C_L * max 0 C_p) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have h1 : ‖A (y s, u s)‖ ≤ max 0 C_L :=
      (hC_L (y s, u s) ⟨mem_image_of_mem _ hs, mem_univ _⟩).trans (le_max_right 0 C_L)
    have h2 : ‖p s‖ ≤ max 0 C_p := (hC_p s hs).trans (le_max_right 0 C_p)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul h1 h2 (norm_nonneg _) (le_max_left 0 C_L))
  intro t ht
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
    (hint_all.mono_set (Icc_subset_Icc_left ht.1))

private lemma intervalIntegrable_augAdjoint
    (Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ : ℝ) {c T : ℝ} (hc : 0 < c)
    {y p : ℝ → AugState} {u : ℝ → UBox}
    (hy : ContinuousOn y (Icc 0 T)) (hp : ContinuousOn p (Icc 0 T))
    (hu : AEStronglyMeasurable u (volume.restrict (Icc 0 T))) :
    ∀ t ∈ Icc 0 T, IntervalIntegrable
      (fun s ↦ (fderiv ℝ
        (fun q ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (q, u s)) (y s)).adjoint
        (p s)) volume t T :=
  intervalIntegrable_clm_comp_apply
    (A := fun q ↦ (fderiv ℝ
      (fun z ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (z, q.2)) q.1).adjoint)
    (continuous_clm_adjoint_augState.comp
      (continuous_fderiv_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc))
    hy hp hu

private theorem pontryagin_maximum_principle_freeEndpoint_bounded
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Type*} [TopologicalSpace U] [CompactSpace U]
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {f : E × U → E}
    (hf_cont : Continuous f)
    (hf_cd : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f (x, u)))
    (hf_df : Continuous (fun p : E × U ↦ fderiv ℝ (fun x ↦ f (x, p.2)) p.1))
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (x₀ : E) (u_bar : Dynamics.EkelandControl 0 T U)
    (traj : Dynamics.EkelandControl 0 T U → ℝ → E)
    (htraj_cont : ∀ u : Dynamics.EkelandControl 0 T U, ContinuousOn (traj u) (Icc 0 T))
    (htraj_sol : ∀ u : Dynamics.EkelandControl 0 T U, ∀ t ∈ Icc 0 T,
      traj u t = x₀ + ∫ s in (0 : ℝ)..t, f (traj u s, u.rep s))
    (htraj_bd : ∀ u : Dynamics.EkelandControl 0 T U, ∀ t ∈ Icc 0 T, ‖traj u t‖ < R)
    (h_opt : ∀ u : Dynamics.EkelandControl 0 T U, Φ (traj u_bar T) ≤ Φ (traj u T)) :
    ∃ p : ℝ → E, AbsolutelyContinuousOnInterval p 0 T ∧
      p T = -gradient Φ (traj u_bar T) ∧
      (∀ t ∈ Icc 0 T,
        p t = p T + ∫ s in t..T,
          (fderiv ℝ (fun y ↦ f (y, u_bar.rep s)) (traj u_bar s)).adjoint (p s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v : U,
        inner ℝ (p t) (f (traj u_bar t, v)) ≤
          inner ℝ (p t) (f (traj u_bar t, u_bar.rep t))) := by
  let b : ContDiffBump (0 : E) := ⟨R, R + 1, hR, lt_add_one R⟩
  let f_cut : E × U → E := fun q ↦ b q.1 • f q
  have hf_cut_cont : Continuous f_cut := (b.continuous.comp continuous_fst).smul hf_cont
  have hf_cut_cd : ∀ u : U, ContDiff ℝ 1 (fun x ↦ f_cut (x, u)) :=
    fun u ↦ (b.contDiff (n := 1)).smul (hf_cd u)
  have hf_cut_fderiv : ∀ x u,
      fderiv ℝ (fun y ↦ f_cut (y, u)) x =
        b x • fderiv ℝ (fun y ↦ f (y, u)) x + (fderiv ℝ b x).smulRight (f (x, u)) := by
    intro x u
    have hb_d : HasFDerivAt b (fderiv ℝ b x) x :=
      ((b.contDiff (n := 1)).differentiable one_ne_zero x).hasFDerivAt
    have hf_d : HasFDerivAt (fun y ↦ f (y, u)) (fderiv ℝ (fun y ↦ f (y, u)) x) x :=
      ((hf_cd u).differentiable one_ne_zero x).hasFDerivAt
    exact (hb_d.smul hf_d).fderiv
  have hf_cut_df : Continuous (fun q : E × U ↦ fderiv ℝ (fun y ↦ f_cut (y, q.2)) q.1) := by
    have hfun : (fun q : E × U ↦ fderiv ℝ (fun y ↦ f_cut (y, q.2)) q.1) =
        fun q ↦ b q.1 • fderiv ℝ (fun y ↦ f (y, q.2)) q.1 +
          (fderiv ℝ b q.1).smulRight (f q) :=
      funext fun q ↦ hf_cut_fderiv q.1 q.2
    rw [hfun]
    have hb_df : Continuous (fun x : E ↦ fderiv ℝ b x) :=
      (b.contDiff (n := 1)).continuous_fderiv one_ne_zero
    exact ((b.continuous.comp continuous_fst).smul hf_df).add
      ((ContinuousLinearMap.smulRightL ℝ E E).continuous₂.comp
        ((hb_df.comp continuous_fst).prodMk hf_cont))
  have hK : IsCompact (Metric.closedBall (0 : E) (R + 1) ×ˢ (univ : Set U)) :=
    (isCompact_closedBall (0 : E) (R + 1)).prod isCompact_univ
  obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hf_cut_cont.continuousOn
  obtain ⟨L₀, hL₀⟩ := hK.exists_bound_of_continuousOn hf_cut_df.continuousOn
  have hf_cut_reg : Dynamics.IsRegularControlField f_cut (max 0 M₀) (max 0 L₀) := by
    refine ⟨le_max_left _ _, le_max_left _ _, hf_cut_cont, hf_cut_cd, hf_cut_df, ?_, ?_⟩
    · intro x u
      by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
      · exact (hM₀ (x, u) ⟨hx, mem_univ _⟩).trans (le_max_right _ _)
      · have hdist : b.rOut ≤ dist x 0 := by
          simp only [Metric.mem_closedBall, not_le] at hx
          exact hx.le
        have hzero : f_cut (x, u) = 0 := by
          simp only [f_cut, b.zero_of_le_dist hdist, zero_smul]
        rw [hzero, norm_zero]
        exact le_max_left _ _
    · intro x u
      by_cases hx : x ∈ Metric.closedBall (0 : E) (R + 1)
      · exact (hL₀ (x, u) ⟨hx, mem_univ _⟩).trans (le_max_right _ _)
      · have hopen : (Metric.closedBall (0 : E) (R + 1))ᶜ ∈ 𝓝 x :=
          Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx
        have heq : (fun y ↦ f_cut (y, u)) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
          filter_upwards [hopen] with y hy
          simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
          simp only [f_cut, b.zero_of_le_dist hy.le, zero_smul]
        rw [heq.fderiv_eq, fderiv_const_apply, norm_zero]
        exact le_max_left _ _
  have hf_cut_eq_ball : ∀ {x : E} {v : U}, ‖x‖ < R → f_cut (x, v) = f (x, v) := by
    intro x v hx
    have hmem : x ∈ Metric.closedBall (0 : E) b.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.le
    simp only [f_cut, b.one_of_mem_closedBall hmem, one_smul]
  have hf_cut_fderiv_ball : ∀ {x : E} {v : U}, ‖x‖ < R →
      fderiv ℝ (fun y ↦ f_cut (y, v)) x = fderiv ℝ (fun y ↦ f (y, v)) x := by
    intro x v hx
    have hmem : x ∈ Metric.ball (0 : E) b.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      exact hx
    have heq : (fun y ↦ f_cut (y, v)) =ᶠ[𝓝 x] fun y ↦ f (y, v) := by
      filter_upwards [b.eventuallyEq_one_of_mem_ball hmem] with y hy
      simp only [f_cut, Pi.one_apply] at hy ⊢
      rw [hy, one_smul]
    exact heq.fderiv_eq
  have htraj_eq : ∀ u : Dynamics.EkelandControl 0 T U,
      EqOn (traj u) (Dynamics.controlTraj hf_cut_reg hT.le x₀ u) (Icc 0 T) := by
    intro u
    refine Dynamics.eqOn_controlTraj_of_eq_add_intervalIntegral hf_cut_reg hT.le (htraj_cont u) ?_
    intro t ht
    rw [htraj_sol u t ht]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    exact (hf_cut_eq_ball (htraj_bd u s ⟨hs.1, hs.2.trans ht.2⟩)).symm
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  have h_opt' : ∀ u : Dynamics.EkelandControl 0 T U,
      Φ (Dynamics.controlTraj hf_cut_reg hT.le x₀ u_bar T) ≤
        Φ (Dynamics.controlTraj hf_cut_reg hT.le x₀ u T) := by
    intro u
    rw [← htraj_eq u_bar hT_mem, ← htraj_eq u hT_mem]
    exact h_opt u
  obtain ⟨p, hp_ac, hp_T, hp_sol, _, hp_max, _⟩ :=
    Dynamics.pontryagin_maximum_principle_freeEndpoint hT.le hf_cut_reg x₀ u_bar
      ((hΦ.differentiable one_ne_zero) _) h_opt'
  have hp_T' : p T = -gradient Φ (traj u_bar T) := by
    rwa [← htraj_eq u_bar hT_mem] at hp_T
  refine ⟨p, hp_ac, hp_T', ?_, ?_⟩
  · intro t ht
    have hsol := hp_sol t ht
    rw [← hp_T] at hsol
    rw [hsol]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.2] at hs
    have hs_icc : s ∈ Icc 0 T := ⟨ht.1.trans hs.1, hs.2⟩
    rw [Dynamics.controlJacobian_def, ← htraj_eq u_bar hs_icc,
      hf_cut_fderiv_ball (htraj_bd u_bar s hs_icc)]
  · filter_upwards [hp_max, ae_restrict_mem measurableSet_Icc] with t ht_max ht v
    have hle := ht_max v
    rw [← htraj_eq u_bar ht, hf_cut_eq_ball (htraj_bd u_bar t ht),
      hf_cut_eq_ball (htraj_bd u_bar t ht)] at hle
    exact hle

/-! ### Main Theorem 6 (Nonlinear Pontryagin Maximum Principle) -/

/-- **Theorem 6 (Pontryagin Maximum Principle Necessary Conditions for the HIV/AIDS Optimal
Control Problem)**. Under positive recruitment $Q_0 > 0$, positive natural death rate $\mu > 0$,
nonnegative epidemiological rates, $a \ge 0$, positive control weights $b_1, b_2, b_3 > 0$,
positive horizon $T > 0$, and nonnegative initial state $x_0$ with $N(x_0) > 0$, any optimal
admissible control-state pair $(u^*, x^*)$ minimizing the objective functional $J$ over all
admissible pairs solving system (4) admits a unique absolutely continuous adjoint co-state
trajectory $\lambda : [0, T] \to \mathbb{R}^4$ satisfying:
1. the terminal transversality condition $\lambda(T) = 0$,
2. the backward adjoint integral and differential system (5.01) almost everywhere on $[0, T]$, and
3. the explicit box-projected optimality characterization (5.1)–(5.3) almost everywhere on
   $[0, T]$. -/
theorem optimal_control_necessary_conditions
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop x₀)
    {u_star : ℝ → (Fin 3 → ℝ)} (hu_star : u_star ∈ admissibleControlSet T)
    {x_star : ℝ → EuclideanSpace ℝ (Fin 4)}
    (hx_star_cont : ContinuousOn x_star (Icc 0 T))
    (hx_star_pos : ∀ t ∈ Icc 0 T, x_star t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x_star t))
    (hx_star_eq : ∀ t ∈ Icc 0 T, x_star t = x₀ +
      ∫ s in (0 : ℝ)..t,
        controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_star s) (u_star s))
    (h_opt : ∀ u ∈ admissibleControlSet T, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
      ContinuousOn x (Icc 0 T) → x 0 = x₀ →
      (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) →
      (∀ t ∈ Icc 0 T, x t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s)) →
      controlObjective a b₁ b₂ b₃ T x_star u_star ≤ controlObjective a b₁ b₂ b₃ T x u) :
    ∃ lam : ℝ → EuclideanSpace ℝ (Fin 4),
      AbsolutelyContinuousOnInterval lam 0 T ∧
      lam T = 0 ∧
      (∀ t ∈ Icc 0 T,
        lam t = -∫ s in t..T,
          adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (lam s) (u_star s)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt lam
          (adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star t) (lam t) (u_star t)) t) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        u_star t =
          optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ (x_star t) (lam t)) ∧
      ∀ q : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn q (Icc 0 T) →
        (∀ t ∈ Icc 0 T,
          q t = -∫ s in t..T,
            adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (q s) (u_star s)) →
        EqOn q lam (Icc 0 T) := by
  classical
  have : CompactSpace UBox :=
    isCompact_iff_compactSpace.mp (flemingRishel_C2_convex_compact_closed 0).2.1
  let N_min : ℝ := min (totalPop x₀) (Q₀ / (μ + α))
  let N_max : ℝ := max (totalPop x₀) (Q₀ / μ)
  have hN_min_pos : 0 < N_min := lt_min hN₀ (div_pos hQ₀ (by linarith))
  have hN_max_pos : 0 < N_max := lt_of_lt_of_le hN₀ (le_max_left _ _)
  let c : ℝ := N_min / 2
  have hc : 0 < c := half_pos hN_min_pos
  have hc_lt : c < N_min := half_lt_self hN_min_pos
  have hu_adm : ∀ u : Dynamics.EkelandControl 0 T UBox,
      (fun t ↦ (u.rep t).1) ∈ admissibleControlSet T := fun u ↦
    mem_admissibleControlSet_iff.mpr
      ⟨continuous_subtype_val.comp_aestronglyMeasurable u.aestronglyMeasurable_rep,
        fun t _ ↦ mem_controlValueBox_iff.mp (u.rep t).2⟩
  let xOf : Dynamics.EkelandControl 0 T UBox → ℝ → EuclideanSpace ℝ (Fin 4) := fun u ↦
    (existsUnique_controlled_trajectory hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT.le
      hx₀ hN₀ (hu_adm u)).choose
  have hxOf_spec : ∀ u : Dynamics.EkelandControl 0 T UBox,
      AbsolutelyContinuousOnInterval (xOf u) 0 T ∧
      xOf u 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, xOf u t ∈ invariantPopStrip N_min N_max) ∧
      (∀ t ∈ Icc 0 T, xOf u t = x₀ +
        ∫ s in (0 : ℝ)..t,
          controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt (xOf u)
          (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u t) (u.rep t).1) t) ∧
      ∀ y : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn y (Icc 0 T) →
        (∀ t ∈ Icc 0 T, y t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (y t)) →
        (∀ t ∈ Icc 0 T, y t = x₀ +
          ∫ s in (0 : ℝ)..t,
            controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (y s) (u.rep s).1) →
        EqOn y (xOf u) (Icc 0 T) := fun u ↦
    (existsUnique_controlled_trajectory hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ hT.le
      hx₀ hN₀ (hu_adm u)).choose_spec
  have hxOf_cont : ∀ u : Dynamics.EkelandControl 0 T UBox, ContinuousOn (xOf u) (Icc 0 T) :=
    fun u ↦ by simpa only [uIcc_of_le hT.le] using (hxOf_spec u).1.continuousOn
  have hcost_bd : ∀ {x : EuclideanSpace ℝ (Fin 4)} {v : Fin 3 → ℝ},
      x ∈ invariantPopStrip N_min N_max → v ∈ controlValueBox →
      0 ≤ controlRunningCost a b₁ b₂ b₃ x v ∧
        controlRunningCost a b₁ b₂ b₃ x v ≤ a * N_max + b₁ + b₂ + b₃ := by
    intro x v hx hv
    have hx1 := (mem_invariantPopStrip_iff.mp hx).1 1
    have hv' := mem_controlValueBox_iff.mp hv
    rw [controlRunningCost_apply]
    refine ⟨by have := hx1.1; positivity, ?_⟩
    have hax : a * x 1 ≤ a * N_max := mul_le_mul_of_nonneg_left hx1.2 ha
    have h0 : (v 0) ^ 2 ≤ 1 := by nlinarith [(hv' 0).1, (hv' 0).2]
    have h1 : (v 1) ^ 2 ≤ 1 := by nlinarith [(hv' 1).1, (hv' 1).2]
    have h2 : (v 2) ^ 2 ≤ 1 := by nlinarith [(hv' 2).1, (hv' 2).2]
    nlinarith
  have hcost_int : ∀ u : Dynamics.EkelandControl 0 T UBox,
      IntegrableOn (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1) (Icc 0 T) := by
    intro u
    have hu_k : ∀ k : Fin 3,
        AEStronglyMeasurable (fun s ↦ (u.rep s).1 k) (volume.restrict (Icc 0 T)) := fun k ↦
      (continuous_apply k).comp_aestronglyMeasurable
        (mem_admissibleControlSet_iff.mp (hu_adm u)).1
    have hx1 : AEStronglyMeasurable (fun s ↦ xOf u s 1) (volume.restrict (Icc 0 T)) :=
      ((coordCLM 1).continuous.comp_continuousOn (hxOf_cont u)).aestronglyMeasurable
        measurableSet_Icc
    have hm : AEStronglyMeasurable
        (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1)
        (volume.restrict (Icc 0 T)) := by
      have hfn : (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1) =
          fun s ↦ a * xOf u s 1 + b₁ * ((u.rep s).1 0) ^ 2 + b₂ * ((u.rep s).1 1) ^ 2 +
            b₃ * ((u.rep s).1 2) ^ 2 :=
        funext fun s ↦ controlRunningCost_apply _ _ _ _ _ _
      rw [hfn]
      exact (((hx1.const_mul a).add (((hu_k 0).pow 2).const_mul b₁)).add
        (((hu_k 1).pow 2).const_mul b₂)).add (((hu_k 2).pow 2).const_mul b₃)
    refine IntegrableOn.of_bound measure_Icc_lt_top hm (a * N_max + b₁ + b₂ + b₃) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hb := hcost_bd ((hxOf_spec u).2.2.1 s hs) (u.rep s).2
    rw [Real.norm_of_nonneg hb.1]; exact hb.2
  let zOf : Dynamics.EkelandControl 0 T UBox → ℝ → ℝ := fun u t ↦
    ∫ s in (0 : ℝ)..t, controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1
  let traj : Dynamics.EkelandControl 0 T UBox → ℝ → AugState := fun u t ↦
    WithLp.toLp 2 (xOf u t, zOf u t)
  have hzOf_cont : ∀ u : Dynamics.EkelandControl 0 T UBox, ContinuousOn (zOf u) (Icc 0 T) := by
    intro u
    have hint_uIcc : IntegrableOn
        (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1) (uIcc 0 T) := by
      rw [uIcc_of_le hT.le]; exact hcost_int u
    have hcont := intervalIntegral.continuousOn_primitive_interval hint_uIcc
    simpa only [uIcc_of_le hT.le] using hcont
  have htraj_cont : ∀ u : Dynamics.EkelandControl 0 T UBox, ContinuousOn (traj u) (Icc 0 T) :=
    fun u ↦ augEquiv.symm.continuous.comp_continuousOn ((hxOf_cont u).prodMk (hzOf_cont u))
  have hstate_int : ∀ u : Dynamics.EkelandControl 0 T UBox,
      IntegrableOn
        (fun s ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1)
        (Icc 0 T) := by
    intro u
    have hf_cont_c := continuous_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc
    have hpair_meas : AEStronglyMeasurable (fun s ↦ (traj u s, u.rep s))
        (volume.restrict (Icc 0 T)) :=
      ((htraj_cont u).aestronglyMeasurable measurableSet_Icc).prodMk u.aestronglyMeasurable_rep
    have haug_meas : AEStronglyMeasurable
        (fun s ↦ augFst (augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c
          (traj u s, u.rep s))) (volume.restrict (Icc 0 T)) :=
      (augFst.continuous.comp hf_cont_c).comp_aestronglyMeasurable hpair_meas
    have hcongr_ae : (fun s ↦ augFst (augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c
          (traj u s, u.rep s))) =ᵐ[volume.restrict (Icc 0 T)]
        (fun s ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hge : c ≤ totalPop (xOf u s) :=
        hc_lt.le.trans (mem_invariantPopStrip_iff.mp ((hxOf_spec u).2.2.1 s hs)).2.1
      exact smoothControlledHivField_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ _ hge (u.rep s).1
    have hcomp : IsCompact (invariantPopStrip N_min N_max ×ˢ (univ : Set UBox)) :=
      (isCompact_invariantPopStrip N_min N_max).prod isCompact_univ
    have hmap_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 4) × UBox ↦
        augFst (augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c
          (WithLp.toLp 2 (q.1, (0 : ℝ)), q.2))) :=
      (augFst.continuous.comp hf_cont_c).comp
        ((augInl.continuous.comp continuous_fst).prodMk continuous_snd)
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hmap_cont.continuousOn
    refine IntegrableOn.of_bound measure_Icc_lt_top (haug_meas.congr hcongr_ae) (max 0 M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hstrip := (hxOf_spec u).2.2.1 s hs
    have hge : c ≤ totalPop (xOf u s) := hc_lt.le.trans (mem_invariantPopStrip_iff.mp hstrip).2.1
    rw [← smoothControlledHivField_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ _ hge (u.rep s).1]
    exact (hM (xOf u s, u.rep s) ⟨hstrip, mem_univ _⟩).trans (le_max_right 0 M)
  have htraj_sol : ∀ u : Dynamics.EkelandControl 0 T UBox, ∀ t ∈ Icc 0 T,
      traj u t = WithLp.toLp 2 (x₀, (0 : ℝ)) +
        ∫ s in (0 : ℝ)..t,
          augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (traj u s, u.rep s) := by
    intro u t ht
    have hcongr : EqOn
        (fun s ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (traj u s, u.rep s))
        (fun s ↦ augInl (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1) +
          augInr (controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1)) (uIcc 0 t) := by
      intro s hs
      rw [uIcc_of_le ht.1] at hs
      have hge : c ≤ totalPop (xOf u s) :=
        hc_lt.le.trans
          (mem_invariantPopStrip_iff.mp ((hxOf_spec u).2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩)).2.1
      dsimp only [augField, traj]
      rw [toLp_eq_augInl_add_augInr, augFst_apply,
        smoothControlledHivField_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ _ hge (u.rep s).1]
    rw [intervalIntegral.integral_congr hcongr]
    have h1 : IntervalIntegrable
        (fun s ↦ controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1)
        volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hstate_int u).mono_set (Icc_subset_Icc_right ht.2))
    have h2 : IntervalIntegrable
        (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((hcost_int u).mono_set (Icc_subset_Icc_right ht.2))
    have h1' : IntervalIntegrable
        (fun s ↦ augInl (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (xOf u s) (u.rep s).1))
        volume 0 t :=
      ⟨augInl.integrable_comp h1.1, augInl.integrable_comp h1.2⟩
    have h2' : IntervalIntegrable
        (fun s ↦ augInr (controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1)) volume 0 t :=
      ⟨augInr.integrable_comp h2.1, augInr.integrable_comp h2.2⟩
    rw [intervalIntegral.integral_add h1' h2',
      augInl.intervalIntegral_comp_comm h1, augInr.intervalIntegral_comp_comm h2]
    dsimp only [traj, zOf]
    rw [toLp_eq_augInl_add_augInr, toLp_eq_augInl_add_augInr, (hxOf_spec u).2.2.2.1 t ht]
    simp only [map_add, map_zero, add_zero, add_assoc]
  let R : ℝ := 1 + 2 * N_max + T * (a * N_max + b₁ + b₂ + b₃) + 1
  have hR : 0 < R := by positivity
  have htraj_bd : ∀ u : Dynamics.EkelandControl 0 T UBox, ∀ t ∈ Icc 0 T, ‖traj u t‖ < R := by
    intro u t ht
    have hx_norm : ‖xOf u t‖ ≤ 2 * N_max := by
      have hM : 0 ≤ 2 * N_max := by positivity
      rw [← sq_le_sq₀ (norm_nonneg _) hM, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      have hst := (mem_invariantPopStrip_iff.mp ((hxOf_spec u).2.2.1 t ht)).1
      nlinarith [(hst 0).1, (hst 0).2, (hst 1).1, (hst 1).2,
        (hst 2).1, (hst 2).2, (hst 3).1, (hst 3).2]
    have hz_lo : 0 ≤ zOf u t :=
      intervalIntegral.integral_nonneg ht.1 fun s hs ↦
        (hcost_bd ((hxOf_spec u).2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩) (u.rep s).2).1
    have hz_hi : zOf u t ≤ T * (a * N_max + b₁ + b₂ + b₃) := by
      have hint : IntervalIntegrable
          (fun s ↦ controlRunningCost a b₁ b₂ b₃ (xOf u s) (u.rep s).1) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hcost_int u).mono_set (Icc_subset_Icc_right ht.2))
      have hle := intervalIntegral.integral_mono_on ht.1 hint intervalIntegrable_const
        fun s hs ↦ (hcost_bd ((hxOf_spec u).2.2.1 s ⟨hs.1, hs.2.trans ht.2⟩) (u.rep s).2).2
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
    have hz_norm : ‖zOf u t‖ ≤ T * (a * N_max + b₁ + b₂ + b₃) := by
      rw [Real.norm_of_nonneg hz_lo]; exact hz_hi
    have hnorm := norm_toLp_le (xOf u t) (zOf u t)
    dsimp only [traj, R] at hnorm ⊢
    linarith
  have hzero_box : (0 : Fin 3 → ℝ) ∈ controlValueBox :=
    mem_controlValueBox_iff.mpr fun _ ↦ ⟨le_rfl, zero_le_one⟩
  let u_box : ℝ → UBox := fun t ↦
    if ht : t ∈ Icc 0 T then
      ⟨u_star t, mem_controlValueBox_iff.mpr ((mem_admissibleControlSet_iff.mp hu_star).2 t ht)⟩
    else ⟨0, hzero_box⟩
  have hu_box_val_ae : (fun t ↦ (u_box t).1) =ᵐ[volume.restrict (Icc 0 T)] u_star := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    dsimp only [u_box]; split_ifs; rfl
  have hu_box_meas : AEStronglyMeasurable u_box (volume.restrict (Icc 0 T)) := by
    have hval_ae : AEMeasurable (fun t ↦ (u_box t).1) (volume.restrict (Icc 0 T)) :=
      ((mem_admissibleControlSet_iff.mp hu_star).1.aemeasurable).congr hu_box_val_ae.symm
    exact (hval_ae.subtype_mk).aestronglyMeasurable
  let u_bar : Dynamics.EkelandControl 0 T UBox := Dynamics.EkelandControl.mk u_box hu_box_meas
  have hu_bar_ae : (fun t ↦ (u_bar.rep t).1) =ᵐ[volume.restrict (Icc 0 T)] u_star := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae (a := 0) (b := T) u_box hu_box_meas,
      hu_box_val_ae] with t ht1 ht2
    rw [ht1, ht2]
  have hx_bar_eq : EqOn x_star (xOf u_bar) (Icc 0 T) := by
    refine (hxOf_spec u_bar).2.2.2.2.2 x_star hx_star_cont hx_star_pos fun t ht ↦ ?_
    rw [hx_star_eq t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : volume.restrict (uIoc 0 t) ≤ volume.restrict (Icc 0 T) := by
      rw [uIoc_of_le ht.1]
      exact Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) le_rfl
    filter_upwards [ae_imp_of_ae_restrict (ae_mono hsub hu_bar_ae)] with s hs hsm
    rw [hs hsm]
  have hz_bar_T : zOf u_bar T = controlObjective a b₁ b₂ b₃ T x_star u_star := by
    dsimp only [zOf]; rw [controlObjective_def]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : volume.restrict (uIoc 0 T) ≤ volume.restrict (Icc 0 T) := by
      rw [uIoc_of_le hT.le]; exact Measure.restrict_mono Ioc_subset_Icc_self le_rfl
    filter_upwards [ae_imp_of_ae_restrict (ae_mono hsub hu_bar_ae)] with s hs hsm
    have hs_icc : s ∈ Icc 0 T := Ioc_subset_Icc_self (by rwa [uIoc_of_le hT.le] at hsm)
    rw [hs hsm, ← hx_bar_eq hs_icc]
  have h_opt_mayer : ∀ u : Dynamics.EkelandControl 0 T UBox,
      augSnd (traj u_bar T) ≤ augSnd (traj u T) := by
    intro u
    simp only [traj, augSnd_apply, hz_bar_T]
    have hz_eq : zOf u T = controlObjective a b₁ b₂ b₃ T (xOf u) (fun t ↦ (u.rep t).1) :=
      (controlObjective_def _ _ _ _ _ _ _).symm
    rw [hz_eq]
    have hx_pos : ∀ t ∈ Icc 0 T,
        xOf u t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (xOf u t) := fun t ht ↦
      ⟨ODE.mem_nonnegOrthant_iff.mpr fun i ↦
          ((mem_invariantPopStrip_iff.mp ((hxOf_spec u).2.2.1 t ht)).1 i).1,
        totalPop_pos_of_mem_invariantPopStrip hN_min_pos ((hxOf_spec u).2.2.1 t ht)⟩
    exact h_opt (fun t ↦ (u.rep t).1) (hu_adm u) (xOf u) (hxOf_cont u)
      (hxOf_spec u).2.1 hx_pos (hxOf_spec u).2.2.2.1
  obtain ⟨p, hp_ac, hp_T, hp_sol, hp_max⟩ :=
    pontryagin_maximum_principle_freeEndpoint_bounded hT hR
      (continuous_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc)
      (contDiff_augField_state Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc)
      (continuous_fderiv_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc)
      augSnd.contDiff (WithLp.toLp 2 (x₀, (0 : ℝ))) u_bar traj htraj_cont htraj_sol htraj_bd
      h_opt_mayer
  have hp_T_eq : p T = WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ)) := by
    rw [hp_T, gradient_augSnd]
    apply WithLp.ofLp_injective
    exact Prod.ext neg_zero rfl
  have hp_cont : ContinuousOn p (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hp_ac.continuousOn
  have hp_int_adj := intervalIntegrable_augAdjoint Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ hc
    (htraj_cont u_bar) hp_cont u_bar.aestronglyMeasurable_rep
  have hp_snd : ∀ t ∈ Icc 0 T, augSnd (p t) = -1 := by
    intro t ht
    have hsol := congrArg augSnd (hp_sol t ht)
    rw [map_add, ← augSnd.intervalIntegral_comp_comm (hp_int_adj t ht)] at hsol
    have hzero : ∫ s in t..T,
        augSnd ((fderiv ℝ
          (fun y ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (y, u_bar.rep s))
          (traj u_bar s)).adjoint (p s)) = 0 := by
      have hfn : (fun s ↦ augSnd ((fderiv ℝ
          (fun y ↦ augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c (y, u_bar.rep s))
          (traj u_bar s)).adjoint (p s))) = fun _ ↦ (0 : ℝ) :=
        funext fun s ↦ augSnd_adjoint_fderiv_augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
          hc (traj u_bar s) (p s) (u_bar.rep s)
      rw [hfn, intervalIntegral.integral_zero]
    rw [hzero, add_zero, hp_T_eq] at hsol
    exact hsol
  let lam_raw : ℝ → EuclideanSpace ℝ (Fin 4) := fun t ↦ -augFst (p t)
  have hlam_raw_cont : ContinuousOn lam_raw (Icc 0 T) :=
    (augFst.continuous.comp_continuousOn hp_cont).neg
  have hlam_raw_sol : ∀ t ∈ Icc 0 T,
      lam_raw t = -∫ s in t..T,
        adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (lam_raw s) (u_star s) := by
    intro t ht
    have hsol := congrArg augFst (hp_sol t ht)
    rw [map_add, ← augFst.intervalIntegral_comp_comm (hp_int_adj t ht), hp_T_eq] at hsol
    have hpT0 : augFst (WithLp.toLp 2 ((0 : EuclideanSpace ℝ (Fin 4)), (-1 : ℝ))) = 0 := rfl
    rw [hpT0, zero_add] at hsol
    dsimp only [lam_raw]; rw [hsol]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : volume.restrict (uIoc t T) ≤ volume.restrict (Icc 0 T) := by
      rw [uIoc_of_le ht.2]
      exact Measure.restrict_mono
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) le_rfl
    filter_upwards [ae_imp_of_ae_restrict (ae_mono hsub hu_bar_ae)] with s hs hsm
    have hs_icc : s ∈ Icc 0 T :=
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) (by rwa [uIoc_of_le ht.2] at hsm)
    have hgt : c < totalPop (augFst (traj u_bar s)) :=
      hc_lt.trans_le (mem_invariantPopStrip_iff.mp ((hxOf_spec u_bar).2.2.1 s hs_icc)).2.1
    rw [augFst_adjoint_fderiv_augField_eq_adjointVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a
        b₁ b₂ b₃ hc hgt (hp_snd s hs_icc) (u_bar.rep s)]
    have hx_eq_s : augFst (traj u_bar s) = x_star s := (hx_bar_eq hs_icc).symm
    rw [hx_eq_s, hs hsm]
  obtain ⟨lam, hlam_ac, hlam_T, hlam_int, hlam_deriv, hlam_uniq⟩ :=
    existsUnique_adjoint_solution β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a hT.le hx_star_cont
      (fun t ht ↦ (hx_star_pos t ht).2.ne') hu_star
  have hlam_eq : EqOn lam_raw lam (Icc 0 T) := hlam_uniq lam_raw hlam_raw_cont hlam_raw_sol
  refine ⟨lam, hlam_ac, hlam_T, hlam_int, hlam_deriv, ?_, hlam_uniq⟩
  filter_upwards [hp_max, hu_bar_ae, ae_restrict_mem measurableSet_Icc] with t hmax_t hu_t ht
  have hmin : IsMinOn
      (fun v ↦ controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
        (x_star t) (lam t) v)
      controlValueBox (u_star t) := by
    intro v hv
    have hle := hmax_t ⟨v, hv⟩
    have hge : c ≤ totalPop (xOf u_bar t) :=
      hc_lt.le.trans (mem_invariantPopStrip_iff.mp ((hxOf_spec u_bar).2.2.1 t ht)).2.1
    have hx_t : xOf u_bar t = x_star t := (hx_bar_eq ht).symm
    have hp1 : (WithLp.ofLp (p t)).1 = -lam t := by
      have h1 : lam_raw t = lam t := hlam_eq ht
      dsimp only [lam_raw, augFst_apply] at h1
      rw [← h1, neg_neg]
    have hp2 : (WithLp.ofLp (p t)).2 = -1 := hp_snd t ht
    have heval : ∀ w : UBox,
        inner ℝ (p t) (augField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ c
          (traj u_bar t, w)) =
          -controlHamiltonian Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃
            (x_star t) (lam t) w.1 := by
      intro w
      dsimp only [augField, traj]
      rw [WithLp.prod_inner_apply, hp1, hp2, augFst_apply,
        smoothControlledHivField_eq_of_le _ _ _ _ _ _ _ _ _ _ _ _ _ hge w.1, hx_t,
        controlHamiltonian_def, Dynamics.pontryaginHamiltonian_apply, inner_neg_left,
        real_inner_comm, RCLike.inner_apply, conj_trivial]
      ring
    rw [heval ⟨v, hv⟩, heval (u_bar.rep t), hu_t] at hle
    exact neg_le_neg_iff.mp hle
  exact (optimal_control_characterization_iff Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a
    hb₁ hb₂ hb₃ (x_star t) (lam t)
    (mem_controlValueBox_iff.mpr ((mem_admissibleControlSet_iff.mp hu_star).2 t ht))).mp hmin

/-- **Combined Optimal Control Existence and Pontryagin Characterization (Lemma 2 + Theorem 6)**.
Under positive recruitment $Q_0 > 0$, positive natural death rate $\mu > 0$, nonnegative
epidemiological rates, $a \ge 0$, positive control weights $b_1, b_2, b_3 > 0$, positive horizon
$T > 0$, and nonnegative initial state $x_0$ with $N(x_0) > 0$, there exist an optimal admissible
control-state pair $(u^*, x^*)$ minimizing $J$ over all admissible pairs solving system (4) and a
unique adjoint co-state trajectory $\lambda$ satisfying the adjoint ODE system (5.01), the
terminal transversality condition (5.02) $\lambda(T) = 0$, and the box-projected optimality
characterization (5.1)–(5.3) almost everywhere on $[0, T]$. -/
theorem exists_optimal_control_with_adjoint_and_characterization
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a b₁ b₂ b₃ T : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (ha : 0 ≤ a) (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) (hT : 0 < T)
    {x₀ : EuclideanSpace ℝ (Fin 4)} (hx₀ : x₀ ∈ ODE.nonnegOrthant (Fin 4))
    (hN₀ : 0 < totalPop x₀) :
    ∃ u_star ∈ admissibleControlSet T,
      ∃ x_star : ℝ → EuclideanSpace ℝ (Fin 4),
      ∃ lam : ℝ → EuclideanSpace ℝ (Fin 4),
        AbsolutelyContinuousOnInterval x_star 0 T ∧
        x_star 0 = x₀ ∧
        (∀ t ∈ Icc 0 T, x_star t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x_star t)) ∧
        (∀ t ∈ Icc 0 T, x_star t = x₀ +
          ∫ s in (0 : ℝ)..t,
            controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_star s) (u_star s)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt x_star
            (controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x_star t) (u_star t)) t) ∧
        (∀ u ∈ admissibleControlSet T, ∀ x : ℝ → EuclideanSpace ℝ (Fin 4),
          ContinuousOn x (Icc 0 T) → x 0 = x₀ →
          (∀ t ∈ Icc 0 T, x t ∈ ODE.nonnegOrthant (Fin 4) ∧ 0 < totalPop (x t)) →
          (∀ t ∈ Icc 0 T, x t = x₀ +
            ∫ s in (0 : ℝ)..t,
              controlledHivField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ (x s) (u s)) →
          controlObjective a b₁ b₂ b₃ T x_star u_star ≤ controlObjective a b₁ b₂ b₃ T x u) ∧
        AbsolutelyContinuousOnInterval lam 0 T ∧
        lam T = 0 ∧
        (∀ t ∈ Icc 0 T,
          lam t = -∫ s in t..T,
            adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (lam s) (u_star s)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          HasDerivAt lam
            (adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star t) (lam t) (u_star t)) t) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T),
          u_star t =
            optimalControlCharacterization β₁ β₂ β₃ c₁ c₂ c₃ θ π b₁ b₂ b₃ (x_star t) (lam t)) ∧
        ∀ q : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn q (Icc 0 T) →
          (∀ t ∈ Icc 0 T,
            q t = -∫ s in t..T,
              adjointVectorField β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ a (x_star s) (q s) (u_star s)) →
          EqOn q lam (Icc 0 T) := by
  obtain ⟨u_star, hu_star, x_star, hx_ac, hx_init, hx_pos, hx_eq, hx_deriv, h_opt⟩ :=
    exists_optimal_control hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ ha hb₁ hb₂ hb₃ hT hx₀ hN₀
  have hx_cont : ContinuousOn x_star (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using hx_ac.continuousOn
  obtain ⟨lam, hlam_ac, hlam_T, hlam_int, hlam_deriv, hlam_char, hlam_uniq⟩ :=
    optimal_control_necessary_conditions hQ₀ hβ₁ hβ₂ hβ₃ hc₁ hc₂ hc₃ hθ hπ hδ hα hμ
      ha hb₁ hb₂ hb₃ hT hx₀ hN₀ hu_star hx_cont hx_pos hx_eq h_opt
  exact ⟨u_star, hu_star, x_star, lam, hx_ac, hx_init, hx_pos, hx_eq, hx_deriv, h_opt,
    hlam_ac, hlam_T, hlam_int, hlam_deriv, hlam_char, hlam_uniq⟩

end Papers.arxiv_2304_08251

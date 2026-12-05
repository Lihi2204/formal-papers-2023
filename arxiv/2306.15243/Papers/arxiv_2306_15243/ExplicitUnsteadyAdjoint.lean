module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Ning and Taylor McDonnell,
   "Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit and Algorithmic
   Differentiation", arXiv:2306.15243 (v1), https://arxiv.org/abs/2306.15243. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15243.UnsteadyAdjoint

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Stepwise Reverse-Mode Adjoints for Explicit Differential Equations

This module formalizes Section 2.2.3 ("Explicit Methods", `implicitad.tex` lines 314–376)
of Ning and McDonnell, *Automating Steady and Unsteady Adjoints: Efficiently Utilizing Implicit
and Algorithmic Differentiation* (`arXiv:2306.15243` v1), building on
`Papers.arxiv_2306_15243.UnsteadyAdjoint`.

An explicit time-stepping scheme `y_i = f_i(x, y_{0..i-1})` is recast in residual form as
`r_i(x, y) = f_i(x, y_{0..i-1}) - y_i = 0`, yielding `∂r_i/∂x = ∂f_i/∂x`, `∂r_i/∂y_i = -I`, and
`∂r_i/∂y_j = ∂f_i/∂y_j` for `j < i`. Substituting into the discrete unsteady adjoint equations
eliminates all linear solves (`-λ_n = ȳ_n` and `-λ_i = ȳ_i - ∑_{k > i} (∂f_k/∂y_i)ᵀ λ_k`),
allowing reverse-mode AD to record a single-step tape at each step `i` and propagate `λ_i`
backwards while accumulating `x̄ = ∑_i (∂f_i/∂x)ᵀ (-λ_i)`.

## Main declarations

* `explicitStepRes`, `IsCausalExplicitStep`, `HasExplicitMarkovOrder`,
  `IsCausalExplicitStep.isCausalStep_explicitStepRes`,
  `HasExplicitMarkovOrder.hasMarkovOrder_explicitStepRes`: explicit residual reformulation,
  strictly causal step dependence (`j < i`), and bounded explicit Markov memory.
* `stepInputJac_explicitStepRes`, `stepStateJac_explicitStepRes_diag`,
  `isUnit_stepStateJac_explicitStepRes_diag`, `stepStateJac_explicitStepRes_of_lt`,
  `stepStateJac_explicitStepRes_of_gt`: exact partial Jacobian block identities
  (`∂r_i/∂x = ∂f_i/∂x`, `∂r_i/∂y_i = -I`, and `∂r_i/∂y_j = ∂f_i/∂y_j` for `j < i`).
* `explicitRollout`, `explicitRollout_eq_step`, `trajResidual_explicitStepRes_explicitRollout`,
  `eq_explicitRollout_of_trajResidual_eq_zero`: unique forward trajectory rollout of a causal
  explicit step map.
* `explicitReverseSubst`, `explicitReverseSubst_last`, `neg_explicitReverseSubst_eq_sub_sum`,
  `neg_explicitReverseSubst_eq_markovTwo`, `explicitReverseSubst_eq_reverseSubst`: explicit
  backward adjoint recurrence (including the 2-step Markov case) and exact agreement with
  `reverseSubst (explicitStepRes f)`.
* `explicitReverseGradAccum`, `explicitReverseGradAccum_eq_reverseGradAccum`,
  `coordGrad_explicitRollout_objective_eq_explicitReverseGradAccum`,
  `explicitStepVjp_simultaneous_three_way`: stepwise input gradient accumulation, exact equality
  with the unrolled explicit rollout objective gradient, and simultaneous 3-way step-`i` VJP
  splitting.
* `explicitWitnessStep`, `exists_explicitUnsteadyWitness_fin3`: concrete nonlinear `Fin 3`
  explicit rollout and reverse-adjoint witness.

## Source correspondence

Corresponds to `implicitad.tex`, Section 2.2.3 (lines 314–376):
* Eqs. (33)–(34) (`implicitad.tex` lines 325–345, explicit trajectory & residual form):
  `explicitStepRes`, `explicitRollout`, `explicitRollout_eq_step`,
  `trajResidual_explicitStepRes_explicitRollout`, `eq_explicitRollout_of_trajResidual_eq_zero`.
* Eqs. (35)–(36) (`implicitad.tex` lines 349–357, `∂r_i/∂x = ∂f_i/∂x`, `∂r_i/∂y_i = -I`,
  `∂r_i/∂y_j = ∂f_i/∂y_j`): `stepInputJac_explicitStepRes`, `stepStateJac_explicitStepRes_diag`,
  `stepStateJac_explicitStepRes_of_lt`, `stepStateJac_explicitStepRes_of_gt`.
* Eqs. (37)–(38) (`implicitad.tex` lines 361–366, `-λ_n = ȳ_n` and 2-step explicit backward
  recurrence): `explicitReverseSubst`, `explicitReverseSubst_last`,
  `neg_explicitReverseSubst_eq_sub_sum`, `neg_explicitReverseSubst_eq_markovTwo`,
  `explicitReverseSubst_eq_reverseSubst`.
* Eq. (39) & `implicitad.tex` line 375 (simultaneous 3-way VJP and unrolled gradient equivalence):
  `explicitReverseGradAccum`, `coordGrad_explicitRollout_objective_eq_explicitReverseGradAccum`,
  `explicitStepVjp_simultaneous_three_way`.
-/

@[expose] public section

namespace Papers.arxiv_2306_15243

open AdjointSensitivity Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Explicit Step Residuals, Causality, and Block Jacobians -/

section ExplicitStepJacobians

variable {n : ℕ} {X S : Type*}

/-- Residual reformulation `r_i(x, y) = f_i(x, y) - y_i` of an explicit time-stepping scheme
(Section 2.2.3, Eq. (34)). -/
def explicitStepRes (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (i : Fin (n + 1)) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) : S → ℝ :=
  f i x y - y i

/-- Definitional unfolding of `explicitStepRes`. -/
lemma explicitStepRes_def (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (i : Fin (n + 1)) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    explicitStepRes f i x y = f i x y - y i := rfl

/-- Component evaluation of `explicitStepRes`. -/
@[simp, grind =] lemma explicitStepRes_apply
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (i : Fin (n + 1)) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (s : S) :
    explicitStepRes f i x y s = f i x y s - y i s := rfl

/-- Vanishing of `explicitStepRes` is equivalent to `y i = f i x y`. -/
@[simp] theorem explicitStepRes_eq_zero_iff
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (i : Fin (n + 1)) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) :
    explicitStepRes f i x y = 0 ↔ y i = f i x y := by
  rw [explicitStepRes_def, sub_eq_zero, eq_comm]

/-- An explicit step family is strictly causal when `f i x y` depends only on strictly earlier
states `y j` for `j < i` (in particular `f 0 x y` is independent of `y`). -/
def IsCausalExplicitStep (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) : Prop :=
  ∀ i x y₁ y₂, (∀ j < i, y₁ j = y₂ j) → f i x y₁ = f i x y₂

/-- Unfolding lemma for `IsCausalExplicitStep`. -/
@[simp, grind =] lemma isCausalExplicitStep_iff
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) :
    IsCausalExplicitStep f ↔
      ∀ i x y₁ y₂, (∀ j < i, y₁ j = y₂ j) → f i x y₁ = f i x y₂ := Iff.rfl

/-- An explicit step family has explicit Markov order `k` when `f i x y` depends only on
strictly prior states `y j` (`j < i`) within window `i.1 ≤ j.1 + k`. -/
def HasExplicitMarkovOrder (k : ℕ)
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) : Prop :=
  ∀ i x y₁ y₂, (∀ j < i, i.1 ≤ j.1 + k → y₁ j = y₂ j) → f i x y₁ = f i x y₂

/-- Unfolding lemma for `HasExplicitMarkovOrder`. -/
@[simp, grind =] lemma hasExplicitMarkovOrder_iff (k : ℕ)
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)) :
    HasExplicitMarkovOrder k f ↔
      ∀ i x y₁ y₂, (∀ j < i, i.1 ≤ j.1 + k → y₁ j = y₂ j) → f i x y₁ = f i x y₂ := Iff.rfl

/-- Bounded explicit Markov memory implies strict explicit causality. -/
theorem HasExplicitMarkovOrder.isCausalExplicitStep {k : ℕ}
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (h : HasExplicitMarkovOrder k f) : IsCausalExplicitStep f :=
  fun i x y₁ y₂ hEq ↦ h i x y₁ y₂ fun j hj _ ↦ hEq j hj

/-- Monotonicity of `HasExplicitMarkovOrder` in the memory bound `k`. -/
theorem HasExplicitMarkovOrder.mono {k₁ k₂ : ℕ}
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hk : k₁ ≤ k₂) (h : HasExplicitMarkovOrder k₁ f) : HasExplicitMarkovOrder k₂ f :=
  fun i x y₁ y₂ hEq ↦ h i x y₁ y₂ fun j hj hle ↦ hEq j hj (hle.trans (Nat.add_le_add_left hk _))

/-- The residual reformulation of a strictly causal explicit step map is a causal step residual. -/
theorem IsCausalExplicitStep.isCausalStep_explicitStepRes
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (h : IsCausalExplicitStep f) : IsCausalStep (explicitStepRes f) := by
  intro i x y₁ y₂ hEq
  rw [explicitStepRes_def, explicitStepRes_def, h i x y₁ y₂ (fun j hj ↦ hEq j (le_of_lt hj)),
    hEq i le_rfl]

/-- The residual reformulation of an explicit step map of Markov order `k` has Markov order `k`. -/
theorem HasExplicitMarkovOrder.hasMarkovOrder_explicitStepRes {k : ℕ}
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (h : HasExplicitMarkovOrder k f) : HasMarkovOrder k (explicitStepRes f) := by
  intro i x y₁ y₂ hEq
  rw [explicitStepRes_def, explicitStepRes_def,
    h i x y₁ y₂ (fun j hj hle ↦ hEq j (le_of_lt hj) hle), hEq i le_rfl (Nat.le_add_right _ _)]

private lemma hasFDerivAt_clm_comp_tvs
    {E F G : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    [AddCommGroup G] [Module ℝ G] [TopologicalSpace G]
    (L : F →L[ℝ] G) {g : E → F} {g' : E →L[ℝ] F} {x : E} (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun x' ↦ L (g x')) (L.comp g') x := by
  refine HasFDerivAt.of_isLittleOTVS ⟨fun U hU ↦ ?_⟩
  have hpre : L ⁻¹' U ∈ nhds (0 : F) :=
    L.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨V, hV, hle⟩ := hg.isLittleOTVS.exists_eventuallyLE_mul (L ⁻¹' U) hpre
  refine ⟨V, hV, fun ε hε ↦ (hle ε hε).mono fun x' hx' ↦ ?_⟩
  dsimp only
  have heq : L (g x') - L (g x) - (L.comp g') (x' - x) =
      L (g x' - g x - g' (x' - x)) := by
    simp [map_sub]
  rw [heq]
  have heg : egauge ℝ U (L (g x' - g x - g' (x' - x))) ≤
      egauge ℝ (L ⁻¹' U) (g x' - g x - g' (x' - x)) :=
    iInf_mono fun c ↦ iInf_mono' fun hc ↦
      ⟨by rcases hc with ⟨u, hu, hcu⟩
          exact ⟨L u, hu, show c • L u = _ by rw [← map_smul]; exact congr_arg L hcu⟩, le_rfl⟩
  exact heg.trans hx'

private lemma hasFDerivAt_sub_const_tvs
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]
    {g : E → F} {g' : E →L[ℝ] F} {x : E} (c : F) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun x' ↦ g x' - c) g' x := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  have h : (fun x' : E ↦ (g x' - c) - (g x - c) - g' (x' - x)) =
      fun x' ↦ g x' - g x - g' (x' - x) := by
    ext x'; simp [sub_sub_sub_cancel_right]
  rw [h]
  exact hg.isLittleOTVS

private lemma hasFDerivAt_const_sub_clm_tvs
    {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousNeg F]
    (c : F) (L : E →L[ℝ] F) (x : E) :
    HasFDerivAt (fun w ↦ c - L w) (ContinuousLinearMap.mk (-L.toLinearMap) L.continuous.neg) x := by
  refine HasFDerivAt.of_isLittleOTVS ?_
  have h : (fun w : E ↦ (c - L w) - (c - L x) -
      (ContinuousLinearMap.mk (-L.toLinearMap) L.continuous.neg) (w - x)) =
      -(fun w : E ↦ L w - L x - L (w - x)) := by
    ext w
    simp only [Pi.neg_apply, ContinuousLinearMap.coe_mk', LinearMap.neg_apply,
      ContinuousLinearMap.coe_coe, map_sub]
    abel
  rw [h]
  exact L.hasFDerivAt.isLittleOTVS.neg_left

/-- Input Jacobian of `explicitStepRes f` coincides with that of `f` (`∂r_i/∂x = ∂f_i/∂x`,
Eq. (35)). -/
theorem stepInputJac_explicitStepRes [DecidableEq X]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {i : Fin (n + 1)}
    (hf : DifferentiableAt ℝ (fun x' ↦ f i x' y) x) :
    stepInputJac (explicitStepRes f) x y i = stepInputJac f x y i := by
  ext r k
  have hfr : HasFDerivAt (fun x' ↦ f i x' y r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) r).comp
        (fderiv ℝ (fun x' ↦ f i x' y) x)) x :=
    hasFDerivAt_clm_comp_tvs
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) r) hf.hasFDerivAt
  have hd := hasFDerivAt_sub_const_tvs (y i r) hfr
  rw [stepInputJac_apply, stepInputJac_apply]
  change fderiv ℝ (fun x' ↦ f i x' y r - y i r) x (Pi.single k 1) = _
  rw [hd.fderiv, hfr.fderiv]

/-- Diagonal state Jacobian block of `explicitStepRes f` equals `-I` (`∂r_i/∂y_i = -I`,
Eq. (36)). -/
theorem stepStateJac_explicitStepRes_diag [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    stepStateJac (explicitStepRes f) x y i i = -1 := by
  ext r s
  rw [Matrix.neg_apply, Matrix.one_apply]
  have hconst : ∀ w : S → ℝ, f i x (Function.update y i w) r = f i x y r := fun w ↦
    congr_fun
      (hc i x (Function.update y i w) y fun j hj ↦ Function.update_of_ne (ne_of_lt hj) _ _) r
  have hfun : (fun w : S → ℝ ↦ explicitStepRes f i x (Function.update y i w) r) =
      fun w ↦ f i x y r - w r := by
    ext w
    simp [explicitStepRes_apply, hconst w]
  let projR := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) r
  have hd : HasFDerivAt (fun w : S → ℝ ↦ f i x y r - w r)
      (ContinuousLinearMap.mk (-projR.toLinearMap) projR.continuous.neg) (y i) :=
    hasFDerivAt_const_sub_clm_tvs (f i x y r) projR (y i)
  rw [stepStateJac_apply, hfun, hd.fderiv]
  simp [projR, Pi.single_apply]

/-- Every diagonal state Jacobian block of a causal explicit residual is invertible. -/
theorem isUnit_stepStateJac_explicitStepRes_diag [Fintype S] [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    IsUnit (stepStateJac (explicitStepRes f) x y i i) := by
  rw [stepStateJac_explicitStepRes_diag hc]
  exact ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩

/-- Strictly lower-triangular state Jacobian blocks of `explicitStepRes f` equal those of `f`
(`∂r_i/∂y_j = ∂f_i/∂y_j` for `j < i`, Eq. (36)). -/
theorem stepStateJac_explicitStepRes_of_lt [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ} {i j : Fin (n + 1)} (hji : j < i)
    (hf : DifferentiableAt ℝ (fun w ↦ f i x (Function.update y j w)) (y j)) :
    stepStateJac (explicitStepRes f) x y i j = stepStateJac f x y i j := by
  ext r s
  have hfun : (fun w : S → ℝ ↦ explicitStepRes f i x (Function.update y j w) r) =
      fun w ↦ f i x (Function.update y j w) r - y i r := by
    ext w
    simp [explicitStepRes_apply, Function.update_of_ne (ne_of_gt hji)]
  have hfr : HasFDerivAt (fun w ↦ f i x (Function.update y j w) r)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) r).comp
        (fderiv ℝ (fun w ↦ f i x (Function.update y j w)) (y j))) (y j) :=
    hasFDerivAt_clm_comp_tvs
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) r) hf.hasFDerivAt
  have hd := hasFDerivAt_sub_const_tvs (y i r) hfr
  rw [stepStateJac_apply, stepStateJac_apply, hfun, hd.fderiv, hfr.fderiv]

/-- Strictly upper-triangular state Jacobian blocks of `explicitStepRes f` vanish (`∂r_i/∂y_j = 0`
for `i < j`). -/
theorem stepStateJac_explicitStepRes_of_gt [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) (x : X → ℝ) (y : Fin (n + 1) → S → ℝ)
    {i j : Fin (n + 1)} (hij : i < j) :
    stepStateJac (explicitStepRes f) x y i j = 0 :=
  stepStateJac_eq_zero_of_lt hc.isCausalStep_explicitStepRes x y hij

end ExplicitStepJacobians

/-! ### 2. Forward Rollout of a Causal Explicit Scheme -/

section ExplicitRollout

variable {n : ℕ} {X S : Type*}

/-- Auxiliary well-founded recursion on `k < n + 1` defining the forward explicit trajectory
rollout. -/
def explicitRolloutAux (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (k : ℕ) (hk : k < n + 1) : S → ℝ :=
  f ⟨k, hk⟩ x (fun j ↦ if hj : j.1 < k then explicitRolloutAux f x j.1 (by omega) else 0)
termination_by k

/-- Unfolding equation for `explicitRolloutAux`. -/
lemma explicitRolloutAux_eq
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (k : ℕ) (hk : k < n + 1) :
    explicitRolloutAux f x k hk =
      f ⟨k, hk⟩ x (fun j ↦ if _hj : j.1 < k then explicitRolloutAux f x j.1 (by omega) else 0) := by
  rw [explicitRolloutAux]

/-- Forward trajectory rollout `y_0, ..., y_n` generated recursively by `y_i = f_i(x, y_{0..i-1})`
(Section 2.2.3, Eq. (33)). -/
def explicitRollout (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (i : Fin (n + 1)) : S → ℝ :=
  explicitRolloutAux f x i.1 i.isLt

/-- Under strict causality, `explicitRollout f x` satisfies the explicit recurrence at every
step `i`. -/
theorem explicitRollout_eq_step
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) (x : X → ℝ) (i : Fin (n + 1)) :
    explicitRollout f x i = f i x (explicitRollout f x) := by
  change explicitRolloutAux f x i.1 i.isLt = f i x (explicitRollout f x)
  rw [explicitRolloutAux_eq]
  refine hc i x _ _ fun j hj ↦ ?_
  have hlt : j.1 < i.1 := hj
  simp [hlt, explicitRollout]

/-- The explicit forward rollout solves the stacked trajectory residual `trajResidual
(explicitStepRes f) x (packTraj y) = 0`. -/
theorem trajResidual_explicitStepRes_explicitRollout
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) (x : X → ℝ) :
    trajResidual (explicitStepRes f) x (packTraj (explicitRollout f x)) = 0 := by
  rw [trajResidual_packTraj_eq_zero_iff]
  intro i
  rw [explicitStepRes_eq_zero_iff]
  exact explicitRollout_eq_step hc x i

/-- Uniqueness of the explicit trajectory solving `trajResidual (explicitStepRes f) x (packTraj y)
= 0`. -/
theorem eq_explicitRollout_of_trajResidual_eq_zero
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hc : IsCausalExplicitStep f) {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hy : trajResidual (explicitStepRes f) x (packTraj y) = 0) :
    y = explicitRollout f x := by
  rw [trajResidual_packTraj_eq_zero_iff] at hy
  ext i s
  have hstep : ∀ k : ℕ, ∀ hk : k < n + 1, y ⟨k, hk⟩ = explicitRollout f x ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      let idx : Fin (n + 1) := ⟨k, hk⟩
      have h1 : y idx = f idx x y := (explicitStepRes_eq_zero_iff f idx x y).mp (hy idx)
      have h2 : explicitRollout f x idx = f idx x (explicitRollout f x) :=
        explicitRollout_eq_step hc x idx
      rw [h1, h2]
      refine hc idx x y (explicitRollout f x) fun j hj ↦ ?_
      have hjlt : j.1 < k := hj
      exact ih j.1 hjlt j.isLt
  exact congr_fun (hstep i.1 i.isLt) s

end ExplicitRollout

/-! ### 3. Explicit Backward Adjoint Recurrence and Unrolled Gradient Equivalence -/

section ExplicitReverseAdjoint

variable {n : ℕ} {X S : Type*}

/-- Backward recursive adjoint propagation for an explicit step map `f`, satisfying
`-λ_i = ȳ_i - ∑_{k > i} (∂f_k/∂y_i)ᵀ λ_k` without any linear solves (Section 2.2.3, Eqs. (37)
and (38)). -/
noncomputable def explicitReverseSubst [Fintype S] [DecidableEq S]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) : S → ℝ :=
  -(ybar i -
    ∑ k ∈ (Finset.Ioi i).attach,
      (stepStateJac f x y k.1 i)ᵀ *ᵥ explicitReverseSubst f x y ybar k.1)
termination_by n - i.1
decreasing_by
  have hk := Finset.mem_Ioi.mp k.2
  have _hlt := k.1.isLt
  omega

/-- Definitional unfolding of `explicitReverseSubst`. -/
theorem explicitReverseSubst_def [Fintype S] [DecidableEq S]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    explicitReverseSubst f x y ybar i =
      -(ybar i - ∑ k ∈ Finset.Ioi i,
        (stepStateJac f x y k i)ᵀ *ᵥ explicitReverseSubst f x y ybar k) := by
  conv_lhs => rw [explicitReverseSubst]
  rw [Finset.sum_attach (Finset.Ioi i)
    fun k ↦ (stepStateJac f x y k i)ᵀ *ᵥ explicitReverseSubst f x y ybar k]

/-- Terminal adjoint relation `-λ_n = ȳ_n` (Section 2.2.3, Eq. (37)). -/
theorem explicitReverseSubst_last [Fintype S] [DecidableEq S]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) :
    -explicitReverseSubst f x y ybar (Fin.last n) = ybar (Fin.last n) := by
  rw [explicitReverseSubst_def]
  have hIoi : Finset.Ioi (Fin.last n) = ∅ := by
    ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]; exact Fin.le_last k
  simp [hIoi]

/-- General backward recurrence `-λ_i = ȳ_i - ∑_{k > i} (∂f_k/∂y_i)ᵀ λ_k`. -/
theorem neg_explicitReverseSubst_eq_sub_sum [Fintype S] [DecidableEq S]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ) (i : Fin (n + 1)) :
    -explicitReverseSubst f x y ybar i =
      ybar i - ∑ k ∈ Finset.Ioi i,
        (stepStateJac f x y k i)ᵀ *ᵥ explicitReverseSubst f x y ybar k := by
  rw [explicitReverseSubst_def, neg_neg]

/-- Two-step Markov explicit reverse recurrence (Section 2.2.3, Eq. (38)):
`-λ_i = ȳ_i - (∂f_{i+1}/∂y_i)ᵀ λ_{i+1} - (∂f_{i+2}/∂y_i)ᵀ λ_{i+2}`, omitting the `i + 2` term when
`i = n - 1` and both trailing terms when `i = n`. -/
theorem neg_explicitReverseSubst_eq_markovTwo [Fintype S] [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    (hm : HasExplicitMarkovOrder 2 f) (x : X → ℝ) (y ybar : Fin (n + 1) → S → ℝ)
    (i : Fin (n + 1)) :
    -explicitReverseSubst f x y ybar i =
      if hlast : i.1 = n then ybar i
      else if hpen : i.1 + 1 = n then
        ybar i -
          (stepStateJac f x y ⟨i.1 + 1, by omega⟩ i)ᵀ *ᵥ
            explicitReverseSubst f x y ybar ⟨i.1 + 1, by omega⟩
      else
        ybar i -
          (stepStateJac f x y ⟨i.1 + 1, by omega⟩ i)ᵀ *ᵥ
            explicitReverseSubst f x y ybar ⟨i.1 + 1, by omega⟩ -
          (stepStateJac f x y ⟨i.1 + 2, by omega⟩ i)ᵀ *ᵥ
            explicitReverseSubst f x y ybar ⟨i.1 + 2, by omega⟩ := by
  rw [neg_explicitReverseSubst_eq_sub_sum]
  set g : Fin (n + 1) → S → ℝ := fun k ↦
    (stepStateJac f x y k i)ᵀ *ᵥ explicitReverseSubst f x y ybar k
  by_cases hlast : i.1 = n
  · have hi_last : i = Fin.last n := Fin.ext hlast
    have hIoi : Finset.Ioi i = ∅ := by
      ext k; simp only [Finset.mem_Ioi, Finset.notMem_empty, iff_false, not_lt]
      exact hi_last ▸ Fin.le_last k
    simp [hlast, hIoi]
  · rw [dite_eq_right hlast]
    by_cases hpen : i.1 + 1 = n
    · let k₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      have hIoi : Finset.Ioi i = {k₁} := by
        ext k; simp only [Finset.mem_Ioi, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, k₁]; omega
      rw [dite_eq_left hpen, hIoi, Finset.sum_singleton]
    · let k₁ : Fin (n + 1) := ⟨i.1 + 1, by omega⟩
      let k₂ : Fin (n + 1) := ⟨i.1 + 2, by omega⟩
      have hk_ne : k₁ ≠ k₂ := by simp only [ne_eq, Fin.ext_iff, k₁, k₂]; omega
      have hsub : {k₁, k₂} ⊆ Finset.Ioi i := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioi,
          Fin.lt_def] at hk ⊢; rcases hk with rfl | rfl <;> dsimp [k₁, k₂] <;> omega
      have hsum : ∑ k ∈ Finset.Ioi i, g k = g k₁ + g k₂ := by
        rw [← Finset.sum_subset hsub, Finset.sum_pair hk_ne]
        intro k hk hnot
        have hlt : i.1 + 2 < k.1 := by
          simp only [Finset.mem_Ioi, Fin.lt_def] at hk
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, k₁, k₂] at hnot; omega
        have hzero : stepStateJac f x y k i = 0 := by
          ext r s
          have hconst : ∀ w : S → ℝ, f k x (Function.update y i w) r = f k x y r := fun w ↦
            congr_fun (hm k x (Function.update y i w) y fun j _ hle ↦ by
              by_cases hji : j = i
              · subst hji; omega
              · exact Function.update_of_ne hji _ _) r
          simp [stepStateJac_apply, hconst]
        simp [g, hzero]
      rw [dite_eq_right hpen, hsum]
      change ybar i - (g k₁ + g k₂) = ybar i - g k₁ - g k₂
      abel

/-- `explicitReverseSubst` coincides with `reverseSubst (explicitStepRes f)`. -/
theorem explicitReverseSubst_eq_reverseSubst [Fintype S] [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hc : IsCausalExplicitStep f)
    (hf : ∀ k i, i < k → DifferentiableAt ℝ (fun w ↦ f k x (Function.update y i w)) (y i))
    (ybar : Fin (n + 1) → S → ℝ) :
    explicitReverseSubst f x y ybar = reverseSubst (explicitStepRes f) x y ybar := by
  ext i s
  have hback : ∀ d : ℕ, ∀ i : Fin (n + 1), n - i.1 = d →
      explicitReverseSubst f x y ybar i = reverseSubst (explicitStepRes f) x y ybar i := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i hd
      have hunit := isUnit_stepStateJac_explicitStepRes_diag hc x y i
      have hrev := reverseSubst_eq_sub_sum (x := x) (y := y) (ybar := ybar) hunit
      rw [stepStateJac_explicitStepRes_diag hc, Matrix.transpose_neg, Matrix.transpose_one,
        Matrix.neg_mulVec, Matrix.one_mulVec] at hrev
      have htail : ∑ k ∈ Finset.Ioi i,
          (stepStateJac (explicitStepRes f) x y k i)ᵀ *ᵥ
            reverseSubst (explicitStepRes f) x y ybar k =
          ∑ k ∈ Finset.Ioi i,
            (stepStateJac f x y k i)ᵀ *ᵥ explicitReverseSubst f x y ybar k := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hik : i < k := Finset.mem_Ioi.mp hk
        have _hk_lt := k.isLt
        rw [stepStateJac_explicitStepRes_of_lt hik (hf k i hik),
          ih (n - k.1) (by omega) k rfl]
      rw [htail, ← neg_explicitReverseSubst_eq_sub_sum] at hrev
      exact neg_injective hrev.symm
  exact congr_fun (hback (n - i.1) i rfl) s

/-- Stepwise reverse-mode input VJP accumulation `x̄ = ∑_i (∂f_i/∂x)ᵀ (-λ_i)` for an explicit
scheme (Section 2.2.2, Eq. (31), and Section 2.2.3, `implicitad.tex` line 375). -/
noncomputable def explicitReverseGradAccum [Fintype S] [DecidableEq X]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) : X → ℝ :=
  ∑ i : Fin (n + 1), (stepInputJac f x y i)ᵀ *ᵥ (-lam i)

/-- Definitional unfolding of `explicitReverseGradAccum`. -/
lemma explicitReverseGradAccum_def [Fintype S] [DecidableEq X]
    (f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ))
    (x : X → ℝ) (y lam : Fin (n + 1) → S → ℝ) :
    explicitReverseGradAccum f x y lam =
      ∑ i : Fin (n + 1), (stepInputJac f x y i)ᵀ *ᵥ (-lam i) := rfl

/-- `explicitReverseGradAccum` agrees with `reverseGradAccum (explicitStepRes f)`. -/
theorem explicitReverseGradAccum_eq_reverseGradAccum [Fintype S] [DecidableEq X]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {y : Fin (n + 1) → S → ℝ}
    (hf : ∀ i, DifferentiableAt ℝ (fun x' ↦ f i x' y) x)
    (lam : Fin (n + 1) → S → ℝ) :
    explicitReverseGradAccum f x y lam = reverseGradAccum (explicitStepRes f) x y lam := by
  rw [explicitReverseGradAccum_def, reverseGradAccum_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [stepInputJac_explicitStepRes (hf i), Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- **Explicit Unsteady Adjoint Gradient Equivalence Theorem** (Section 2.2.3, Eqs. (37)–(39),
`implicitad.tex` lines 360–375):
for a causal explicit step scheme `f`, the stepwise reverse-mode adjoint accumulation
`explicitReverseGradAccum` computes the exact same input gradient as differentiating the unrolled
explicit trajectory rollout `x ↦ ∑ i, explicitRollout f x i ⬝ᵥ ybar i`. -/
theorem coordGrad_explicitRollout_objective_eq_explicitReverseGradAccum
    [Finite X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {f : Fin (n + 1) → (X → ℝ) → (Fin (n + 1) → S → ℝ) → (S → ℝ)} {x : X → ℝ}
    (hc : IsCausalExplicitStep f)
    (hf : ∀ i, DifferentiableAt ℝ (Function.uncurry (f i)) (x, explicitRollout f x))
    (hy : DifferentiableAt ℝ (explicitRollout f) x) (ybar : Fin (n + 1) → S → ℝ) :
    coordGrad (fun x' ↦ ∑ i : Fin (n + 1), explicitRollout f x' i ⬝ᵥ ybar i) x =
      explicitReverseGradAccum f x (explicitRollout f x)
        (explicitReverseSubst f x (explicitRollout f x) ybar) := by
  cases nonempty_fintype X
  have hres : ∀ i, DifferentiableAt ℝ (Function.uncurry (explicitStepRes f i))
      (x, explicitRollout f x) := fun i ↦ by
    have hpi : DifferentiableAt ℝ
        (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ p.2 i) (x, explicitRollout f x) :=
      differentiableAt_pi.mp differentiableAt_snd i
    exact (hf i).sub hpi
  have hev : ∀ᶠ x' in 𝓝 x, ∀ i, explicitStepRes f i x' (explicitRollout f x') = 0 :=
    Filter.Eventually.of_forall fun x' i ↦
      (explicitStepRes_eq_zero_iff f i x' (explicitRollout f x')).mpr
        (explicitRollout_eq_step hc x' i)
  have hξ : DifferentiableAt ℝ
      (Function.uncurry fun _ : X → ℝ ↦ fun y' : Fin (n + 1) → S → ℝ ↦
        ∑ i : Fin (n + 1), y' i ⬝ᵥ ybar i)
      (x, explicitRollout f x) := by
    change DifferentiableAt ℝ
      (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ ∑ i : Fin (n + 1), p.2 i ⬝ᵥ ybar i)
      (x, explicitRollout f x)
    refine DifferentiableAt.fun_sum fun i _ ↦ ?_
    have hdot : (fun p : (X → ℝ) × (Fin (n + 1) → S → ℝ) ↦ p.2 i ⬝ᵥ ybar i) =
        fun p ↦ ∑ s : S, ybar i s * p.2 i s := by
      ext p; simp [dotProduct, mul_comm]
    rw [hdot]
    exact DifferentiableAt.fun_sum fun s _ ↦
      ((differentiableAt_pi.mp (differentiableAt_pi.mp differentiableAt_snd i)) s).const_mul _
  have hpy : ∀ i : Fin (n + 1),
      coordGrad (fun w ↦ ∑ j : Fin (n + 1),
        Function.update (explicitRollout f x) i w j ⬝ᵥ ybar j)
        (explicitRollout f x i) = ybar i := fun i ↦ by
    have hsum_eq : (fun w : S → ℝ ↦ ∑ j : Fin (n + 1),
        Function.update (explicitRollout f x) i w j ⬝ᵥ ybar j) =
        fun w ↦ w ⬝ᵥ ybar i + ∑ j ∈ Finset.univ.erase i,
          explicitRollout f x j ⬝ᵥ ybar j := by
      ext w
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    ext s
    rw [hsum_eq, coordGrad_apply]
    have hlin : (fun w : S → ℝ ↦ w ⬝ᵥ ybar i) = fun w ↦ ∑ s' : S, ybar i s' * w s' := by
      ext w; simp [dotProduct, mul_comm]
    have hd1 : HasFDerivAt (fun w : S → ℝ ↦ w ⬝ᵥ ybar i)
        (∑ s' : S, ybar i s' •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s')
        (explicitRollout f x i) := by
      rw [hlin]
      exact HasFDerivAt.fun_sum fun s' _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) s').hasFDerivAt.const_smul
          (ybar i s')
    have hd := HasFDerivAt.add_const
      (∑ j ∈ Finset.univ.erase i, explicitRollout f x j ⬝ᵥ ybar j) hd1
    rw [hd.fderiv]
    simp [Pi.single_apply, eq_comm]
  have hmain := coordGrad_objective_eq_add_reverseGradAccum
    (ξ := fun _ y' ↦ ∑ i : Fin (n + 1), y' i ⬝ᵥ ybar i)
    (lam := reverseSubst (explicitStepRes f) x (explicitRollout f x) ybar)
    hc.isCausalStep_explicitStepRes hev hξ hres hy fun i ↦ by
      rw [reverseSubst_eq_sub_sum
        (isUnit_stepStateJac_explicitStepRes_diag hc x (explicitRollout f x) i), hpy i]
  have hpx : coordGrad (fun _ : X → ℝ ↦
      ∑ i : Fin (n + 1), explicitRollout f x i ⬝ᵥ ybar i) x = 0 :=
    coordGrad_const _ x
  have hfx : ∀ i, DifferentiableAt ℝ (fun x' ↦ f i x' (explicitRollout f x)) x := fun i ↦
    DifferentiableAt.comp
      (g := Function.uncurry (f i)) (f := fun x' ↦ (x', explicitRollout f x)) x (hf i)
      (differentiableAt_id.prodMk (differentiableAt_const _))
  have hfw : ∀ k i, i < k → DifferentiableAt ℝ
      (fun w ↦ f k x (Function.update (explicitRollout f x) i w)) (explicitRollout f x i) := by
    intro k i _
    let updCLM : (S → ℝ) →L[ℝ] (Fin (n + 1) → S → ℝ) :=
      ⟨{ toFun := fun v j ↦ if j = i then v else 0
         map_add' := fun u v ↦ by ext j s; by_cases h : j = i <;> simp [h]
         map_smul' := fun c v ↦ by ext j s; by_cases h : j = i <;> simp [h] },
       continuous_pi fun j ↦ by
         by_cases h : j = i
         · subst h; simp only [↓reduceIte]; exact continuous_id (X := S → ℝ)
         · simp [h, continuous_const]⟩
    have hupd : HasFDerivAt (fun w ↦ Function.update (explicitRollout f x) i w)
        updCLM (explicitRollout f x i) := by
      have heq : (fun w ↦ Function.update (explicitRollout f x) i w) =
          fun w ↦ explicitRollout f x +
            ((fun j ↦ if j = i then w else 0) -
              (fun j ↦ if j = i then explicitRollout f x i else 0)) := by
        ext w j s; by_cases h : j = i <;> simp [h]
      rw [heq]
      exact HasFDerivAt.const_add _ (HasFDerivAt.sub_const _ updCLM.hasFDerivAt)
    exact DifferentiableAt.comp
      (g := Function.uncurry (f k))
      (f := fun w ↦ (x, Function.update (explicitRollout f x) i w))
      (explicitRollout f x i) (by simpa [Function.update_eq_self] using hf k)
      ((differentiableAt_const x).prodMk hupd.differentiableAt)
  rw [hpx, zero_add] at hmain
  rw [hmain, explicitReverseSubst_eq_reverseSubst hc hfw,
    explicitReverseGradAccum_eq_reverseGradAccum hfx]

/-- **Simultaneous Three-Way Step-`i` Explicit VJP Theorem** (Section 2.2.3, Eq. (39),
`implicitad.tex` lines 368–375):
for a 2-step explicit update `g(x, u, v)`, a single scalarized coordinate gradient of
`(x', u', v') ↦ g x' u' v' ⬝ᵥ lam` simultaneously yields the three vector-Jacobian products
`((∂g/∂x)ᵀ lam, (∂g/∂u)ᵀ lam, (∂g/∂v)ᵀ lam)` needed to update `x̄`, `λ_{i-1}`, and `λ_{i-2}`. -/
theorem explicitStepVjp_simultaneous_three_way
    [Finite X] [Fintype S] [DecidableEq X] [DecidableEq S]
    {g : (X → ℝ) → (S → ℝ) → (S → ℝ) → (S → ℝ)}
    {x : X → ℝ} {u v lam : S → ℝ}
    (hx : DifferentiableAt ℝ (fun x' ↦ g x' u v) x)
    (hu : DifferentiableAt ℝ (fun u' ↦ g x u' v) u)
    (hv : DifferentiableAt ℝ (fun v' ↦ g x u v') v) :
    coordGrad (fun x' ↦ g x' u v ⬝ᵥ lam) x = (coordJacobian (fun x' ↦ g x' u v) x)ᵀ *ᵥ lam ∧
      coordGrad (fun u' ↦ g x u' v ⬝ᵥ lam) u = (coordJacobian (fun u' ↦ g x u' v) u)ᵀ *ᵥ lam ∧
      coordGrad (fun v' ↦ g x u v' ⬝ᵥ lam) v = (coordJacobian (fun v' ↦ g x u v') v)ᵀ *ᵥ lam :=
  ⟨coordGrad_dotProduct_const hx lam,
    coordGrad_dotProduct_const hu lam,
    coordGrad_dotProduct_const hv lam⟩

end ExplicitReverseAdjoint

/-! ### 4. Concrete Nonlinear `Fin 3` Explicit Trajectory Witness -/

section ExplicitWitness

/-- Nonlinear 2-step scalar explicit update on `Fin 3` (`X = Fin 2`, `S = Fin 1`):
`y_0 = x_0`, `y_1 = x_1 + y_0^2`, `y_2 = x_1 * y_1 + y_0`. -/
def explicitWitnessStep (i : Fin 3) (x : Fin 2 → ℝ) (y : Fin 3 → Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦
    if i = 0 then x 0
    else if i = 1 then x 1 + (y 0 0) ^ 2
    else x 1 * y 1 0 + y 0 0

private lemma isCausalExplicitStep_explicitWitnessStep :
    IsCausalExplicitStep explicitWitnessStep := by
  intro i x y₁ y₂ hEq
  ext s
  fin_cases i
  · simp [explicitWitnessStep]
  · simp [explicitWitnessStep, hEq 0 (by decide)]
  · simp [explicitWitnessStep, hEq 0 (by decide), hEq 1 (by decide)]

private lemma explicitRollout_explicitWitnessStep (x : Fin 2 → ℝ) :
    explicitRollout explicitWitnessStep x 0 0 = x 0 ∧
      explicitRollout explicitWitnessStep x 1 0 = x 1 + (x 0) ^ 2 ∧
      explicitRollout explicitWitnessStep x 2 0 = x 1 * (x 1 + (x 0) ^ 2) + x 0 := by
  have hc := isCausalExplicitStep_explicitWitnessStep
  have h0 : explicitRollout explicitWitnessStep x 0 0 = x 0 := by
    rw [explicitRollout_eq_step hc]; simp [explicitWitnessStep]
  have h1 : explicitRollout explicitWitnessStep x 1 0 = x 1 + (x 0) ^ 2 := by
    rw [explicitRollout_eq_step hc]; simp [explicitWitnessStep, h0]
  have h2 : explicitRollout explicitWitnessStep x 2 0 = x 1 * (x 1 + (x 0) ^ 2) + x 0 := by
    rw [explicitRollout_eq_step hc]; simp [explicitWitnessStep, h0, h1]
  exact ⟨h0, h1, h2⟩

/-- Non-vacuity witness verifying explicit rollout, reverse substitution, and exact unrolled
terminal-state gradient `∇_x y_2(2, 3) = (13, 10)` on `explicitWitnessStep`. -/
theorem exists_explicitUnsteadyWitness_fin3 :
    IsCausalExplicitStep explicitWitnessStep ∧
      explicitRollout explicitWitnessStep ![2, 3] 2 0 = 23 ∧
      explicitReverseSubst explicitWitnessStep ![2, 3]
        (explicitRollout explicitWitnessStep ![2, 3])
        (fun i _ ↦ if i = 2 then 1 else 0) 0 0 = -13 ∧
      explicitReverseGradAccum explicitWitnessStep ![2, 3]
        (explicitRollout explicitWitnessStep ![2, 3])
        (explicitReverseSubst explicitWitnessStep ![2, 3]
          (explicitRollout explicitWitnessStep ![2, 3])
          (fun i _ ↦ if i = 2 then 1 else 0)) 0 = 13 ∧
      explicitReverseGradAccum explicitWitnessStep ![2, 3]
        (explicitRollout explicitWitnessStep ![2, 3])
        (explicitReverseSubst explicitWitnessStep ![2, 3]
          (explicitRollout explicitWitnessStep ![2, 3])
          (fun i _ ↦ if i = 2 then 1 else 0)) 1 = 10 := by
  let x₀ : Fin 2 → ℝ := ![2, 3]
  let y₀ := explicitRollout explicitWitnessStep x₀
  let ybar : Fin 3 → Fin 1 → ℝ := fun i _ ↦ if i = 2 then 1 else 0
  obtain ⟨hr0, hr1, hr2⟩ := explicitRollout_explicitWitnessStep x₀
  have hx00 : x₀ 0 = 2 := rfl
  have hx01 : x₀ 1 = 3 := rfl
  rw [hx00] at hr0
  rw [hx00, hx01] at hr1 hr2
  have hy2 : y₀ 2 0 = 23 := by dsimp [y₀]; linarith
  have hp : ∀ w₀ : Fin 1 → ℝ, HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)) w₀ := fun w₀ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) (0 : Fin 1)).hasFDerivAt
  have hs21 : stepStateJac explicitWitnessStep x₀ y₀ 2 1 0 0 = 3 := by
    have hfun : (fun w ↦ explicitWitnessStep 2 x₀ (Function.update y₀ 1 w) 0) =
        fun w ↦ x₀ 1 * w 0 + y₀ 0 0 := by ext w; simp [explicitWitnessStep]
    rw [stepStateJac_apply, hfun, (((hp (y₀ 1)).const_mul (x₀ 1)).add_const (y₀ 0 0)).fderiv]
    simp [x₀]
  have hs20 : stepStateJac explicitWitnessStep x₀ y₀ 2 0 0 0 = 1 := by
    have hfun : (fun w ↦ explicitWitnessStep 2 x₀ (Function.update y₀ 0 w) 0) =
        fun w ↦ x₀ 1 * y₀ 1 0 + w 0 := by ext w; simp [explicitWitnessStep]
    rw [stepStateJac_apply, hfun, ((hp (y₀ 0)).const_add _).fderiv]
    simp
  have hs10 : stepStateJac explicitWitnessStep x₀ y₀ 1 0 0 0 = 4 := by
    have hfun : (fun w ↦ explicitWitnessStep 1 x₀ (Function.update y₀ 0 w) 0) =
        fun w ↦ x₀ 1 + (w 0) ^ 2 := by ext w; simp [explicitWitnessStep]
    rw [stepStateJac_apply, hfun, (((hp (y₀ 0)).pow 2).const_add (x₀ 1)).fderiv]
    simp [y₀, hr0]; norm_num
  have hlam2 : explicitReverseSubst explicitWitnessStep x₀ y₀ ybar 2 0 = -1 := by
    have h := congr_fun (explicitReverseSubst_last explicitWitnessStep x₀ y₀ ybar) 0
    simp only [Pi.neg_apply, ybar] at h
    change -explicitReverseSubst explicitWitnessStep x₀ y₀ ybar 2 0 = 1 at h
    linarith
  have hlam1 : explicitReverseSubst explicitWitnessStep x₀ y₀ ybar 1 0 = -3 := by
    have h := congr_fun (neg_explicitReverseSubst_eq_sub_sum explicitWitnessStep x₀ y₀ ybar 1) 0
    have hIoi : Finset.Ioi (1 : Fin 3) = {2} := by decide
    simp only [hIoi, Finset.sum_singleton, Pi.sub_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_one, Matrix.transpose_apply, Pi.neg_apply, ybar] at h
    have h12 : ((1 : Fin 3) = 2) ↔ False := by decide
    simp only [h12, ↓reduceIte] at h
    rw [hs21, hlam2] at h; linarith
  have hlam0 : explicitReverseSubst explicitWitnessStep x₀ y₀ ybar 0 0 = -13 := by
    have h := congr_fun (neg_explicitReverseSubst_eq_sub_sum explicitWitnessStep x₀ y₀ ybar 0) 0
    have hIoi : Finset.Ioi (0 : Fin 3) = {1, 2} := by decide
    simp only [hIoi, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), Pi.sub_apply,
      Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.transpose_apply, Pi.neg_apply, ybar] at h
    have h02 : ((0 : Fin 3) = 2) ↔ False := by decide
    simp only [h02, ↓reduceIte] at h
    rw [hs10, hs20, hlam1, hlam2] at h; linarith
  have hpx : ∀ j : Fin 2, HasFDerivAt (fun x : Fin 2 → ℝ ↦ x j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j) x₀ := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).hasFDerivAt
  have hi00 : stepInputJac explicitWitnessStep x₀ y₀ 0 0 0 = 1 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 0 x y₀ 0) = fun x ↦ x 0 from
        funext fun x ↦ by simp [explicitWitnessStep], (hpx 0).fderiv]
    simp
  have hi10 : stepInputJac explicitWitnessStep x₀ y₀ 1 0 0 = 0 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 1 x y₀ 0) = fun x ↦ x 1 + (y₀ 0 0) ^ 2 from
        funext fun x ↦ by simp [explicitWitnessStep], ((hpx 1).add_const _).fderiv]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp [h10]
  have hi20 : stepInputJac explicitWitnessStep x₀ y₀ 2 0 0 = 0 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 2 x y₀ 0) = fun x ↦ x 1 * y₀ 1 0 + y₀ 0 0 from
        funext fun x ↦ by simp [explicitWitnessStep], (((hpx 1).mul_const _).add_const _).fderiv]
    have h10 : ((1 : Fin 2) = 0) ↔ False := by decide
    simp [h10]
  have hi01 : stepInputJac explicitWitnessStep x₀ y₀ 0 0 1 = 0 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 0 x y₀ 0) = fun x ↦ x 0 from
        funext fun x ↦ by simp [explicitWitnessStep], (hpx 0).fderiv]
    have h01 : ((0 : Fin 2) = 1) ↔ False := by decide
    simp [h01]
  have hi11 : stepInputJac explicitWitnessStep x₀ y₀ 1 0 1 = 1 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 1 x y₀ 0) = fun x ↦ x 1 + (y₀ 0 0) ^ 2 from
        funext fun x ↦ by simp [explicitWitnessStep], ((hpx 1).add_const _).fderiv]
    simp
  have hi21 : stepInputJac explicitWitnessStep x₀ y₀ 2 0 1 = 7 := by
    rw [stepInputJac_apply,
      show (fun x ↦ explicitWitnessStep 2 x y₀ 0) = fun x ↦ x 1 * y₀ 1 0 + y₀ 0 0 from
        funext fun x ↦ by simp [explicitWitnessStep], (((hpx 1).mul_const _).add_const _).fderiv]
    simp [y₀, hr1]; norm_num
  have hg0 : explicitReverseGradAccum explicitWitnessStep x₀ y₀
      (explicitReverseSubst explicitWitnessStep x₀ y₀ ybar) 0 = 13 := by
    rw [explicitReverseGradAccum_def, Finset.sum_apply, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Pi.neg_apply]
    rw [hi00, hi10, hi20, hlam0, hlam1, hlam2]; norm_num
  have hg1 : explicitReverseGradAccum explicitWitnessStep x₀ y₀
      (explicitReverseSubst explicitWitnessStep x₀ y₀ ybar) 1 = 10 := by
    rw [explicitReverseGradAccum_def, Finset.sum_apply, Fin.sum_univ_three]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply, Pi.neg_apply]
    rw [hi01, hi11, hi21, hlam0, hlam1, hlam2]; norm_num
  exact ⟨isCausalExplicitStep_explicitWitnessStep, hy2, hlam0, hg0, hg1⟩

end ExplicitWitness

end Papers.arxiv_2306_15243

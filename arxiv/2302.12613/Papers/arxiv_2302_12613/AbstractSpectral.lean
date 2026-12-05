module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Qiang Zhao, "The Linear Stability and
   Basic Reproduction Numbers for Autonomous FDEs", arXiv:2302.12613,
   https://arxiv.org/abs/2302.12613. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12613.AbstractCompact
public import Papers.arxiv_2302_12613.ThiemeResolvent

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Semigroups.ExponentialShift
import TauCeti.Analysis.Semigroups.Generation.BoundedPerturbation
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.Analysis.Semigroups.Resolvent.Identity
import TauCeti.Analysis.SpecialFunctions.Exp.Limits
import TauCeti.LinearAlgebra.LinearPMap.Shift
import TauCeti.Topology.Algebra.Module.LinearPMap.Resolvent.Basic

/-!
# Theorem 3.2: Stability Sign Equivalence for Abstract Autonomous Linear FDEs

This module proves Theorem 3.2 in Section 3 of Xiao-Qiang Zhao,
*The Linear Stability and Basic Reproduction Numbers for Autonomous FDEs* (`arXiv:2302.12613v1`),
under standard Lean axioms: for an ordered Banach space `(X, X_+)` with a closed, normal, solid
positive cone, an immediately compact positive `C₀`-semigroup `T_A`, and a positive delay operator
`B : C([-τ, 0], X) →L[ℝ] X`, the exponential growth bound `ω(𝒯)` of `abstractFdeSemigroup T_A hτ B`
and the spectral bound `s(A + B̂)` of `B̂ +ᵥ T_A.generator` have the same sign.

## Main declarations

* `expEvalOp`: exponentially weighted evaluation operator `x ↦ B (θ ↦ exp(r θ) • x)` on `X`.
* `complexSpectralBound_complexify_vadd_constEval_eq_spectralBound`: equality of complex and real
  spectral bounds `s(A + B̂) = s_ℝ(A + B̂)` under `(H)` and immediate compactness of `T_A`.
* `growthBound_abstractFdeSemigroup_{lt,eq}_zero_iff_complexSpectralBound`,
  `zero_lt_growthBound_abstractFdeSemigroup_iff_complexSpectralBound`,
  `sign_growthBound_abstractFdeSemigroup_eq_complexSpectralBound`,
  `realSign_growthBound_abstractFdeSemigroup_eq_complexSpectralBound`,
  `growthBound_abstractFdeSemigroup_{lt,eq}_zero_iff`,
  `zero_lt_growthBound_abstractFdeSemigroup_iff`,
  `sign_growthBound_abstractFdeSemigroup_eq`,
  `realSign_growthBound_abstractFdeSemigroup_eq`: Theorem 3.2.

## Source correspondence

* `main.tex`, Section 3 (lines 419–489):
  Theorem 3.2.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal

namespace Papers.arxiv_2302_12613

open scoped Papers.arxiv_2302_12613
open TauCeti TauCeti.Semigroups

section ExpEval

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponentially weighted history `θ ↦ e^{r θ} • x` in `C([-τ, 0], X)`. -/
@[expose] def realExpHistoryX (τ r : ℝ) (x : X) : C(Set.Icc (-τ) 0, X) where
  toFun θ := Real.exp (r * (θ : ℝ)) • x
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul continuous_const

@[simp]
theorem realExpHistoryX_apply (τ r : ℝ) (x : X) (θ : Set.Icc (-τ) 0) :
    realExpHistoryX τ r x θ = Real.exp (r * (θ : ℝ)) • x := rfl

theorem realExpHistoryX_zero (τ : ℝ) (x : X) :
    realExpHistoryX τ 0 x = abstractConstHistory τ x := by
  ext θ; simp [realExpHistoryX, abstractConstHistory_apply]

private def abstractEvalHistCLM {τ : ℝ} (θ : Set.Icc (-τ) 0) : C(Set.Icc (-τ) 0, X) →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun φ ↦ φ θ
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun φ ↦ by rw [one_mul]; exact φ.norm_coe_le_norm θ)

@[simp]
private lemma abstractEvalHistCLM_apply {τ : ℝ} (θ : Set.Icc (-τ) 0) (φ : C(Set.Icc (-τ) 0, X)) :
    abstractEvalHistCLM (X := X) θ φ = φ θ := rfl

/-- Exponentially weighted evaluation operator `B_r : X →L[ℝ] X`, `B_r x = B (θ ↦ e^{r θ} x)`. -/
@[expose] def expEvalOp {τ : ℝ} (_hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (r : ℝ) :
    X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ B (realExpHistoryX τ r x)
      map_add' := fun x y ↦ by
        rw [← B.map_add]
        exact congrArg B (ContinuousMap.ext fun θ ↦ by simp [realExpHistoryX, smul_add])
      map_smul' := fun c x ↦ by
        rw [RingHom.id_apply, ← B.map_smul]
        exact congrArg B (ContinuousMap.ext fun θ ↦ by
          rw [realExpHistoryX_apply, ContinuousMap.smul_apply, realExpHistoryX_apply, smul_comm]) }
    (‖B‖ * Real.exp (|r| * τ))
    (fun x ↦ by
      refine (B.le_opNorm _).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
      refine (ContinuousMap.norm_le _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg x))).mpr
        fun θ ↦ ?_
      rw [realExpHistoryX_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg x)
      calc r * (θ : ℝ) ≤ |r * (θ : ℝ)| := le_abs_self _
        _ = |r| * |(θ : ℝ)| := abs_mul _ _
        _ ≤ |r| * τ := mul_le_mul_of_nonneg_left
            (abs_le.mpr ⟨θ.2.1, θ.2.2.trans (by linarith [_hτ])⟩) (abs_nonneg r))

@[simp]
theorem expEvalOp_apply {τ : ℝ} (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) (r : ℝ)
    (x : X) : expEvalOp hτ B r x = B (realExpHistoryX τ r x) := rfl

@[simp]
theorem expEvalOp_zero {τ : ℝ} (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    expEvalOp hτ B 0 = abstractConstEval B := by
  ext x; rw [expEvalOp_apply, realExpHistoryX_zero, abstractConstEval_apply]

theorem isPositiveLinearMap_expEvalOp [PartialOrder X] [PosSMulMono ℝ X] {τ : ℝ} (hτ : 0 ≤ τ)
    {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X} (hB : IsPositiveLinearMap B) (r : ℝ) :
    IsPositiveLinearMap (expEvalOp hτ B r) := fun _ hx ↦
  hB fun _ ↦ smul_nonneg (Real.exp_pos _).le hx

private lemma abs_exp_mul_sub_le_of_lt {τ θ M a b : ℝ} (hτ : 0 ≤ τ) (hθ : θ ∈ Set.Icc (-τ) 0)
    (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : a < b) :
    |Real.exp (b * θ) - Real.exp (a * θ)| ≤ τ * Real.exp (M * τ) * (b - a) := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (t * θ)
  have hg_d : ∀ t : ℝ, HasDerivAt g (Real.exp (t * θ) * θ) t := fun t ↦ by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id t).mul_const θ).exp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g _ hab
    (fun t _ ↦ (hg_d t).continuousAt.continuousWithinAt) (fun t _ ↦ hg_d t)
  have hce : Real.exp (b * θ) - Real.exp (a * θ) = (Real.exp (c * θ) * θ) * (b - a) := by
    have hmul := congrArg (· * (b - a)) hslope
    rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne'] at hmul
    exact hmul.symm
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  have hc_abs : |c| ≤ M := by
    have h1 : -M ≤ a := neg_le.mpr ((neg_le_abs a).trans ha)
    have h2 : b ≤ M := (le_abs_self b).trans hb
    exact abs_le.mpr ⟨by linarith [hc.1], by linarith [hc.2]⟩
  have hθ_abs : |θ| ≤ τ := abs_le.mpr ⟨hθ.1, hθ.2.trans hτ⟩
  have hc_exp : Real.exp (c * θ) ≤ Real.exp (M * τ) := by
    refine Real.exp_le_exp.mpr ?_
    calc c * θ ≤ |c * θ| := le_abs_self _
      _ = |c| * |θ| := abs_mul _ _
      _ ≤ M * τ := mul_le_mul hc_abs hθ_abs (abs_nonneg _) hM
  rw [hce, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (sub_pos.mpr hab)]
  calc Real.exp (c * θ) * |θ| * (b - a)
      ≤ (Real.exp (M * τ) * τ) * (b - a) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hc_exp hθ_abs (abs_nonneg _) (Real.exp_nonneg _))
          (sub_pos.mpr hab).le
    _ = τ * Real.exp (M * τ) * (b - a) := by ring

private lemma abs_exp_mul_sub_le {τ θ M a b : ℝ} (hτ : 0 ≤ τ) (hθ : θ ∈ Set.Icc (-τ) 0)
    (ha : |a| ≤ M) (hb : |b| ≤ M) :
    |Real.exp (b * θ) - Real.exp (a * θ)| ≤ τ * Real.exp (M * τ) * |b - a| := by
  have hM : 0 ≤ M := (abs_nonneg a).trans ha
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [abs_of_pos (sub_pos.mpr hab)]
    exact abs_exp_mul_sub_le_of_lt hτ hθ ha hb hab
  · simp only [sub_self, abs_zero, mul_zero, le_refl]
  · rw [abs_sub_comm (Real.exp (b * θ)), abs_sub_comm b a, abs_of_pos (sub_pos.mpr hba)]
    exact abs_exp_mul_sub_le_of_lt hτ hθ hb ha hba

theorem continuous_expEvalOp {τ : ℝ} (hτ : 0 ≤ τ) (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    Continuous (expEvalOp hτ B) := by
  rw [continuous_iff_continuousAt]
  intro r₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  set K : ℝ := ‖B‖ * τ * Real.exp ((|r₀| + 1) * τ)
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨min 1 (ε / (K + 1)), lt_min zero_lt_one (by positivity), fun r hr ↦ ?_⟩
  have hr1 : |r - r₀| < 1 := by simpa [Real.dist_eq] using hr.trans_le (min_le_left _ _)
  have hr2 : |r - r₀| < ε / (K + 1) := by simpa [Real.dist_eq] using hr.trans_le (min_le_right _ _)
  have hr_bd : |r| ≤ |r₀| + 1 := by
    calc |r| = |(r - r₀) + r₀| := by ring_nf
      _ ≤ |r - r₀| + |r₀| := abs_add_le _ _
      _ ≤ 1 + |r₀| := add_le_add hr1.le le_rfl
      _ = |r₀| + 1 := add_comm _ _
  have hr₀_bd : |r₀| ≤ |r₀| + 1 := le_add_of_nonneg_right zero_le_one
  rw [dist_eq_norm]
  have hop : ‖expEvalOp hτ B r - expEvalOp hτ B r₀‖ ≤ K * |r - r₀| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK_nn (abs_nonneg _)) fun x ↦ ?_
    rw [sub_apply, expEvalOp_apply, expEvalOp_apply, ← map_sub]
    refine (B.le_opNorm _).trans ?_
    calc ‖B‖ * ‖realExpHistoryX τ r x - realExpHistoryX τ r₀ x‖
        ≤ ‖B‖ * (τ * Real.exp ((|r₀| + 1) * τ) * |r - r₀| * ‖x‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg B)
          refine (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ ?_
          rw [ContinuousMap.sub_apply, realExpHistoryX_apply, realExpHistoryX_apply, ← sub_smul,
            norm_smul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right
            (abs_exp_mul_sub_le hτ θ.2 hr₀_bd hr_bd) (norm_nonneg x)
      _ = K * |r - r₀| * ‖x‖ := by dsimp only [K]; ring
  calc ‖expEvalOp hτ B r - expEvalOp hτ B r₀‖ ≤ K * |r - r₀| := hop
    _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left hr2.le hK_nn
    _ < (K + 1) * (ε / (K + 1)) := by gcongr; linarith
    _ = ε := by field_simp

end ExpEval

section StabilityAbs

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X]

omit [OrderClosedTopology X] in
private lemma integral_nonneg_of_isClosed_nonneg {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (hclosed : IsClosed {x : X | 0 ≤ x}) {f : α → X}
    (hf : Integrable f μ) (hnn : ∀ᵐ a ∂μ, 0 ≤ f a) :
    0 ≤ ∫ a, f a ∂μ := by
  by_contra hnot
  have hconv : Convex ℝ {x : X | 0 ≤ x} := fun x hx y hy a b ha hb _ ↦
    add_nonneg (smul_nonneg ha hx) (smul_nonneg hb hy)
  obtain ⟨φ, u, hφ_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hu_pos : 0 < u := by
    have h0 := hφ_lt 0 (le_refl (0 : X))
    rwa [_root_.map_zero φ] at h0
  have hφ_nonpos (y : X) (hy : 0 ≤ y) : φ y ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let c : ℝ := (u + 1) / φ y
    have hc : 0 ≤ c := div_nonneg (by linarith) hpos.le
    have hlt := hφ_lt (c • y) (smul_nonneg hc hy)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hpos.ne'] at hlt
    linarith
  have hint_nonpos : ∫ a, φ (f a) ∂μ ≤ 0 :=
    integral_nonpos_of_ae (hnn.mono fun a ha ↦ hφ_nonpos (f a) ha)
  rw [φ.integral_comp_comm hf] at hint_nonpos
  linarith

omit [CompleteSpace X] in
private lemma isSolidCone_nonneg_abstract (τ : ℝ) {e : X}
    (he : e ∈ interior {x : X | 0 ≤ x}) :
    IsSolidCone {φ : C(Set.Icc (-τ) 0, X) | 0 ≤ φ} :=
  ⟨isProperConvexCone_nonneg_of_orderClosed,
    ⟨abstractConstHistory τ e, abstractConstHistory_mem_interior he⟩⟩

omit [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [OrderClosedTopology X] in
private lemma exists_semigroup_vadd_constEval (T_A : StronglyContinuousSemigroup X)
    {τ : ℝ} (B : C(Set.Icc (-τ) 0, X) →L[ℝ] X) :
    ∃ S_full : StronglyContinuousSemigroup X,
      S_full.generator = (abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator := by
  obtain ⟨ω, M, hb⟩ := T_A.existsGrowthBound
  obtain ⟨S, hgen, _⟩ := T_A.exists_generator_eq_vadd hb (abstractConstEval B)
  exact ⟨S, hgen⟩

omit [CompleteSpace X] [PartialOrder X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
  [OrderClosedTopology X] in
private lemma exists_lt_hasGrowthBound_of_growthBound_lt
    {S : StronglyContinuousSemigroup X} {ω₀ : ℝ} (hlt : S.growthBound < (ω₀ : EReal)) :
    ∃ ω M : ℝ, ω < ω₀ ∧ S.HasGrowthBound ω M := by
  rw [S.growthBound_def] at hlt
  obtain ⟨_, ⟨ω, ⟨M, hb⟩, rfl⟩, hω⟩ := sInf_lt_iff.mp hlt
  exact ⟨ω, M, EReal.coe_lt_coe_iff.mp hω, hb⟩

private lemma growthBound_abstractFdeSemigroup_le_of_nonneg
    (T_A : StronglyContinuousSemigroup X) (hTA_pos : T_A.IsPositive)
    (hTA_comp : T_A.IsImmediatelyCompact) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {τ : ℝ} (hτ : 0 ≤ τ) {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X}
    (hB_pos : IsPositiveLinearMap B)
    {S_full : StronglyContinuousSemigroup X}
    (hgen_full : S_full.generator = (abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)
    (hQ_nn : 0 ≤ (abstractFdeSemigroup T_A hτ B).growthBound) :
    (abstractFdeSemigroup T_A hτ B).growthBound ≤ S_full.growthBound := by
  let Q := abstractFdeSemigroup T_A hτ B
  have hQ_pos : Q.IsPositive := fun t _ hφ ↦
    isPositiveLinearMap_abstractFdeSemigroup T_A
      (fun s x hx ↦ hTA_pos s x hx) hτ hB_pos t hφ
  have hQ_comp : IsCompactOperator (Q.realOperator (τ + 1) :
      C(Set.Icc (-τ) 0, X) → C(Set.Icc (-τ) 0, X)) := by
    rw [Q.realOperator_def]
    exact isCompactOperator_abstractFdeSemigroup_of_gt T_A hTA_comp hτ B (by
      rw [Real.coe_toNNReal _ (by linarith)]; linarith)
  have hQ_ne_bot : Q.growthBound ≠ ⊥ := fun hbot ↦ by
    rw [hbot] at hQ_nn
    exact absurd hQ_nn (by decide)
  obtain ⟨φ, hφ_nn, hφ_ne, hφ_eig⟩ :=
    exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator
      hQ_pos (isSolidCone_nonneg_abstract τ he).isTotalCone
      (by linarith : (0 : ℝ) < τ + 1) hQ_comp hQ_ne_bot
  set ω₀ : ℝ := Q.growthBound.toReal
  have hω₀_nn : 0 ≤ ω₀ := by
    dsimp only [ω₀]
    exact EReal.toReal_nonneg hQ_nn
  have hω₀_eq : (ω₀ : EReal) = Q.growthBound := EReal.coe_toReal Q.growthBound_lt_top.ne hQ_ne_bot
  have hQt_eq : ∀ t : ℝ, 0 ≤ t → Q.realOperator t (φ : C(Set.Icc (-τ) 0, X)) =
      Real.exp (ω₀ * t) • (φ : C(Set.Icc (-τ) 0, X)) := fun t ht ↦
    realOperator_apply_eq_exp_smul_of_generator_eq Q hφ_eig ht
  let t₀ : Set.Icc (-τ) 0 := ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
  let x₀ : X := (φ : C(Set.Icc (-τ) 0, X)) t₀
  have hx₀_nn : 0 ≤ x₀ := hφ_nn t₀
  have hφ_form : ∀ θ : Set.Icc (-τ) 0,
      (φ : C(Set.Icc (-τ) 0, X)) θ = Real.exp (ω₀ * (θ : ℝ)) • x₀ := fun θ ↦ by
    have h1 := congrArg (fun g : C(Set.Icc (-τ) 0, X) ↦ g θ)
      (hQt_eq (-(θ : ℝ)) (neg_nonneg.mpr θ.2.2))
    rw [Q.realOperator_def, abstractFdeSemigroup_apply,
      Real.coe_toNNReal _ (neg_nonneg.mpr θ.2.2), neg_add_cancel,
      abstractFdeSolution_of_mem_Icc T_A hτ B _ t₀] at h1
    change x₀ = Real.exp (ω₀ * -(θ : ℝ)) • (φ : C(Set.Icc (-τ) 0, X)) θ at h1
    have h2 := congrArg (fun z : X ↦ Real.exp (ω₀ * (θ : ℝ)) • z) h1
    rw [smul_smul, ← Real.exp_add, mul_neg, add_neg_cancel, Real.exp_zero, one_smul] at h2
    exact h2.symm
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ hφ_ne <| ContinuousMap.ext fun θ ↦ by
    rw [hφ_form θ, h0, smul_zero]; rfl
  have hφ_le : (φ : C(Set.Icc (-τ) 0, X)) ≤ abstractConstHistory τ x₀ := fun θ ↦ by
    change (φ : C(Set.Icc (-τ) 0, X)) θ ≤ abstractConstHistory τ x₀ θ
    rw [hφ_form θ, abstractConstHistory_apply]
    calc Real.exp (ω₀ * (θ : ℝ)) • x₀ ≤ (1 : ℝ) • x₀ :=
          smul_le_smul_of_nonneg_right
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hω₀_nn θ.2.2)) hx₀_nn
      _ = x₀ := one_smul _ _
  let bφ : X := B (φ : C(Set.Icc (-τ) 0, X))
  have hconv_lim : Tendsto (fun t : ℝ ↦
      t⁻¹ • ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ))
      (𝓝[>] 0) (𝓝 bφ) := by
    have htend_TA : Tendsto (fun s : ℝ ↦ ‖T_A.realOperator s bφ - bφ‖) (𝓝[>] 0) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp <| by
        simpa only [T_A.realOperator_zero_apply, sub_self] using
          ((T_A.realOperator_continuousAt_zero bφ).tendsto.mono_left nhdsWithin_le_nhds).sub
            (tendsto_const_nhds (x := bφ))
    have htend_exp : Tendsto (fun s : ℝ ↦ ‖(Real.exp (ω₀ * s) - 1) • bφ‖) (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ ‖(Real.exp (ω₀ * s) - 1) • bφ‖) 0 := by fun_prop
      simpa only [mul_zero, Real.exp_zero, sub_self, zero_smul, norm_zero] using
        hc.tendsto.mono_left nhdsWithin_le_nhds
    rw [Metric.tendsto_nhds]
    intro ε hε
    set ε₁ : ℝ := ε / (2 * (Real.exp ω₀ + 1))
    have hε₁_pos : 0 < ε₁ := by positivity
    obtain ⟨δ₁, hδ₁, hδ₁_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_TA ε₁ hε₁_pos
    obtain ⟨δ₂, hδ₂, hδ₂_spec⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend_exp (ε / 2) (half_pos hε)
    refine (nhdsGT_basis_Ioc (0 : ℝ)).mem_iff.mpr
      ⟨min 1 (min (δ₁ / 2) (δ₂ / 2)),
        lt_min zero_lt_one (lt_min (half_pos hδ₁) (half_pos hδ₂)), fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have ht_le_one : t ≤ 1 := ht.2.trans (min_le_left _ _)
    have hsplit_int :
        t⁻¹ • (∫ r in Set.Ioc 0 t,
            T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ)) - bφ =
          t⁻¹ • ∫ r in Set.Ioc 0 t,
            (Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ) +
              (Real.exp (ω₀ * r) - 1) • bφ) := by
      have hint1 : IntegrableOn
          (fun r ↦ Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ))
          (Set.Ioc 0 t) volume :=
        ((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul
          ((T_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
            continuousOn_const).sub continuousOn_const)).integrableOn_compact
              isCompact_Icc).mono_set Ioc_subset_Icc_self)
      have hint2 : IntegrableOn (fun r ↦ (Real.exp (ω₀ * r) - 1) • bφ)
          (Set.Ioc 0 t) volume :=
        ((((((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
          continuous_const).smul continuous_const).continuousOn).integrableOn_compact
            isCompact_Icc).mono_set Ioc_subset_Icc_self)
      have hcongr :
          (∫ r in Set.Ioc 0 t,
              Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ)) +
            (∫ r in Set.Ioc 0 t, (Real.exp (ω₀ * r) - 1) • bφ) =
          (∫ r in Set.Ioc 0 t, T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ)) -
            t • bφ := by
        have hid : (fun r ↦ Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ) +
              (Real.exp (ω₀ * r) - 1) • bφ) =
            fun r ↦ T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ) - bφ := funext fun r ↦ by
          rw [map_smul]; module
        rw [← integral_add hint1 hint2, setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
          congrFun hid r]
        have hint3 : IntegrableOn
            (fun r ↦ T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ)) (Set.Ioc 0 t) volume :=
          (((T_A.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
              continuous_const).continuousOn).integrableOn_compact isCompact_Icc).mono_set
                Ioc_subset_Icc_self)
        rw [integral_sub hint3 (integrableOn_const (hs := measure_Ioc_lt_top.ne)),
          setIntegral_const, Real.volume_real_Ioc_of_le ht_pos.le, sub_zero]
      rw [integral_add hint1 hint2, hcongr, smul_sub, inv_smul_smul₀ ht_pos.ne']
    change dist _ _ < ε
    rw [dist_eq_norm, hsplit_int, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
    have hexp_t_lt : |Real.exp (ω₀ * t) - 1| * ‖bφ‖ < ε / 2 := by
      have hd : dist t 0 < δ₂ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact (ht.2.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
          (half_lt_self hδ₂)
      have hsp := hδ₂_spec ht_pos hd
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_smul,
        Real.norm_eq_abs] at hsp
    have hbd_int := norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top (μ := volume))
      fun r (hr : r ∈ Set.Ioc 0 t) ↦ by
        have hTA_sub : ‖T_A.realOperator (t - r) bφ - bφ‖ < ε₁ := by
          rcases eq_or_lt_of_le hr.2 with rfl | hr_lt
          · rw [sub_self, T_A.realOperator_zero_apply, sub_self, norm_zero]; exact hε₁_pos
          · have hd : dist (t - r) 0 < δ₁ := by
              rw [Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hr_lt)]
              exact ((by linarith [hr.1] : t - r ≤ t).trans
                (ht.2.trans ((min_le_right _ _).trans (min_le_left _ _)))).trans_lt
                  (half_lt_self hδ₁)
            have hsp := hδ₁_spec (sub_pos.mpr hr_lt) hd
            rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hsp
        have hexp_r_le : Real.exp (ω₀ * r) ≤ Real.exp (ω₀ * t) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.2 hω₀_nn)
        have hdiff_r_lt : |Real.exp (ω₀ * r) - 1| * ‖bφ‖ < ε / 2 := by
          have h1_le_r : 1 ≤ Real.exp (ω₀ * r) :=
            Real.one_le_exp (mul_nonneg hω₀_nn hr.1.le)
          have h1_le_t : 1 ≤ Real.exp (ω₀ * t) :=
            Real.one_le_exp (mul_nonneg hω₀_nn ht_pos.le)
          rw [abs_of_nonneg (sub_nonneg.mpr h1_le_r)]
          rw [abs_of_nonneg (sub_nonneg.mpr h1_le_t)] at hexp_t_lt
          exact lt_of_le_of_lt
            (mul_le_mul_of_nonneg_right (sub_le_sub_right hexp_r_le 1) (norm_nonneg _))
            hexp_t_lt
        have hexp_t_le_1 : Real.exp (ω₀ * t) ≤ Real.exp ω₀ :=
          Real.exp_le_exp.mpr (mul_le_of_le_one_right hω₀_nn ht_le_one)
        calc ‖Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ) +
                (Real.exp (ω₀ * r) - 1) • bφ‖
            ≤ ‖Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ)‖ +
                ‖(Real.exp (ω₀ * r) - 1) • bφ‖ := norm_add_le _ _
          _ = Real.exp (ω₀ * r) * ‖T_A.realOperator (t - r) bφ - bφ‖ +
                |Real.exp (ω₀ * r) - 1| * ‖bφ‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
                Real.norm_eq_abs]
          _ ≤ Real.exp ω₀ * ε₁ + ε / 2 := add_le_add
              (mul_le_mul (hexp_r_le.trans hexp_t_le_1) hTA_sub.le
                (norm_nonneg _) (Real.exp_nonneg _)) hdiff_r_lt.le
    rw [Real.volume_real_Ioc_of_le ht_pos.le, sub_zero] at hbd_int
    have hmul_inv : t⁻¹ * ((Real.exp ω₀ * ε₁ + ε / 2) * t) = Real.exp ω₀ * ε₁ + ε / 2 := by
      rw [mul_comm _ t, ← mul_assoc, inv_mul_cancel₀ ht_pos.ne', one_mul]
    have hterm1 : Real.exp ω₀ * ε₁ < ε / 2 := by
      dsimp only [ε₁]
      rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
      nlinarith [Real.exp_pos ω₀]
    calc t⁻¹ * ‖∫ r in Set.Ioc 0 t,
            (Real.exp (ω₀ * r) • (T_A.realOperator (t - r) bφ - bφ) +
              (Real.exp (ω₀ * r) - 1) • bφ)‖
        ≤ t⁻¹ * ((Real.exp ω₀ * ε₁ + ε / 2) * t) :=
          mul_le_mul_of_nonneg_left hbd_int (inv_pos.mpr ht_pos).le
      _ = Real.exp ω₀ * ε₁ + ε / 2 := hmul_inv
      _ < ε / 2 + ε / 2 := by linarith
      _ = ε := add_halves ε
  have htend_TA_gen :
      Tendsto (fun t : ℝ ↦ (1 / t) • (T_A.realOperator t x₀ - x₀))
        (𝓝[>] 0) (𝓝 (ω₀ • x₀ - bφ)) := by
    have hlhs : Tendsto (fun t : ℝ ↦ ((Real.exp (ω₀ * t) - 1) / t) • x₀)
        (𝓝[>] 0) (𝓝 (ω₀ • x₀)) := by
      simpa only [one_smul] using
        ((Real.tendsto_exp_mul_sub_one_div ω₀).mono_left (nhdsGT_le_nhdsNE 0)).smul
          (tendsto_const_nhds (x := x₀))
    refine (hlhs.sub hconv_lim).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    obtain ⟨hu_c, _, hu_duh⟩ := isAbstractFdeMildSolution_abstractFdeSolution
      T_A hτ B (φ : C(Set.Icc (-τ) 0, X))
    have hu_t : abstractFdeSolution T_A hτ B (φ : C(Set.Icc (-τ) 0, X)) t =
        Real.exp (ω₀ * t) • x₀ := by
      have h1 := congrArg (fun g : C(Set.Icc (-τ) 0, X) ↦ g t₀) (hQt_eq t ht.le)
      rwa [Q.realOperator_def, abstractFdeSemigroup_apply,
        Real.coe_toNNReal t ht.le, add_zero] at h1
    have hcl_eq : ∀ r ∈ Set.Ioc 0 t,
        B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B
          (φ : C(Set.Icc (-τ) 0, X))) hu_c r) = Real.exp (ω₀ * r) • bφ := fun r hr ↦ by
      have hseg : clampedHistorySegment τ (abstractFdeSolution T_A hτ B
          (φ : C(Set.Icc (-τ) 0, X))) hu_c r = Real.exp (ω₀ * r) • (φ : C(Set.Icc (-τ) 0, X)) := by
        ext θ
        rw [clampedHistorySegment_apply_of_nonneg _ hr.1.le, ContinuousMap.smul_apply]
        have h1 := congrArg (fun g : C(Set.Icc (-τ) 0, X) ↦ g θ) (hQt_eq r hr.1.le)
        rwa [Q.realOperator_def, abstractFdeSemigroup_apply, Real.coe_toNNReal r hr.1.le] at h1
      rw [hseg, map_smul]
    have hm := hu_duh t ht.le
    rw [hu_t, T_A.duhamel_apply] at hm
    have hcongr :
        ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r)
            (B (clampedHistorySegment τ (abstractFdeSolution T_A hτ B ↑φ) hu_c r)) =
          ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ) :=
      setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by rw [hcl_eq r hr]
    have hsub : Real.exp (ω₀ * t) • x₀ - x₀ =
        (T_A.realOperator t x₀ - x₀) +
          ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ) := by
      calc Real.exp (ω₀ * t) • x₀ - x₀
          = (T_A.realOperator t x₀ + ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r)
              (B (clampedHistorySegment τ _ hu_c r))) - x₀ := by rw [hm]
        _ = (T_A.realOperator t x₀ - x₀) +
              ∫ r in Set.Ioc 0 t, T_A.realOperator (t - r) (Real.exp (ω₀ * r) • bφ) := by
            rw [hcongr]; abel
    have hinv : t⁻¹ • (Real.exp (ω₀ * t) • x₀ - x₀) =
        ((Real.exp (ω₀ * t) - 1) / t) • x₀ := by
      rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul]
    rw [← hinv, hsub, smul_add, one_div, add_sub_cancel_right]
  have hx₀_dom : x₀ ∈ T_A.domain := (T_A.mem_domain_iff_tendsto x₀).mpr ⟨_, htend_TA_gen⟩
  have hx₀_gen : T_A.generator ⟨x₀, by rw [T_A.generator_domain]; exact hx₀_dom⟩ =
      ω₀ • x₀ - bφ :=
    T_A.generator_eq_of_tendsto hx₀_dom htend_TA_gen
  have hx₀_full : x₀ ∈ S_full.generator.domain := by
    rw [hgen_full, LinearPMap.vadd_domain, T_A.generator_domain]
    exact hx₀_dom
  have hSfull_eq : S_full.generator ⟨x₀, hx₀_full⟩ =
      abstractConstEval B x₀ + (ω₀ • x₀ - bφ) := by
    have hgr : S_full.generator.graph =
        ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).graph :=
      congrArg LinearPMap.graph hgen_full
    have hmem_g : (x₀, (S_full.generator ⟨x₀, hx₀_full⟩ : X)) ∈
        ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).graph := by
      rw [← hgr]
      exact S_full.generator.mem_graph ⟨x₀, hx₀_full⟩
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_g
    have hy_vadd : x₀ ∈ ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).domain := by
      rw [LinearPMap.vadd_domain, T_A.generator_domain]
      exact hx₀_dom
    have hy_eq : y = ⟨x₀, hy_vadd⟩ := Subtype.ext hy1
    dsimp only at hy2
    rw [← hy2, hy_eq, LinearPMap.vadd_apply]
    change abstractConstEval B x₀ + T_A.generator ⟨x₀, _⟩ = _
    rw [← hx₀_gen]
  by_contra! hlt
  rw [← hω₀_eq] at hlt
  obtain ⟨ω', M', hω'_lt, hb'⟩ := exists_lt_hasGrowthBound_of_growthBound_lt hlt
  have hSfull_pos : S_full.IsPositive :=
    isPositive_of_generator_eq_vadd hTA_pos (IsPositiveLinearMap.abstractConstEval hB_pos) hgen_full
  have hmem_res : ω₀ ∈ S_full.generator.resolventSet :=
    S_full.mem_resolventSet_generator hb' hω'_lt
  have hdiff_le : ω₀ • x₀ - S_full.generator ⟨x₀, hx₀_full⟩ ≤ 0 := by
    have hle : bφ ≤ abstractConstEval B x₀ := by
      rw [abstractConstEval_apply]
      exact hB_pos.monotone hφ_le
    rw [hSfull_eq]
    have heq : ω₀ • x₀ - (abstractConstEval B x₀ + (ω₀ • x₀ - bφ)) =
        -(abstractConstEval B x₀ - bφ) := by abel
    rw [heq, neg_nonpos, sub_nonneg]
    exact hle
  have hres_le : S_full.generator.resolvent ω₀ (ω₀ • x₀ - S_full.generator ⟨x₀, hx₀_full⟩) ≤ 0 := by
    have hnn := StronglyContinuousSemigroup.IsPositive.resolvent_nonneg
      isClosed_Ici hSfull_pos hb' hω'_lt (neg_nonneg.mpr hdiff_le)
    rwa [map_neg, neg_nonneg] at hnn
  have hfix : S_full.generator.resolvent ω₀ (ω₀ • x₀ - S_full.generator ⟨x₀, hx₀_full⟩) = x₀ :=
    (LinearPMap.isResolventAt_resolvent hmem_res).apply_smul_sub ⟨x₀, hx₀_full⟩
  rw [hfix] at hres_le
  exact hx₀_ne (le_antisymm hres_le hx₀_nn)

private lemma growthBound_abstractFdeSemigroup_eq_zero_of_eq_zero
    (T_A : StronglyContinuousSemigroup X) (hTA_pos : T_A.IsPositive)
    (hTA_comp : T_A.IsImmediatelyCompact) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {τ : ℝ} (hτ : 0 ≤ τ) {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X}
    (hB_pos : IsPositiveLinearMap B)
    {S_full : StronglyContinuousSemigroup X}
    (hgen_full : S_full.generator = (abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)
    (hS_zero : S_full.growthBound = 0) :
    (abstractFdeSemigroup T_A hτ B).growthBound = 0 := by
  let Q := abstractFdeSemigroup T_A hτ B
  have hSfull_pos : S_full.IsPositive :=
    isPositive_of_generator_eq_vadd hTA_pos (IsPositiveLinearMap.abstractConstEval hB_pos) hgen_full
  have hSfull_comp : S_full.IsImmediatelyCompact :=
    isImmediatelyCompact_of_generator_eq_vadd hTA_comp hgen_full
  obtain ⟨v, _, hv_ne, hv_eig⟩ :=
    exists_nonneg_eigenvector_generator_of_isPositive_of_isCompactOperator
      hSfull_pos (isSolidCone_nonneg_abstract 0 he |> fun _ ↦
        IsSolidCone.isTotalCone ⟨isProperConvexCone_nonneg_of_orderClosed, ⟨e, he⟩⟩)
      zero_lt_one
      (StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hSfull_comp 1 zero_lt_one)
      (hS_zero ▸ EReal.coe_ne_bot 0)
  rw [hS_zero, EReal.toReal_zero, zero_smul] at hv_eig
  set v₀ : X := (v : X)
  have hv₀_dom : v₀ ∈ T_A.domain := by
    rw [← T_A.generator_domain, ← LinearPMap.vadd_domain (abstractConstEval B : X →ₗ[ℝ] X),
      ← hgen_full]
    exact v.property
  have hTA_v₀ : T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩ =
      -B (abstractConstHistory τ v₀) := by
    have hv_vadd : v₀ ∈ ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).domain := by
      rw [LinearPMap.vadd_domain, T_A.generator_domain]
      exact hv₀_dom
    have hgr : S_full.generator.graph =
        ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).graph :=
      congrArg LinearPMap.graph hgen_full
    have hmem_g : (v₀, (S_full.generator v : X)) ∈
        ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).graph := by
      rw [← hgr]
      exact S_full.generator.mem_graph v
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_g
    have hy_eq : y = ⟨v₀, hv_vadd⟩ := Subtype.ext hy1
    have hsum : abstractConstEval B v₀ +
        T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩ = 0 := by
      have h1 : ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) y = 0 := by
        rw [hy2, hv_eig]
      rw [hy_eq, LinearPMap.vadd_apply] at h1
      exact h1
    rw [abstractConstEval_apply] at hsum
    exact eq_neg_of_add_eq_zero_right hsum
  let φ : C(Set.Icc (-τ) 0, X) := abstractConstHistory τ v₀
  have hconst_mild : IsAbstractFdeMildSolution T_A hτ B φ (fun _ ↦ v₀) := by
    refine ⟨continuousOn_const, fun _ ↦ rfl, fun t ht ↦ ?_⟩
    rw [T_A.duhamel_apply]
    have hftc : ∫ s in (0 : ℝ)..t,
        T_A.realOperator s (T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩) =
        T_A.realOperator t v₀ - v₀ := by
      have hc : ContinuousOn (fun s ↦ T_A.realOperator s v₀) (Set.Icc 0 t) :=
        (T_A.continuous_realOperator_apply v₀).continuousOn
      have hiiv : IntervalIntegrable
          (fun s ↦ T_A.realOperator s
            (T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩)) volume 0 t :=
        (T_A.continuous_realOperator_apply _).intervalIntegrable 0 t
      simpa only [T_A.realOperator_zero_apply] using
        intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hc
          (fun s hs ↦ (T_A.realOperator_hasDerivWithinAt_map_generator
            ⟨v₀, hv₀_dom⟩ hs.1.le).mono Ioi_subset_Ici_self)
          hiiv
    have hsub_var :
        ∫ s in (0 : ℝ)..t, T_A.realOperator (t - s) (B φ) =
          ∫ u in (0 : ℝ)..t, T_A.realOperator u (B φ) := by
      simpa only [sub_zero, sub_self] using
        intervalIntegral.integral_comp_sub_left
          (fun u ↦ T_A.realOperator u (B φ)) t (a := 0) (b := t)
    have hseg_const : ∀ r : ℝ,
        B (clampedHistorySegment τ (fun _ ↦ v₀) continuousOn_const r) = B φ := fun r ↦
      congrArg B (ContinuousMap.ext fun _ ↦ rfl)
    rw [setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by rw [hseg_const r],
      ← intervalIntegral.integral_of_le ht, hsub_var]
    have hneg_int :
        ∫ s in (0 : ℝ)..t, T_A.realOperator s (B φ) =
          -(∫ s in (0 : ℝ)..t,
            T_A.realOperator s
              (T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩)) := by
      have hfn : (fun s ↦ T_A.realOperator s
          (T_A.generator ⟨v₀, by rw [T_A.generator_domain]; exact hv₀_dom⟩)) =
          fun s ↦ -T_A.realOperator s (B φ) := funext fun s ↦ by rw [hTA_v₀, map_neg]
      rw [hfn, intervalIntegral.integral_neg, neg_neg]
    rw [hneg_int, hftc]
    change v₀ = T_A.realOperator t v₀ + -(T_A.realOperator t v₀ - v₀)
    abel
  have hQ_fix : ∀ t : ℝ≥0, Q t φ = φ := fun t ↦ ContinuousMap.ext fun θ ↦ by
    rw [abstractFdeSemigroup_apply]
    exact (hconst_mild.eqOn_abstractFdeSolution
      (show -τ ≤ (t : ℝ) + (θ : ℝ) by linarith [t.coe_nonneg, θ.2.1])).symm
  have hφ_ne : φ ≠ 0 := fun h0 ↦ hv_ne <| by
    have h := congrArg (fun g : C(Set.Icc (-τ) 0, X) ↦ g ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩) h0
    simpa [φ] using h
  have hQ_nn : 0 ≤ Q.growthBound := by
    by_contra! hlt
    obtain ⟨ω, M, hω_neg, hbQ⟩ := exists_lt_hasGrowthBound_of_growthBound_lt (ω₀ := 0)
      (by simpa only [EReal.coe_zero] using hlt)
    have hM_pos : 0 < M := zero_lt_one.trans_le hbQ.one_le
    obtain ⟨t, ht_gt, ht_exp⟩ : ∃ t : ℝ, 0 ≤ t ∧ M * Real.exp (ω * t) < 1 := by
      have htend : Tendsto (fun t : ℝ ↦ M * Real.exp (ω * t)) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, id_eq, mul_zero] using
          (Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg hω_neg)).const_mul M
      obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
      exact ⟨max T₀ 0, le_max_right _ _, hT₀ _ (le_max_left _ _)⟩
    have hnorm_ge : 1 ≤ ‖Q.realOperator t‖ := by
      have h1 : ‖Q.realOperator t φ‖ = ‖φ‖ := by
        rw [Q.realOperator_def, hQ_fix t.toNNReal]
      have h2 := (Q.realOperator t).le_opNorm φ
      rw [h1] at h2
      exact le_of_mul_le_mul_right (by simpa only [one_mul] using h2) (norm_pos_iff.mpr hφ_ne)
    linarith [hbQ.bound t ht_gt]
  exact le_antisymm
    ((growthBound_abstractFdeSemigroup_le_of_nonneg T_A hTA_pos hTA_comp he hτ hB_pos
      hgen_full hQ_nn).trans_eq hS_zero)
    hQ_nn

private lemma zero_lt_growthBound_abstractFdeSemigroup_of_pos
    (hnorm : IsNormalCone X) (T_A : StronglyContinuousSemigroup X) (hTA_pos : T_A.IsPositive)
    (hTA_comp : T_A.IsImmediatelyCompact) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
    {τ : ℝ} (hτ : 0 ≤ τ) {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X}
    (hB_pos : IsPositiveLinearMap B)
    {S_full : StronglyContinuousSemigroup X}
    (hgen_full : S_full.generator = (abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)
    (hS_pos : 0 < S_full.growthBound) :
    0 < (abstractFdeSemigroup T_A hτ B).growthBound := by
  by_contra! hQ_le
  let Q := abstractFdeSemigroup T_A hτ B
  obtain ⟨ω_A, M_A, hbA⟩ := T_A.existsGrowthBound
  set b : ℝ := max ω_A 0 + 1
  have hb_pos : 0 < b := by dsimp only [b]; linarith [le_max_right ω_A 0]
  have hω_sub_neg : ω_A - b ≤ -1 := by dsimp only [b]; linarith [le_max_left ω_A 0]
  let S_b : StronglyContinuousSemigroup X := T_A.expShift b
  have hbSb : S_b.HasGrowthBound (ω_A - b) M_A := hbA.expShift
  have hSb_pos : S_b.IsPositive := fun t x hx ↦ by
    dsimp only [S_b]
    rw [T_A.expShift_apply]
    exact smul_nonneg (Real.exp_pos _).le (hTA_pos t x hx)
  have hSb_comp : S_b.IsImmediatelyCompact := by
    rw [StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos]
    intro t ht
    rw [S_b.realOperator_def]
    dsimp only [S_b]
    rw [T_A.expShift_apply]
    have hTcomp : IsCompactOperator (T_A t.toNNReal : X → X) := by
      rw [← T_A.realOperator_def]
      exact StronglyContinuousSemigroup.isImmediatelyCompact_iff_forall_pos.mp hTA_comp t ht
    exact hTcomp.smul _
  have hSb_neg : S_b.growthBound < 0 :=
    (S_b.growthBound_le_of_hasGrowthBound hbSb).trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  let B₀ : X →L[ℝ] X := b • ContinuousLinearMap.id ℝ X + abstractConstEval B
  have hB₀_pos : IsPositiveLinearMap B₀ := fun x hx ↦
    add_nonneg (smul_nonneg hb_pos.le hx) (IsPositiveLinearMap.abstractConstEval hB_pos hx)
  have hTA_vadd_Sb : T_A.generator =
      ((b • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ S_b.generator := by
    dsimp only [S_b]
    rw [T_A.generator_expShift b]
    change T_A.generator = (b • (LinearMap.id : X →ₗ[ℝ] X)) +ᵥ LinearPMap.subScalar T_A.generator b
    rw [LinearPMap.vadd_subScalar, LinearPMap.subScalar_vadd, sub_self, zero_vadd]
  have hSfull_gen_Sb : S_full.generator = (B₀ : X →ₗ[ℝ] X) +ᵥ S_b.generator := by
    rw [hgen_full, hTA_vadd_Sb, ← add_vadd]
    congr 1
    ext x
    dsimp only [B₀]
    simp [add_comm]
  have hr0_gt : 1 < gelfandRadius (B₀ * S_b.generator.resolvent 0) :=
    (zero_lt_growthBound_iff_one_lt_gelfandRadius_resolvent
      hnorm he hSb_pos hSb_comp hSb_neg hB₀_pos hSfull_gen_Sb).mp hS_pos
  let K_op : ℝ → X →L[ℝ] X := fun r ↦
    (b • ContinuousLinearMap.id ℝ X + expEvalOp hτ B r) * S_b.generator.resolvent r
  have hK0_eq : K_op 0 = B₀ * S_b.generator.resolvent 0 := by
    dsimp only [K_op, B₀]; rw [expEvalOp_zero]
  have h0_res : (0 : ℝ) ∈ S_b.generator.resolventSet :=
    S_b.mem_resolventSet_generator hbSb (by linarith)
  have hK0_comp : IsCompactOperator (K_op 0 : X → X) := by
    rw [hK0_eq, ContinuousLinearMap.mul_def, ContinuousLinearMap.coe_comp]
    exact (hSb_comp.hasCompactResolvent_generator.isCompactOperator_resolvent h0_res).clm_comp B₀
  have hK_cont : ContinuousAt K_op 0 := by
    have h1 : ContinuousAt (fun r : ℝ ↦ b • ContinuousLinearMap.id ℝ X + expEvalOp hτ B r) 0 :=
      continuousAt_const.add (continuous_expEvalOp hτ B).continuousAt
    have h2 : ContinuousAt S_b.generator.resolvent 0 :=
      (S_b.generator.analyticOnNhd_resolvent 0 h0_res).continuousAt
    exact (continuous_mul : Continuous fun p : (X →L[ℝ] X) × (X →L[ℝ] X) ↦
      p.1 * p.2).continuousAt.comp (h1.prodMk h2)
  have hrad_cont : ContinuousAt (fun r : ℝ ↦ gelfandRadius (K_op r)) 0 :=
    (continuousAt_gelfandRadius_of_isCompactOperator hK0_comp).comp hK_cont
  have hev_gt : ∀ᶠ r : ℝ in 𝓝 0, 1 < gelfandRadius (K_op r) :=
    hrad_cont.eventually (Ioi_mem_nhds (by dsimp only; rw [hK0_eq]; exact hr0_gt))
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.eventually_nhds_iff.mp hev_gt
  set lam : ℝ := min (r₀ / 2) 1
  have hlam_pos : 0 < lam := lt_min (half_pos hr₀_pos) zero_lt_one
  have hlam_lt_r₀ : dist lam 0 < r₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hlam_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hKlam_gt : 1 < gelfandRadius (K_op lam) := hr₀_ball hlam_lt_r₀
  have hlam_res : lam ∈ S_b.generator.resolventSet :=
    S_b.mem_resolventSet_generator hbSb (by linarith)
  have hQ_lt : Q.growthBound < ((lam / 2 : ℝ) : EReal) :=
    hQ_le.trans_lt (EReal.coe_lt_coe_iff.mpr (half_pos hlam_pos))
  obtain ⟨M_Q, hbQ⟩ := Q.exists_hasGrowthBound_of_growthBound_lt hQ_lt
  have hM_Q_pos : 0 < M_Q := zero_lt_one.trans_le hbQ.one_le
  let φ : C(Set.Icc (-τ) 0, X) := abstractConstHistory τ e
  let u : ℝ → X := abstractFdeSolution T_A hτ B φ
  obtain ⟨hu_c, _, hu_duh⟩ := isAbstractFdeMildSolution_abstractFdeSolution T_A hτ B φ
  let f : ℝ → X := fun r ↦ B (clampedHistorySegment τ u hu_c r)
  let g : ℝ → X := fun r ↦ b • u r + f r
  have hu_cont : Continuous u := continuous_abstractFdeSolution T_A hτ B φ
  have hf_cont : Continuous f := B.continuous.comp (continuous_clampedHistorySegment hτ hu_c)
  have hg_cont : Continuous g := (hu_cont.const_smul b).add hf_cont
  have he_nn : 0 ≤ e := interior_subset he
  have hφ_nn : 0 ≤ φ := fun _ ↦ he_nn
  have hu_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ u t := fun t ht ↦ by
    have hpos := isPositiveLinearMap_abstractFdeSemigroup T_A
      (fun s x hx ↦ hTA_pos s x hx) hτ hB_pos t.toNNReal hφ_nn
      ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩
    change 0 ≤ abstractFdeSemigroup T_A hτ B t.toNNReal φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ at hpos
    rwa [abstractFdeSemigroup_apply, Real.coe_toNNReal t ht, add_zero] at hpos
  have hu_bound : ∀ t : ℝ, 0 ≤ t → ‖u t‖ ≤ M_Q * ‖φ‖ * Real.exp ((lam / 2) * t) := fun t ht ↦ by
    have hnorm0 : ‖u t‖ ≤ ‖Q.realOperator t φ‖ := by
      have hval : u t = Q.realOperator t φ ⟨0, ⟨neg_nonpos.mpr hτ, le_rfl⟩⟩ := by
        rw [Q.realOperator_def, abstractFdeSemigroup_apply, Real.coe_toNNReal t ht, add_zero]
      rw [hval]
      exact (Q.realOperator t φ).norm_coe_le_norm _
    calc ‖u t‖ ≤ ‖Q.realOperator t φ‖ := hnorm0
      _ ≤ ‖Q.realOperator t‖ * ‖φ‖ := (Q.realOperator t).le_opNorm φ
      _ ≤ (M_Q * Real.exp ((lam / 2) * t)) * ‖φ‖ :=
          mul_le_mul_of_nonneg_right (hbQ.bound t ht) (norm_nonneg φ)
      _ = M_Q * ‖φ‖ * Real.exp ((lam / 2) * t) := by ring
  have hseg_bound : ∀ r : ℝ, 0 ≤ r →
      ‖clampedHistorySegment τ u hu_c r‖ ≤ M_Q * ‖φ‖ * Real.exp ((lam / 2) * r) := fun r hr ↦ by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun θ ↦ ?_
    rw [clampedHistorySegment_apply_of_nonneg _ hr]
    by_cases hrθ : r + (θ : ℝ) ≤ 0
    · have hmem : r + (θ : ℝ) ∈ Set.Icc (-τ) 0 := ⟨by linarith [hr, θ.2.1], hrθ⟩
      have hu_eq : u (r + (θ : ℝ)) = φ ⟨r + (θ : ℝ), hmem⟩ :=
        abstractFdeSolution_of_mem_Icc T_A hτ B φ ⟨r + (θ : ℝ), hmem⟩
      rw [hu_eq]
      calc ‖φ ⟨r + (θ : ℝ), hmem⟩‖ ≤ ‖φ‖ := φ.norm_coe_le_norm _
        _ = 1 * ‖φ‖ * 1 := by ring
        _ ≤ M_Q * ‖φ‖ * Real.exp ((lam / 2) * r) := by
            gcongr
            · exact hbQ.one_le
            · exact Real.one_le_exp (mul_nonneg (half_pos hlam_pos).le hr)
    · push Not at hrθ
      calc ‖u (r + (θ : ℝ))‖ ≤ M_Q * ‖φ‖ * Real.exp ((lam / 2) * (r + (θ : ℝ))) :=
            hu_bound _ hrθ.le
        _ ≤ M_Q * ‖φ‖ * Real.exp ((lam / 2) * r) := by
            gcongr
            linarith [θ.2.2]
  set C_g : ℝ := (b + ‖B‖) * M_Q * ‖φ‖
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
  have hg_bound : ∀ r : ℝ, 0 ≤ r → ‖g r‖ ≤ C_g * Real.exp ((lam / 2) * r) := fun r hr ↦ by
    calc ‖b • u r + f r‖ ≤ ‖b • u r‖ + ‖f r‖ := norm_add_le _ _
      _ = b * ‖u r‖ + ‖B (clampedHistorySegment τ u hu_c r)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hb_pos]
      _ ≤ b * (M_Q * ‖φ‖ * Real.exp ((lam / 2) * r)) +
            ‖B‖ * (M_Q * ‖φ‖ * Real.exp ((lam / 2) * r)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hu_bound r hr) hb_pos.le)
            ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hseg_bound r hr) (norm_nonneg B)))
      _ = C_g * Real.exp ((lam / 2) * r) := by dsimp only [C_g]; ring
  have hu_Sb : ∀ t : ℝ, 0 ≤ t → u t = S_b.duhamel g e t := fun t ht ↦ by
    have hm_TA : IsInhomogeneousMildSolution T_A.generator f e u :=
      (isInhomogeneousMildSolution_iff_eqOn_duhamel hf_cont.continuousOn).mpr
        ⟨hu_cont.continuousOn, fun s hs ↦ hu_duh s hs⟩
    have hm_Sb : IsInhomogeneousMildSolution S_b.generator g e u := by
      rw [isInhomogeneousMildSolution_iff]
      refine ⟨inferInstance, hg_cont.continuousOn, hu_cont.continuousOn, hm_TA.apply_zero,
        fun r hr ↦ ?_⟩
      have hdomT := hm_TA.integral_mem_domain hr
      have hdomS : (∫ s in Set.Ioc 0 r, u s) ∈ S_b.generator.domain := by
        rwa [← show T_A.generator.domain = S_b.generator.domain by
          rw [hTA_vadd_Sb, LinearPMap.vadd_domain]]
      have hu_int : IntegrableOn u (Set.Ioc 0 r) volume :=
        (hu_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hmapT := hm_TA.map_integral_eq hr
      have hvadd : T_A.generator ⟨∫ s in Set.Ioc 0 r, u s, hdomT⟩ =
          b • (∫ s in Set.Ioc 0 r, u s) +
            S_b.generator ⟨∫ s in Set.Ioc 0 r, u s, hdomS⟩ := by
        have hgr : T_A.generator.graph =
            (((b • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ
              S_b.generator).graph := congrArg LinearPMap.graph hTA_vadd_Sb
        have hmem_g : (∫ s in Set.Ioc 0 r, u s,
            (T_A.generator ⟨∫ s in Set.Ioc 0 r, u s, hdomT⟩ : X)) ∈
            (((b • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ
              S_b.generator).graph := by
          rw [← hgr]; exact T_A.generator.mem_graph ⟨∫ s in Set.Ioc 0 r, u s, hdomT⟩
        obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp hmem_g
        have hdom_v : (∫ s in Set.Ioc 0 r, u s) ∈
            (((b • ContinuousLinearMap.id ℝ X : X →L[ℝ] X) : X →ₗ[ℝ] X) +ᵥ
              S_b.generator).domain := by
          rwa [LinearPMap.vadd_domain]
        have hy_eq : y = ⟨∫ s in Set.Ioc 0 r, u s, hdom_v⟩ := Subtype.ext hy1
        dsimp only at hy2
        rw [← hy2, hy_eq, LinearPMap.vadd_apply]
        exact congrArg (b • (∫ s in Set.Ioc 0 r, u s) + S_b.generator ·) (Subtype.ext rfl)
      have hf_int : IntegrableOn f (Set.Ioc 0 r) volume :=
        (hf_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
      have hb_int : IntegrableOn (fun s ↦ b • u s) (Set.Ioc 0 r) volume := hu_int.smul b
      have hcomm : b • (∫ s in Set.Ioc 0 r, u s) = ∫ s in Set.Ioc 0 r, b • u s :=
        (integral_smul b _).symm
      refine ⟨hdomS, ?_⟩
      have hg_int_eq : ∫ s in Set.Ioc 0 r, g s =
          (∫ s in Set.Ioc 0 r, b • u s) + ∫ s in Set.Ioc 0 r, f s :=
        integral_add hb_int hf_int
      have h1 : S_b.generator ⟨∫ s in Set.Ioc 0 r, u s, hdomS⟩ =
          T_A.generator ⟨∫ s in Set.Ioc 0 r, u s, hdomT⟩ - ∫ s in Set.Ioc 0 r, b • u s := by
        rw [hvadd, hcomm, add_sub_cancel_left]
      rw [hg_int_eq, h1, hmapT]
      abel
    exact hm_Sb.eq_duhamel ht
  have hint_u : IntegrableOn (fun t ↦ Real.exp (-lam * t) • u t) (Set.Ioi 0) volume := by
    have ha : -(lam / 2) < 0 := neg_lt_zero.mpr (half_pos hlam_pos)
    refine ((integrableOn_exp_mul_Ioi ha 0).const_mul (M_Q * ‖φ‖)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        hu_cont).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * t) * ‖u t‖
        ≤ Real.exp (-lam * t) * (M_Q * ‖φ‖ * Real.exp ((lam / 2) * t)) :=
          mul_le_mul_of_nonneg_left (hu_bound t ht.le) (Real.exp_nonneg _)
      _ = M_Q * ‖φ‖ * Real.exp (-(lam / 2) * t) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_g : IntegrableOn (fun r ↦ Real.exp (-lam * r) • g r) (Set.Ioi 0) volume := by
    have ha : -(lam / 2) < 0 := neg_lt_zero.mpr (half_pos hlam_pos)
    refine ((integrableOn_exp_mul_Ioi ha 0).const_mul C_g).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        hg_cont).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * r) * ‖g r‖
        ≤ Real.exp (-lam * r) * (C_g * Real.exp ((lam / 2) * r)) :=
          mul_le_mul_of_nonneg_left (hg_bound r hr.le) (Real.exp_nonneg _)
      _ = C_g * Real.exp (-(lam / 2) * r) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hint_seg : IntegrableOn
      (fun r ↦ Real.exp (-lam * r) • clampedHistorySegment τ u hu_c r) (Set.Ioi 0) volume := by
    have ha : -(lam / 2) < 0 := neg_lt_zero.mpr (half_pos hlam_pos)
    refine ((integrableOn_exp_mul_Ioi ha 0).const_mul (M_Q * ‖φ‖)).mono'
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
        (continuous_clampedHistorySegment hτ hu_c)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-lam * r) * ‖clampedHistorySegment τ u hu_c r‖
        ≤ Real.exp (-lam * r) * (M_Q * ‖φ‖ * Real.exp ((lam / 2) * r)) :=
          mul_le_mul_of_nonneg_left (hseg_bound r hr.le) (Real.exp_nonneg _)
      _ = M_Q * ‖φ‖ * Real.exp (-(lam / 2) * r) := by
          rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  let w : X := ∫ t in Set.Ioi 0, Real.exp (-lam * t) • u t
  let H_int : C(Set.Icc (-τ) 0, X) :=
    ∫ r in Set.Ioi 0, Real.exp (-lam * r) • clampedHistorySegment τ u hu_c r
  have hw_nn : 0 ≤ w :=
    integral_nonneg_of_isClosed_nonneg isClosed_Ici hint_u.integrable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦
        smul_nonneg (Real.exp_pos _).le (hu_nn t ht.le))
  let G : ℝ × ℝ → X := {p : ℝ × ℝ | p.2 < p.1}.indicator fun p ↦
    Real.exp (-lam * p.1) • S_b.realOperator (max (p.1 - p.2) 0) (g (max p.2 0))
  have hG_meas : AEStronglyMeasurable G
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    have hcont_base : Continuous fun p : ℝ × ℝ ↦
        Real.exp (-lam * p.1) • S_b.realOperator (max (p.1 - p.2) 0) (g (max p.2 0)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).smul
        ((S_b.continuousOn_realOperator_apply
          ((continuous_fst.sub continuous_snd).max continuous_const).continuousOn
          (hg_cont.comp (continuous_snd.max continuous_const)).continuousOn).comp_continuous
          continuous_id fun _ ↦ Set.mem_univ _)
    exact hcont_base.aestronglyMeasurable.indicator
      (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hMA_nn : 0 ≤ M_A := zero_le_one.trans hbA.one_le
  have hG_int_prod : Integrable G
      ((volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioi 0))) := by
    rw [integrable_prod_iff hG_meas]
    refine ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hG_eq : Set.EqOn (fun r ↦ G (t, r))
          ((Set.Ioo 0 t).indicator
            (fun r ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)))
          (Set.Ioi 0) := fun r hr ↦ by
        by_cases hrt : r < t
        · simp only [G, Set.indicator_of_mem (show (t, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨hr, hrt⟩),
            max_eq_left (sub_pos.mpr hrt).le, max_eq_left (le_of_lt hr)]
        · simp only [G, Set.indicator_of_notMem (show (t, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 t ↦ hrt h.2)]
      have hint_Ioo : IntegrableOn
          (fun r ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)) (Set.Ioo 0 t) volume :=
        ((((S_b.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
          hg_cont.continuousOn).const_smul (Real.exp (-lam * t))).integrableOn_compact
            isCompact_Icc).mono_set Ioo_subset_Icc_self)
      have hint_ind : Integrable
          ((Set.Ioo 0 t).indicator
            (fun r ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)))
          (volume.restrict (Set.Ioi 0)) :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).mono_measure
          Measure.restrict_le_self
      exact hint_ind.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ (hG_eq hr).symm)
    · have hmeas_norm : AEStronglyMeasurable
          (fun t ↦ ∫ r in Set.Ioi 0, ‖G (t, r)‖) (volume.restrict (Set.Ioi 0)) :=
        hG_meas.norm.integral_prod_right'
      have hmaj : IntegrableOn
          (fun t : ℝ ↦ (C_g * M_A * (4 / lam)) * Real.exp (-(lam / 4) * t))
          (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)) 0).const_mul _
      refine hmaj.mono' hmeas_norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      have hmaj_pt : ∀ r ∈ Set.Ioi 0,
          ‖G (t, r)‖ ≤ (Set.Ioo 0 t).indicator
            (fun _ ↦ C_g * M_A * Real.exp (-(lam / 2) * t)) r := fun r hr ↦ by
        by_cases hrt : r < t
        · simp only [G, Set.indicator_of_mem (show (t, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨hr, hrt⟩),
            max_eq_left (sub_pos.mpr hrt).le, max_eq_left (le_of_lt hr),
            norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          have hS_le : ‖S_b.realOperator (t - r)‖ ≤ M_A := by
            refine (hbSb.bound (t - r) (sub_pos.mpr hrt).le).trans ?_
            have hle1 : Real.exp ((ω_A - b) * (t - r)) ≤ 1 := Real.exp_le_one_iff.mpr
              (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_pos.mpr hrt).le)
            calc M_A * Real.exp ((ω_A - b) * (t - r)) ≤ M_A * 1 :=
                  mul_le_mul_of_nonneg_left hle1 hMA_nn
              _ = M_A := mul_one _
          have hg_r : ‖g r‖ ≤ C_g * Real.exp ((lam / 2) * t) :=
            (hg_bound r hr.le).trans <| mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrt.le (half_pos hlam_pos).le))
              hCg_nn
          calc Real.exp (-lam * t) * ‖S_b.realOperator (t - r) (g r)‖
              ≤ Real.exp (-lam * t) * (‖S_b.realOperator (t - r)‖ * ‖g r‖) :=
                mul_le_mul_of_nonneg_left ((S_b.realOperator _).le_opNorm _) (Real.exp_nonneg _)
            _ ≤ Real.exp (-lam * t) * (M_A * (C_g * Real.exp ((lam / 2) * t))) := by
                gcongr
            _ = C_g * M_A * Real.exp (-(lam / 2) * t) := by
                rw [show Real.exp (-lam * t) * (M_A * (C_g * Real.exp ((lam / 2) * t))) =
                    C_g * M_A * (Real.exp (-lam * t) * Real.exp ((lam / 2) * t)) by ring,
                  ← Real.exp_add]
                congr 2; ring
        · simp only [G, Set.indicator_of_notMem (show (t, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 t ↦ hrt h.2), norm_zero, le_refl]
      have hint_G_t : IntegrableOn (fun r ↦ ‖G (t, r)‖) (Set.Ioi 0) volume := by
        have hint_Ioo : IntegrableOn
            (fun r ↦ ‖Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)‖)
            (Set.Ioo 0 t) volume :=
          ((((S_b.continuousOn_realOperator_apply (continuous_const.sub continuous_id).continuousOn
            hg_cont.continuousOn).const_smul (Real.exp (-lam * t))).norm.integrableOn_compact
              isCompact_Icc).mono_set Ioo_subset_Icc_self)
        have h1 : Integrable ((Set.Ioo 0 t).indicator
            (fun r ↦ ‖Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)‖))
            (volume.restrict (Set.Ioi 0)) :=
          ((integrable_indicator_iff measurableSet_Ioo).mpr hint_Ioo).mono_measure
            Measure.restrict_le_self
        refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
        by_cases hrt : r < t
        · simp only [G, Set.indicator_of_mem (show (t, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨hr, hrt⟩),
            max_eq_left (sub_pos.mpr hrt).le, max_eq_left (le_of_lt hr)]
        · simp only [G, Set.indicator_of_notMem (show (t, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hrt),
            Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 t ↦ hrt h.2), norm_zero]
      have hint_ind : IntegrableOn ((Set.Ioo 0 t).indicator
          (fun _ ↦ C_g * M_A * Real.exp (-(lam / 2) * t))) (Set.Ioi 0) volume :=
        ((integrable_indicator_iff measurableSet_Ioo).mpr
          (integrableOn_const (hs := measure_Ioo_lt_top.ne))).mono_measure
          Measure.restrict_le_self
      have hmono := setIntegral_mono_on hint_G_t hint_ind measurableSet_Ioi hmaj_pt
      rw [setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_self_of_subset_right (Set.Ioo_subset_Ioi_self),
        setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le ht.le, sub_zero] at hmono
      have hlin : (lam / 4) * t ≤ Real.exp ((lam / 4) * t) := by
        linarith [Real.add_one_le_exp ((lam / 4) * t)]
      have ht_exp : t * Real.exp (-(lam / 2) * t) ≤ (4 / lam) * Real.exp (-(lam / 4) * t) := by
        have h1 := mul_le_mul_of_nonneg_right hlin (Real.exp_nonneg (-(lam / 2) * t))
        rw [← Real.exp_add, show (lam / 4) * t + -(lam / 2) * t = -(lam / 4) * t by ring] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 4 / lam by positivity)
        have hcancel : (4 / lam) * ((lam / 4) * t * Real.exp (-(lam / 2) * t)) =
            t * Real.exp (-(lam / 2) * t) := by field_simp
        rwa [hcancel] at h2
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
      refine hmono.trans ?_
      calc t * (C_g * M_A * Real.exp (-(lam / 2) * t))
          = C_g * M_A * (t * Real.exp (-(lam / 2) * t)) := by ring
        _ ≤ C_g * M_A * ((4 / lam) * Real.exp (-(lam / 4) * t)) :=
            mul_le_mul_of_nonneg_left ht_exp (mul_nonneg hCg_nn hMA_nn)
        _ = C_g * M_A * (4 / lam) * Real.exp (-(lam / 4) * t) := by ring
  have hFubini := integral_integral_swap (f := fun t r ↦ G (t, r)) hG_int_prod
  have hLHS_eq :
      (∫ t in Set.Ioi 0, ∫ r in Set.Ioi 0, G (t, r)) =
        w - S_b.generator.resolvent lam e := by
    have hpt_t : ∀ t ∈ Set.Ioi (0 : ℝ),
        (∫ r in Set.Ioi 0, G (t, r)) =
          Real.exp (-lam * t) • u t - Real.exp (-lam * t) • S_b.realOperator t e := fun t ht ↦ by
      have hG_ind : ∫ r in Set.Ioi 0, G (t, r) =
          ∫ r in Set.Ioo 0 t, Real.exp (-lam * t) • S_b.realOperator (t - r) (g r) := by
        have hcongr : ∫ r in Set.Ioi 0, G (t, r) =
            ∫ r in Set.Ioi 0, (Set.Ioo 0 t).indicator
              (fun r ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)) r := by
          refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
          by_cases hrt : r < t
          · simp only [G, Set.indicator_of_mem (show (t, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hrt),
              Set.indicator_of_mem (show r ∈ Set.Ioo 0 t from ⟨hr, hrt⟩),
              max_eq_left (sub_pos.mpr hrt).le, max_eq_left (le_of_lt hr)]
          · simp only [G, Set.indicator_of_notMem (show (t, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hrt),
              Set.indicator_of_notMem (fun h : r ∈ Set.Ioo 0 t ↦ hrt h.2)]
        rw [hcongr, setIntegral_indicator measurableSet_Ioo,
          Set.inter_eq_self_of_subset_right Set.Ioo_subset_Ioi_self]
      rw [hG_ind, ← integral_Ioc_eq_integral_Ioo, integral_smul, hu_Sb t (le_of_lt ht),
        S_b.duhamel_apply, smul_add, add_sub_cancel_left]
    have hint_res_e : IntegrableOn (fun t ↦ Real.exp (-lam * t) • S_b.realOperator t e)
        (Set.Ioi 0) volume := by
      simpa only [neg_mul] using S_b.integrableOn_resolvent_integrand hbSb lam (by linarith) e
    have hres_e_eq : (∫ t in Set.Ioi 0, Real.exp (-lam * t) • S_b.realOperator t e) =
        S_b.generator.resolvent lam e := by
      rw [S_b.generator_resolvent_eq hbSb (by linarith), S_b.resolvent_apply]
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt_t, integral_sub hint_u hint_res_e, hres_e_eq]
  have hRHS_eq :
      (∫ r in Set.Ioi 0, ∫ t in Set.Ioi 0, G (t, r)) =
        S_b.generator.resolvent lam (∫ r in Set.Ioi 0, Real.exp (-lam * r) • g r) := by
    have hpt_r : ∀ r ∈ Set.Ioi (0 : ℝ),
        (∫ t in Set.Ioi 0, G (t, r)) =
          S_b.generator.resolvent lam (Real.exp (-lam * r) • g r) := fun r hr ↦ by
      have hG_ind : ∫ t in Set.Ioi 0, G (t, r) =
          ∫ t in Set.Ioi r, Real.exp (-lam * t) • S_b.realOperator (t - r) (g r) := by
        have hcongr : ∫ t in Set.Ioi 0, G (t, r) =
            ∫ t in Set.Ioi 0, (Set.Ioi r).indicator
              (fun t ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)) t := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          by_cases hrt : r < t
          · simp only [G, Set.indicator_of_mem (show (t, r) ∈ {p : ℝ × ℝ | p.2 < p.1} from hrt),
              Set.indicator_of_mem (show t ∈ Set.Ioi r from hrt),
              max_eq_left (sub_pos.mpr hrt).le, max_eq_left (le_of_lt hr)]
          · simp only [G, Set.indicator_of_notMem (show (t, r) ∉ {p : ℝ × ℝ | p.2 < p.1} from hrt),
              Set.indicator_of_notMem (show t ∉ Set.Ioi r from hrt)]
        rw [hcongr, setIntegral_indicator measurableSet_Ioi,
          Set.inter_eq_self_of_subset_right (Set.Ioi_subset_Ioi (le_of_lt hr))]
      have hshift :
          (∫ t in Set.Ioi r, Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)) =
            ∫ s in Set.Ioi 0,
              Real.exp (-lam * (r + s)) • S_b.realOperator s (g r) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
        rw [← integral_add_left_eq_self (fun t ↦ (Set.Ioi r).indicator
          (fun t ↦ Real.exp (-lam * t) • S_b.realOperator (t - r) (g r)) t) r]
        refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
        by_cases hs : 0 < s
        · have hrs : r + s ∈ Set.Ioi r := Set.mem_Ioi.mpr (by linarith)
          simp only [Set.indicator_of_mem hrs, Set.indicator_of_mem (show s ∈ Set.Ioi 0 from hs),
            add_sub_cancel_left]
        · have hrs : r + s ∉ Set.Ioi r := by simp only [Set.mem_Ioi, not_lt] at hs ⊢; linarith
          simp only [Set.indicator_of_notMem hrs,
            Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs)]
      have hfactor :
          (∫ s in Set.Ioi 0, Real.exp (-lam * (r + s)) • S_b.realOperator s (g r)) =
            Real.exp (-lam * r) •
              ∫ s in Set.Ioi 0, Real.exp (-lam * s) • S_b.realOperator s (g r) := by
        rw [← integral_smul]
        refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [mul_add, Real.exp_add, mul_smul]
      have hres_gr : (∫ s in Set.Ioi 0, Real.exp (-lam * s) • S_b.realOperator s (g r)) =
          S_b.resolvent hbSb lam (by linarith) (g r) := by
        rw [S_b.resolvent_apply]
        exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by rw [neg_mul]
      rw [hG_ind, hshift, hfactor, hres_gr,
        ← S_b.generator_resolvent_eq hbSb (by linarith), ← map_smul]
    rw [setIntegral_congr_fun measurableSet_Ioi hpt_r]
    exact (S_b.generator.resolvent lam).integral_comp_comm hint_g.integrable
  have hw_eq : w = S_b.generator.resolvent lam
      (e + ∫ r in Set.Ioi 0, Real.exp (-lam * r) • g r) := by
    have hsub := hLHS_eq.symm.trans (hFubini.trans hRHS_eq)
    rw [map_add]
    exact eq_add_of_sub_eq' hsub
  have hg_int_eq : (∫ r in Set.Ioi 0, Real.exp (-lam * r) • g r) =
      b • w + B H_int := by
    have hbu : IntegrableOn (fun r ↦ Real.exp (-lam * r) • (b • u r)) (Set.Ioi 0) volume := by
      have h := hint_u.smul b
      refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ ?_)
      change b • (Real.exp (-lam * r) • u r) = _
      rw [smul_comm]
    have hf_i : IntegrableOn (fun r ↦ Real.exp (-lam * r) • f r) (Set.Ioi 0) volume := by
      exact (B.integrable_comp hint_seg.integrable).congr
        (ae_restrict_of_forall_mem measurableSet_Ioi fun r _ ↦ by
          change B (Real.exp (-lam * r) • clampedHistorySegment τ u hu_c r) = _
          rw [map_smul])
    rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
        show Real.exp (-lam * r) • g r =
          Real.exp (-lam * r) • (b • u r) + Real.exp (-lam * r) • f r from smul_add _ _ _,
      integral_add hbu hf_i]
    have h1 : (∫ r in Set.Ioi 0, Real.exp (-lam * r) • (b • u r)) = b • w := by
      rw [setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ smul_comm _ b (u r), integral_smul]
    have h2 : (∫ r in Set.Ioi 0, Real.exp (-lam * r) • f r) = B H_int := by
      dsimp only [H_int]
      rw [← B.integral_comp_comm hint_seg.integrable]
      refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
      change Real.exp (-lam * r) • B _ = B (Real.exp (-lam * r) • _)
      rw [map_smul]
    rw [h1, h2]
  let H₀ : C(Set.Icc (-τ) 0, X) := H_int - realExpHistoryX τ lam w
  have hH₀_nn : 0 ≤ H₀ := fun θ ↦ by
    change 0 ≤ H_int θ - Real.exp (lam * (θ : ℝ)) • w
    have hθ_eval : H_int θ = ∫ r in Set.Ioi 0, Real.exp (-lam * r) • u (r + (θ : ℝ)) := by
      have hcomm := (abstractEvalHistCLM (X := X) θ).integral_comp_comm hint_seg.integrable
      rw [show H_int θ = abstractEvalHistCLM (X := X) θ H_int from rfl, ← hcomm]
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      change (Real.exp (-lam * r) • clampedHistorySegment τ u hu_c r) θ = _
      rw [ContinuousMap.smul_apply, clampedHistorySegment_apply_of_nonneg _ (le_of_lt hr)]
    have hneg_θ : 0 ≤ -(θ : ℝ) := neg_nonneg.mpr θ.2.2
    have hIoi_split : Set.Ioi (0 : ℝ) = Set.Ioc 0 (-(θ : ℝ)) ∪ Set.Ioi (-(θ : ℝ)) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hr; rcases le_or_gt r (-(θ : ℝ)) with hle | hgt
        · exact Or.inl ⟨hr, hle⟩
        · exact Or.inr hgt
      · rintro (⟨hr, _⟩ | hgt)
        · exact hr
        · exact hneg_θ.trans_lt hgt
    have hint_u_shift : IntegrableOn (fun r ↦ Real.exp (-lam * r) • u (r + (θ : ℝ)))
        (Set.Ioi 0) volume := by
      have h1 := ((abstractEvalHistCLM (X := X) θ).integrable_comp hint_seg.integrable)
      refine h1.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ ?_)
      change (Real.exp (-lam * r) • clampedHistorySegment τ u hu_c r) θ = _
      rw [ContinuousMap.smul_apply, clampedHistorySegment_apply_of_nonneg _ (le_of_lt hr)]
    have hsplit_int :
        (∫ r in Set.Ioi 0, Real.exp (-lam * r) • u (r + (θ : ℝ))) =
          (∫ r in Set.Ioc 0 (-(θ : ℝ)), Real.exp (-lam * r) • u (r + (θ : ℝ))) +
            ∫ r in Set.Ioi (-(θ : ℝ)), Real.exp (-lam * r) • u (r + (θ : ℝ)) := by
      have hdisj : Disjoint (Set.Ioc 0 (-(θ : ℝ))) (Set.Ioi (-(θ : ℝ))) :=
        Set.disjoint_left.mpr fun r h1 h2 ↦ not_lt_of_ge h1.2 h2
      rw [hIoi_split]
      exact setIntegral_union hdisj measurableSet_Ioi
        (hint_u_shift.mono_set Set.Ioc_subset_Ioi_self)
        (hint_u_shift.mono_set (Set.Ioi_subset_Ioi hneg_θ))
    have htail_shift :
        (∫ r in Set.Ioi (-(θ : ℝ)), Real.exp (-lam * r) • u (r + (θ : ℝ))) =
          Real.exp (lam * (θ : ℝ)) • w := by
      rw [← integral_indicator measurableSet_Ioi,
        ← integral_add_left_eq_self (fun r ↦ (Set.Ioi (-(θ : ℝ))).indicator
          (fun r ↦ Real.exp (-lam * r) • u (r + (θ : ℝ))) r) (-(θ : ℝ))]
      have hind_eq : (fun s : ℝ ↦ (Set.Ioi (-(θ : ℝ))).indicator
          (fun r ↦ Real.exp (-lam * r) • u (r + (θ : ℝ))) (-(θ : ℝ) + s)) =
          (Set.Ioi 0).indicator
            (fun s ↦ Real.exp (lam * (θ : ℝ)) • (Real.exp (-lam * s) • u s)) := by
        ext s
        by_cases hs : 0 < s
        · have hmem : -(θ : ℝ) + s ∈ Set.Ioi (-(θ : ℝ)) := Set.mem_Ioi.mpr (by linarith)
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (show s ∈ Set.Ioi 0 from hs)]
          rw [show -(θ : ℝ) + s + (θ : ℝ) = s by ring, smul_smul, ← Real.exp_add]
          congr 2; ring
        · have hnot : -(θ : ℝ) + s ∉ Set.Ioi (-(θ : ℝ)) := by
            simp only [Set.mem_Ioi, not_lt] at hs ⊢; linarith
          simp only [Set.indicator_of_notMem hnot,
            Set.indicator_of_notMem (show s ∉ Set.Ioi 0 from hs)]
      rw [hind_eq, integral_indicator measurableSet_Ioi, integral_smul]
    have hinit_nn :
        0 ≤ ∫ r in Set.Ioc 0 (-(θ : ℝ)), Real.exp (-lam * r) • u (r + (θ : ℝ)) := by
      refine integral_nonneg_of_isClosed_nonneg isClosed_Ici
        (hint_u_shift.mono_set Set.Ioc_subset_Ioi_self).integrable
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
      have hmem : r + (θ : ℝ) ∈ Set.Icc (-τ) 0 :=
        ⟨by linarith [hr.1, θ.2.1], by linarith [hr.2]⟩
      have hu_eq : u (r + (θ : ℝ)) = e := by
        have h1 : u (r + (θ : ℝ)) = φ ⟨r + (θ : ℝ), hmem⟩ :=
          abstractFdeSolution_of_mem_Icc T_A hτ B φ ⟨r + (θ : ℝ), hmem⟩
        rw [h1]
        exact abstractConstHistory_apply τ e _
      rw [hu_eq]
      exact smul_nonneg (Real.exp_pos _).le he_nn
    rw [hθ_eval, hsplit_int, htail_shift, add_sub_cancel_right]
    exact hinit_nn
  have hB_H_eq : B H_int = expEvalOp hτ B lam w + B H₀ := by
    have heq : H_int = realExpHistoryX τ lam w + H₀ := (add_sub_cancel _ _).symm
    conv_lhs => rw [heq, map_add]
    rfl
  let z : X := e + B H₀ + b • w + expEvalOp hτ B lam w
  have hw_z : w = S_b.generator.resolvent lam z := by
    rw [hw_eq, hg_int_eq, hB_H_eq]
    dsimp only [z]
    congr 1; abel
  have hz_eq : z = (e + B H₀) + K_op lam z := by
    have hK_z : K_op lam z = b • w + expEvalOp hτ B lam w := by
      dsimp only [K_op]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hw_z,
        add_apply, smul_apply, ContinuousLinearMap.id_apply]
    rw [hK_z]
    dsimp only [z]
    abel
  have hBH₀_nn : 0 ≤ B H₀ := hB_pos hH₀_nn
  have he_le_z : e ≤ z := by
    have hK_nn : 0 ≤ K_op lam z := by
      have hbw_nn : 0 ≤ b • w := smul_nonneg hb_pos.le hw_nn
      have hBw_nn : 0 ≤ expEvalOp hτ B lam w := isPositiveLinearMap_expEvalOp hτ hB_pos lam hw_nn
      dsimp only [K_op]
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ← hw_z]
      exact add_nonneg hbw_nn hBw_nn
    rw [hz_eq]
    calc e = e + 0 + 0 := by abel
      _ ≤ (e + B H₀) + K_op lam z := add_le_add (add_le_add le_rfl hBH₀_nn) hK_nn
  have hz_int : z ∈ interior {x : X | 0 ≤ x} := by
    obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior e he
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨ρ, hρ_pos, fun y hy ↦ ?_⟩
    have hy' : y - (z - e) ∈ Metric.ball e ρ := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      rwa [show y - (z - e) - e = y - z by abel]
    have hye : 0 ≤ y - (z - e) := interior_subset (hρ_ball hy')
    have hze : 0 ≤ z - e := sub_nonneg.mpr he_le_z
    change 0 ≤ y
    calc (0 : X) = 0 + 0 := (add_zero 0).symm
      _ ≤ (y - (z - e)) + (z - e) := add_le_add hye hze
      _ = y := sub_add_cancel _ _
  have hK_pos : IsPositiveLinearMap (K_op lam) := fun x hx ↦ by
    dsimp only [K_op]
    rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    have hR_nn : 0 ≤ S_b.generator.resolvent lam x :=
      StronglyContinuousSemigroup.IsPositive.resolvent_nonneg isClosed_Ici hSb_pos hbSb
        (by linarith) hx
    exact add_nonneg (smul_nonneg hb_pos.le hR_nn)
      (isPositiveLinearMap_expEvalOp hτ hB_pos lam hR_nn)
  have hK_le_z : K_op lam z ≤ z := by
    have heB : 0 ≤ e + B H₀ := add_nonneg he_nn hBH₀_nn
    calc K_op lam z = 0 + K_op lam z := (zero_add _).symm
      _ ≤ (e + B H₀) + K_op lam z := add_le_add heB le_rfl
      _ = z := hz_eq.symm
  have hr_le : gelfandRadius (K_op lam) ≤ 1 :=
    gelfandRadius_le_one_of_isNormalCone_of_mem_interior_of_le hnorm hK_pos hz_int hK_le_z
  linarith

section Theorem32

variable (hnorm : IsNormalCone X) (T_A : StronglyContinuousSemigroup X) (hTA_pos : T_A.IsPositive)
  (hTA_comp : T_A.IsImmediatelyCompact) {e : X} (he : e ∈ interior {x : X | 0 ≤ x})
  {τ : ℝ} (hτ : 0 ≤ τ) {B : C(Set.Icc (-τ) 0, X) →L[ℝ] X}
  (hB_pos : IsPositiveLinearMap B)

include hTA_pos hTA_comp he hB_pos in
private lemma spectralBound_vadd_constEval_eq_growthBound :
    ∃ S_full : StronglyContinuousSemigroup X,
      S_full.generator = (abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator ∧
        spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) =
          S_full.growthBound := by
  obtain ⟨S_full, hgen_full⟩ := exists_semigroup_vadd_constEval T_A B
  refine ⟨S_full, hgen_full, ?_⟩
  rw [← hgen_full]
  exact spectralBound_generator_eq_growthBound_of_generator_eq_vadd
    he hTA_pos hTA_comp (IsPositiveLinearMap.abstractConstEval hB_pos) hgen_full

include hTA_pos hTA_comp he hB_pos in
/-- Under `(H)` and immediate compactness of `T_A`, the complex spectral bound
`s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)}` (`main.tex` line 425) coincides with the real spectral
bound `spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)`. -/
theorem complexSpectralBound_complexify_vadd_constEval_eq_spectralBound :
    complexSpectralBound (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify) =
      spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) := by
  obtain ⟨S_full, hgen_full⟩ := exists_semigroup_vadd_constEval T_A B
  rw [← hgen_full]
  exact complexSpectralBound_complexify_eq_spectralBound_of_generator_eq_vadd
    he hTA_pos hTA_comp (IsPositiveLinearMap.abstractConstEval hB_pos) hgen_full

include hnorm hTA_pos hTA_comp he hB_pos

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `< 0` branch, real spectral bound)**: under `(H)` and
immediate compactness of `T_A`, `(abstractFdeSemigroup T_A hτ B).growthBound < 0` iff
`spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) < 0`. -/
theorem growthBound_abstractFdeSemigroup_lt_zero_iff :
    (abstractFdeSemigroup T_A hτ B).growthBound < 0 ↔
      spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) < 0 := by
  obtain ⟨S_full, hgen_full, hsp⟩ :=
    spectralBound_vadd_constEval_eq_growthBound T_A hTA_pos hTA_comp he hB_pos
  rw [hsp]
  constructor
  · intro hQ_neg
    by_contra! hS_nn
    rcases hS_nn.eq_or_lt with hS0 | hS_pos
    · have hQ0 := growthBound_abstractFdeSemigroup_eq_zero_of_eq_zero
        T_A hTA_pos hTA_comp he hτ hB_pos hgen_full hS0.symm
      rw [hQ0] at hQ_neg
      exact lt_irrefl _ hQ_neg
    · have hQ_pos := zero_lt_growthBound_abstractFdeSemigroup_of_pos
        hnorm T_A hTA_pos hTA_comp he hτ hB_pos hgen_full hS_pos
      exact hQ_neg.asymm hQ_pos
  · intro hS_neg
    by_contra! hQ_nn
    have hle := growthBound_abstractFdeSemigroup_le_of_nonneg
      T_A hTA_pos hTA_comp he hτ hB_pos hgen_full hQ_nn
    exact (hQ_nn.trans hle).not_gt hS_neg

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `= 0` branch, real spectral bound)**:
`(abstractFdeSemigroup T_A hτ B).growthBound = 0` iff
`spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) = 0`. -/
theorem growthBound_abstractFdeSemigroup_eq_zero_iff :
    (abstractFdeSemigroup T_A hτ B).growthBound = 0 ↔
      spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) = 0 := by
  obtain ⟨S_full, hgen_full, hsp⟩ :=
    spectralBound_vadd_constEval_eq_growthBound T_A hTA_pos hTA_comp he hB_pos
  rw [hsp]
  constructor
  · intro hQ0
    rcases lt_trichotomy S_full.growthBound 0 with hS_neg | hS0 | hS_pos
    · have hQ_neg := (growthBound_abstractFdeSemigroup_lt_zero_iff
        hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr (hsp ▸ hS_neg)
      rw [hQ0] at hQ_neg
      exact absurd hQ_neg (lt_irrefl _)
    · exact hS0
    · have hQ_pos := zero_lt_growthBound_abstractFdeSemigroup_of_pos
        hnorm T_A hTA_pos hTA_comp he hτ hB_pos hgen_full hS_pos
      rw [hQ0] at hQ_pos
      exact absurd hQ_pos (lt_irrefl _)
  · exact growthBound_abstractFdeSemigroup_eq_zero_of_eq_zero
      T_A hTA_pos hTA_comp he hτ hB_pos hgen_full

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `> 0` branch, real spectral bound)**:
`0 < (abstractFdeSemigroup T_A hτ B).growthBound` iff
`0 < spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)`. -/
theorem zero_lt_growthBound_abstractFdeSemigroup_iff :
    0 < (abstractFdeSemigroup T_A hτ B).growthBound ↔
      0 < spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) := by
  obtain ⟨S_full, hgen_full, hsp⟩ :=
    spectralBound_vadd_constEval_eq_growthBound T_A hTA_pos hTA_comp he hB_pos
  rw [hsp]
  constructor
  · intro hQ_pos
    exact hQ_pos.trans_le (growthBound_abstractFdeSemigroup_le_of_nonneg
      T_A hTA_pos hTA_comp he hτ hB_pos hgen_full hQ_pos.le)
  · exact zero_lt_growthBound_abstractFdeSemigroup_of_pos
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos hgen_full

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `SignType.sign` form on `EReal`, real spectral bound)**:
`ω(𝒯)` and `spectralBound (A + B̂)` have the same sign. -/
theorem sign_growthBound_abstractFdeSemigroup_eq :
    SignType.sign (abstractFdeSemigroup T_A hτ B).growthBound =
      SignType.sign (spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)) := by
  rcases lt_trichotomy (spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)) 0 with
      hs | hs | hs
  · rw [sign_neg ((growthBound_abstractFdeSemigroup_lt_zero_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs), sign_neg hs]
  · rw [(growthBound_abstractFdeSemigroup_eq_zero_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs, hs, sign_zero]
  · rw [sign_pos ((zero_lt_growthBound_abstractFdeSemigroup_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs), sign_pos hs]

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `Real.sign` form, real spectral bound)**: when both
`ω(𝒯)` and `spectralBound (A + B̂)` are not `⊥`, their real values have the same sign. -/
theorem realSign_growthBound_abstractFdeSemigroup_eq
    (hQ_ne : (abstractFdeSemigroup T_A hτ B).growthBound ≠ ⊥)
    (hS_ne : spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator) ≠ ⊥) :
    Real.sign (abstractFdeSemigroup T_A hτ B).growthBound.toReal =
      Real.sign (spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)).toReal := by
  rcases lt_trichotomy (spectralBound ((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator)) 0 with
      hs | hs | hs
  · have hQ := (growthBound_abstractFdeSemigroup_lt_zero_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs
    rw [Real.sign_of_neg (EReal.toReal_neg hQ hQ_ne),
      Real.sign_of_neg (EReal.toReal_neg hs hS_ne)]
  · have hQ := (growthBound_abstractFdeSemigroup_eq_zero_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs
    rw [hQ, hs, EReal.toReal_zero, Real.sign_zero]
  · have hQ := (zero_lt_growthBound_abstractFdeSemigroup_iff
      hnorm T_A hTA_pos hTA_comp he hτ hB_pos).mpr hs
    rw [Real.sign_of_pos
        (EReal.toReal_pos hQ (abstractFdeSemigroup T_A hτ B).growthBound_lt_top.ne),
      Real.sign_of_pos (EReal.toReal_pos hs ?_)]
    obtain ⟨S_full, _, hsp⟩ :=
      spectralBound_vadd_constEval_eq_growthBound T_A hTA_pos hTA_comp he hB_pos
    rw [hsp]
    exact S_full.growthBound_lt_top.ne

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `< 0` branch)**: under `(H)` and immediate compactness of
`T_A`, `ω(𝒯) < 0` iff `s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)} < 0`. -/
theorem growthBound_abstractFdeSemigroup_lt_zero_iff_complexSpectralBound :
    (abstractFdeSemigroup T_A hτ B).growthBound < 0 ↔
      complexSpectralBound
        (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify) < 0 := by
  rw [complexSpectralBound_complexify_vadd_constEval_eq_spectralBound
    T_A hTA_pos hTA_comp he hB_pos]
  exact growthBound_abstractFdeSemigroup_lt_zero_iff hnorm T_A hTA_pos hTA_comp he hτ hB_pos

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `= 0` branch)**: under `(H)` and immediate compactness of
`T_A`, `ω(𝒯) = 0` iff `s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)} = 0`. -/
theorem growthBound_abstractFdeSemigroup_eq_zero_iff_complexSpectralBound :
    (abstractFdeSemigroup T_A hτ B).growthBound = 0 ↔
      complexSpectralBound
        (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify) = 0 := by
  rw [complexSpectralBound_complexify_vadd_constEval_eq_spectralBound
    T_A hTA_pos hTA_comp he hB_pos]
  exact growthBound_abstractFdeSemigroup_eq_zero_iff hnorm T_A hTA_pos hTA_comp he hτ hB_pos

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `> 0` branch)**: under `(H)` and immediate compactness of
`T_A`, `0 < ω(𝒯)` iff `0 < s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)}`. -/
theorem zero_lt_growthBound_abstractFdeSemigroup_iff_complexSpectralBound :
    0 < (abstractFdeSemigroup T_A hτ B).growthBound ↔
      0 < complexSpectralBound
        (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify) := by
  rw [complexSpectralBound_complexify_vadd_constEval_eq_spectralBound
    T_A hTA_pos hTA_comp he hB_pos]
  exact zero_lt_growthBound_abstractFdeSemigroup_iff hnorm T_A hTA_pos hTA_comp he hτ hB_pos

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `SignType.sign` form on `EReal`)**: under `(H)` and
immediate compactness of `T_A`, `ω(𝒯)` and `s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)}` have the same
sign. -/
theorem sign_growthBound_abstractFdeSemigroup_eq_complexSpectralBound :
    SignType.sign (abstractFdeSemigroup T_A hτ B).growthBound =
      SignType.sign (complexSpectralBound
        (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify)) := by
  rw [complexSpectralBound_complexify_vadd_constEval_eq_spectralBound
    T_A hTA_pos hTA_comp he hB_pos]
  exact sign_growthBound_abstractFdeSemigroup_eq hnorm T_A hTA_pos hTA_comp he hτ hB_pos

/-- **Theorem 3.2 (`\label{stabilityAbs}`, `Real.sign` form)**: when both `ω(𝒯)` and
`s(A + B̂) = sup {Re λ : λ ∈ σ(A + B̂)}` are not `⊥`, their real values have the same sign. -/
theorem realSign_growthBound_abstractFdeSemigroup_eq_complexSpectralBound
    (hQ_ne : (abstractFdeSemigroup T_A hτ B).growthBound ≠ ⊥)
    (hS_ne :
      complexSpectralBound (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify) ≠ ⊥) :
    Real.sign (abstractFdeSemigroup T_A hτ B).growthBound.toReal =
      Real.sign
        (complexSpectralBound
          (((abstractConstEval B : X →ₗ[ℝ] X) +ᵥ T_A.generator).complexify)).toReal := by
  have heq :=
    complexSpectralBound_complexify_vadd_constEval_eq_spectralBound T_A hTA_pos hTA_comp he hB_pos
  rw [heq] at hS_ne ⊢
  exact realSign_growthBound_abstractFdeSemigroup_eq
    hnorm T_A hTA_pos hTA_comp he hτ hB_pos hQ_ne hS_ne

end Theorem32

end StabilityAbs

end Papers.arxiv_2302_12613

end


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Dimitra Panagou,
   "Consolidated Control Barrier Functions: Synthesis and Online Verification via Adaptation
   under Input Constraints", arXiv:2304.01815, https://arxiv.org/abs/2304.01815. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01815.Defs
public import Papers.arxiv_2304_01815.InteriorPoint
public import Papers.arxiv_2304_01815.ControlBarrier

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weight Adaptation and C-CBF-QP Safe Control (`arXiv:2304.01815`, Sections 3.2 and 4.1)

Formalization of Section 3.2 (Theorem 2 on safe weight adaptation and Formalization Note 2
counterexample to the literal filter-error inequality) and Section 4.1 (C-CBF-QP feasibility,
uniqueness, Theorem 3 on safe control, and Formalization Note 3 counterexample to the literal
input constraint) of Mitchell Black and Dimitra Panagou, *"Consolidated Control Barrier
Functions: Synthesis and Online Verification via Adaptation under Input Constraints"*
(`arXiv:2304.01815`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_01815.adaptationLaw_eq_predictorCorrectorRhs`
* `Papers.arxiv_2304_01815.sSup_ccbfFilterGain_eq`
* `Papers.arxiv_2304_01815.safe_adaptation`
* `Papers.arxiv_2304_01815.counterexample_assumption2_literal`
* `Papers.arxiv_2304_01815.ccbfControlSet_eq_qpConstraint`
* `Papers.arxiv_2304_01815.ccbfControlSet_convex`
* `Papers.arxiv_2304_01815.ccbfControlSet_isClosed`
* `Papers.arxiv_2304_01815.existsUnique_ccbfQP_opt`
* `Papers.arxiv_2304_01815.counterexample_qp_input_constraint_literal`
* `Papers.arxiv_2304_01815.safe_control`
-/

public section

open Filter Matrix Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2304_01815

/-! ## 1. Predictor-Corrector Reformulation and Filtered Control Gain -/

section AdaptationReformulation

private lemma matMulVec_neg_left {r c : ℕ} (M : Matrix (Fin r) (Fin c) ℝ)
    (v : EuclideanSpace ℝ (Fin c)) : matMulVec (-M) v = -(matMulVec M v) := by
  ext i; simp [matMulVec_apply, Finset.sum_neg_distrib]

private lemma ccbfDeriv_adaptationLaw_affine {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    ccbfDeriv H f g t w (adaptationLaw μ ν t w x u) x u =
      (deriv (fun τ ↦ H τ w x) t + ⟪gradient (fun y ↦ H t w y) x, f x⟫_ℝ +
        ⟪gradient (fun v ↦ H t v x) w, μ t w x⟫_ℝ) +
        ⟪matMulVec (g x)ᵀ (gradient (fun y ↦ H t w y) x) +
          matMulVec (ν t w x)ᵀ (gradient (fun v ↦ H t v x) w), u⟫_ℝ := by
  rw [ccbfDeriv_apply, adaptationLaw_apply, inner_add_right, inner_add_right, inner_add_left,
    inner_matMulVec, inner_matMulVec]
  ring

/-- Predictor-corrector reformulation of the control-affine weight adaptation law along a
control-affine state trajectory. -/
theorem adaptationLaw_eq_predictorCorrectorRhs {n m c : ℕ}
    {Φ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {P : Matrix (Fin c) (Fin c) ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {uTraj : ℝ → EuclideanSpace ℝ (Fin m)}
    {t : ℝ} {w : EuclideanSpace ℝ (Fin c)}
    (h_mixed : HasDerivAt (fun τ ↦ gradient (fun v ↦ Φ τ v (xTraj τ)) w)
      (deriv (fun τ ↦ gradient (fun v ↦ Φ τ v (xTraj t)) w) t +
        matMulVec (mixedGradX Φ t w (xTraj t))
          (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t))) t) :
    adaptationLaw (adaptationMu Φ f P) (adaptationNu Φ g) t w (xTraj t) (uTraj t) =
      predictorCorrectorRhs (fun τ v ↦ Φ τ v (xTraj τ)) P t w := by
  have hhess : hessOf (fun τ v ↦ Φ τ v (xTraj τ)) t w =
      hessOf (fun τ v ↦ Φ τ v (xTraj t)) t w := by
    ext i j; simp only [hessOf_apply]
  have hgrad : gradOf (fun τ v ↦ Φ τ v (xTraj τ)) t w =
      gradient (fun v ↦ Φ t v (xTraj t)) w := by rw [gradOf_def]
  have hmix : mixedGradT (fun τ v ↦ Φ τ v (xTraj τ)) t w =
      deriv (fun τ ↦ gradient (fun v ↦ Φ τ v (xTraj t)) w) t +
        matMulVec (mixedGradX Φ t w (xTraj t))
          (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t)) := by
    rw [mixedGradT_def]; exact h_mixed.deriv
  rw [adaptationLaw_apply, adaptationMu_apply, adaptationNu_apply, predictorCorrectorRhs_apply,
    hhess, hgrad, hmix, matMulVec_neg_left, matMulVec_mul, matMulVec_mul,
    ← neg_add, ← matMulVec_add]
  congr 2
  rw [matMulVec_add]; abel

/-- Filtered control-gain supremum identity over the symmetric input box `inputBox uMax`. -/
theorem sSup_ccbfFilterGain_eq {n m c : ℕ} {φ : ℝ → ℝ → ℝ}
    {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {νf : ℝ → Matrix (Fin c) (Fin m) ℝ} {uMax : Fin m → ℝ}
    {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)}
    (huMax : ∀ k : Fin m, 0 ≤ uMax k)
    (hφ_h : ∀ i : Fin c, DifferentiableAt ℝ (fun r ↦ φ r (w.ofLp i)) (h i t x))
    (hφ_w : ∀ i : Fin c, DifferentiableAt ℝ (fun s ↦ φ (h i t x) s) (w.ofLp i))
    (hh_x : ∀ i : Fin c, DifferentiableAt ℝ (h i t) x) :
    ∑ k : Fin m, |(ccbfFilterGain φ h g νf t w x).ofLp k| * uMax k =
      sSup ((fun u ↦
        ⟪gradient (fun y ↦ consolidatedCBF φ h t w y) x, matMulVec (g x) u⟫_ℝ +
        ⟪gradient (fun v ↦ consolidatedCBF φ h t v x) w, matMulVec (νf t) u⟫_ℝ) ''
        inputBox uMax) := by
  have hfun : (fun u ↦
      ⟪gradient (fun y ↦ consolidatedCBF φ h t w y) x, matMulVec (g x) u⟫_ℝ +
      ⟪gradient (fun v ↦ consolidatedCBF φ h t v x) w, matMulVec (νf t) u⟫_ℝ) =
      fun u ↦ ⟪-(ccbfFilterGain φ h g νf t w x), u⟫_ℝ := by
    funext u
    rw [inner_gradient_x_consolidatedCBF_control hφ_h hh_x,
      inner_gradient_w_consolidatedCBF hφ_w, inner_matMulVec, ccbfFilterGain_apply,
      inner_neg_left, inner_add_left]
    ring
  rw [hfun, sSup_inner_inputBox_eq huMax]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.neg_apply, abs_neg]

end AdaptationReformulation

/-! ## 2. Theorem 2 (Repaired): Safe Weight Adaptation -/

section SafeAdaptation

/-- Safe weight adaptation: under uniform strong convexity of the weight-adaptation log-barrier
objective and the repaired filter-error bounds, the adapted weights remain strictly feasible, stay
strictly within `(wMin, wMax)`, and guarantee that the C-CBF control set is nonempty for all
`t ≥ 0`. -/
theorem safe_adaptation {n m c : ℕ}
    {J : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → ℝ → ℝ} {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ → ℝ} {uMax : Fin m → ℝ} {wMin wMax : ℝ}
    {μf : ℝ → EuclideanSpace ℝ (Fin c)} {νf : ℝ → Matrix (Fin c) (Fin m) ℝ}
    {ημ ην s a b_gain : ℝ} {P : Matrix (Fin c) (Fin c) ℝ}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {wTraj : ℝ → EuclideanSpace ℝ (Fin c)}
    {uTraj : ℝ → EuclideanSpace ℝ (Fin m)}
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b_gain) (hP : IsMatrixLowerBound P b_gain)
    (huMax : ∀ k : Fin m, 0 ≤ uMax k)
    (hJ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin c) ↦ J p.1 p.2 (xTraj p.1))
      (Ici 0 ×ˢ univ))
    (hb_cont : ∀ j : Fin (2 * c + 1), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin c) ↦
        weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j p.1 p.2 (xTraj p.1))
      (Ici 0 ×ˢ univ))
    (h_nonempty : ∀ t ≥ (0 : ℝ),
      (weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t).Nonempty)
    (h_sc : ∀ t ≥ (0 : ℝ),
      StrongConvexOn (weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t) a
        (fun w ↦ weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s t w (xTraj t)))
    (h_grad : ∀ t ≥ (0 : ℝ),
      ∀ w ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t,
        HasGradientAt
          (fun v ↦ weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s t v (xTraj t))
          (gradOf (fun τ v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) t w) w)
    (h_hess : ∀ t ≥ (0 : ℝ),
      ∀ w ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t,
        IsMatrixLowerBound (hessOf (fun τ v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) t w) a)
    (hw_cont : ContinuousOn wTraj (Ici 0))
    (hw0 : wTraj 0 ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj 0)
    (h_chain : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        HasDerivAt (fun τ ↦ gradOf (fun σ v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ)) τ (wTraj τ))
          (matMulVec (hessOf (fun σ v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ)) t (wTraj t))
            (deriv wTraj t) + mixedGradT (fun σ v ↦
              weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ))
              t (wTraj t)) t)
    (h_mixed : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        HasDerivAt (fun τ ↦ gradient (fun v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) (wTraj t))
          (deriv (fun τ ↦ gradient (fun v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj t)) (wTraj t)) t +
            matMulVec (mixedGradX
              (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) t (wTraj t) (xTraj t))
              (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t))) t)
    (h_ode : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        deriv wTraj t = adaptationLaw
          (adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P)
          (adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g)
          t (wTraj t) (xTraj t) (uTraj t))
    (hφ_h : ∀ t ≥ (0 : ℝ), ∀ i : Fin c,
      DifferentiableAt ℝ (fun r ↦ φ r ((wTraj t).ofLp i)) (h i t (xTraj t)))
    (hφ_w : ∀ t ≥ (0 : ℝ), ∀ i : Fin c,
      DifferentiableAt ℝ (fun r ↦ φ (h i t (xTraj t)) r) ((wTraj t).ofLp i))
    (hh_x : ∀ t ≥ (0 : ℝ), ∀ i : Fin c, DifferentiableAt ℝ (h i t) (xTraj t))
    (hFilter : SatisfiesFilterError (consolidatedCBF φ h) g (inputBox uMax) xTraj wTraj
      (fun t ↦ adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P
        t (wTraj t) (xTraj t)) μf
      (fun t ↦ adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g
        t (wTraj t) (xTraj t)) νf ημ ην) :
    let H := consolidatedCBF φ h
    let Φ := weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s
    let μ := adaptationMu Φ f P
    let ν := adaptationNu Φ g
    ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t ∧
      (∀ i : Fin c, wMin < (wTraj t).ofLp i ∧ (wTraj t).ofLp i < wMax) ∧
      -α (H t (wTraj t) (xTraj t)) ≤
        sSup ((fun u ↦ ccbfDeriv H f g t (wTraj t)
          (adaptationLaw μ ν t (wTraj t) (xTraj t) u) (xTraj t) u) '' inputBox uMax) ∧
      (ccbfControlSet H f g μ ν (inputBox uMax) α t (wTraj t) (xTraj t)).Nonempty := by
  dsimp only
  set H := consolidatedCBF φ h
  set Φ := weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s
  set μ := adaptationMu Φ f P
  set ν := adaptationNu Φ g
  let J_t : ℝ → EuclideanSpace ℝ (Fin c) → ℝ := fun τ w ↦ J τ w (xTraj τ)
  let b_t : Fin (2 * c + 1) → ℝ → EuclideanSpace ℝ (Fin c) → ℝ :=
    fun j τ w ↦ weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j τ w (xTraj τ)
  have hlog_eq : logBarrierObj J_t b_t s = fun τ w ↦ Φ τ w (xTraj τ) := funext fun τ ↦ funext
    fun w ↦ by simp [logBarrierObj_apply, weightBarrierObj_apply, J_t, b_t, Φ]
  have hsf_eq : ∀ t, strictFeasibleSet b_t t =
      weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t := fun t ↦ by
    ext w; simp [mem_strictFeasibleSet_iff, mem_weightStrictFeasibleSet_iff, b_t]
  have hw_sf : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t := by
    have hsf := strictFeasible_of_predictorCorrector (J := J_t) (c := b_t) (P := P)
      hs ha hb hP hJ_cont hb_cont
      (fun t ht ↦ by rw [hsf_eq]; exact h_nonempty t ht)
      (fun t ht ↦ by rw [hsf_eq, hlog_eq]; exact h_sc t ht)
      (fun t ht w hw ↦ by rw [hlog_eq]; exact h_grad t ht w (by rwa [← hsf_eq]))
      (fun t ht w hw ↦ by rw [hlog_eq]; exact h_hess t ht w (by rwa [← hsf_eq]))
      hw_cont (by rwa [hsf_eq])
      (fun t ht hw ↦ by rw [hlog_eq]; exact h_chain t ht (by rwa [← hsf_eq]))
      (fun t ht hw ↦ by
        have hw' : wTraj t ∈
            weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t := by
          rwa [← hsf_eq]
        rw [hlog_eq, h_ode t ht hw']
        exact adaptationLaw_eq_predictorCorrectorRhs (h_mixed t ht hw'))
    exact fun t ht ↦ by rw [← hsf_eq]; exact hsf t ht
  rcases satisfiesFilterError_iff.mp hFilter with ⟨_, _, _, _, hErrμ, hErrν⟩
  intro t ht
  have hwt := hw_sf t ht
  have hbounds : ∀ i : Fin c, wMin < (wTraj t).ofLp i ∧ (wTraj t).ofLp i < wMax := fun i ↦ by
    have hlo := mem_weightStrictFeasibleSet_iff.mp hwt ⟨i.1, by omega⟩
    have hhi := mem_weightStrictFeasibleSet_iff.mp hwt ⟨i.1 + c, by omega⟩
    rw [weightConstraint_lower] at hlo; rw [weightConstraint_upper] at hhi
    exact ⟨by linarith, by linarith⟩
  have hccbf_lt := mem_weightStrictFeasibleSet_iff.mp hwt ⟨2 * c, by omega⟩
  rw [weightConstraint_ccbf, ccbfFilterDrift_apply,
    sSup_ccbfFilterGain_eq huMax (hφ_h t ht) (hφ_w t ht) (hh_x t ht)] at hccbf_lt
  have hμ_ge := hErrμ t ht; rw [inner_sub_right] at hμ_ge
  have hν_ge := hErrν t ht
  set a₀ : ℝ := deriv (fun τ ↦ H τ (wTraj t) (xTraj t)) t +
    ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), f (xTraj t)⟫_ℝ +
    ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t), μ t (wTraj t) (xTraj t)⟫_ℝ
  set v₀ : EuclideanSpace ℝ (Fin m) :=
    matMulVec (g (xTraj t))ᵀ (gradient (fun y ↦ H t (wTraj t) y) (xTraj t)) +
    matMulVec (ν t (wTraj t) (xTraj t))ᵀ (gradient (fun v ↦ H t v (xTraj t)) (wTraj t))
  have hlin_eq : (fun u ↦
      ⟪gradient (fun y ↦ H t (wTraj t) y) (xTraj t), matMulVec (g (xTraj t)) u⟫_ℝ +
      ⟪gradient (fun v ↦ H t v (xTraj t)) (wTraj t),
        matMulVec (ν t (wTraj t) (xTraj t)) u⟫_ℝ) = fun u ↦ ⟪v₀, u⟫_ℝ := funext fun u ↦ by
    rw [inner_add_left, inner_matMulVec, inner_matMulVec]
  have hderiv_eq : (fun u ↦ ccbfDeriv H f g t (wTraj t)
      (adaptationLaw μ ν t (wTraj t) (xTraj t) u) (xTraj t) u) = fun u ↦ a₀ + ⟪v₀, u⟫_ℝ :=
    funext fun u ↦ ccbfDeriv_adaptationLaw_affine H f g μ ν t (wTraj t) (xTraj t) u
  rcases sSup_affine_inputBox_eq huMax a₀ v₀ with ⟨hsup_eq, uStar, huStar_box, huStar_eq⟩
  have hsup_ge : -α (H t (wTraj t) (xTraj t)) ≤
      sSup ((fun u ↦ ccbfDeriv H f g t (wTraj t)
        (adaptationLaw μ ν t (wTraj t) (xTraj t) u) (xTraj t) u) '' inputBox uMax) := by
    rw [hderiv_eq, hsup_eq]
    rw [hlin_eq, sSup_inner_inputBox_eq huMax v₀] at hν_ge
    linarith
  refine ⟨hwt, hbounds, hsup_ge, ⟨uStar, mem_ccbfControlSet_iff.mpr ⟨huStar_box, ?_⟩⟩⟩
  rw [ccbfDeriv_adaptationLaw_affine]; rw [hderiv_eq] at hsup_ge; linarith

end SafeAdaptation

/-! ## 3. Formalization Note 2 Counterexample: Literal Assumption 2 Filter-Error Sign -/

section Note2Counterexample

private noncomputable def cePhi (r s : ℝ) : ℝ := Real.exp (-r * s)
private def ceH (_ : Fin 1) (_ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ := x.ofLp 0
private def ceF (_ : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (-100 : ℝ)
private def ceG (_ : EuclideanSpace ℝ (Fin 1)) : Matrix (Fin 1) (Fin 1) ℝ := 1
private def ceUMax (_ : Fin 1) : ℝ := 1
private def ceMuf (_ : ℝ) : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1000 : ℝ)
private def ceNuf (_ : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := 0
private noncomputable def ceJ (_ : ℝ) (w : EuclideanSpace ℝ (Fin 1))
    (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := (1 / 2 : ℝ) * (w.ofLp 0 - 1) ^ 2
private def ceX0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
private def ceW0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)

private noncomputable def ceBeta (wv xv : ℝ) : ℝ :=
  (1000 * xv - 99 * wv - 1) * Real.exp (-xv * wv) - 1

private noncomputable def ceBetaW (wv xv : ℝ) : ℝ :=
  (-99 - xv * (1000 * xv - 99 * wv - 1)) * Real.exp (-xv * wv)

private noncomputable def ceGB (wv xv : ℝ) : ℝ :=
  1 / (wv - 1 / 2) - 1 / (3 / 2 - wv) + ceBetaW wv xv / ceBeta wv xv

private lemma ceExp_neg_one_gt_third : (1 / 3 : ℝ) < Real.exp (-1) := by
  have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  rw [Real.exp_neg, one_div]; exact inv_strictAnti₀ (Real.exp_pos 1) h3

private lemma ceBeta_one_one_pos : 0 < ceBeta 1 1 := by
  simp only [ceBeta]; have := ceExp_neg_one_gt_third; ring_nf at this ⊢; linarith

private lemma hasGradientAt_fin1 {φ : ℝ → ℝ} {d : ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ d (y.ofLp 0)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0))
      (WithLp.toLp 2 fun _ ↦ d) y := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ φ (z.ofLp 0)) (d • L) y :=
    hφ.comp_hasFDerivAt y L.hasFDerivAt
  have hL : d • L = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)))
      (WithLp.toLp 2 fun _ : Fin 1 ↦ d) := by
    ext v
    simp [L, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, mul_comm]
  rwa [hL] at hcomp

private lemma hasFDerivAt_fin1_vec {φ : ℝ → ℝ} {d : ℝ} {y : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ d (y.ofLp 0)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ φ (z.ofLp 0))
      (d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) y := by
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  let e : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have h2 := e.hasFDerivAt.comp y (hφ.comp_hasFDerivAt y L.hasFDerivAt)
  have hfun : (⇑e ∘ φ ∘ ⇑L) =
      fun z : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ φ (z.ofLp 0) := by
    funext z; ext i; fin_cases i; simp [e, L]
  have hmap : e.comp (d • L) = d • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
    ext v i; fin_cases i; simp [e, L]
  rwa [hfun, hmap] at h2

private lemma ce_grad_x_H (t : ℝ) (w x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y ↦ consolidatedCBF cePhi ceH t w y) x =
      WithLp.toLp 2 fun _ ↦ w.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0) := by
  have hd : HasDerivAt (fun r : ℝ ↦ 1 - Real.exp (-r * w.ofLp 0))
      (w.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0)) (x.ofLp 0) := by
    have h1 : HasDerivAt (fun r : ℝ ↦ -r * w.ofLp 0) (-w.ofLp 0) (x.ofLp 0) := by
      simpa using ((hasDerivAt_id' (x.ofLp 0)).neg).mul_const (w.ofLp 0)
    convert (hasDerivAt_const (x.ofLp 0) (1 : ℝ)).fun_sub h1.exp using 1; ring
  have hEq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ consolidatedCBF cePhi ceH t w y) =
      fun y ↦ 1 - Real.exp (-y.ofLp 0 * w.ofLp 0) := funext fun y ↦ by
    simp [consolidatedCBF_apply, cePhi, ceH]
  rw [hEq]; exact (hasGradientAt_fin1 hd).gradient

private lemma ce_grad_w_H (t : ℝ) (w x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun v ↦ consolidatedCBF cePhi ceH t v x) w =
      WithLp.toLp 2 fun _ ↦ x.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0) := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-x.ofLp 0 * s))
      (x.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0)) (w.ofLp 0) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -x.ofLp 0 * s) (-x.ofLp 0) (w.ofLp 0) := by
      simpa using (hasDerivAt_id' (w.ofLp 0)).const_mul (-x.ofLp 0)
    convert (hasDerivAt_const (w.ofLp 0) (1 : ℝ)).fun_sub h1.exp using 1; ring
  have hEq : (fun v : EuclideanSpace ℝ (Fin 1) ↦ consolidatedCBF cePhi ceH t v x) =
      fun v ↦ 1 - Real.exp (-x.ofLp 0 * v.ofLp 0) := funext fun v ↦ by
    simp [consolidatedCBF_apply, cePhi, ceH]
  rw [hEq]; exact (hasGradientAt_fin1 hd).gradient

private lemma ce_deriv_t_H (t : ℝ) (w x : EuclideanSpace ℝ (Fin 1)) :
    deriv (fun τ ↦ consolidatedCBF cePhi ceH τ w x) t = 0 := by
  rw [show (fun τ ↦ consolidatedCBF cePhi ceH τ w x) =
    fun _ ↦ consolidatedCBF cePhi ceH 0 w x from funext fun _ ↦ by
      simp [consolidatedCBF_apply, ceH]]
  exact deriv_const t _

private lemma ce_weightConstraint_two (t : ℝ) (w x : EuclideanSpace ℝ (Fin 1))
    (hw : 0 < w.ofLp 0) :
    weightConstraint cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2) ceMuf ceNuf 1 1
        ⟨2, by omega⟩ t w x = -ceBeta (w.ofLp 0) (x.ofLp 0) := by
  rw [weightConstraint_ccbf, ccbfFilterDrift_apply, ccbfFilterGain_apply]
  have hlie : lieControl ceH ceG t x 0 0 = 1 := by
    have hg1 : gradient (ceH 0 t) x = WithLp.toLp 2 fun _ ↦ (1 : ℝ) :=
      (hasGradientAt_fin1 (hasDerivAt_id (x.ofLp 0))).gradient
    rw [lieControl_apply, hg1, EuclideanSpace.inner_eq_star_dotProduct]
    simp [ceG, dotProduct]
  have hph : (phiGradH cePhi ceH t w x).ofLp 0 =
      -w.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0) := by
    rw [phiGradH_apply]
    have h1 : HasDerivAt (fun r : ℝ ↦ -r * w.ofLp 0) (-w.ofLp 0) (x.ofLp 0) := by
      simpa using ((hasDerivAt_id' (x.ofLp 0)).neg).mul_const (w.ofLp 0)
    have h2 : HasDerivAt (fun r : ℝ ↦ cePhi r (w.ofLp 0))
        (-w.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0)) (x.ofLp 0) := by
      simpa [cePhi, mul_comm] using h1.exp
    simpa [ceH] using h2.deriv
  have hgain : |(matMulVec (lieControl ceH ceG t x)ᵀ (phiGradH cePhi ceH t w x) +
      matMulVec (ceNuf t)ᵀ (phiGradW cePhi ceH t w x)).ofLp 0| =
      w.ofLp 0 * Real.exp (-x.ofLp 0 * w.ofLp 0) := by
    simp only [PiLp.add_apply, matMulVec_apply, Matrix.transpose_apply, Fin.sum_univ_one,
      hlie, hph, ceNuf, Matrix.zero_apply, zero_mul, add_zero, one_mul, neg_mul, abs_neg]
    exact abs_of_pos (mul_pos hw (Real.exp_pos _))
  rw [ce_deriv_t_H, ce_grad_x_H, ce_grad_w_H, Fin.sum_univ_one, hgain]
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_one,
    consolidatedCBF_apply, cePhi, ceH, ceF, ceMuf, ceUMax, id_eq, ceBeta]
  ring

private lemma hasDerivAt_ceBeta_w (wv xv : ℝ) :
    HasDerivAt (fun v : ℝ ↦ ceBeta v xv) (ceBetaW wv xv) wv := by
  have h1 : HasDerivAt (fun v : ℝ ↦ 1000 * xv - 99 * v - 1) (-99) wv := by
    simpa using ((hasDerivAt_const wv (1000 * xv)).fun_sub
      ((hasDerivAt_id' wv).const_mul 99)).sub_const 1
  have h2 : HasDerivAt (fun v : ℝ ↦ Real.exp (-xv * v))
      (Real.exp (-xv * wv) * (-xv)) wv := by
    simpa [mul_comm] using ((hasDerivAt_id' wv).const_mul (-xv)).exp
  unfold ceBeta ceBetaW
  convert (h1.fun_mul h2).sub_const 1 using 1
  ring

private lemma ce_grad_Phi (s t : ℝ) (w x : EuclideanSpace ℝ (Fin 1))
    (hw1 : 1 / 2 < w.ofLp 0) (hw2 : w.ofLp 0 < 3 / 2) (hβ : 0 < ceBeta (w.ofLp 0) (x.ofLp 0)) :
    gradient (fun v ↦ weightBarrierObj ceJ cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2)
      ceMuf ceNuf 1 1 s t v x) w =
      WithLp.toLp 2 fun _ ↦ (w.ofLp 0 - 1) - (1 / s) * ceGB (w.ofLp 0) (x.ofLp 0) := by
  let ψ : ℝ → ℝ := fun v ↦ (1 / 2 : ℝ) * (v - 1) ^ 2 - (1 / s) *
    (Real.log (v - 1 / 2) + Real.log (3 / 2 - v) + Real.log (ceBeta v (x.ofLp 0)))
  have hψ_deriv : HasDerivAt ψ ((w.ofLp 0 - 1) - (1 / s) * ceGB (w.ofLp 0) (x.ofLp 0))
      (w.ofLp 0) := by
    have hJ : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * (v - 1) ^ 2) (w.ofLp 0 - 1) (w.ofLp 0) := by
      convert (((hasDerivAt_id' (w.ofLp 0)).sub_const 1).fun_pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    have hl1 : HasDerivAt (fun v : ℝ ↦ Real.log (v - 1 / 2))
        (1 / (w.ofLp 0 - 1 / 2)) (w.ofLp 0) := by
      simpa using ((hasDerivAt_id' (w.ofLp 0)).sub_const (1 / 2 : ℝ)).log (by linarith)
    have hl2 : HasDerivAt (fun v : ℝ ↦ Real.log (3 / 2 - v))
        (-1 / (3 / 2 - w.ofLp 0)) (w.ofLp 0) := by
      have hs' : HasDerivAt (fun v : ℝ ↦ (3 / 2 : ℝ) - v) (-1) (w.ofLp 0) := by
        simpa using (hasDerivAt_const (w.ofLp 0) (3 / 2 : ℝ)).fun_sub (hasDerivAt_id' (w.ofLp 0))
      simpa using hs'.log (by linarith)
    have hl3 : HasDerivAt (fun v : ℝ ↦ Real.log (ceBeta v (x.ofLp 0)))
        (ceBetaW (w.ofLp 0) (x.ofLp 0) / ceBeta (w.ofLp 0) (x.ofLp 0)) (w.ofLp 0) :=
      (hasDerivAt_ceBeta_w (w.ofLp 0) (x.ofLp 0)).log hβ.ne'
    convert hJ.fun_sub (((hl1.fun_add hl2).fun_add hl3).const_mul (1 / s)) using 1
    simp only [ceGB]; ring
  have hev : (fun v : EuclideanSpace ℝ (Fin 1) ↦
      weightBarrierObj ceJ cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2)
        ceMuf ceNuf 1 1 s t v x) =ᶠ[𝓝 w] fun v ↦ ψ (v.ofLp 0) := by
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) | 0 < v.ofLp 0} :=
      isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous
    filter_upwards [hopen.mem_nhds (show 0 < w.ofLp 0 by linarith)] with v hv
    rw [weightBarrierObj_apply, Fin.sum_univ_three]
    have h0 := weightConstraint_lower cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2)
      ceMuf ceNuf 1 1 (0 : Fin 1) t v x
    have h1 := weightConstraint_upper cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2)
      ceMuf ceNuf 1 1 (0 : Fin 1) t v x
    have h2 := ce_weightConstraint_two t v x hv
    change ceJ t v x - (1 / s) * (Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _
        ⟨(0 : Fin 1).1, by omega⟩ t v x) +
      Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1 + 1, by omega⟩ t v x) +
      Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨2, by omega⟩ t v x)) = ψ (v.ofLp 0)
    rw [h0, h1, h2]; simp only [ceJ, ψ]; ring_nf
  exact ((hasGradientAt_fin1 hψ_deriv).congr_of_eventuallyEq hev).gradient

private lemma ceGB_diff_w : DifferentiableAt ℝ (fun v ↦ ceGB v 1) 1 := by
  have h1 : DifferentiableAt ℝ (fun v : ℝ ↦ (1 : ℝ) / (v - 1 / 2)) 1 :=
    (differentiableAt_const 1).div (differentiableAt_id.sub (differentiableAt_const _))
      (by norm_num)
  have h2 : DifferentiableAt ℝ (fun v : ℝ ↦ (1 : ℝ) / (3 / 2 - v)) 1 :=
    (differentiableAt_const 1).div ((differentiableAt_const _).sub differentiableAt_id)
      (by norm_num)
  have hbw : DifferentiableAt ℝ (fun v : ℝ ↦ ceBetaW v 1) 1 := by unfold ceBetaW; fun_prop
  exact (h1.sub h2).add (hbw.div (hasDerivAt_ceBeta_w 1 1).differentiableAt ceBeta_one_one_pos.ne')

private lemma ceGB_diff_x : DifferentiableAt ℝ (fun y ↦ ceGB 1 y) 1 := by
  have hbw : DifferentiableAt ℝ (fun y : ℝ ↦ ceBetaW 1 y) 1 := by unfold ceBetaW; fun_prop
  have hb : DifferentiableAt ℝ (fun y : ℝ ↦ ceBeta 1 y) 1 := by unfold ceBeta; fun_prop
  unfold ceGB; exact (differentiableAt_const _).add (hbw.div hb ceBeta_one_one_pos.ne')

private lemma ce_Phi_indep_t (s τ : ℝ) (v x : EuclideanSpace ℝ (Fin 1)) :
    weightBarrierObj ceJ cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2) ceMuf ceNuf 1 1 s τ v x =
      weightBarrierObj ceJ cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2) ceMuf ceNuf 1 1 s 0 v x := by
  simp only [weightBarrierObj_apply, ceJ]
  congr 2; refine Finset.sum_congr rfl fun j _ ↦ ?_
  fin_cases j
  · change Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1, by omega⟩ τ v x) =
      Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1, by omega⟩ 0 v x)
    rw [weightConstraint_lower, weightConstraint_lower]
  · change Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1 + 1, by omega⟩
        τ v x) = Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1 + 1, by omega⟩
        0 v x)
    rw [weightConstraint_upper, weightConstraint_upper]
  · change Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨2, by omega⟩ τ v x) =
      Real.log (-weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨2, by omega⟩ 0 v x)
    have hH : consolidatedCBF cePhi ceH τ v x = consolidatedCBF cePhi ceH 0 v x := by
      simp [consolidatedCBF_apply, ceH]
    have hlc : lieControl ceH ceG τ x = lieControl ceH ceG 0 x := by
      ext i j; simp only [lieControl_apply]; rfl
    have hph : phiGradH cePhi ceH τ v x = phiGradH cePhi ceH 0 v x := by
      ext i; simp [phiGradH_apply, ceH]
    have hpw : phiGradW cePhi ceH τ v x = phiGradW cePhi ceH 0 v x := by
      ext i; simp [phiGradW_apply, ceH]
    rw [weightConstraint_ccbf, weightConstraint_ccbf, ccbfFilterDrift_apply,
      ccbfFilterDrift_apply, ccbfFilterGain_apply, ccbfFilterGain_apply,
      ce_deriv_t_H τ, ce_deriv_t_H 0, ce_grad_x_H τ, ce_grad_x_H 0, ce_grad_w_H τ, ce_grad_w_H 0,
      hH, hlc, hph, hpw]
    rfl

private lemma inv_fin1_apply (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M 0 0 ≠ 0) :
    M⁻¹ 0 0 = (M 0 0)⁻¹ := by
  have hdet : IsUnit M.det := by rw [Matrix.det_fin_one, isUnit_iff_ne_zero]; exact hM
  have hmul := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ A 0 0) (Matrix.mul_nonsing_inv M hdet)
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
  exact eq_inv_of_mul_eq_one_right hmul

/-- Counterexample to the literal filter-error inequalities: a concrete 1D system with actual
`adaptationMu` and `adaptationNu` showing that `SatisfiesFilterErrorLiteral` fails to guarantee
nonemptiness of `ccbfControlSet` even when the state is safe, the weights are strictly feasible,
and the log-barrier Hessian is uniformly coercive (`⪰ (1/2) I`). -/
theorem counterexample_assumption2_literal :
    let φ : ℝ → ℝ → ℝ := fun r s ↦ Real.exp (-r * s)
    let h : Fin 1 → ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x.ofLp 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-100 : ℝ))
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let uMax : Fin 1 → ℝ := fun _ ↦ 1
    let α : ℝ → ℝ := id
    let wMin : ℝ := 1 / 2
    let wMax : ℝ := 3 / 2
    let μf : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ (1000 : ℝ))
    let νf : ℝ → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 0
    let ημ : ℝ := 1
    let ην : ℝ := 1
    let J : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun _ w _ ↦ (1 / 2 : ℝ) * (w.ofLp 0 - 1) ^ 2
    let P : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    ∃ s > (0 : ℝ),
      let Φ := weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s
      x₀ ∈ ccbfSafeSet (consolidatedCBF φ h) 0 w₀ ∧
      w₀ ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην (fun _ ↦ x₀) 0 ∧
      IsMatrixLowerBound (hessOf (fun τ v ↦ Φ τ v x₀) 0 w₀) (1 / 2) ∧
      SatisfiesFilterErrorLiteral (consolidatedCBF φ h) g (inputBox uMax)
        (fun _ ↦ x₀) (fun _ ↦ w₀)
        (fun _ ↦ adaptationMu Φ f P 0 w₀ x₀) μf
        (fun _ ↦ adaptationNu Φ g 0 w₀ x₀) νf ημ ην ∧
      sSup ((fun u ↦ ccbfDeriv (consolidatedCBF φ h) f g 0 w₀
        (adaptationLaw (adaptationMu Φ f P) (adaptationNu Φ g) 0 w₀ x₀ u) x₀ u) ''
        inputBox uMax) < -α (consolidatedCBF φ h 0 w₀ x₀) ∧
      ccbfControlSet (consolidatedCBF φ h) f g
        (adaptationMu Φ f P) (adaptationNu Φ g) (inputBox uMax) α 0 w₀ x₀ = ∅ := by
  dsimp only
  let gB₀ : ℝ := ceGB 1 1
  let hB₀ : ℝ := deriv (fun v ↦ ceGB v 1) 1
  let mB₀ : ℝ := deriv (fun y ↦ ceGB 1 y) 1
  let s : ℝ := max 1 (max (2 * |hB₀| + 1) (max (2 * |gB₀ - 100 * mB₀| + 1) (2 * |mB₀| + 1)))
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs_hB : 2 * |hB₀| + 1 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs_mu : 2 * |gB₀ - 100 * mB₀| + 1 ≤ s :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hs_nu : 2 * |mB₀| + 1 ≤ s :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  set Φ := weightBarrierObj ceJ cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2) ceMuf ceNuf 1 1 s
  have hsafe : ceX0 ∈ ccbfSafeSet (consolidatedCBF cePhi ceH) 0 ceW0 := by
    rw [mem_ccbfSafeSet_iff, consolidatedCBF_apply]
    simp only [Fin.sum_univ_one, cePhi, ceH, ceX0, ceW0]
    linarith [Real.exp_lt_one_iff.mpr (show (-1 * 1 : ℝ) < 0 by norm_num)]
  have hsf : ceW0 ∈ weightStrictFeasibleSet cePhi ceH ceF ceG id ceUMax (1 / 2) (3 / 2)
      ceMuf ceNuf 1 1 (fun _ ↦ ceX0) 0 := by
    rw [mem_weightStrictFeasibleSet_iff]; intro j; fin_cases j
    · change weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1, by omega⟩ 0 ceW0 ceX0 < 0
      rw [weightConstraint_lower]; simp only [ceW0]; norm_num
    · change weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨(0 : Fin 1).1 + 1, by omega⟩ 0 ceW0 ceX0 < 0
      rw [weightConstraint_upper]; simp only [ceW0]; norm_num
    · change weightConstraint _ _ _ _ _ _ _ _ _ _ _ _ ⟨2, by omega⟩ 0 ceW0 ceX0 < 0
      rw [ce_weightConstraint_two 0 ceW0 ceX0 (by simp [ceW0])]
      simpa [ceW0, ceX0] using neg_lt_zero.mpr ceBeta_one_one_pos
  have hgrad0 : gradient (fun v ↦ Φ 0 v ceX0) ceW0 = WithLp.toLp 2 fun _ ↦ -(1 / s) * gB₀ := by
    simpa [Φ, ceW0, ceX0, gB₀] using ce_grad_Phi s 0 ceW0 ceX0 (by simp [ceW0]; norm_num)
      (by simp [ceW0]; norm_num) (by simpa [ceW0, ceX0] using ceBeta_one_one_pos)
  have hhess0 : hessOf (fun τ v ↦ Φ τ v ceX0) 0 ceW0 0 0 = 1 - (1 / s) * hB₀ := by
    have hcont_β : Continuous (fun v : EuclideanSpace ℝ (Fin 1) ↦ ceBeta (v.ofLp 0) 1) := by
      unfold ceBeta; fun_prop
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 1) |
        1 / 2 < v.ofLp 0 ∧ v.ofLp 0 < 3 / 2 ∧ 0 < ceBeta (v.ofLp 0) 1} :=
      (isOpen_Ioi.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
        ((isOpen_Iio.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
          (isOpen_Ioi.preimage hcont_β))
    have hmem : ceW0 ∈ {v : EuclideanSpace ℝ (Fin 1) |
        1 / 2 < v.ofLp 0 ∧ v.ofLp 0 < 3 / 2 ∧ 0 < ceBeta (v.ofLp 0) 1} :=
      ⟨by simp [ceW0]; norm_num, by simp [ceW0]; norm_num, by simpa [ceW0] using ceBeta_one_one_pos⟩
    have hev : (fun v ↦ gradient (fun u ↦ Φ 0 u ceX0) v) =ᶠ[𝓝 ceW0]
        fun v ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (v.ofLp 0 - 1) - (1 / s) * ceGB (v.ofLp 0) 1 := by
      filter_upwards [hopen.mem_nhds hmem] with v hv
      simpa [Φ, ceX0] using ce_grad_Phi s 0 v ceX0 hv.1 hv.2.1 (by simpa [ceX0] using hv.2.2)
    have hd : HasDerivAt (fun v : ℝ ↦ (v - 1) - (1 / s) * ceGB v 1) (1 - (1 / s) * hB₀)
        (ceW0.ofLp 0) :=
      ((hasDerivAt_id' 1).sub_const 1).fun_sub (ceGB_diff_w.hasDerivAt.const_mul (1 / s))
    rw [hessOf_apply, hev.fderiv_eq, (hasFDerivAt_fin1_vec hd).fderiv]; simp
  have hmix0 : mixedGradX Φ 0 ceW0 ceX0 0 0 = -(1 / s) * mB₀ := by
    have hcont_β : Continuous (fun y : EuclideanSpace ℝ (Fin 1) ↦ ceBeta 1 (y.ofLp 0)) := by
      unfold ceBeta; fun_prop
    have hev : (fun y ↦ gradient (fun v ↦ Φ 0 v y) ceW0) =ᶠ[𝓝 ceX0]
        fun y ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ -(1 / s) * ceGB 1 (y.ofLp 0) := by
      filter_upwards [(isOpen_Ioi.preimage hcont_β).mem_nhds
        (by simpa [ceX0] using ceBeta_one_one_pos)] with y hy
      simpa [Φ, ceW0] using ce_grad_Phi s 0 ceW0 y (by simp [ceW0]; norm_num)
        (by simp [ceW0]; norm_num) (by simpa [ceW0] using hy)
    have hd : HasDerivAt (fun y : ℝ ↦ -(1 / s) * ceGB 1 y) (-(1 / s) * mB₀) (ceX0.ofLp 0) :=
      ceGB_diff_x.hasDerivAt.const_mul (-(1 / s))
    rw [mixedGradX_apply, hev.fderiv_eq, (hasFDerivAt_fin1_vec hd).fderiv]; simp
  have hH_ge : (1 / 2 : ℝ) ≤ 1 - (1 / s) * hB₀ := by
    have h1 : (1 / s) * |hB₀| ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_iff₀ hs_pos]; linarith
    have h2 : (1 / s) * hB₀ ≤ (1 / s) * |hB₀| :=
      mul_le_mul_of_nonneg_left (le_abs_self hB₀) (by positivity)
    linarith
  have hLB : IsMatrixLowerBound (hessOf (fun τ v ↦ Φ τ v ceX0) 0 ceW0) (1 / 2) := by
    rw [isMatrixLowerBound_iff]; intro v
    have hnorm : ‖v‖ ^ 2 = (v.ofLp 0) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, sq]
    have hinner : ⟪v, matMulVec (hessOf (fun τ v ↦ Φ τ v ceX0) 0 ceW0) v⟫_ℝ =
        hessOf (fun τ v ↦ Φ τ v ceX0) 0 ceW0 0 0 * (v.ofLp 0) ^ 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, matMulVec_apply, sq]; ring
    rw [hnorm, hinner, hhess0]; nlinarith [sq_nonneg (v.ofLp 0)]
  have hdt_Phi : deriv (fun τ ↦ gradient (fun v ↦ Φ τ v ceX0) ceW0) 0 = 0 := by
    rw [show (fun τ ↦ gradient (fun v ↦ Φ τ v ceX0) ceW0) =
      fun _ ↦ gradient (fun v ↦ Φ 0 v ceX0) ceW0 from
        funext fun τ ↦ congrArg (fun F ↦ gradient F ceW0)
          (funext fun v ↦ ce_Phi_indep_t s τ v ceX0),
      deriv_const]
  have hinv := inv_fin1_apply (hessOf (fun τ v ↦ Φ τ v ceX0) 0 ceW0) (by linarith)
  set μ0 : ℝ := (adaptationMu Φ ceF 1 0 ceW0 ceX0).ofLp 0
  set ν0 : ℝ := adaptationNu Φ ceG 0 ceW0 ceX0 0 0
  have hμ0_eq : μ0 = ((1 / s) * (gB₀ - 100 * mB₀)) / (1 - (1 / s) * hB₀) := by
    simp only [μ0, adaptationMu_apply, PiLp.neg_apply, matMulVec_apply, Fin.sum_univ_one,
      hinv, hhess0, hdt_Phi, PiLp.add_apply, add_zero, matMulVec_one, hgrad0, hmix0, ceF]; ring
  have hν0_eq : ν0 = ((1 / s) * mB₀) / (1 - (1 / s) * hB₀) := by
    simp only [ν0, adaptationNu_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_one,
      hinv, hhess0, hmix0, ceG, Matrix.one_apply_eq]; ring
  have hμ0_abs : |μ0| ≤ 1 := by
    rw [hμ0_eq, abs_div, abs_of_pos (by linarith : 0 < 1 - (1 / s) * hB₀), div_le_one (by linarith),
      abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
    have h1 : (1 / s) * |gB₀ - 100 * mB₀| ≤ 1 / 2 := by
      rw [one_div_mul_eq_div, div_le_iff₀ hs_pos]; linarith
    linarith
  have hν0_abs : |ν0| ≤ 1 := by
    rw [hν0_eq, abs_div, abs_of_pos (by linarith : 0 < 1 - (1 / s) * hB₀), div_le_one (by linarith),
      abs_mul, abs_of_pos (one_div_pos.mpr hs_pos)]
    have h1 : (1 / s) * |mB₀| ≤ 1 / 2 := by rw [one_div_mul_eq_div, div_le_iff₀ hs_pos]; linarith
    linarith
  have huMax_nn : ∀ k : Fin 1, 0 ≤ ceUMax k := fun _ ↦ by simp [ceUMax]
  have hgradx0 : ∀ t, gradient (fun y ↦ consolidatedCBF cePhi ceH t ceW0 y) ceX0 =
      WithLp.toLp 2 fun _ ↦ Real.exp (-1) := fun t ↦ by
    simpa [ceW0, ceX0] using ce_grad_x_H t ceW0 ceX0
  have hgradw0 : ∀ t, gradient (fun v ↦ consolidatedCBF cePhi ceH t v ceX0) ceW0 =
      WithLp.toLp 2 fun _ ↦ Real.exp (-1) := fun t ↦ by
    simpa [ceW0, ceX0] using ce_grad_w_H t ceW0 ceX0
  have hν_le : |1 + ν0| ≤ 2 := calc
    |1 + ν0| ≤ |1| + |ν0| := abs_add_le 1 ν0
    _ ≤ 2 := by norm_num; linarith
  have hLit : SatisfiesFilterErrorLiteral (consolidatedCBF cePhi ceH) ceG (inputBox ceUMax)
      (fun _ ↦ ceX0) (fun _ ↦ ceW0) (fun _ ↦ adaptationMu Φ ceF 1 0 ceW0 ceX0) ceMuf
      (fun _ ↦ adaptationNu Φ ceG 0 ceW0 ceX0) ceNuf 1 1 := by
    rw [satisfiesFilterErrorLiteral_iff]
    refine ⟨inputBox_nonempty huMax_nn, inputBox_isCompact ceUMax, zero_lt_one, zero_lt_one,
      fun t _ ↦ ?_, fun t _ ↦ ?_⟩
    · rw [hgradw0 t, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_one, PiLp.sub_apply, ceMuf]
      have hμ_le : μ0 ≤ 1 := (abs_le.mp hμ0_abs).2
      nlinarith [Real.exp_pos (-1 : ℝ)]
    · have hSf : (fun u ↦
          ⟪gradient (fun y ↦ consolidatedCBF cePhi ceH t ceW0 y) ceX0, matMulVec (ceG ceX0) u⟫_ℝ +
          ⟪gradient (fun v ↦ consolidatedCBF cePhi ceH t v ceX0) ceW0, matMulVec (ceNuf t) u⟫_ℝ) =
          fun u ↦ ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (-1), u⟫_ℝ := funext fun u ↦ by
        rw [hgradx0 t, hgradw0 t]
        simp [ceG, ceNuf, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      have hS : (fun u ↦
          ⟪gradient (fun y ↦ consolidatedCBF cePhi ceH t ceW0 y) ceX0, matMulVec (ceG ceX0) u⟫_ℝ +
          ⟪gradient (fun v ↦ consolidatedCBF cePhi ceH t v ceX0) ceW0,
            matMulVec (adaptationNu Φ ceG 0 ceW0 ceX0) u⟫_ℝ) =
          fun u ↦ ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (-1) * (1 + ν0), u⟫_ℝ := funext fun u ↦ by
        rw [hgradx0 t, hgradw0 t]
        simp only [ceG, matMulVec_one, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
          dotProduct, Fin.sum_univ_one, matMulVec_apply, ν0]; ring
      rw [hSf, hS, sSup_inner_inputBox_eq huMax_nn, sSup_inner_inputBox_eq huMax_nn]
      simp only [Fin.sum_univ_one, ceUMax, mul_one, abs_mul, abs_of_pos (Real.exp_pos (-1 : ℝ))]
      have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      nlinarith [Real.exp_pos (-1 : ℝ)]
  have hccbf_aff : ∀ u : EuclideanSpace ℝ (Fin 1),
      ccbfDeriv (consolidatedCBF cePhi ceH) ceF ceG 0 ceW0
        (adaptationLaw (adaptationMu Φ ceF 1) (adaptationNu Φ ceG) 0 ceW0 ceX0 u) ceX0 u =
        Real.exp (-1) * (-100 + μ0) +
          ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (-1) * (1 + ν0), u⟫_ℝ := fun u ↦ by
    rw [ccbfDeriv_apply, adaptationLaw_apply, ce_deriv_t_H, hgradx0 0, hgradw0 0]
    simp only [zero_add, ceF, ceG, matMulVec_one, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, dotProduct, Fin.sum_univ_one, PiLp.add_apply, matMulVec_apply, μ0, ν0]; ring
  have hsup_eq : sSup ((fun u ↦ ccbfDeriv (consolidatedCBF cePhi ceH) ceF ceG 0 ceW0
      (adaptationLaw (adaptationMu Φ ceF 1) (adaptationNu Φ ceG) 0 ceW0 ceX0 u) ceX0 u) ''
      inputBox ceUMax) = Real.exp (-1) * (-100 + μ0) + Real.exp (-1) * |1 + ν0| := by
    rw [show (fun u ↦ ccbfDeriv (consolidatedCBF cePhi ceH) ceF ceG 0 ceW0
        (adaptationLaw (adaptationMu Φ ceF 1) (adaptationNu Φ ceG) 0 ceW0 ceX0 u) ceX0 u) =
        fun u ↦ Real.exp (-1) * (-100 + μ0) +
          ⟪WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (-1) * (1 + ν0), u⟫_ℝ from funext hccbf_aff,
      (sSup_affine_inputBox_eq huMax_nn _ _).1]
    simp [ceUMax, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hsup_lt : sSup ((fun u ↦ ccbfDeriv (consolidatedCBF cePhi ceH) ceF ceG 0 ceW0
      (adaptationLaw (adaptationMu Φ ceF 1) (adaptationNu Φ ceG) 0 ceW0 ceX0 u) ceX0 u) ''
      inputBox ceUMax) < -id (consolidatedCBF cePhi ceH 0 ceW0 ceX0) := by
    rw [hsup_eq]; simp only [id_eq, consolidatedCBF_apply, Fin.sum_univ_one, cePhi, ceH, ceX0, ceW0]
    have hμ_le : μ0 ≤ 1 := (abs_le.mp hμ0_abs).2
    have hthird := ceExp_neg_one_gt_third; ring_nf at hthird ⊢
    nlinarith [Real.exp_pos (-1 : ℝ)]
  have hempty : ccbfControlSet (consolidatedCBF cePhi ceH) ceF ceG
      (adaptationMu Φ ceF 1) (adaptationNu Φ ceG) (inputBox ceUMax) id 0 ceW0 ceX0 = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro u hu
    rcases mem_ccbfControlSet_iff.mp hu with ⟨hu_box, hu_ge⟩
    rcases exists_mem_inputBox_inner_eq huMax_nn
      (WithLp.toLp 2 fun _ : Fin 1 ↦ Real.exp (-1) * (1 + ν0)) with ⟨_, _, _, hlin⟩
    have hle := hlin u hu_box
    simp only [Fin.sum_univ_one, ceUMax, mul_one, abs_mul,
      abs_of_pos (Real.exp_pos (-1 : ℝ))] at hle
    rw [hccbf_aff u] at hu_ge; rw [hsup_eq] at hsup_lt; linarith
  exact ⟨s, hs_pos, hsafe, hsf, hLB, hLit, hsup_lt, hempty⟩

end Note2Counterexample

/-! ## 4. C-CBF-QP Geometry, Existence/Uniqueness, and Formalization Note 3 Counterexample -/

section CCBFQP

/-- Equivalence between `ccbfControlSet` on `inputBox uMax` and the `2m + 1` repaired QP
constraints `qpConstraint`. -/
theorem ccbfControlSet_eq_qpConstraint {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (α : ℝ → ℝ) (uMax : Fin m → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    ccbfControlSet H f g μ ν (inputBox uMax) α t w x =
      {u | ∀ k : Fin (2 * m + 1), qpConstraint H f g μ ν α uMax k t w x u ≤ 0} := by
  ext u
  simp only [mem_ccbfControlSet_iff, mem_inputBox_iff, mem_ofPred_eq]
  refine ⟨fun ⟨hu_box, hu_cbf⟩ k ↦ ?_, fun hk ↦ ⟨fun i ↦ ?_, ?_⟩⟩
  · by_cases hk1 : k.1 < m
    · have hk_eq : k = ⟨(⟨k.1, hk1⟩ : Fin m).1, by omega⟩ := Fin.ext rfl
      rw [hk_eq, qpConstraint_lower]; linarith [(hu_box ⟨k.1, hk1⟩).1]
    · by_cases hk2 : k.1 < 2 * m
      · have hk_eq : k = ⟨(⟨k.1 - m, by omega⟩ : Fin m).1 + m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hk_eq, qpConstraint_upper]; linarith [(hu_box ⟨k.1 - m, by omega⟩).2]
      · have hk_eq : k = ⟨2 * m, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hk_eq, qpConstraint_ccbf]; linarith
  · have hlo := hk ⟨i.1, by omega⟩; have hhi := hk ⟨i.1 + m, by omega⟩
    rw [qpConstraint_lower] at hlo; rw [qpConstraint_upper] at hhi
    exact ⟨by linarith, by linarith⟩
  · have hcbf := hk ⟨2 * m, by omega⟩; rw [qpConstraint_ccbf] at hcbf; linarith

/-- The C-CBF control set on `inputBox uMax` is convex. -/
theorem ccbfControlSet_convex {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (uMax : Fin m → ℝ) (α : ℝ → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (ccbfControlSet H f g μ ν (inputBox uMax) α t w x) := by
  intro u₁ hu₁ u₂ hu₂ a b ha hb hab
  rcases mem_ccbfControlSet_iff.mp hu₁ with ⟨hu₁_box, hu₁_ge⟩
  rcases mem_ccbfControlSet_iff.mp hu₂ with ⟨hu₂_box, hu₂_ge⟩
  refine mem_ccbfControlSet_iff.mpr ⟨inputBox_convex uMax hu₁_box hu₂_box ha hb hab, ?_⟩
  set c₀ : ℝ := deriv (fun τ ↦ H τ w x) t + ⟪gradient (fun y ↦ H t w y) x, f x⟫_ℝ +
    ⟪gradient (fun v ↦ H t v x) w, μ t w x⟫_ℝ
  set v₀ : EuclideanSpace ℝ (Fin m) :=
    matMulVec (g x)ᵀ (gradient (fun y ↦ H t w y) x) +
    matMulVec (ν t w x)ᵀ (gradient (fun v ↦ H t v x) w)
  rw [ccbfDeriv_adaptationLaw_affine] at hu₁_ge hu₂_ge ⊢
  change 0 ≤ c₀ + ⟪v₀, a • u₁ + b • u₂⟫_ℝ + α (H t w x)
  change 0 ≤ c₀ + ⟪v₀, u₁⟫_ℝ + α (H t w x) at hu₁_ge
  change 0 ≤ c₀ + ⟪v₀, u₂⟫_ℝ + α (H t w x) at hu₂_ge
  rw [inner_add_right, inner_smul_right, inner_smul_right]
  calc (0 : ℝ)
      ≤ a * (c₀ + ⟪v₀, u₁⟫_ℝ + α (H t w x)) + b * (c₀ + ⟪v₀, u₂⟫_ℝ + α (H t w x)) := by positivity
    _ = c₀ + (a * ⟪v₀, u₁⟫_ℝ + b * ⟪v₀, u₂⟫_ℝ) + α (H t w x) := by
        linear_combination (c₀ + α (H t w x)) * hab

/-- The C-CBF control set on `inputBox uMax` is closed. -/
theorem ccbfControlSet_isClosed {n m c : ℕ}
    (H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c))
    (ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ)
    (uMax : Fin m → ℝ) (α : ℝ → ℝ)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin c)) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (ccbfControlSet H f g μ ν (inputBox uMax) α t w x) := by
  set a₀ : ℝ := deriv (fun τ ↦ H τ w x) t + ⟪gradient (fun y ↦ H t w y) x, f x⟫_ℝ +
    ⟪gradient (fun v ↦ H t v x) w, μ t w x⟫_ℝ + α (H t w x)
  set v₀ : EuclideanSpace ℝ (Fin m) :=
    matMulVec (g x)ᵀ (gradient (fun y ↦ H t w y) x) +
    matMulVec (ν t w x)ᵀ (gradient (fun v ↦ H t v x) w)
  have hEq : ccbfControlSet H f g μ ν (inputBox uMax) α t w x =
      inputBox uMax ∩ (fun u ↦ a₀ + ⟪v₀, u⟫_ℝ) ⁻¹' Ici 0 := by
    ext u
    simp only [mem_ccbfControlSet_iff, mem_inter_iff, mem_preimage, mem_Ici,
      ccbfDeriv_adaptationLaw_affine, a₀, v₀]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, by linarith⟩⟩
  rw [hEq]
  exact (inputBox_isClosed uMax).inter
    (isClosed_Ici.preimage (continuous_const.add (continuous_const.inner continuous_id)))

/-- Existence and uniqueness of the C-CBF-QP optimal control whenever the C-CBF control set is
nonempty. -/
theorem existsUnique_ccbfQP_opt {n m c : ℕ}
    {H : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {μ : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin c)}
    {ν : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → Matrix (Fin c) (Fin m) ℝ}
    {uMax : Fin m → ℝ} {α : ℝ → ℝ}
    {t : ℝ} {w : EuclideanSpace ℝ (Fin c)} {x : EuclideanSpace ℝ (Fin n)}
    (hne : (ccbfControlSet H f g μ ν (inputBox uMax) α t w x).Nonempty)
    (u₀ : EuclideanSpace ℝ (Fin m)) :
    ∃! uStar : EuclideanSpace ℝ (Fin m),
      IsCCBFQPOpt (ccbfControlSet H f g μ ν (inputBox uMax) α t w x) u₀ uStar := by
  set K := ccbfControlSet H f g μ ν (inputBox uMax) α t w x
  have hconv : Convex ℝ K := ccbfControlSet_convex H f g μ ν uMax α t w x
  have hclosed : IsClosed K := ccbfControlSet_isClosed H f g μ ν uMax α t w x
  obtain ⟨uStar, huStar_mem, huStar_min⟩ :=
    exists_norm_eq_iInf_of_complete_convex hne hclosed.isComplete hconv u₀
  have hopt : IsCCBFQPOpt K u₀ uStar := by
    rw [isCCBFQPOpt_iff]; refine ⟨huStar_mem, fun u hu ↦ ?_⟩
    simp only [ccbfQPObj_apply]
    have hbdd : BddBelow (range fun v : K ↦ ‖u₀ - v‖) :=
      ⟨0, by rintro _ ⟨v, rfl⟩; exact norm_nonneg _⟩
    have hle : ‖u₀ - uStar‖ ≤ ‖u₀ - u‖ := by rw [huStar_min]; exact ciInf_le hbdd ⟨u, hu⟩
    rw [norm_sub_rev uStar u₀, norm_sub_rev u u₀]
    nlinarith [norm_nonneg (u₀ - uStar), norm_nonneg (u₀ - u)]
  refine ⟨uStar, hopt, fun u₁ hu₁ ↦ ?_⟩
  rcases isCCBFQPOpt_iff.mp hu₁ with ⟨hu₁_mem, hu₁_le⟩
  rcases isCCBFQPOpt_iff.mp hopt with ⟨_, huStar_le⟩
  have hmid_ge : ccbfQPObj u₀ uStar ≤ ccbfQPObj u₀ ((1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • uStar) :=
    huStar_le _ (hconv hu₁_mem huStar_mem (by norm_num) (by norm_num) (by norm_num))
  have heq_obj : ccbfQPObj u₀ u₁ = ccbfQPObj u₀ uStar :=
    le_antisymm (hu₁_le _ huStar_mem) (huStar_le _ hu₁_mem)
  simp only [ccbfQPObj_apply] at hmid_ge heq_obj
  have hpar := parallelogram_law_with_norm ℝ (u₁ - u₀) (uStar - u₀)
  have hmid_eq : (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • uStar - u₀ =
      (1 / 2 : ℝ) • ((u₁ - u₀) + (uStar - u₀)) := by
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hmid_norm : ‖(1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • uStar - u₀‖ =
      (1 / 2 : ℝ) * ‖(u₁ - u₀) + (uStar - u₀)‖ := by
    rw [hmid_eq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [hmid_norm] at hmid_ge
  rw [show (u₁ - u₀) - (uStar - u₀) = u₁ - uStar by abel] at hpar
  have hzero : ‖u₁ - uStar‖ = 0 := by nlinarith [norm_nonneg (u₁ - uStar)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- Counterexample to the literal QP input constraints: `qpInputConstraintLiteral` excludes
`0 ∈ inputBox uMax`, collapses the feasible set to the singleton `{1}`, and makes a feasible
C-CBF-QP infeasible. -/
theorem counterexample_qp_input_constraint_literal :
    let uMax : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
    let H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x.ofLp 0
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
    let μ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
    let ν : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
    let α : ℝ → ℝ := id
    ((0 : EuclideanSpace ℝ (Fin 1)) ∈ inputBox uMax ∧
      0 < qpInputConstraintLiteral uMax ⟨0, by omega⟩ 0) ∧
    (∀ u : EuclideanSpace ℝ (Fin 1),
      (∀ k : Fin 2, qpInputConstraintLiteral uMax k u ≤ 0) ↔ u.ofLp 0 = 1) ∧
    (ccbfControlSet H f g μ ν (inputBox uMax) α 0 0 0).Nonempty ∧
    ¬ ∃ u : EuclideanSpace ℝ (Fin 1),
      (∀ k : Fin 2, qpInputConstraintLiteral uMax k u ≤ 0) ∧
      0 ≤ ccbfDeriv H f g 0 0 (adaptationLaw μ ν 0 0 0 u) 0 u + α (H 0 0 0) := by
  dsimp only
  let uMax : Fin 1 → ℝ := fun _ ↦ (1 : ℝ)
  let H : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ _ x ↦ x.ofLp 0
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 1) → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ -1
  let μ : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
    EuclideanSpace ℝ (Fin 1) := fun _ _ _ ↦ 0
  let ν : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
    Matrix (Fin 1) (Fin 1) ℝ := fun _ _ _ ↦ 0
  have hlit_iff : ∀ u : EuclideanSpace ℝ (Fin 1),
      (∀ k : Fin 2, qpInputConstraintLiteral uMax k u ≤ 0) ↔ u.ofLp 0 = 1 := fun u ↦ by
    constructor
    · intro hk
      have h0 := hk ⟨(0 : Fin 1).1, by omega⟩; have h1 := hk ⟨(0 : Fin 1).1 + 1, by omega⟩
      rw [qpInputConstraintLiteral_lower] at h0; rw [qpInputConstraintLiteral_upper] at h1
      simp only [uMax] at h0 h1; linarith
    · intro hu k; fin_cases k
      · change qpInputConstraintLiteral uMax ⟨(0 : Fin 1).1, by omega⟩ u ≤ 0
        rw [qpInputConstraintLiteral_lower]; simp only [uMax]; linarith
      · change qpInputConstraintLiteral uMax ⟨(0 : Fin 1).1 + 1, by omega⟩ u ≤ 0
        rw [qpInputConstraintLiteral_upper]; simp only [uMax]; linarith
  have hderiv_val : ∀ u : EuclideanSpace ℝ (Fin 1),
      ccbfDeriv H f g 0 0 (adaptationLaw μ ν 0 0 0 u) 0 u + id (H 0 0 0) = -u.ofLp 0 := fun u ↦ by
    rw [ccbfDeriv_apply, adaptationLaw_apply]
    have hdt : deriv (fun τ ↦ H τ 0 0) 0 = 0 := deriv_const 0 _
    have hgx : gradient (fun y ↦ H 0 0 y) 0 = WithLp.toLp 2 fun _ ↦ (1 : ℝ) :=
      (hasGradientAt_fin1 (hasDerivAt_id ((0 : EuclideanSpace ℝ (Fin 1)).ofLp 0))).gradient
    have hzeroM : matMulVec (0 : Matrix (Fin 1) (Fin 1) ℝ) u = 0 := by
      ext i; simp [matMulVec_apply]
    rw [hdt, hgx]
    simp only [H, f, g, μ, ν, id_eq, matMulVec_neg_left, matMulVec_one, hzeroM, zero_add, add_zero,
      inner_zero_right, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one, PiLp.neg_apply, PiLp.zero_apply, mul_one]
  refine ⟨⟨mem_inputBox_iff.mpr fun j ↦ by simp, ?_⟩, hlit_iff, ?_, ?_⟩
  · change 0 < qpInputConstraintLiteral uMax ⟨(0 : Fin 1).1, by omega⟩ 0
    rw [qpInputConstraintLiteral_lower]; simp [uMax]
  · refine ⟨WithLp.toLp 2 fun _ ↦ (-1 : ℝ), mem_ccbfControlSet_iff.mpr ⟨?_, ?_⟩⟩
    · refine mem_inputBox_iff.mpr fun j ↦ ?_; fin_cases j; simp
    · rw [hderiv_val]; norm_num
  · rintro ⟨u, hu_lit, hu_ge⟩; rw [hderiv_val, (hlit_iff u).mp hu_lit] at hu_ge; linarith

end CCBFQP

/-! ## 5. Theorem 3 (Repaired): Safe Control via C-CBF-QP -/

section SafeControl

/-- Safe control via C-CBF-QP: combining `safe_adaptation`, `existsUnique_ccbfQP_opt`, the
extended class-`𝒦` comparison lemma, and `ccbfSafeSet_subset_completeConstraintSet`, the C-CBF-QP
admits a unique solution for all `t ≥ 0` and renders both the consolidated safe set and the
complete constraint set forward invariant. -/
theorem safe_control {n m c : ℕ}
    {J : ℝ → EuclideanSpace ℝ (Fin c) → EuclideanSpace ℝ (Fin n) → ℝ}
    {φ : ℝ → ℝ → ℝ} {h : Fin c → ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {α : ℝ → ℝ} {uMax : Fin m → ℝ} {wMin wMax : ℝ}
    {μf : ℝ → EuclideanSpace ℝ (Fin c)} {νf : ℝ → Matrix (Fin c) (Fin m) ℝ}
    {ημ ην s a b_gain : ℝ} {P : Matrix (Fin c) (Fin c) ℝ}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {xTraj : ℝ → EuclideanSpace ℝ (Fin n)} {wTraj : ℝ → EuclideanSpace ℝ (Fin c)}
    {uTraj : ℝ → EuclideanSpace ℝ (Fin m)}
    (hs : 0 < s) (ha : 0 < a) (hb : 0 < b_gain) (hP : IsMatrixLowerBound P b_gain)
    (huMax : ∀ k : Fin m, 0 ≤ uMax k) (hwMin : 0 < wMin)
    (hα : ODE.IsExtendedClassK α) (hφ_ll : IsClassLL φ)
    (hφ_neg : ∀ r < (0 : ℝ), ∀ s > (0 : ℝ), 1 < φ r s)
    (hJ_cont : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin c) ↦ J p.1 p.2 (xTraj p.1))
      (Ici 0 ×ˢ univ))
    (hb_cont : ∀ j : Fin (2 * c + 1), ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin c) ↦
        weightConstraint φ h f g α uMax wMin wMax μf νf ημ ην j p.1 p.2 (xTraj p.1))
      (Ici 0 ×ˢ univ))
    (h_nonempty : ∀ t ≥ (0 : ℝ),
      (weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t).Nonempty)
    (h_sc : ∀ t ≥ (0 : ℝ),
      StrongConvexOn (weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t) a
        (fun w ↦ weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s t w (xTraj t)))
    (h_grad : ∀ t ≥ (0 : ℝ),
      ∀ w ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t,
        HasGradientAt
          (fun v ↦ weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s t v (xTraj t))
          (gradOf (fun τ v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) t w) w)
    (h_hess : ∀ t ≥ (0 : ℝ),
      ∀ w ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t,
        IsMatrixLowerBound (hessOf (fun τ v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) t w) a)
    (hw_cont : ContinuousOn wTraj (Ici 0))
    (hw0 : wTraj 0 ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj 0)
    (h_chain : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        HasDerivAt (fun τ ↦ gradOf (fun σ v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ)) τ (wTraj τ))
          (matMulVec (hessOf (fun σ v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ)) t (wTraj t))
            (deriv wTraj t) + mixedGradT (fun σ v ↦
              weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s σ v (xTraj σ))
              t (wTraj t)) t)
    (h_mixed : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        HasDerivAt (fun τ ↦ gradient (fun v ↦
          weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj τ)) (wTraj t))
          (deriv (fun τ ↦ gradient (fun v ↦
            weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s τ v (xTraj t)) (wTraj t)) t +
            matMulVec (mixedGradX
              (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) t (wTraj t) (xTraj t))
              (f (xTraj t) + matMulVec (g (xTraj t)) (uTraj t))) t)
    (h_ode : ∀ t ≥ (0 : ℝ),
      wTraj t ∈ weightStrictFeasibleSet φ h f g α uMax wMin wMax μf νf ημ ην xTraj t →
        deriv wTraj t = adaptationLaw
          (adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P)
          (adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g)
          t (wTraj t) (xTraj t) (uTraj t))
    (hφ_h : ∀ t ≥ (0 : ℝ), ∀ i : Fin c,
      DifferentiableAt ℝ (fun r ↦ φ r ((wTraj t).ofLp i)) (h i t (xTraj t)))
    (hφ_w : ∀ t ≥ (0 : ℝ), ∀ i : Fin c,
      DifferentiableAt ℝ (fun r ↦ φ (h i t (xTraj t)) r) ((wTraj t).ofLp i))
    (hh_x : ∀ t ≥ (0 : ℝ), ∀ i : Fin c, DifferentiableAt ℝ (h i t) (xTraj t))
    (hFilter : SatisfiesFilterError (consolidatedCBF φ h) g (inputBox uMax) xTraj wTraj
      (fun t ↦ adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P
        t (wTraj t) (xTraj t)) μf
      (fun t ↦ adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g
        t (wTraj t) (xTraj t)) νf ημ ην)
    (hx0 : xTraj 0 ∈ ccbfSafeSet (consolidatedCBF φ h) 0 (wTraj 0))
    (hH_cont : ContinuousOn (fun t ↦ consolidatedCBF φ h t (wTraj t) (xTraj t)) (Ici 0))
    (hH_deriv : ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun τ ↦ consolidatedCBF φ h τ (wTraj τ) (xTraj τ))
        (ccbfDeriv (consolidatedCBF φ h) f g t (wTraj t)
          (adaptationLaw
            (adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P)
            (adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g)
            t (wTraj t) (xTraj t) (uTraj t))
          (xTraj t) (uTraj t)) t)
    (hQP : ∀ t ≥ (0 : ℝ), IsCCBFQPOpt
      (ccbfControlSet (consolidatedCBF φ h) f g
        (adaptationMu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) f P)
        (adaptationNu (weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s) g)
        (inputBox uMax) α t (wTraj t) (xTraj t))
      (u₀ t (xTraj t)) (uTraj t)) :
    let H := consolidatedCBF φ h
    let Φ := weightBarrierObj J φ h f g α uMax wMin wMax μf νf ημ ην s
    let μ := adaptationMu Φ f P
    let ν := adaptationNu Φ g
    (∀ t ≥ (0 : ℝ), ∃! uStar,
      IsCCBFQPOpt (ccbfControlSet H f g μ ν (inputBox uMax) α t (wTraj t) (xTraj t))
        (u₀ t (xTraj t)) uStar) ∧
    (∀ t ≥ (0 : ℝ), xTraj t ∈ ccbfSafeSet H t (wTraj t)) ∧
    (∀ t ≥ (0 : ℝ), xTraj t ∈ completeConstraintSet h t) := by
  dsimp only
  have hadapt := safe_adaptation hs ha hb hP huMax hJ_cont hb_cont h_nonempty h_sc h_grad h_hess
    hw_cont hw0 h_chain h_mixed h_ode hφ_h hφ_w hh_x hFilter
  have hsafe : ∀ t ≥ (0 : ℝ), xTraj t ∈ ccbfSafeSet (consolidatedCBF φ h) t (wTraj t) :=
    fun t ht ↦ mem_ccbfSafeSet_iff.mpr <|
      nonneg_of_hasDerivWithinAt_ge_neg_extendedClassK hα ht
        (hH_cont.mono Icc_subset_Ici_self)
        (fun τ hτ ↦ (hH_deriv τ hτ.1).hasDerivWithinAt)
        (fun τ hτ ↦ by
          have hmem := (isCCBFQPOpt_iff.mp (hQP τ hτ.1)).1
          linarith [(mem_ccbfControlSet_iff.mp hmem).2])
        (mem_ccbfSafeSet_iff.mp hx0)
  refine ⟨fun t ht ↦ existsUnique_ccbfQP_opt (hadapt t ht).2.2.2 (u₀ t (xTraj t)),
    hsafe, fun t ht ↦ ?_⟩
  exact ccbfSafeSet_subset_completeConstraintSet hφ_ll hφ_neg
    (fun i ↦ hwMin.trans ((hadapt t ht).2.1 i).1) (hsafe t ht)

end SafeControl

end Papers.arxiv_2304_01815

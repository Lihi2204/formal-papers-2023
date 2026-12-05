module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaofan Pan, Manuel Pinto, Yonghui Xia,
   "Exponential trichotomy and global linearization of non-autonomous differential equations",
   arXiv:2303.00151 (v1), https://arxiv.org/abs/2303.00151. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00151.Linearization

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Global Linearization under Integrable Bounds (Theorem 3.4)

This module formalizes the contraction-based proof of Theorem 3.4 and Example 5.2 of Pan, Pinto,
and Xia for non-autonomous differential equations `x'(t) = A(t) x(t) + f(t, x(t))` on Banach
spaces under $L^1$-integrable growth and Lipschitz bounds `φ, ψ ∈ L^1(ℝ)` and the corrected
smallness condition `(β + 2 κ₁ + 2 κ₂) c₂ < 1`.

## Main declarations

* `Papers.arxiv_2303_00151.decompOp`,
  `Papers.arxiv_2303_00151.decompOp_apply`,
  `Papers.arxiv_2303_00151.contractingWith_decompOp`,
  `Papers.arxiv_2303_00151.decompFixedPoint`,
  `Papers.arxiv_2303_00151.decompFixedPoint_eq_fixedPoint`,
  `Papers.arxiv_2303_00151.decompFixedPoint_apply`,
  `Papers.arxiv_2303_00151.norm_decompFixedPoint_le`,
  `Papers.arxiv_2303_00151.decompConjH`,
  `Papers.arxiv_2303_00151.decompConjL`,
  `Papers.arxiv_2303_00151.isEquivalentFunctionPair_decompConj`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_decompGreen_integrable`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_isExpTrichotomyWith_integrable`:
  contraction-based linearization under `(β + 2 κ₁ + 2 κ₂) c₂ < 1` (Theorem 3.4).
* `Papers.arxiv_2303_00151.areTopologicallyConjugated_negTanh_inv_one_add_sq_sin`:
  scalar linearization Example 5.2 for `x' = -tanh(t) x + (ε / (1 + t²)) sin(x)`.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Theorem 3.4: `decompOp`, `decompFixedPoint`,
  `decompConjH`, `decompConjL`, `isEquivalentFunctionPair_decompConj`,
  `areTopologicallyConjugated_of_decompGreen_integrable`,
  `areTopologicallyConjugated_of_isExpTrichotomyWith_integrable`.
* Example 5.2:
  `areTopologicallyConjugated_negTanh_inv_one_add_sq_sin`.

## Formalization Notes

In the proof of Theorem 3.4 (`\label{thm2.8}`, `arXiv:2303.00151v1`), the printed display
`\label{for3.14}` writes `(β + 2 κ₁ + κ₂) c₁` and `(β + 2 κ₁ + κ₂) c₂` instead of
`(β + 2 κ₁ + 2 κ₂) c₁` and `(β + 2 κ₁ + 2 κ₂) c₂`, and the contraction proof uses the smallness
condition `(β + 2 κ₁ + 2 κ₂) c₂ < 1` omitted from the printed statement. Both are corrected here.
-/

public section

open Filter Function MeasureTheory Set BoundedContinuousFunction
open scoped Topology Interval NNReal

namespace Papers.arxiv_2303_00151

/-! ### 1. Contraction-Based Linearization under Integrable Bounds (Theorem 3.4) -/

section IntegrableContraction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma continuous_decompOp_fun {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ : ℝ → ℝ} (hφ : Integrable φ volume) (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (w : (ℝ × X) →ᵇ X) :
    Continuous (fun p : ℝ × X ↦ ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
      (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2)))) := by
  have hflow : Continuous (fun q : ℝ × (ℝ × X) ↦ linearFlow A q.1 q.2.1 q.2.2) :=
    (continuous_linearFlow hA).comp
      (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_snd.comp continuous_snd)))
  have harg : Continuous (fun q : ℝ × (ℝ × X) ↦
      linearFlow A q.1 q.2.1 q.2.2 + w (q.1, linearFlow A q.1 q.2.1 q.2.2)) :=
    hflow.add (w.continuous.comp (continuous_fst.prodMk hflow))
  have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
      f q.1 (linearFlow A q.1 q.2.1 q.2.2 + w (q.1, linearFlow A q.1 q.2.1 q.2.2))) :=
    hf.comp (continuous_fst.prodMk harg)
  have heq : (fun p : ℝ × X ↦ ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
        (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2)))) =
      fun p : ℝ × X ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s
        (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2))) :=
    funext fun ⟨t, η⟩ ↦
      integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t
  rw [heq]
  exact continuous_integral_trichotomyGreen_of_integrable_bound hA hT
    (fun t η ↦ (hF.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
      (continuous_const (y := (t, η))))).aestronglyMeasurable)
    (fun s t₀ η₀ ↦ (hF.comp ((continuous_const (y := s)).prodMk continuous_id)).continuousAt)
    hφ (fun s t η ↦ hf_bdd s _)

/-- Decomposed Green integral operator
`w ↦ ((t, η) ↦ ∫ s, G̃(t, s) f(s, y(s, t, η) + w(s, y(s, t, η))))` on `(ℝ × X) →ᵇ X`
in Theorem 3.4. -/
noncomputable def decompOp {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ : ℝ → ℝ} (hφ : Integrable φ volume) (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hφ_int : ∫ t : ℝ, φ t < c₁)
    (w : (ℝ × X) →ᵇ X) : (ℝ × X) →ᵇ X :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : ℝ × X ↦ ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
      (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2))))
    (continuous_decompOp_fun hA hT hP_eq hQ_eq hsum_eq hf hφ hf_bdd w)
    ((β + 2 * κ₁ + 2 * κ₂) * c₁)
    (fun ⟨t, η⟩ ↦ by
      have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
      have hK_nn : 0 ≤ β + 2 * κ₁ + 2 * κ₂ := by linarith
      have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t η) :=
        (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
          (continuous_const (y := (t, η))))
      have hg_cont : Continuous (fun s : ℝ ↦
          f s (linearFlow A s t η + w (s, linearFlow A s t η))) :=
        hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
          (continuous_id.prodMk hflow_s))))
      calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s
              (f s (linearFlow A s t η + w (s, linearFlow A s t η)))‖
        _ ≤ (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, φ s :=
            norm_integral_decompGreen_le_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
              hκ₁_nn hκ₂_nn hκ₁ hκ₂ hg_cont hφ (fun s ↦ hf_bdd s _) t
        _ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁ :=
            mul_le_mul_of_nonneg_left hφ_int.le hK_nn)

/-- Pointwise evaluation formula for `decompOp`. -/
@[simp]
theorem decompOp_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ : ℝ → ℝ} (hφ : Integrable φ volume) (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hφ_int : ∫ t : ℝ, φ t < c₁)
    (w : (ℝ × X) →ᵇ X) (p : ℝ × X) :
    decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w p =
      ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
        (f s (linearFlow A s p.1 p.2 + w (s, linearFlow A s p.1 p.2))) := by
  simp only [decompOp, BoundedContinuousFunction.coe_ofNormedAddCommGroup]

/-- Contraction property of `decompOp` on `(ℝ × X) →ᵇ X` when `(β + 2 κ₁ + 2 κ₂) c₂ < 1`. -/
theorem contractingWith_decompOp {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) :
    ContractingWith ⟨(β + 2 * κ₁ + 2 * κ₂) * c₂, by
      have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
      positivity⟩
      (decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int) := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hK_nn : 0 ≤ β + 2 * κ₁ + 2 * κ₂ := by linarith
  refine ⟨NNReal.coe_lt_coe.mp hsmall, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  by_cases hsub : Subsingleton X
  · have hw : w₁ = w₂ := BoundedContinuousFunction.ext fun p ↦ Subsingleton.elim _ _
    simp [hw]
  · rw [not_subsingleton_iff_nontrivial] at hsub
    obtain ⟨z₁, z₂, hne12⟩ := hsub.exists_pair_ne
    have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦
      nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf_lip s z₁ z₂))
        (norm_pos_iff.mpr (sub_ne_zero.mpr hne12))
    refine (BoundedContinuousFunction.dist_le
      (mul_nonneg (NNReal.coe_nonneg _) dist_nonneg)).mpr fun ⟨t, η⟩ ↦ ?_
    have hflow_s : Continuous (fun s : ℝ ↦ linearFlow A s t η) :=
      (continuous_linearFlow hA).comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (t, η))))
    have hg_cont : ∀ w : (ℝ × X) →ᵇ X, Continuous (fun s : ℝ ↦
        f s (linearFlow A s t η + w (s, linearFlow A s t η))) := fun w ↦
      hf.comp (continuous_id.prodMk (hflow_s.add (w.continuous.comp
        (continuous_id.prodMk hflow_s))))
    have hrew : ∀ w : (ℝ × X) →ᵇ X,
        decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w (t, η) =
          ∫ s : ℝ, trichotomyGreen U P Q t s
            (f s (linearFlow A s t η + w (s, linearFlow A s t η))) := fun w ↦ by
      simp only [decompOp_apply]
      exact integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t
    have hint₁ := integrable_trichotomyGreen_apply_of_integrable_bound hA hT (hg_cont w₁)
      ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
    have hint₂ := integrable_trichotomyGreen_apply_of_integrable_bound hA hT (hg_cont w₂)
      ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
    have hsub_eq :
        decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w₁ (t, η) -
          decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int w₂ (t, η) =
        ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s
          (f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
            f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))) := by
      rw [hrew w₁, hrew w₂, ← integral_sub hint₁ hint₂,
        integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
    rw [dist_eq_norm, hsub_eq]
    have hdiff_bdd : ∀ s : ℝ,
        ‖f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
          f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖ ≤ ψ s * dist w₁ w₂ := by
      intro s
      calc ‖f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
              f s (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖
        _ ≤ ψ s * ‖(linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
                (linearFlow A s t η + w₂ (s, linearFlow A s t η))‖ := hf_lip s _ _
        _ = ψ s * ‖w₁ (s, linearFlow A s t η) - w₂ (s, linearFlow A s t η)‖ := by
            rw [add_sub_add_left_eq_sub]
        _ ≤ ψ s * dist w₁ w₂ := by
            rw [← dist_eq_norm]
            exact mul_le_mul_of_nonneg_left
              (BoundedContinuousFunction.dist_coe_le_dist (s, linearFlow A s t η)) (hψ_nn s)
    calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s
            (f s (linearFlow A s t η + w₁ (s, linearFlow A s t η)) -
              f s (linearFlow A s t η + w₂ (s, linearFlow A s t η)))‖
      _ ≤ (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ψ s * dist w₁ w₂ :=
          norm_integral_decompGreen_le_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
            hκ₁_nn hκ₂_nn hκ₁ hκ₂ ((hg_cont w₁).sub (hg_cont w₂)) (hψ.mul_const _) hdiff_bdd t
      _ = ((β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ψ s) * dist w₁ w₂ := by
          rw [integral_mul_const, mul_assoc]
      _ ≤ ((β + 2 * κ₁ + 2 * κ₂) * c₂) * dist w₁ w₂ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_int.le hK_nn) dist_nonneg

/-- Unique fixed point `ϱ : (ℝ × X) →ᵇ X` of the decomposed Green integral contraction
`w ↦ ((t, η) ↦ ∫ s, G̃(t, s) f(s, y(s, t, η) + w(s, y(s, t, η))))` in Theorem 3.4. -/
noncomputable def decompFixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) : (ℝ × X) →ᵇ X :=
  ContractingWith.fixedPoint _
    (contractingWith_decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)

/-- Characterization of `decompFixedPoint` as `ContractingWith.fixedPoint` of `decompOp`. -/
theorem decompFixedPoint_eq_fixedPoint {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) :
    decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall =
      (contractingWith_decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall).fixedPoint
        (decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int) := by
  rfl

/-- Integral fixed-point identity satisfied by `decompFixedPoint`. -/
theorem decompFixedPoint_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) (t : ℝ) (η : X) :
    decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, η) =
      ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s
        (f s (linearFlow A s t η +
          decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
            hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (s, linearFlow A s t η))) := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)
  have happ := DFunLike.congr_fun hfix (t, η)
  simpa only [decompFixedPoint, decompOp_apply] using happ.symm

/-- Uniform bound `‖decompFixedPoint ... (t, η)‖ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁`. -/
theorem norm_decompFixedPoint_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1)
    (t : ℝ) (η : X) :
    ‖decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, η)‖ ≤
      (β + 2 * κ₁ + 2 * κ₂) * c₁ := by
  have hfix := ContractingWith.fixedPoint_isFixedPt
    (contractingWith_decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall)
  have happ := DFunLike.congr_fun hfix (t, η)
  rw [← show decompOp hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂ hf hφ hf_bdd hφ_int
      (decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall) (t, η) =
      decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, η) from happ]
  exact (BoundedContinuousFunction.norm_coe_le_norm _ (t, η)).trans
    (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by
      have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
      have hc₁_nn : 0 ≤ c₁ := hc₁.le
      positivity) _)

/-- Forward conjugacy map `ℋ₃(t, y) = y + ϱ(t, y)` in Theorem 3.4. -/
@[expose] noncomputable def decompConjH {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) (t : ℝ) (y : X) : X :=
  y + decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, y)

lemma decompConjH_def {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) (t : ℝ) (y : X) :
    decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y =
      y + decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, y) := rfl

@[simp]
lemma decompConjH_apply {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) (t : ℝ) (y : X) :
    decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall t y =
      y + decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall (t, y) := rfl

omit [CompleteSpace X] in
/-- Inverse conjugacy map `ℒ₃(t, x) = x - ∫ s, G̃(t, s) f(s, x(s, t, x))` in Theorem 3.4. -/
@[expose] noncomputable def decompConjL (U : ℝ → X ≃L[ℝ] X) (P₁ P₂₃ P₄ : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) : X :=
  x - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (nonlinearFlow A f s t x))

omit [CompleteSpace X] in
lemma decompConjL_def (U : ℝ → X ≃L[ℝ] X) (P₁ P₂₃ P₄ : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    decompConjL U P₁ P₂₃ P₄ A f t x =
      x - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (nonlinearFlow A f s t x)) := rfl

omit [CompleteSpace X] in
@[simp]
lemma decompConjL_apply (U : ℝ → X ≃L[ℝ] X) (P₁ P₂₃ P₄ : X →L[ℝ] X)
    (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    decompConjL U P₁ P₂₃ P₄ A f t x =
      x - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (nonlinearFlow A f s t x)) := rfl

/-- `(decompConjL, decompConjH)` is an equivalent function pair between `x' = A(t) x + f(t, x)`
and `y' = A(t) y` under Theorem 3.4. -/
theorem isEquivalentFunctionPair_decompConj {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) :
    IsEquivalentFunctionPair A f
      (decompConjL U P₁ P₂₃ P₄ A f)
      (decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall) := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hK_nn : 0 ≤ β + 2 * κ₁ + 2 * κ₂ := by linarith
  let ψ' : ℝ → ℝ := fun t ↦ max (ψ t) 0
  have hψ'_nn : ∀ t : ℝ, 0 ≤ ψ' t := fun t ↦ le_max_right (ψ t) 0
  have hlip' : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ' t * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦
    (hf_lip t x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left (ψ t) 0) (norm_nonneg _))
  have hψ'_loc : LocallyIntegrable ψ' volume :=
    (hψ.sup (integrable_zero ℝ ℝ volume)).locallyIntegrable
  have hnl_cont := continuous_nonlinearFlow hA hf hψ'_loc hψ'_nn hlip'
  let ϱ := decompFixedPoint hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
  let H := decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
    hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall
  let L := decompConjL U P₁ P₂₃ P₄ A f
  have hH_cont : ∀ t : ℝ, Continuous (H t) := fun t ↦
    continuous_id.add (ϱ.continuous.comp (continuous_const.prodMk continuous_id))
  have hL_cont : ∀ t : ℝ, Continuous (L t) := by
    intro t
    have hF : Continuous (fun q : ℝ × (ℝ × X) ↦
        f q.1 (nonlinearFlow A f q.1 q.2.1 q.2.2)) :=
      hf.comp (continuous_fst.prodMk (hnl_cont.comp
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
          (continuous_snd.comp continuous_snd)))))
    have hint_eq : (fun p : ℝ × X ↦ ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s
          (f s (nonlinearFlow A f s p.1 p.2))) =
        fun p : ℝ × X ↦ ∫ s : ℝ, trichotomyGreen U P Q p.1 s
          (f s (nonlinearFlow A f s p.1 p.2)) :=
      funext fun ⟨τ, x⟩ ↦
        integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ τ
    have hint_cont : Continuous (fun p : ℝ × X ↦
        ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ p.1 s (f s (nonlinearFlow A f s p.1 p.2))) := by
      rw [hint_eq]
      exact continuous_integral_trichotomyGreen_of_integrable_bound hA hT
        (fun τ x ↦ (hF.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (fun s τ₀ x₀ ↦ by
          have hs : Continuous (fun q : ℝ × X ↦ f s (nonlinearFlow A f s q.1 q.2)) :=
            hF.comp ((continuous_const (y := s)).prodMk continuous_id)
          exact hs.continuousAt)
        hφ (fun s τ x ↦ hf_bdd s _)
    exact continuous_id.sub (hint_cont.comp (continuous_const.prodMk continuous_id))
  have hH_bdd : ∀ t : ℝ, ∀ x : X, ‖H t x - x‖ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁ := fun t x ↦ by
    simpa only [H, decompConjH_apply, add_sub_cancel_left] using
      norm_decompFixedPoint_le hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
        hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₁ hc₂ hsmall t x
  have hL_bdd : ∀ t : ℝ, ∀ y : X, ‖L t y - y‖ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁ := by
    intro t y
    have hnl_s : Continuous (fun s : ℝ ↦ nonlinearFlow A f s t y) :=
      hnl_cont.comp ((continuous_id : Continuous (id : ℝ → ℝ)).prodMk
        (continuous_const (y := (t, y))))
    have hg_cont : Continuous (fun s : ℝ ↦ f s (nonlinearFlow A f s t y)) :=
      hf.comp (continuous_id.prodMk hnl_s)
    simp only [L, decompConjL_apply, sub_sub_cancel_left, norm_neg]
    calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (nonlinearFlow A f s t y))‖
      _ ≤ (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, φ s :=
          norm_integral_decompGreen_le_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
            hκ₁_nn hκ₂_nn hκ₁ hκ₂ hg_cont hφ (fun s ↦ hf_bdd s _) t
      _ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁ :=
          mul_le_mul_of_nonneg_left hφ_int.le hK_nn
  have hH_sol : ∀ y : ℝ → X, IsLinearSol A y → IsNonlinearSol A f (fun t ↦ H t (y t)) := by
    intro y hy
    have hH_int : ∀ t : ℝ, H t (y t) =
        y t + ∫ s : ℝ, trichotomyGreen U P Q t s (f s (H s (y s))) := by
      intro t
      dsimp only [H]
      rw [decompConjH_apply, decompFixedPoint_apply,
        integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      have hys : linearFlow A s t (y t) = y s := (eq_linearFlow_of_isLinearSol hA hy s t).symm
      rw [hys]; rfl
    let g : ℝ → X := fun s ↦ f s (H s (y s))
    have hg_cont : Continuous g := hf.comp (continuous_id.prodMk
      (hy.continuous.add (ϱ.continuous.comp (continuous_id.prodMk hy.continuous))))
    intro t
    have hd_int := hasDerivAt_integral_trichotomyGreen_of_integrable_bound hA hT hg_cont
      ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
    have hsub_eq : (fun τ ↦ ∫ s : ℝ, trichotomyGreen U P Q τ s (g s)) =
        fun τ ↦ H τ (y τ) - y τ := funext fun τ ↦ by
      rw [hH_int τ]; abel
    rw [hsub_eq] at hd_int
    have hd_sum : HasDerivAt (fun τ ↦ H τ (y τ))
        (A t (y t) + (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)) t :=
      ((hy t).add hd_int).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ (add_sub_cancel (y τ) (H τ (y τ))).symm)
    refine hd_sum.congr_deriv ?_
    calc A t (y t) + (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)
      _ = A t (y t) + (A t (H t (y t) - y t) + g t) := by rw [congrFun hsub_eq t]
      _ = A t (y t + (H t (y t) - y t)) + g t := by rw [(A t).map_add, add_assoc]
      _ = A t (H t (y t)) + f t (H t (y t)) := by rw [add_sub_cancel]
  have hL_sol : ∀ x : ℝ → X, IsNonlinearSol A f x → IsLinearSol A (fun t ↦ L t (x t)) := by
    intro x hx
    have hL_int : ∀ t : ℝ, L t (x t) = x t - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)) := by
      intro t
      dsimp only [L]
      rw [decompConjL_apply,
        integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
      congr 2
      funext s
      have hxs : nonlinearFlow A f s t (x t) = x s :=
        (eq_nonlinearFlow_of_isNonlinearSol hA hf hψ'_loc hψ'_nn hlip' hx s t).symm
      rw [hxs]
    let g : ℝ → X := fun s ↦ f s (x s)
    have hg_cont : Continuous g := hf.comp (continuous_id.prodMk hx.continuous)
    intro t
    have hd_int := hasDerivAt_integral_trichotomyGreen_of_integrable_bound hA hT hg_cont
      ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
    have hd_sub : HasDerivAt (fun τ ↦ L τ (x τ))
        ((A t (x t) + f t (x t)) - (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)) t :=
      ((hx t).sub hd_int).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ hL_int τ)
    refine hd_sub.congr_deriv ?_
    calc (A t (x t) + f t (x t)) - (A t (∫ s : ℝ, trichotomyGreen U P Q t s (g s)) + g t)
      _ = A t (x t - ∫ s : ℝ, trichotomyGreen U P Q t s (g s)) := by
          rw [(A t).map_sub]; dsimp only [g]; abel
      _ = A t (L t (x t)) := by rw [← hL_int t]
  have hLH : ∀ t : ℝ, ∀ y₀ : X, L t (H t y₀) = y₀ := by
    intro t₀ y₀
    let y : ℝ → X := fun t ↦ linearFlow A t t₀ y₀
    have hy : IsLinearSol A y := isLinearSol_linearFlow hA t₀ y₀
    let x : ℝ → X := fun t ↦ H t (y t)
    have hx : IsNonlinearSol A f x := hH_sol y hy
    have hxt₀ : x t₀ = H t₀ y₀ := by simp only [x, y, linearFlow_self hA t₀ y₀]
    have hL_xt₀ : L t₀ (x t₀) = x t₀ - ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t₀ s (f s (x s)) := by
      dsimp only [L]
      rw [decompConjL_apply]
      congr 2
      funext s
      rw [(eq_nonlinearFlow_of_isNonlinearSol hA hf hψ'_loc hψ'_nn hlip' hx s t₀).symm]
    have hH_yt₀ : x t₀ = y₀ + ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t₀ s (f s (x s)) := by
      rw [hxt₀]
      dsimp only [H]
      rw [decompConjH_apply, decompFixedPoint_apply]
      rfl
    rw [← hxt₀, hL_xt₀, hH_yt₀, add_sub_cancel_right]
  have hHL : ∀ t : ℝ, ∀ x₀ : X, H t (L t x₀) = x₀ := by
    intro t₀ x₀
    by_cases hsub : Subsingleton X
    · exact Subsingleton.elim _ _
    · rw [not_subsingleton_iff_nontrivial] at hsub
      obtain ⟨z₁, z₂, hne12⟩ := hsub.exists_pair_ne
      have hψ_nn : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦
        nonneg_of_mul_nonneg_left
          ((norm_nonneg _).trans (hf_lip s z₁ z₂))
          (norm_pos_iff.mpr (sub_ne_zero.mpr hne12))
      let x : ℝ → X := fun t ↦ nonlinearFlow A f t t₀ x₀
      have hx : IsNonlinearSol A f x :=
        isNonlinearSol_nonlinearFlow hA hf hψ'_loc hψ'_nn hlip' t₀ x₀
      let w : ℝ → X := fun t ↦ L t (x t)
      have hw : IsLinearSol A w := hL_sol x hx
      let g : ℝ → X := fun t ↦ H t (w t)
      have hg : IsNonlinearSol A f g := hH_sol w hw
      have hw_int : ∀ t : ℝ, w t = x t - ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)) := by
        intro t
        dsimp only [w, L]
        rw [decompConjL_apply,
          integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
        congr 2
        funext s
        rw [(eq_nonlinearFlow_of_isNonlinearSol hA hf hψ'_loc hψ'_nn hlip' hx s t).symm]
      have hg_int : ∀ t : ℝ, g t = w t + ∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s)) := by
        intro t
        dsimp only [g, H]
        rw [decompConjH_apply, decompFixedPoint_apply,
          integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        have hws : linearFlow A s t (w t) = w s := (eq_linearFlow_of_isLinearSol hA hw s t).symm
        rw [hws]; rfl
      have hgx_bdd : ∀ t : ℝ, ‖g t - x t‖ ≤ 2 * ((β + 2 * κ₁ + 2 * κ₂) * c₁) := fun t ↦ by
        calc ‖g t - x t‖ = ‖(g t - w t) + (w t - x t)‖ := by abel_nf
          _ ≤ ‖g t - w t‖ + ‖w t - x t‖ := norm_add_le _ _
          _ ≤ (β + 2 * κ₁ + 2 * κ₂) * c₁ + (β + 2 * κ₁ + 2 * κ₂) * c₁ :=
              add_le_add (hH_bdd t (w t)) (hL_bdd t (x t))
          _ = 2 * ((β + 2 * κ₁ + 2 * κ₂) * c₁) := by ring
      have heq : ∀ t : ℝ, g t = x t := by
        refine eq_of_csSup_norm_sub_le hgx_bdd hsmall fun t ↦ ?_
        let M : ℝ := sSup (Set.range fun s : ℝ ↦ ‖g s - x s‖)
        have hbdd : BddAbove (Set.range fun s : ℝ ↦ ‖g s - x s‖) :=
          ⟨2 * ((β + 2 * κ₁ + 2 * κ₂) * c₁), by rintro _ ⟨s, rfl⟩; exact hgx_bdd s⟩
        have hint_g := integrable_trichotomyGreen_apply_of_integrable_bound hA hT
          (hf.comp (continuous_id.prodMk hg.continuous)) ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
        have hint_x := integrable_trichotomyGreen_apply_of_integrable_bound hA hT
          (hf.comp (continuous_id.prodMk hx.continuous)) ⟨φ, hφ, fun s ↦ hf_bdd s _⟩ t
        change Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (f s (g s))) volume at hint_g
        change Integrable (fun s : ℝ ↦ trichotomyGreen U P Q t s (f s (x s))) volume at hint_x
        have hsub_t : g t - x t =
            ∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (g s) - f s (x s)) := by
          rw [hg_int t, hw_int t]
          trans ((∫ s : ℝ, trichotomyGreen U P Q t s (f s (g s))) -
            ∫ s : ℝ, trichotomyGreen U P Q t s (f s (x s)))
          · abel
          · rw [← integral_sub hint_g hint_x,
              integral_decompGreen_eq_trichotomyGreen_of_split hT hP_eq hQ_eq hsum_eq _ t]
            refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
            exact ((trichotomyGreen U P Q t s).map_sub _ _).symm
        rw [hsub_t]
        calc ‖∫ s : ℝ, decompGreen U P₁ P₂₃ P₄ t s (f s (g s) - f s (x s))‖
          _ ≤ (β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ψ s * M :=
              norm_integral_decompGreen_le_of_integrable_bound hA hT hP_eq hQ_eq hsum_eq
                hκ₁_nn hκ₂_nn hκ₁ hκ₂
                ((hf.comp (continuous_id.prodMk hg.continuous)).sub
                  (hf.comp (continuous_id.prodMk hx.continuous)))
                (hψ.mul_const M)
                (fun s ↦ (hf_lip s (g s) (x s)).trans
                  (mul_le_mul_of_nonneg_left (le_csSup hbdd ⟨s, rfl⟩) (hψ_nn s))) t
          _ = ((β + 2 * κ₁ + 2 * κ₂) * ∫ s : ℝ, ψ s) * M := by
              rw [integral_mul_const, mul_assoc]
          _ ≤ ((β + 2 * κ₁ + 2 * κ₂) * c₂) * M :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hψ_int.le hK_nn)
                ((norm_nonneg (g 0 - x 0)).trans (le_csSup hbdd ⟨0, rfl⟩))
      have hgt₀ := heq t₀
      simpa only [g, w, x, nonlinearFlow_self A f t₀ x₀] using hgt₀
  exact ⟨fun t ↦ ⟨hL_cont t, hH_cont t, hHL t, hLH t⟩,
    ⟨(β + 2 * κ₁ + 2 * κ₂) * c₁, hL_bdd⟩, ⟨(β + 2 * κ₁ + 2 * κ₂) * c₁, hH_bdd⟩, hL_sol, hH_sol⟩

/-- Contraction-based Theorem 3.4: if `y' = A(t) y` admits
an exponential trichotomy `(U, P, Q, β, α)` with decomposed projections `P = P₁ + P₂₃`,
`Q = P₂₃ + P₄`, `P₁ + P₂₃ + P₄ = 1`, uniform bounds `‖U(t) P₁ U(s)⁻¹‖ ≤ κ₁` and
`‖U(t) P₄ U(s)⁻¹‖ ≤ κ₂`, and `f` satisfies `‖f(t, x)‖ ≤ φ(t)`,
`‖f(t, x₁) - f(t, x₂)‖ ≤ ψ(t) ‖x₁ - x₂‖` with `∫ φ < c₁`, `∫ ψ < c₂`, and
`(β + 2 κ₁ + 2 κ₂) c₂ < 1`, then `x' = A(t) x + f(t, x)` is topologically conjugated to
`y' = A(t) y`. -/
theorem areTopologicallyConjugated_of_decompGreen_integrable {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X}
    {β α κ₁ κ₂ c₁ c₂ : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁_nn : 0 ≤ κ₁) (hκ₂_nn : 0 ≤ κ₂)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsmall : (β + 2 * κ₁ + 2 * κ₂) * c₂ < 1) :
    AreTopologicallyConjugated A f :=
  ⟨decompConjL U P₁ P₂₃ P₄ A f,
    decompConjH hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₂ hsmall,
    isEquivalentFunctionPair_decompConj hA hT hP_eq hQ_eq hsum_eq hκ₁_nn hκ₂_nn hκ₁ hκ₂
      hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₁ hc₂ hsmall⟩

/-- Canonical specialization of contraction-based Theorem 3.4 with `P₁ = 1 - Q`,
`P₂₃ = P * Q`, `P₄ = 1 - P`, and `κ₁ = κ₂ = β` (`5 β c₂ < 1`). -/
theorem areTopologicallyConjugated_of_isExpTrichotomyWith_integrable {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q : X →L[ℝ] X} {β α c₁ c₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * (1 - Q) * ((U s).symm : X →L[ℝ] X)‖ ≤ β)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * (1 - P) * ((U s).symm : X →L[ℝ] X)‖ ≤ β)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (hφ_int : ∫ t : ℝ, φ t < c₁) (hψ_int : ∫ t : ℝ, ψ t < c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hsmall : 5 * β * c₂ < 1) :
    AreTopologicallyConjugated A f := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hsum : P + Q - P * Q = 1 := hT.2.2.2.2.2.2.1
  have hP_eq : (1 - Q) + P * Q = P := by rw [← hsum]; abel
  have hQ_eq : P * Q + (1 - P) = Q := by rw [← hsum]; abel
  have hsum_eq : (1 - Q) + P * Q + (1 - P) = 1 := by rw [← hsum]; abel
  exact areTopologicallyConjugated_of_decompGreen_integrable hA hT hP_eq hQ_eq hsum_eq
    hβ hβ hκ₁ hκ₂ hf hφ hψ hf_bdd hf_lip hφ_int hψ_int hc₁ hc₂ (by linarith)

end IntegrableContraction

/-! ### 2. Scalar Linearization Example (Example 5.2) -/

section Example52

/-- Example 5.2: for `0 ≤ ε < 1 / (4 π)`, the scalar
equation `x' = -tanh(t) x + (ε / (1 + t²)) sin(x)` is topologically conjugated to
`x' = -tanh(t) x` via the contraction Theorem 3.4. -/
theorem areTopologicallyConjugated_negTanh_inv_one_add_sq_sin {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε < 1 / (4 * Real.pi)) :
    AreTopologicallyConjugated negTanhGen (fun t x ↦ (ε / (1 + t ^ 2)) * Real.sin x) := by
  let φ : ℝ → ℝ := fun t ↦ ε * (1 + t ^ 2)⁻¹
  have hφ : Integrable φ volume := integrable_inv_one_add_sq.const_mul ε
  have hint_φ : ∫ t : ℝ, φ t < 1 / 3 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have heps_pi : ε * Real.pi < 1 / 4 := by
      calc ε * Real.pi < (1 / (4 * Real.pi)) * Real.pi :=
            mul_lt_mul_of_pos_right hε hpi
        _ = 1 / 4 := by field_simp [hpi.ne']
    rw [integral_const_mul, integral_univ_inv_one_add_sq]
    linarith
  have hbdd : ∀ t x : ℝ, ‖(ε / (1 + t ^ 2)) * Real.sin x‖ ≤ φ t := by
    intro t x
    have hden : 0 < 1 + t ^ 2 := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hε₀, abs_of_pos hden, div_eq_mul_inv]
    exact (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one x) (by positivity)).trans_eq (mul_one _)
  have hlip : ∀ t x₁ x₂ : ℝ,
      ‖(ε / (1 + t ^ 2)) * Real.sin x₁ - (ε / (1 + t ^ 2)) * Real.sin x₂‖ ≤ φ t * ‖x₁ - x₂‖ := by
    intro t x₁ x₂
    have hden : 0 < 1 + t ^ 2 := by positivity
    have hsub : (ε / (1 + t ^ 2)) * Real.sin x₁ - (ε / (1 + t ^ 2)) * Real.sin x₂ =
        (ε / (1 + t ^ 2)) * (Real.sin x₁ - Real.sin x₂) := by ring
    rw [Real.norm_eq_abs, hsub, abs_mul, abs_div, abs_of_nonneg hε₀, abs_of_pos hden,
      div_eq_mul_inv, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le x₁ x₂) (by positivity)
  have hf_cont : Continuous (Function.uncurry fun t x : ℝ ↦ (ε / (1 + t ^ 2)) * Real.sin x) :=
    ((continuous_const (y := ε)).div ((continuous_const (y := (1 : ℝ))).add (continuous_fst.pow 2))
      (fun p : ℝ × ℝ ↦ by change (1 : ℝ) + p.1 ^ 2 ≠ 0; positivity)).mul
      (Real.continuous_sin.comp continuous_snd)
  refine areTopologicallyConjugated_of_decompGreen_integrable continuous_negTanhGen
    isExpTrichotomyWith_negTanh (zero_add 1) (add_zero 1) (by simp)
    le_rfl le_rfl (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf_cont
    hφ hφ hbdd hlip hint_φ hint_φ (by norm_num) (by norm_num) (by norm_num)

end Example52

end Papers.arxiv_2303_00151

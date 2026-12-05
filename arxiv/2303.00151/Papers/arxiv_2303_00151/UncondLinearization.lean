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
# Unconditional Linearization under Integrable Bounds (Theorem 3.4)

This module proves that the topological conjugacy conclusion `AreTopologicallyConjugated A f` of
Theorem 3.4 holds unconditionally under all printed hypotheses without any
smallness restriction on `c₁` or `c₂`.

Specifically, the uniform whole-line bounds `‖U(t) P₁ U(s)⁻¹‖ ≤ κ₁` and
`‖U(t) P₄ U(s)⁻¹‖ ≤ κ₂` together with exponential trichotomy force `P₁ = 0`, `P₄ = 0`, `P = 1`,
and `Q = 1`, yielding an explicit global flow conjugacy `(uncondFlowConjL, uncondFlowConjH)`
via variation of constants on `[0, t]`.

## Main declarations

* `Papers.arxiv_2303_00151.isExpTrichotomyWith_eq_one_of_decomp_bounded`: uniform whole-line
  bounds on `U(t) P₁ U(s)⁻¹` and `U(t) P₄ U(s)⁻¹` force `P₁ = P₄ = 0` and `P = Q = 1`.
* `Papers.arxiv_2303_00151.uncondFlowConjL`,
  `Papers.arxiv_2303_00151.uncondFlowConjH`,
  `Papers.arxiv_2303_00151.isEquivalentFunctionPair_uncondFlowConj`,
  `Papers.arxiv_2303_00151.areTopologicallyConjugated_of_decompGreen_integrable_uncond`:
  unconditional proof of Theorem 3.4 without smallness hypotheses.
* `Papers.arxiv_2303_00151.areTopologicallyConjugated_negTanh_inv_one_add_sq_sin_uncond`:
  unconditional scalar Example 5.2 for all `ε ≥ 0`.

## Source correspondence

Corresponds to Chaofan Pan, Manuel Pinto, and Yonghui Xia, *Exponential trichotomy and global
linearization of non-autonomous differential equations*, `arXiv:2303.00151v1`:
* Theorem 3.4:
  `isExpTrichotomyWith_eq_one_of_decomp_bounded`, `uncondFlowConjL`, `uncondFlowConjH`,
  `isEquivalentFunctionPair_uncondFlowConj`,
  `areTopologicallyConjugated_of_decompGreen_integrable_uncond`.
* Example 5.2:
  `areTopologicallyConjugated_negTanh_inv_one_add_sq_sin_uncond`.

## Formalization Notes

While the contraction-map proof of Theorem 3.4 (`\label{thm2.8}`, `arXiv:2303.00151v1`) requires
the smallness hypothesis `(β + 2 κ₁ + 2 κ₂) c₂ < 1` omitted from the printed statement, the
printed hypotheses `‖U(t) P₁ U(s)⁻¹‖ ≤ κ₁` and `‖U(t) P₄ U(s)⁻¹‖ ≤ κ₂` over all `t, s ∈ ℝ`
already imply `P₁ = 0` and `P₄ = 0`, so `AreTopologicallyConjugated A f` holds unconditionally
without `hsmall`.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology Interval

namespace Papers.arxiv_2303_00151

/-! ### 1. Projection Collapse and Unconditional Theorem 3.4 -/

section UnconditionalIntegrableLinearization

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

omit [NormedSpace ℝ X] in
private lemma tendsto_const_mul_exp_neg_nat {α C : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ ↦ C * Real.exp ((-α) * (n : ℝ))) atTop (𝓝 0) := by
  have hlin : Tendsto (fun n : ℕ ↦ (-α) * (n : ℝ)) atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hα)).mpr tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp ((-α) * (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp hlin
  simpa only [mul_zero] using tendsto_const_nhds.mul hexp

/-- Uniform whole-line operator bounds `‖U(t) P₁ U(s)⁻¹‖ ≤ κ₁` and `‖U(t) P₄ U(s)⁻¹‖ ≤ κ₂`
together with exponential trichotomy force `P₁ = 0`, `P₄ = 0`, `P = 1`, and `Q = 1`. -/
theorem isExpTrichotomyWith_eq_one_of_decomp_bounded {A : ℝ → X →L[ℝ] X}
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂) :
    P₁ = 0 ∧ P₄ = 0 ∧ P = 1 ∧ Q = 1 := by
  rcases decomp_projections_eq hT hP_eq hQ_eq hsum_eq with ⟨hP₁, _, hP₄⟩
  have hα : 0 < α := hT.2.2.2.2.1
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hκ₁_nn : 0 ≤ κ₁ := (norm_nonneg _).trans (hκ₁ 0 0)
  have hκ₂_nn : 0 ≤ κ₂ := (norm_nonneg _).trans (hκ₂ 0 0)
  have hP₁_idem : P₁ * P₁ = P₁ := by
    have hQ : Q * Q = Q := hT.2.2.1
    calc P₁ * P₁ = (1 - Q) * (1 - Q) := by rw [hP₁]
      _ = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hQ]; abel
      _ = P₁ := hP₁.symm
  have hP₄_idem : P₄ * P₄ = P₄ := by
    have hP : P * P = P := hT.2.1
    calc P₄ * P₄ = (1 - P) * (1 - P) := by rw [hP₄]
      _ = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
      _ = P₄ := hP₄.symm
  have hUs : ∀ s : ℝ, ((U s).symm : X →L[ℝ] X) * (U s : X →L[ℝ] X) = 1 := fun s ↦ by
    ext x; simp
  have hconj_zero : ∀ R : X →L[ℝ] X,
      (U 0 : X →L[ℝ] X) * R * ((U 0).symm : X →L[ℝ] X) = 0 → R = 0 := by
    intro R hR
    ext x
    have h1 := congrArg (fun T : X →L[ℝ] X ↦ (U 0).symm (T (U 0 x))) hR
    simpa [ContinuousLinearMap.mul_def] using h1
  have h0_P₁ : (U 0 : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_nat (C := β * κ₁) hα) fun n ↦ ?_)
    let s : ℝ := -(n : ℝ)
    let M₁ : X →L[ℝ] X := (U 0 : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)
    let M₂ : X →L[ℝ] X := (U s : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X)
    have hsplit : (U 0 : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X) = M₁ * M₂ := by
      dsimp only [M₁, M₂]
      calc (U 0 : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X)
        _ = (U 0 : X →L[ℝ] X) * (P₁ * 1 * P₁) * ((U 0).symm : X →L[ℝ] X) := by
            rw [mul_one, hP₁_idem]
        _ = (U 0 : X →L[ℝ] X) * (P₁ * (((U s).symm : X →L[ℝ] X) * (U s : X →L[ℝ] X)) * P₁) *
              ((U 0).symm : X →L[ℝ] X) := by rw [hUs s]
        _ = _ := by noncomm_ring
    have hs_le : s ≤ 0 := by simp [s]
    have htri : ‖M₁‖ ≤ β * Real.exp (-α * (0 - s)) := by
      dsimp only [M₁]
      exact hP₁ ▸ hT.2.2.2.2.2.2.2.2.2.2 s 0 hs_le hs_le
    calc ‖(U 0 : X →L[ℝ] X) * P₁ * ((U 0).symm : X →L[ℝ] X)‖
      _ = ‖M₁ * M₂‖ := congrArg norm hsplit
      _ ≤ ‖M₁‖ * ‖M₂‖ := norm_mul_le M₁ M₂
      _ ≤ (β * Real.exp (-α * (0 - s))) * κ₁ :=
          mul_le_mul htri (hκ₁ s 0) (norm_nonneg _) (by positivity)
      _ = (β * κ₁) * Real.exp ((-α) * (n : ℝ)) := by simp [s, mul_comm, mul_left_comm, mul_assoc]
  have h0_P₄ : (U 0 : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X) = 0 := by
    refine norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_const_mul_exp_neg_nat (C := β * κ₂) hα) fun n ↦ ?_)
    let s : ℝ := (n : ℝ)
    let M₁ : X →L[ℝ] X := (U 0 : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)
    let M₂ : X →L[ℝ] X := (U s : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X)
    have hsplit : (U 0 : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X) = M₁ * M₂ := by
      dsimp only [M₁, M₂]
      calc (U 0 : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X)
        _ = (U 0 : X →L[ℝ] X) * (P₄ * 1 * P₄) * ((U 0).symm : X →L[ℝ] X) := by
            rw [mul_one, hP₄_idem]
        _ = (U 0 : X →L[ℝ] X) * (P₄ * (((U s).symm : X →L[ℝ] X) * (U s : X →L[ℝ] X)) * P₄) *
              ((U 0).symm : X →L[ℝ] X) := by rw [hUs s]
        _ = _ := by noncomm_ring
    have hs_ge : 0 ≤ s := by simp [s]
    have htri : ‖M₁‖ ≤ β * Real.exp (-α * (s - 0)) := by
      dsimp only [M₁]
      exact hP₄ ▸ hT.2.2.2.2.2.2.2.2.1 s 0 hs_ge hs_ge
    calc ‖(U 0 : X →L[ℝ] X) * P₄ * ((U 0).symm : X →L[ℝ] X)‖
      _ = ‖M₁ * M₂‖ := congrArg norm hsplit
      _ ≤ ‖M₁‖ * ‖M₂‖ := norm_mul_le M₁ M₂
      _ ≤ (β * Real.exp (-α * (s - 0))) * κ₂ :=
          mul_le_mul htri (hκ₂ s 0) (norm_nonneg _) (by positivity)
      _ = (β * κ₂) * Real.exp ((-α) * (n : ℝ)) := by simp [s, mul_comm, mul_left_comm, mul_assoc]
  have hP₁_zero : P₁ = 0 := hconj_zero P₁ h0_P₁
  have hP₄_zero : P₄ = 0 := hconj_zero P₄ h0_P₄
  have hP_one : P = 1 := by
    have : 1 - P = 0 := hP₄ ▸ hP₄_zero
    exact (sub_eq_zero.mp this).symm
  have hQ_one : Q = 1 := by
    have : 1 - Q = 0 := hP₁ ▸ hP₁_zero
    exact (sub_eq_zero.mp this).symm
  exact ⟨hP₁_zero, hP₄_zero, hP_one, hQ_one⟩

variable [CompleteSpace X]

private lemma norm_linearODEEvol_le_of_isExpTrichotomyWith_one {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {β α : ℝ}
    (hT : IsExpTrichotomyWith A U 1 1 β α) (t : ℝ) :
    ∀ s ∈ uIcc (0 : ℝ) t, ‖Dynamics.linearODEEvol A t s‖ ≤ β := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hα : 0 < α := hT.2.2.2.2.1
  intro s hs
  rw [← hT.1.mul_symm_eq_linearODEEvol hA t s]
  rcases le_total 0 t with ht | ht
  · rw [uIcc_of_le ht] at hs
    have hexp : Real.exp (-α * (t - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.2))
    have htri := hT.2.2.2.2.2.2.2.1 s t hs.1 hs.2
    rw [mul_one] at htri
    exact htri.trans ((mul_le_mul_of_nonneg_left hexp hβ).trans_eq (mul_one β))
  · rw [uIcc_of_ge ht] at hs
    have hexp : Real.exp (-α * (s - t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hs.1))
    have htri := hT.2.2.2.2.2.2.2.2.2.1 s t hs.1 hs.2
    rw [mul_one] at htri
    exact htri.trans ((mul_le_mul_of_nonneg_left hexp hβ).trans_eq (mul_one β))

private lemma sub_linearFlow_eq_intervalIntegral {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {z g : ℝ → X} (hg_cont : Continuous g)
    (hz : ∀ τ : ℝ, HasDerivAt z (A τ (z τ) + g τ) τ) (t : ℝ) :
    z t - linearFlow A t 0 (z 0) =
      ∫ τ in (0 : ℝ)..t, Dynamics.linearODEEvol A t τ (g τ) := by
  have h_snd : Continuous (fun τ ↦ Dynamics.linearODEEvol A t τ) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA t τ).continuousAt
  have hF_deriv : ∀ τ ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun σ ↦ Dynamics.linearODEEvol A t σ (z σ))
        (Dynamics.linearODEEvol A t τ (g τ)) τ := by
    intro τ _
    have hd := ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA t τ).clm_apply (hz τ)
    refine hd.congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, map_add]
    abel
  have hint_g : IntervalIntegrable (fun τ ↦ Dynamics.linearODEEvol A t τ (g τ)) volume 0 t :=
    (h_snd.clm_apply hg_cont).intervalIntegrable 0 t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hint_g,
    (Dynamics.isLinearODEEvol_linearODEEvol hA).diag t, ContinuousLinearMap.id_apply]
  rfl

private lemma norm_intervalIntegral_linearODEEvol_le {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {β α : ℝ} (hT : IsExpTrichotomyWith A U 1 1 β α)
    {g : ℝ → X} (hg_cont : Continuous g) {φ : ℝ → ℝ} (hφ : Integrable φ volume)
    (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ φ s) (t : ℝ) :
    ‖∫ τ in (0 : ℝ)..t, Dynamics.linearODEEvol A t τ (g τ)‖ ≤ β * ∫ s : ℝ, φ s := by
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hφ_nn : ∀ s : ℝ, 0 ≤ φ s := fun s ↦ (norm_nonneg (g s)).trans (hg_bdd s)
  have hbound : ∀ τ ∈ uIcc (0 : ℝ) t, ‖Dynamics.linearODEEvol A t τ (g τ)‖ ≤ β * φ τ := by
    intro τ hτ
    calc ‖Dynamics.linearODEEvol A t τ (g τ)‖
      _ ≤ ‖Dynamics.linearODEEvol A t τ‖ * ‖g τ‖ := (Dynamics.linearODEEvol A t τ).le_opNorm _
      _ ≤ β * φ τ := mul_le_mul (norm_linearODEEvol_le_of_isExpTrichotomyWith_one hA hT t τ hτ)
          (hg_bdd τ) (norm_nonneg _) hβ
  have h_snd : Continuous (fun τ ↦ Dynamics.linearODEEvol A t τ) :=
    continuous_iff_continuousAt.mpr fun τ ↦
      ((Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA t τ).continuousAt
  rcases le_total 0 t with ht | ht
  · have hint1 : IntervalIntegrable (fun τ ↦ ‖Dynamics.linearODEEvol A t τ (g τ)‖) volume 0 t :=
      (h_snd.clm_apply hg_cont).norm.intervalIntegrable 0 t
    have hint2 : IntervalIntegrable (fun τ ↦ β * φ τ) volume 0 t :=
      (hφ.const_mul β).intervalIntegrable
    calc ‖∫ τ in (0 : ℝ)..t, Dynamics.linearODEEvol A t τ (g τ)‖
      _ ≤ ∫ τ in (0 : ℝ)..t, ‖Dynamics.linearODEEvol A t τ (g τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ τ in (0 : ℝ)..t, β * φ τ :=
          intervalIntegral.integral_mono_on ht hint1 hint2 fun τ hτ ↦
            hbound τ (by rwa [uIcc_of_le ht])
      _ = ∫ τ in Ioc 0 t, β * φ τ := intervalIntegral.integral_of_le ht
      _ ≤ ∫ τ : ℝ, β * φ τ :=
          setIntegral_le_integral (hφ.const_mul β)
            (Eventually.of_forall fun τ ↦ mul_nonneg hβ (hφ_nn τ))
      _ = β * ∫ τ : ℝ, φ τ := integral_const_mul _ _
  · have hint1 : IntervalIntegrable (fun τ ↦ ‖Dynamics.linearODEEvol A t τ (g τ)‖) volume t 0 :=
      (h_snd.clm_apply hg_cont).norm.intervalIntegrable t 0
    have hint2 : IntervalIntegrable (fun τ ↦ β * φ τ) volume t 0 :=
      (hφ.const_mul β).intervalIntegrable
    rw [intervalIntegral.integral_symm t 0, norm_neg]
    calc ‖∫ τ in t..(0 : ℝ), Dynamics.linearODEEvol A t τ (g τ)‖
      _ ≤ ∫ τ in t..(0 : ℝ), ‖Dynamics.linearODEEvol A t τ (g τ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ τ in t..(0 : ℝ), β * φ τ :=
          intervalIntegral.integral_mono_on ht hint1 hint2 fun τ hτ ↦
            hbound τ (by rwa [uIcc_of_ge ht])
      _ = ∫ τ in Ioc t 0, β * φ τ := intervalIntegral.integral_of_le ht
      _ ≤ ∫ τ : ℝ, β * φ τ :=
          setIntegral_le_integral (hφ.const_mul β)
            (Eventually.of_forall fun τ ↦ mul_nonneg hβ (hφ_nn τ))
      _ = β * ∫ τ : ℝ, φ τ := integral_const_mul _ _

/-- Direct flow-based inverse conjugacy `L(t, x) = y(t, 0, x(0, t, x))` used when `P = Q = 1`
in the unconditional proof of Theorem 3.4. -/
@[expose] noncomputable def uncondFlowConjL (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (t : ℝ) (x : X) : X :=
  linearFlow A t 0 (nonlinearFlow A f 0 t x)

omit [CompleteSpace X] in
lemma uncondFlowConjL_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    uncondFlowConjL A f t x = linearFlow A t 0 (nonlinearFlow A f 0 t x) := rfl

omit [CompleteSpace X] in
@[simp]
lemma uncondFlowConjL_apply (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (x : X) :
    uncondFlowConjL A f t x = linearFlow A t 0 (nonlinearFlow A f 0 t x) := rfl

/-- Direct flow-based forward conjugacy `H(t, y) = x(t, 0, y(0, t, y))` used when `P = Q = 1`
in the unconditional proof of Theorem 3.4. -/
@[expose] noncomputable def uncondFlowConjH (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X)
    (t : ℝ) (y : X) : X :=
  nonlinearFlow A f t 0 (linearFlow A 0 t y)

omit [CompleteSpace X] in
lemma uncondFlowConjH_def (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (y : X) :
    uncondFlowConjH A f t y = nonlinearFlow A f t 0 (linearFlow A 0 t y) := rfl

omit [CompleteSpace X] in
@[simp]
lemma uncondFlowConjH_apply (A : ℝ → X →L[ℝ] X) (f : ℝ → X → X) (t : ℝ) (y : X) :
    uncondFlowConjH A f t y = nonlinearFlow A f t 0 (linearFlow A 0 t y) := rfl

/-- `(uncondFlowConjL A f, uncondFlowConjH A f)` is an equivalent function pair between
`x' = A(t) x + f(t, x)` and `y' = A(t) y` under Theorem 3.4 without any smallness condition on
`c₁` or `c₂`. -/
theorem isEquivalentFunctionPair_uncondFlowConj {A : ℝ → X →L[ℝ] X} (hA : Continuous A)
    {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X} {β α κ₁ κ₂ : ℝ}
    (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ_loc : LocallyIntegrable ψ volume)
    (hψ_nn : ∀ t : ℝ, 0 ≤ ψ t)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖) :
    IsEquivalentFunctionPair A f (uncondFlowConjL A f) (uncondFlowConjH A f) := by
  rcases isExpTrichotomyWith_eq_one_of_decomp_bounded hT hP_eq hQ_eq hsum_eq hκ₁ hκ₂ with
    ⟨_, _, rfl, rfl⟩
  have hβ : 0 ≤ β := by linarith [hT.2.2.2.1]
  have hlin_cont := continuous_linearFlow hA
  have hnl_cont := continuous_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip
  have hL_cont : ∀ t : ℝ, Continuous (uncondFlowConjL A f t) := fun t ↦
    (hlin_cont.comp ((continuous_const (y := t)).prodMk
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))).comp
      (hnl_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk
        ((continuous_const (y := t)).prodMk continuous_id)))
  have hH_cont : ∀ t : ℝ, Continuous (uncondFlowConjH A f t) := fun t ↦
    (hnl_cont.comp ((continuous_const (y := t)).prodMk
      ((continuous_const (y := (0 : ℝ))).prodMk continuous_id))).comp
      (hlin_cont.comp ((continuous_const (y := (0 : ℝ))).prodMk
        ((continuous_const (y := t)).prodMk continuous_id)))
  have hHL : ∀ t : ℝ, ∀ x : X, uncondFlowConjH A f t (uncondFlowConjL A f t x) = x := fun t x ↦ by
    simp [uncondFlowConjH_apply, uncondFlowConjL_apply, linearFlow_trans hA 0 t 0,
      linearFlow_self hA, nonlinearFlow_trans hA hf hψ_loc hψ_nn hf_lip t 0 t x,
      nonlinearFlow_self]
  have hLH : ∀ t : ℝ, ∀ y : X, uncondFlowConjL A f t (uncondFlowConjH A f t y) = y := fun t y ↦ by
    simp [uncondFlowConjH_apply, uncondFlowConjL_apply,
      nonlinearFlow_trans hA hf hψ_loc hψ_nn hf_lip 0 t 0, nonlinearFlow_self,
      linearFlow_trans hA t 0 t y, linearFlow_self hA]
  have hL_bdd : ∀ t : ℝ, ∀ x : X, ‖uncondFlowConjL A f t x - x‖ ≤ β * ∫ s : ℝ, φ s := by
    intro t x
    let z : ℝ → X := fun τ ↦ nonlinearFlow A f τ t x
    have hz : IsNonlinearSol A f z := isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip t x
    have hg_cont : Continuous (fun τ ↦ f τ (z τ)) := hf.comp (continuous_id.prodMk hz.continuous)
    have hsub := sub_linearFlow_eq_intervalIntegral hA hg_cont hz t
    have hz_eq : z t - linearFlow A t 0 (z 0) = x - uncondFlowConjL A f t x := by
      simp [z, nonlinearFlow_self, uncondFlowConjL_apply]
    rw [hz_eq] at hsub
    rw [norm_sub_rev, hsub]
    exact norm_intervalIntegral_linearODEEvol_le hA hT hg_cont hφ (fun s ↦ hf_bdd s _) t
  have hH_bdd : ∀ t : ℝ, ∀ y : X, ‖uncondFlowConjH A f t y - y‖ ≤ β * ∫ s : ℝ, φ s := by
    intro t y
    let w : ℝ → X := fun τ ↦ nonlinearFlow A f τ 0 (linearFlow A 0 t y)
    let u : ℝ → X := fun τ ↦ linearFlow A τ t y
    have hw : IsNonlinearSol A f w :=
      isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip 0 (linearFlow A 0 t y)
    have hu : IsLinearSol A u := isLinearSol_linearFlow hA t y
    have hdiff : ∀ τ : ℝ, HasDerivAt (fun σ ↦ w σ - u σ)
        (A τ (w τ - u τ) + f τ (w τ)) τ := fun τ ↦ by
      refine ((hw τ).sub (hu τ)).congr_deriv ?_
      rw [(A τ).map_sub]; abel
    have hg_cont : Continuous (fun τ ↦ f τ (w τ)) := hf.comp (continuous_id.prodMk hw.continuous)
    have hsub := sub_linearFlow_eq_intervalIntegral hA hg_cont hdiff t
    have h0_eq : w 0 - u 0 = 0 := by simp [w, u, nonlinearFlow_self]
    have ht_eq : w t - u t = uncondFlowConjH A f t y - y := by
      simp [w, u, uncondFlowConjH_apply, linearFlow_self hA]
    rw [h0_eq, linearFlow_def, map_zero, sub_zero, ht_eq] at hsub
    rw [hsub]
    exact norm_intervalIntegral_linearODEEvol_le hA hT hg_cont hφ (fun s ↦ hf_bdd s _) t
  have hL_sol : ∀ x : ℝ → X, IsNonlinearSol A f x →
      IsLinearSol A (fun t ↦ uncondFlowConjL A f t (x t)) := by
    intro x hx
    have hconst : (fun t : ℝ ↦ uncondFlowConjL A f t (x t)) =
        fun t ↦ linearFlow A t 0 (x 0) := funext fun t ↦ by
      rw [uncondFlowConjL_apply, (eq_nonlinearFlow_of_isNonlinearSol hA hf hψ_loc hψ_nn hf_lip
        hx 0 t).symm]
    rw [hconst]
    exact isLinearSol_linearFlow hA 0 (x 0)
  have hH_sol : ∀ y : ℝ → X, IsLinearSol A y →
      IsNonlinearSol A f (fun t ↦ uncondFlowConjH A f t (y t)) := by
    intro y hy
    have hconst : (fun t : ℝ ↦ uncondFlowConjH A f t (y t)) =
        fun t ↦ nonlinearFlow A f t 0 (y 0) := funext fun t ↦ by
      rw [uncondFlowConjH_apply, (eq_linearFlow_of_isLinearSol hA hy 0 t).symm]
    rw [hconst]
    exact isNonlinearSol_nonlinearFlow hA hf hψ_loc hψ_nn hf_lip 0 (y 0)
  exact ⟨fun t ↦ ⟨hL_cont t, hH_cont t, hHL t, hLH t⟩,
    ⟨β * ∫ s : ℝ, φ s, hL_bdd⟩, ⟨β * ∫ s : ℝ, φ s, hH_bdd⟩, hL_sol, hH_sol⟩

/-- Unconditional Theorem 3.4: the topological conjugacy conclusion
`AreTopologicallyConjugated A f` holds under all printed hypotheses of Theorem 3.4 without any
smallness restriction on `c₁` or `c₂`. -/
theorem areTopologicallyConjugated_of_decompGreen_integrable_uncond {A : ℝ → X →L[ℝ] X}
    (hA : Continuous A) {U : ℝ → X ≃L[ℝ] X} {P Q P₁ P₂₃ P₄ : X →L[ℝ] X}
    {β α κ₁ κ₂ c₁ c₂ : ℝ} (hT : IsExpTrichotomyWith A U P Q β α)
    (hP_eq : P₁ + P₂₃ = P) (hQ_eq : P₂₃ + P₄ = Q) (hsum_eq : P₁ + P₂₃ + P₄ = 1)
    (hκ₁ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₁ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₁)
    (hκ₂ : ∀ t s : ℝ, ‖(U t : X →L[ℝ] X) * P₄ * ((U s).symm : X →L[ℝ] X)‖ ≤ κ₂)
    {f : ℝ → X → X} (hf : Continuous (Function.uncurry f))
    {φ ψ : ℝ → ℝ} (hφ : Integrable φ volume) (hψ : Integrable ψ volume)
    (hf_bdd : ∀ t : ℝ, ∀ x : X, ‖f t x‖ ≤ φ t)
    (hf_lip : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ t * ‖x₁ - x₂‖)
    (_hφ_int : ∫ t : ℝ, φ t < c₁) (_hψ_int : ∫ t : ℝ, ψ t < c₂) :
    AreTopologicallyConjugated A f := by
  let ψ' : ℝ → ℝ := fun t ↦ max (ψ t) 0
  have hψ'_nn : ∀ t : ℝ, 0 ≤ ψ' t := fun t ↦ le_max_right (ψ t) 0
  have hlip' : ∀ t : ℝ, ∀ x₁ x₂ : X, ‖f t x₁ - f t x₂‖ ≤ ψ' t * ‖x₁ - x₂‖ := fun t x₁ x₂ ↦
    (hf_lip t x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_left (ψ t) 0) (norm_nonneg _))
  have hψ'_loc : LocallyIntegrable ψ' volume :=
    (hψ.sup (integrable_zero ℝ ℝ volume)).locallyIntegrable
  exact ⟨uncondFlowConjL A f, uncondFlowConjH A f,
    isEquivalentFunctionPair_uncondFlowConj hA hT hP_eq hQ_eq hsum_eq hκ₁ hκ₂
      hf hφ hψ'_loc hψ'_nn hf_bdd hlip'⟩

end UnconditionalIntegrableLinearization

/-! ### 2. Unconditional Scalar Example (Example 5.2) -/

section UnconditionalExample52

/-- Unconditional form of Example 5.2: topological conjugacy
between `x' = -tanh(t) x + (ε / (1 + t²)) sin(x)` and `x' = -tanh(t) x` holds for every `ε ≥ 0`
without smallness assumptions. -/
theorem areTopologicallyConjugated_negTanh_inv_one_add_sq_sin_uncond {ε : ℝ} (hε₀ : 0 ≤ ε) :
    AreTopologicallyConjugated negTanhGen (fun t x ↦ (ε / (1 + t ^ 2)) * Real.sin x) := by
  let φ : ℝ → ℝ := fun t ↦ ε * (1 + t ^ 2)⁻¹
  have hφ : Integrable φ volume := integrable_inv_one_add_sq.const_mul ε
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
  exact areTopologicallyConjugated_of_decompGreen_integrable_uncond (κ₁ := 0) (κ₂ := 0)
    continuous_negTanhGen isExpTrichotomyWith_negTanh (zero_add 1) (add_zero 1) (by simp)
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) hf_cont hφ hφ hbdd hlip
    (lt_add_one _) (lt_add_one _)

end UnconditionalExample52

end Papers.arxiv_2303_00151

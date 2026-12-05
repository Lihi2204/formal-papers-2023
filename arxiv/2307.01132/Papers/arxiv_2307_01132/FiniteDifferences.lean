module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Topology.MetricSpace.Basic

/-!
# Finite Difference Elimination and Quadratic Identification

This module develops the forward finite-difference calculus used in Step 1 of Lemma 2.5
(`lem13`) of G.M. Feldman's characterization theorem in `ℝⁿ` (`arXiv:2307.01132`):

1. **Forward difference operator**: defines `(Δ_h f)(y) = f(y + h) - f(y)` and proves
   additivity and commutativity.
2. **Three-step elimination on `Range(I + α.adjoint)`**: proves that if real-valued functions
   `P₁, P₂` satisfy the logarithmic Heyde equation
   `P₁(u + v) + P₂(u + α.adjoint v) - P₁(u - v) - P₂(u - α.adjoint v) = 0` near zero where
   `α` and `I - α.adjoint` are bijective, then `(Δ_h^3 Pⱼ)(y) = 0` for all sufficiently small
   `y, h ∈ Range(I + α.adjoint)`.
3. **Quadratic identification on `ℝ`**: proves that every continuous even solution `g : ℝ → ℝ`
   with `g 0 = 0` and `(Δ_h^3 g)(t) = 0` near zero agrees with `t ↦ c * t ^ 2` on a neighborhood
   of `0`.

## Main declarations

* `Papers.arxiv_2307_01132.finDiff`: forward finite difference operator
  `(Δ_h f)(y) = f(y + h) - f(y)`.
* `Papers.arxiv_2307_01132.finDiff_three_eq_zero_on_range_one_add_adjoint`: third-order
  vanishing of `Δ_h^3 Pⱼ` on `Range(I + α.adjoint)`.
* `Papers.arxiv_2307_01132.eq_const_mul_sq_of_finDiff_three_eq_zero`: quadratic form of
  continuous even solutions of `Δ_h^3 g(t) = 0` on `ℝ`.

## Source correspondence

Corresponds to `main.tex`:
* `main.tex:125-128`: forward finite difference operator `Δ_h`.
* `lem13`, Step 1 (`main.tex:225-275`): `finDiff_three_eq_zero_on_range_one_add_adjoint`,
  `eq_const_mul_sq_of_finDiff_three_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01132

open Filter
open scoped Topology

section FiniteDifferences

/-- Forward finite difference operator `(Δ_h f)(y) = f(y + h) - f(y)`. -/
def finDiff {E : Type*} [AddCommGroup E] (h : E) (f : E → ℝ) (y : E) : ℝ :=
  f (y + h) - f y

/-- Definitional unfolding of `finDiff`. -/
theorem finDiff_def {E : Type*} [AddCommGroup E] (h : E) (f : E → ℝ) :
    finDiff h f = fun y ↦ f (y + h) - f y :=
  rfl

/-- Pointwise evaluation of `finDiff`. -/
@[simp]
theorem finDiff_apply {E : Type*} [AddCommGroup E] (h : E) (f : E → ℝ) (y : E) :
    finDiff h f y = f (y + h) - f y :=
  rfl

/-- Additivity of `finDiff` in the function argument. -/
theorem finDiff_add {E : Type*} [AddCommGroup E] (h : E) (f g : E → ℝ) (y : E) :
    finDiff h (fun x ↦ f x + g x) y = finDiff h f y + finDiff h g y := by
  simp only [finDiff_apply]
  ring

/-- Compatibility of `finDiff` with subtraction in the function argument. -/
theorem finDiff_sub {E : Type*} [AddCommGroup E] (h : E) (f g : E → ℝ) (y : E) :
    finDiff h (fun x ↦ f x - g x) y = finDiff h f y - finDiff h g y := by
  simp only [finDiff_apply]
  ring

/-- Commutativity of two forward difference operators `finDiff h₁` and `finDiff h₂`. -/
theorem finDiff_comm {E : Type*} [AddCommGroup E] (h₁ h₂ : E) (f : E → ℝ) (y : E) :
    finDiff h₁ (finDiff h₂ f) y = finDiff h₂ (finDiff h₁ f) y := by
  simp only [finDiff_apply, add_right_comm]
  ring

/-- **Step 1 of Lemma 2.5 (`lem13`).** If real-valued functions `P₁, P₂` satisfy the logarithmic
Heyde equation `P₁(u + v) + P₂(u + α.adjoint v) - P₁(u - v) - P₂(u - α.adjoint v) = 0` on
`‖u‖ < δ`, `‖v‖ < δ`, where `α` and `I - α.adjoint` are bijective, then on
`H = Range(I + α.adjoint)` both `P₁` and `P₂` satisfy the third-order difference equation
`Δ_h^3 Pⱼ(y) = 0` for all sufficiently small `y, h ∈ H`. -/
theorem finDiff_three_eq_zero_on_range_one_add_adjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (α : E →ₗ[ℝ] E)
    (hα_bij : Function.Bijective α)
    (hsub_bij : Function.Bijective ((LinearMap.id : E →ₗ[ℝ] E) - LinearMap.adjoint α))
    {P₁ P₂ : E → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (heq : ∀ u v : E, ‖u‖ < δ → ‖v‖ < δ →
      P₁ (u + v) + P₂ (u + LinearMap.adjoint α v) -
        P₁ (u - v) - P₂ (u - LinearMap.adjoint α v) = 0) :
    ∃ η : ℝ, 0 < η ∧
      ∀ y ∈ LinearMap.range ((LinearMap.id : E →ₗ[ℝ] E) + LinearMap.adjoint α),
        ∀ h ∈ LinearMap.range ((LinearMap.id : E →ₗ[ℝ] E) + LinearMap.adjoint α),
          ‖y‖ < η → ‖h‖ < η →
            (finDiff h)^[3] P₁ y = 0 ∧ (finDiff h)^[3] P₂ y = 0 := by
  let T : E →ₗ[ℝ] E := (LinearMap.id : E →ₗ[ℝ] E) + LinearMap.adjoint α
  obtain ⟨Rinv, hRinv⟩ :=
    LinearMap.exists_rightInverse_of_surjective T.rangeRestrict
      (LinearMap.range_eq_top.mpr (LinearMap.surjective_rangeRestrict T))
  let C : ℝ := ‖Rinv.toContinuousLinearMap‖ + 1
  have hC_pos : 0 < C := by positivity
  have hC : ∀ y : LinearMap.range T, ∃ x : E, T x = y.1 ∧ ‖x‖ ≤ C * ‖y.1‖ := by
    intro y
    refine ⟨Rinv y, congrArg Subtype.val (LinearMap.congr_fun hRinv y), ?_⟩
    calc ‖Rinv y‖ = ‖Rinv.toContinuousLinearMap y‖ := rfl
      _ ≤ ‖Rinv.toContinuousLinearMap‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ y
      _ ≤ C * ‖y.1‖ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg y.1)
  have hadj_inj : Function.Injective (LinearMap.adjoint α) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    rw [Submodule.mem_bot]
    apply ext_inner_left ℝ
    intro y
    obtain ⟨z, rfl⟩ := hα_bij.2 y
    rw [← LinearMap.adjoint_inner_right, hx]
    simp
  let adjEquiv : E ≃ₗ[ℝ] E :=
    LinearEquiv.ofBijective (LinearMap.adjoint α)
      ⟨hadj_inj, LinearMap.injective_iff_surjective.mp hadj_inj⟩
  let subEquiv : E ≃ₗ[ℝ] E := LinearEquiv.ofBijective _ hsub_bij
  let M : ℝ :=
    ‖(LinearMap.adjoint α).toContinuousLinearMap‖ +
      ‖adjEquiv.symm.toLinearMap.toContinuousLinearMap‖ +
      ‖subEquiv.symm.toLinearMap.toContinuousLinearMap‖ + 1
  have hM_pos : 0 < M := by positivity
  let η : ℝ := min (δ / (8 * M * M)) (δ / (8 * C * M))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hM_le1 : ‖(LinearMap.adjoint α).toContinuousLinearMap‖ ≤ M := by
    dsimp [M]
    linarith [norm_nonneg adjEquiv.symm.toLinearMap.toContinuousLinearMap,
      norm_nonneg subEquiv.symm.toLinearMap.toContinuousLinearMap]
  have hM_le2 : ‖adjEquiv.symm.toLinearMap.toContinuousLinearMap‖ ≤ M := by
    dsimp [M]
    linarith [norm_nonneg (LinearMap.adjoint α).toContinuousLinearMap,
      norm_nonneg subEquiv.symm.toLinearMap.toContinuousLinearMap]
  have hM_le3 : ‖subEquiv.symm.toLinearMap.toContinuousLinearMap‖ ≤ M := by
    dsimp [M]
    linarith [norm_nonneg (LinearMap.adjoint α).toContinuousLinearMap,
      norm_nonneg adjEquiv.symm.toLinearMap.toContinuousLinearMap]
  have hadj_norm : ∀ x : E, ‖LinearMap.adjoint α x‖ ≤ M * ‖x‖ := fun x ↦
    (ContinuousLinearMap.le_opNorm (LinearMap.adjoint α).toContinuousLinearMap x).trans
      (mul_le_mul_of_nonneg_right hM_le1 (norm_nonneg x))
  have hadjSymm_norm : ∀ x : E, ‖adjEquiv.symm x‖ ≤ M * ‖x‖ := fun x ↦
    (ContinuousLinearMap.le_opNorm adjEquiv.symm.toLinearMap.toContinuousLinearMap x).trans
      (mul_le_mul_of_nonneg_right hM_le2 (norm_nonneg x))
  have hsubSymm_norm : ∀ x : E, ‖subEquiv.symm x‖ ≤ M * ‖x‖ := fun x ↦
    (ContinuousLinearMap.le_opNorm subEquiv.symm.toLinearMap.toContinuousLinearMap x).trans
      (mul_le_mul_of_nonneg_right hM_le3 (norm_nonneg x))
  have hM1 : (1 : ℝ) ≤ M := by
    dsimp [M]
    linarith [norm_nonneg (LinearMap.adjoint α).toContinuousLinearMap,
      norm_nonneg adjEquiv.symm.toLinearMap.toContinuousLinearMap,
      norm_nonneg subEquiv.symm.toLinearMap.toContinuousLinearMap]
  have hM_cancel : M * (δ / (8 * M)) = δ / 8 := by
    rw [← mul_div_assoc, mul_comm M δ, mul_div_mul_right _ _ hM_pos.ne']
  have hM_sq_cancel : M * (δ / (8 * M * M)) = δ / (8 * M) := by
    have hrew : 8 * M * M = (8 * M) * M := rfl
    rw [hrew, ← mul_div_assoc, mul_comm M δ, mul_div_mul_right _ _ hM_pos.ne']
  have hstep1 : ∀ (k₁ u v : E), ‖k₁‖ < δ / (8 * M) → ‖u‖ < δ / 2 → ‖v‖ < δ / 2 →
      finDiff (T k₁) P₁ (u + v) +
        finDiff ((2 : ℝ) • LinearMap.adjoint α k₁) P₂ (u + LinearMap.adjoint α v) -
        finDiff (LinearMap.adjoint α k₁ - k₁) P₁ (u - v) = 0 := by
    intro k₁ u v hk₁ hu hv
    have hk₁_small : ‖k₁‖ < δ / 8 := by
      calc ‖k₁‖ < δ / (8 * M) := hk₁
        _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    have hadj_k₁ : ‖LinearMap.adjoint α k₁‖ < δ / 8 := by
      calc ‖LinearMap.adjoint α k₁‖ ≤ M * ‖k₁‖ := hadj_norm k₁
        _ < M * (δ / (8 * M)) := mul_lt_mul_of_pos_left hk₁ hM_pos
        _ = δ / 8 := hM_cancel
    have hu1 : ‖u + LinearMap.adjoint α k₁‖ < δ := by
      calc ‖u + LinearMap.adjoint α k₁‖ ≤ ‖u‖ + ‖LinearMap.adjoint α k₁‖ := norm_add_le _ _
        _ < δ / 2 + δ / 8 := add_lt_add hu hadj_k₁
        _ < δ := by linarith
    have hv1 : ‖v + k₁‖ < δ := by
      calc ‖v + k₁‖ ≤ ‖v‖ + ‖k₁‖ := norm_add_le _ _
        _ < δ / 2 + δ / 8 := add_lt_add hv hk₁_small
        _ < δ := by linarith
    have hdiff := congrArg₂ (· - ·) (heq (u + LinearMap.adjoint α k₁) (v + k₁) hu1 hv1)
      (heq u v (by linarith) (by linarith))
    simp only [sub_self, finDiff_apply, T, LinearMap.add_apply, LinearMap.id_coe, id_eq] at hdiff ⊢
    have h1 : u + LinearMap.adjoint α k₁ + (v + k₁) = u + v + (k₁ + LinearMap.adjoint α k₁) := by
      abel
    have h2 :
        u + LinearMap.adjoint α k₁ + LinearMap.adjoint α (v + k₁) =
          u + LinearMap.adjoint α v + (2 : ℝ) • LinearMap.adjoint α k₁ := by
      simp only [map_add, two_smul]; abel
    have h3 : u + LinearMap.adjoint α k₁ - (v + k₁) = u - v + (LinearMap.adjoint α k₁ - k₁) := by
      abel
    have h4 :
        u + LinearMap.adjoint α k₁ - LinearMap.adjoint α (v + k₁) = u - LinearMap.adjoint α v := by
      simp only [map_add]; abel
    rw [h1, h2, h3, h4] at hdiff
    linarith
  have hstep2 : ∀ (k₁ k₂ u v : E), ‖k₁‖ < δ / (8 * M) → ‖k₂‖ < δ / (8 * M) →
      ‖u‖ < δ / 4 → ‖v‖ < δ / 4 →
      finDiff ((2 : ℝ) • k₂) (finDiff (T k₁) P₁) (u + v) +
        finDiff (T k₂) (finDiff ((2 : ℝ) • LinearMap.adjoint α k₁) P₂)
          (u + LinearMap.adjoint α v) = 0 := by
    intro k₁ k₂ u v hk₁ hk₂ hu hv
    have hk₂_small : ‖k₂‖ < δ / 8 := by
      calc ‖k₂‖ < δ / (8 * M) := hk₂
        _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    have hu1 : ‖u + k₂‖ < δ / 2 := by
      calc ‖u + k₂‖ ≤ ‖u‖ + ‖k₂‖ := norm_add_le _ _
        _ < δ / 4 + δ / 8 := add_lt_add hu hk₂_small
        _ < δ / 2 := by linarith
    have hv1 : ‖v + k₂‖ < δ / 2 := by
      calc ‖v + k₂‖ ≤ ‖v‖ + ‖k₂‖ := norm_add_le _ _
        _ < δ / 4 + δ / 8 := add_lt_add hv hk₂_small
        _ < δ / 2 := by linarith
    have hdiff := congrArg₂ (· - ·)
      (hstep1 k₁ (u + k₂) (v + k₂) hk₁ hu1 hv1)
      (hstep1 k₁ u v hk₁ (by linarith) (by linarith))
    simp only [sub_self, finDiff_apply, T, LinearMap.add_apply, LinearMap.id_coe, id_eq] at hdiff ⊢
    have h1 : u + k₂ + (v + k₂) = u + v + (2 : ℝ) • k₂ := by
      simp only [two_smul]; abel
    have h2 :
        u + k₂ + LinearMap.adjoint α (v + k₂) =
          u + LinearMap.adjoint α v + (k₂ + LinearMap.adjoint α k₂) := by
      simp only [map_add]; abel
    have h3 : u + k₂ - (v + k₂) = u - v := by abel
    rw [h1, h2, h3] at hdiff
    linarith
  have hstep3_P₁ : ∀ (k₁ k₂ k₃ u : E),
      ‖k₁‖ < δ / (8 * M) → ‖k₂‖ < δ / (8 * M) → ‖k₃‖ < δ / (8 * M) → ‖u‖ < δ / 8 →
      finDiff (((LinearMap.id : E →ₗ[ℝ] E) - LinearMap.adjoint α) k₃)
        (finDiff ((2 : ℝ) • k₂) (finDiff (T k₁) P₁)) u = 0 := by
    intro k₁ k₂ k₃ u hk₁ hk₂ hk₃ hu
    have hk₃_small : ‖k₃‖ < δ / 8 := by
      calc ‖k₃‖ < δ / (8 * M) := hk₃
        _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    have hadj_k₃ : ‖LinearMap.adjoint α k₃‖ < δ / 8 := by
      calc ‖LinearMap.adjoint α k₃‖ ≤ M * ‖k₃‖ := hadj_norm k₃
        _ < M * (δ / (8 * M)) := mul_lt_mul_of_pos_left hk₃ hM_pos
        _ = δ / 8 := hM_cancel
    have hu1 : ‖u - LinearMap.adjoint α k₃‖ < δ / 4 := by
      calc ‖u - LinearMap.adjoint α k₃‖ ≤ ‖u‖ + ‖LinearMap.adjoint α k₃‖ := norm_sub_le _ _
        _ < δ / 8 + δ / 8 := add_lt_add hu hadj_k₃
        _ = δ / 4 := by ring
    have hdiff := congrArg₂ (· - ·)
      (hstep2 k₁ k₂ (u - LinearMap.adjoint α k₃) k₃ hk₁ hk₂ hu1 (by linarith))
      (hstep2 k₁ k₂ u 0 hk₁ hk₂ (by linarith)
        (by simp only [norm_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; exact hδ))
    simp only [sub_self, add_zero, map_zero, finDiff_apply, LinearMap.sub_apply, LinearMap.id_coe,
      id_eq] at hdiff ⊢
    have h1 : u - LinearMap.adjoint α k₃ + k₃ = u + (k₃ - LinearMap.adjoint α k₃) := by abel
    have h2 : u - LinearMap.adjoint α k₃ + LinearMap.adjoint α k₃ = u := sub_add_cancel _ _
    rw [h1, h2] at hdiff
    linarith
  have hstep3_P₂ : ∀ (k₁ k₂ k₃ u : E),
      ‖k₁‖ < δ / (8 * M) → ‖k₂‖ < δ / (8 * M) → ‖k₃‖ < δ / (8 * M) → ‖u‖ < δ / 8 →
      finDiff ((LinearMap.adjoint α - (LinearMap.id : E →ₗ[ℝ] E)) k₃)
        (finDiff (T k₂) (finDiff ((2 : ℝ) • LinearMap.adjoint α k₁) P₂)) u = 0 := by
    intro k₁ k₂ k₃ u hk₁ hk₂ hk₃ hu
    have hk₃_small : ‖k₃‖ < δ / 8 := by
      calc ‖k₃‖ < δ / (8 * M) := hk₃
        _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
    have hu1 : ‖u - k₃‖ < δ / 4 := by
      calc ‖u - k₃‖ ≤ ‖u‖ + ‖k₃‖ := norm_sub_le _ _
        _ < δ / 8 + δ / 8 := add_lt_add hu hk₃_small
        _ = δ / 4 := by ring
    have hdiff := congrArg₂ (· - ·)
      (hstep2 k₁ k₂ (u - k₃) k₃ hk₁ hk₂ hu1 (by linarith))
      (hstep2 k₁ k₂ u 0 hk₁ hk₂ (by linarith)
        (by simp only [norm_zero, Nat.ofNat_pos, div_pos_iff_of_pos_right]; exact hδ))
    simp only [sub_self, add_zero, map_zero, finDiff_apply, LinearMap.sub_apply, LinearMap.id_coe,
      id_eq] at hdiff ⊢
    have h1 : u - k₃ + k₃ = u := sub_add_cancel _ _
    have h2 :
        u - k₃ + LinearMap.adjoint α k₃ = u + (LinearMap.adjoint α k₃ - k₃) := by abel
    rw [h1, h2] at hdiff
    linarith
  refine ⟨η, hη_pos, fun y hy h hh hy_lt hh_lt ↦ ?_⟩
  have hMM : 8 * M ≤ 8 * M * M := by nlinarith
  have hy_small : ‖y‖ < δ / 8 := by
    calc ‖y‖ < η := hy_lt
      _ ≤ δ / (8 * M * M) := min_le_left _ _
      _ ≤ δ / (8 * M) := div_le_div_of_nonneg_left hδ.le (by positivity) hMM
      _ ≤ δ / 8 := div_le_div_of_nonneg_left hδ.le (by norm_num) (by linarith)
  have hh_small : ‖h‖ < δ / (8 * M) := by
    calc ‖h‖ < η := hh_lt
      _ ≤ δ / (8 * M * M) := min_le_left _ _
      _ ≤ δ / (8 * M) := div_le_div_of_nonneg_left hδ.le (by positivity) hMM
  obtain ⟨k₁, hk₁_apply, hk₁_norm⟩ := hC ⟨h, hh⟩
  have hk₁_lt : ‖k₁‖ < δ / (8 * M) := by
    calc ‖k₁‖ ≤ C * ‖h‖ := hk₁_norm
      _ < C * η := mul_lt_mul_of_pos_left hh_lt hC_pos
      _ ≤ C * (δ / (8 * C * M)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = δ / (8 * M) := by field_simp [hC_pos.ne', hM_pos.ne']
  refine ⟨?_, ?_⟩
  · let k₂ : E := (1 / 2 : ℝ) • h
    let k₃ : E := subEquiv.symm h
    have hk₂_lt : ‖k₂‖ < δ / (8 * M) := by
      dsimp [k₂]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      have hhalf_le : (1 / 2 : ℝ) * ‖h‖ ≤ ‖h‖ := by linarith [norm_nonneg h]
      exact hhalf_le.trans_lt hh_small
    have hk₃_lt : ‖k₃‖ < δ / (8 * M) := by
      calc ‖k₃‖ ≤ M * ‖h‖ := hsubSymm_norm h
        _ < M * η := mul_lt_mul_of_pos_left hh_lt hM_pos
        _ ≤ M * (δ / (8 * M * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
        _ = δ / (8 * M) := hM_sq_cancel
    have hk₂_apply : (2 : ℝ) • k₂ = h := by
      dsimp [k₂]
      rw [smul_smul]
      norm_num
    have hk₃_apply : ((LinearMap.id : E →ₗ[ℝ] E) - LinearMap.adjoint α) k₃ = h :=
      subEquiv.apply_symm_apply h
    have hres := hstep3_P₁ k₁ k₂ k₃ y hk₁_lt hk₂_lt hk₃_lt hy_small
    rw [hk₁_apply, hk₂_apply, hk₃_apply] at hres
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using hres
  · let k₁' : E := adjEquiv.symm ((1 / 2 : ℝ) • h)
    let k₃' : E := -subEquiv.symm h
    have hk₁'_lt : ‖k₁'‖ < δ / (8 * M) := by
      calc ‖k₁'‖ ≤ M * ‖(1 / 2 : ℝ) • h‖ := hadjSymm_norm _
        _ ≤ M * ‖h‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            nlinarith [norm_nonneg h]
        _ < M * η := mul_lt_mul_of_pos_left hh_lt hM_pos
        _ ≤ M * (δ / (8 * M * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
        _ = δ / (8 * M) := hM_sq_cancel
    have hk₃'_lt : ‖k₃'‖ < δ / (8 * M) := by
      dsimp [k₃']
      rw [norm_neg]
      calc ‖subEquiv.symm h‖ ≤ M * ‖h‖ := hsubSymm_norm h
        _ < M * η := mul_lt_mul_of_pos_left hh_lt hM_pos
        _ ≤ M * (δ / (8 * M * M)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hM_pos.le
        _ = δ / (8 * M) := hM_sq_cancel
    have hk₁'_apply : (2 : ℝ) • LinearMap.adjoint α k₁' = h := by
      dsimp [k₁']
      have h1 : LinearMap.adjoint α (adjEquiv.symm ((1 / 2 : ℝ) • h)) = (1 / 2 : ℝ) • h :=
        adjEquiv.apply_symm_apply _
      rw [h1, smul_smul]
      norm_num
    have hk₃'_apply : (LinearMap.adjoint α - (LinearMap.id : E →ₗ[ℝ] E)) k₃' = h := by
      have hsub : (LinearMap.adjoint α - (LinearMap.id : E →ₗ[ℝ] E)) k₃' =
          ((LinearMap.id : E →ₗ[ℝ] E) - LinearMap.adjoint α) (subEquiv.symm h) := by
        dsimp [k₃']
        rw [map_neg]
        abel
      rw [hsub]
      exact subEquiv.apply_symm_apply h
    have hres := hstep3_P₂ k₁' k₁ k₃' y hk₁'_lt hk₁_lt hk₃'_lt hy_small
    rw [hk₁'_apply, hk₁_apply, hk₃'_apply] at hres
    simpa only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] using hres

/-- **Quadratic identification for continuous even solutions of `Δ_h^3 g(t) = 0` on `ℝ`.**
If `g : ℝ → ℝ` is continuous, even (`∀ t, g (-t) = g t`), satisfies `g 0 = 0`, and obeys
`(finDiff h)^[3] g t = 0` for `|t| < δ₀` and `|h| < δ₀`, then `g t = c * t ^ 2` for all
`|t| ≤ δ₀ / 2` with `c = g (δ₀ / 2) / (δ₀ / 2) ^ 2`. -/
theorem eq_const_mul_sq_of_finDiff_three_eq_zero {g : ℝ → ℝ}
    (hcont : Continuous g) (heven : ∀ t : ℝ, g (-t) = g t) (hzero : g 0 = 0)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hdiff : ∀ t h : ℝ, |t| < δ₀ → |h| < δ₀ → (finDiff h)^[3] g t = 0) :
    ∃ c : ℝ, ∀ t : ℝ, |t| ≤ δ₀ / 2 → g t = c * t ^ 2 := by
  let t₀ : ℝ := δ₀ / 2
  have ht₀_pos : 0 < t₀ := by positivity
  let c : ℝ := g t₀ / t₀ ^ 2
  let q : ℝ → ℝ := fun t ↦ g t - c * t ^ 2
  have hq_cont : Continuous q := hcont.sub (continuous_const.mul (continuous_pow 2))
  have hq_even : ∀ t : ℝ, q (-t) = q t := fun t ↦ by
    simp only [q, heven t, neg_sq]
  have hq_zero : q 0 = 0 := by simp [q, hzero]
  have hq_t₀ : q t₀ = 0 := by
    dsimp [q, c]
    field_simp [ht₀_pos.ne']
    ring
  have hq_diff : ∀ t h : ℝ, |t| < δ₀ → |h| < δ₀ → (finDiff h)^[3] q t = 0 := by
    intro t h ht hh
    have h1 := hdiff t h ht hh
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      finDiff_apply, q] at h1 ⊢
    have hpoly :
        c * (t + h + h + h) ^ 2 - c * (t + h + h) ^ 2 -
          (c * (t + h + h) ^ 2 - c * (t + h) ^ 2) -
        (c * (t + h + h) ^ 2 - c * (t + h) ^ 2 -
          (c * (t + h) ^ 2 - c * t ^ 2)) = 0 := by ring
    linarith
  have hq_double : ∀ s : ℝ, |s| < δ₀ → q (2 * s) = 4 * q s := by
    intro s hs
    have h1 := hq_diff (-s) s (by simpa using hs) hs
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
      finDiff_apply, hq_even s] at h1
    have ha1 : -s + s = 0 := neg_add_cancel s
    have ha2 : s + s = 2 * s := by ring
    rw [ha1, zero_add, hq_zero, ha2] at h1
    linarith
  have hq_dyadic_unit : ∀ k : ℕ, q (t₀ / 2 ^ k) = 0 := by
    intro k
    induction k with
    | zero => simpa using hq_t₀
    | succ k ih =>
        have hlt : |t₀ / 2 ^ (k + 1)| < δ₀ := by
          rw [abs_of_pos (by positivity)]
          have hpow : (1 : ℝ) ≤ 2 ^ (k + 1) := one_le_pow₀ (by norm_num)
          calc t₀ / 2 ^ (k + 1) ≤ t₀ / 1 := div_le_div_of_nonneg_left ht₀_pos.le zero_lt_one hpow
            _ = δ₀ / 2 := by simp [t₀]
            _ < δ₀ := by linarith
        have hd := hq_double (t₀ / 2 ^ (k + 1)) hlt
        have h2 : 2 * (t₀ / 2 ^ (k + 1)) = t₀ / 2 ^ k := by
          rw [pow_succ']
          ring
        rw [h2, ih] at hd
        linarith
  have hq_dyadic : ∀ (k : ℕ) (m : ℤ), |(m : ℝ)| ≤ 2 ^ k → q ((m : ℝ) * (t₀ / 2 ^ k)) = 0 := by
    intro k
    let h : ℝ := t₀ / 2 ^ k
    have hh_pos : 0 < h := by positivity
    have hh_lt : |h| < δ₀ := by
      rw [abs_of_pos hh_pos]
      have hpow : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      calc h ≤ t₀ / 1 := div_le_div_of_nonneg_left ht₀_pos.le zero_lt_one hpow
        _ = δ₀ / 2 := by simp [t₀]
        _ < δ₀ := by linarith
    have hnonneg : ∀ n : ℕ, n ≤ 2 ^ k → q ((n : ℝ) * h) = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro hn
          rcases lt_or_ge n 2 with hn2 | hn2
          · interval_cases n
            · simp [hq_zero]
            · simpa [h] using hq_dyadic_unit k
          · rcases eq_or_lt_of_le hn2 with rfl | hn3
            · have hd := hq_double h hh_lt
              have h1h : q h = 0 := by simpa using ih 1 (by omega) (by omega)
              rw [show (2 : ℕ) = 2 from rfl, Nat.cast_ofNat, hd, h1h, mul_zero]
            · have hstep' := hq_diff (((n - 3 : ℕ) : ℝ) * h) h
                (by
                  rw [abs_of_nonneg (by positivity)]
                  have hle : ((n - 3 : ℕ) : ℝ) ≤ (2 ^ k : ℝ) := by
                    exact_mod_cast (show n - 3 ≤ 2 ^ k by omega)
                  calc ((n - 3 : ℕ) : ℝ) * h ≤ (2 ^ k : ℝ) * (t₀ / 2 ^ k) :=
                        mul_le_mul_of_nonneg_right hle hh_pos.le
                    _ = t₀ := by field_simp
                    _ < δ₀ := by dsimp [t₀]; linarith)
                hh_lt
              simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq,
                finDiff_apply] at hstep'
              have hb1 : ((n - 3 : ℕ) : ℝ) * h + h = ((n - 2 : ℕ) : ℝ) * h := by
                have : ((n - 2 : ℕ) : ℝ) = ((n - 3 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show n - 2 = (n - 3) + 1 by omega)
                rw [this]; ring
              have hb2 : ((n - 2 : ℕ) : ℝ) * h + h = ((n - 1 : ℕ) : ℝ) * h := by
                have : ((n - 1 : ℕ) : ℝ) = ((n - 2 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show n - 1 = (n - 2) + 1 by omega)
                rw [this]; ring
              have hb3 : ((n - 1 : ℕ) : ℝ) * h + h = (n : ℝ) * h := by
                have : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
                  exact_mod_cast (show n = (n - 1) + 1 by omega)
                rw [this]; ring
              rw [hb1, hb2, hb3, ih (n - 3) (by omega) (by omega), ih (n - 2) (by omega) (by omega),
                ih (n - 1) (by omega) (by omega)] at hstep'
              linarith
    intro m hm
    rcases le_total 0 m with hm0 | hm0
    · lift m to ℕ using hm0
      have hm_nat : m ≤ 2 ^ k := by exact_mod_cast hm
      exact hnonneg m hm_nat
    · have hm_neg : 0 ≤ -m := neg_nonneg.mpr hm0
      lift -m to ℕ using hm_neg with n hn
      have hm_eq : (m : ℝ) = -(n : ℝ) := by
        have : m = -(n : ℤ) := by omega
        exact_mod_cast this
      rw [hm_eq, neg_mul, hq_even]
      have hn_nat : n ≤ 2 ^ k := by
        rw [hm_eq, abs_neg, abs_of_nonneg (Nat.cast_nonneg n)] at hm
        exact_mod_cast hm
      exact hnonneg n hn_nat
  refine ⟨c, fun t ht ↦ ?_⟩
  suffices hq0 : q t = 0 by
    dsimp [q] at hq0
    linarith
  have ht_abs : |t| ≤ t₀ := ht
  have ht_bounds : -t₀ ≤ t ∧ t ≤ t₀ := abs_le.mp ht_abs
  let seq : ℕ → ℝ := fun k ↦ (⌊(t / t₀) * (2 ^ k : ℝ)⌋ : ℝ) * (t₀ / 2 ^ k)
  have hseq_zero : ∀ k : ℕ, q (seq k) = 0 := by
    intro k
    refine hq_dyadic k ⌊(t / t₀) * (2 ^ k : ℝ)⌋ ?_
    have hdiv_bounds : -1 ≤ t / t₀ ∧ t / t₀ ≤ 1 := by
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ ht₀_pos]; linarith
      · rw [div_le_iff₀ ht₀_pos]; linarith
    have hprod_bounds : -(2 ^ k : ℝ) ≤ (t / t₀) * (2 ^ k : ℝ) ∧
        (t / t₀) * (2 ^ k : ℝ) ≤ (2 ^ k : ℝ) := by
      refine ⟨?_, ?_⟩
      · nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
      · nlinarith [show (0 : ℝ) < 2 ^ k by positivity]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have hfl : ((-(2 ^ k : ℤ) : ℤ) : ℝ) ≤ (t / t₀) * (2 ^ k : ℝ) := by
        push_cast
        exact hprod_bounds.1
      have hle : -(2 ^ k : ℤ) ≤ ⌊(t / t₀) * (2 ^ k : ℝ)⌋ := Int.le_floor.mpr hfl
      exact_mod_cast hle
    · exact (Int.floor_le _).trans hprod_bounds.2
  have hseq_tendsto : Tendsto seq atTop (𝓝 t) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (t₀ / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm]
    have hfl_lt : (t / t₀) * (2 ^ k : ℝ) - 1 < (⌊(t / t₀) * (2 ^ k : ℝ)⌋ : ℝ) :=
      Int.sub_one_lt_floor _
    have hfl_le : (⌊(t / t₀) * (2 ^ k : ℝ)⌋ : ℝ) ≤ (t / t₀) * (2 ^ k : ℝ) :=
      Int.floor_le _
    have hdiff_nonneg : 0 ≤ t - seq k := by
      dsimp [seq]
      have hmul := mul_le_mul_of_nonneg_right hfl_le (show (0 : ℝ) ≤ t₀ / 2 ^ k by positivity)
      have hid : (t / t₀) * (2 ^ k : ℝ) * (t₀ / 2 ^ k) = t := by
        field_simp [ht₀_pos.ne']
      linarith
    have hdiff_lt : t - seq k < t₀ / 2 ^ k := by
      dsimp [seq]
      have hmul := mul_lt_mul_of_pos_right hfl_lt (show (0 : ℝ) < t₀ / 2 ^ k by positivity)
      have hid : ((t / t₀) * (2 ^ k : ℝ) - 1) * (t₀ / 2 ^ k) = t - t₀ / 2 ^ k := by
        field_simp [ht₀_pos.ne']
      linarith
    rw [abs_of_nonneg hdiff_nonneg]
    have hk_pow : (K : ℝ) < (2 : ℝ) ^ k := by
      calc (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        _ < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have hpow_bound : t₀ / 2 ^ k < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : t₀ < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      nlinarith
    linarith
  have hlim : Tendsto (fun k ↦ q (seq k)) atTop (𝓝 (q t)) :=
    (hq_cont.tendsto t).comp hseq_tendsto
  simp only [hseq_zero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end FiniteDifferences

end Papers.arxiv_2307_01132

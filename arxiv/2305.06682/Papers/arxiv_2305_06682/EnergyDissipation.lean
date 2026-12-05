module

public import PaperLib.Analysis.ODE.SquareRootGronwall
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Papers.arxiv_2305_06682.Defs

/-!
# Bihari–Gronwall Lemma, Uniqueness, and Energy Dissipation for Dual Subgradient Flow

This module formalizes the Bihari–Brézis square-root integral inequality, Bregman divergence
identities along dual subgradient flow trajectories, uniqueness of dual trajectories, and the
energy dissipation rate of the inexact dual functional from Apidopoulos, Molinari, Rosasco, and
Villa (`arXiv:2305.06682`, Section 4 and Appendix Lemma A.1).

## Main declarations

- **Appendix Lemma A.1**: `Papers.arxiv_2305_06682.bihari_sqrt_integral_le`.
- **Trajectory regularity, uniqueness & energy dissipation (Proposition 4.1)**:
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.neg_adjoint_mem_subdifferential`,
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.neg_vel_mem_subdifferential_inexactDual`,
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.bregmanDiv_dual_eq_inexactDual_sub`,
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.bregmanDiv_primal_eq_inexactDual_sub`,
  `Papers.arxiv_2305_06682.dualSubgradientFlow_unique`,
  `Papers.arxiv_2305_06682.IsDualSubgradientFlowSol.inexactDual_energy_dissipation`.

## Source correspondence

Read against `RegDF.tex` (`arXiv:2305.06682`, Section 4 & Appendix):
- `\label{lemma Bihari}` (lines 963–971): `bihari_sqrt_integral_le`.
- `\label{propexistence}` (lines 466–477): `dualSubgradientFlow_unique`,
  `IsDualSubgradientFlowSol.inexactDual_energy_dissipation`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2305_06682

section Helpers

lemma lipschitzOnWith_half_norm_sq {F : Type*} [NormedAddCommGroup F]
    {γ : ℝ → F} {s : Set ℝ} {K : ℝ≥0} {B : ℝ}
    (hγ : LipschitzOnWith K γ s) (hB : ∀ t ∈ s, ‖γ t‖ ≤ B) :
    LipschitzOnWith (K * Real.toNNReal (max B 0)) (fun t ↦ (1 / 2 : ℝ) * ‖γ t‖ ^ 2) s := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq]
  have h1 : ‖γ t₁‖ ≤ max B 0 := (hB t₁ ht₁).trans (le_max_left B 0)
  have h2 : ‖γ t₂‖ ≤ max B 0 := (hB t₂ ht₂).trans (le_max_left B 0)
  have hdiff : |(1 / 2 : ℝ) * ‖γ t₁‖ ^ 2 - (1 / 2 : ℝ) * ‖γ t₂‖ ^ 2| =
      (1 / 2 : ℝ) * |‖γ t₁‖ - ‖γ t₂‖| * (‖γ t₁‖ + ‖γ t₂‖) := by
    have hfac : (1 / 2 : ℝ) * ‖γ t₁‖ ^ 2 - (1 / 2 : ℝ) * ‖γ t₂‖ ^ 2 =
        (1 / 2 : ℝ) * (‖γ t₁‖ - ‖γ t₂‖) * (‖γ t₁‖ + ‖γ t₂‖) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hlip := hγ.dist_le_mul t₁ ht₁ t₂ ht₂
  rw [dist_eq_norm] at hlip
  have hrev : |‖γ t₁‖ - ‖γ t₂‖| ≤ ‖γ t₁ - γ t₂‖ := abs_norm_sub_norm_le _ _
  have hsum : ‖γ t₁‖ + ‖γ t₂‖ ≤ 2 * max B 0 := by linarith
  calc
    |(1 / 2 : ℝ) * ‖γ t₁‖ ^ 2 - (1 / 2 : ℝ) * ‖γ t₂‖ ^ 2|
        = (1 / 2 : ℝ) * |‖γ t₁‖ - ‖γ t₂‖| * (‖γ t₁‖ + ‖γ t₂‖) := hdiff
    _ ≤ (1 / 2 : ℝ) * ‖γ t₁ - γ t₂‖ * (2 * max B 0) := by gcongr
    _ = max B 0 * ‖γ t₁ - γ t₂‖ := by ring
    _ ≤ max B 0 * ((K : ℝ) * dist t₁ t₂) := by gcongr
    _ = ((K * Real.toNNReal (max B 0) : ℝ≥0) : ℝ) * dist t₁ t₂ := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ (le_max_right B 0)]
        ring

lemma lipschitzOnWith_id_mul {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    {K : ℝ≥0} {B : ℝ} (hf : LipschitzOnWith K f (uIcc a b)) (hB : ∀ t ∈ uIcc a b, |f t| ≤ B) :
    LipschitzOnWith (Real.toNNReal (max |a| |b|) * K + Real.toNNReal (max B 0))
      (fun t ↦ t * f t) (uIcc a b) := by
  rw [uIcc_of_le hab] at hf hB ⊢
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq]
  have ht1_le : |t₁| ≤ max |a| |b| := by
    rw [abs_le]
    have ha : -(max |a| |b|) ≤ a := by
      linarith [neg_abs_le a, le_max_left |a| |b|]
    have hb : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨ha.trans ht₁.1, ht₁.2.trans hb⟩
  have hlip := hf.dist_le_mul t₁ ht₁ t₂ ht₂
  rw [Real.dist_eq] at hlip
  have hsplit : t₁ * f t₁ - t₂ * f t₂ = t₁ * (f t₁ - f t₂) + (t₁ - t₂) * f t₂ := by ring
  calc
    |t₁ * f t₁ - t₂ * f t₂|
        ≤ |t₁ * (f t₁ - f t₂)| + |(t₁ - t₂) * f t₂| := by rw [hsplit]; exact abs_add_le _ _
    _ = |t₁| * |f t₁ - f t₂| + |t₁ - t₂| * |f t₂| := by rw [abs_mul, abs_mul]
    _ ≤ max |a| |b| * ((K : ℝ) * |t₁ - t₂|) + |t₁ - t₂| * max B 0 := by
        gcongr
        · exact hlip
        · exact (hB t₂ ht₂).trans (le_max_left B 0)
    _ = ((Real.toNNReal (max |a| |b|) * K + Real.toNNReal (max B 0) : ℝ≥0) : ℝ) * dist t₁ t₂ := by
        rw [NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity),
          Real.coe_toNNReal _ (le_max_right B 0), Real.dist_eq]
        ring

end Helpers

section Bihari

/-- **Bihari–Brézis square-root integral inequality (Lemma A.1)**: if `0 ≤ a` and
`ψ, k` are continuous and nonnegative on `[t₀, t₁]` with
`ψ(t)^2 ≤ a + ∫_{t₀}^t k(s) ψ(s) ds` for all `t ∈ [t₀, t₁]`, then
`ψ(t) ≤ √a + (1 / 2) ∫_{t₀}^t k(s) ds` for all `t ∈ [t₀, t₁]`. -/
theorem bihari_sqrt_integral_le {ψ k : ℝ → ℝ} {a t₀ t₁ : ℝ}
    (ha : 0 ≤ a)
    (hψ_cont : ContinuousOn ψ (Icc t₀ t₁)) (hψ_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ ψ t)
    (hk_cont : ContinuousOn k (Icc t₀ t₁)) (hk_nonneg : ∀ t ∈ Icc t₀ t₁, 0 ≤ k t)
    (hle : ∀ t ∈ Icc t₀ t₁, ψ t ^ 2 ≤ a + ∫ s in t₀..t, k s * ψ s) :
    ∀ t ∈ Icc t₀ t₁, ψ t ≤ Real.sqrt a + (1 / 2) * ∫ s in t₀..t, k s := by
  have hg_int : IntegrableOn (fun s ↦ (1 / 2) * k s) (Icc t₀ t₁) volume :=
    (hk_cont.integrableOn_Icc).const_mul (1 / 2)
  have hg_nonneg : ∀ᵐ s ∂volume.restrict (Icc t₀ t₁), 0 ≤ (1 / 2) * k s := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact mul_nonneg (by norm_num) (hk_nonneg s hs)
  have hbr := TauCeti.brezis_gronwall_le hψ_cont hψ_nonneg (Real.sqrt_nonneg a) hg_int hg_nonneg
    (fun t ht ↦ by
      have hsub := hle t ht
      have hmul : ∫ s in t₀..t, ((1 / 2) * k s) * ψ s =
          (1 / 2) * ∫ s in t₀..t, k s * ψ s := by
        have hfun : (fun s : ℝ ↦ ((1 / 2) * k s) * ψ s) = fun s : ℝ ↦ (1 / 2) * (k s * ψ s) := by
          ext s; ring
        rw [hfun, intervalIntegral.integral_const_mul]
      rw [Real.sq_sqrt ha, hmul]
      linarith)
  intro t ht
  have h := hbr t ht
  rwa [intervalIntegral.integral_const_mul] at h

end Bihari

section FlowAnalysis

universe u v

variable {H₁ : Type u} {H₂ : Type v}
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]

/-- Along any coupled trajectory `(x, y)` of a proper, convex, lsc regularizer `J`,
`-A* y(t) ∈ ∂J(x(t))` for every `t ≥ 0`. -/
theorem IsDualSubgradientFlowSol.neg_adjoint_mem_subdifferential
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {fδ : H₂} {x : ℝ → H₁} {y : ℝ → H₂}
    (hsol : IsDualSubgradientFlowSol J A fδ x y) {t : ℝ} (ht : 0 ≤ t) :
    -(ContinuousLinearMap.adjoint A (y t)) ∈ TauCeti.subdifferential (innerₗ H₁) J (x t) :=
  hJ.mem_subdifferential_conjugate_iff.1 (hsol.primal_mem t ht)

/-- For every `t ≥ 0`, `-(A x(t) - f^δ)` belongs to the subdifferential `∂D_δ(y(t))` of the
inexact dual functional. -/
theorem IsDualSubgradientFlowSol.neg_vel_mem_subdifferential_inexactDual
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂} {x : ℝ → H₁} {y : ℝ → H₂}
    (hsol : IsDualSubgradientFlowSol J A fδ x y) {t : ℝ} (ht : 0 ≤ t) :
    -(A (x t) - fδ) ∈ TauCeti.subdifferential (innerₗ H₂) (inexactDual J A fδ) (y t) := by
  have hadj : ∀ (w : H₂) (z : H₁),
      innerₗ H₂ w (-A z) = innerₗ H₁ (-(ContinuousLinearMap.adjoint A w)) z := by
    intro w z
    simp [innerₗ_apply_apply, ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  have hcomp := TauCeti.image_subdifferential_comp_subset (innerₗ H₂) (innerₗ H₁)
    (-ContinuousLinearMap.adjoint A).toLinearMap (-A).toLinearMap hadj
    (TauCeti.fenchelConjugate (innerₗ H₁) J) (y t)
  have hmem : -A (x t) ∈ TauCeti.subdifferential (innerₗ H₂)
      (fun w ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A w)))
      (y t) :=
    hcomp ⟨x t, hsol.primal_mem t ht, rfl⟩
  have heq :
      inexactDual J A fδ =
        fun z ↦ TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A z)) +
          (((innerₗ H₂ z fδ + 0 : ℝ) : EReal)) := by
    ext z
    simp [inexactDual_def, innerₗ_apply_apply, real_inner_comm]
  rw [heq, TauCeti.mem_subdifferential_add_affine_iff (innerₗ H₂) fδ 0]
  have hsub_eq : -(A (x t) - fδ) - fδ = -A (x t) := by abel
  rwa [hsub_eq]

/-- Real representative identity for `D_δ(y)` whenever `-A* y ∈ ∂J(x)`:
`(D_δ(y)).toReal = (J⋆(-A* y)).toReal + ⟪f^δ, y⟫`. -/
lemma inexactDual_toReal_of_mem_subdifferential
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂} {x : H₁} {y : H₂}
    (hsub : -(ContinuousLinearMap.adjoint A y) ∈ TauCeti.subdifferential (innerₗ H₁) J x) :
    (inexactDual J A fδ y).toReal =
      (TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y))).toReal +
        ⟪fδ, y⟫_ℝ := by
  have hne_top := TauCeti.fenchelConjugate_ne_top_of_mem_subdifferential (innerₗ H₁) hsub
  have hne_bot :
      TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) ≠ ⊥ := by
    have hconj := TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
      (innerₗ H₁) hsub
    rw [flip_innerₗ] at hconj
    exact TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₁) hconj
  rw [inexactDual_def]
  lift TauCeti.fenchelConjugate (innerₗ H₁) J (-(ContinuousLinearMap.adjoint A y)) to ℝ
    using ⟨hne_top, hne_bot⟩ with r
  simp [← EReal.coe_add]

/-- Bregman identity `(24)` along the flow:
`D^{-A* y(t)}(xbar, x(t)) = D_δ(y(t)) - D_δ(ybar) + ⟪f - f^δ, y(t) - ybar⟫`. -/
theorem IsDualSubgradientFlowSol.bregmanDiv_dual_eq_inexactDual_sub
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    bregmanDiv J (-(ContinuousLinearMap.adjoint A (y t))) xbar (x t) =
      (inexactDual J A fδ (y t)).toReal - (inexactDual J A fδ ybar).toReal +
        ⟪f - fδ, y t - ybar⟫_ℝ := by
  have hxt := hsol.neg_adjoint_mem_subdifferential hJ ht
  rw [bregmanDiv_eq_add_fenchelConjugate_sub hxt xbar,
    inexactDual_toReal_of_mem_subdifferential hxt,
    inexactDual_toReal_of_mem_subdifferential hpd.subgrad]
  have hfy_bar :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₁) hpd.subgrad
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    hpd.feasible] at hfy_bar
  have hinner_t :
      ⟪xbar, -(ContinuousLinearMap.adjoint A (y t))⟫_ℝ = -⟪f, y t⟫_ℝ := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, hpd.feasible]
  rw [hinner_t, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Bregman identity `(26)` along the flow:
`D^{-A* ybar}(x(t), xbar) = D_δ(ybar) - D_δ(y(t)) - ⟪A x(t) - f^δ, y(t) - ybar⟫`. -/
theorem IsDualSubgradientFlowSol.bregmanDiv_primal_eq_inexactDual_sub
    {J : H₁ → EReal} (hJ : IsProperConvexLsc J)
    {A : H₁ →L[ℝ] H₂} {f fδ : H₂} {xbar : H₁} {ybar : H₂}
    (hpd : IsPrimalDualSol J A f xbar ybar)
    {x : ℝ → H₁} {y : ℝ → H₂} (hsol : IsDualSubgradientFlowSol J A fδ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    bregmanDiv J (-(ContinuousLinearMap.adjoint A ybar)) (x t) xbar =
      (inexactDual J A fδ ybar).toReal - (inexactDual J A fδ (y t)).toReal -
        ⟪A (x t) - fδ, y t - ybar⟫_ℝ := by
  have hxt := hsol.neg_adjoint_mem_subdifferential hJ ht
  rw [bregmanDiv_eq_add_fenchelConjugate_sub hpd.subgrad (x t),
    inexactDual_toReal_of_mem_subdifferential hxt,
    inexactDual_toReal_of_mem_subdifferential hpd.subgrad]
  have hfy_t :=
    TauCeti.toReal_add_toReal_fenchelConjugate_eq_of_mem_subdifferential (innerₗ H₁) hxt
  rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right] at hfy_t
  have hinner_bar :
      ⟪x t, -(ContinuousLinearMap.adjoint A ybar)⟫_ℝ = -⟪A (x t), ybar⟫_ℝ := by
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right]
  rw [hinner_bar, inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

/-- Helper: `y` is `AbsolutelyContinuousOnInterval` on `[0, T]` for any `T ≥ 0`. -/
lemma IsDualSubgradientFlowSol.absolutelyContinuous_y
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂} {x : ℝ → H₁} {y : ℝ → H₂}
    (hsol : IsDualSubgradientFlowSol J A fδ x y) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval y 0 T := by
  obtain ⟨L, hL⟩ := hsol.lipschitz_y
  have hsub : uIcc 0 T ⊆ Ici (0 : ℝ) := by
    rw [uIcc_of_le hT]
    exact Icc_subset_Ici_self
  exact (hL.mono hsub).absolutelyContinuousOnInterval

/-- **Uniqueness of dual subgradient flow trajectories (Proposition 4.1)**: if `(x₁, y₁)` and
`(x₂, y₂)` solve the dual subgradient flow with `y₁(0) = y₂(0)`, then `y₁(t) = y₂(t)` for all
`t ≥ 0`. -/
theorem dualSubgradientFlow_unique
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂}
    {x₁ x₂ : ℝ → H₁} {y₁ y₂ : ℝ → H₂}
    (hsol₁ : IsDualSubgradientFlowSol J A fδ x₁ y₁)
    (hsol₂ : IsDualSubgradientFlowSol J A fδ x₂ y₂)
    (hy₀ : y₁ 0 = y₂ 0) {t : ℝ} (ht : 0 ≤ t) :
    y₁ t = y₂ t := by
  let g : ℝ → ℝ := fun s ↦ (1 / 2) * ‖y₁ s - y₂ s‖ ^ 2
  have hg_ac : AbsolutelyContinuousOnInterval g 0 t := by
    obtain ⟨L₁, hL₁⟩ := hsol₁.lipschitz_y
    obtain ⟨L₂, hL₂⟩ := hsol₂.lipschitz_y
    have hsub : uIcc 0 t ⊆ Ici (0 : ℝ) := by
      rw [uIcc_of_le ht]
      exact Icc_subset_Ici_self
    have hdiff_lip : LipschitzOnWith (L₁ + L₂) (fun s ↦ y₁ s - y₂ s) (uIcc 0 t) :=
      (hL₁.mono hsub).sub (hL₂.mono hsub)
    have hcomp_c : IsCompact (uIcc (0 : ℝ) t) := isCompact_uIcc
    obtain ⟨B, hB⟩ := hcomp_c.exists_bound_of_continuousOn hdiff_lip.continuousOn
    exact (lipschitzOnWith_half_norm_sq hdiff_lip hB).absolutelyContinuousOnInterval
  have hae1 : ∀ᵐ s ∂volume.restrict (uIoc 0 t), HasDerivAt y₁ (A (x₁ s) - fδ) s := by
    rw [uIoc_of_le ht]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hsol₁.ae_hasDerivAt_y
  have hae2 : ∀ᵐ s ∂volume.restrict (uIoc 0 t), HasDerivAt y₂ (A (x₂ s) - fδ) s := by
    rw [uIoc_of_le ht]
    exact ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) hsol₂.ae_hasDerivAt_y
  have hder : ∀ᵐ s ∂volume.restrict (uIoc 0 t),
      HasDerivAt g (⟪y₁ s - y₂ s, (A (x₁ s) - fδ) - (A (x₂ s) - fδ)⟫_ℝ) s := by
    filter_upwards [hae1, hae2] with s hs1 hs2
    have hd := (hs1.sub hs2).norm_sq.const_mul (1 / 2)
    dsimp only [Pi.sub_apply] at hd
    have hval : (1 / 2 : ℝ) * (2 * ⟪y₁ s - y₂ s, (A (x₁ s) - fδ) - (A (x₂ s) - fδ)⟫_ℝ) =
        ⟪y₁ s - y₂ s, (A (x₁ s) - fδ) - (A (x₂ s) - fδ)⟫_ℝ := by ring
    rwa [hval] at hd
  have hint :
      ∫ s in (0 : ℝ)..t, ⟪y₁ s - y₂ s, (A (x₁ s) - fδ) - (A (x₂ s) - fδ)⟫_ℝ = g t - g 0 := by
    refine Eq.trans (intervalIntegral.integral_congr_ae ?_) hg_ac.integral_deriv_eq_sub
    rw [ae_restrict_iff' measurableSet_uIoc] at hder
    filter_upwards [hder] with s hs hmem
    exact (hs hmem).deriv.symm
  have hnonpos :
      ∫ s in (0 : ℝ)..t, ⟪y₁ s - y₂ s, (A (x₁ s) - fδ) - (A (x₂ s) - fδ)⟫_ℝ ≤ 0 := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_nonpos measurableSet_Ioc fun s hs ↦ ?_
    have hsub1 := hsol₁.neg_vel_mem_subdifferential_inexactDual hs.1.le
    have hsub2 := hsol₂.neg_vel_mem_subdifferential_inexactDual hs.1.le
    have hmono := TauCeti.apply_le_apply_of_mem_subdifferential (innerₗ H₂) hsub1 hsub2
    simp only [innerₗ_apply_apply, inner_neg_right, inner_sub_left,
      inner_sub_right, real_inner_comm] at hmono ⊢
    linarith
  have hg0 : g 0 = 0 := by simp [g, hy₀]
  have hgt : g t ≤ 0 := by linarith
  have hnorm0 : ‖y₁ t - y₂ t‖ ≤ 0 := by
    have : 0 ≤ ‖y₁ t - y₂ t‖ ^ 2 := sq_nonneg _
    dsimp [g] at hgt
    nlinarith [norm_nonneg (y₁ t - y₂ t)]
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hnorm0)

/-- **Energy dissipation and absolute continuity of `D_δ ∘ y` (Proposition 4.1(4))**:
the real-valued energy `E(t) = (D_δ(y(t))).toReal` is `AbsolutelyContinuousOnInterval` on `[0, T]`
for every `T ≥ 0`, with derivative `HasDerivAt E (-‖A x(t) - f^δ‖^2) t` almost everywhere on
`(0, T)`. -/
theorem IsDualSubgradientFlowSol.inexactDual_energy_dissipation
    {J : H₁ → EReal} {A : H₁ →L[ℝ] H₂} {fδ : H₂} {x : ℝ → H₁} {y : ℝ → H₂}
    (hsol : IsDualSubgradientFlowSol J A fδ x y) {T : ℝ} (hT : 0 ≤ T) :
    AbsolutelyContinuousOnInterval (fun t ↦ (inexactDual J A fδ (y t)).toReal) 0 T ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        HasDerivAt (fun s ↦ (inexactDual J A fδ (y s)).toReal) (-‖A (x t) - fδ‖ ^ 2) t := by
  let E : ℝ → ℝ := fun t ↦ (inexactDual J A fδ (y t)).toReal
  obtain ⟨L, hL⟩ := hsol.lipschitz_y
  obtain ⟨M, hM⟩ := hsol.bounded_vel
  have hE_diff : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t →
      ⟪-(A (x t) - fδ), y s - y t⟫_ℝ ≤ E s - E t := by
    intro s t hs ht
    have hsubt := hsol.neg_vel_mem_subdifferential_inexactDual ht
    have hsubs := hsol.neg_vel_mem_subdifferential_inexactDual hs
    have hle := TauCeti.add_le_of_mem_subdifferential (innerₗ H₂) hsubt (y s)
    have hfin_t : inexactDual J A fδ (y t) ≠ ⊥ ∧ inexactDual J A fδ (y t) ≠ ⊤ :=
      ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsubt,
       TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsubt⟩
    have hfin_s : inexactDual J A fδ (y s) ≠ ⊥ ∧ inexactDual J A fδ (y s) ≠ ⊤ :=
      ⟨TauCeti.ne_bot_of_mem_subdifferential (innerₗ H₂) hsubs,
       TauCeti.ne_top_of_mem_subdifferential (innerₗ H₂) hsubs⟩
    dsimp [E]
    lift inexactDual J A fδ (y t) to ℝ using ⟨hfin_t.2, hfin_t.1⟩ with rt
    lift inexactDual J A fδ (y s) to ℝ using ⟨hfin_s.2, hfin_s.1⟩ with rs
    simp only [← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply, EReal.toReal_coe] at hle ⊢
    rw [real_inner_comm] at hle
    linarith
  have hE_lip : LipschitzOnWith (M * L) E (uIcc 0 T) := by
    rw [uIcc_of_le hT, lipschitzOnWith_iff_dist_le_mul]
    intro s hs t ht
    rw [Real.dist_eq, abs_le]
    have h1 := hE_diff ht.1 hs.1
    have h2 := hE_diff hs.1 ht.1
    have hys : dist (y s) (y t) ≤ L * dist s t := hL.dist_le_mul s hs.1 t ht.1
    have hyt : dist (y t) (y s) ≤ L * dist t s := hL.dist_le_mul t ht.1 s hs.1
    rw [dist_eq_norm, Real.dist_eq] at hys hyt
    have b1 : -(M * L * |s - t|) ≤ E s - E t := by
      have hcs : -⟪-(A (x t) - fδ), y s - y t⟫_ℝ ≤ ‖A (x t) - fδ‖ * ‖y s - y t‖ := by
        rw [inner_neg_left, neg_neg]
        exact real_inner_le_norm _ _
      have hprod : ‖A (x t) - fδ‖ * ‖y s - y t‖ ≤ (M : ℝ) * ((L : ℝ) * |s - t|) :=
        mul_le_mul (hM t ht.1) hys (norm_nonneg _) (NNReal.coe_nonneg M)
      linarith
    have b2 : E s - E t ≤ M * L * |s - t| := by
      have hcs : -⟪-(A (x s) - fδ), y t - y s⟫_ℝ ≤ ‖A (x s) - fδ‖ * ‖y t - y s‖ := by
        rw [inner_neg_left, neg_neg]
        exact real_inner_le_norm _ _
      rw [abs_sub_comm] at hyt
      have hprod : ‖A (x s) - fδ‖ * ‖y t - y s‖ ≤ (M : ℝ) * ((L : ℝ) * |s - t|) :=
        mul_le_mul (hM s hs.1) hyt (norm_nonneg _) (NNReal.coe_nonneg M)
      linarith
    exact ⟨b1, b2⟩
  have hE_ac : AbsolutelyContinuousOnInterval E 0 T := hE_lip.absolutelyContinuousOnInterval
  refine ⟨hE_ac, ?_⟩
  have hae_y : ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt y (A (x t) - fδ) t :=
    ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hsol.ae_hasDerivAt_y
  have hae_E : ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ E t := by
    have hbv := hE_ac.boundedVariationOn.ae_differentiableAt_of_mem_uIcc
    rw [uIcc_of_le hT] at hbv
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hbv] with t ht hmem
    exact ht (Ioo_subset_Icc_self hmem)
  rw [ae_restrict_iff' measurableSet_Ioo] at hae_y hae_E ⊢
  filter_upwards [hae_y, hae_E] with t hy_t_imp hE_t_imp ht_mem
  have hy_t := hy_t_imp ht_mem
  have hE_t := hE_t_imp ht_mem
  have hIoi_ne : (Ioi t) ⊆ ({t} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
  have hIio_ne : (Iio t) ⊆ ({t} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_lt hx
  have hpos_slope : Tendsto (slope E t) (𝓝[>] t) (𝓝 (deriv E t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hE_t.hasDerivAt).mono_left (nhdsWithin_mono t hIoi_ne)
  have hneg_slope : Tendsto (slope E t) (𝓝[<] t) (𝓝 (deriv E t)) :=
    (hasDerivAt_iff_tendsto_slope.1 hE_t.hasDerivAt).mono_left (nhdsWithin_mono t hIio_ne)
  have hy_slope : Tendsto (slope y t) (𝓝[≠] t) (𝓝 (A (x t) - fδ)) :=
    hasDerivAt_iff_tendsto_slope.1 hy_t
  have hinner_lim :
      Tendsto (fun s : ℝ ↦ ⟪-(A (x t) - fδ), slope y t s⟫_ℝ) (𝓝[≠] t)
        (𝓝 (⟪-(A (x t) - fδ), A (x t) - fδ⟫_ℝ)) :=
    (Continuous.tendsto (continuous_const.inner continuous_id) (A (x t) - fδ)).comp hy_slope
  have hge : ⟪-(A (x t) - fδ), A (x t) - fδ⟫_ℝ ≤ deriv E t := by
    refine le_of_tendsto_of_tendsto (hinner_lim.mono_left (nhdsWithin_mono t hIoi_ne))
      hpos_slope ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_add_one t)] with s hs
    have hnonneg : 0 ≤ s := by linarith [ht_mem.1, hs.1]
    have hpos_st : 0 < s - t := by linarith [hs.1]
    have hsub := hE_diff hnonneg ht_mem.1.le
    rw [slope_def_field, slope_def_module, real_inner_smul_right, div_eq_mul_inv,
      mul_comm (s - t)⁻¹]
    exact mul_le_mul_of_nonneg_right hsub (inv_nonneg.2 hpos_st.le)
  have hle_der : deriv E t ≤ ⟪-(A (x t) - fδ), A (x t) - fδ⟫_ℝ := by
    refine le_of_tendsto_of_tendsto hneg_slope
      (hinner_lim.mono_left (nhdsWithin_mono t hIio_ne)) ?_
    filter_upwards [Ioo_mem_nhdsLT ht_mem.1] with s hs
    have hnonneg : 0 ≤ s := hs.1.le
    have hneg_st : s - t < 0 := by linarith [hs.2]
    have hsub := hE_diff hnonneg ht_mem.1.le
    rw [slope_def_field, slope_def_module, real_inner_smul_right, div_eq_mul_inv,
      mul_comm (s - t)⁻¹]
    exact mul_le_mul_of_nonpos_right hsub (inv_nonpos.2 hneg_st.le)
  have hder_eq : deriv E t = -‖A (x t) - fδ‖ ^ 2 := by
    have hnorm : ⟪-(A (x t) - fδ), A (x t) - fδ⟫_ℝ = -‖A (x t) - fδ‖ ^ 2 := by
      rw [inner_neg_left, real_inner_self_eq_norm_sq]
    linarith
  rw [← hder_eq]
  exact hE_t.hasDerivAt

end FlowAnalysis

end Papers.arxiv_2305_06682

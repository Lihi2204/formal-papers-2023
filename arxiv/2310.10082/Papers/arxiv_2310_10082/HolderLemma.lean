module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianjiao Li, Guanghui Lan, "A simple
   uniformly optimal method without line search for convex optimization", arXiv:2310.10082,
   https://arxiv.org/abs/2310.10082, DOI: https://doi.org/10.1007/s10107-025-02250-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.FirstOrder.HolderSmoothness
public import TauCeti.Analysis.Convex.Subdifferential

/-!
# Hölder Continuous Subgradients, Co-coercive Equivalence, and Local Smoothness Estimator

This module formalizes Section 3 Lemma 1 and the initial quadratic-root local smoothness estimator
of Tianjiao Li and Guanghui Lan, *A Simple Uniformly Optimal Method without Line Search for Convex
Optimization* (`arXiv:2310.10082`, `arxiv_20240816.tex`), on a real inner product space `H`.

We work with a convex function `f : H → ℝ` equipped with a globally defined subgradient selection
`g : H → H` (`g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x`) satisfying the
`(ν, Lν)`-Hölder condition `‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν` across the full closed exponent range
`ν ∈ [0, 1]`, including both the nonsmooth (`ν = 0`) and smooth (`ν = 1`) endpoints.

## Main declarations

- **Hölder subgradient predicate & basic properties**: `HasSubgradHolder`, `hasSubgradHolder_def`,
  `hasSubgradHolder_iff`, `HasSubgradHolder.nu_nonneg`, `HasSubgradHolder.nu_le_one`,
  `HasSubgradHolder.nonneg`, `HasSubgradHolder.mem_subdifferential`,
  `HasSubgradHolder.subgrad_le`, `HasSubgradHolder.norm_grad_sub_le`,
  `HasSubgradHolder.convexOn_univ`, `HasSubgradHolder.hasFDerivAt`,
  `HasSubgradHolder.hasHolderGradOn`, `HasSubgradHolder.curvature_le`,
  `HasSubgradHolder.inexact_quadratic_upper`, `HasSubgradHolder.abs_sub_le_of_nu_zero`,
  `hasSubgradHolder_zero_of_lipschitz`, `hasSubgradHolder_one_iff`.
- **Inexact co-coercivity, three-way equivalence, and exact constant `1.262`**:
  `holder_cocoercive_lower_of_inexact_upper`, `HasSubgradHolder.cocoercive_lower`,
  `HasSubgradHolder.grad_norm_sub_sq_le`, `rpow_one_add_div_two_mul_le`,
  `holder_grad_of_cocoercive_lower_open`, `holder_grad_of_cocoercive_lower`,
  `holder_three_way_equivalence`.
- **Initial quadratic-root local smoothness estimator**: `holderLocalLipInit`,
  `holderLocalLipInit_def`, `holderLocalLipInit_nonneg`,
  `holderLocalLipInit_eq_zero_of_grad_eq`, `holderLocalLipInit_quad_eq`,
  `norm_grad_sub_sq_div_holderLocalLipInit_le`, `holderLocalLipInit_le_of_grad_bound`,
  `HasSubgradHolder.holderLocalLipInit_le`, `holderQuadraticScale_le_rpow_mul`,
  `holderQuadraticScale_div_four_le`.

## Source correspondence

Read against `arxiv_20240816.tex` (`arXiv:2310.10082`):
- `\eqref{eq_nonsmooth}`, `\eqref{eq:smooth_1}`, `\eqref{eq:holder}`: `HasSubgradHolder`,
  `hasSubgradHolder_def`, `hasSubgradHolder_iff`, `HasSubgradHolder.abs_sub_le_of_nu_zero`,
  `hasSubgradHolder_zero_of_lipschitz`, `hasSubgradHolder_one_iff`.
- `\eqref{eq:holder_2}`: `HasSubgradHolder.curvature_le`.
- `\eqref{holder_condition_nesterov}`: `HasSubgradHolder.inexact_quadratic_upper`.
- `\label{lemma:holder_1}` (`\eqref{condition_tilde_L}`, `\eqref{eq:holder_3}`,
  `\eqref{eq:holder_4}`): `holder_cocoercive_lower_of_inexact_upper`,
  `HasSubgradHolder.cocoercive_lower`, `HasSubgradHolder.grad_norm_sub_sq_le`,
  `rpow_one_add_div_two_mul_le`, `holder_grad_of_cocoercive_lower_open`,
  `holder_grad_of_cocoercive_lower`, `holder_three_way_equivalence`.
- `\eqref{define_tilde_L}` (`t = 1`) and `\eqref{def_tilde_L_0}`: `holderLocalLipInit`,
  `holderLocalLipInit_def`, `holderLocalLipInit_nonneg`,
  `holderLocalLipInit_eq_zero_of_grad_eq`, `holderLocalLipInit_quad_eq`,
  `norm_grad_sub_sq_div_holderLocalLipInit_le`, `holderLocalLipInit_le_of_grad_bound`,
  `HasSubgradHolder.holderLocalLipInit_le`, `holderQuadraticScale_le_rpow_mul`,
  `holderQuadraticScale_div_four_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace

namespace Papers.arxiv_2310_10082

open Optimization

/-! ### Hölder continuous subgradients -/

section SubgradHolder

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A function `f : H → ℝ` with subgradient selection `g : H → H` has `(ν, Lν)`-Hölder continuous
subgradients on `H` when `0 ≤ ν ≤ 1`, `0 ≤ Lν`, `g x` lies in the subdifferential of `f` at every
`x : H`, and `‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν` for all `x, y : H`. This covers both the nonsmooth
case `ν = 0` and the smooth case `ν = 1`. -/
def HasSubgradHolder (ν Lν : ℝ) (f : H → ℝ) (g : H → H) : Prop :=
  0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧
    (∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) ∧
    ∀ x y : H, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν

/-- Definitional unfolding of `HasSubgradHolder`. -/
theorem hasSubgradHolder_def (ν Lν : ℝ) (f : H → ℝ) (g : H → H) :
    HasSubgradHolder ν Lν f g =
      (0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧
        (∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) ∧
        ∀ x y : H, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) := rfl

/-- Characterization of `HasSubgradHolder`. -/
@[simp, grind =]
theorem hasSubgradHolder_iff {ν Lν : ℝ} {f : H → ℝ} {g : H → H} :
    HasSubgradHolder ν Lν f g ↔
      0 ≤ ν ∧ ν ≤ 1 ∧ 0 ≤ Lν ∧
        (∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) ∧
        ∀ x y : H, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν :=
  Iff.rfl

private lemma subgrad_inner_le {f : H → ℝ} {g : H → H}
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (x y : H) : f x + ⟪g x, y - x⟫_ℝ ≤ f y := by
  have h := (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).1 (hg x) y
  simpa only [innerₗ_apply_apply, real_inner_comm] using h

namespace HasSubgradHolder

variable {ν Lν : ℝ} {f : H → ℝ} {g : H → H}

/-- The Hölder exponent `ν` is nonnegative. -/
theorem nu_nonneg (h : HasSubgradHolder ν Lν f g) : 0 ≤ ν := h.1

/-- The Hölder exponent `ν` is at most `1`. -/
theorem nu_le_one (h : HasSubgradHolder ν Lν f g) : ν ≤ 1 := h.2.1

/-- The Hölder constant `Lν` is nonnegative. -/
theorem nonneg (h : HasSubgradHolder ν Lν f g) : 0 ≤ Lν := h.2.2.1

/-- At every `x : H`, `g x` belongs to the subdifferential of `f` at `x`. -/
theorem mem_subdifferential (h : HasSubgradHolder ν Lν f g) (x : H) :
    g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x :=
  h.2.2.2.1 x

/-- Global subgradient inequality `f x + ⟪g x, y - x⟫_ℝ ≤ f y` for all `x, y : H`. -/
theorem subgrad_le (h : HasSubgradHolder ν Lν f g) (x y : H) :
    f x + ⟪g x, y - x⟫_ℝ ≤ f y :=
  subgrad_inner_le h.mem_subdifferential x y

/-- Hölder continuity bound `‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν` for all `x, y : H`. -/
theorem norm_grad_sub_le (h : HasSubgradHolder ν Lν f g) (x y : H) :
    ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν :=
  h.2.2.2.2 x y

/-- Any function admitting a global subgradient selection (in particular satisfying
`HasSubgradHolder`) is convex on `Set.univ`. -/
theorem convexOn_univ (h : HasSubgradHolder ν Lν f g) : ConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  set z : H := a • x + b • y
  have hx := h.subgrad_le z x
  have hy := h.subgrad_le z y
  have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
    have hcomb : a • (x - z) + b • (y - z) = 0 := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul, sub_self]
    rw [hcomb, inner_zero_right]
  have hax := mul_le_mul_of_nonneg_left hx ha
  have hby := mul_le_mul_of_nonneg_left hy hb
  have hsum : (a + b) * f z = f z := by rw [hab, one_mul]
  simp only [smul_eq_mul]
  linarith

/-- When `0 < ν`, a `(ν, Lν)`-Hölder subgradient field forces `f` to be Fréchet differentiable
everywhere with derivative `innerSL ℝ (g x)` at every `x : H`. -/
theorem hasFDerivAt (h : HasSubgradHolder ν Lν f g) (hν : 0 < ν) (x : H) :
    HasFDerivAt f (innerSL ℝ (g x)) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · filter_upwards with v
    have hlow := h.subgrad_le x (x + v)
    have hup := h.subgrad_le (x + v) x
    have hgn : ‖g (x + v) - g x‖ = 0 := by
      have hb := h.norm_grad_sub_le (x + v) x
      rw [← hL0, zero_mul] at hb
      exact le_antisymm hb (norm_nonneg _)
    have hge : g (x + v) = g x := sub_eq_zero.1 (norm_eq_zero.1 hgn)
    rw [add_sub_cancel_left] at hlow
    rw [sub_add_cancel_left, hge, inner_neg_right] at hup
    have hdiff : f (x + v) - f x - innerSL ℝ (g x) v = 0 := by
      simp only [innerSL_apply_apply]; linarith
    rw [hdiff, norm_zero]
    exact mul_nonneg hc.le (norm_nonneg v)
  · have hδ : 0 < (c / Lν) ^ (1 / ν) := Real.rpow_pos_of_pos (div_pos hc hLpos) _
    filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hlow := h.subgrad_le x (x + v)
    have hup := h.subgrad_le (x + v) x
    rw [add_sub_cancel_left] at hlow
    rw [sub_add_cancel_left, inner_neg_right] at hup
    have hsub_le : f (x + v) - f x - ⟪g x, v⟫_ℝ ≤ ⟪g (x + v) - g x, v⟫_ℝ := by
      rw [inner_sub_left]; linarith
    have hcs : ⟪g (x + v) - g x, v⟫_ℝ ≤ ‖g (x + v) - g x‖ * ‖v‖ := real_inner_le_norm _ _
    have hhg : ‖g (x + v) - g x‖ ≤ Lν * ‖v‖ ^ ν := by
      simpa only [add_sub_cancel_left] using h.norm_grad_sub_le (x + v) x
    have hpow : ‖v‖ ^ ν ≤ c / Lν := by
      have hlt := Real.rpow_lt_rpow (norm_nonneg v) hv hν
      rw [← Real.rpow_mul (div_pos hc hLpos).le, one_div_mul_cancel hν.ne', Real.rpow_one] at hlt
      exact hlt.le
    have hLmul : Lν * ‖v‖ ^ ν ≤ c :=
      (mul_le_mul_of_nonneg_left hpow hLpos.le).trans_eq (mul_div_cancel₀ c hLpos.ne')
    have hnonneg : 0 ≤ f (x + v) - f x - ⟪g x, v⟫_ℝ := by linarith
    rw [innerSL_apply_apply, Real.norm_of_nonneg hnonneg]
    calc
      f (x + v) - f x - ⟪g x, v⟫_ℝ ≤ ‖g (x + v) - g x‖ * ‖v‖ := hsub_le.trans hcs
      _ ≤ (Lν * ‖v‖ ^ ν) * ‖v‖ := mul_le_mul_of_nonneg_right hhg (norm_nonneg v)
      _ ≤ c * ‖v‖ := mul_le_mul_of_nonneg_right hLmul (norm_nonneg v)

/-- When `0 < ν`, `HasSubgradHolder ν Lν f g` implies `HasHolderGradOn ν Lν f g Set.univ`. -/
theorem hasHolderGradOn (h : HasSubgradHolder ν Lν f g) (hν : 0 < ν) :
    HasHolderGradOn ν Lν f g Set.univ :=
  ⟨h.nu_nonneg, h.nu_le_one, h.nonneg, fun x _ ↦ h.hasFDerivAt hν x,
    fun x _ y _ ↦ h.norm_grad_sub_le y x⟩

/-- Fractional `(1 + ν)`-power curvature upper bound: for all `ν ∈ [0, 1]` (including `ν = 0`)
and all `x, y : H`, `f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lν / (1 + ν)) * ‖x - y‖ ^ (1 + ν)`. -/
theorem curvature_le (h : HasSubgradHolder ν Lν f g) (x y : H) :
    f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lν / (1 + ν)) * ‖x - y‖ ^ (1 + ν) := by
  rcases h.nu_nonneg.eq_or_lt with hν0 | hνpos
  · rw [← hν0, add_zero, div_one, Real.rpow_one]
    have hsub := h.subgrad_le y x
    have hhg : ‖g y - g x‖ ≤ Lν := by
      simpa only [← hν0, Real.rpow_zero, mul_one] using h.norm_grad_sub_le y x
    have hcs : ⟪g y - g x, y - x⟫_ℝ ≤ ‖g y - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
    rw [inner_sub_left] at hcs
    have hneg : ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    rw [norm_sub_rev x y]
    have hmul : ‖g y - g x‖ * ‖y - x‖ ≤ Lν * ‖y - x‖ :=
      mul_le_mul_of_nonneg_right hhg (norm_nonneg _)
    linarith
  · have hcurv := ((h.hasHolderGradOn hνpos).hasHolderCurvatureOn convex_univ).apply_le
      (Set.mem_univ x) (Set.mem_univ y)
    linarith

/-- Nesterov's inexact quadratic upper bound across all `ν ∈ [0, 1]` (including `ν = 0`): for every
`0 < δ` and `holderQuadraticScale ν Lν δ ≤ Lhat`,
`f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + δ / 2`. -/
theorem inexact_quadratic_upper (h : HasSubgradHolder ν Lν f g) {δ Lhat : ℝ} (hδ : 0 < δ)
    (hL : holderQuadraticScale ν Lν δ ≤ Lhat) (x y : H) :
    f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + δ / 2 := by
  rcases h.nu_nonneg.eq_or_lt with hν0 | hνpos
  · have hcurv := h.curvature_le x y
    rw [← hν0, add_zero, div_one, Real.rpow_one, norm_sub_rev x y] at hcurv
    have hscale : holderQuadraticScale ν Lν δ = Lν ^ 2 / δ := by
      rw [← hν0, holderQuadraticScale_def]; norm_num; ring
    rw [hscale] at hL
    have hL_nonneg : 0 ≤ Lhat := (div_nonneg (sq_nonneg Lν) hδ.le).trans hL
    rcases hL_nonneg.eq_or_lt with hL0 | hLpos
    · have hLν0 : Lν = 0 := by
        have hsq : Lν ^ 2 ≤ 0 := by
          have := (div_le_iff₀ hδ).1 (hL.trans_eq hL0.symm)
          simpa using this
        exact sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg Lν))
      rw [hLν0, zero_mul] at hcurv
      rw [← hL0]; linarith
    · have hsq_nonneg : 0 ≤ (Real.sqrt Lhat * ‖y - x‖ - Lν / Real.sqrt Lhat) ^ 2 := sq_nonneg _
      have hsqrt_pos : 0 < Real.sqrt Lhat := Real.sqrt_pos.2 hLpos
      have hexp : Lν * ‖y - x‖ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + Lν ^ 2 / (2 * Lhat) := by
        have h1 : (Real.sqrt Lhat * ‖y - x‖ - Lν / Real.sqrt Lhat) ^ 2 =
            Lhat * ‖y - x‖ ^ 2 - 2 * Lν * ‖y - x‖ + Lν ^ 2 / Lhat := by
          field_simp [hsqrt_pos.ne']
          rw [Real.sq_sqrt hLpos.le]; ring
        have hhalf : Lν ^ 2 / (2 * Lhat) = (Lν ^ 2 / Lhat) / 2 := by ring
        linarith
      have hdiv_le : Lν ^ 2 / (2 * Lhat) ≤ δ / 2 := by
        rw [div_le_div_iff₀ (by positivity) zero_lt_two]
        have hmul := (div_le_iff₀ hδ).1 hL
        linarith
      linarith
  · have hq := (h.hasHolderGradOn hνpos).apply_le_add_inner_add_div_norm_sq convex_univ hδ hL
      (Set.mem_univ x) (Set.mem_univ y)
    linarith

/-- Nonsmooth endpoint (`ν = 0`): `HasSubgradHolder 0 L₀ f g` implies global
`(‖g 0‖ + L₀)`-Lipschitz continuity `|f x - f y| ≤ (‖g 0‖ + L₀) * ‖x - y‖` on `H`. -/
theorem abs_sub_le_of_nu_zero {L₀ : ℝ} (h : HasSubgradHolder 0 L₀ f g) (x y : H) :
    |f x - f y| ≤ (‖g 0‖ + L₀) * ‖x - y‖ := by
  have hg_le : ∀ u : H, ‖g u‖ ≤ ‖g 0‖ + L₀ := fun u ↦ by
    have h0 : ‖g u - g 0‖ ≤ L₀ := by simpa using h.norm_grad_sub_le u 0
    have htri := norm_add_le (g 0) (g u - g 0)
    rw [add_sub_cancel] at htri; linarith
  have h1 : f x - f y ≤ (‖g 0‖ + L₀) * ‖x - y‖ := by
    have hsub := h.subgrad_le x y
    have hneg : ⟪g x, y - x⟫_ℝ = -⟪g x, x - y⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hcs := (real_inner_le_norm (g x) (x - y)).trans
      (mul_le_mul_of_nonneg_right (hg_le x) (norm_nonneg _))
    linarith
  have h2 : f y - f x ≤ (‖g 0‖ + L₀) * ‖x - y‖ := by
    have hsub := h.subgrad_le y x
    have hneg : ⟪g y, x - y⟫_ℝ = -⟪g y, y - x⟫_ℝ := by rw [← inner_neg_right, neg_sub]
    have hcs := (real_inner_le_norm (g y) (y - x)).trans
      (mul_le_mul_of_nonneg_right (hg_le y) (norm_nonneg _))
    rw [norm_sub_rev y x] at hcs; linarith
  exact abs_sub_le_iff.mpr ⟨h1, h2⟩

end HasSubgradHolder

/-- Converse nonsmooth endpoint (`ν = 0`): a convex function `f : H → ℝ` with global subgradient
selection `g` satisfying `|f x - f y| ≤ M * ‖x - y‖` (`0 ≤ M`) satisfies
`HasSubgradHolder 0 (2 * M) f g`. -/
theorem hasSubgradHolder_zero_of_lipschitz {M : ℝ} {f : H → ℝ} {g : H → H} (hM : 0 ≤ M)
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hlip : ∀ x y : H, |f x - f y| ≤ M * ‖x - y‖) :
    HasSubgradHolder 0 (2 * M) f g := by
  have hnorm : ∀ x : H, ‖g x‖ ≤ M := fun x ↦ by
    by_cases h0 : ‖g x‖ = 0
    · linarith
    · have hpos : 0 < ‖g x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hsub := subgrad_inner_le hg x (x + g x)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hsub
      have hub : f (x + g x) - f x ≤ M * ‖g x‖ :=
        (le_abs_self _).trans ((hlip (x + g x) x).trans_eq (by rw [add_sub_cancel_left]))
      exact le_of_mul_le_mul_right (by nlinarith) hpos
  refine ⟨le_rfl, zero_le_one, by positivity, hg, fun x y ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact (norm_sub_le (g x) (g y)).trans (by linarith [hnorm x, hnorm y])

/-- Smooth endpoint (`ν = 1`): `HasSubgradHolder 1 L f g` is equivalent to global convexity
`ConvexOn ℝ Set.univ f` together with `TauCeti.HasLipschitzGrad L f g`. -/
theorem hasSubgradHolder_one_iff {L : ℝ} {f : H → ℝ} {g : H → H} :
    HasSubgradHolder 1 L f g ↔ ConvexOn ℝ Set.univ f ∧ TauCeti.HasLipschitzGrad L f g :=
  ⟨fun h ↦ ⟨h.convexOn_univ,
      ⟨h.nonneg, h.hasFDerivAt zero_lt_one,
        fun x y ↦ by simpa only [Real.rpow_one] using h.norm_grad_sub_le x y⟩⟩,
    fun ⟨hf, hsmooth⟩ ↦ ⟨zero_le_one, le_rfl, hsmooth.nonneg,
      fun x ↦ (TauCeti.mem_subdifferential_coe_iff (innerₗ H) f).mpr fun y ↦ by
        simpa only [innerₗ_apply_apply, real_inner_comm] using
          hf.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) y,
      fun x y ↦ by simpa only [Real.rpow_one] using hsmooth.lipschitz x y⟩⟩

end SubgradHolder

/-! ### Inexact co-coercivity, exact constant `1.262`, and three-way equivalence -/

section CocoercivityAndEquivalence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Any function with a global subgradient selection satisfying the inexact quadratic upper bound
with smoothness `Lhat > 0` and tolerance `δ` satisfies the corresponding inexact co-coercivity lower
bound `f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y`. -/
theorem holder_cocoercive_lower_of_inexact_upper {f : H → ℝ} {g : H → H} {δ Lhat : ℝ}
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x)
    (hL : 0 < Lhat)
    (hup : ∀ x y : H, f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + δ / 2)
    (x y : H) :
    f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y := by
  let d : H := g y - g x
  let z : H := y - Lhat⁻¹ • d
  have hmin : f x - ⟪g x, x⟫_ℝ ≤ f z - ⟪g x, z⟫_ℝ := by
    have hsub := subgrad_inner_le hg x z
    rw [inner_sub_right] at hsub
    linarith
  have hstep := hup y z
  have hzy : z - y = -(Lhat⁻¹ • d) := by simp only [z, sub_sub_cancel_left]
  have hnorm_zy : ‖z - y‖ ^ 2 = ‖d‖ ^ 2 / Lhat ^ 2 := by
    rw [hzy, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hL.le), mul_pow, inv_pow,
      div_eq_inv_mul]
  have hinner_zy : ⟪g y - g x, z - y⟫_ℝ = -(‖d‖ ^ 2 / Lhat) := by
    rw [hzy, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hquad : (Lhat / 2) * ‖z - y‖ ^ 2 = ‖d‖ ^ 2 / (2 * Lhat) := by
    rw [hnorm_zy]; field_simp [hL.ne']
  have hphi : (f z - ⟪g x, z⟫_ℝ) - (f y - ⟪g x, y⟫_ℝ) =
      (f z - f y - ⟪g y, z - y⟫_ℝ) + ⟪g y - g x, z - y⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right (g x) z y]; ring
  have hnorm_symm : ‖g x - g y‖ = ‖d‖ := norm_sub_rev (g x) (g y)
  have hhalf : ‖d‖ ^ 2 / (2 * Lhat) - ‖d‖ ^ 2 / Lhat = -(‖d‖ ^ 2 / (2 * Lhat)) := by ring
  rw [hnorm_symm, inner_sub_right]
  linarith

namespace HasSubgradHolder

variable {ν Lν : ℝ} {f : H → ℝ} {g : H → H}

/-- Inexact co-coercive lower bound: if `HasSubgradHolder ν Lν f g`, `0 < δ`, and
`holderQuadraticScale ν Lν δ ≤ Lhat`, then for all `x, y : H`,
`f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y`. -/
theorem cocoercive_lower (h : HasSubgradHolder ν Lν f g) {δ Lhat : ℝ} (hδ : 0 < δ)
    (hL : holderQuadraticScale ν Lν δ ≤ Lhat) (x y : H) :
    f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y := by
  have hL_nonneg : 0 ≤ Lhat :=
    (holderQuadraticScale_nonneg h.nu_nonneg h.nu_le_one h.nonneg hδ).trans hL
  rcases hL_nonneg.eq_or_lt with hL0 | hLpos
  · rw [← hL0, mul_zero, div_zero, add_zero]
    linarith [h.subgrad_le x y]
  · exact holder_cocoercive_lower_of_inexact_upper h.mem_subdifferential hLpos
      (h.inexact_quadratic_upper hδ hL) x y

/-- Inexact gradient-difference bound: if `HasSubgradHolder ν Lν f g`, `0 < δ`, and
`holderQuadraticScale ν Lν δ ≤ Lhat`, then for all `x, y : H`,
`‖g x - g y‖ ^ 2 / (2 * Lhat) - Lhat * ‖x - y‖ ^ 2 / 2 ≤ δ`. -/
theorem grad_norm_sub_sq_le (h : HasSubgradHolder ν Lν f g) {δ Lhat : ℝ} (hδ : 0 < δ)
    (hL : holderQuadraticScale ν Lν δ ≤ Lhat) (x y : H) :
    ‖g x - g y‖ ^ 2 / (2 * Lhat) - Lhat * ‖x - y‖ ^ 2 / 2 ≤ δ := by
  have hup := h.inexact_quadratic_upper hδ hL x y
  have hlow := h.cocoercive_lower hδ hL x y
  rw [norm_sub_rev y x] at hup
  linarith

end HasSubgradHolder

private lemma log_431_div_200_le : Real.log ((431 : ℝ) / 200) ≤ 331 / 431 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (331 : ℝ) / 431) (by norm_num) 6
  have hval : (431 : ℝ) / 200 ≤ ∑ i ∈ Finset.range 6, ((331 : ℝ) / 431) ^ i / i.factorial := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hval.trans hsum

private lemma exp_100_div_431_le : Real.exp ((100 : ℝ) / 431) ≤ 1262 / 1000 := by
  have hbd := Real.exp_bound' (x := (100 : ℝ) / 431) (by norm_num) (by norm_num)
    (n := 5) (by norm_num)
  have hval : (∑ m ∈ Finset.range 5, ((100 : ℝ) / 431) ^ m / m.factorial) +
      ((100 : ℝ) / 431) ^ 5 * ((5 : ℕ) + 1) / ((5 : ℕ).factorial * (5 : ℕ)) ≤ 1262 / 1000 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact hbd.trans hval

/-- Sharp numerical bound on the equivalence constant: for every `0 < ν`,
`((1 + ν) / (2 * ν)) ^ ν ≤ 1262 / 1000`. -/
theorem rpow_one_add_div_two_mul_le {ν : ℝ} (hν₀ : 0 < ν) :
    ((1 + ν) / (2 * ν)) ^ ν ≤ (1262 : ℝ) / 1000 := by
  have hbase_pos : 0 < (1 + ν) / (2 * ν) := div_pos (by linarith) (by linarith)
  set a : ℝ := (431 : ℝ) / 200
  have ha_pos : 0 < a := by norm_num [a]
  have hlog_div : Real.log (((1 + ν) / (2 * ν)) / a) ≤ ((1 + ν) / (2 * ν)) / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hbase_pos ha_pos)
  rw [Real.log_div hbase_pos.ne' ha_pos.ne'] at hlog_div
  have hmul : ν * Real.log ((1 + ν) / (2 * ν)) ≤
      ν * (Real.log a - 1 + 1 / (2 * a)) + 1 / (2 * a) := by
    have h1 := mul_le_mul_of_nonneg_left hlog_div hν₀.le
    have h2 : ν * (((1 + ν) / (2 * ν)) / a - 1) = ν * (1 / (2 * a) - 1) + 1 / (2 * a) := by
      field_simp [hν₀.ne', ha_pos.ne']; ring
    linarith
  have hcoeff : Real.log a - 1 + 1 / (2 * a) ≤ 0 := by
    have hlog_a : Real.log a ≤ 331 / 431 := log_431_div_200_le
    have hinv : 1 / (2 * a) = 100 / 431 := by norm_num [a]
    linarith
  have hnu_le : ν * Real.log ((1 + ν) / (2 * ν)) ≤ 100 / 431 := by
    have hterm : ν * (Real.log a - 1 + 1 / (2 * a)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hν₀.le hcoeff
    have hinv : 1 / (2 * a) = 100 / 431 := by norm_num [a]
    linarith
  rw [Real.rpow_def_of_pos hbase_pos, mul_comm]
  exact (Real.exp_le_exp.2 hnu_le).trans exp_100_div_431_le

/-- Converse direction on the open exponent range `0 < ν < 1`: if `f` and `g` satisfy the inexact
co-coercivity lower bound with `Lhat = holderQuadraticScale ν Lν δ` for every `δ > 0`, then
`‖g x - g y‖ ≤ ((1 + ν) / (2 * ν)) ^ ν * Lν * ‖x - y‖ ^ ν` for all `x, y : H`. -/
theorem holder_grad_of_cocoercive_lower_open {ν Lν : ℝ} {f : H → ℝ} {g : H → H}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (hLν : 0 < Lν)
    (hcoc : ∀ δ > 0, ∀ x y : H,
      f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * holderQuadraticScale ν Lν δ) - δ / 2 ≤ f y)
    (x y : H) :
    ‖g x - g y‖ ≤ ((1 + ν) / (2 * ν)) ^ ν * Lν * ‖x - y‖ ^ ν := by
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 < 1 - ν := by linarith
  set D : ℝ := ‖g x - g y‖
  have hD_nonneg : 0 ≤ D := norm_nonneg _
  rcases hD_nonneg.eq_or_lt with hD0 | hDpos
  · rw [← hD0]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (div_pos h1p (by linarith)).le _) hLν.le)
      (Real.rpow_nonneg (norm_nonneg _) _)
  · have hsymm : ∀ δ > 0, D ^ 2 / holderQuadraticScale ν Lν δ - δ ≤ ⟪g x - g y, x - y⟫_ℝ := by
      intro δ hδ
      have h1 := hcoc δ hδ x y
      have h2 := hcoc δ hδ y x
      rw [norm_sub_rev (g y) (g x)] at h2
      have hinner : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
        rw [← neg_sub x y, inner_neg_right, inner_sub_left]; ring
      have hhalf : D ^ 2 / (2 * holderQuadraticScale ν Lν δ) +
          D ^ 2 / (2 * holderQuadraticScale ν Lν δ) = D ^ 2 / holderQuadraticScale ν Lν δ := by
        ring
      change f x + ⟪g x, y - x⟫_ℝ + D ^ 2 / (2 * holderQuadraticScale ν Lν δ) - δ / 2 ≤ f y at h1
      change f y + ⟪g y, x - y⟫_ℝ + D ^ 2 / (2 * holderQuadraticScale ν Lν δ) - δ / 2 ≤ f x at h2
      linarith
    set c : ℝ := (1 - ν) / (1 + ν)
    have hc_pos : 0 < c := div_pos h1m h1p
    set B : ℝ := D ^ 2 / Lν ^ (2 / (1 + ν))
    have hB_pos : 0 < B := div_pos (sq_pos_of_pos hDpos) (Real.rpow_pos_of_pos hLν _)
    set δ₀ : ℝ := c * B ^ ((1 + ν) / (2 * ν))
    have hδ₀_pos : 0 < δ₀ := mul_pos hc_pos (Real.rpow_pos_of_pos hB_pos _)
    have hbase_eq : (1 - ν) / ((1 + ν) * δ₀) = B ^ (-((1 + ν) / (2 * ν))) := by
      have hstep1 : (1 - ν) / ((1 + ν) * δ₀) = c / δ₀ := by
        dsimp only [c]; rw [div_div]
      rw [hstep1]
      dsimp only [δ₀]
      rw [div_mul_eq_div_div, div_self hc_pos.ne', one_div, Real.rpow_neg hB_pos.le]
    have hscale_eq : holderQuadraticScale ν Lν δ₀ =
        D ^ (-(1 - ν) / ν) * Lν ^ (1 / ν) := by
      rw [holderQuadraticScale_def, hbase_eq, ← Real.rpow_mul hB_pos.le,
        show -((1 + ν) / (2 * ν)) * ((1 - ν) / (1 + ν)) = -(1 - ν) / (2 * ν) by
          field_simp [h1p.ne', hν₀.ne']]
      dsimp only [B]
      rw [Real.div_rpow (sq_nonneg D) (Real.rpow_pos_of_pos hLν _).le,
        ← Real.rpow_two D, ← Real.rpow_mul hDpos.le,
        show (2 : ℝ) * (-(1 - ν) / (2 * ν)) = -(1 - ν) / ν by field_simp [hν₀.ne'],
        ← Real.rpow_mul hLν.le,
        show 2 / (1 + ν) * (-(1 - ν) / (2 * ν)) = -(1 - ν) / ((1 + ν) * ν) by
          field_simp [h1p.ne', hν₀.ne']]
      rw [div_eq_mul_inv, ← Real.rpow_neg hLν.le, mul_assoc, ← Real.rpow_add hLν,
        show -(-(1 - ν) / ((1 + ν) * ν)) + 2 / (1 + ν) = 1 / ν by
          field_simp [h1p.ne', hν₀.ne']; ring]
    have hterm1 : D ^ 2 / holderQuadraticScale ν Lν δ₀ = Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) := by
      rw [hscale_eq, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hDpos.le, ← Real.rpow_neg hLν.le,
        ← Real.rpow_two D]
      calc
        D ^ (2 : ℝ) * (D ^ (-(-(1 - ν) / ν)) * Lν ^ (-(1 / ν))) =
            Lν ^ (-(1 / ν)) * (D ^ (2 : ℝ) * D ^ (-(-(1 - ν) / ν))) := by ring
        _ = Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) := by
          rw [← Real.rpow_add hDpos]
          congr 2
          field_simp [hν₀.ne']; ring
    have hterm2 : δ₀ = c * (Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν)) := by
      dsimp only [δ₀, B]
      rw [Real.div_rpow (sq_nonneg D) (Real.rpow_pos_of_pos hLν _).le,
        ← Real.rpow_two D, ← Real.rpow_mul hDpos.le,
        show (2 : ℝ) * ((1 + ν) / (2 * ν)) = 1 + 1 / ν by field_simp [hν₀.ne']; ring,
        ← Real.rpow_mul hLν.le,
        show 2 / (1 + ν) * ((1 + ν) / (2 * ν)) = 1 / ν by field_simp [h1p.ne', hν₀.ne'],
        div_eq_inv_mul, ← Real.rpow_neg hLν.le]
    have hdiff_eq : D ^ 2 / holderQuadraticScale ν Lν δ₀ - δ₀ =
        (2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) := by
      rw [hterm1, hterm2]
      have h1mc : 1 - c = 2 * ν / (1 + ν) := by
        dsimp only [c]; field_simp [h1p.ne']; ring
      calc
        Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) - c * (Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν)) =
            (1 - c) * (Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν)) := by ring
        _ = (2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) := by rw [h1mc]; ring
    have hcs : ⟪g x - g y, x - y⟫_ℝ ≤ D * ‖x - y‖ := real_inner_le_norm _ _
    have hineq : (2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 + 1 / ν) ≤ D * ‖x - y‖ := by
      linarith [hsymm δ₀ hδ₀_pos, hdiff_eq, hcs]
    have hD_split : D ^ (1 + 1 / ν) = D * D ^ (1 / ν) := by
      rw [Real.rpow_add hDpos, Real.rpow_one]
    rw [hD_split] at hineq
    have hdivD : (2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 / ν) ≤ ‖x - y‖ := by
      have h' : ((2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 / ν)) * D ≤ ‖x - y‖ * D := by
        linarith
      exact le_of_mul_le_mul_right h' hDpos
    have hD_pow : D ^ (1 / ν) ≤ ((1 + ν) / (2 * ν)) * Lν ^ (1 / ν) * ‖x - y‖ := by
      have hpos1 : 0 < (1 + ν) / (2 * ν) := div_pos h1p (by linarith)
      have hpos2 : 0 < Lν ^ (1 / ν) := Real.rpow_pos_of_pos hLν _
      have hmul := mul_le_mul_of_nonneg_left hdivD (mul_pos hpos1 hpos2).le
      have hcancel : ((1 + ν) / (2 * ν) * Lν ^ (1 / ν)) *
          ((2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 / ν)) = D ^ (1 / ν) := by
        have hLprod : Lν ^ (1 / ν) * Lν ^ (-(1 / ν)) = 1 := by
          rw [← Real.rpow_add hLν, add_neg_cancel, Real.rpow_zero]
        have hfr : ((1 + ν) / (2 * ν)) * (2 * ν / (1 + ν)) = 1 := by
          field_simp [h1p.ne', hν₀.ne']
        calc
          ((1 + ν) / (2 * ν) * Lν ^ (1 / ν)) *
              ((2 * ν / (1 + ν)) * Lν ^ (-(1 / ν)) * D ^ (1 / ν)) =
              (((1 + ν) / (2 * ν)) * (2 * ν / (1 + ν))) *
                (Lν ^ (1 / ν) * Lν ^ (-(1 / ν))) * D ^ (1 / ν) := by ring
          _ = D ^ (1 / ν) := by rw [hfr, hLprod, one_mul, one_mul]
      linarith
    have hrhs_nonneg : 0 ≤ ((1 + ν) / (2 * ν)) * Lν ^ (1 / ν) * ‖x - y‖ :=
      mul_nonneg (mul_nonneg (div_pos h1p (by linarith)).le (Real.rpow_nonneg hLν.le _))
        (norm_nonneg _)
    have hfinal := Real.rpow_le_rpow (Real.rpow_nonneg hDpos.le _) hD_pow hν₀.le
    rw [← Real.rpow_mul hDpos.le, one_div_mul_cancel hν₀.ne', Real.rpow_one,
      Real.mul_rpow (mul_nonneg (div_pos h1p (by linarith)).le (Real.rpow_nonneg hLν.le _))
        (norm_nonneg _),
      Real.mul_rpow (div_pos h1p (by linarith)).le (Real.rpow_nonneg hLν.le _),
      ← Real.rpow_mul hLν.le, one_div_mul_cancel hν₀.ne', Real.rpow_one] at hfinal
    exact hfinal

/-- Full converse direction across all `ν ∈ [0, 1]` and `0 ≤ Lν`: if `f` and `g` satisfy the
inexact co-coercivity lower bound for every `δ > 0` and `Lhat > 0` with
`holderQuadraticScale ν Lν δ ≤ Lhat`, then
`‖g x - g y‖ ≤ (1262 / 1000) * Lν * ‖x - y‖ ^ ν` for all `x, y : H`. -/
theorem holder_grad_of_cocoercive_lower {ν Lν : ℝ} {f : H → ℝ} {g : H → H}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hLν : 0 ≤ Lν)
    (hcoc : ∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
      ∀ x y : H, f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y)
    (x y : H) :
    ‖g x - g y‖ ≤ ((1262 : ℝ) / 1000) * Lν * ‖x - y‖ ^ ν := by
  have hsymm : ∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
      ‖g x - g y‖ ^ 2 / Lhat - δ ≤ ⟪g x - g y, x - y⟫_ℝ := by
    intro δ hδ Lhat hLhat hle
    have h1 := hcoc δ hδ Lhat hLhat hle x y
    have h2 := hcoc δ hδ Lhat hLhat hle y x
    rw [norm_sub_rev (g y) (g x)] at h2
    have hinner : ⟪g x, y - x⟫_ℝ + ⟪g y, x - y⟫_ℝ = -⟪g x - g y, x - y⟫_ℝ := by
      rw [← neg_sub x y, inner_neg_right, inner_sub_left]; ring
    have hhalf : ‖g x - g y‖ ^ 2 / (2 * Lhat) + ‖g x - g y‖ ^ 2 / (2 * Lhat) =
        ‖g x - g y‖ ^ 2 / Lhat := by ring
    linarith
  rcases hLν.eq_or_lt with rfl | hLν_pos
  · have hD0 : ‖g x - g y‖ = 0 := by
      by_contra hne
      have hDpos : 0 < ‖g x - g y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
      have hscale0 : holderQuadraticScale ν 0 1 = 0 := holderQuadraticScale_zero_const hν₀ 1
      let B : ℝ := max 1 (⟪g x - g y, x - y⟫_ℝ + 2)
      have hBpos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      let Lhat : ℝ := ‖g x - g y‖ ^ 2 / B
      have hLhat_pos : 0 < Lhat := div_pos (sq_pos_of_pos hDpos) hBpos
      have h := hsymm 1 zero_lt_one Lhat hLhat_pos (hscale0.symm ▸ hLhat_pos.le)
      have hdiv : ‖g x - g y‖ ^ 2 / Lhat = B := by
        dsimp only [Lhat]; field_simp [hDpos.ne', hBpos.ne']
      have hBge : ⟪g x - g y, x - y⟫_ℝ + 2 ≤ B := le_max_right _ _
      linarith
    rw [hD0, mul_zero, zero_mul]
  · rcases hν₀.eq_or_lt with rfl | hν_pos
    · rw [Real.rpow_zero, mul_one]
      have hcs : ⟪g x - g y, x - y⟫_ℝ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
      have hD_le : ‖g x - g y‖ ≤ Lν := by
        by_contra hgt
        push Not at hgt
        have hgap : 0 < ‖g x - g y‖ ^ 2 - Lν ^ 2 := by nlinarith
        let δ : ℝ := (‖g x - g y‖ * ‖x - y‖ + 1) * Lν ^ 2 / (‖g x - g y‖ ^ 2 - Lν ^ 2)
        have hnum_pos : 0 < ‖g x - g y‖ * ‖x - y‖ + 1 := by positivity
        have hδ_pos : 0 < δ := div_pos (mul_pos hnum_pos (sq_pos_of_pos hLν_pos)) hgap
        have hscale : holderQuadraticScale 0 Lν δ = Lν ^ 2 / δ := by
          rw [holderQuadraticScale_def]; norm_num; ring
        have hLhat_pos : 0 < Lν ^ 2 / δ := div_pos (sq_pos_of_pos hLν_pos) hδ_pos
        have h := hsymm δ hδ_pos (Lν ^ 2 / δ) hLhat_pos (le_of_eq hscale)
        have hsimp : ‖g x - g y‖ ^ 2 / (Lν ^ 2 / δ) - δ =
            δ * (‖g x - g y‖ ^ 2 - Lν ^ 2) / Lν ^ 2 := by
          field_simp [hLν_pos.ne', hδ_pos.ne']
        have hval : δ * (‖g x - g y‖ ^ 2 - Lν ^ 2) / Lν ^ 2 = ‖g x - g y‖ * ‖x - y‖ + 1 := by
          dsimp only [δ]; field_simp [hgap.ne', hLν_pos.ne']
        linarith
      linarith
    · rcases eq_or_lt_of_le hν₁ with rfl | hν_lt
      · rw [Real.rpow_one]
        have hcs : ⟪g x - g y, x - y⟫_ℝ ≤ ‖g x - g y‖ * ‖x - y‖ := real_inner_le_norm _ _
        have hD_le : ‖g x - g y‖ ≤ Lν * ‖x - y‖ := by
          by_contra hgt
          push Not at hgt
          have hDpos : 0 < ‖g x - g y‖ := lt_of_le_of_lt (mul_nonneg hLν_pos.le (norm_nonneg _)) hgt
          have hgap : 0 < ‖g x - g y‖ ^ 2 / Lν - ‖g x - g y‖ * ‖x - y‖ := by
            have h1 : Lν * (‖g x - g y‖ * ‖x - y‖) < ‖g x - g y‖ ^ 2 := by nlinarith
            have h2 := (lt_div_iff₀ hLν_pos).2
              (by linarith : ‖g x - g y‖ * ‖x - y‖ * Lν < ‖g x - g y‖ ^ 2)
            linarith
          let δ : ℝ := (‖g x - g y‖ ^ 2 / Lν - ‖g x - g y‖ * ‖x - y‖) / 2
          have hδ_pos : 0 < δ := half_pos hgap
          have h := hsymm δ hδ_pos Lν hLν_pos (by rw [holderQuadraticScale_one])
          dsimp only [δ] at h
          linarith
        have hrhs_nn : 0 ≤ Lν * ‖x - y‖ := mul_nonneg hLν_pos.le (norm_nonneg _)
        linarith
      · have hopen := holder_grad_of_cocoercive_lower_open hν_pos hν_lt hLν_pos
          (fun δ hδ u v ↦ hcoc δ hδ (holderQuadraticScale ν Lν δ)
            (holderQuadraticScale_pos hν₀ hν₁ hLν_pos hδ) le_rfl u v) x y
        have hc := rpow_one_add_div_two_mul_le hν_pos
        have hprod_nn : 0 ≤ Lν * ‖x - y‖ ^ ν :=
          mul_nonneg hLν_pos.le (Real.rpow_nonneg (norm_nonneg _) _)
        calc
          ‖g x - g y‖ ≤ ((1 + ν) / (2 * ν)) ^ ν * (Lν * ‖x - y‖ ^ ν) := by
            simpa [mul_assoc] using hopen
          _ ≤ ((1262 : ℝ) / 1000) * (Lν * ‖x - y‖ ^ ν) := mul_le_mul_of_nonneg_right hc hprod_nn
          _ = ((1262 : ℝ) / 1000) * Lν * ‖x - y‖ ^ ν := by ring

/-- Three-way equivalence (up to the absolute constant `1262 / 1000`) between `(ν, Lν)`-Hölder
continuous subgradients, Nesterov's inexact quadratic upper bound, and the inexact co-coercive
lower bound across all `0 ≤ ν ≤ 1` and `0 ≤ Lν`. -/
theorem holder_three_way_equivalence {ν Lν : ℝ} {f : H → ℝ} {g : H → H}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (hLν : 0 ≤ Lν)
    (hg : ∀ x : H, g x ∈ TauCeti.subdifferential (innerₗ H) (fun z ↦ (f z : EReal)) x) :
    ((∀ x y : H, ‖g x - g y‖ ≤ Lν * ‖x - y‖ ^ ν) →
      ∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
        ∀ x y : H, f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + δ / 2) ∧
    ((∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
        ∀ x y : H, f y - f x - ⟪g x, y - x⟫_ℝ ≤ (Lhat / 2) * ‖y - x‖ ^ 2 + δ / 2) →
      ∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
        ∀ x y : H, f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y) ∧
    ((∀ δ > 0, ∀ Lhat > 0, holderQuadraticScale ν Lν δ ≤ Lhat →
        ∀ x y : H, f x + ⟪g x, y - x⟫_ℝ + ‖g x - g y‖ ^ 2 / (2 * Lhat) - δ / 2 ≤ f y) →
      ∀ x y : H, ‖g x - g y‖ ≤ ((1262 : ℝ) / 1000) * Lν * ‖x - y‖ ^ ν) :=
  ⟨fun hhold _ hδ _ _ hL x y ↦
      HasSubgradHolder.inexact_quadratic_upper ⟨hν₀, hν₁, hLν, hg, hhold⟩ hδ hL x y,
    fun hup δ hδ Lhat hLhat hL x y ↦
      holder_cocoercive_lower_of_inexact_upper hg hLhat (hup δ hδ Lhat hLhat hL) x y,
    fun hcoc x y ↦
      holder_grad_of_cocoercive_lower hν₀ hν₁ hLν hcoc x y⟩

end CocoercivityAndEquivalence

/-! ### Initial quadratic-root local smoothness estimator -/

section LocalLipInit

variable {H : Type*} [NormedAddCommGroup H]

/-- Initial quadratic-root local smoothness estimator given accuracy `ε`, two points `x₀, x₁ : H`,
and subgradient oracle `g : H → H`:
`(Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) - ε / 4) / ‖x₁ - x₀‖ ^ 2`. -/
def holderLocalLipInit (ε : ℝ) (x₀ x₁ : H) (g : H → H) : ℝ :=
  (Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) - ε / 4) / ‖x₁ - x₀‖ ^ 2

/-- Definitional unfolding of `holderLocalLipInit`. -/
theorem holderLocalLipInit_def (ε : ℝ) (x₀ x₁ : H) (g : H → H) :
    holderLocalLipInit ε x₀ x₁ g =
      (Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) - ε / 4) /
        ‖x₁ - x₀‖ ^ 2 := rfl

/-- Nonnegativity of `holderLocalLipInit ε x₀ x₁ g` for all `ε : ℝ` and `x₀, x₁ : H`. -/
theorem holderLocalLipInit_nonneg (ε : ℝ) (x₀ x₁ : H) (g : H → H) :
    0 ≤ holderLocalLipInit ε x₀ x₁ g := by
  rw [holderLocalLipInit_def]
  have hle : ε / 4 ≤ Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) := by
    calc
      ε / 4 ≤ |ε / 4| := le_abs_self _
      _ = Real.sqrt ((ε / 4) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖x₁ - x₀‖, sq_nonneg ‖g x₁ - g x₀‖])
  exact div_nonneg (sub_nonneg.2 hle) (sq_nonneg _)

/-- When `g x₁ = g x₀` and `0 ≤ ε`, `holderLocalLipInit ε x₀ x₁ g = 0`. -/
theorem holderLocalLipInit_eq_zero_of_grad_eq {ε : ℝ} (hε : 0 ≤ ε) {x₀ x₁ : H} {g : H → H}
    (hg : g x₁ = g x₀) : holderLocalLipInit ε x₀ x₁ g = 0 := by
  rw [holderLocalLipInit_def, hg, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, zero_add,
    Real.sqrt_sq (by linarith), sub_self, zero_div]

/-- Defining quadratic identity of `holderLocalLipInit`: whenever `x₁ ≠ x₀`,
`L₁ ^ 2 * ‖x₁ - x₀‖ ^ 2 + (ε / 2) * L₁ = ‖g x₁ - g x₀‖ ^ 2`, where
`L₁ = holderLocalLipInit ε x₀ x₁ g`. -/
theorem holderLocalLipInit_quad_eq (ε : ℝ) {x₀ x₁ : H} (hx : x₁ ≠ x₀) (g : H → H) :
    holderLocalLipInit ε x₀ x₁ g ^ 2 * ‖x₁ - x₀‖ ^ 2 +
        (ε / 2) * holderLocalLipInit ε x₀ x₁ g =
      ‖g x₁ - g x₀‖ ^ 2 := by
  have hdx : ‖x₁ - x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
  have hrad : 0 ≤ ‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2 := by positivity
  set s : ℝ := Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2)
  have hs2 : s ^ 2 = ‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2 := Real.sq_sqrt hrad
  rw [holderLocalLipInit_def]
  change ((s - ε / 4) / ‖x₁ - x₀‖ ^ 2) ^ 2 * ‖x₁ - x₀‖ ^ 2 +
      (ε / 2) * ((s - ε / 4) / ‖x₁ - x₀‖ ^ 2) = ‖g x₁ - g x₀‖ ^ 2
  have hnum : (s - ε / 4) ^ 2 + (ε / 2) * (s - ε / 4) = ‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 := by
    nlinarith [hs2]
  calc
    ((s - ε / 4) / ‖x₁ - x₀‖ ^ 2) ^ 2 * ‖x₁ - x₀‖ ^ 2 +
        (ε / 2) * ((s - ε / 4) / ‖x₁ - x₀‖ ^ 2) =
        ((s - ε / 4) ^ 2 + (ε / 2) * (s - ε / 4)) / ‖x₁ - x₀‖ ^ 2 := by
      field_simp [hdx]
    _ = (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2) / ‖x₁ - x₀‖ ^ 2 := by rw [hnum]
    _ = ‖g x₁ - g x₀‖ ^ 2 := mul_div_cancel_left₀ _ hdx

/-- Key quadratic inequality satisfied by `holderLocalLipInit`: for `0 < ε`,
`‖g x₁ - g x₀‖ ^ 2 / L₁ ≤ L₁ * ‖x₁ - x₀‖ ^ 2 + ε / 2` where `L₁ = holderLocalLipInit ε x₀ x₁ g`.
(When `L₁ = 0`, the left-hand side is `0` by division totalization.) -/
theorem norm_grad_sub_sq_div_holderLocalLipInit_le {ε : ℝ} (hε : 0 < ε) (x₀ x₁ : H) (g : H → H) :
    ‖g x₁ - g x₀‖ ^ 2 / holderLocalLipInit ε x₀ x₁ g ≤
      holderLocalLipInit ε x₀ x₁ g * ‖x₁ - x₀‖ ^ 2 + ε / 2 := by
  set L₁ : ℝ := holderLocalLipInit ε x₀ x₁ g
  have hL₁_nn : 0 ≤ L₁ := holderLocalLipInit_nonneg ε x₀ x₁ g
  rcases hL₁_nn.eq_or_lt with hL0 | hLpos
  · rw [← hL0, div_zero, zero_mul, zero_add]; linarith
  · have hx : x₁ ≠ x₀ := by
      intro heq
      have h0 : L₁ = 0 := by simp [L₁, holderLocalLipInit_def, heq]
      linarith
    have hquad := holderLocalLipInit_quad_eq ε hx g
    rw [div_le_iff₀ hLpos]
    linarith

/-- Monotonicity comparison for `holderLocalLipInit`: if `0 < Lhat` satisfies
`‖g x₁ - g x₀‖ ^ 2 / (2 * Lhat) - Lhat * ‖x₁ - x₀‖ ^ 2 / 2 ≤ ε / 4`, then
`holderLocalLipInit ε x₀ x₁ g ≤ Lhat`. -/
theorem holderLocalLipInit_le_of_grad_bound {ε Lhat : ℝ} (hLhat : 0 < Lhat) {x₀ x₁ : H} {g : H → H}
    (hbd : ‖g x₁ - g x₀‖ ^ 2 / (2 * Lhat) - Lhat * ‖x₁ - x₀‖ ^ 2 / 2 ≤ ε / 4) :
    holderLocalLipInit ε x₀ x₁ g ≤ Lhat := by
  by_cases hx : x₁ = x₀
  · rw [holderLocalLipInit_def, hx, sub_self, norm_zero, zero_pow two_ne_zero, div_zero]
    exact hLhat.le
  · have hdx_pos : 0 < ‖x₁ - x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hx))
    have hmul : ‖g x₁ - g x₀‖ ^ 2 ≤ Lhat ^ 2 * ‖x₁ - x₀‖ ^ 2 + (ε / 2) * Lhat := by
      have h2L : 0 < 2 * Lhat := by linarith
      have h1 : ‖g x₁ - g x₀‖ ^ 2 / (2 * Lhat) ≤ Lhat * ‖x₁ - x₀‖ ^ 2 / 2 + ε / 4 := by linarith
      have h2 := (div_le_iff₀ h2L).1 h1
      linarith
    have hrad : ‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2 ≤
        (Lhat * ‖x₁ - x₀‖ ^ 2 + ε / 4) ^ 2 := by
      have h3 := mul_le_mul_of_nonneg_left hmul hdx_pos.le
      nlinarith
    have hsqrt : Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) ≤
        Lhat * ‖x₁ - x₀‖ ^ 2 + ε / 4 := by
      calc
        Real.sqrt (‖x₁ - x₀‖ ^ 2 * ‖g x₁ - g x₀‖ ^ 2 + (ε / 4) ^ 2) ≤
            Real.sqrt ((Lhat * ‖x₁ - x₀‖ ^ 2 + ε / 4) ^ 2) := Real.sqrt_le_sqrt hrad
        _ = |Lhat * ‖x₁ - x₀‖ ^ 2 + ε / 4| := Real.sqrt_sq_eq_abs _
        _ = Lhat * ‖x₁ - x₀‖ ^ 2 + ε / 4 := by
          apply abs_of_nonneg
          have h2L : 0 < 2 * Lhat := by linarith
          have hnn : 0 ≤ ‖g x₁ - g x₀‖ ^ 2 / (2 * Lhat) := div_nonneg (sq_nonneg _) h2L.le
          have h4 : 0 ≤ Lhat * ‖x₁ - x₀‖ ^ 2 / 2 + ε / 4 := by linarith
          nlinarith [mul_pos hLhat hdx_pos]
    rw [holderLocalLipInit_def, div_le_iff₀ hdx_pos]
    linarith

/-- Under `HasSubgradHolder ν Lν f g` and `0 < ε`, the initial quadratic-root local smoothness
estimator is bounded above by `holderQuadraticScale ν Lν (ε / 4)`. -/
theorem HasSubgradHolder.holderLocalLipInit_le [InnerProductSpace ℝ H] {ν Lν ε : ℝ} {f : H → ℝ}
    {g : H → H} (h : HasSubgradHolder ν Lν f g) (hε : 0 < ε) (x₀ x₁ : H) :
    holderLocalLipInit ε x₀ x₁ g ≤ holderQuadraticScale ν Lν (ε / 4) := by
  have hε4 : 0 < ε / 4 := by linarith
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hg : g x₁ = g x₀ := by
      have hb := h.norm_grad_sub_le x₁ x₀
      rw [← hL0, zero_mul] at hb
      exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm hb (norm_nonneg _)))
    rw [holderLocalLipInit_eq_zero_of_grad_eq hε.le hg, ← hL0,
      holderQuadraticScale_zero_const h.nu_nonneg]
  · have hscale_pos : 0 < holderQuadraticScale ν Lν (ε / 4) :=
      holderQuadraticScale_pos h.nu_nonneg h.nu_le_one hLpos hε4
    exact holderLocalLipInit_le_of_grad_bound hscale_pos
      (h.grad_norm_sub_sq_le hε4 le_rfl x₁ x₀)

/-- Upper bound removing the `(1 - ν) / (1 + ν)` factor from `holderQuadraticScale`: for
`0 ≤ ν ≤ 1`, `0 ≤ Lν`, and `0 < δ`,
`holderQuadraticScale ν Lν δ ≤ (1 / δ) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`. -/
theorem holderQuadraticScale_le_rpow_mul {ν Lν δ : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hLν : 0 ≤ Lν) (hδ : 0 < δ) :
    holderQuadraticScale ν Lν δ ≤ (1 / δ) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  rw [holderQuadraticScale_def]
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 ≤ 1 - ν := sub_nonneg.2 hν₁
  have hfrac : (1 - ν) / ((1 + ν) * δ) ≤ 1 / δ := by
    rw [div_le_div_iff₀ (mul_pos h1p hδ) hδ]
    nlinarith
  have hpow := Real.rpow_le_rpow (div_nonneg h1m (mul_pos h1p hδ).le) hfrac (div_nonneg h1m h1p.le)
  exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hLν _)

/-- Explicit constant-factor bound for `holderQuadraticScale ν Lν (ε / 4)`: for `0 ≤ ν ≤ 1`,
`0 ≤ Lν`, and `0 < ε`,
`holderQuadraticScale ν Lν (ε / 4) ≤ 4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν))`. -/
theorem holderQuadraticScale_div_four_le {ν Lν ε : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hLν : 0 ≤ Lν) (hε : 0 < ε) :
    holderQuadraticScale ν Lν (ε / 4) ≤
      4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
  have hε4 : 0 < ε / 4 := by linarith
  have h1p : 0 < 1 + ν := by linarith
  have h1m : 0 ≤ 1 - ν := sub_nonneg.2 hν₁
  have hexp_le : (1 - ν) / (1 + ν) ≤ 1 := (div_le_one h1p).2 (by linarith)
  have h4pow : (4 : ℝ) ^ ((1 - ν) / (1 + ν)) ≤ 4 := by
    calc
      (4 : ℝ) ^ ((1 - ν) / (1 + ν)) ≤ (4 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
      _ = 4 := Real.rpow_one 4
  have hsplit : (1 / (ε / 4)) ^ ((1 - ν) / (1 + ν)) =
      (4 : ℝ) ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) := by
    rw [show 1 / (ε / 4) = 4 * (1 / ε) by field_simp [hε.ne'],
      Real.mul_rpow (by norm_num) (div_pos one_pos hε).le]
  calc
    holderQuadraticScale ν Lν (ε / 4) ≤
        (1 / (ε / 4)) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
      holderQuadraticScale_le_rpow_mul hν₀ hν₁ hLν hε4
    _ = (4 : ℝ) ^ ((1 - ν) / (1 + ν)) * (1 / ε) ^ ((1 - ν) / (1 + ν)) *
          Lν ^ (2 / (1 + ν)) := by rw [hsplit]
    _ ≤ 4 * (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) := by
      have hnn : 0 ≤ (1 / ε) ^ ((1 - ν) / (1 + ν)) * Lν ^ (2 / (1 + ν)) :=
        mul_nonneg (Real.rpow_nonneg (div_pos one_pos hε).le _) (Real.rpow_nonneg hLν _)
      have hm := mul_le_mul_of_nonneg_right h4pow hnn
      linarith

end LocalLipInit

end Papers.arxiv_2310_10082

end

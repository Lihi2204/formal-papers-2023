/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.InexactProximal

/-!
# Quantitative Distance, Subgradient, and Objective Bounds for Inexact Inertial Proximal Steps

Quantitative preliminary bounds for the inexact inertial proximal-gradient subproblem in Appendix
A.1 of Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence
framework with application to inertial inexact forward--backward methods*, Computational
Optimization and Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean
axioms:
1. **Contraction factor $\theta(\tau)$**: `inexactTheta`, positivity, bound `≤ 1`, and `τ = 0`.
2. **Squared-distance bounds**: `inexact_dist_exact_sq_le`, `inexact_dist_approx_exact_sq_le`, and
   `inexact_dist_approx_sq_le`.
3. **Subgradient norm bounds**: `exactInertialSubgrad`, `subgradBoundP`, `subgradBoundQ`,
   `toDual_exactInertialSubgrad_mem_limitingSubdiff`, `norm_exactInertialSubgrad_le_add`, and
   `norm_exactInertialSubgrad_le_sqrt_add`.
4. **Two-sided objective comparison**: `crucialConstC`, `crucialConstD`, `crucialConstBarC`,
   `crucialConstBarD`, `toReal_erealCompositeObj_exactInertialProx_ge`,
   `erealCompositeObj_exactInertialProx_ge`, `toReal_erealCompositeObj_exactInertialProx_le`, and
   `erealCompositeObj_exactInertialProx_le`.

## Main declarations
- `inexactTheta`, `inexactTheta_eq_inv_sq`, `inexactTheta_pos`, `inexactTheta_le_one`,
  `inexactTheta_zero`, `inexact_dist_exact_sq_le`, `inexact_dist_approx_exact_sq_le`,
  `inexact_dist_approx_sq_le`.
- `subgradBoundP`, `subgradBoundQ`, `exactInertialSubgrad`,
  `toDual_exactInertialSubgrad_mem_limitingSubdiff`, `norm_exactInertialSubgrad_le_add`,
  `norm_exactInertialSubgrad_le_sqrt_add`.
- `crucialConstC`, `crucialConstD`, `crucialConstBarC`, `crucialConstBarD`,
  `toReal_erealCompositeObj_exactInertialProx_ge`, `erealCompositeObj_exactInertialProx_ge`,
  `toReal_erealCompositeObj_exactInertialProx_le`, `erealCompositeObj_exactInertialProx_le`.

## Source correspondence
Anchored to `Section_convergence_COAP.tex` (`arXiv:2302.07545v1`,
Appendix A.1, lines 2–152):
- `Section_convergence_COAP.tex:4–20`:
  `inexactTheta`, `inexactTheta_def`, `inexactTheta_eq_inv_sq`, `inexactTheta_pos`,
  `inexactTheta_le_one`, `inexactTheta_zero`, `inexact_dist_exact_sq_le`,
  `inexact_dist_approx_exact_sq_le`, `inexact_dist_approx_sq_le`.
- `Section_convergence_COAP.tex:22–50`: `subgradBoundP`,
  `subgradBoundP_def`, `subgradBoundP_pos`, `subgradBoundQ`, `subgradBoundQ_def`,
  `subgradBoundQ_pos`, `exactInertialSubgrad`, `exactInertialSubgrad_def`,
  `toDual_exactInertialSubgrad_mem_limitingSubdiff`, `norm_exactInertialSubgrad_le_add`,
  `norm_exactInertialSubgrad_le_sqrt_add`.
- `Section_convergence_COAP.tex:53–151` (, `\eqref{crucialine1}`,
  `\eqref{inef2}`): `crucialConstC`, `crucialConstC_def`, `crucialConstC_nonneg`, `crucialConstD`,
  `crucialConstD_def`, `crucialConstD_nonneg`, `crucialConstBarC`, `crucialConstBarC_def`,
  `crucialConstBarC_nonneg`, `crucialConstBarD`, `crucialConstBarD_def`,
  `crucialConstBarD_nonneg`, `toReal_erealCompositeObj_exactInertialProx_ge`,
  `erealCompositeObj_exactInertialProx_ge`, `toReal_erealCompositeObj_exactInertialProx_le`,
  `erealCompositeObj_exactInertialProx_le`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Contraction Factor `inexactTheta` and Squared-Distance Bounds -/
section DistanceBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Contraction factor $\theta(\tau) = 2 / (\sqrt{2 + \tau} + \sqrt{\tau})^2$ for $\tau \ge 0$. -/
noncomputable def inexactTheta (τ : ℝ) : ℝ := 2 / (Real.sqrt (2 + τ) + Real.sqrt τ) ^ 2
theorem inexactTheta_def (τ : ℝ) :
    inexactTheta τ = 2 / (Real.sqrt (2 + τ) + Real.sqrt τ) ^ 2 := rfl

/-- At exact evaluation ($\tau = 0$), `inexactTheta 0 = 1`. -/
@[simp] theorem inexactTheta_zero : inexactTheta 0 = 1 := by
  rw [inexactTheta_def, add_zero, Real.sqrt_zero, add_zero, Real.sq_sqrt (by norm_num), div_self]
  norm_num

/-- Reciprocal square-root representation
$\theta(\tau) = 1 / (\sqrt{1 + \tau / 2} + \sqrt{\tau / 2})^2$ for `0 ≤ τ`. -/
theorem inexactTheta_eq_inv_sq {τ : ℝ} (hτ : 0 ≤ τ) :
    inexactTheta τ = 1 / (Real.sqrt (1 + τ / 2) + Real.sqrt (τ / 2)) ^ 2 := by
  have hs1 : Real.sqrt (2 + τ) = Real.sqrt 2 * Real.sqrt (1 + τ / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hs2 : Real.sqrt τ = Real.sqrt 2 * Real.sqrt (τ / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; ring
  have hden_sq : (Real.sqrt (2 + τ) + Real.sqrt τ) ^ 2 =
      2 * (Real.sqrt (1 + τ / 2) + Real.sqrt (τ / 2)) ^ 2 := by
    rw [hs1, hs2, ← mul_add, mul_pow, Real.sq_sqrt (by norm_num)]
  have hpos : 0 < (Real.sqrt (1 + τ / 2) + Real.sqrt (τ / 2)) ^ 2 := by
    have : 0 < Real.sqrt (1 + τ / 2) := Real.sqrt_pos.2 (by linarith)
    positivity
  rw [inexactTheta_def, hden_sq]; field_simp [hpos.ne']

/-- Strict positivity `0 < inexactTheta τ` for `0 ≤ τ`. -/
theorem inexactTheta_pos {τ : ℝ} (hτ : 0 ≤ τ) : 0 < inexactTheta τ := by
  rw [inexactTheta_eq_inv_sq hτ]
  have : 0 < Real.sqrt (1 + τ / 2) := Real.sqrt_pos.2 (by linarith)
  positivity

/-- Upper bound `inexactTheta τ ≤ 1` for `0 ≤ τ`. -/
theorem inexactTheta_le_one {τ : ℝ} (hτ : 0 ≤ τ) : inexactTheta τ ≤ 1 := by
  rw [inexactTheta_eq_inv_sq hτ]
  have h1 : 1 ≤ Real.sqrt (1 + τ / 2) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : (1 : ℝ) ≤ 1 + τ / 2)
  have hbase : 1 ≤ Real.sqrt (1 + τ / 2) + Real.sqrt (τ / 2) :=
    by linarith [Real.sqrt_nonneg (τ / 2)]
  exact div_le_one_of_le₀ (by nlinarith) (by positivity)

/-- **Squared distance from `exactInertialProx` to `x`**:
$\frac{1}{2\alpha}\|\hat{y} - x\|^2 \le \left(1 + \frac{\tau}{2}\right)(-h(\tilde{y}; x, s))$. -/
theorem inexact_dist_exact_sq_le {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) {x s y_tilde : H}
    (hx : x ∈ effectiveDomain f₁) (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    1 / (2 * α) * ‖exactInertialProx f₀ f₁ α β x s - x‖ ^ 2 ≤
      (1 + τ / 2) * -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal := by
  have hqg := toReal_inertialSubproblem_exactInertialProx_add_norm_sq_le f₀ β hf₁ hα x s hx
  rw [inertialSubproblem_self f₀ α β s (hf₁.ne_bot x) hx, EReal.toReal_zero,
    norm_sub_rev x (exactInertialProx f₀ f₁ α β x s)] at hqg
  linarith [hy.2]

/-- **Squared distance between `y_tilde` and `exactInertialProx`**:
$\frac{1}{2\alpha}\|\tilde{y} - \hat{y}\|^2 \le \frac{\tau}{2}(-h(\tilde{y}; x, s))$. -/
theorem inexact_dist_approx_exact_sq_le {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) {x s y_tilde : H}
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    1 / (2 * α) * ‖y_tilde - exactInertialProx f₀ f₁ α β x s‖ ^ 2 ≤
      (τ / 2) * -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal := by
  linarith [toReal_inertialSubproblem_exactInertialProx_add_norm_sq_le f₀ β hf₁ hα x s hy.1, hy.2]

/-- **Squared distance from `y_tilde` to `x`**:
$\frac{\theta(\tau)}{2\alpha}\|\tilde{y} - x\|^2 \le -h(\tilde{y}; x, s)$. -/
theorem inexact_dist_approx_sq_le {f₀ : H → ℝ} {f₁ : H → EReal} {α β τ : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hα : 0 < α) (hτ : 0 ≤ τ) {x s y_tilde : H}
    (hx : x ∈ effectiveDomain f₁) (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    inexactTheta τ / (2 * α) * ‖y_tilde - x‖ ^ 2 ≤
      -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal := by
  set y_hat := exactInertialProx f₀ f₁ α β x s
  set nh : ℝ := -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  have hnh : 0 ≤ nh := neg_nonneg.2
    (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy)
  set S : ℝ := Real.sqrt (1 + τ / 2) + Real.sqrt (τ / 2)
  have hS_pos : 0 < S := by
    have : 0 < Real.sqrt (1 + τ / 2) := Real.sqrt_pos.2 (by linarith)
    linarith [Real.sqrt_nonneg (τ / 2)]
  have hr1 : Real.sqrt (1 / (2 * α)) * ‖y_hat - x‖ ≤ Real.sqrt (1 + τ / 2) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg (y_hat - x)), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (inexact_dist_exact_sq_le hf₁ hα hx hy)
  have hr2 : Real.sqrt (1 / (2 * α)) * ‖y_tilde - y_hat‖ ≤ Real.sqrt (τ / 2) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg (y_tilde - y_hat)), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt (inexact_dist_approx_exact_sq_le hf₁ hα hy)
  have htri : ‖y_tilde - x‖ ≤ ‖y_tilde - y_hat‖ + ‖y_hat - x‖ := by
    simpa [sub_add_sub_cancel] using norm_add_le (y_tilde - y_hat) (y_hat - x)
  have hroot : Real.sqrt (1 / (2 * α)) * ‖y_tilde - x‖ ≤ S * Real.sqrt nh :=
    (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)).trans
      ((mul_add _ _ _).trans_le ((add_le_add hr2 hr1).trans_eq (by dsimp only [S]; ring)))
  have hsq := pow_le_pow_left₀ (by positivity) hroot 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hnh] at hsq
  rw [inexactTheta_eq_inv_sq hτ]
  have hmul_inv := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / S ^ 2)
  calc (1 / S ^ 2) / (2 * α) * ‖y_tilde - x‖ ^ 2
      = 1 / S ^ 2 * (1 / (2 * α) * ‖y_tilde - x‖ ^ 2) := by ring
    _ ≤ 1 / S ^ 2 * (S ^ 2 * nh) := hmul_inv
    _ = nh := by field_simp [hS_pos.ne']
end DistanceBounds

/-! ### Composite Subgradient Construction and Norm Bounds at `exactInertialProx` -/
section SubgradientBounds
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Subgradient norm constant $p = \max(1 / \alpha_{\min} + L, \beta_{\max} / \alpha_{\min})$. -/
noncomputable def subgradBoundP (L α_min β_max : ℝ) : ℝ := max (1 / α_min + L) (β_max / α_min)
theorem subgradBoundP_def (L α_min β_max : ℝ) :
    subgradBoundP L α_min β_max = max (1 / α_min + L) (β_max / α_min) := rfl
/-- Strict positivity `0 < subgradBoundP L α_min β_max` when `0 < L` and `0 < α_min`. -/
theorem subgradBoundP_pos {L α_min β_max : ℝ} (hL : 0 < L) (hα_min : 0 < α_min) :
    0 < subgradBoundP L α_min β_max :=
  lt_of_lt_of_le (by positivity : 0 < 1 / α_min + L) (le_max_left _ _)

/-- Subgradient norm constant $q = p \max\bigl(\sqrt{2\alpha_{\max}(1 + \tau / 2)}, 1\bigr)$. -/
noncomputable def subgradBoundQ (L α_min α_max β_max τ : ℝ) : ℝ :=
  subgradBoundP L α_min β_max * max (Real.sqrt (2 * α_max * (1 + τ / 2))) 1
theorem subgradBoundQ_def (L α_min α_max β_max τ : ℝ) :
    subgradBoundQ L α_min α_max β_max τ =
      subgradBoundP L α_min β_max * max (Real.sqrt (2 * α_max * (1 + τ / 2))) 1 := rfl
/-- Strict positivity `0 < subgradBoundQ L α_min α_max β_max τ` when `0 < L` and `0 < α_min`. -/
theorem subgradBoundQ_pos {L α_min α_max β_max τ : ℝ} (hL : 0 < L) (hα_min : 0 < α_min) :
    0 < subgradBoundQ L α_min α_max β_max τ :=
  mul_pos (subgradBoundP_pos hL hα_min) (lt_of_lt_of_le one_pos (le_max_right _ _))

/-- Canonical composite subgradient vector
$\hat{v} = \nabla f_0(\hat{y}) - \nabla f_0(x) - \frac{1}{\alpha}(\hat{y} - x) +
\frac{\beta}{\alpha}(x - s)$ at `exactInertialProx`. -/
noncomputable def exactInertialSubgrad (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s : H) : H :=
  gradient f₀ (exactInertialProx f₀ f₁ α β x s) - gradient f₀ x -
    (1 / α) • (exactInertialProx f₀ f₁ α β x s - x) + (β / α) • (x - s)
theorem exactInertialSubgrad_def (f₀ : H → ℝ) (f₁ : H → EReal) (α β : ℝ) (x s : H) :
    exactInertialSubgrad f₀ f₁ α β x s =
      gradient f₀ (exactInertialProx f₀ f₁ α β x s) - gradient f₀ x -
        (1 / α) • (exactInertialProx f₀ f₁ α β x s - x) + (β / α) • (x - s) := rfl

/-- Membership `toDual ℝ H (exactInertialSubgrad f₀ f₁ α β x s) ∈ limitingSubdiff (f₀ + f₁) ŷ`. -/
theorem toDual_exactInertialSubgrad_mem_limitingSubdiff {f₀ : H → ℝ} {f₁ : H → EReal}
    {Ω₀ : Set H} {α β : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hα : 0 < α) (x s : H) :
    InnerProductSpace.toDual ℝ H (exactInertialSubgrad f₀ f₁ α β x s) ∈
      limitingSubdiff (TauCeti.erealCompositeObj f₀ f₁) (exactInertialProx f₀ f₁ α β x s) := by
  rw [toDual_mem_limitingSubdiff_erealCompositeObj_iff hf₁ hsm]
  have hmem := (eq_exactInertialProx_iff_mem_subdifferential_f₁ (f₀ := f₀) (β := β) hf₁ hα x s
    (y := exactInertialProx f₀ f₁ α β x s)).1 rfl
  have hvec : exactInertialSubgrad f₀ f₁ α β x s -
      gradient f₀ (exactInertialProx f₀ f₁ α β x s) =
      -(1 / α) • (exactInertialProx f₀ f₁ α β x s - x + α • gradient f₀ x - β • (x - s)) := by
    rw [exactInertialSubgrad_def, neg_smul,
      smul_sub (1 / α) (_ + _) (β • (x - s)), smul_add (1 / α), smul_smul, smul_smul,
      one_div_mul_cancel hα.ne', one_smul, one_div_mul_eq_div]
    abel
  rwa [hvec]

/-- First norm bound $\|\hat{v}\| \le p(\|\hat{y} - x\| + \|x - s\|)$. -/
theorem norm_exactInertialSubgrad_le_add {f₀ : H → ℝ} {f₁ : H → EReal} {L α α_min β β_max : ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max)
    {x : H} (s : H) (hx : x ∈ effectiveDomain f₁) :
    ‖exactInertialSubgrad f₀ f₁ α β x s‖ ≤
      subgradBoundP L α_min β_max * (‖exactInertialProx f₀ f₁ α β x s - x‖ + ‖x - s‖) := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  set y_hat := exactInertialProx f₀ f₁ α β x s
  have hy_dom : y_hat ∈ effectiveDomain f₁ :=
    exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s
  have htri1 : ‖exactInertialSubgrad f₀ f₁ α β x s‖ ≤
      ‖gradient f₀ y_hat - gradient f₀ x‖ + ‖(1 / α) • (y_hat - x)‖ + ‖(β / α) • (x - s)‖ := by
    rw [exactInertialSubgrad_def]
    exact (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  have hlg : ‖gradient f₀ y_hat - gradient f₀ x‖ ≤ L * ‖y_hat - x‖ := hlip.2 y_hat hy_dom x hx
  have hn1 : ‖(1 / α) • (y_hat - x)‖ ≤ (1 / α_min) * ‖y_hat - x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hα_min hα_lo) (norm_nonneg _)
  have hn2 : ‖(β / α) • (x - s)‖ ≤ (β_max / α_min) * ‖x - s‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ_lo hα.le)]
    exact mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left hβ_lo hα_min hα_lo).trans
        (div_le_div_of_nonneg_right hβ_hi hα_min.le)) (norm_nonneg _)
  calc ‖exactInertialSubgrad f₀ f₁ α β x s‖
      ≤ L * ‖y_hat - x‖ + (1 / α_min) * ‖y_hat - x‖ + (β_max / α_min) * ‖x - s‖ := by linarith
    _ = (1 / α_min + L) * ‖y_hat - x‖ + (β_max / α_min) * ‖x - s‖ := by ring
    _ ≤ subgradBoundP L α_min β_max * ‖y_hat - x‖ + subgradBoundP L α_min β_max * ‖x - s‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = subgradBoundP L α_min β_max * (‖y_hat - x‖ + ‖x - s‖) := by ring

/-- Second norm bound $\|\hat{v}\| \le q(\sqrt{-h(\tilde{y}; x, s)} + \|x - s\|)$. -/
theorem norm_exactInertialSubgrad_le_sqrt_add {f₀ : H → ℝ} {f₁ : H → EReal}
    {L α α_min α_max β β_max τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hα_min : 0 < α_min) (hα_lo : α_min ≤ α)
    (hα_hi : α ≤ α_max) (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    ‖exactInertialSubgrad f₀ f₁ α β x s‖ ≤
      subgradBoundQ L α_min α_max β_max τ *
        (Real.sqrt (-(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal) + ‖x - s‖) := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_hi
  set y_hat := exactInertialProx f₀ f₁ α β x s
  set nh : ℝ := -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  have hnh : 0 ≤ nh := neg_nonneg.2
    (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy)
  have hsq : ‖y_hat - x‖ ^ 2 ≤ (2 * α_max * (1 + τ / 2)) * nh := by
    have hmul := mul_le_mul_of_nonneg_left (inexact_dist_exact_sq_le hf₁ hα hx hy)
      (by positivity : 0 ≤ 2 * α)
    have hlhs : 2 * α * (1 / (2 * α) * ‖y_hat - x‖ ^ 2) = ‖y_hat - x‖ ^ 2 := by
      field_simp [hα.ne']
    have h2 : 2 * α * ((1 + τ / 2) * nh) ≤ 2 * α_max * ((1 + τ / 2) * nh) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    dsimp only [y_hat, nh] at *; linarith
  have hnorm_y : ‖y_hat - x‖ ≤ Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg (y_hat - x)), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hsq
  set M : ℝ := max (Real.sqrt (2 * α_max * (1 + τ / 2))) 1
  have hsum : ‖y_hat - x‖ + ‖x - s‖ ≤ M * (Real.sqrt nh + ‖x - s‖) := calc
    ‖y_hat - x‖ + ‖x - s‖
      ≤ Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt nh + 1 * ‖x - s‖ := by linarith
    _ ≤ M * Real.sqrt nh + M * ‖x - s‖ := add_le_add
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    _ = M * (Real.sqrt nh + ‖x - s‖) := by ring
  have hp_pos := subgradBoundP_pos (β_max := β_max) hlip.1 hα_min
  exact (norm_exactInertialSubgrad_le_add hf₁ hlip hα_min hα_lo hβ_lo hβ_hi s hx).trans
    ((mul_le_mul_of_nonneg_left hsum hp_pos.le).trans_eq (by rw [subgradBoundQ_def]; ring))
end SubgradientBounds

/-! ### Two-Sided Composite Objective Bounds at `exactInertialProx` -/

section ObjectiveComparison
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Lower-comparison constant
$c = L\alpha_{\max}\sqrt{2\tau(1 + \tau/2)} + \frac{\alpha_{\max}}{\alpha_{\min}}
\sqrt{\frac{2\tau}{\theta(\tau)}} + \frac{\alpha_{\max}\tau}{\alpha_{\min}} +
\frac{L\alpha_{\max}\tau}{2} + \frac{\tau}{2} +
\frac{\beta_{\max}\alpha_{\max}\tau}{2\alpha_{\min}}$. -/
noncomputable def crucialConstC (L α_min α_max β_max τ : ℝ) : ℝ :=
  L * α_max * Real.sqrt (2 * τ * (1 + τ / 2)) +
    (α_max / α_min) * Real.sqrt (2 * τ / inexactTheta τ) +
    α_max * τ / α_min + L * α_max * τ / 2 + τ / 2 + β_max * α_max * τ / (2 * α_min)
theorem crucialConstC_def (L α_min α_max β_max τ : ℝ) :
    crucialConstC L α_min α_max β_max τ =
      L * α_max * Real.sqrt (2 * τ * (1 + τ / 2)) +
        (α_max / α_min) * Real.sqrt (2 * τ / inexactTheta τ) +
        α_max * τ / α_min + L * α_max * τ / 2 + τ / 2 + β_max * α_max * τ / (2 * α_min) := rfl
/-- Nonnegativity of `crucialConstC` for valid step-size and Lipschitz bounds. -/
theorem crucialConstC_nonneg {L α_min α_max β_max τ : ℝ} (hL : 0 ≤ L) (hα_min : 0 < α_min)
    (hα_max : 0 ≤ α_max) (hβ_max : 0 ≤ β_max) (hτ : 0 ≤ τ) :
    0 ≤ crucialConstC L α_min α_max β_max τ := by
  rw [crucialConstC_def]; positivity

/-- Lower-comparison inertial constant $d = \beta_{\max} / (2\alpha_{\min})$. -/
noncomputable def crucialConstD (α_min β_max : ℝ) : ℝ := β_max / (2 * α_min)
theorem crucialConstD_def (α_min β_max : ℝ) :
    crucialConstD α_min β_max = β_max / (2 * α_min) := rfl
/-- Nonnegativity of `crucialConstD`. -/
theorem crucialConstD_nonneg {α_min β_max : ℝ} (hα_min : 0 < α_min) (hβ_max : 0 ≤ β_max) :
    0 ≤ crucialConstD α_min β_max := by
  rw [crucialConstD_def]; positivity

/-- Upper-comparison constant $\bar{c} = (L\alpha_{\max} + \beta_{\max})(1 + \tau / 2)$. -/
noncomputable def crucialConstBarC (L α_max β_max τ : ℝ) : ℝ :=
  (L * α_max + β_max) * (1 + τ / 2)
theorem crucialConstBarC_def (L α_max β_max τ : ℝ) :
    crucialConstBarC L α_max β_max τ = (L * α_max + β_max) * (1 + τ / 2) := rfl
/-- Nonnegativity of `crucialConstBarC`. -/
theorem crucialConstBarC_nonneg {L α_max β_max τ : ℝ} (hL : 0 ≤ L) (hα_max : 0 ≤ α_max)
    (hβ_max : 0 ≤ β_max) (hτ : 0 ≤ τ) : 0 ≤ crucialConstBarC L α_max β_max τ := by
  rw [crucialConstBarC_def]; exact mul_nonneg (by positivity) (by linarith)

/-- Upper-comparison inertial constant $\bar{d} = \beta_{\max} / (2\alpha_{\min})$. -/
noncomputable def crucialConstBarD (α_min β_max : ℝ) : ℝ := β_max / (2 * α_min)
theorem crucialConstBarD_def (α_min β_max : ℝ) :
    crucialConstBarD α_min β_max = β_max / (2 * α_min) := rfl
/-- Nonnegativity of `crucialConstBarD`. -/
theorem crucialConstBarD_nonneg {α_min β_max : ℝ} (hα_min : 0 < α_min) (hβ_max : 0 ≤ β_max) :
    0 ≤ crucialConstBarD α_min β_max := by
  rw [crucialConstBarD_def]; positivity

/-- **Lower comparison of `TauCeti.erealCompositeObj` at `exactInertialProx` (real form)**:
$f(\hat{y}) \ge f(\tilde{y}) + c \, h(\tilde{y}; x, s) - d \|x - s\|^2$. -/
theorem toReal_erealCompositeObj_exactInertialProx_ge {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L α α_min α_max β β_max τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    (TauCeti.erealCompositeObj f₀ f₁ y_tilde).toReal +
        crucialConstC L α_min α_max β_max τ * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal -
        crucialConstD α_min β_max * ‖x - s‖ ^ 2 ≤
      (TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s)).toReal := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hα_max : 0 < α_max := lt_of_lt_of_le hα hα_hi
  have hL : 0 < L := hlip.1
  set y_hat := exactInertialProx f₀ f₁ α β x s
  have hy_hat_dom : y_hat ∈ effectiveDomain f₁ :=
    exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s
  set nh : ℝ := -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  have hnh : 0 ≤ nh := neg_nonneg.2
    (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy)
  have hcomp : ∀ u ∈ effectiveDomain f₁,
      (TauCeti.erealCompositeObj f₀ f₁ u).toReal = f₀ u + (f₁ u).toReal := fun u hu ↦ by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot u) hu, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  rw [hcomp y_tilde hy.1, hcomp y_hat hy_hat_dom]
  have hdesc := descent_lemma_on_effectiveDomain hf₁ hsm hlip hy_hat_dom hy.1
  have hy_ineq := hy.2
  rw [toReal_inertialSubproblem f₀ α β x s (hf₁.ne_bot y_tilde) hy.1,
    toReal_inertialSubproblem f₀ α β x s (hf₁.ne_bot y_hat) hy_hat_dom] at hy_ineq
  have hquad_id : ‖y_hat - x‖ ^ 2 - ‖y_tilde - x‖ ^ 2 =
      2 * ⟪y_tilde - x, y_hat - y_tilde⟫ + ‖y_hat - y_tilde‖ ^ 2 := by
    rw [(by abel : y_hat - x = (y_tilde - x) + (y_hat - y_tilde)), norm_add_sq_real]; ring
  have hlin_id : ⟪gradient f₀ x - (β / α) • (x - s), y_hat - x⟫ -
      ⟪gradient f₀ x - (β / α) • (x - s), y_tilde - x⟫ =
      ⟪gradient f₀ x, y_hat - y_tilde⟫ - (β / α) * ⟪y_hat - y_tilde, x - s⟫ := by
    rw [← inner_sub_right, (by abel : (y_hat - x) - (y_tilde - x) = y_hat - y_tilde),
      inner_sub_left, real_inner_smul_left, real_inner_comm (x - s) (y_hat - y_tilde)]
  have hf1_ge : (f₁ y_tilde).toReal - ⟪gradient f₀ x, y_hat - y_tilde⟫ +
      (β / α) * ⟪y_hat - y_tilde, x - s⟫ - (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ -
      1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2 - (τ / 2) * nh ≤ (f₁ y_hat).toReal := by
    have hq_div : 1 / (2 * α) * ‖y_hat - x‖ ^ 2 - 1 / (2 * α) * ‖y_tilde - x‖ ^ 2 =
        (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ + 1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2 := calc
      1 / (2 * α) * ‖y_hat - x‖ ^ 2 - 1 / (2 * α) * ‖y_tilde - x‖ ^ 2
        = 1 / (2 * α) * (‖y_hat - x‖ ^ 2 - ‖y_tilde - x‖ ^ 2) := by ring
      _ = 1 / (2 * α) * (2 * ⟪y_tilde - x, y_hat - y_tilde⟫ + ‖y_hat - y_tilde‖ ^ 2) :=
          congrArg (1 / (2 * α) * ·) hquad_id
      _ = (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ + 1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2 := by
          field_simp [hα.ne']
    have hnh_eq : -(τ / 2) * ((f₁ y_tilde).toReal - (f₁ x).toReal +
        ⟪gradient f₀ x - (β / α) • (x - s), y_tilde - x⟫ + 1 / (2 * α) * ‖y_tilde - x‖ ^ 2) =
        (τ / 2) * nh := by
      dsimp only [nh]; rw [toReal_inertialSubproblem f₀ α β x s (hf₁.ne_bot y_tilde) hy.1]; ring
    rw [hnh_eq] at hy_ineq; linarith
  have hsum_f : f₀ y_tilde + (f₁ y_tilde).toReal -
      ⟪gradient f₀ x - gradient f₀ y_hat, y_hat - y_tilde⟫ +
      (β / α) * ⟪y_hat - y_tilde, x - s⟫ - (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ -
      1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2 - L / 2 * ‖y_hat - y_tilde‖ ^ 2 - (τ / 2) * nh ≤
      f₀ y_hat + (f₁ y_hat).toReal := by
    have hg_comb : ⟪gradient f₀ y_hat, y_tilde - y_hat⟫ + ⟪gradient f₀ x, y_hat - y_tilde⟫ =
        ⟪gradient f₀ x - gradient f₀ y_hat, y_hat - y_tilde⟫ := by
      rw [(by abel : y_tilde - y_hat = -(y_hat - y_tilde)), inner_neg_right, inner_sub_left]; ring
    rw [norm_sub_rev y_tilde y_hat] at hdesc; linarith
  have hd1 : ‖y_hat - x‖ ^ 2 ≤ 2 * α_max * (1 + τ / 2) * nh := by
    have hm := mul_le_mul_of_nonneg_left (inexact_dist_exact_sq_le hf₁ hα hx hy)
      (by positivity : 0 ≤ 2 * α)
    have hl : 2 * α * (1 / (2 * α) * ‖y_hat - x‖ ^ 2) = ‖y_hat - x‖ ^ 2 := by field_simp [hα.ne']
    have hr : 2 * α * ((1 + τ / 2) * nh) ≤ 2 * α_max * (1 + τ / 2) * nh :=
      (mul_le_mul_of_nonneg_right (by linarith : 2 * α ≤ 2 * α_max) (by positivity)).trans_eq
        (by ring)
    dsimp only [y_hat, nh] at *; linarith
  have hd2 : ‖y_hat - y_tilde‖ ^ 2 ≤ α_max * τ * nh := by
    have hm := mul_le_mul_of_nonneg_left (inexact_dist_approx_exact_sq_le hf₁ hα hy)
      (by positivity : 0 ≤ 2 * α)
    rw [norm_sub_rev y_tilde y_hat] at hm
    have hl : 2 * α * (1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2) = ‖y_hat - y_tilde‖ ^ 2 := by
      field_simp [hα.ne']
    have hr : 2 * α * ((τ / 2) * nh) ≤ α_max * τ * nh := by nlinarith
    dsimp only [y_hat, nh] at *; linarith
  have hθ_pos : 0 < inexactTheta τ := inexactTheta_pos hτ
  have hd3 : ‖y_tilde - x‖ ^ 2 ≤ 2 * α_max / inexactTheta τ * nh := by
    have hm := mul_le_mul_of_nonneg_left (inexact_dist_approx_sq_le hf₁ hα hτ hx hy)
      (by positivity : 0 ≤ 2 * α / inexactTheta τ)
    have hl : 2 * α / inexactTheta τ * (inexactTheta τ / (2 * α) * ‖y_tilde - x‖ ^ 2) =
        ‖y_tilde - x‖ ^ 2 := by field_simp [hα.ne', hθ_pos.ne']
    have hr : 2 * α / inexactTheta τ * nh ≤ 2 * α_max / inexactTheta τ * nh :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) hθ_pos.le) hnh
    dsimp only [nh] at *; linarith
  have hnorm1 : ‖y_hat - x‖ ≤ Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hd1
  have hnorm2 : ‖y_hat - y_tilde‖ ≤ Real.sqrt (α_max * τ) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hd2
  have hnorm3 : ‖y_tilde - x‖ ≤ Real.sqrt (2 * α_max / inexactTheta τ) * Real.sqrt nh := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hd3
  have hnh_sq : Real.sqrt nh * Real.sqrt nh = nh := Real.mul_self_sqrt hnh
  have hterm_a : ⟪gradient f₀ x - gradient f₀ y_hat, y_hat - y_tilde⟫ ≤
      L * α_max * Real.sqrt (2 * τ * (1 + τ / 2)) * nh := by
    have hcs := (real_inner_le_norm (gradient f₀ x - gradient f₀ y_hat) (y_hat - y_tilde)).trans
      (mul_le_mul_of_nonneg_right (hlip.2 x hx y_hat hy_hat_dom) (norm_nonneg (y_hat - y_tilde)))
    rw [norm_sub_rev x y_hat] at hcs
    have hsq_id : Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt (α_max * τ) =
        α_max * Real.sqrt (2 * τ * (1 + τ / 2)) := by
      rw [← Real.sqrt_mul (by positivity),
        (by ring : 2 * α_max * (1 + τ / 2) * (α_max * τ) = α_max ^ 2 * (2 * τ * (1 + τ / 2))),
        Real.sqrt_mul (by positivity), Real.sqrt_sq hα_max.le]
    have hL_pr := mul_le_mul_of_nonneg_left
      (mul_le_mul hnorm1 hnorm2 (norm_nonneg _) (by positivity)) hL.le
    calc ⟪gradient f₀ x - gradient f₀ y_hat, y_hat - y_tilde⟫
        ≤ L * ‖y_hat - x‖ * ‖y_hat - y_tilde‖ := hcs
      _ = L * (‖y_hat - x‖ * ‖y_hat - y_tilde‖) := by ring
      _ ≤ L * ((Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt nh) *
            (Real.sqrt (α_max * τ) * Real.sqrt nh)) := hL_pr
      _ = L * (Real.sqrt (2 * α_max * (1 + τ / 2)) * Real.sqrt (α_max * τ)) *
            (Real.sqrt nh * Real.sqrt nh) := by ring
      _ = L * α_max * Real.sqrt (2 * τ * (1 + τ / 2)) * nh := by rw [hsq_id, hnh_sq]; ring
  have hterm_b : (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ ≤
      (α_max / α_min) * Real.sqrt (2 * τ / inexactTheta τ) * nh := by
    have hcs : (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫ ≤
        (1 / α_min) * (‖y_tilde - x‖ * ‖y_hat - y_tilde‖) :=
      (mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hα_min hα_lo) (by positivity))
    have hsq_id : Real.sqrt (2 * α_max / inexactTheta τ) * Real.sqrt (α_max * τ) =
        α_max * Real.sqrt (2 * τ / inexactTheta τ) := by
      have hid : 2 * α_max / inexactTheta τ * (α_max * τ) =
          α_max ^ 2 * (2 * τ / inexactTheta τ) := by field_simp [hθ_pos.ne']
      rw [← Real.sqrt_mul (by positivity), hid, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hα_max.le]
    have hpr := mul_le_mul_of_nonneg_left
      (mul_le_mul hnorm3 hnorm2 (norm_nonneg _) (by positivity)) (by positivity : 0 ≤ 1 / α_min)
    calc (1 / α) * ⟪y_tilde - x, y_hat - y_tilde⟫
        ≤ (1 / α_min) * (‖y_tilde - x‖ * ‖y_hat - y_tilde‖) := hcs
      _ ≤ (1 / α_min) * ((Real.sqrt (2 * α_max / inexactTheta τ) * Real.sqrt nh) *
            (Real.sqrt (α_max * τ) * Real.sqrt nh)) := hpr
      _ = (1 / α_min) * (Real.sqrt (2 * α_max / inexactTheta τ) * Real.sqrt (α_max * τ)) *
            (Real.sqrt nh * Real.sqrt nh) := by ring
      _ = (α_max / α_min) * Real.sqrt (2 * τ / inexactTheta τ) * nh := by
            rw [hsq_id, hnh_sq]; ring
  have hterm_c : 1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2 ≤ (α_max * τ / α_min) * nh := calc
    1 / (2 * α) * ‖y_hat - y_tilde‖ ^ 2
      ≤ 1 / (2 * α_min) * (α_max * τ * nh) := mul_le_mul
          (one_div_le_one_div_of_le (by positivity) (by linarith)) hd2 (sq_nonneg _)
          (by positivity)
    _ = (α_max * τ / (2 * α_min)) * nh := by ring
    _ ≤ (α_max * τ / α_min) * nh := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left (by positivity) hα_min (by linarith)) hnh
  have hterm_d : L / 2 * ‖y_hat - y_tilde‖ ^ 2 ≤ (L * α_max * τ / 2) * nh :=
    (mul_le_mul_of_nonneg_left hd2 (by positivity)).trans_eq (by ring)
  have hterm_e : -(β_max * α_max * τ / (2 * α_min)) * nh -
      crucialConstD α_min β_max * ‖x - s‖ ^ 2 ≤ (β / α) * ⟪y_hat - y_tilde, x - s⟫ := by
    have hyoung : -2 * ⟪y_hat - y_tilde, x - s⟫ ≤ ‖y_hat - y_tilde‖ ^ 2 + ‖x - s‖ ^ 2 := by
      have := norm_add_sq_real (y_hat - y_tilde) (x - s)
      nlinarith [sq_nonneg ‖(y_hat - y_tilde) + (x - s)‖]
    have hm := mul_le_mul_of_nonneg_left hyoung (by positivity : 0 ≤ β / (2 * α))
    have h1_id : β / (2 * α) * (-2 * ⟪y_hat - y_tilde, x - s⟫) =
        -((β / α) * ⟪y_hat - y_tilde, x - s⟫) := by field_simp [hα.ne']
    have h1 : -(β / (2 * α)) * (‖y_hat - y_tilde‖ ^ 2 + ‖x - s‖ ^ 2) ≤
        (β / α) * ⟪y_hat - y_tilde, x - s⟫ := by linarith
    have hdiv : β / (2 * α) ≤ β_max / (2 * α_min) :=
      (div_le_div_of_nonneg_left hβ_lo (by positivity) (by linarith)).trans
        (div_le_div_of_nonneg_right hβ_hi (by positivity))
    have h2 : β / (2 * α) * (‖y_hat - y_tilde‖ ^ 2 + ‖x - s‖ ^ 2) ≤
        β_max / (2 * α_min) * (α_max * τ * nh + ‖x - s‖ ^ 2) :=
      mul_le_mul hdiv (add_le_add_left hd2 _) (by positivity) (div_nonneg (hβ_lo.trans hβ_hi)
        (by positivity))
    rw [crucialConstD_def]
    linarith [(by ring : -(β_max * α_max * τ / (2 * α_min)) * nh -
      β_max / (2 * α_min) * ‖x - s‖ ^ 2 =
      -(β_max / (2 * α_min) * (α_max * τ * nh + ‖x - s‖ ^ 2)))]
  have hc_expand : crucialConstC L α_min α_max β_max τ *
      (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal =
      -(L * α_max * Real.sqrt (2 * τ * (1 + τ / 2)) * nh +
        (α_max / α_min) * Real.sqrt (2 * τ / inexactTheta τ) * nh +
        (α_max * τ / α_min) * nh + (L * α_max * τ / 2) * nh + (τ / 2) * nh +
        (β_max * α_max * τ / (2 * α_min)) * nh) := by
    rw [crucialConstC_def]; dsimp only [nh]; ring
  rw [hc_expand]; linarith

/-- **Lower comparison of `TauCeti.erealCompositeObj` at `exactInertialProx` (`EReal` form)**. -/
theorem erealCompositeObj_exactInertialProx_ge {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L α α_min α_max β β_max τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    TauCeti.erealCompositeObj f₀ f₁ y_tilde +
        ((crucialConstC L α_min α_max β_max τ *
          (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal -
          crucialConstD α_min β_max * ‖x - s‖ ^ 2 : ℝ) : EReal) ≤
      TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s) := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hy_hat_dom := exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s
  have hbot_t := TauCeti.erealCompositeObj_ne_bot (f := f₀) hf₁.ne_bot y_tilde
  have htop_t : TauCeti.erealCompositeObj f₀ f₁ y_tilde ≠ ⊤ := by
    rw [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]; exact hy.1
  have hbot_h := TauCeti.erealCompositeObj_ne_bot (f := f₀) hf₁.ne_bot
    (exactInertialProx f₀ f₁ α β x s)
  have htop_h : TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s) ≠ ⊤ := by
    rwa [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]
  rw [← EReal.coe_toReal htop_t hbot_t, ← EReal.coe_toReal htop_h hbot_h, ← EReal.coe_add,
    EReal.coe_le_coe_iff, ← add_sub_assoc]
  exact toReal_erealCompositeObj_exactInertialProx_ge hf₁ hsm hlip hα_min hα_lo hα_hi hβ_lo hβ_hi
    hτ hx hy

/-- **Upper comparison of `TauCeti.erealCompositeObj` at `exactInertialProx` (real form)**:
$f(\hat{y}) \le f(x) - \bar{c} \, h(\tilde{y}; x, s) + \bar{d} \|x - s\|^2$. -/
theorem toReal_erealCompositeObj_exactInertialProx_le {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L α α_min α_max β β_max τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    (TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s)).toReal ≤
      (TauCeti.erealCompositeObj f₀ f₁ x).toReal -
        crucialConstBarC L α_max β_max τ * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal +
        crucialConstBarD α_min β_max * ‖x - s‖ ^ 2 := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hL : 0 < L := hlip.1
  set y_hat := exactInertialProx f₀ f₁ α β x s
  have hy_hat_dom : y_hat ∈ effectiveDomain f₁ :=
    exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s
  set nh : ℝ := -(inertialSubproblem f₀ f₁ α β x s y_tilde).toReal
  have hcomp : ∀ u ∈ effectiveDomain f₁,
      (TauCeti.erealCompositeObj f₀ f₁ u).toReal = f₀ u + (f₁ u).toReal := fun u hu ↦ by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot u) hu, EReal.toReal_coe,
      TauCeti.compositeObj_def]
  rw [hcomp y_hat hy_hat_dom, hcomp x hx]
  have hdesc := descent_lemma_on_effectiveDomain hf₁ hsm hlip hx hy_hat_dom
  have hh_nonpos := toReal_inertialSubproblem_exactInertialProx_nonpos f₀ β hf₁ hα s hx
  have hh_eq := toReal_inertialSubproblem f₀ α β x s (hf₁.ne_bot y_hat) hy_hat_dom
  have hinner_split : ⟪gradient f₀ x, y_hat - x⟫ =
      ⟪gradient f₀ x - (β / α) • (x - s), y_hat - x⟫ + (β / α) * ⟪x - s, y_hat - x⟫ := by
    rw [inner_sub_left, real_inner_smul_left]; ring
  have hyoung : (β / α) * ⟪x - s, y_hat - x⟫ ≤
      β / (2 * α) * (‖x - s‖ ^ 2 + ‖y_hat - x‖ ^ 2) := by
    have h1 : 2 * ⟪x - s, y_hat - x⟫ ≤ ‖x - s‖ ^ 2 + ‖y_hat - x‖ ^ 2 := by
      have := norm_sub_sq_real (x - s) (y_hat - x)
      nlinarith [sq_nonneg ‖(x - s) - (y_hat - x)‖]
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ β / (2 * α))
    have hid : β / (2 * α) * (2 * ⟪x - s, y_hat - x⟫) = (β / α) * ⟪x - s, y_hat - x⟫ := by
      field_simp [hα.ne']
    linarith
  have hstep1 : f₀ y_hat + (f₁ y_hat).toReal ≤ f₀ x + (f₁ x).toReal +
      (L / 2 + β / (2 * α)) * ‖y_hat - x‖ ^ 2 + β / (2 * α) * ‖x - s‖ ^ 2 := by
    have hnn : 0 ≤ 1 / (2 * α) * ‖y_hat - x‖ ^ 2 := by positivity
    dsimp only [y_hat] at *; linarith
  have hd1 := inexact_dist_exact_sq_le hf₁ hα hx hy
  have hcoeff_y : (L / 2 + β / (2 * α)) * ‖y_hat - x‖ ^ 2 ≤
      crucialConstBarC L α_max β_max τ * nh := by
    have hm := mul_le_mul_of_nonneg_left hd1 (by positivity : 0 ≤ (L + β / α) * α)
    have hlhs : (L + β / α) * α * (1 / (2 * α) * ‖y_hat - x‖ ^ 2) =
        (L / 2 + β / (2 * α)) * ‖y_hat - x‖ ^ 2 := by field_simp [hα.ne']
    have hfac : (L + β / α) * α ≤ L * α_max + β_max := by
      have h1 : L * α ≤ L * α_max := mul_le_mul_of_nonneg_left hα_hi hL.le
      have h2 : β / α * α = β := div_mul_cancel₀ β hα.ne'
      linarith
    have hrhs : (L + β / α) * α * ((1 + τ / 2) * nh) ≤
        crucialConstBarC L α_max β_max τ * nh := by
      rw [crucialConstBarC_def]
      have hnh_nn : 0 ≤ (1 + τ / 2) * nh :=
        mul_nonneg (by linarith) (neg_nonneg.2
          (toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁ hα hτ hx hy))
      exact (mul_le_mul_of_nonneg_right hfac hnh_nn).trans_eq (by ring)
    dsimp only [y_hat, nh] at *; linarith
  have hcoeff_s : β / (2 * α) * ‖x - s‖ ^ 2 ≤ crucialConstBarD α_min β_max * ‖x - s‖ ^ 2 := by
    rw [crucialConstBarD_def]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (div_le_div_of_nonneg_left hβ_lo (by positivity) (by linarith)).trans
      (div_le_div_of_nonneg_right hβ_hi (by positivity))
  have hbar_eq : -crucialConstBarC L α_max β_max τ *
      (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal =
      crucialConstBarC L α_max β_max τ * nh := by dsimp only [nh]; ring
  linarith

/-- **Upper comparison of `TauCeti.erealCompositeObj` at `exactInertialProx` (`EReal` form)**. -/
theorem erealCompositeObj_exactInertialProx_le {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L α α_min α_max β β_max τ : ℝ} (hf₁ : IsProperClosedConvex f₁)
    (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hα_min : 0 < α_min) (hα_lo : α_min ≤ α) (hα_hi : α ≤ α_max)
    (hβ_lo : 0 ≤ β) (hβ_hi : β ≤ β_max) (hτ : 0 ≤ τ)
    {x s y_tilde : H} (hx : x ∈ effectiveDomain f₁)
    (hy : IsInexactInertialProx f₀ f₁ α β τ x s y_tilde) :
    TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s) ≤
      TauCeti.erealCompositeObj f₀ f₁ x +
        ((-crucialConstBarC L α_max β_max τ * (inertialSubproblem f₀ f₁ α β x s y_tilde).toReal +
          crucialConstBarD α_min β_max * ‖x - s‖ ^ 2 : ℝ) : EReal) := by
  have hα : 0 < α := lt_of_lt_of_le hα_min hα_lo
  have hy_hat_dom := exactInertialProx_mem_effectiveDomain f₀ β hf₁ hα x s
  have hbot_h := TauCeti.erealCompositeObj_ne_bot (f := f₀) hf₁.ne_bot
    (exactInertialProx f₀ f₁ α β x s)
  have htop_h : TauCeti.erealCompositeObj f₀ f₁ (exactInertialProx f₀ f₁ α β x s) ≠ ⊤ := by
    rwa [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]
  have hbot_x := TauCeti.erealCompositeObj_ne_bot (f := f₀) hf₁.ne_bot x
  have htop_x : TauCeti.erealCompositeObj f₀ f₁ x ≠ ⊤ := by
    rwa [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]
  rw [← EReal.coe_toReal htop_h hbot_h, ← EReal.coe_toReal htop_x hbot_x, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hle := toReal_erealCompositeObj_exactInertialProx_le hf₁ hsm hlip hα_min hα_lo hα_hi hβ_lo
    hβ_hi hτ hx hy
  linarith
end ObjectiveComparison
end Papers.arxiv_2302_07545

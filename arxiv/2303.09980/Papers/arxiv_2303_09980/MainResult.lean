module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Karapetyants, "A fast continuous
   time approach for non-smooth convex optimization using Tikhonov regularization technique",
   arXiv:2303.09980 (v1), https://arxiv.org/abs/2303.09980. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09980.Preparatory

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Main Lyapunov Estimates and Convergence Theorem for `arXiv:2303.09980v1`

This module formalizes Section 3 (main Lyapunov energy differential and integral inequalities,
Moreau envelope and objective value error bounds, and strong trajectory convergence to the
minimal-norm global minimizer) from Mikhail Karapetyants, *"A fast continuous time approach for
non-smooth convex optimization using Tikhonov regularization technique"* (`arXiv:2303.09980v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.eventually_lyapunov_assumption_three`: automatic eventual validity of
  the fourth parameter condition `\eqref{assumption_3}` from `\eqref{assumption_0}`, `0 < β`,
  `0 ≤ λ'`, and `ε(t) → 0`.
* `Papers.arxiv_2303_09980.ae_lyapunovEnergy_deriv_le`: almost-everywhere Lyapunov energy
  differential inequality `\eqref{final_form}` on `[t₁, +∞)`.
* `Papers.arxiv_2303_09980.lyapunov_energy_and_gradient_estimates`: main integral gradient and
  integrating-factor Lyapunov energy estimates on `[t₁, +∞)`.
* `Papers.arxiv_2303_09980.moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy`: pointwise
  Moreau envelope, proximal objective, proximal displacement, and Tikhonov minimizer distance
  bounds controlled by `lyapunovEnergy`.
* `Papers.arxiv_2303_09980.tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero`:
  strong convergence `x(t) → minNormMinimizer Φ` under `ε(t) → 0`, `λ(t) ε(t) → 0`, and
  `E(t) / ε(t) → 0`.
* `Papers.arxiv_2303_09980.convergence_and_bounds_of_lyapunovEnergy`: combined `[t₀, +∞)` error
  bounds and strong convergence implication for trajectories in terms of `lyapunovEnergy`.
* `Papers.arxiv_2303_09980.counterexample_theorem6_without_prod_tendsto_zero`: concrete scalar
  counterexample showing that `lim_{t → +∞} E(t) / ε(t) = 0` alone does not imply
  `x(t) → minNormMinimizer Φ` without `\eqref{A_0}` (`lim_{t → +∞} λ(t) ε(t) = 0`).

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 3 (`L424–663`) and Section 5.1 (`L912`), Theorem 5 (`\label{Main}`,
  `\eqref{assumption_0}`–`\eqref{assumption_3}`, `\eqref{final_form}`):
  `eventually_lyapunov_assumption_three`, `ae_lyapunovEnergy_deriv_le`,
  `lyapunov_energy_and_gradient_estimates`. Note that `ae_lyapunovEnergy_deriv_le` and
  `lyapunov_energy_and_gradient_estimates` generalize Theorem 5 by omitting the redundant
  hypotheses `\eqref{A_0}` (since `\eqref{T_0}` `‖x_{ε(t), λ(t)}‖ ≤ ‖x*‖` holds pointwise without
  `\eqref{A_0}`) and `\eqref{assumption_3}` (which holds automatically for large `t`).
* Section 3 (`L667–722`), Theorem 6:
  `moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy`,
  `tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero`,
  `convergence_and_bounds_of_lyapunovEnergy` (generalizing the four pointwise bounds from
  solutions of `\eqref{Syst_0}` to arbitrary curves `x : ℝ → H`).

## Formalization Notes

See `README.md#formalization-notes` for full details:

1. **Theorem 6 (`\label{CR}`, `L683`, `L720`)**: The proof of the final strong convergence clause
   invokes `\eqref{t_0}` (`lim_{t → +∞} ‖x_{ε(t), λ(t)} - x*‖ = 0` from Lemma 3), which requires
   `\eqref{A_0}` (`lim_{t → +∞} λ(t) ε(t) = 0`), omitted from the statement of Theorem 6. We
   include `Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)` in
   `tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero` and certify its necessity via
   `counterexample_theorem6_without_prod_tendsto_zero`.
2. **Proof-level factor-of-2 repair in Theorem 5 (`L583`, `L605`, `L623`)**: Combining
   `((γ / a + γ - α) √ε / 2) ‖ẋ‖²` (`L575`) with `-(ε' / (2 ε)) ‖ẋ‖² = (-ε' / ε^{3/2}) (√ε / 2)
   ‖ẋ‖²` (`L583`) yields coefficient `γ / a + γ - α - ε' / ε^{3/2} = 2 (d/dt)(1 / √ε) +
   γ (a + 1) / a - α` rather than `(d/dt)(1 / √ε) + γ (a + 1) / a - α` (`L623`), while on `L502`
   strong convexity gives `+(ε / 2) ‖x - x_ε‖²` inside the negative-factor bracket (canceling
   `-(ε / 2) ‖x - x_ε‖²` from `L507`, an even tighter bound since `ε' ≤ 0`). Using asymmetric
   Young weights `a₁ = (3 / 2) a` and `a₂ = (1 / 2) a` (`a₁ + a₂ = 2 a`) with `θ`-weighted
   Cauchy–Schwarz `‖ẋ + β ∇ Φ_λ(x)‖² ≤ (1 + θ) ‖ẋ‖² + (1 + θ⁻¹) β² ‖∇ Φ_λ(x)‖²` at
   `θ = γ / (3 a (α - γ + 1))` proves the exact unaltered Theorem 5 statement and `forcingTerm`
   formula without `\eqref{assumption_3}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Calculus and Lipschitz Regularity Helpers on `(t₀, +∞)` -/

section LyapunovHelpers

private lemma hasDerivAt_of_contDiffOn_gt {f : ℝ → ℝ} {t₀ t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) (ht : t₀ < t) :
    HasDerivAt f (deriv f t) t ∧ derivWithin f (Ici t₀) t = deriv f t := by
  have hd := ((hf.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt
    (Ici_mem_nhds ht)
  exact ⟨hd.deriv ▸ hd, hd.deriv.symm⟩

private lemma continuousOn_deriv_of_contDiffOn_Ioi {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) :
    ContinuousOn (deriv f) (Ioi t₀) :=
  ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono Ioi_subset_Ici_self).congr
    fun _ ht ↦ (hasDerivAt_of_contDiffOn_gt hf ht).2.symm

private lemma hasDerivAt_one_div_sqrt_of_pos {eps : ℝ → ℝ} {eps' t : ℝ}
    (heps : HasDerivAt eps eps' t) (hpos : 0 < eps t) :
    HasDerivAt (fun s ↦ 1 / Real.sqrt (eps s))
      (-eps' / (2 * eps t * Real.sqrt (eps t))) t := by
  have hinv := (heps.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
  simp only [one_div]
  convert hinv using 1
  rw [Real.sq_sqrt hpos.le]; field_simp

private lemma exists_lipschitzOnWith_Icc_of_hasDerivAt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f f' : ℝ → E} {a' b' : ℝ}
    (hderiv : ∀ t ∈ Icc a' b', HasDerivAt f (f' t) t)
    (hcont : ContinuousOn f' (Icc a' b')) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a' b') := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(max M 0).toNNReal, (convex_Icc a' b').lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ (hderiv t ht).hasDerivWithinAt) fun t ht ↦ ?_⟩
  change ‖f' t‖ ≤ ((max M 0).toNNReal : ℝ)
  rw [Real.coe_toNNReal _ (le_max_right M 0)]
  exact (hM t ht).trans (le_max_left M 0)

private lemma lipschitzOnWith_const_smul_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {w : ℝ → E} {s : Set ℝ} {Kw : ℝ≥0}
    (hw : LipschitzOnWith Kw w s) :
    LipschitzOnWith (‖c‖₊ * Kw) (fun t ↦ c • w t) s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [NNReal.coe_mul, dist_eq_norm, ← smul_sub, norm_smul, coe_nnNorm, ← dist_eq_norm,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hw.dist_le_mul x hx y hy) (norm_nonneg c)

private lemma lipschitzOnWith_smul_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {r : ℝ → ℝ} {w : ℝ → E} {a' b' : ℝ}
    {Kr Kw : ℝ≥0} (hr : LipschitzOnWith Kr r (Icc a' b'))
    (hw : LipschitzOnWith Kw w (Icc a' b')) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s ↦ r s • w s) (Icc a' b') := by
  obtain ⟨Mr, hMr⟩ := isCompact_Icc.exists_bound_of_continuousOn hr.continuousOn
  obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw.continuousOn
  set Mr' := max Mr 0; set Mw' := max Mw 0
  have hMr0 : 0 ≤ Mr' := le_max_right Mr 0
  have hMw0 : 0 ≤ Mw' := le_max_right Mw 0
  set K_real := (Kr : ℝ) * Mw' + Mr' * (Kw : ℝ)
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real (by positivity), dist_eq_norm,
    show r s • w s - r t • w t = (r s - r t) • w s + r t • (w s - w t) by module]
  have hdr : ‖r s - r t‖ ≤ (Kr : ℝ) * dist s t :=
    dist_eq_norm (r s) (r t) ▸ hr.dist_le_mul s hs t ht
  have hdw : ‖w s - w t‖ ≤ (Kw : ℝ) * dist s t :=
    dist_eq_norm (w s) (w t) ▸ hw.dist_le_mul s hs t ht
  calc ‖(r s - r t) • w s + r t • (w s - w t)‖
      ≤ ‖r s - r t‖ * ‖w s‖ + ‖r t‖ * ‖w s - w t‖ := by
        simpa only [norm_smul] using norm_add_le ((r s - r t) • w s) (r t • (w s - w t))
    _ ≤ ((Kr : ℝ) * dist s t) * Mw' + Mr' * ((Kw : ℝ) * dist s t) :=
        add_le_add
          (mul_le_mul hdr ((hMw s hs).trans (le_max_left Mw 0)) (norm_nonneg _) (by positivity))
          (mul_le_mul ((hMr t ht).trans (le_max_left Mr 0)) hdw (norm_nonneg _) hMr0)
    _ = K_real * dist s t := by simp only [K_real]; ring

private lemma lipschitzOnWith_half_norm_sq_Icc {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {v : ℝ → H} {a' b' : ℝ} {Kv : ℝ≥0}
    (hv : LipschitzOnWith Kv v (Icc a' b')) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun s ↦ ‖v s‖ ^ 2 / 2) (Icc a' b') := by
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn hv.continuousOn
  set Mv' := max Mv 0
  have hMv0 : 0 ≤ Mv' := le_max_right Mv 0
  set K_real := Mv' * (Kv : ℝ)
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real (by positivity), Real.dist_eq]
  have hid : ‖v s‖ ^ 2 / 2 - ‖v t‖ ^ 2 / 2 = ⟪(1 / 2 : ℝ) • (v s + v t), v s - v t⟫ := by
    rw [real_inner_smul_left, inner_add_left, inner_sub_right, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (v t) (v s)]; ring
  have hdv : ‖v s - v t‖ ≤ (Kv : ℝ) * dist s t :=
    dist_eq_norm (v s) (v t) ▸ hv.dist_le_mul s hs t ht
  have hsum : ‖(1 / 2 : ℝ) • (v s + v t)‖ ≤ Mv' := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [(hMv s hs).trans (le_max_left Mv 0), (hMv t ht).trans (le_max_left Mv 0),
      norm_add_le (v s) (v t)]
  calc |‖v s‖ ^ 2 / 2 - ‖v t‖ ^ 2 / 2|
      ≤ ‖(1 / 2 : ℝ) • (v s + v t)‖ * ‖v s - v t‖ := hid ▸ abs_real_inner_le_norm _ _
    _ ≤ Mv' * ((Kv : ℝ) * dist s t) := mul_le_mul hsum hdv (norm_nonneg _) hMv0
    _ = K_real * dist s t := by simp only [K_real]; ring

end LyapunovHelpers

/-! ### 2. Automatic Eventual Validity of `\eqref{assumption_3}` (`L455`, `L912`) -/

section AssumptionThree

/-- If `0 < β`, `eps` is positive and continuously differentiable on `[t₀, +∞)` with
`lim_{t → +∞} eps t = 0`, `lam` has nonnegative derivative on `(t₀, +∞)`, and
`(d/dt)(1 / √(eps t)) ≤ min (2 γ - α - γ β ε'(t) / (2 ε(t))) (α - γ (a + 1) / a)` holds
eventually as `t → +∞`, then
`(γ / a + 2 (α - γ)) β² √(eps t) - 3 β² ε'(t) / (2 ε(t)) - λ'(t) ≤ β` also holds eventually as
`t → +∞`. -/
theorem eventually_lyapunov_assumption_three {α β γ a t₀ : ℝ} (hβ : 0 < β)
    {eps lam : ℝ → ℝ} (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a))) :
    ∀ᶠ t in atTop,
      (γ / a + 2 * (α - γ)) * β ^ 2 * Real.sqrt (eps t) -
        3 * β ^ 2 * deriv eps t / (2 * eps t) - deriv lam t ≤ β := by
  set C := (γ / a + 2 * (α - γ)) * β ^ 2 + 3 * β ^ 2 * (α - γ * ((a + 1) / a))
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (eps t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp heps_lim
  have hC_lim : Tendsto (fun t ↦ C * Real.sqrt (eps t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hsqrt_lim
  filter_upwards [eventually_gt_atTop t₀, hassump0, hC_lim.eventually (gt_mem_nhds hβ)]
    with t ht h0 hC_lt
  have heps_t : 0 < eps t := heps_pos t ht.le
  have hsq_pos : 0 < Real.sqrt (eps t) := Real.sqrt_pos.2 heps_t
  have hd_inv : deriv (fun s ↦ 1 / Real.sqrt (eps s)) t =
      -deriv eps t / (2 * eps t * Real.sqrt (eps t)) :=
    (hasDerivAt_one_div_sqrt_of_pos (hasDerivAt_of_contDiffOn_gt heps_c1 ht).1 heps_t).deriv
  have h0_right : -deriv eps t / (2 * eps t * Real.sqrt (eps t)) ≤ α - γ * ((a + 1) / a) :=
    hd_inv ▸ h0.trans (min_le_right _ _)
  have hratio : -deriv eps t / (2 * eps t) ≤ (α - γ * ((a + 1) / a)) * Real.sqrt (eps t) := by
    have hmul := mul_le_mul_of_nonneg_right h0_right hsq_pos.le
    have hlhs : (-deriv eps t / (2 * eps t * Real.sqrt (eps t))) * Real.sqrt (eps t) =
        -deriv eps t / (2 * eps t) := by field_simp
    rwa [hlhs] at hmul
  have h3 : -(3 * β ^ 2 * deriv eps t / (2 * eps t)) ≤
      3 * β ^ 2 * (α - γ * ((a + 1) / a)) * Real.sqrt (eps t) := by
    calc -(3 * β ^ 2 * deriv eps t / (2 * eps t))
        = 3 * β ^ 2 * (-deriv eps t / (2 * eps t)) := by ring
      _ ≤ 3 * β ^ 2 * ((α - γ * ((a + 1) / a)) * Real.sqrt (eps t)) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 3 * β ^ 2 * (α - γ * ((a + 1) / a)) * Real.sqrt (eps t) := by ring
  have hdlam_t : 0 ≤ deriv lam t := hdlam t ht
  have hC_exp : C * Real.sqrt (eps t) =
      (γ / a + 2 * (α - γ)) * β ^ 2 * Real.sqrt (eps t) +
        3 * β ^ 2 * (α - γ * ((a + 1) / a)) * Real.sqrt (eps t) := by simp only [C]; ring
  linarith

end AssumptionThree

/-! ### 3. Lyapunov Energy Differential and Integral Estimates (Theorem 5) -/

section PointwiseLyapunovAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma neg_inner_le_weighted_norm_sq {u z : H} {p : ℝ} (hp : 0 < p) :
    -⟪u, z⟫ ≤ (p / 2) * ‖u‖ ^ 2 + (1 / (2 * p)) * ‖z‖ ^ 2 := by
  have hcs : -⟪u, z⟫ ≤ ‖u‖ * ‖z‖ := (neg_le_abs _).trans (abs_real_inner_le_norm u z)
  have hsq : 0 ≤ (p * ‖u‖ - ‖z‖) ^ 2 / (2 * p) := by positivity
  have hid : (p / 2) * ‖u‖ ^ 2 + (1 / (2 * p)) * ‖z‖ ^ 2 - ‖u‖ * ‖z‖ =
      (p * ‖u‖ - ‖z‖) ^ 2 / (2 * p) := by field_simp; ring
  linarith

private lemma norm_add_sq_le_weighted {u z : H} {θ : ℝ} (hθ : 0 < θ) :
    ‖u + z‖ ^ 2 ≤ (1 + θ) * ‖u‖ ^ 2 + (1 + θ⁻¹) * ‖z‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hcs : 2 * ⟪u, z⟫ ≤ 2 * (‖u‖ * ‖z‖) :=
    mul_le_mul_of_nonneg_left (real_inner_le_norm u z) zero_le_two
  have hsq : 0 ≤ (θ * ‖u‖ - ‖z‖) ^ 2 / θ := by positivity
  have hid : θ * ‖u‖ ^ 2 + θ⁻¹ * ‖z‖ ^ 2 - 2 * (‖u‖ * ‖z‖) =
      (θ * ‖u‖ - ‖z‖) ^ 2 / θ := by field_simp; ring
  linarith

private lemma inner_lyapunovVelocity_deriv_le {α β γ a c ε ε' Δφ : ℝ}
    {xt xε dx dxε G : H}
    (hβ : 0 < β) (hγ_pos : 0 < γ) (ha : 0 < a) (hc : 0 < c)
    (hε : 0 < ε) (hε' : ε' ≤ 0)
    (hsc : Δφ + (ε / 2) * ‖xt - xε‖ ^ 2 ≤ ⟪xt - xε, G + ε • xt⟫) :
    let sqε := Real.sqrt ε
    let w := xt - xε
    let gφ := G + ε • xt
    let v := (γ * sqε) • w + dx + β • G
    let v' := (γ * ε' / (2 * sqε)) • w + ((γ - α) * sqε) • dx - (γ * sqε) • dxε - gφ
    ⟪v', v⟫ ≤
      (γ * β * ε' / (2 * sqε) - γ * sqε) * Δφ +
      (γ * ε' / (2 * sqε) + γ * (γ - α) * ε) * ⟪w, dx⟫ +
      (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c)) * ‖w‖ ^ 2 +
      ((γ - α) * sqε / 2 + γ * sqε / (3 * a)) * ‖dx‖ ^ 2 +
      ((γ - α) * sqε / 2) * ‖dx + β • G‖ ^ 2 +
      (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2 +
      (γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2) * ‖G‖ ^ 2 -
      ⟪gφ, dx⟫ +
      (β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 -
      (β / 2) * ‖gφ‖ ^ 2 +
      (γ * β * ε' * sqε / 4) * ‖xε‖ ^ 2 := by
  intro sqε w gφ v v'
  have hsqε : 0 < sqε := Real.sqrt_pos.2 hε
  have hsqε_sq : sqε ^ 2 = ε := Real.sq_sqrt hε.le
  have hvv : ⟪v', v⟫ =
      (γ ^ 2 * ε' / 2) * ‖w‖ ^ 2 +
      (γ * ε' / (2 * sqε) + γ * (γ - α) * ε) * ⟪w, dx⟫ -
      γ ^ 2 * ε * ⟪dxε, w⟫ - γ * sqε * ⟪w, gφ⟫ +
      (γ - α) * sqε * (‖dx‖ ^ 2 + β * ⟪G, dx⟫) -
      γ * sqε * ⟪dxε, dx⟫ - ⟪gφ, dx⟫ +
      (γ * β * ε' / (2 * sqε)) * ⟪w, G⟫ -
      γ * β * sqε * ⟪dxε, G⟫ - β * ⟪gφ, G⟫ := by
    simp only [v', v, ← hsqε_sq, inner_sub_left, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      real_inner_comm w dx, real_inner_comm G dx, real_inner_comm w gφ]
    field_simp; ring
  have hsc' : Δφ + (ε / 2) * ‖w‖ ^ 2 ≤ ⟪w, gφ⟫ := hsc
  have hsc1 : -γ * sqε * ⟪w, gφ⟫ ≤ -γ * sqε * Δφ - (γ * ε * sqε / 2) * ‖w‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsc' (mul_nonneg hγ_pos.le hsqε.le)
    have hid : γ * sqε * (Δφ + (ε / 2) * ‖w‖ ^ 2) =
        γ * sqε * Δφ + (γ * ε * sqε / 2) * ‖w‖ ^ 2 := by ring
    linarith
  have hwG_ge : Δφ - (ε / 2) * ‖xt‖ ^ 2 + (ε / 2) * ‖xε‖ ^ 2 ≤ ⟪w, G⟫ := by
    have hwx : 2 * ⟪w, xt⟫ = ‖w‖ ^ 2 + ‖xt‖ ^ 2 - ‖xε‖ ^ 2 := by
      have hsub : ‖xε‖ ^ 2 = ‖xt‖ ^ 2 - 2 * ⟪xt, w⟫ + ‖w‖ ^ 2 := by
        simpa only [show xt - w = xε by simp only [w]; abel] using norm_sub_sq_real xt w
      rw [real_inner_comm w xt] at hsub
      linarith
    have hgφ_eq : ⟪w, gφ⟫ = ⟪w, G⟫ + ε * ⟪w, xt⟫ := by
      simp only [gφ, inner_add_right, real_inner_smul_right]
    have hε_wx : ε * ⟪w, xt⟫ =
        (ε / 2) * ‖w‖ ^ 2 + (ε / 2) * ‖xt‖ ^ 2 - (ε / 2) * ‖xε‖ ^ 2 := by
      calc ε * ⟪w, xt⟫ = (ε / 2) * (2 * ⟪w, xt⟫) := by ring
        _ = _ := by rw [hwx]; ring
    linarith
  have hsc2 : (γ * β * ε' / (2 * sqε)) * ⟪w, G⟫ ≤
      (γ * β * ε' / (2 * sqε)) * Δφ - (γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
        (γ * β * ε' * sqε / 4) * ‖xε‖ ^ 2 := by
    have hc_np : γ * β * ε' / (2 * sqε) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hε') (by positivity)
    have hm := mul_le_mul_of_nonpos_left hwG_ge hc_np
    have h_id : (γ * β * ε' / (2 * sqε)) * (Δφ - (ε / 2) * ‖xt‖ ^ 2 + (ε / 2) * ‖xε‖ ^ 2) =
        (γ * β * ε' / (2 * sqε)) * Δφ - (γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
          (γ * β * ε' * sqε / 4) * ‖xε‖ ^ 2 := by rw [← hsqε_sq]; field_simp; ring
    linarith
  have hdxG_mul : (γ - α) * sqε * (‖dx‖ ^ 2 + β * ⟪G, dx⟫) =
      ((γ - α) * sqε / 2) * ‖dx‖ ^ 2 + ((γ - α) * sqε / 2) * ‖dx + β • G‖ ^ 2 -
        ((γ - α) * β ^ 2 * sqε / 2) * ‖G‖ ^ 2 := by
    have hid : ‖dx‖ ^ 2 + β * ⟪G, dx⟫ = (‖dx‖ ^ 2 + ‖dx + β • G‖ ^ 2 - β ^ 2 * ‖G‖ ^ 2) / 2 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right,
        real_inner_comm dx G]; ring
    rw [hid]; ring
  have hgφG_id : -β * ⟪gφ, G⟫ =
      -(β / 2) * ‖gφ‖ ^ 2 - (β / 2) * ‖G‖ ^ 2 + (β * ε ^ 2 / 2) * ‖xt‖ ^ 2 := by
    have hns : ‖gφ - G‖ ^ 2 = ε ^ 2 * ‖xt‖ ^ 2 := by
      rw [show gφ - G = ε • xt by simp only [gφ]; abel, norm_smul, Real.norm_of_nonneg hε.le,
        mul_pow]
    have hpol : 2 * ⟪gφ, G⟫ = ‖gφ‖ ^ 2 + ‖G‖ ^ 2 - ε ^ 2 * ‖xt‖ ^ 2 := by
      linear_combination norm_sub_sq_real gφ G - hns
    calc -β * ⟪gφ, G⟫ = -(β / 2) * (2 * ⟪gφ, G⟫) := by ring
      _ = -(β / 2) * ‖gφ‖ ^ 2 - (β / 2) * ‖G‖ ^ 2 + (β * ε ^ 2 / 2) * ‖xt‖ ^ 2 := by
        rw [hpol]; ring
  have hy1 : -γ * sqε * ⟪dxε, dx⟫ ≤
      (γ * sqε / (3 * a)) * ‖dx‖ ^ 2 + (3 * a * γ * sqε / 4) * ‖dxε‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (neg_inner_le_weighted_norm_sq (u := dxε) (z := dx) (p := 3 * a / 2) (by positivity))
      (mul_nonneg hγ_pos.le hsqε.le)
    have hid : γ * sqε * ((3 * a / 2 / 2) * ‖dxε‖ ^ 2 + (1 / (2 * (3 * a / 2))) * ‖dx‖ ^ 2) =
        (γ * sqε / (3 * a)) * ‖dx‖ ^ 2 + (3 * a * γ * sqε / 4) * ‖dxε‖ ^ 2 := by field_simp; ring
    linarith
  have hy2 : -γ * β * sqε * ⟪dxε, G⟫ ≤
      (γ * β ^ 2 * sqε / a) * ‖G‖ ^ 2 + (a * γ * sqε / 4) * ‖dxε‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (neg_inner_le_weighted_norm_sq (u := dxε) (z := β • G) (p := a / 2) (by positivity))
      (mul_nonneg hγ_pos.le hsqε.le)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow] at h
    have hid : γ * sqε * ((a / 2 / 2) * ‖dxε‖ ^ 2 + (1 / (2 * (a / 2))) * (β ^ 2 * ‖G‖ ^ 2)) =
        (γ * β ^ 2 * sqε / a) * ‖G‖ ^ 2 + (a * γ * sqε / 4) * ‖dxε‖ ^ 2 := by field_simp; ring
    linarith
  have hy3 : -γ ^ 2 * ε * ⟪dxε, w⟫ ≤
      (c * γ ^ 2 * sqε / 2) * ‖dxε‖ ^ 2 + (γ ^ 2 * ε * sqε / (2 * c)) * ‖w‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left
      (neg_inner_le_weighted_norm_sq (u := dxε) (z := (γ * sqε) • w) (p := c * γ) (by positivity))
      (mul_nonneg hγ_pos.le hsqε.le)
    rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ_pos.le hsqε.le),
      mul_pow] at h
    have hid1 : γ * sqε * -(γ * sqε * ⟪dxε, w⟫) = -γ ^ 2 * ε * ⟪dxε, w⟫ := by
      rw [← hsqε_sq]; ring
    have hid2 : γ * sqε * ((c * γ / 2) * ‖dxε‖ ^ 2 +
          (1 / (2 * (c * γ))) * ((γ * sqε) ^ 2 * ‖w‖ ^ 2)) =
        (c * γ ^ 2 * sqε / 2) * ‖dxε‖ ^ 2 + (γ ^ 2 * ε * sqε / (2 * c)) * ‖w‖ ^ 2 := by
      rw [← hsqε_sq]; field_simp
    linarith
  calc ⟪v', v⟫
      ≤ (γ ^ 2 * ε' / 2) * ‖w‖ ^ 2 +
          (γ * ε' / (2 * sqε) + γ * (γ - α) * ε) * ⟪w, dx⟫ +
          ((c * γ ^ 2 * sqε / 2) * ‖dxε‖ ^ 2 + (γ ^ 2 * ε * sqε / (2 * c)) * ‖w‖ ^ 2) +
          (-γ * sqε * Δφ - (γ * ε * sqε / 2) * ‖w‖ ^ 2) +
          (((γ - α) * sqε / 2) * ‖dx‖ ^ 2 + ((γ - α) * sqε / 2) * ‖dx + β • G‖ ^ 2 -
            ((γ - α) * β ^ 2 * sqε / 2) * ‖G‖ ^ 2) +
          ((γ * sqε / (3 * a)) * ‖dx‖ ^ 2 + (3 * a * γ * sqε / 4) * ‖dxε‖ ^ 2) -
          ⟪gφ, dx⟫ +
          ((γ * β * ε' / (2 * sqε)) * Δφ - (γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
            (γ * β * ε' * sqε / 4) * ‖xε‖ ^ 2) +
          ((γ * β ^ 2 * sqε / a) * ‖G‖ ^ 2 + (a * γ * sqε / 4) * ‖dxε‖ ^ 2) +
          (-(β / 2) * ‖gφ‖ ^ 2 - (β / 2) * ‖G‖ ^ 2 + (β * ε ^ 2 / 2) * ‖xt‖ ^ 2) := by
        linarith
    _ = _ := by ring

private lemma pointwise_lyapunovEnergy_differential_bound
    {α β γ a c ε ε' lam_t dlam Δφ xStarNorm : ℝ}
    {xt xε dx dxε G : H}
    (hβ : 0 < β) (hγ_pos : 0 < γ) (hγ_hi : γ < α) (ha : 0 < a) (hc : 0 < c)
    (hε : 0 < ε) (hlam_t : 0 < lam_t) (hdlam : 0 ≤ dlam) (hε' : ε' ≤ 0)
    (hΔφ_nn : 0 ≤ Δφ)
    (hsc : Δφ + (ε / 2) * ‖xt - xε‖ ^ 2 ≤ ⟪xt - xε, G + ε • xt⟫)
    (hdxε : ‖dxε‖ ≤ (2 * dlam / lam_t - ε' / ε) * ‖xε‖)
    (hxε : ‖xε‖ ≤ xStarNorm)
    (h0_a : -ε' / (2 * ε * Real.sqrt ε) ≤ 2 * γ - α - γ * β * ε' / (2 * ε))
    (h0_b : -ε' / (2 * ε * Real.sqrt ε) ≤ α - γ * ((a + 1) / a))
    (h1 : (2 * γ * (α - γ) + γ / c - 1) * ε - β * ε' ≤ 0)
    (h2 : 2 * β * ε ^ 2 + (2 - γ * β * Real.sqrt ε) * ε' ≤ 0)
    (hforce_coef : 0 ≤ dlam * ε ^ 2 - ε' + γ * β * ε' * Real.sqrt ε / 2)
    (hG_large : ((2 * γ / a + 2 * (α - γ)) * β ^ 2 +
        (2 + (γ / (3 * a * (α - γ + 1)))⁻¹) * β ^ 2 * (α - γ - γ / a)) *
          Real.sqrt ε ≤ β) :
    let sqε := Real.sqrt ε
    let w := xt - xε
    let gφ := G + ε • xt
    let v := (γ * sqε) • w + dx + β • G
    let v' := (γ * ε' / (2 * sqε)) • w + ((γ - α) * sqε) • dx - (γ * sqε) • dxε - gφ
    let E := Δφ + ‖v‖ ^ 2 / 2
    let μ := (α - γ) * sqε - ε' / (2 * ε)
    let g := dlam * ε ^ 2 - ε' + γ * β * ε' * sqε / 2 +
      γ * (2 * a + c * γ) * sqε * (2 * dlam / lam_t - ε' / ε) ^ 2
    (⟪gφ, dx⟫ + (ε' / 2) * ‖xt‖ ^ 2 + ((dlam * ε ^ 2 - ε') / 2) * ‖xε‖ ^ 2 +
        ⟪v', v⟫ - (dlam / 2) * ‖G‖ ^ 2) +
      μ * E + (β / 2) * ‖gφ‖ ^ 2 ≤
      (g / 2) * xStarNorm ^ 2 := by
  intro sqε w gφ v v' E μ g
  have hsqε : 0 < sqε := Real.sqrt_pos.2 hε
  have hsqε_sq : sqε ^ 2 = ε := Real.sq_sqrt hε.le
  have hvv_le := inner_lyapunovVelocity_deriv_le (α := α) hβ hγ_pos ha hc hε hε' hsc
    (dx := dx) (dxε := dxε)
  dsimp only at hvv_le
  have hμ_nn : 0 ≤ μ := sub_nonneg.2 <| le_trans
    (div_nonpos_of_nonpos_of_nonneg hε' (by positivity))
    (mul_nonneg (sub_pos.2 hγ_hi).le hsqε.le)
  have hμE : μ * E ≤
      μ * Δφ + γ ^ 2 * μ * ε * ‖w‖ ^ 2 + (μ / 2) * ‖dx + β • G‖ ^ 2 +
        γ * μ * sqε * ⟪w, dx⟫ + (β ^ 2 * μ / 2) * ‖G‖ ^ 2 := by
    have hv_exp : ‖v‖ ^ 2 / 2 = (γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + ‖dx + β • G‖ ^ 2 / 2 +
        γ * sqε * ⟪w, dx⟫ + γ * β * sqε * ⟪w, G⟫ := by
      rw [show v = (γ * sqε) • w + (dx + β • G) by simp only [v]; abel, norm_add_sq_real,
        norm_smul, Real.norm_of_nonneg (mul_nonneg hγ_pos.le hsqε.le), mul_pow, inner_add_right,
        real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, ← hsqε_sq]
      ring
    have hwG_cs : γ * β * sqε * ⟪w, G⟫ ≤ (γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + (β ^ 2 / 2) * ‖G‖ ^ 2 := by
      have h := neg_inner_le_weighted_norm_sq (u := -((γ * sqε) • w)) (z := β • G) zero_lt_one
      rw [inner_neg_left, neg_neg, real_inner_smul_left, real_inner_smul_right, norm_neg,
        norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg hγ_pos.le hsqε.le),
        Real.norm_of_nonneg hβ.le] at h
      calc γ * β * sqε * ⟪w, G⟫ = γ * sqε * (β * ⟪w, G⟫) := by ring
        _ ≤ (1 / 2) * (γ * sqε * ‖w‖) ^ 2 + (1 / (2 * 1)) * (β * ‖G‖) ^ 2 := h
        _ = (γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + (β ^ 2 / 2) * ‖G‖ ^ 2 := by rw [← hsqε_sq]; ring
    have hE_le : E ≤ Δφ + γ ^ 2 * ε * ‖w‖ ^ 2 + ‖dx + β • G‖ ^ 2 / 2 +
        γ * sqε * ⟪w, dx⟫ + (β ^ 2 / 2) * ‖G‖ ^ 2 := by
      calc E = Δφ + ((γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + ‖dx + β • G‖ ^ 2 / 2 +
              γ * sqε * ⟪w, dx⟫ + γ * β * sqε * ⟪w, G⟫) := by simp only [E, hv_exp]
        _ ≤ Δφ + ((γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + ‖dx + β • G‖ ^ 2 / 2 +
              γ * sqε * ⟪w, dx⟫ + ((γ ^ 2 * ε / 2) * ‖w‖ ^ 2 + (β ^ 2 / 2) * ‖G‖ ^ 2)) := by
            linarith
        _ = _ := by ring
    exact (mul_le_mul_of_nonneg_left hE_le hμ_nn).trans_eq (by ring)
  have hwdx_zero : ((γ * ε' / (2 * sqε) + γ * (γ - α) * ε) + γ * μ * sqε) * ⟪w, dx⟫ = 0 := by
    have hc0 : (γ * ε' / (2 * sqε) + γ * (γ - α) * ε) + γ * μ * sqε = 0 := by
      simp only [μ]; rw [← hsqε_sq]; field_simp; ring
    rw [hc0, zero_mul]
  set θ := γ / (3 * a * (α - γ + 1))
  have hθ_pos : 0 < θ := div_pos hγ_pos (by have : 0 < α - γ := sub_pos.2 hγ_hi; positivity)
  have hcomb_cs : (-(ε' / (2 * ε)) / 2) * ‖dx + β • G‖ ^ 2 ≤
      (1 + θ) * (-(ε' / (2 * ε)) / 2) * ‖dx‖ ^ 2 +
        (1 + θ⁻¹) * (-β ^ 2 * (ε' / (2 * ε)) / 2) * ‖G‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (norm_add_sq_le_weighted (u := dx) (z := β • G) hθ_pos)
      (div_nonneg (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg hε' (by positivity : 0 ≤ 2 * ε)))
        zero_le_two)
    rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_pow] at h
    exact h.trans_eq (by ring)
  have hrate_nn : 0 ≤ 2 * dlam / lam_t - ε' / ε :=
    sub_nonneg.2 (le_trans (div_nonpos_of_nonpos_of_nonneg hε' hε.le) (by positivity))
  have hdxε_sq : ‖dxε‖ ^ 2 ≤ (2 * dlam / lam_t - ε' / ε) ^ 2 * xStarNorm ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (hdxε.trans (mul_le_mul_of_nonneg_left hxε hrate_nn)) 2).trans_eq (by ring)
  have hg_bound : ((dlam * ε ^ 2 - ε' + γ * β * ε' * sqε / 2) / 2) * ‖xε‖ ^ 2 +
      (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2 ≤ (g / 2) * xStarNorm ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hxε 2)
      (div_nonneg hforce_coef zero_le_two)
    have hm2 := mul_le_mul_of_nonneg_left hdxε_sq
      (show 0 ≤ γ * (2 * a + c * γ) * sqε / 2 by positivity)
    exact (add_le_add hm1 hm2).trans_eq (by simp only [g]; ring)
  have h0_b' : -ε' / (2 * ε * sqε) ≤ α - γ - γ / a := h0_b.trans_eq (by field_simp; ring)
  have hcoef_Δφ : (γ * β * ε' / (2 * sqε) - γ * sqε + μ) * Δφ ≤ 0 := by
    have hc_eq : γ * β * ε' / (2 * sqε) - γ * sqε + μ =
        sqε * (-ε' / (2 * ε * sqε) - (2 * γ - α - γ * β * ε' / (2 * ε))) := by
      simp only [μ]; rw [← hsqε_sq]; field_simp; ring
    rw [hc_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos hsqε.le (sub_nonpos.2 h0_a)) hΔφ_nn
  have hcoef_w : (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c) +
      γ ^ 2 * μ * ε) * ‖w‖ ^ 2 ≤ 0 := by
    have hc_eq : γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c) + γ ^ 2 * μ * ε =
        (γ * sqε / 2) * (((2 * γ * (α - γ) + γ / c - 1) * ε - β * ε') + β * ε') := by
      simp only [μ]; field_simp; ring
    rw [hc_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (by linarith [mul_nonpos_of_nonneg_of_nonpos hβ.le hε'])) (sq_nonneg _)
  have hcoef_xt : (ε' / 2 + β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 ≤ 0 := by
    rw [show ε' / 2 + β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4 =
        (2 * β * ε ^ 2 + (2 - γ * β * sqε) * ε') / 4 by ring]
    exact mul_nonpos_of_nonpos_of_nonneg (by dsimp only [sqε]; linarith) (sq_nonneg _)
  have hcoef_dx : ((γ - α) * sqε / 2 + γ * sqε / (3 * a) +
      (1 + θ) * (-(ε' / (2 * ε)) / 2)) * ‖dx‖ ^ 2 ≤ 0 := by
    have hc_eq : (γ - α) * sqε / 2 + γ * sqε / (3 * a) + (1 + θ) * (-(ε' / (2 * ε)) / 2) =
        (sqε / 2) * ((γ - α) + 2 * γ / (3 * a) + (1 + θ) * (-ε' / (2 * ε * sqε))) := by
      rw [← hsqε_sq]; field_simp
    have hm := mul_le_mul_of_nonneg_left h0_b' (by positivity : 0 ≤ 1 + θ)
    have hθ_le : θ * (α - γ - γ / a) ≤ γ / (3 * a) := by
      have hθ_id : θ * (α - γ + 1) = γ / (3 * a) := by
        simp only [θ]; have : α - γ + 1 ≠ 0 := by linarith
        field_simp
      rw [← hθ_id]
      exact mul_le_mul_of_nonneg_left (by linarith [div_pos hγ_pos ha]) hθ_pos.le
    have hlin : (γ - α) + 2 * γ / (3 * a) + (1 + θ) * (α - γ - γ / a) =
        θ * (α - γ - γ / a) - γ / (3 * a) := by field_simp; ring
    rw [hc_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (sq_nonneg _)
  have hcoef_G : (-(dlam / 2) + γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2 +
      β ^ 2 * μ / 2 + (1 + θ⁻¹) * (-β ^ 2 * (ε' / (2 * ε)) / 2)) * ‖G‖ ^ 2 ≤ 0 := by
    have hratio : -(ε' / (2 * ε)) ≤ (α - γ - γ / a) * sqε := by
      have hm := mul_le_mul_of_nonneg_right h0_b' hsqε.le
      rwa [show (-ε' / (2 * ε * sqε)) * sqε = -(ε' / (2 * ε)) by field_simp] at hm
    have hc_eq : -(dlam / 2) + γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2 +
        β ^ 2 * μ / 2 + (1 + θ⁻¹) * (-β ^ 2 * (ε' / (2 * ε)) / 2) =
        ((2 * γ / a + 2 * (α - γ)) * β ^ 2 * sqε +
          (2 + θ⁻¹) * β ^ 2 * (-(ε' / (2 * ε))) - dlam - β) / 2 := by simp only [μ]; ring
    have hm := mul_le_mul_of_nonneg_left hratio (show 0 ≤ (2 + θ⁻¹) * β ^ 2 by positivity)
    have hG_exp : (2 * γ / a + 2 * (α - γ)) * β ^ 2 * sqε +
        (2 + θ⁻¹) * β ^ 2 * ((α - γ - γ / a) * sqε) =
        ((2 * γ / a + 2 * (α - γ)) * β ^ 2 +
          (2 + θ⁻¹) * β ^ 2 * (α - γ - γ / a)) * sqε := by ring
    rw [hc_eq]
    exact mul_nonpos_of_nonpos_of_nonneg
      (by change _ * sqε ≤ β at hG_large; linarith) (sq_nonneg _)
  calc (⟪gφ, dx⟫ + (ε' / 2) * ‖xt‖ ^ 2 + ((dlam * ε ^ 2 - ε') / 2) * ‖xε‖ ^ 2 +
          ⟪v', v⟫ - (dlam / 2) * ‖G‖ ^ 2) + μ * E + (β / 2) * ‖gφ‖ ^ 2
      ≤ (⟪gφ, dx⟫ + (ε' / 2) * ‖xt‖ ^ 2 + ((dlam * ε ^ 2 - ε') / 2) * ‖xε‖ ^ 2 +
          ((γ * β * ε' / (2 * sqε) - γ * sqε) * Δφ +
            (γ * ε' / (2 * sqε) + γ * (γ - α) * ε) * ⟪w, dx⟫ +
            (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c)) * ‖w‖ ^ 2 +
            ((γ - α) * sqε / 2 + γ * sqε / (3 * a)) * ‖dx‖ ^ 2 +
            ((γ - α) * sqε / 2) * ‖dx + β • G‖ ^ 2 +
            (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2 +
            (γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2) * ‖G‖ ^ 2 -
            ⟪gφ, dx⟫ +
            (β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 -
            (β / 2) * ‖gφ‖ ^ 2 +
            (γ * β * ε' * sqε / 4) * ‖xε‖ ^ 2) -
          (dlam / 2) * ‖G‖ ^ 2) +
        (μ * Δφ + γ ^ 2 * μ * ε * ‖w‖ ^ 2 + (μ / 2) * ‖dx + β • G‖ ^ 2 +
          γ * μ * sqε * ⟪w, dx⟫ + (β ^ 2 * μ / 2) * ‖G‖ ^ 2) +
        (β / 2) * ‖gφ‖ ^ 2 := by linarith [hvv_le, hμE]
    _ = (γ * β * ε' / (2 * sqε) - γ * sqε + μ) * Δφ +
          ((γ * ε' / (2 * sqε) + γ * (γ - α) * ε) + γ * μ * sqε) * ⟪w, dx⟫ +
          (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c) + γ ^ 2 * μ * ε) *
            ‖w‖ ^ 2 +
          ((γ - α) * sqε / 2 + γ * sqε / (3 * a)) * ‖dx‖ ^ 2 +
          (-(ε' / (2 * ε)) / 2) * ‖dx + β • G‖ ^ 2 +
          (-(dlam / 2) + γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2 +
            β ^ 2 * μ / 2) * ‖G‖ ^ 2 +
          (ε' / 2 + β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
          (((dlam * ε ^ 2 - ε' + γ * β * ε' * sqε / 2) / 2) * ‖xε‖ ^ 2 +
            (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2) := by
        have hμ_comb : ((γ - α) * sqε / 2) * ‖dx + β • G‖ ^ 2 +
            (μ / 2) * ‖dx + β • G‖ ^ 2 = (-(ε' / (2 * ε)) / 2) * ‖dx + β • G‖ ^ 2 := by
          simp only [μ]; ring
        linear_combination hμ_comb
    _ ≤ (γ * β * ε' / (2 * sqε) - γ * sqε + μ) * Δφ +
          ((γ * ε' / (2 * sqε) + γ * (γ - α) * ε) + γ * μ * sqε) * ⟪w, dx⟫ +
          (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c) + γ ^ 2 * μ * ε) *
            ‖w‖ ^ 2 +
          ((γ - α) * sqε / 2 + γ * sqε / (3 * a)) * ‖dx‖ ^ 2 +
          ((1 + θ) * (-(ε' / (2 * ε)) / 2) * ‖dx‖ ^ 2 +
            (1 + θ⁻¹) * (-β ^ 2 * (ε' / (2 * ε)) / 2) * ‖G‖ ^ 2) +
          (-(dlam / 2) + γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2 +
            β ^ 2 * μ / 2) * ‖G‖ ^ 2 +
          (ε' / 2 + β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
          (((dlam * ε ^ 2 - ε' + γ * β * ε' * sqε / 2) / 2) * ‖xε‖ ^ 2 +
            (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2) := by linarith [hcomb_cs]
    _ = (γ * β * ε' / (2 * sqε) - γ * sqε + μ) * Δφ +
          ((γ * ε' / (2 * sqε) + γ * (γ - α) * ε) + γ * μ * sqε) * ⟪w, dx⟫ +
          (γ ^ 2 * ε' / 2 - γ * ε * sqε / 2 + γ ^ 2 * ε * sqε / (2 * c) + γ ^ 2 * μ * ε) *
            ‖w‖ ^ 2 +
          ((γ - α) * sqε / 2 + γ * sqε / (3 * a) + (1 + θ) * (-(ε' / (2 * ε)) / 2)) * ‖dx‖ ^ 2 +
          (-(dlam / 2) + γ * β ^ 2 * sqε / a - β / 2 - (γ - α) * β ^ 2 * sqε / 2 +
            β ^ 2 * μ / 2 + (1 + θ⁻¹) * (-β ^ 2 * (ε' / (2 * ε)) / 2)) * ‖G‖ ^ 2 +
          (ε' / 2 + β * ε ^ 2 / 2 - γ * β * ε' * sqε / 4) * ‖xt‖ ^ 2 +
          (((dlam * ε ^ 2 - ε' + γ * β * ε' * sqε / 2) / 2) * ‖xε‖ ^ 2 +
            (γ * (2 * a + c * γ) * sqε / 2) * ‖dxε‖ ^ 2) := by ring
    _ ≤ (g / 2) * xStarNorm ^ 2 := by
        linarith [hcoef_Δφ, hwdx_zero, hcoef_w, hcoef_dx, hcoef_G, hcoef_xt, hg_bound]

end PointwiseLyapunovAlgebra

section MainLyapunovTheorem

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_tikhonovEnvelope_along_traj {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) {eps lam : ℝ → ℝ} {eps' lam' t : ℝ}
    (hlam : HasDerivAt lam lam' t) (heps : HasDerivAt eps eps' t)
    (hlam_pos : 0 < lam t) {x : ℝ → H} {x' : H} (hx : HasDerivAt x x' t) :
    HasDerivAt (fun s ↦ tikhonovEnvelope Φ eps lam s (x s))
      (⟪∇ (tikhonovEnvelope Φ eps lam t) (x t), x'⟫ +
        (eps' / 2) * ‖x t‖ ^ 2 -
        (lam' / 2) * ‖∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)‖ ^ 2) t := by
  have hmor := Optimization.hasDerivAt_moreauEnvelope_comp hΦ hconv hlsc hlam hlam_pos hx
  rw [← gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hlam_pos (x t)] at hmor
  have hnorm_sq : HasDerivAt (fun s ↦ ‖x s‖ ^ 2) (2 * ⟪x t, x'⟫) t := by
    have hin := hx.inner ℝ hx
    rw [real_inner_comm (x t) x', ← two_mul] at hin
    exact hin.congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ (real_inner_self_eq_norm_sq (x s)).symm)
  have htot : HasDerivAt (fun s ↦ tikhonovEnvelope Φ eps lam s (x s))
      (-(lam' / 2) * ‖∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)‖ ^ 2 +
        ⟪∇ (moreauEnvelope Φ (lam t).toNNReal) (x t), x'⟫ +
        (eps' / 2 * ‖x t‖ ^ 2 + eps t / 2 * (2 * ⟪x t, x'⟫))) t :=
    (hmor.fun_add ((heps.div_const 2).mul hnorm_sq)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ tikhonovEnvelope_apply Φ eps lam s (x s))
  convert htot using 1
  rw [gradient_tikhonovEnvelope hΦ hconv hlsc hlam_pos (x t), inner_add_left,
    real_inner_smul_left]; ring

private lemma exists_lipschitzOnWith_lyapunovEnergy_Icc {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) {α β γ t₀ a' b' : ℝ}
    {eps lam : ℝ → ℝ} (ha' : t₀ < a') (hab' : a' ≤ b')
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    {x₀ x₁ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x) :
    ∃ K : ℝ≥0, LipschitzOnWith K (lyapunovEnergy Φ β γ eps lam t₀ x) (Icc a' b') := by
  have hsub_ioi : Icc a' b' ⊆ Ioi t₀ := fun t ht ↦ ha'.trans_le ht.1
  have hsub_ici : Icc a' b' ⊆ Ici t₀ := fun t ht ↦ (ha'.trans_le ht.1).le
  have hdlam_cont := (continuousOn_deriv_of_contDiffOn_Ioi hlam_c1).mono hsub_ioi
  have hdeps_cont := (continuousOn_deriv_of_contDiffOn_Ioi heps_c1).mono hsub_ioi
  have heps_cont := heps_c1.continuousOn.mono hsub_ici
  obtain ⟨Kdx, hKdx⟩ := (isStrongGlobalSolution_iff.1 hx).2.2.2.1 a' b' ha'.le hab'
  obtain ⟨KG, hKG⟩ := (isStrongGlobalSolution_iff.1 hx).2.2.2.2.1 a' b' ha'.le hab'
  have hdx_cont : ContinuousOn (deriv x) (Icc a' b') :=
    hKdx.continuousOn.congr fun t ht ↦ (hx.hasDerivAt_of_gt (hsub_ioi ht)).2.symm
  obtain ⟨Kx, hKx⟩ := exists_lipschitzOnWith_Icc_of_hasDerivAt
    (fun t ht ↦ (hx.hasDerivAt_of_gt (hsub_ioi ht)).1) hdx_cont
  obtain ⟨Kxε, hKxε⟩ := lipschitzOnWith_tikhonovMinimizer_Icc hΦ hconv hlsc ha'.le hab'
    hlam_pos heps_pos hlam_c1 heps_c1
  have hgrad_tik_cont : ContinuousOn
      (fun s ↦ ∇ (tikhonovEnvelope Φ eps lam s) (x s)) (Icc a' b') :=
    (hKG.continuousOn.add (heps_cont.smul hKx.continuousOn)).congr fun s hs ↦
      gradient_tikhonovEnvelope hΦ hconv hlsc (hlam_pos s (hsub_ici hs)) (x s)
  obtain ⟨Kφx, hKφx⟩ := exists_lipschitzOnWith_Icc_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_tikhonovEnvelope_along_traj hΦ hconv hlsc
      (hasDerivAt_of_contDiffOn_gt hlam_c1 (hsub_ioi ht)).1
      (hasDerivAt_of_contDiffOn_gt heps_c1 (hsub_ioi ht)).1
      (hlam_pos t (hsub_ici ht)) (hx.hasDerivAt_of_gt (hsub_ioi ht)).1)
    (by have := hKx.continuousOn; have := hKG.continuousOn; fun_prop)
  obtain ⟨Kφm, hKφm⟩ := exists_lipschitzOnWith_Icc_of_hasDerivAt
    (fun t ht ↦ hasDerivAt_tikhonovEnvelope_tikhonovMinimizer hΦ hconv hlsc
      (hasDerivAt_of_contDiffOn_gt hlam_c1 (hsub_ioi ht)).1
      (hasDerivAt_of_contDiffOn_gt heps_c1 (hsub_ioi ht)).1
      (hlam_pos t (hsub_ici ht)) (heps_pos t (hsub_ici ht)))
    (by have := hKxε.continuousOn; fun_prop)
  obtain ⟨Ksq, hKsq⟩ := exists_lipschitzOnWith_Icc_of_hasDerivAt
    (fun t ht ↦ (hasDerivAt_of_contDiffOn_gt heps_c1 (hsub_ioi ht)).1.sqrt
      (heps_pos t (hsub_ici ht)).ne')
    (hdeps_cont.div (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn heps_cont))
      fun t ht ↦ mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (heps_pos t (hsub_ici ht))).ne')
  obtain ⟨Ksm, hKsm⟩ := lipschitzOnWith_smul_Icc (lipschitzOnWith_const_smul_Icc γ hKsq)
    (hKx.sub hKxε)
  have hKv : LipschitzOnWith (Ksm + Kdx + ‖β‖₊ * KG)
      (lyapunovVelocity Φ β γ eps lam t₀ x) (Icc a' b') := by
    rw [lyapunovVelocity_def]
    exact (hKsm.add hKdx).add (lipschitzOnWith_const_smul_Icc β hKG)
  obtain ⟨Kvn, hKvn⟩ := lipschitzOnWith_half_norm_sq_Icc hKv
  rw [lyapunovEnergy_def]
  exact ⟨Kφx + Kφm + Kvn, (hKφx.sub hKφm).add hKvn⟩

private lemma ae_hasDerivAt_lyapunovEnergy_Ioi {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) {α β : ℝ} (γ : ℝ) {t₀ : ℝ}
    {eps lam : ℝ → ℝ} (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    {x₀ x₁ : H} {x : ℝ → H} (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      deriv (lyapunovEnergy Φ β γ eps lam t₀ x) t =
        ⟪∇ (tikhonovEnvelope Φ eps lam t) (x t), deriv x t⟫ +
          (deriv eps t / 2) * ‖x t‖ ^ 2 +
          ((deriv lam t * eps t ^ 2 - deriv eps t) / 2) *
            ‖tikhonovMinimizer Φ eps lam t‖ ^ 2 +
          ⟪(γ * deriv eps t / (2 * Real.sqrt (eps t))) •
              (x t - tikhonovMinimizer Φ eps lam t) +
            ((γ - α) * Real.sqrt (eps t)) • deriv x t -
            (γ * Real.sqrt (eps t)) • deriv (tikhonovMinimizer Φ eps lam) t -
            ∇ (tikhonovEnvelope Φ eps lam t) (x t),
            lyapunovVelocity Φ β γ eps lam t₀ x t⟫ -
          (deriv lam t / 2) *
            ‖∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)‖ ^ 2 := by
  have hx_iff := isStrongGlobalSolution_iff.1 hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi hx_iff.2.2.2.1,
    InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi hx_iff.2.2.2.2.1,
    ae_hasDerivAt_tikhonovMinimizer hΦ hconv hlsc hlam_pos heps_pos hlam_c1 heps_c1,
    hx_iff.2.2.2.2.2] with t ht hddx hdG hdxε hode
  have hlam_t : 0 < lam t := hlam_pos t ht.le
  have heps_t : 0 < eps t := heps_pos t ht.le
  have hd_lam := (hasDerivAt_of_contDiffOn_gt hlam_c1 ht).1
  have hd_eps := (hasDerivAt_of_contDiffOn_gt heps_c1 ht).1
  have hdx := (hx.hasDerivAt_of_gt ht).1
  have hddx' : HasDerivAt (derivWithin x (Ici t₀)) (deriv (deriv x) t) t := by
    have heq : derivWithin x (Ici t₀) =ᶠ[𝓝 t] deriv x := by
      filter_upwards [Ioi_mem_nhds ht] with s hs using (hx.hasDerivAt_of_gt hs).2
    rwa [← (hddx.congr_of_eventuallyEq heq.symm).deriv] at hddx
  have hd_γsq : HasDerivAt (fun s ↦ γ * Real.sqrt (eps s))
      (γ * deriv eps t / (2 * Real.sqrt (eps t))) t := by
    convert (hd_eps.sqrt heps_t.ne').const_mul γ using 1; ring
  have hdv_raw : HasDerivAt (lyapunovVelocity Φ β γ eps lam t₀ x)
      ((γ * Real.sqrt (eps t)) • (deriv x t - deriv (tikhonovMinimizer Φ eps lam) t) +
        (γ * deriv eps t / (2 * Real.sqrt (eps t))) • (x t - tikhonovMinimizer Φ eps lam t) +
        deriv (deriv x) t +
        β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t) t :=
    (((hd_γsq.smul (hdx.fun_sub hdxε)).fun_add hddx').fun_add
      (hdG.const_smul β)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ lyapunovVelocity_apply Φ β γ eps lam t₀ x s)
  set v' := (γ * deriv eps t / (2 * Real.sqrt (eps t))) •
      (x t - tikhonovMinimizer Φ eps lam t) +
    ((γ - α) * Real.sqrt (eps t)) • deriv x t -
    (γ * Real.sqrt (eps t)) • deriv (tikhonovMinimizer Φ eps lam) t -
    ∇ (tikhonovEnvelope Φ eps lam t) (x t)
  have hv'_eq : (γ * Real.sqrt (eps t)) • (deriv x t - deriv (tikhonovMinimizer Φ eps lam) t) +
      (γ * deriv eps t / (2 * Real.sqrt (eps t))) • (x t - tikhonovMinimizer Φ eps lam t) +
      deriv (deriv x) t +
      β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t = v' := by
    have hode' : deriv (deriv x) t +
        β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t =
        -((α * Real.sqrt (eps t)) • deriv x t) -
          ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by
      calc deriv (deriv x) t +
            β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t
          = (deriv (deriv x) t + (α * Real.sqrt (eps t)) • deriv x t +
              β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t +
              ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t) -
            (α * Real.sqrt (eps t)) • deriv x t -
            ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by abel
        _ = _ := by rw [hode]; abel
    simp only [v', gradient_tikhonovEnvelope hΦ hconv hlsc hlam_t (x t)]
    calc _ = (γ * Real.sqrt (eps t)) • (deriv x t - deriv (tikhonovMinimizer Φ eps lam) t) +
          (γ * deriv eps t / (2 * Real.sqrt (eps t))) • (x t - tikhonovMinimizer Φ eps lam t) +
          (deriv (deriv x) t +
            β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t) := by abel
      _ = _ := by rw [hode']; module
  rw [hv'_eq] at hdv_raw
  have hdv_sq : HasDerivAt (fun s ↦ ‖lyapunovVelocity Φ β γ eps lam t₀ x s‖ ^ 2 / 2)
      ⟪v', lyapunovVelocity Φ β γ eps lam t₀ x t⟫ t := by
    have hd_comm : (⟪lyapunovVelocity Φ β γ eps lam t₀ x t, v'⟫ +
        ⟪v', lyapunovVelocity Φ β γ eps lam t₀ x t⟫) / 2 =
        ⟪v', lyapunovVelocity Φ β γ eps lam t₀ x t⟫ := by
      rw [real_inner_comm v' (lyapunovVelocity Φ β γ eps lam t₀ x t)]; ring
    rw [← hd_comm]
    exact ((hdv_raw.inner ℝ hdv_raw).div_const 2).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp)
  have hdφx := hasDerivAt_tikhonovEnvelope_along_traj hΦ hconv hlsc hd_lam hd_eps hlam_t hdx
  have hdφm := hasDerivAt_tikhonovEnvelope_tikhonovMinimizer hΦ hconv hlsc
    hd_lam hd_eps hlam_t heps_t
  have hdE := ((hdφx.fun_sub hdφm).fun_add hdv_sq).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ lyapunovEnergy_apply Φ β γ eps lam t₀ x s)
  rw [hdE.deriv]; ring

/-- Almost-everywhere Lyapunov energy differential inequality on `[t₁, +∞)` for a strong global
solution `x` under the asymptotic parameter assumptions on `eps` and `lam`. -/
theorem ae_lyapunovEnergy_deriv_le {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0) :
    ∃ t₁ > t₀, (∀ t ≥ t₁, 0 ≤ forcingTerm β γ a c eps lam t) ∧
      ∀ᵐ t ∂volume.restrict (Ici t₁),
        deriv (lyapunovEnergy Φ β γ eps lam t₀ x) t +
          dampingRate α γ eps t * lyapunovEnergy Φ β γ eps lam t₀ x t +
          (β / 2) * ‖∇ (tikhonovEnvelope Φ eps lam t) (x t)‖ ^ 2 ≤
        (forcingTerm β γ a c eps lam t / 2) * ‖minNormMinimizer Φ‖ ^ 2 := by
  have hγ_pos : 0 < γ := (half_pos hα).trans_le hγ_lo
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (eps t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp heps_lim
  have hev_force : ∀ᶠ t in atTop, γ * β * Real.sqrt (eps t) / 2 ≤ 1 := by
    have hlim : Tendsto (fun t ↦ γ * β * Real.sqrt (eps t) / 2) atTop (𝓝 0) := by
      simpa using ((tendsto_const_nhds (x := γ * β)).mul hsqrt_lim).div_const 2
    exact (hlim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
  set C_G := (2 * γ / a + 2 * (α - γ)) * β ^ 2 +
    (2 + (γ / (3 * a * (α - γ + 1)))⁻¹) * β ^ 2 * (α - γ - γ / a)
  have hev_G : ∀ᶠ t in atTop, C_G * Real.sqrt (eps t) ≤ β := by
    have hlim : Tendsto (fun t ↦ C_G * Real.sqrt (eps t)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := C_G)).mul hsqrt_lim
    exact (hlim.eventually (gt_mem_nhds hβ)).mono fun _ h ↦ h.le
  obtain ⟨t₁, ht₁_all⟩ := eventually_atTop.1 <| (eventually_gt_atTop t₀).and
    (hassump0.and (hassump1.and (hassump2.and (hev_force.and hev_G))))
  obtain ⟨ht₁_gt, _⟩ := ht₁_all t₁ le_rfl
  have hforce_coef_ge : ∀ t ≥ t₁,
      0 ≤ deriv lam t * eps t ^ 2 - deriv eps t +
        γ * β * deriv eps t * Real.sqrt (eps t) / 2 := fun t ht ↦ by
    have ht_gt : t₀ < t := ht₁_gt.trans_le ht
    have h1 := mul_nonneg (hdlam t ht_gt) (sq_nonneg (eps t))
    have h2 := mul_nonneg (neg_nonneg.2 (hdeps t ht_gt)) (sub_nonneg.2 (ht₁_all t ht).2.2.2.2.1)
    linarith
  have hforce_nn : ∀ t ≥ t₁, 0 ≤ forcingTerm β γ a c eps lam t := fun t ht ↦ by
    rw [forcingTerm_apply]
    have h2 : 0 ≤ γ * (2 * a + c * γ) * Real.sqrt (eps t) *
        (2 * deriv lam t / lam t - deriv eps t / eps t) ^ 2 := by positivity
    linarith [hforce_coef_ge t ht]
  refine ⟨t₁, ht₁_gt, hforce_nn, ?_⟩
  have hsub : Ici t₁ ⊆ Ioi t₀ := fun t ht ↦ ht₁_gt.trans_le ht
  filter_upwards [ae_restrict_mem measurableSet_Ici,
    ae_restrict_of_ae_restrict_of_subset hsub
      (ae_hasDerivAt_lyapunovEnergy_Ioi hΦ hconv hlsc γ hlam_pos heps_pos hlam_c1 heps_c1 hx),
    ae_restrict_of_ae_restrict_of_subset hsub
      (ae_norm_deriv_tikhonovMinimizer_le hΦ hconv hlsc hlam_pos heps_pos hlam_c1 heps_c1
        hdlam hdeps)] with t ht hdE hdxε
  have ht_gt : t₀ < t := ht₁_gt.trans_le ht
  have hlam_t : 0 < lam t := hlam_pos t ht_gt.le
  have heps_t : 0 < eps t := heps_pos t ht_gt.le
  obtain ⟨_, h0, h1, h2, _, hG⟩ := ht₁_all t ht
  rw [(hasDerivAt_one_div_sqrt_of_pos
    (hasDerivAt_of_contDiffOn_gt heps_c1 ht_gt).1 heps_t).deriv] at h0
  have hsc_raw := strong_convexity_tikhonovEnvelope (eps := eps) hΦ hconv hlsc hlam_t (x t)
    (tikhonovMinimizer Φ eps lam t)
  rw [gradient_tikhonovEnvelope hΦ hconv hlsc hlam_t (x t),
    ← neg_sub (x t) (tikhonovMinimizer Φ eps lam t), inner_neg_right, norm_neg,
    real_inner_comm (x t - tikhonovMinimizer Φ eps lam t)] at hsc_raw
  have hΔφ_nn : 0 ≤ tikhonovEnvelope Φ eps lam t (x t) -
      tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) :=
    le_trans (by positivity)
      (half_eps_mul_norm_sub_tikhonovMinimizer_sq_le hΦ hconv hlsc hlam_t heps_t (x t))
  have hv_eq : lyapunovVelocity Φ β γ eps lam t₀ x t =
      (γ * Real.sqrt (eps t)) • (x t - tikhonovMinimizer Φ eps lam t) +
        deriv x t + β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) := by
    rw [lyapunovVelocity_apply, (hx.hasDerivAt_of_gt ht_gt).2]
  rw [hdE, dampingRate_apply, lyapunovEnergy_apply, forcingTerm_apply,
    gradient_tikhonovEnvelope hΦ hconv hlsc hlam_t (x t), hv_eq]
  exact pointwise_lyapunovEnergy_differential_bound hβ hγ_pos hγ_hi ha hc
    heps_t hlam_t (hdlam t ht_gt) (hdeps t ht_gt) hΔφ_nn (by linarith) hdxε
    (norm_tikhonovMinimizer_le_minNormMinimizer hΦ hconv hlsc hmin hlam_t heps_t)
    (h0.trans (min_le_left _ _)) (h0.trans (min_le_right _ _))
    h1 h2 (hforce_coef_ge t ht) hG

private lemma continuousOn_dampingRate_Ioi {α γ t₀ : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ContinuousOn (dampingRate α γ eps) (Ioi t₀) := by
  have heps_cont : ContinuousOn eps (Ioi t₀) := heps_c1.continuousOn.mono Ioi_subset_Ici_self
  rw [dampingRate_def]
  exact (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn heps_cont)).sub
    ((continuousOn_deriv_of_contDiffOn_Ioi heps_c1).div (continuousOn_const.mul heps_cont)
      fun s hs ↦ mul_ne_zero two_ne_zero (heps_pos s hs.le).ne')

private lemma hasDerivAt_integratingFactor_of_gt {α γ t₀ t₁ t : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (ht₁ : t₀ < t₁) (ht : t₀ < t) :
    HasDerivAt (integratingFactor α γ eps t₁)
      (integratingFactor α γ eps t₁ t * dampingRate α γ eps t) t := by
  have hμ_cont := continuousOn_dampingRate_Ioi (α := α) (γ := γ) heps_pos heps_c1
  set m := (t₀ + min t₁ t) / 2
  have hm_gt : t₀ < m := by simp only [m]; linarith [lt_min ht₁ ht]
  have hm_lt_t₁ : m < t₁ := by simp only [m]; linarith [min_le_left t₁ t, lt_min ht₁ ht]
  have hm_lt_t : m < t := by simp only [m]; linarith [min_le_right t₁ t, lt_min ht₁ ht]
  let g : ℝ → ℝ := fun s ↦ dampingRate α γ eps (max s m)
  have hg_cont : Continuous g :=
    hμ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦
      hm_gt.trans_le (le_max_right s m)
  have hd_int : HasDerivAt (fun u ↦ ∫ r in t₁..u, g r) (dampingRate α γ eps t) t := by
    have h := (hg_cont.integral_hasStrictDerivAt t₁ t).hasDerivAt
    rwa [show g t = dampingRate α γ eps t from congrArg _ (max_eq_left hm_lt_t.le)] at h
  have hd_μ : HasDerivAt (fun u ↦ ∫ r in t₁..u, dampingRate α γ eps r)
      (dampingRate α γ eps t) t := by
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hm_lt_t] with u hu
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    exact (congrArg (dampingRate α γ eps)
      (max_eq_left ((le_min hm_lt_t₁.le (mem_Ioi.1 hu).le).trans hr.1))).symm
  rw [integratingFactor_def]
  simpa only [integratingFactor_apply] using hd_μ.exp

/-- Integral squared-gradient and integrating-factor Lyapunov energy estimates on `[t₁, +∞)` for a
strong global solution `x` under the asymptotic parameter assumptions on `eps` and `lam`. -/
theorem lyapunov_energy_and_gradient_estimates {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0) :
    ∃ t₁ > t₀, ∀ t ≥ t₁,
      0 ≤ forcingTerm β γ a c eps lam t ∧
      IntervalIntegrable (fun s ↦ ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2) volume t₁ t ∧
      IntervalIntegrable (forcingTerm β γ a c eps lam) volume t₁ t ∧
      IntervalIntegrable (fun s ↦ integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s)
        volume t₁ t ∧
      β * (∫ s in t₁..t, ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2) ≤
        2 * lyapunovEnergy Φ β γ eps lam t₀ x t₁ +
          ‖minNormMinimizer Φ‖ ^ 2 * ∫ s in t₁..t, forcingTerm β γ a c eps lam s ∧
      lyapunovEnergy Φ β γ eps lam t₀ x t ≤
        (‖minNormMinimizer Φ‖ ^ 2 / (2 * integratingFactor α γ eps t₁ t)) *
          (∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) +
          (integratingFactor α γ eps t₁ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁) /
            integratingFactor α γ eps t₁ t := by
  obtain ⟨t₁, ht₁_gt, hforce_nn, hae_ineq⟩ := ae_lyapunovEnergy_deriv_le hΦ hconv hlsc hmin
    hα hβ hγ_lo hγ_hi ha hc hlam_pos heps_pos hlam_c1 heps_c1 hdlam hdeps heps_lim hx
    hassump0 hassump1 hassump2
  refine ⟨t₁, ht₁_gt, fun t ht ↦ ?_⟩
  set E := lyapunovEnergy Φ β γ eps lam t₀ x
  set Γ := integratingFactor α γ eps t₁
  set g := forcingTerm β γ a c eps lam
  have hsub_ioi : Icc t₁ t ⊆ Ioi t₀ := fun s hs ↦ ht₁_gt.trans_le hs.1
  have hsub_ici : Icc t₁ t ⊆ Ici t₀ := fun s hs ↦ (ht₁_gt.trans_le hs.1).le
  obtain ⟨KE, hKE⟩ := exists_lipschitzOnWith_lyapunovEnergy_Icc hΦ hconv hlsc ht₁_gt ht
    hlam_pos heps_pos hlam_c1 heps_c1 hx
  obtain ⟨KG_lip, hKG_lip⟩ := (isStrongGlobalSolution_iff.1 hx).2.2.2.2.1 t₁ t ht₁_gt.le ht
  have hx_cont : ContinuousOn x (Icc t₁ t) := fun s hs ↦
    ((hx.hasDerivAt_of_gt (hsub_ioi hs)).1.continuousAt).continuousWithinAt
  have heps_cont : ContinuousOn eps (Icc t₁ t) := heps_c1.continuousOn.mono hsub_ici
  have hlam_cont : ContinuousOn lam (Icc t₁ t) := hlam_c1.continuousOn.mono hsub_ici
  have hdlam_cont := (continuousOn_deriv_of_contDiffOn_Ioi hlam_c1).mono hsub_ioi
  have hdeps_cont := (continuousOn_deriv_of_contDiffOn_Ioi heps_c1).mono hsub_ioi
  have hgrad_sq_cont : ContinuousOn
      (fun s ↦ ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2) (uIcc t₁ t) := by
    rw [uIcc_of_le ht]
    exact ((hKG_lip.continuousOn.add (heps_cont.smul hx_cont)).congr fun s hs ↦
      gradient_tikhonovEnvelope hΦ hconv hlsc (hlam_pos s (hsub_ici hs)) (x s)).norm.pow 2
  have hg_cont_Icc : ContinuousOn g (Icc t₁ t) := by
    change ContinuousOn (forcingTerm β γ a c eps lam) (Icc t₁ t); rw [forcingTerm_def]
    have hsq_cont : ContinuousOn (fun s ↦ Real.sqrt (eps s)) (Icc t₁ t) :=
      Real.continuous_sqrt.comp_continuousOn heps_cont
    have hfrac1 : ContinuousOn (fun s ↦ 2 * deriv lam s / lam s) (Icc t₁ t) :=
      (continuousOn_const.mul hdlam_cont).div hlam_cont fun s hs ↦ (hlam_pos s (hsub_ici hs)).ne'
    have hfrac2 : ContinuousOn (fun s ↦ deriv eps s / eps s) (Icc t₁ t) :=
      hdeps_cont.div heps_cont fun s hs ↦ (heps_pos s (hsub_ici hs)).ne'
    fun_prop
  have hΓ_cont_Icc : ContinuousOn Γ (Icc t₁ t) := fun s hs ↦
    ((hasDerivAt_integratingFactor_of_gt heps_pos heps_c1 ht₁_gt
      (hsub_ioi hs)).continuousAt).continuousWithinAt
  obtain ⟨KΓ, hKΓ⟩ := exists_lipschitzOnWith_Icc_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_integratingFactor_of_gt heps_pos heps_c1 ht₁_gt (hsub_ioi hs))
    (hΓ_cont_Icc.mul ((continuousOn_dampingRate_Ioi heps_pos heps_c1).mono hsub_ioi))
  obtain ⟨KΓE, hKΓE⟩ := lipschitzOnWith_smul_Icc hKΓ hKE
  have hKΓE' : LipschitzOnWith KΓE (fun s ↦ Γ s * E s) (Icc t₁ t) := hKΓE
  have hint_grad : IntervalIntegrable
      (fun s ↦ ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2) volume t₁ t :=
    hgrad_sq_cont.intervalIntegrable
  have hint_g : IntervalIntegrable g volume t₁ t :=
    (by rwa [uIcc_of_le ht] : ContinuousOn g (uIcc t₁ t)).intervalIntegrable
  have hint_Γg : IntervalIntegrable (fun s ↦ Γ s * g s) volume t₁ t :=
    (by rw [uIcc_of_le ht]; exact hΓ_cont_Icc.mul hg_cont_Icc :
      ContinuousOn (fun s ↦ Γ s * g s) (uIcc t₁ t)).intervalIntegrable
  have hint_dE := InnerProductSpace.intervalIntegrable_deriv_of_lipschitzOnWith ht hKE
  have hint_dΓE := InnerProductSpace.intervalIntegrable_deriv_of_lipschitzOnWith ht hKΓE'
  have hftc_E := InnerProductSpace.integral_deriv_eq_sub_of_lipschitzOnWith ht hKE
  have hftc_ΓE := InnerProductSpace.integral_deriv_eq_sub_of_lipschitzOnWith ht hKΓE'
  have hae_Icc : ∀ᵐ s ∂volume.restrict (Icc t₁ t),
      deriv E s + dampingRate α γ eps s * E s +
        (β / 2) * ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2 ≤
      (g s / 2) * ‖minNormMinimizer Φ‖ ^ 2 :=
    ae_restrict_of_ae_restrict_of_subset (fun _ hs ↦ hs.1) hae_ineq
  have h_est1 : β * (∫ s in t₁..t, ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2) ≤
      2 * E t₁ + ‖minNormMinimizer Φ‖ ^ 2 * ∫ s in t₁..t, g s := by
    have hae1 : (fun s ↦ deriv E s + (β / 2) * ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2)
        ≤ᵐ[volume.restrict (Icc t₁ t)] fun s ↦ (‖minNormMinimizer Φ‖ ^ 2 / 2) * g s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_Icc] with s hs hineq
      have hs_gt : t₀ < s := hsub_ioi hs
      have hμ_nn : 0 ≤ dampingRate α γ eps s := by
        rw [dampingRate_apply]
        have h1 : 0 ≤ (α - γ) * Real.sqrt (eps s) :=
          mul_nonneg (sub_pos.2 hγ_hi).le (Real.sqrt_nonneg _)
        have h2 : deriv eps s / (2 * eps s) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (hdeps s hs_gt) (by linarith [heps_pos s hs_gt.le])
        linarith
      have hE_nn := lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x
        (hlam_pos s hs_gt.le) (heps_pos s hs_gt.le)
      linarith [mul_nonneg hμ_nn hE_nn]
    have hmono := intervalIntegral.integral_mono_ae_restrict ht
      (hint_dE.add (hint_grad.const_mul (β / 2)))
      (hint_g.const_mul (‖minNormMinimizer Φ‖ ^ 2 / 2)) hae1
    rw [intervalIntegral.integral_add hint_dE (hint_grad.const_mul (β / 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc_E] at hmono
    have hEt_nn := lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x
      (hlam_pos t (ht₁_gt.trans_le ht).le) (heps_pos t (ht₁_gt.trans_le ht).le)
    linarith
  have h_est2 : E t ≤ (‖minNormMinimizer Φ‖ ^ 2 / (2 * Γ t)) * (∫ s in t₁..t, Γ s * g s) +
      (Γ t₁ * E t₁) / Γ t := by
    have hae_dE_Icc : ∀ᵐ s ∂volume.restrict (Icc t₁ t), HasDerivAt E (deriv E s) s := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      exact InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo hKE
    have hae2 : (deriv fun r ↦ Γ r * E r)
        ≤ᵐ[volume.restrict (Icc t₁ t)] fun s ↦ (‖minNormMinimizer Φ‖ ^ 2 / 2) * (Γ s * g s) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hae_Icc, hae_dE_Icc] with s hs hineq hdEs
      have hdΓs := hasDerivAt_integratingFactor_of_gt (α := α) (γ := γ)
        heps_pos heps_c1 ht₁_gt (hsub_ioi hs)
      have hd_prod : deriv (fun r ↦ Γ r * E r) s =
          Γ s * (deriv E s + dampingRate α γ eps s * E s) := by
        change deriv (integratingFactor α γ eps t₁ * E) s = _
        rw [(hdΓs.mul hdEs).deriv]; ring
      have hgrad_nn : 0 ≤ (β / 2) * ‖∇ (tikhonovEnvelope Φ eps lam s) (x s)‖ ^ 2 := by positivity
      have hm := mul_le_mul_of_nonneg_left
        (show deriv E s + dampingRate α γ eps s * E s ≤ (g s / 2) * ‖minNormMinimizer Φ‖ ^ 2
          by linarith) (integratingFactor_pos α γ eps t₁ s).le
      rw [hd_prod]; linarith
    have hmono := intervalIntegral.integral_mono_ae_restrict ht hint_dΓE
      (hint_Γg.const_mul (‖minNormMinimizer Φ‖ ^ 2 / 2)) hae2
    rw [intervalIntegral.integral_const_mul, hftc_ΓE] at hmono
    have hΓt_pos : 0 < Γ t := integratingFactor_pos α γ eps t₁ t
    have hdiv := (le_div_iff₀ hΓt_pos).2
      (show E t * Γ t ≤ (‖minNormMinimizer Φ‖ ^ 2 / 2) * (∫ s in t₁..t, Γ s * g s) + Γ t₁ * E t₁
        by linarith)
    exact hdiv.trans_eq (by field_simp)
  exact ⟨hforce_nn t ht, hint_grad, hint_g, hint_Γg, h_est1, h_est2⟩

end MainLyapunovTheorem

/-! ### 4. Moreau Envelope Bounds and Strong Convergence (Theorem 6) -/

section ConvergenceBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pointwise Moreau envelope suboptimality, proximal objective suboptimality, squared proximal
displacement, and squared distance to the Tikhonov minimizer bounded in terms of `lyapunovEnergy`
at any time `t` with `0 < lam t` and `0 < eps t`. -/
theorem moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    (β γ : ℝ) {eps lam : ℝ → ℝ} (t₀ : ℝ) (x : ℝ → H) {t : ℝ}
    (hlam : 0 < lam t) (heps : 0 < eps t) :
    moreauEnvelope Φ (lam t).toNNReal (x t) - optValue Φ ≤
      lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 ∧
    (Φ (proximalMap Φ (lam t).toNNReal (x t))).toReal - optValue Φ ≤
      lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 ∧
    ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 ≤
      2 * lam t * lyapunovEnergy Φ β γ eps lam t₀ x t +
        lam t * eps t * ‖minNormMinimizer Φ‖ ^ 2 ∧
    ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤
      2 * lyapunovEnergy Φ β γ eps lam t₀ x t / eps t := by
  set xStar := minNormMinimizer Φ
  set E_t := lyapunovEnergy Φ β γ eps lam t₀ x t
  have hlnn : 0 < (lam t).toNNReal := Real.toNNReal_pos.2 hlam
  have hopt_xStar := moreauEnvelope_minNormMinimizer hΦ hconv hlsc hmin hlnn
  have hmin_tik : tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) ≤
      tikhonovEnvelope Φ eps lam t xStar :=
    isMinOn_univ_iff.1 (gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc
      hlam heps).2 xStar
  have hE_def : E_t = tikhonovEnvelope Φ eps lam t (x t) -
      tikhonovEnvelope Φ eps lam t (tikhonovMinimizer Φ eps lam t) +
      ‖lyapunovVelocity Φ β γ eps lam t₀ x t‖ ^ 2 / 2 :=
    lyapunovEnergy_apply Φ β γ eps lam t₀ x t
  have hv_nn : 0 ≤ ‖lyapunovVelocity Φ β γ eps lam t₀ x t‖ ^ 2 / 2 := by positivity
  have hb1 : moreauEnvelope Φ (lam t).toNNReal (x t) - optValue Φ ≤
      E_t + (eps t / 2) * ‖xStar‖ ^ 2 := by
    have htx := tikhonovEnvelope_apply Φ eps lam t (x t)
    have hts := tikhonovEnvelope_apply Φ eps lam t xStar
    rw [hopt_xStar] at hts
    have hx_nn : 0 ≤ (eps t / 2) * ‖x t‖ ^ 2 := by positivity
    linarith
  obtain ⟨hdecomp, hprox_nn⟩ := moreauEnvelope_sub_optValue_eq hΦ hconv hlsc hmin hlnn (x t)
  rw [Real.coe_toNNReal (lam t) hlam.le] at hdecomp
  have hb2 : (Φ (proximalMap Φ (lam t).toNNReal (x t))).toReal - optValue Φ ≤
      E_t + (eps t / 2) * ‖xStar‖ ^ 2 := by
    have : 0 ≤ ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 / (2 * lam t) := by positivity
    linarith
  have hb3 : ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 ≤
      2 * lam t * E_t + lam t * eps t * ‖xStar‖ ^ 2 := by
    have hm := (div_le_iff₀ (by positivity : 0 < 2 * lam t)).1
      (show ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 / (2 * lam t) ≤
        E_t + (eps t / 2) * ‖xStar‖ ^ 2 by linarith)
    linarith
  have hb4 : ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤ 2 * E_t / eps t := by
    have hqg := half_eps_mul_norm_sub_tikhonovMinimizer_sq_le hΦ hconv hlsc hlam heps (x t)
    rw [le_div_iff₀ heps]; linarith
  exact ⟨hb1, hb2, hb3, hb4⟩

/-- Strong convergence `x(t) → minNormMinimizer Φ` as `t → +∞` whenever `lam` and `eps` are
positive on `[t₀, +∞)` with `eps(t) → 0`, `lam(t) * eps(t) → 0`, and
`lyapunovEnergy Φ β γ eps lam t₀ x t / eps t → 0`. -/
theorem tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {β γ t₀ : ℝ} {eps lam : ℝ → ℝ} {x : ℝ → H}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hA0 : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0))
    (hE_div : Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / eps t) atTop (𝓝 0)) :
    Tendsto x atTop (𝓝 (minNormMinimizer Φ)) := by
  have hsq_lim : Tendsto (fun t ↦ ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
      (by simpa only [mul_zero] using hE_div.const_mul 2)
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact ((moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
      β γ t₀ x (hlam_pos t ht) (heps_pos t ht)).2.2.2).trans_eq (by ring)
  have hdist_tik : Tendsto (fun t ↦ ‖x t - tikhonovMinimizer Φ eps lam t‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  have htik_lim := tendsto_iff_norm_sub_tendsto_zero.1
    (tendsto_tikhonovMinimizer_minNormMinimizer hΦ hconv hlsc hmin hlam_pos heps_pos heps_lim hA0)
  refine tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    (by simpa only [add_zero] using hdist_tik.add htik_lim)
  simpa only [sub_add_sub_cancel] using
    norm_add_le (x t - tikhonovMinimizer Φ eps lam t)
      (tikhonovMinimizer Φ eps lam t - minNormMinimizer Φ)

/-- Combined half-line `[t₀, +∞)` Moreau envelope, proximal objective, proximal displacement, and
Tikhonov minimizer bounds together with strong convergence `x(t) → minNormMinimizer Φ` when
`eps(t) → 0`, `lam(t) * eps(t) → 0`, and `lyapunovEnergy Φ β γ eps lam t₀ x t / eps t → 0`. -/
theorem convergence_and_bounds_of_lyapunovEnergy {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    (β γ : ℝ) {eps lam : ℝ → ℝ} {t₀ : ℝ} (x : ℝ → H)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t) :
    (∀ t ≥ t₀,
      moreauEnvelope Φ (lam t).toNNReal (x t) - optValue Φ ≤
        lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 ∧
      (Φ (proximalMap Φ (lam t).toNNReal (x t))).toReal - optValue Φ ≤
        lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2 ∧
      ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2 ≤
        2 * lam t * lyapunovEnergy Φ β γ eps lam t₀ x t +
          lam t * eps t * ‖minNormMinimizer Φ‖ ^ 2 ∧
      ‖x t - tikhonovMinimizer Φ eps lam t‖ ^ 2 ≤
        2 * lyapunovEnergy Φ β γ eps lam t₀ x t / eps t) ∧
    (Tendsto eps atTop (𝓝 0) →
      Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0) →
      Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / eps t) atTop (𝓝 0) →
      Tendsto x atTop (𝓝 (minNormMinimizer Φ))) :=
  ⟨fun t ht ↦ moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin β γ t₀ x
      (hlam_pos t ht) (heps_pos t ht),
    fun heps_lim hA0 hE_div ↦
      tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero hΦ hconv hlsc hmin
        hlam_pos heps_pos heps_lim hA0 hE_div⟩

end ConvergenceBounds

/-! ### 5. Counterexample to Strong Trajectory Convergence Without `\eqref{A_0}` -/

section ErratumCounterexample

private def absSubOne (z : ℝ) : EReal := ((|z - 1| : ℝ) : EReal)

private lemma absSubOne_props :
    IsProper absSubOne ∧
      Convex ℝ {p : ℝ × ℝ | absSubOne p.1 ≤ p.2} ∧
      LowerSemicontinuous absSubOne ∧
      {z : ℝ | IsMinOn absSubOne univ z} = {1} := by
  have hprop : IsProper absSubOne := isProper_coe (fun z : ℝ ↦ |z - 1|)
  have hconv : Convex ℝ {p : ℝ × ℝ | absSubOne p.1 ≤ p.2} := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [absSubOne, mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp₁ hp₂ ⊢
    calc |a * p₁.1 + b * p₂.1 - 1|
        = |a * (p₁.1 - 1) + b * (p₂.1 - 1)| :=
          congrArg abs (by linarith)
      _ ≤ a * |p₁.1 - 1| + b * |p₂.1 - 1| := by
          simpa only [abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
            abs_add_le (a * (p₁.1 - 1)) (b * (p₂.1 - 1))
      _ ≤ a * p₁.2 + b * p₂.2 :=
          add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
  have hlsc : LowerSemicontinuous absSubOne :=
    (continuous_coe_real_ereal.comp
      (by fun_prop : Continuous fun z : ℝ ↦ |z - 1|)).lowerSemicontinuous
  have hmin_set : {z : ℝ | IsMinOn absSubOne univ z} = {1} := by
    ext z
    simp only [absSubOne, mem_ofPred_eq, mem_singleton_iff, isMinOn_univ_iff,
      EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ sub_eq_zero.1 (abs_nonpos_iff.1 (by simpa using h 1)),
      fun hz y ↦ by subst hz; simp [abs_nonneg]⟩
  exact ⟨hprop, hconv, hlsc, hmin_set⟩

private lemma proximalMap_absSubOne_eq_one {τ : ℝ≥0} (hτ : 0 < τ) {y : ℝ}
    (hy : |y - 1| ≤ (τ : ℝ)) :
    proximalMap absSubOne τ y = 1 ∧
      moreauEnvelope absSubOne τ y = (y - 1) ^ 2 / (2 * (τ : ℝ)) := by
  obtain ⟨hprop, hconv, hlsc, -⟩ := absSubOne_props
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  set p := proximalMap absSubOne τ y
  have heq := moreauEnvelope_eq_toReal_add_div hprop hconv hlsc hτ y
  have hle := moreauEnvelope_le_toReal_add_div hprop hconv hlsc hτ y
    (z := (1 : ℝ)) (EReal.coe_ne_top _)
  rw [heq] at hle
  change (absSubOne p).toReal + ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) ≤
    (absSubOne 1).toReal + ‖y - 1‖ ^ 2 / (2 * (τ : ℝ)) at hle
  simp only [absSubOne, EReal.toReal_coe, sub_self, abs_zero, zero_add,
    Real.norm_eq_abs, sq_abs] at hle
  have hmul : 2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2 ≤ (y - 1) ^ 2 := by
    have hdiv : (2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2) / (2 * (τ : ℝ)) ≤
        (y - 1) ^ 2 / (2 * (τ : ℝ)) := by
      rwa [show (2 * (τ : ℝ) * |p - 1| + (y - p) ^ 2) / (2 * (τ : ℝ)) =
        |p - 1| + (y - p) ^ 2 / (2 * (τ : ℝ)) by field_simp]
    exact (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * (τ : ℝ))).1 hdiv
  have hprod : (y - 1) * (p - 1) ≤ (τ : ℝ) * |p - 1| :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul_of_nonneg_right hy (abs_nonneg _)
  have hp_eq : p = 1 :=
    sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm (by nlinarith) (sq_nonneg _)))
  refine ⟨hp_eq, ?_⟩
  rw [heq]
  change (absSubOne p).toReal + ‖y - p‖ ^ 2 / (2 * (τ : ℝ)) = _
  simp [absSubOne, hp_eq, Real.norm_eq_abs, sq_abs]

private lemma hasDerivAt_sub_one_div_sq {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s - 1) / s ^ 2) ((2 - t) / t ^ 3) t := by
  have hd_num : HasDerivAt (fun s : ℝ ↦ s - 1) 1 t := (hasDerivAt_id t).sub_const 1
  have hd_den : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  convert hd_num.div hd_den (pow_ne_zero 2 ht) using 1
  field_simp; ring

private lemma gradient_moreauEnvelope_absSubOne_half {s : ℝ} (hs : 1 ≤ s) :
    ∇ (moreauEnvelope absSubOne s.toNNReal) (1 / 2) = -1 / (2 * s) := by
  obtain ⟨hprop, hconv, hlsc, -⟩ := absSubOne_props
  have hs_pos : 0 < s := by linarith
  have hprox := (proximalMap_absSubOne_eq_one (Real.toNNReal_pos.2 hs_pos) (y := 1 / 2)
    (by rw [Real.coe_toNNReal s hs_pos.le]; norm_num; linarith)).1
  rw [gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hprop hconv hlsc hs_pos (1 / 2),
    hprox, smul_eq_mul]
  field_simp; ring

private lemma isStrongGlobalSolution_counterexample :
    IsStrongGlobalSolution absSubOne 2 1 (fun t : ℝ ↦ (t - 1) / t ^ 2) (fun t : ℝ ↦ t)
      3 (1 / 2) 0 (fun _ : ℝ ↦ (1 / 2 : ℝ)) := by
  set x : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx_dw : ∀ t ≥ (3 : ℝ), derivWithin x (Ici 3) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Ici 3) (1 / 2 : ℝ)).derivWithin (uniqueDiffOn_Ici 3 t ht)
  have hd_explicit : ∀ s : ℝ, 0 < s →
      HasDerivAt (fun r : ℝ ↦ -1 / (2 * r)) (1 / (2 * s ^ 2)) s := fun s hs ↦ by
    have hd_den : HasDerivAt (fun r : ℝ ↦ 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul 2
    convert (hasDerivAt_const s (-1 : ℝ)).div hd_den (by linarith) using 1
    field_simp; ring
  rw [isStrongGlobalSolution_iff]
  refine ⟨rfl, hx_dw 3 le_rfl, fun t ht ↦ ?_, fun a b ha _ ↦ ?_, fun a b ha _ ↦ ?_, ?_⟩
  · rw [hx_dw t ht]; exact hasDerivWithinAt_const t (Ici 3) (1 / 2 : ℝ)
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun s hs t ht_ab ↦ ?_⟩
    rw [hx_dw s (ha.trans hs.1), hx_dw t (ha.trans ht_ab.1)]; simp
  · refine exists_lipschitzOnWith_Icc_of_hasDerivAt (f' := fun s ↦ 1 / (2 * s ^ 2))
      (fun s hs ↦ ?_) (continuousOn_const.div (continuousOn_const.mul (continuousOn_id.pow 2))
        fun s hs ↦ mul_ne_zero two_ne_zero (pow_ne_zero 2 (by linarith [ha, hs.1])))
    have hs1 : 1 < s := by linarith [ha, hs.1]
    refine (hd_explicit s (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs1] with r hr using
      gradient_moreauEnvelope_absSubOne_half (mem_Ioi.1 hr).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht1 : 1 < t := by linarith [mem_Ioi.1 ht]
    have hdx_eq : deriv x = fun _ ↦ 0 := funext fun s ↦ deriv_const s (1 / 2 : ℝ)
    have hdG_eq : deriv (fun s : ℝ ↦ ∇ (moreauEnvelope absSubOne s.toNNReal) (1 / 2)) t =
        1 / (2 * t ^ 2) := by
      refine ((hd_explicit t (by linarith)).congr_of_eventuallyEq ?_).deriv
      filter_upwards [Ioi_mem_nhds ht1] with r hr using
        gradient_moreauEnvelope_absSubOne_half (mem_Ioi.1 hr).le
    change deriv (deriv x) t + (2 * Real.sqrt ((t - 1) / t ^ 2)) • deriv x t +
      (1 : ℝ) • deriv (fun s : ℝ ↦ ∇ (moreauEnvelope absSubOne s.toNNReal) (1 / 2)) t +
      ∇ (moreauEnvelope absSubOne t.toNNReal) (1 / 2) +
      ((t - 1) / t ^ 2) • (1 / 2 : ℝ) = 0
    rw [hdx_eq, deriv_const, hdG_eq, gradient_moreauEnvelope_absSubOne_half ht1.le]
    simp only [smul_eq_mul, mul_zero, zero_add, one_mul]
    have ht_ne : t ≠ 0 := by linarith
    field_simp; ring

private lemma tendsto_lyapunovEnergy_div_eps_counterexample :
    Tendsto (fun t ↦ lyapunovEnergy absSubOne 1 1
        (fun s : ℝ ↦ (s - 1) / s ^ 2) (fun s : ℝ ↦ s) 3 (fun _ : ℝ ↦ (1 / 2 : ℝ)) t /
      ((t - 1) / t ^ 2)) atTop (𝓝 0) := by
  obtain ⟨hprop, hconv, hlsc, -⟩ := absSubOne_props
  set lam : ℝ → ℝ := fun s ↦ s
  set eps : ℝ → ℝ := fun s ↦ (s - 1) / s ^ 2
  set x : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hx_dw : ∀ t ≥ (3 : ℝ), derivWithin x (Ici 3) t = 0 := fun t ht ↦
    (hasDerivWithinAt_const t (Ici 3) (1 / 2 : ℝ)).derivWithin (uniqueDiffOn_Ici 3 t ht)
  have hupper_lim : Tendsto (fun t : ℝ ↦ 1 / (t - 1)) atTop (𝓝 0) :=
    ((tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).inv_tendsto_atTop).congr
      fun t ↦ by simp [sub_eq_add_neg]
  refine squeeze_zero' ?_ ?_ hupper_lim
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have hl_pos : 0 < lam t := by dsimp only [lam]; linarith
    have he_pos : 0 < eps t := by dsimp only [eps]; exact div_pos (by linarith) (by positivity)
    exact div_nonneg (lyapunovEnergy_nonneg hprop hconv hlsc 1 1 3 x hl_pos he_pos) he_pos.le
  · filter_upwards [eventually_ge_atTop (3 : ℝ)] with t ht
    have ht_pos : 0 < t := by linarith
    have ht1_pos : 0 < t - 1 := by linarith
    set u := 2 * t - 1
    have hu_pos : 0 < u := by simp only [u]; linarith
    have hl_pos : 0 < lam t := ht_pos
    have he_pos : 0 < eps t := div_pos ht1_pos (by positivity)
    have htik_eq : tikhonovMinimizer absSubOne eps lam t = t / u := by
      rw [tikhonovMinimizer_def]
      have hsum_pos : 0 < (lam t).toNNReal + (eps t).toNNReal⁻¹ :=
        add_pos (Real.toNNReal_pos.2 hl_pos) (inv_pos.2 (Real.toNNReal_pos.2 he_pos))
      have hge1 : |(0 : ℝ) - 1| ≤ (((lam t).toNNReal + (eps t).toNNReal⁻¹ : ℝ≥0) : ℝ) := by
        rw [NNReal.coe_add, Real.coe_toNNReal _ hl_pos.le, NNReal.coe_inv,
          Real.coe_toNNReal _ he_pos.le]
        have h_inv_nn : 0 ≤ (eps t)⁻¹ := inv_nonneg.2 he_pos.le
        have h_abs : |(0 : ℝ) - 1| = 1 := by norm_num
        rw [h_abs]; dsimp only [lam]; linarith
      rw [(proximalMap_absSubOne_eq_one hsum_pos hge1).1, smul_eq_mul, mul_one]
      dsimp only [lam, eps]
      have h_pos_den : 0 < t * ((t - 1) / t ^ 2) + 1 := by positivity
      field_simp; simp only [u]; ring
    have hmor_half : moreauEnvelope absSubOne (lam t).toNNReal (x t) = 1 / (8 * t) := by
      have hm := (proximalMap_absSubOne_eq_one (Real.toNNReal_pos.2 hl_pos) (y := 1 / 2)
        (by rw [Real.coe_toNNReal _ hl_pos.le]; dsimp only [lam]; norm_num; linarith)).2
      rw [Real.coe_toNNReal _ hl_pos.le] at hm
      dsimp only [lam, x] at hm ⊢; rw [hm]; field_simp; ring
    have hmor_tik : moreauEnvelope absSubOne (lam t).toNNReal
        (tikhonovMinimizer absSubOne eps lam t) = (t - 1) ^ 2 / (2 * t * u ^ 2) := by
      rw [htik_eq]
      have habs_le : |t / u - 1| ≤ lam t := by
        have hsub : t / u - 1 = -(t - 1) / u := by field_simp; simp only [u]; ring
        rw [hsub, abs_div, abs_neg, abs_of_pos ht1_pos, abs_of_pos hu_pos]
        have hle1 : (t - 1) / u ≤ 1 := (div_le_one hu_pos).2 (by simp only [u]; linarith)
        dsimp only [lam]; linarith
      have hm := (proximalMap_absSubOne_eq_one (Real.toNNReal_pos.2 hl_pos)
        (y := t / u) (by rwa [Real.coe_toNNReal _ hl_pos.le])).2
      rw [Real.coe_toNNReal _ hl_pos.le] at hm
      dsimp only [lam] at hm ⊢; rw [hm]; field_simp; simp only [u]; ring
    have hΔφ_eq : tikhonovEnvelope absSubOne eps lam t (x t) -
        tikhonovEnvelope absSubOne eps lam t (tikhonovMinimizer absSubOne eps lam t) =
        1 / (8 * t ^ 2 * u) := by
      rw [tikhonovEnvelope_apply, tikhonovEnvelope_apply, hmor_half, hmor_tik, htik_eq]
      dsimp only [eps, x]; simp only [Real.norm_eq_abs, sq_abs]
      field_simp; simp only [u]; ring
    have hv_le : ‖lyapunovVelocity absSubOne 1 1 eps lam 3 x t‖ ≤ 1 / t := by
      rw [lyapunovVelocity_apply, hx_dw t ht, htik_eq]
      dsimp only [lam, x]
      rw [gradient_moreauEnvelope_absSubOne_half (by linarith)]
      simp only [one_mul, add_zero, smul_eq_mul, Real.norm_eq_abs]
      have hsq_le : Real.sqrt (eps t) ≤ 1 :=
        Real.sqrt_le_one.2 ((div_le_one (by positivity)).2 (by nlinarith))
      have hw_abs : |(1 / 2 : ℝ) - t / u| ≤ 1 / (2 * t) := by
        have hsub : (1 / 2 : ℝ) - t / u = -1 / (2 * u) := by field_simp; simp only [u]; ring
        rw [hsub, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < 2 * u)]
        exact one_div_le_one_div_of_le (by positivity) (by simp only [u]; linarith)
      calc |Real.sqrt (eps t) * ((1 / 2 : ℝ) - t / u) + -1 / (2 * t)|
          ≤ |Real.sqrt (eps t) * ((1 / 2 : ℝ) - t / u)| + |-1 / (2 * t)| :=
            abs_add_le _ _
        _ = Real.sqrt (eps t) * |(1 / 2 : ℝ) - t / u| + 1 / (2 * t) := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_div, abs_neg, abs_one,
              abs_of_pos (by positivity : 0 < 2 * t)]
        _ ≤ 1 * (1 / (2 * t)) + 1 / (2 * t) :=
            add_le_add (mul_le_mul hsq_le hw_abs (abs_nonneg _) zero_le_one) le_rfl
        _ = 1 / t := by ring
    have hv_sq_le : ‖lyapunovVelocity absSubOne 1 1 eps lam 3 x t‖ ^ 2 / 2 ≤ 1 / (2 * t ^ 2) := by
      calc ‖lyapunovVelocity absSubOne 1 1 eps lam 3 x t‖ ^ 2 / 2
          ≤ (1 / t) ^ 2 / 2 := by gcongr
        _ = 1 / (2 * t ^ 2) := by ring
    have hΔφ_le : 1 / (8 * t ^ 2 * u) ≤ 1 / (2 * t ^ 2) :=
      one_div_le_one_div_of_le (by positivity) (by simp only [u]; nlinarith)
    have hsum_half : 1 / (2 * t ^ 2) + 1 / (2 * t ^ 2) = 1 / t ^ 2 := by ring
    have hE_le : lyapunovEnergy absSubOne 1 1 eps lam 3 x t ≤ 1 / t ^ 2 := by
      rw [lyapunovEnergy_apply, hΔφ_eq]; linarith
    calc lyapunovEnergy absSubOne 1 1 eps lam 3 x t / eps t
        ≤ (1 / t ^ 2) / ((t - 1) / t ^ 2) := div_le_div_of_nonneg_right hE_le he_pos.le
      _ = 1 / (t - 1) := by field_simp

/-- Concrete one-dimensional counterexample with `Φ(z) = |z - 1|`, `α = 2`, `β = 1`, `γ = 1`,
`t₀ = 3`, `lam(t) = t`, `eps(t) = (t - 1) / t²`, and constant global solution `x(t) = 1 / 2`: all
standing convex objective and parameter regularity/monotonicity assumptions hold along with
`lim_{t → +∞} eps(t) = 0` and `lim_{t → +∞} lyapunovEnergy Φ 1 1 eps lam 3 x t / eps(t) = 0`, yet
`x(t) = 1 / 2` does not converge to `minNormMinimizer Φ = 1` because `lam(t) * eps(t) → 1 ≠ 0`. -/
theorem counterexample_theorem6_without_prod_tendsto_zero :
    let Φ : ℝ → EReal := fun z ↦ ((|z - 1| : ℝ) : EReal)
    let lam : ℝ → ℝ := fun t ↦ t
    let eps : ℝ → ℝ := fun t ↦ (t - 1) / t ^ 2
    let x : ℝ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    IsProper Φ ∧
    Convex ℝ {p : ℝ × ℝ | Φ p.1 ≤ p.2} ∧
    LowerSemicontinuous Φ ∧
    {z : ℝ | IsMinOn Φ univ z}.Nonempty ∧
    minNormMinimizer Φ = 1 ∧
    ContDiffOn ℝ 1 lam (Ici 3) ∧
    ContDiffOn ℝ 1 eps (Ici 3) ∧
    (∀ t ≥ 3, 0 < lam t ∧ 0 ≤ deriv lam t ∧ 0 < eps t ∧ deriv eps t ≤ 0) ∧
    Tendsto eps atTop (𝓝 0) ∧
    IsStrongGlobalSolution Φ 2 1 eps lam 3 (1 / 2) 0 x ∧
    Tendsto (fun t ↦ lyapunovEnergy Φ 1 1 eps lam 3 x t / eps t) atTop (𝓝 0) ∧
    ¬ Tendsto x atTop (𝓝 (minNormMinimizer Φ)) := by
  change IsProper absSubOne ∧ Convex ℝ {p : ℝ × ℝ | absSubOne p.1 ≤ p.2} ∧
    LowerSemicontinuous absSubOne ∧ {z : ℝ | IsMinOn absSubOne univ z}.Nonempty ∧
    minNormMinimizer absSubOne = 1 ∧ _
  obtain ⟨hprop, hconv, hlsc, hmin_set⟩ := absSubOne_props
  have hmin_ne : {z : ℝ | IsMinOn absSubOne univ z}.Nonempty :=
    hmin_set ▸ singleton_nonempty 1
  have hmin_norm : minNormMinimizer absSubOne = 1 := by
    have hmem : minNormMinimizer absSubOne ∈ {z : ℝ | IsMinOn absSubOne univ z} :=
      isMinOn_minNormMinimizer hconv hlsc hmin_ne
    rwa [hmin_set, mem_singleton_iff] at hmem
  have hlam_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ t) (Ici 3) := contDiff_id.contDiffOn
  have heps_c1 : ContDiffOn ℝ 1 (fun t : ℝ ↦ (t - 1) / t ^ 2) (Ici 3) :=
    (contDiffOn_id.sub contDiffOn_const).div (contDiffOn_id.pow 2) fun t ht ↦
      pow_ne_zero 2 (by linarith [mem_Ici.1 ht])
  have hparam : ∀ t ≥ (3 : ℝ), 0 < t ∧ 0 ≤ deriv (fun s : ℝ ↦ s) t ∧
      0 < (t - 1) / t ^ 2 ∧ deriv (fun s : ℝ ↦ (s - 1) / s ^ 2) t ≤ 0 := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    rw [(hasDerivAt_id' t).deriv, (hasDerivAt_sub_one_div_sq ht_pos.ne').deriv]
    exact ⟨ht_pos, zero_le_one, div_pos (by linarith) (by positivity),
      div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)⟩
  have heps_lim : Tendsto (fun t : ℝ ↦ (t - 1) / t ^ 2) atTop (𝓝 0) := by
    have hdiff : Tendsto (fun t : ℝ ↦ t⁻¹ - t⁻¹ * t⁻¹) atTop (𝓝 (0 - 0 * 0)) :=
      tendsto_inv_atTop_zero.sub (tendsto_inv_atTop_zero.mul tendsto_inv_atTop_zero)
    rw [show (0 : ℝ) - 0 * 0 = 0 by norm_num] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
  have hnot_lim : ¬ Tendsto (fun _ : ℝ ↦ (1 / 2 : ℝ)) atTop (𝓝 (minNormMinimizer absSubOne)) := by
    rw [hmin_norm]
    intro hlim
    have heq := tendsto_nhds_unique tendsto_const_nhds hlim
    norm_num at heq
  exact ⟨hprop, hconv, hlsc, hmin_ne, hmin_norm, hlam_c1, heps_c1, hparam, heps_lim,
    isStrongGlobalSolution_counterexample, tendsto_lyapunovEnergy_div_eps_counterexample,
    hnot_lim⟩

end ErratumCounterexample

end Papers.arxiv_2303_09980

end

end

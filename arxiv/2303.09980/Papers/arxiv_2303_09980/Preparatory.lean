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

public import Papers.arxiv_2303_09980.Defs
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.Variational.DirectMethod

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Preparatory Results and Existence–Uniqueness for `arXiv:2303.09980v1`

This module formalizes Section 2 (preparatory Moreau–Yosida and Tikhonov estimates, first-order
equivalent dynamical formulations, and global Cauchy–Lipschitz well-posedness) together with
Appendix Lemma 7 (continuous-time Opial's lemma) from Mikhail Karapetyants, *"A fast continuous
time approach for non-smooth convex optimization using Tikhonov regularization technique"*
(`arXiv:2303.09980v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.moreauEnvelope_moreauEnvelope_add`,
  `Papers.arxiv_2303_09980.proximalMap_moreauEnvelope_add`: nested Moreau–Yosida semigroup and
  proximal composition identities.
* `Papers.arxiv_2303_09980.hasDerivAt_tikhonovEnvelope_tikhonovMinimizer`,
  `Papers.arxiv_2303_09980.hasDerivWithinAt_tikhonovEnvelope_tikhonovMinimizer`,
  `Papers.arxiv_2303_09980.norm_tikhonovMinimizer_sub_le`,
  `Papers.arxiv_2303_09980.lipschitzOnWith_tikhonovMinimizer_Icc`,
  `Papers.arxiv_2303_09980.norm_deriv_tikhonovMinimizer_le_of_hasDerivAt`,
  `Papers.arxiv_2303_09980.ae_hasDerivAt_tikhonovMinimizer`,
  `Papers.arxiv_2303_09980.ae_norm_deriv_tikhonovMinimizer_le`: time derivative of the minimum
  Tikhonov value and local Lipschitz regularity and a.e. velocity bound for `t ↦ x_{ε(t), λ(t)}`.
* `Papers.arxiv_2303_09980.norm_tikhonovMinimizer_le_minNormMinimizer`,
  `Papers.arxiv_2303_09980.tendsto_tikhonovMinimizer_minNormMinimizer_of_tendsto_add_inv`,
  `Papers.arxiv_2303_09980.tendsto_tikhonovMinimizer_minNormMinimizer`,
  `Papers.arxiv_2303_09980.tikhonovMinimizer_norm_le_and_tendsto`: norm dominance and strong
  convergence `x_{ε(t), λ(t)} → x*` to the minimal-norm global minimizer.
* `Papers.arxiv_2303_09980.firstOrderFieldZero`,
  `Papers.arxiv_2303_09980.firstOrderFieldPos`,
  `Papers.arxiv_2303_09980.firstOrderInitPos`,
  `Papers.arxiv_2303_09980.exists_isStrongGlobalSolution_unique_on_Ici`,
  `Papers.arxiv_2303_09980.existsUnique_isStrongGlobalSolution`: first-order equivalent
  vector fields for `β = 0` and `β > 0`, and global existence and uniqueness of strong global
  solutions on `[t₀, +∞)`.
* `Papers.arxiv_2303_09980.opial_weak_convergence_Ici`,
  `Papers.arxiv_2303_09980.opial_weak_convergence`: continuous-time Opial's lemma on `[t₀, +∞)`
  and `[0, +∞)`.

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 2.1 Lemma 1 (`\label{L_0}`, `L185–196`): `moreauEnvelope_moreauEnvelope_add`,
  `proximalMap_moreauEnvelope_add`.
* Section 2.1 Lemma 2 (`\label{L_1}`, `L200–290`):
  `hasDerivAt_tikhonovEnvelope_tikhonovMinimizer`,
  `hasDerivWithinAt_tikhonovEnvelope_tikhonovMinimizer`, `norm_tikhonovMinimizer_sub_le`,
  `lipschitzOnWith_tikhonovMinimizer_Icc`, `norm_deriv_tikhonovMinimizer_le_of_hasDerivAt`,
  `ae_hasDerivAt_tikhonovMinimizer`, `ae_norm_deriv_tikhonovMinimizer_le`.
* Section 2.1 Lemma 3 (`\label{Tikhonov}`, `\eqref{A_0}`, `\eqref{T_0}`, `\eqref{t_0}`,
  `L294–376`): `norm_tikhonovMinimizer_le_minNormMinimizer`,
  `tendsto_tikhonovMinimizer_minNormMinimizer_of_tendsto_add_inv`,
  `tendsto_tikhonovMinimizer_minNormMinimizer`, `tikhonovMinimizer_norm_le_and_tendsto`.
* Section 2.2 (`L378–422`) and Theorem 4 (`L418–422`): `firstOrderFieldZero`,
  `firstOrderFieldPos`, `firstOrderInitPos`, `exists_isStrongGlobalSolution_unique_on_Ici`,
  `existsUnique_isStrongGlobalSolution`.
* Appendix Lemma 7 (`\label{O}`, `L1276–1288`): `opial_weak_convergence_Ici`,
  `opial_weak_convergence`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Nested Moreau–Yosida Semigroup and Proximal Composition (Lemma 1) -/

section NestedMoreau

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

/-- Semigroup identity for nested Moreau envelopes: for positive parameters `lam` and `mu`,
the `mu`-Moreau envelope of `Φ_{lam}` equals `Φ_{lam + mu}`. -/
theorem moreauEnvelope_moreauEnvelope_add (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    moreauEnvelope (fun y ↦ (moreauEnvelope Φ lam.toNNReal y : EReal)) mu.toNNReal x =
      moreauEnvelope Φ (lam + mu).toNNReal x := by
  rw [Real.toNNReal_add hlam.le hmu.le]
  exact Optimization.moreauEnvelope_moreauEnvelope hΦ hconv hlsc
    (Real.toNNReal_pos.2 hlam) (Real.toNNReal_pos.2 hmu) x

/-- Proximal composition identity for a Moreau envelope: for positive parameters `lam` and `mu`,
`prox_{mu Φ_{lam}}(x) = (lam / (lam + mu)) • x + (mu / (lam + mu)) • prox_{(lam + mu) Φ}(x)`. -/
theorem proximalMap_moreauEnvelope_add (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    proximalMap (fun y ↦ (moreauEnvelope Φ lam.toNNReal y : EReal)) mu.toNNReal x =
      (lam / (lam + mu)) • x + (mu / (lam + mu)) • proximalMap Φ (lam + mu).toNNReal x := by
  rw [Real.toNNReal_add hlam.le hmu.le, Optimization.proximalMap_moreauEnvelope hΦ hconv hlsc
    (Real.toNNReal_pos.2 hlam) (Real.toNNReal_pos.2 hmu) x,
    Real.coe_toNNReal lam hlam.le, Real.coe_toNNReal mu hmu.le]

end NestedMoreau

/-! ### 2. Derivative and Regularity of Tikhonov Minimizers (Lemma 2) -/

section TikhonovRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

private lemma gradient_moreauEnvelope_mono (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {r : ℝ} (hr : 0 < r) (x y : H) :
    0 ≤ ⟪∇ (moreauEnvelope Φ r.toNNReal) x - ∇ (moreauEnvelope Φ r.toNNReal) y, x - y⟫ := by
  have h1 := Optimization.strong_convexity_moreauEnvelope_add_half_norm_sq hΦ hconv hlsc
    (Real.toNNReal_pos.2 hr) 0 x y
  have h2 := Optimization.strong_convexity_moreauEnvelope_add_half_norm_sq hΦ hconv hlsc
    (Real.toNNReal_pos.2 hr) 0 y x
  simp only [zero_div, zero_mul, add_zero, zero_smul] at h1 h2
  rw [← neg_sub x y, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

private lemma norm_gradient_moreauEnvelope_sub_param_le (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (x : H) :
    ‖∇ (moreauEnvelope Φ mu.toNNReal) x - ∇ (moreauEnvelope Φ lam.toNNReal) x‖ ≤
      (2 * |lam - mu| / mu) * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖ := by
  have hg_lam := gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hlam x
  have hg_mu := gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hmu x
  have hsplit : ∇ (moreauEnvelope Φ mu.toNNReal) x - ∇ (moreauEnvelope Φ lam.toNNReal) x =
      ((lam - mu) / mu) • ∇ (moreauEnvelope Φ lam.toNNReal) x +
        mu⁻¹ • (proximalMap Φ lam.toNNReal x - proximalMap Φ mu.toNNReal x) := by
    rw [hg_lam, hg_mu, smul_smul, show (lam - mu) / mu * lam⁻¹ = mu⁻¹ - lam⁻¹ by field_simp]
    module
  have hprox := norm_proximalMap_sub_le_abs_mul_norm_gradient hΦ hconv hlsc hlam hmu x
  rw [hsplit]
  calc ‖((lam - mu) / mu) • ∇ (moreauEnvelope Φ lam.toNNReal) x +
          mu⁻¹ • (proximalMap Φ lam.toNNReal x - proximalMap Φ mu.toNNReal x)‖
      ≤ ‖((lam - mu) / mu) • ∇ (moreauEnvelope Φ lam.toNNReal) x‖ +
          ‖mu⁻¹ • (proximalMap Φ lam.toNNReal x - proximalMap Φ mu.toNNReal x)‖ :=
        norm_add_le _ _
    _ = (|lam - mu| / mu) * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖ +
          mu⁻¹ * ‖proximalMap Φ lam.toNNReal x - proximalMap Φ mu.toNNReal x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hmu,
          Real.norm_of_nonneg (inv_nonneg.2 hmu.le)]
    _ ≤ (|lam - mu| / mu) * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖ +
          mu⁻¹ * (|lam - mu| * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖) := by gcongr
    _ = (2 * |lam - mu| / mu) * ‖∇ (moreauEnvelope Φ lam.toNNReal) x‖ := by field_simp; ring

private lemma gradient_moreauEnvelope_add_inv_zero (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) :
    ∇ (moreauEnvelope Φ (lam t + (eps t)⁻¹).toNNReal) 0 =
      -(eps t • tikhonovMinimizer Φ eps lam t) := by
  have hmu : 0 < lam t + (eps t)⁻¹ := by positivity
  rw [gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hmu 0, zero_sub, smul_neg]
  have hnn : (lam t + (eps t)⁻¹).toNNReal = (lam t).toNNReal + (eps t).toNNReal⁻¹ := by
    ext
    rw [Real.coe_toNNReal _ hmu.le, NNReal.coe_add, Real.coe_toNNReal _ hlam.le, NNReal.coe_inv,
      Real.coe_toNNReal _ heps.le]
  rw [hnn, tikhonovMinimizer_def, smul_smul]
  congr 1
  have h1 : lam t * eps t + 1 ≠ 0 := by positivity
  have h2 : lam t + (eps t)⁻¹ ≠ 0 := hmu.ne'
  field_simp

/-- Pointwise time derivative of the minimum Tikhonov value along differentiable positive curves
`lam` and `eps`:
`(d/dt) φ_{ε(t), λ(t)}(x_{ε(t), λ(t)}) = ((ε'(t) - λ'(t) ε(t)²) / 2) ‖x_{ε(t), λ(t)}‖²`. -/
theorem hasDerivAt_tikhonovEnvelope_tikhonovMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {eps' lam' t : ℝ}
    (hlam : HasDerivAt lam lam' t) (heps : HasDerivAt eps eps' t)
    (hlam_pos : 0 < lam t) (heps_pos : 0 < eps t) :
    HasDerivAt (fun s ↦ tikhonovEnvelope Φ eps lam s (tikhonovMinimizer Φ eps lam s))
      (((eps' - lam' * eps t ^ 2) / 2) * ‖tikhonovMinimizer Φ eps lam t‖ ^ 2) t := by
  let μ : ℝ → ℝ := fun s ↦ lam s + (eps s)⁻¹
  have hμ_deriv : HasDerivAt μ (lam' + -eps' / eps t ^ 2) t :=
    hlam.add (heps.inv heps_pos.ne')
  have hμ_pos : 0 < μ t := by dsimp only [μ]; positivity
  have hmain := hasDerivAt_moreauEnvelope_along_param hΦ hconv hlsc hμ_deriv hμ_pos 0
  have hgrad := gradient_moreauEnvelope_add_inv_zero hΦ hconv hlsc hlam_pos heps_pos
  have hval : -((lam' + -eps' / eps t ^ 2) / 2) *
        ‖∇ (moreauEnvelope Φ (μ t).toNNReal) 0‖ ^ 2 =
      ((eps' - lam' * eps t ^ 2) / 2) * ‖tikhonovMinimizer Φ eps lam t‖ ^ 2 := by
    change -((lam' + -eps' / eps t ^ 2) / 2) *
        ‖∇ (moreauEnvelope Φ (lam t + (eps t)⁻¹).toNNReal) 0‖ ^ 2 = _
    rw [hgrad, norm_neg, norm_smul, Real.norm_of_nonneg heps_pos.le, mul_pow]
    field_simp; ring
  rw [hval] at hmain
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [hlam.continuousAt.eventually (Ioi_mem_nhds hlam_pos),
    heps.continuousAt.eventually (Ioi_mem_nhds heps_pos)] with s hs_lam hs_eps
  exact tikhonovEnvelope_tikhonovMinimizer_eq hΦ hconv hlsc hs_lam hs_eps

/-- Within-interval `[t₀, +∞)` time derivative of the minimum Tikhonov value along positive
parameter curves `lam` and `eps` differentiable within `[t₀, +∞)` at `t ≥ t₀`. -/
theorem hasDerivWithinAt_tikhonovEnvelope_tikhonovMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {eps' lam' t₀ t : ℝ} (ht : t₀ ≤ t)
    (hlam_pos : ∀ s ≥ t₀, 0 < lam s) (heps_pos : ∀ s ≥ t₀, 0 < eps s)
    (hlam : HasDerivWithinAt lam lam' (Ici t₀) t)
    (heps : HasDerivWithinAt eps eps' (Ici t₀) t) :
    HasDerivWithinAt (fun s ↦ tikhonovEnvelope Φ eps lam s (tikhonovMinimizer Φ eps lam s))
      (((eps' - lam' * eps t ^ 2) / 2) * ‖tikhonovMinimizer Φ eps lam t‖ ^ 2) (Ici t₀) t := by
  let μ : ℝ → ℝ := fun s ↦ lam s + (eps s)⁻¹
  have hlam_t : 0 < lam t := hlam_pos t ht
  have heps_t : 0 < eps t := heps_pos t ht
  have hμ_pos : 0 < μ t := by dsimp only [μ]; positivity
  have hμ_deriv : HasDerivWithinAt μ (lam' + -eps' / eps t ^ 2) (Ici t₀) t :=
    hlam.add (heps.inv heps_t.ne')
  have hcomp := (Optimization.hasDerivAt_moreauEnvelope_param hΦ hconv hlsc 0
    hμ_pos).comp_hasDerivWithinAt t hμ_deriv
  have hgrad' : (μ t)⁻¹ • (0 - proximalMap Φ (μ t).toNNReal 0) =
      -(eps t • tikhonovMinimizer Φ eps lam t) := by
    rw [← gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hμ_pos 0]
    exact gradient_moreauEnvelope_add_inv_zero hΦ hconv hlsc hlam_t heps_t
  have hval : -(‖(μ t)⁻¹ • (0 - proximalMap Φ (μ t).toNNReal 0)‖ ^ 2) / 2 *
        (lam' + -eps' / eps t ^ 2) =
      ((eps' - lam' * eps t ^ 2) / 2) * ‖tikhonovMinimizer Φ eps lam t‖ ^ 2 := by
    rw [hgrad', norm_neg, norm_smul, Real.norm_of_nonneg heps_t.le, mul_pow]
    field_simp; ring
  rw [hval] at hcomp
  exact hcomp.congr
    (fun s hs ↦
      tikhonovEnvelope_tikhonovMinimizer_eq hΦ hconv hlsc (hlam_pos s hs) (heps_pos s hs))
    (tikhonovEnvelope_tikhonovMinimizer_eq hΦ hconv hlsc hlam_t heps_t)

/-- Finite-difference stability bound for the Tikhonov minimizer curve `t ↦ x_{ε(t), λ(t)}`:
for any times `s, t` with positive parameters, `ε(s) ‖x_{ε(s), λ(s)} - x_{ε(t), λ(t)}‖` is at
most `(|ε(s) - ε(t)| + 2 |λ(s) - λ(t)| ε(t) / λ(s)) ‖x_{ε(t), λ(t)}‖`. -/
theorem norm_tikhonovMinimizer_sub_le (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {s t : ℝ}
    (hlam_s : 0 < lam s) (hlam_t : 0 < lam t) (heps_s : 0 < eps s) (heps_t : 0 < eps t) :
    eps s * ‖tikhonovMinimizer Φ eps lam s - tikhonovMinimizer Φ eps lam t‖ ≤
      (|eps s - eps t| + 2 * |lam s - lam t| * eps t / lam s) *
        ‖tikhonovMinimizer Φ eps lam t‖ := by
  set xs := tikhonovMinimizer Φ eps lam s
  set xt := tikhonovMinimizer Φ eps lam t
  have hfooc_s : ∇ (moreauEnvelope Φ (lam s).toNNReal) xs = -(eps s • xs) :=
    eq_neg_of_add_eq_zero_left
      (gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc hlam_s heps_s).1
  have hfooc_t : ∇ (moreauEnvelope Φ (lam t).toNNReal) xt = -(eps t • xt) :=
    eq_neg_of_add_eq_zero_left
      (gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc hlam_t heps_t).1
  have hmono := gradient_moreauEnvelope_mono hΦ hconv hlsc hlam_s xs xt
  have hid : ∇ (moreauEnvelope Φ (lam s).toNNReal) xs -
        ∇ (moreauEnvelope Φ (lam s).toNNReal) xt =
      (-(eps s) • (xs - xt) + (eps t - eps s) • xt) -
        (∇ (moreauEnvelope Φ (lam s).toNNReal) xt -
          ∇ (moreauEnvelope Φ (lam t).toNNReal) xt) := by
    rw [hfooc_s, hfooc_t]; module
  rw [hid, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at hmono
  have hgrad_diff :
      ‖∇ (moreauEnvelope Φ (lam s).toNNReal) xt - ∇ (moreauEnvelope Φ (lam t).toNNReal) xt‖ ≤
        (2 * |lam s - lam t| / lam s) * (eps t * ‖xt‖) := by
    have h := norm_gradient_moreauEnvelope_sub_param_le hΦ hconv hlsc hlam_t hlam_s xt
    rw [abs_sub_comm] at h
    exact h.trans_eq (by rw [hfooc_t, norm_neg, norm_smul, Real.norm_of_nonneg heps_t.le])
  have hcs1 : (eps t - eps s) * ⟪xt, xs - xt⟫ ≤ |eps s - eps t| * ‖xt‖ * ‖xs - xt‖ :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans_eq
        (by rw [abs_sub_comm]; ring)
  have hcs2 : -(⟪∇ (moreauEnvelope Φ (lam s).toNNReal) xt -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) xt, xs - xt⟫) ≤
      (2 * |lam s - lam t| * eps t / lam s) * ‖xt‖ * ‖xs - xt‖ :=
    (neg_le_abs _).trans <| (abs_real_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_right hgrad_diff (norm_nonneg _)).trans_eq (by ring)
  have hsq : eps s * ‖xs - xt‖ ^ 2 ≤
      ((|eps s - eps t| + 2 * |lam s - lam t| * eps t / lam s) * ‖xt‖) * ‖xs - xt‖ := by linarith
  rcases eq_or_lt_of_le (norm_nonneg (xs - xt)) with h0 | hpos
  · rw [← h0, mul_zero]; positivity
  · exact le_of_mul_le_mul_right (by linarith [sq ‖xs - xt‖]) hpos

private lemma exists_lipschitzOnWith_Icc_of_contDiffOn {f : ℝ → ℝ} {t₀ a b : ℝ}
    (hfa : t₀ ≤ a) (hab : a ≤ b) (hf : ContDiffOn ℝ 1 f (Ici t₀)) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  have hsub : Icc a b ⊆ Ici t₀ := fun t ht ↦ hfa.trans ht.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono hsub)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  refine ⟨M.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := derivWithin f (Ici t₀))
    (fun t ht ↦ ((hf.differentiableOn one_ne_zero t (hsub ht)).hasDerivWithinAt).mono hsub)
    (fun t ht ↦ ?_)⟩
  change ‖derivWithin f (Ici t₀) t‖ ≤ (M.toNNReal : ℝ)
  rw [Real.coe_toNNReal M hM0]; exact hM t ht

/-- Local Lipschitz continuity of `t ↦ x_{ε(t), λ(t)}` on every compact subinterval `[a, b]`
of `[t₀, +∞)` when `lam` and `eps` are positive and `C¹` on `[t₀, +∞)`. -/
theorem lipschitzOnWith_tikhonovMinimizer_Icc (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (tikhonovMinimizer Φ eps lam) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici t₀ := fun t ht ↦ ha.trans ht.1
  obtain ⟨s_lam, hs_lam, hmin_lam⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (hlam_c1.continuousOn.mono hsub)
  obtain ⟨s_eps, hs_eps, hmin_eps⟩ :=
    isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) (heps_c1.continuousOn.mono hsub)
  obtain ⟨t_eps, ht_eps, hmax_eps⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (heps_c1.continuousOn.mono hsub)
  obtain ⟨t_lam, ht_lam, hmax_lam⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab) (hlam_c1.continuousOn.mono hsub)
  set lmin := lam s_lam; set emin := eps s_eps; set emax := eps t_eps; set lmax := lam t_lam
  have hlmin_pos : 0 < lmin := hlam_pos s_lam (hsub hs_lam)
  have hemin_pos : 0 < emin := heps_pos s_eps (hsub hs_eps)
  have hemax_nn : 0 ≤ emax := (heps_pos t_eps (hsub ht_eps)).le
  have hlmax_nn : 0 ≤ lmax := (hlam_pos t_lam (hsub ht_lam)).le
  obtain ⟨Kl, hKl⟩ := exists_lipschitzOnWith_Icc_of_contDiffOn ha hab hlam_c1
  obtain ⟨Ke, hKe⟩ := exists_lipschitzOnWith_Icc_of_contDiffOn ha hab heps_c1
  set M_x : ℝ := ‖tikhonovMinimizer Φ eps lam a‖ +
    ((emax + emax) + 2 * (lmax + lmax) * emax / lmin) *
      ‖tikhonovMinimizer Φ eps lam a‖ / emin
  have hMx_nn : 0 ≤ M_x := by positivity
  have hnorm_bound : ∀ t ∈ Icc a b, ‖tikhonovMinimizer Φ eps lam t‖ ≤ M_x := fun t ht ↦ by
    have hlt_le : |lam t - lam a| ≤ lmax + lmax := (abs_sub _ _).trans (by
      rw [abs_of_pos (hlam_pos t (hsub ht)), abs_of_pos (hlam_pos a ha)]
      exact add_le_add (hmax_lam ht) (hmax_lam (left_mem_Icc.2 hab)))
    have het_le : |eps t - eps a| ≤ emax + emax := (abs_sub _ _).trans (by
      rw [abs_of_pos (heps_pos t (hsub ht)), abs_of_pos (heps_pos a ha)]
      exact add_le_add (hmax_eps ht) (hmax_eps (left_mem_Icc.2 hab)))
    have hfrac : 2 * |lam t - lam a| * eps a / lam t ≤ 2 * (lmax + lmax) * emax / lmin :=
      div_le_div₀ (by positivity)
        (mul_le_mul (mul_le_mul_of_nonneg_left hlt_le zero_le_two)
          (hmax_eps (left_mem_Icc.2 hab)) (heps_pos a ha).le (by positivity))
        hlmin_pos (hmin_lam ht)
    have hdiv : ‖tikhonovMinimizer Φ eps lam t - tikhonovMinimizer Φ eps lam a‖ ≤
        ((emax + emax) + 2 * (lmax + lmax) * emax / lmin) *
          ‖tikhonovMinimizer Φ eps lam a‖ / emin := by
      rw [le_div_iff₀ hemin_pos, mul_comm]
      exact (mul_le_mul_of_nonneg_right (hmin_eps ht) (norm_nonneg _)).trans <|
        (norm_tikhonovMinimizer_sub_le hΦ hconv hlsc (hlam_pos t (hsub ht)) (hlam_pos a ha)
          (heps_pos t (hsub ht)) (heps_pos a ha)).trans <|
          mul_le_mul_of_nonneg_right (add_le_add het_le hfrac) (norm_nonneg _)
    calc ‖tikhonovMinimizer Φ eps lam t‖
        = ‖(tikhonovMinimizer Φ eps lam t - tikhonovMinimizer Φ eps lam a) +
            tikhonovMinimizer Φ eps lam a‖ := by abel_nf
      _ ≤ ‖tikhonovMinimizer Φ eps lam t - tikhonovMinimizer Φ eps lam a‖ +
            ‖tikhonovMinimizer Φ eps lam a‖ := norm_add_le _ _
      _ ≤ M_x := by simp only [M_x]; linarith
  set K_real : ℝ := ((Ke : ℝ) + 2 * (Kl : ℝ) * emax / lmin) * M_x / emin
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK_nn, dist_eq_norm, Real.dist_eq]
  have hdl : |lam s - lam t| ≤ (Kl : ℝ) * |s - t| := by
    simpa only [Real.dist_eq] using hKl.dist_le_mul s hs t ht
  have hde : |eps s - eps t| ≤ (Ke : ℝ) * |s - t| := by
    simpa only [Real.dist_eq] using hKe.dist_le_mul s hs t ht
  have hfrac : 2 * |lam s - lam t| * eps t / lam s ≤
      2 * ((Kl : ℝ) * |s - t|) * emax / lmin :=
    div_le_div₀ (by positivity)
      (mul_le_mul (mul_le_mul_of_nonneg_left hdl zero_le_two) (hmax_eps ht)
        (heps_pos t (hsub ht)).le (by positivity))
      hlmin_pos (hmin_lam hs)
  have hmul : emin * ‖tikhonovMinimizer Φ eps lam s - tikhonovMinimizer Φ eps lam t‖ ≤
      (((Ke : ℝ) + 2 * (Kl : ℝ) * emax / lmin) * M_x) * |s - t| :=
    (mul_le_mul_of_nonneg_right (hmin_eps hs) (norm_nonneg _)).trans <|
      (norm_tikhonovMinimizer_sub_le hΦ hconv hlsc (hlam_pos s (hsub hs)) (hlam_pos t (hsub ht))
        (heps_pos s (hsub hs)) (heps_pos t (hsub ht))).trans <|
        (mul_le_mul (add_le_add hde hfrac) (hnorm_bound t ht) (norm_nonneg _)
          (by positivity)).trans_eq (by ring)
  rw [show K_real * |s - t| =
      (((Ke : ℝ) + 2 * (Kl : ℝ) * emax / lmin) * M_x) * |s - t| / emin by
        simp only [K_real]; ring]
  exact (le_div_iff₀ hemin_pos).2 (by linarith)

/-- Pointwise derivative norm estimate for `t ↦ x_{ε(t), λ(t)}`: at any time `t` where `lam`,
`eps`, and `tikhonovMinimizer Φ eps lam` are differentiable with `0 < lam t`, `0 < eps t`,
`0 ≤ lam'`, and `eps' ≤ 0`,
`‖v‖ ≤ (2 * lam' / lam t - eps' / eps t) * ‖tikhonovMinimizer Φ eps lam t‖`. -/
theorem norm_deriv_tikhonovMinimizer_le_of_hasDerivAt (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {eps' lam' t : ℝ} {v : H}
    (hlam_pos : 0 < lam t) (heps_pos : 0 < eps t)
    (hlam_nn : 0 ≤ lam') (heps_np : eps' ≤ 0)
    (hlam : HasDerivAt lam lam' t) (heps : HasDerivAt eps eps' t)
    (hx : HasDerivAt (tikhonovMinimizer Φ eps lam) v t) :
    ‖v‖ ≤ (2 * lam' / lam t - eps' / eps t) * ‖tikhonovMinimizer Φ eps lam t‖ := by
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
    have hc : Continuous (fun h : ℝ ↦ t + h) := continuous_const.add continuous_id
    simpa only [add_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hlim_lam : Tendsto (fun h : ℝ ↦ lam (t + h)) (𝓝[≠] 0) (𝓝 (lam t)) :=
    hlam.continuousAt.tendsto.comp hshift
  have hlim_eps : Tendsto (fun h : ℝ ↦ eps (t + h)) (𝓝[≠] 0) (𝓝 (eps t)) :=
    heps.continuousAt.tendsto.comp hshift
  have hle : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      eps (t + h) * ‖h⁻¹ • (tikhonovMinimizer Φ eps lam (t + h) -
        tikhonovMinimizer Φ eps lam t)‖ ≤
      (|h⁻¹ * (eps (t + h) - eps t)| +
          2 * |h⁻¹ * (lam (t + h) - lam t)| * eps t / lam (t + h)) *
        ‖tikhonovMinimizer Φ eps lam t‖ := by
    filter_upwards [hlim_lam.eventually (Ioi_mem_nhds hlam_pos),
      hlim_eps.eventually (Ioi_mem_nhds heps_pos)] with h hlp hep
    have hbd := div_le_div_of_nonneg_right
      (norm_tikhonovMinimizer_sub_le hΦ hconv hlsc hlp hlam_pos hep heps_pos) (abs_nonneg h)
    rw [show eps (t + h) * ‖h⁻¹ • (tikhonovMinimizer Φ eps lam (t + h) -
            tikhonovMinimizer Φ eps lam t)‖ =
          eps (t + h) * ‖tikhonovMinimizer Φ eps lam (t + h) -
            tikhonovMinimizer Φ eps lam t‖ / |h| by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]; ring,
      show (|h⁻¹ * (eps (t + h) - eps t)| +
              2 * |h⁻¹ * (lam (t + h) - lam t)| * eps t / lam (t + h)) *
            ‖tikhonovMinimizer Φ eps lam t‖ =
          (|eps (t + h) - eps t| + 2 * |lam (t + h) - lam t| * eps t / lam (t + h)) *
            ‖tikhonovMinimizer Φ eps lam t‖ / |h| by
          rw [abs_mul, abs_mul, abs_inv]; ring]
    exact hbd
  have hlim_x : Tendsto (fun h : ℝ ↦
      h⁻¹ • (tikhonovMinimizer Φ eps lam (t + h) - tikhonovMinimizer Φ eps lam t))
      (𝓝[≠] 0) (𝓝 v) := by
    simpa only [slope_def_module, vsub_eq_sub, add_sub_cancel_left] using
      hasDerivAt_iff_tendsto_slope_zero.1 hx
  have hlim_eps_s : Tendsto (fun h : ℝ ↦ h⁻¹ * (eps (t + h) - eps t)) (𝓝[≠] 0) (𝓝 eps') := by
    simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.1 heps
  have hlim_lam_s : Tendsto (fun h : ℝ ↦ h⁻¹ * (lam (t + h) - lam t)) (𝓝[≠] 0) (𝓝 lam') := by
    simpa only [slope_def_field, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.1 hlam
  have hbound := le_of_tendsto_of_tendsto (hlim_eps.mul hlim_x.norm)
    ((hlim_eps_s.abs.add (((tendsto_const_nhds.mul hlim_lam_s.abs).mul tendsto_const_nhds).div
      hlim_lam hlam_pos.ne')).mul tendsto_const_nhds) hle
  rw [abs_of_nonpos heps_np, abs_of_nonneg hlam_nn] at hbound
  refine le_of_mul_le_mul_left ?_ heps_pos
  have heq : eps t * ((2 * lam' / lam t - eps' / eps t) * ‖tikhonovMinimizer Φ eps lam t‖) =
      (-eps' + 2 * lam' * eps t / lam t) * ‖tikhonovMinimizer Φ eps lam t‖ := by
    field_simp; ring
  linarith

/-- Almost-everywhere strong differentiability of `t ↦ x_{ε(t), λ(t)}` on `(t₀, +∞)` when
`lam` and `eps` are positive and `C¹` on `[t₀, +∞)`. -/
theorem ae_hasDerivAt_tikhonovMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      HasDerivAt (tikhonovMinimizer Φ eps lam) (deriv (tikhonovMinimizer Φ eps lam) t) t :=
  InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi fun _ _ ha hab ↦
    lipschitzOnWith_tikhonovMinimizer_Icc hΦ hconv hlsc ha hab hlam_pos heps_pos hlam_c1 heps_c1

/-- Almost-everywhere derivative norm bound on `(t₀, +∞)` for `t ↦ x_{ε(t), λ(t)}` when
`lam` is nondecreasing, `eps` is nonincreasing, and both are positive and `C¹` on `[t₀, +∞)`. -/
theorem ae_norm_deriv_tikhonovMinimizer_le (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {eps lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hlam_mono : ∀ t > t₀, 0 ≤ deriv lam t) (heps_anti : ∀ t > t₀, deriv eps t ≤ 0) :
    ∀ᵐ t ∂volume.restrict (Ioi t₀),
      ‖deriv (tikhonovMinimizer Φ eps lam) t‖ ≤
        (2 * deriv lam t / lam t - deriv eps t / eps t) * ‖tikhonovMinimizer Φ eps lam t‖ := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_hasDerivAt_tikhonovMinimizer hΦ hconv hlsc hlam_pos heps_pos hlam_c1 heps_c1] with t ht hxd
  have hlam_d := ((hlam_c1.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt
    (Ici_mem_nhds ht)
  have heps_d := ((heps_c1.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt
    (Ici_mem_nhds ht)
  exact norm_deriv_tikhonovMinimizer_le_of_hasDerivAt hΦ hconv hlsc
    (hlam_pos t ht.le) (heps_pos t ht.le) (hlam_mono t ht) (heps_anti t ht)
    (hlam_d.deriv ▸ hlam_d) (heps_d.deriv ▸ heps_d) hxd

end TikhonovRegularity

/-! ### 3. Norm Dominance and Strong Convergence of Tikhonov Minimizers (Lemma 3) -/

section TikhonovConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

/-- Norm dominance of the Tikhonov minimizer over the minimal-norm global minimizer:
for positive `lam t` and `eps t`, `‖x_{ε(t), λ(t)}‖ ≤ ‖x*‖`. -/
theorem norm_tikhonovMinimizer_le_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {eps lam : ℝ → ℝ} {t : ℝ} (hlam : 0 < lam t) (heps : 0 < eps t) :
    ‖tikhonovMinimizer Φ eps lam t‖ ≤ ‖minNormMinimizer Φ‖ := by
  set xt := tikhonovMinimizer Φ eps lam t
  set xStar := minNormMinimizer Φ
  have hmono := gradient_moreauEnvelope_mono hΦ hconv hlsc hlam xt xStar
  have hfooc : ∇ (moreauEnvelope Φ (lam t).toNNReal) xt = -(eps t • xt) :=
    eq_neg_of_add_eq_zero_left
      (gradient_moreauEnvelope_tikhonovMinimizer_add_smul hΦ hconv hlsc hlam heps).1
  have hxStar : ∇ (moreauEnvelope Φ (lam t).toNNReal) xStar = 0 :=
    gradient_moreauEnvelope_minNormMinimizer hΦ hconv hlsc hmin (Real.toNNReal_pos.2 hlam)
  rw [hfooc, hxStar, sub_zero, inner_neg_left, real_inner_smul_left, inner_sub_right,
    real_inner_self_eq_norm_sq] at hmono
  have hinner : ‖xt‖ ^ 2 ≤ ⟪xt, xStar⟫ := by
    have := nonneg_of_mul_nonneg_right (by linarith : 0 ≤ eps t * (⟪xt, xStar⟫ - ‖xt‖ ^ 2)) heps
    linarith
  have hcs : ‖xt‖ ^ 2 ≤ ‖xt‖ * ‖xStar‖ := hinner.trans (real_inner_le_norm xt xStar)
  rcases eq_or_lt_of_le (norm_nonneg xt) with h0 | hpos
  · rw [← h0]; exact norm_nonneg _
  · exact le_of_mul_le_mul_left (by simpa only [sq] using hcs) hpos

private lemma tendsto_proximalMap_zero_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {μ : ℝ → ℝ} {t₀ : ℝ} (hμ_pos : ∀ t ≥ t₀, 0 < μ t)
    (hμ_top : Tendsto μ atTop atTop) :
    Tendsto (fun t ↦ proximalMap Φ (μ t).toNNReal 0) atTop (𝓝 (minNormMinimizer Φ)) := by
  set xStar := minNormMinimizer Φ
  set p : ℝ → H := fun t ↦ proximalMap Φ (μ t).toNNReal 0
  have hxStar_min : IsMinOn Φ univ xStar := isMinOn_minNormMinimizer hconv hlsc hmin
  obtain ⟨hopt_eq, hxStar_top⟩ := optValue_eq_toReal_of_isMinOn hΦ hxStar_min
  have hpen : ∀ t ≥ t₀,
      (Φ (p t)).toReal + ‖p t‖ ^ 2 / (2 * μ t) ≤ optValue Φ + ‖xStar‖ ^ 2 / (2 * μ t) := by
    intro t ht
    have hμt : 0 < (μ t).toNNReal := Real.toNNReal_pos.2 (hμ_pos t ht)
    have hle := moreauEnvelope_le_toReal_add_div hΦ hconv hlsc hμt 0 hxStar_top
    rw [moreauEnvelope_eq_toReal_add_div hΦ hconv hlsc hμt 0, Real.coe_toNNReal (μ t)
      (hμ_pos t ht).le, zero_sub, norm_neg, zero_sub, norm_neg, ← hopt_eq] at hle
    exact hle
  have hnorm_le : ∀ t ≥ t₀, ‖p t‖ ≤ ‖xStar‖ := fun t ht ↦ by
    have hμt : 0 < μ t := hμ_pos t ht
    have hopt_le : optValue Φ ≤ (Φ (p t)).toReal := optValue_le_toReal hΦ hmin
      (apply_proximalMap_ne_top hΦ hconv hlsc (Real.toNNReal_pos.2 hμt) 0)
    have hdiv_le : ‖p t‖ ^ 2 / (2 * μ t) ≤ ‖xStar‖ ^ 2 / (2 * μ t) := by linarith [hpen t ht]
    have hsq_le : ‖p t‖ ^ 2 ≤ ‖xStar‖ ^ 2 :=
      (div_le_div_iff_of_pos_right (by positivity : 0 < 2 * μ t)).1 hdiv_le
    nlinarith [norm_nonneg (p t), norm_nonneg xStar]
  have hweak : Tendsto (fun t ↦ toWeakSpace ℝ H (p t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine InnerProductSpace.tendsto_toWeakSpace_atTop_of_bounded_of_forall_subseq
      ⟨‖xStar‖, hnorm_le⟩ fun t_n y ht_n_ge ht_n_top hy_weak ↦ ?_
    have hy_inner : Tendsto (fun n ↦ ⟪y, p (t_n n)⟫) atTop (𝓝 (‖y‖ ^ 2)) := by
      simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hy_weak) (innerSL ℝ y)
    have hy_sq : ‖y‖ ^ 2 ≤ ‖y‖ * ‖xStar‖ := le_of_tendsto hy_inner
      (Eventually.of_forall fun n ↦ (real_inner_le_norm y _).trans
        (mul_le_mul_of_nonneg_left (hnorm_le (t_n n) (ht_n_ge n)) (norm_nonneg y)))
    have hy_norm : ‖y‖ ≤ ‖xStar‖ := by
      rcases eq_or_lt_of_le (norm_nonneg y) with h0 | hy_pos
      · rw [← h0]; exact norm_nonneg _
      · exact le_of_mul_le_mul_left (by simpa only [sq] using hy_sq) hy_pos
    have hval_bound : ∀ n, Φ (p (t_n n)) ≤
        ((optValue Φ + ‖xStar‖ ^ 2 / (2 * μ (t_n n)) : ℝ) : EReal) := fun n ↦ by
      have hμn : 0 < μ (t_n n) := hμ_pos (t_n n) (ht_n_ge n)
      have hpt_top : Φ (p (t_n n)) ≠ ⊤ :=
        apply_proximalMap_ne_top hΦ hconv hlsc (Real.toNNReal_pos.2 hμn) 0
      rw [← EReal.coe_toReal hpt_top (hΦ.ne_bot _), EReal.coe_le_coe_iff]
      have hnn : 0 ≤ ‖p (t_n n)‖ ^ 2 / (2 * μ (t_n n)) := by positivity
      linarith [hpen (t_n n) (ht_n_ge n)]
    have hlim_rhs : Tendsto (fun n ↦
        ((optValue Φ + ‖xStar‖ ^ 2 / (2 * μ (t_n n)) : ℝ) : EReal))
        atTop (𝓝 ((optValue Φ : ℝ) : EReal)) := by
      have hreal : Tendsto (fun n ↦ optValue Φ + ‖xStar‖ ^ 2 / (2 * μ (t_n n))) atTop
          (𝓝 (optValue Φ + 0)) :=
        tendsto_const_nhds.add
          (tendsto_const_nhds.div_atTop
            (Tendsto.const_mul_atTop two_pos (hμ_top.comp ht_n_top)))
      rw [add_zero] at hreal
      exact (continuous_coe_real_ereal.tendsto (optValue Φ)).comp hreal
    have hwlsc : Φ y ≤ liminf (fun n ↦ Φ (p (t_n n))) atTop :=
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.1
        (hlsc.isWeakSeqLowerSemicontinuous_of_convex_epigraph hconv)) hy_weak
    have hΦy_le : Φ y ≤ ((optValue Φ : ℝ) : EReal) :=
      hwlsc.trans <|
        (liminf_le_liminf (Eventually.of_forall hval_bound)).trans_eq hlim_rhs.liminf_eq
    have hy_min : IsMinOn Φ univ y := isMinOn_univ_iff.2 fun z ↦ hΦy_le.trans <| by
      rw [hopt_eq, EReal.coe_toReal hxStar_top (hΦ.ne_bot xStar)]
      exact isMinOn_univ_iff.1 hxStar_min z
    exact eq_minNormMinimizer_of_isMinOn_of_norm_le hconv hlsc hmin hy_min hy_norm
  have hinner_lim : Tendsto (fun t ↦ ⟪xStar, p t⟫) atTop (𝓝 (‖xStar‖ ^ 2)) := by
    simpa only [innerSL_apply_apply, real_inner_self_eq_norm_sq] using
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hweak) (innerSL ℝ xStar)
  have hsq_lim : Tendsto (fun t ↦ ‖p t - xStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (g := fun t ↦ 2 * ‖xStar‖ ^ 2 - 2 * ⟪xStar, p t⟫)
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop t₀] with t ht
      rw [norm_sub_sq_real, real_inner_comm (p t) xStar]
      linarith [pow_le_pow_left₀ (norm_nonneg _) (hnorm_le t ht) 2]
    · have h0 := (tendsto_const_nhds (x := 2 * ‖xStar‖ ^ 2)).sub (hinner_lim.const_mul 2)
      rwa [sub_self] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.2 <| by
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp hsq_lim

/-- Strong convergence `x_{ε(t), λ(t)} → x*` to the minimal-norm global minimizer under
`λ(t) + ε(t)⁻¹ → +∞` and `λ(t) ε(t) → 0`. -/
theorem tendsto_tikhonovMinimizer_minNormMinimizer_of_tendsto_add_inv (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {eps lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hadd_top : Tendsto (fun t ↦ lam t + (eps t)⁻¹) atTop atTop)
    (hmul_zero : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)) :
    Tendsto (tikhonovMinimizer Φ eps lam) atTop (𝓝 (minNormMinimizer Φ)) := by
  have hμ_pos : ∀ t ≥ t₀, 0 < lam t + (eps t)⁻¹ := fun t ht ↦
    add_pos (hlam_pos t ht) (inv_pos.2 (heps_pos t ht))
  have hprox_lim := tendsto_proximalMap_zero_minNormMinimizer hΦ hconv hlsc hmin hμ_pos hadd_top
  have hcoeff : Tendsto (fun t ↦ (lam t * eps t + 1)⁻¹) atTop (𝓝 1) := by
    simpa using (hmul_zero.add_const (1 : ℝ)).inv₀ (by norm_num)
  have hprod : Tendsto (fun t ↦ (lam t * eps t + 1)⁻¹ •
      proximalMap Φ (lam t + (eps t)⁻¹).toNNReal 0) atTop (𝓝 (minNormMinimizer Φ)) := by
    simpa only [one_smul] using hcoeff.smul hprox_lim
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop t₀] with t ht
  rw [tikhonovMinimizer_def]
  have hnn : (lam t + (eps t)⁻¹).toNNReal = (lam t).toNNReal + (eps t).toNNReal⁻¹ := by
    ext
    rw [Real.coe_toNNReal _ (hμ_pos t ht).le, NNReal.coe_add,
      Real.coe_toNNReal _ (hlam_pos t ht).le, NNReal.coe_inv,
      Real.coe_toNNReal _ (heps_pos t ht).le]
  rw [hnn]

/-- Strong convergence `x_{ε(t), λ(t)} → x*` to the minimal-norm global minimizer when
`ε(t) → 0` and `λ(t) ε(t) → 0` as `t → +∞`. -/
theorem tendsto_tikhonovMinimizer_minNormMinimizer (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {eps lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    (hmul_zero : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)) :
    Tendsto (tikhonovMinimizer Φ eps lam) atTop (𝓝 (minNormMinimizer Φ)) := by
  have heps_nhdsGT : Tendsto eps atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ heps_zero
      (by filter_upwards [eventually_ge_atTop t₀] with t ht; exact heps_pos t ht)
  have hadd_top : Tendsto (fun t ↦ lam t + (eps t)⁻¹) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by
        filter_upwards [eventually_ge_atTop t₀] with t ht
        dsimp only [Function.comp_def]; linarith [hlam_pos t ht])
      (tendsto_inv_nhdsGT_zero.comp heps_nhdsGT)
  exact tendsto_tikhonovMinimizer_minNormMinimizer_of_tendsto_add_inv hΦ hconv hlsc hmin
    hlam_pos heps_pos hadd_top hmul_zero

/-- Combined norm dominance and strong convergence of Tikhonov minimizers:
`‖x_{ε(t), λ(t)}‖ ≤ ‖x*‖` for all `t ≥ t₀` and `lim_{t → +∞} ‖x_{ε(t), λ(t)} - x*‖ = 0`. -/
theorem tikhonovMinimizer_norm_le_and_tendsto (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {eps lam : ℝ → ℝ} {t₀ : ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (heps_zero : Tendsto eps atTop (𝓝 0))
    (hmul_zero : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)) :
    (∀ t ≥ t₀, ‖tikhonovMinimizer Φ eps lam t‖ ≤ ‖minNormMinimizer Φ‖) ∧
      Tendsto (fun t ↦ ‖tikhonovMinimizer Φ eps lam t - minNormMinimizer Φ‖) atTop (𝓝 0) :=
  ⟨fun t ht ↦ norm_tikhonovMinimizer_le_minNormMinimizer hΦ hconv hlsc hmin
      (hlam_pos t ht) (heps_pos t ht),
    tendsto_iff_norm_sub_tendsto_zero.1
      (tendsto_tikhonovMinimizer_minNormMinimizer hΦ hconv hlsc hmin
        hlam_pos heps_pos heps_zero hmul_zero)⟩

end TikhonovConvergence

/-! ### 4. First-Order Systems and Well-Posedness (Subsection 2.2 & Theorem 4, `L378–422`) -/

section FirstOrderDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equivalent first-order ODE vector field on `H × H` for the `β = 0` inertial system:
`(u, v) ↦ (v, -α √(ε(t)) v - ∇ Φ_{λ(t)}(u) - ε(t) u)`. -/
def firstOrderFieldZero (Φ : H → EReal) (α : ℝ) (eps lam : ℝ → ℝ)
    (t : ℝ) (p : H × H) : H × H :=
  (p.2, -(α * Real.sqrt (eps t)) • p.2 - ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 - eps t • p.1)

/-- Unapplied definitional unfolding of `firstOrderFieldZero`. -/
theorem firstOrderFieldZero_def (Φ : H → EReal) (α : ℝ) (eps lam : ℝ → ℝ) :
    firstOrderFieldZero Φ α eps lam = fun t p ↦
      (p.2, -(α * Real.sqrt (eps t)) • p.2 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 - eps t • p.1) := by rfl

@[simp, grind =]
theorem firstOrderFieldZero_apply (Φ : H → EReal) (α : ℝ) (eps lam : ℝ → ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderFieldZero Φ α eps lam t p =
      (p.2, -(α * Real.sqrt (eps t)) • p.2 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 - eps t • p.1) := by rfl

/-- Equivalent first-order ODE vector field on `H × H` for the `β > 0` Hessian-driven inertial
system using the right/within derivative `derivWithin eps (Ici t₀)`. -/
def firstOrderFieldPos (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) : H × H :=
  (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
      (α * Real.sqrt (eps t) - β⁻¹) • p.1 - β⁻¹ • p.2,
    -((α * β * derivWithin eps (Ici t₀) t) / (2 * Real.sqrt (eps t)) -
        β * eps t - β⁻¹ + α * Real.sqrt (eps t)) • p.1 - β⁻¹ • p.2)

/-- Unapplied definitional unfolding of `firstOrderFieldPos`. -/
theorem firstOrderFieldPos_def (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ) :
    firstOrderFieldPos Φ α β eps lam t₀ = fun t p ↦
      (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
          (α * Real.sqrt (eps t) - β⁻¹) • p.1 - β⁻¹ • p.2,
        -((α * β * derivWithin eps (Ici t₀) t) / (2 * Real.sqrt (eps t)) -
            β * eps t - β⁻¹ + α * Real.sqrt (eps t)) • p.1 - β⁻¹ • p.2) := by rfl

@[simp, grind =]
theorem firstOrderFieldPos_apply (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (t : ℝ) (p : H × H) :
    firstOrderFieldPos Φ α β eps lam t₀ t p =
      (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
          (α * Real.sqrt (eps t) - β⁻¹) • p.1 - β⁻¹ • p.2,
        -((α * β * derivWithin eps (Ici t₀) t) / (2 * Real.sqrt (eps t)) -
            β * eps t - β⁻¹ + α * Real.sqrt (eps t)) • p.1 - β⁻¹ • p.2) := by rfl

/-- Initial state `(x₀, y₀)` in `H × H` corresponding to Cauchy data `(x₀, x₁)` for the `β > 0`
first-order reformulation. -/
def firstOrderInitPos (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ x₁ : H) : H × H :=
  (x₀, -β • (x₁ + β • ∇ (moreauEnvelope Φ (lam t₀).toNNReal) x₀) +
    (1 - α * β * Real.sqrt (eps t₀)) • x₀)

/-- Definitional unfolding of `firstOrderInitPos`. -/
theorem firstOrderInitPos_def (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ x₁ : H) :
    firstOrderInitPos Φ α β eps lam t₀ x₀ x₁ =
      (x₀, -β • (x₁ + β • ∇ (moreauEnvelope Φ (lam t₀).toNNReal) x₀) +
        (1 - α * β * Real.sqrt (eps t₀)) • x₀) := by rfl

@[simp, grind =]
theorem firstOrderInitPos_fst (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ x₁ : H) : (firstOrderInitPos Φ α β eps lam t₀ x₀ x₁).1 = x₀ := by rfl

@[simp, grind =]
theorem firstOrderInitPos_snd (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (x₀ x₁ : H) :
    (firstOrderInitPos Φ α β eps lam t₀ x₀ x₁).2 =
      -β • (x₁ + β • ∇ (moreauEnvelope Φ (lam t₀).toNNReal) x₀) +
        (1 - α * β * Real.sqrt (eps t₀)) • x₀ := by rfl

end FirstOrderDefs

section AlgebraicAndLipschitzHelpers

private lemma lipschitzOnWith_congr_set {E : Type*} [PseudoMetricSpace E]
    {f g : ℝ → E} {s : Set ℝ} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hfg : EqOn g f s) :
    LipschitzOnWith K g s :=
  LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
    rw [hfg hx, hfg hy]; exact hf.dist_le_mul x hx y hy

private lemma lipschitzOnWith_const_smul_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {γ : ℝ → E} {a b : ℝ} {K : ℝ≥0} (c : ℝ)
    (hγ : LipschitzOnWith K γ (Icc a b)) :
    LipschitzOnWith (‖c‖₊ * K) (fun t ↦ c • γ t) (Icc a b) := by
  refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
  rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hγ.dist_le_mul s hs t ht)
    (norm_nonneg c)

private lemma lipschitzOnWith_Icc_of_hasDerivWithinAt_continuousOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {γ γ' : ℝ → E} {t₀ a b : ℝ}
    (ha : t₀ ≤ a) (hab : a ≤ b)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt γ (γ' t) (Ici t₀) t)
    (hc : ContinuousOn γ' (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) := by
  have hsub : Icc a b ⊆ Ici t₀ := fun t ht ↦ ha.trans ht.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a (left_mem_Icc.2 hab))
  refine ⟨M.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun t ht ↦ (hd t ht).mono hsub) (fun t ht ↦ ?_)⟩
  change ‖γ' t‖ ≤ (M.toNNReal : ℝ)
  rw [Real.coe_toNNReal M hM0]; exact hM t ht

private lemma lipschitzOnWith_smul_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → ℝ} {γ : ℝ → E} {a b : ℝ} {Kf Kγ : ℝ≥0}
    (hab : a ≤ b) (hf : LipschitzOnWith Kf f (Icc a b)) (hγ : LipschitzOnWith Kγ γ (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K (fun t ↦ f t • γ t) (Icc a b) := by
  obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨Mγ, hMγ⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ.continuousOn
  have hMf0 : 0 ≤ Mf := (norm_nonneg _).trans (hMf a (left_mem_Icc.2 hab))
  have hMγ0 : 0 ≤ Mγ := (norm_nonneg _).trans (hMγ a (left_mem_Icc.2 hab))
  set K_real : ℝ := (Kf : ℝ) * Mγ + Mf * (Kγ : ℝ)
  have hK0 : 0 ≤ K_real := by positivity
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK0, dist_eq_norm, Real.dist_eq]
  have hdf : |f s - f t| ≤ (Kf : ℝ) * |s - t| := by
    simpa only [Real.dist_eq] using hf.dist_le_mul s hs t ht
  have hdγ : ‖γ s - γ t‖ ≤ (Kγ : ℝ) * |s - t| := by
    have h := hγ.dist_le_mul s hs t ht
    rwa [dist_eq_norm, Real.dist_eq] at h
  rw [show f s • γ s - f t • γ t = (f s - f t) • γ s + f t • (γ s - γ t) by module]
  calc ‖(f s - f t) • γ s + f t • (γ s - γ t)‖
      ≤ ‖(f s - f t) • γ s‖ + ‖f t • (γ s - γ t)‖ := norm_add_le _ _
    _ = |f s - f t| * ‖γ s‖ + ‖f t‖ * ‖γ s - γ t‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs]
    _ ≤ ((Kf : ℝ) * |s - t|) * Mγ + Mf * ((Kγ : ℝ) * |s - t|) :=
        add_le_add (mul_le_mul hdf (hMγ s hs) (norm_nonneg _) (by positivity))
          (mul_le_mul (hMf t ht) hdγ (norm_nonneg _) hMf0)
    _ = K_real * |s - t| := by simp only [K_real]; ring

private lemma firstOrderPos_init_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β e : ℝ} (hβ : β ≠ 0) (g x₀ x₁ : E) :
    -β • g - (α * e - β⁻¹) • x₀ -
      β⁻¹ • (-β • (x₁ + β • g) + (1 - α * β * e) • x₀) = x₁ := by
  have h1 : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ
  have h2 : β⁻¹ * (α * β * e) = α * e := by field_simp
  calc -β • g - (α * e - β⁻¹) • x₀ -
          β⁻¹ • (-β • (x₁ + β • g) + (1 - α * β * e) • x₀)
      = -β • g - (α * e - β⁻¹) • x₀ + (β⁻¹ * β) • (x₁ + β • g) -
          (β⁻¹ - β⁻¹ * (α * β * e)) • x₀ := by module
    _ = x₁ := by rw [h1, h2]; module

private lemma firstOrderPos_ode_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β e de eps_t : ℝ} (hβ : β ≠ 0) (he : e ≠ 0) (dg g x y : E) :
    -β • dg -
      ((α * e - β⁻¹) • (-β • g - (α * e - β⁻¹) • x - β⁻¹ • y) +
        (α * (de / (2 * e))) • x) -
      β⁻¹ • (-((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) • x - β⁻¹ • y) +
      (α * e) • (-β • g - (α * e - β⁻¹) • x - β⁻¹ • y) +
      β • dg + g + eps_t • x = 0 := by
  have h1 : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ
  have h2 : β⁻¹ * ((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) -
      α * (de / (2 * e)) = -eps_t - β⁻¹ * β⁻¹ + β⁻¹ * (α * e) := by field_simp; ring
  calc -β • dg -
          ((α * e - β⁻¹) • (-β • g - (α * e - β⁻¹) • x - β⁻¹ • y) +
            (α * (de / (2 * e))) • x) -
          β⁻¹ • (-((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) • x - β⁻¹ • y) +
          (α * e) • (-β • g - (α * e - β⁻¹) • x - β⁻¹ • y) +
          β • dg + g + eps_t • x
      = (1 - β⁻¹ * β) • g +
        ((β⁻¹ * ((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) - α * (de / (2 * e))) +
          eps_t + β⁻¹ * β⁻¹ - β⁻¹ * (α * e)) • x := by module
    _ = 0 := by rw [h1, h2]; module

private lemma firstOrderPos_y_deriv_cancel {E : Type*} [AddCommGroup E] [Module ℝ E]
    {α β e de eps_t : ℝ} (hβ : β ≠ 0) (dx g x : E) :
    -β • (-(α * e) • dx - g - eps_t • x) +
      ((1 - α * β * e) • dx + (-(α * β * (de / (2 * e)))) • x) =
    -((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) • x -
      β⁻¹ • (-β • (dx + β • g) + (1 - α * β * e) • x) := by
  have h1 : β⁻¹ * β = 1 := inv_mul_cancel₀ hβ
  have h2 : β⁻¹ * (α * β * e) = α * e := by field_simp
  have h3 : α * β * (de / (2 * e)) = (α * β * de) / (2 * e) := by ring
  calc -β • (-(α * e) • dx - g - eps_t • x) +
          ((1 - α * β * e) • dx + (-(α * β * (de / (2 * e)))) • x)
      = (β⁻¹ * β) • dx + (β⁻¹ * β) • (β • g) +
          (-(α * β * (de / (2 * e))) + β * eps_t) • x := by rw [h1]; module
    _ = -((α * β * de) / (2 * e) - β * eps_t - β⁻¹ + α * e) • x -
          β⁻¹ • (-β • (dx + β • g) + (1 - α * β * e) • x) := by rw [h3, ← h2]; module

end AlgebraicAndLipschitzHelpers

section ExistenceUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {Φ : H → EReal}

private lemma norm_gradient_moreauEnvelope_sub_le (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {r : ℝ} (hr : 0 < r) (x y : H) :
    ‖∇ (moreauEnvelope Φ r.toNNReal) x - ∇ (moreauEnvelope Φ r.toNNReal) y‖ ≤
      r⁻¹ * ‖x - y‖ := by
  have hlip :=
    (lipschitzWith_smul_sub_proximalMap hΦ hconv hlsc (Real.toNNReal_pos.2 hr)).dist_le_mul x y
  rwa [dist_eq_norm, dist_eq_norm, NNReal.coe_inv, Real.coe_toNNReal r hr.le,
    ← gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hr x,
    ← gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc hr y] at hlip

private lemma continuousOn_gradient_moreauEnvelope_comp (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {s : Set ℝ} (hlam_pos : ∀ t ∈ s, 0 < lam t) (hlam_cont : ContinuousOn lam s) :
    ContinuousOn (fun q : ℝ × H ↦ ∇ (moreauEnvelope Φ (lam q.1).toNNReal) q.2) (s ×ˢ univ) := by
  have hlam1 : ContinuousOn (fun q : ℝ × H ↦ lam q.1) (s ×ˢ univ) :=
    hlam_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have hprox : ContinuousOn (fun q : ℝ × H ↦ proximalMap Φ (lam q.1).toNNReal q.2) (s ×ˢ univ) :=
    (Optimization.continuousOn_proximalMap_uncurry hΦ hconv hlsc).comp
      (hlam1.prodMk continuousOn_snd) fun q hq ↦ hlam_pos q.1 hq.1
  exact ((hlam1.inv₀ fun q hq ↦ (hlam_pos q.1 hq.1).ne').smul
    (continuousOn_snd.sub hprox)).congr fun q hq ↦
      gradient_moreauEnvelope_eq_inv_smul_sub_proximalMap hΦ hconv hlsc (hlam_pos q.1 hq.1) q.2

private lemma lipschitzOnWith_gradient_moreauEnvelope_comp_Icc (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {lam : ℝ → ℝ} {t₀ a b : ℝ} {x : ℝ → H} {Kx : ℝ≥0} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀))
    (hx_lip : LipschitzOnWith Kx x (Icc a b)) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) (Icc a b) := by
  have hsub : Icc a b ⊆ Ici t₀ := fun t ht ↦ ha.trans ht.1
  have hlam_cont : ContinuousOn lam (Icc a b) := hlam_c1.continuousOn.mono hsub
  obtain ⟨s_min, hs_min, hmin_lam⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hlam_cont
  set lmin := lam s_min
  have hlmin_pos : 0 < lmin := hlam_pos s_min (hsub hs_min)
  obtain ⟨Kl, hKl⟩ := exists_lipschitzOnWith_Icc_of_contDiffOn ha hab hlam_c1
  have hg_cont : ContinuousOn (fun t ↦ ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)) (Icc a b) :=
    (continuousOn_gradient_moreauEnvelope_comp hΦ hconv hlsc
      (fun t ht ↦ hlam_pos t (hsub ht)) hlam_cont).comp
      (continuousOn_id.prodMk hx_lip.continuousOn) fun t ht ↦ ⟨ht, mem_univ _⟩
  obtain ⟨Mg, hMg⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  have hMg0 : 0 ≤ Mg := (norm_nonneg _).trans (hMg a (left_mem_Icc.2 hab))
  set K_real : ℝ := lmin⁻¹ * (Kx : ℝ) + (2 * (Kl : ℝ) / lmin) * Mg
  have hK_nn : 0 ≤ K_real := by positivity
  refine ⟨K_real.toNNReal, LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_⟩
  rw [Real.coe_toNNReal K_real hK_nn, dist_eq_norm, Real.dist_eq]
  have hdx : ‖x s - x t‖ ≤ (Kx : ℝ) * |s - t| := by
    have h := hx_lip.dist_le_mul s hs t ht; rwa [dist_eq_norm, Real.dist_eq] at h
  have hdl : |lam t - lam s| ≤ (Kl : ℝ) * |s - t| := by
    rw [abs_sub_comm]; simpa only [Real.dist_eq] using hKl.dist_le_mul s hs t ht
  have hfrac : 2 * |lam t - lam s| / lam s ≤ 2 * ((Kl : ℝ) * |s - t|) * lmin⁻¹ := by
    simpa only [div_eq_mul_inv] using div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left hdl zero_le_two) hlmin_pos (hmin_lam hs)
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans <|
    (add_le_add (norm_gradient_moreauEnvelope_sub_le hΦ hconv hlsc (hlam_pos s (hsub hs)) _ _)
      (norm_gradient_moreauEnvelope_sub_param_le hΦ hconv hlsc (hlam_pos t (hsub ht))
        (hlam_pos s (hsub hs)) (x t))).trans <|
      (add_le_add
        (mul_le_mul (inv_anti₀ hlmin_pos (hmin_lam hs)) hdx (norm_nonneg _)
          (inv_nonneg.2 hlmin_pos.le))
        (mul_le_mul hfrac (hMg t ht) (norm_nonneg _) (by positivity))).trans_eq
        (by simp only [K_real, div_eq_mul_inv]; ring)

private lemma continuousOn_and_lip_firstOrderFieldZero (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {t₀ lam₀ T : ℝ} (hlam₀ : 0 < lam₀) (hT : t₀ ≤ T)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ContinuousOn (uncurry (firstOrderFieldZero Φ α eps lam)) (Icc t₀ T ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc t₀ T, ∀ p q : H × H,
        ‖firstOrderFieldZero Φ α eps lam t p - firstOrderFieldZero Φ α eps lam t q‖ ≤
          K * ‖p - q‖ := by
  have hlam_pos : ∀ t ∈ Icc t₀ T, 0 < lam t := fun t ht ↦ hlam₀.trans_le (hlam_lb t ht.1)
  have hlam_cont : ContinuousOn lam (Icc t₀ T) := hlam_c1.continuousOn.mono fun _ ht ↦ ht.1
  have heps_cont : ContinuousOn eps (Icc t₀ T) := heps_c1.continuousOn.mono fun _ ht ↦ ht.1
  have heps1 : ContinuousOn (fun q : ℝ × (H × H) ↦ eps q.1) (Icc t₀ T ×ˢ univ) :=
    heps_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have hp1 : ContinuousOn (fun q : ℝ × (H × H) ↦ q.2.1) (Icc t₀ T ×ˢ univ) :=
    continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)
  have hp2 : ContinuousOn (fun q : ℝ × (H × H) ↦ q.2.2) (Icc t₀ T ×ˢ univ) :=
    continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)
  have hgrad_cont := (continuousOn_gradient_moreauEnvelope_comp hΦ hconv hlsc hlam_pos
    hlam_cont).comp (continuousOn_fst.prodMk hp1) fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hcont : ContinuousOn (uncurry (firstOrderFieldZero Φ α eps lam)) (Icc t₀ T ×ˢ univ) :=
    (hp2.prodMk (((((heps1.sqrt.const_mul α).neg).smul hp2).sub hgrad_cont).sub
      (heps1.smul hp1))).congr fun _ _ ↦ rfl
  obtain ⟨Me, hMe⟩ := isCompact_Icc.exists_bound_of_continuousOn heps_cont
  obtain ⟨Ms, hMs⟩ := isCompact_Icc.exists_bound_of_continuousOn (heps_cont.sqrt.const_mul α)
  have hMe0 : 0 ≤ Me := (norm_nonneg _).trans (hMe t₀ (left_mem_Icc.2 hT))
  have hMs0 : 0 ≤ Ms := (norm_nonneg _).trans (hMs t₀ (left_mem_Icc.2 hT))
  refine ⟨hcont, 1 + Ms + lam₀⁻¹ + Me, fun t ht p q ↦ ?_⟩
  rw [firstOrderFieldZero_apply, firstOrderFieldZero_apply, Prod.norm_def, max_le_iff]
  have hglip := (norm_gradient_moreauEnvelope_sub_le hΦ hconv hlsc (hlam_pos t ht) p.1 q.1).trans
    (mul_le_mul (inv_anti₀ hlam₀ (hlam_lb t ht.1)) (norm_fst_le (p - q)) (norm_nonneg _)
      (inv_nonneg.2 hlam₀.le))
  refine ⟨(norm_snd_le (p - q)).trans
    (le_mul_of_one_le_left (norm_nonneg _) (by linarith [inv_pos.2 hlam₀])), ?_⟩
  change ‖(-(α * Real.sqrt (eps t)) • p.2 - ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
      eps t • p.1) - (-(α * Real.sqrt (eps t)) • q.2 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1 - eps t • q.1)‖ ≤ _
  rw [show (-(α * Real.sqrt (eps t)) • p.2 - ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
      eps t • p.1) - (-(α * Real.sqrt (eps t)) • q.2 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1 - eps t • q.1) =
      (-(α * Real.sqrt (eps t)) • (p.2 - q.2) - (∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1)) - eps t • (p.1 - q.1) by module]
  have hb1 : ‖-(α * Real.sqrt (eps t)) • (p.2 - q.2)‖ ≤ Ms * ‖p - q‖ := by
    rw [norm_smul, norm_neg]
    exact mul_le_mul (hMs t ht) (norm_snd_le (p - q)) (norm_nonneg _) hMs0
  have hb2 : ‖eps t • (p.1 - q.1)‖ ≤ Me * ‖p - q‖ := by
    rw [norm_smul]; exact mul_le_mul (hMe t ht) (norm_fst_le (p - q)) (norm_nonneg _) hMe0
  exact (norm_sub_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans <|
    (add_le_add (add_le_add hb1 hglip) hb2).trans (by nlinarith [norm_nonneg (p - q)])

private lemma continuousOn_and_lip_firstOrderFieldPos (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β t₀ lam₀ T : ℝ} (hβ : 0 < β) (hlam₀ : 0 < lam₀) (hT : t₀ ≤ T)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ContinuousOn (uncurry (firstOrderFieldPos Φ α β eps lam t₀)) (Icc t₀ T ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc t₀ T, ∀ p q : H × H,
        ‖firstOrderFieldPos Φ α β eps lam t₀ t p - firstOrderFieldPos Φ α β eps lam t₀ t q‖ ≤
          K * ‖p - q‖ := by
  have hsub : Icc t₀ T ⊆ Ici t₀ := fun t ht ↦ ht.1
  have hlam_pos : ∀ t ∈ Icc t₀ T, 0 < lam t := fun t ht ↦ hlam₀.trans_le (hlam_lb t ht.1)
  have hlam_cont : ContinuousOn lam (Icc t₀ T) := hlam_c1.continuousOn.mono hsub
  have heps_cont : ContinuousOn eps (Icc t₀ T) := heps_c1.continuousOn.mono hsub
  have hdeps_cont := (heps_c1.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono hsub
  let c₁ : ℝ → ℝ := fun t ↦ α * Real.sqrt (eps t) - β⁻¹
  let c₂ : ℝ → ℝ := fun t ↦ (α * β * derivWithin eps (Ici t₀) t) / (2 * Real.sqrt (eps t)) -
    β * eps t - β⁻¹ + α * Real.sqrt (eps t)
  have hc₁_cont : ContinuousOn c₁ (Icc t₀ T) :=
    (heps_cont.sqrt.const_mul α).sub continuousOn_const
  have hc₂_cont : ContinuousOn c₂ (Icc t₀ T) :=
    ((((hdeps_cont.const_mul (α * β)).div (heps_cont.sqrt.const_mul 2)
      fun t ht ↦ by positivity [Real.sqrt_pos.2 (heps_pos t ht.1)]).sub
      (heps_cont.const_mul β)).sub continuousOn_const).add (heps_cont.sqrt.const_mul α)
  have hp1 : ContinuousOn (fun q : ℝ × (H × H) ↦ q.2.1) (Icc t₀ T ×ˢ univ) :=
    continuousOn_fst.comp continuousOn_snd (mapsTo_univ _ _)
  have hp2 : ContinuousOn (fun q : ℝ × (H × H) ↦ q.2.2) (Icc t₀ T ×ˢ univ) :=
    continuousOn_snd.comp continuousOn_snd (mapsTo_univ _ _)
  have hc₁_prod : ContinuousOn (fun q : ℝ × (H × H) ↦ c₁ q.1) (Icc t₀ T ×ˢ univ) :=
    hc₁_cont.comp continuousOn_fst fun _ hq ↦ hq.1
  have hc₂_prod : ContinuousOn (fun q : ℝ × (H × H) ↦ -c₂ q.1) (Icc t₀ T ×ˢ univ) :=
    hc₂_cont.neg.comp continuousOn_fst fun _ hq ↦ hq.1
  have hgrad_cont := (continuousOn_gradient_moreauEnvelope_comp hΦ hconv hlsc hlam_pos
    hlam_cont).comp (continuousOn_fst.prodMk hp1) fun q hq ↦ ⟨hq.1, mem_univ _⟩
  have hcont : ContinuousOn (uncurry (firstOrderFieldPos Φ α β eps lam t₀)) (Icc t₀ T ×ˢ univ) :=
    ((((hgrad_cont.const_smul (-β)).sub (hc₁_prod.smul hp1)).sub (hp2.const_smul β⁻¹)).prodMk
      ((hc₂_prod.smul hp1).sub (hp2.const_smul β⁻¹))).congr fun _ _ ↦ rfl
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₁_cont
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₂_cont
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ t₀ (left_mem_Icc.2 hT))
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ t₀ (left_mem_Icc.2 hT))
  refine ⟨hcont, β * lam₀⁻¹ + M₁ + M₂ + β⁻¹, fun t ht p q ↦ ?_⟩
  rw [firstOrderFieldPos_apply, firstOrderFieldPos_apply, Prod.norm_def, max_le_iff]
  have hglip := (norm_gradient_moreauEnvelope_sub_le hΦ hconv hlsc (hlam_pos t ht) p.1 q.1).trans
    (mul_le_mul (inv_anti₀ hlam₀ (hlam_lb t ht.1)) (norm_fst_le (p - q)) (norm_nonneg _)
      (inv_nonneg.2 hlam₀.le))
  have hb_snd : ‖β⁻¹ • (p.2 - q.2)‖ ≤ β⁻¹ * ‖p - q‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hβ.le)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le (p - q)) (inv_nonneg.2 hβ.le)
  constructor
  · change ‖(-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 - c₁ t • p.1 - β⁻¹ • p.2) -
        (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1 - c₁ t • q.1 - β⁻¹ • q.2)‖ ≤ _
    rw [show (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 - c₁ t • p.1 - β⁻¹ • p.2) -
          (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1 - c₁ t • q.1 - β⁻¹ • q.2) =
        (-β • (∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
          ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1) - c₁ t • (p.1 - q.1)) -
          β⁻¹ • (p.2 - q.2) by module]
    have hb1 : ‖-β • (∇ (moreauEnvelope Φ (lam t).toNNReal) p.1 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) q.1)‖ ≤ β * (lam₀⁻¹ * ‖p - q‖) := by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hβ.le]
      exact mul_le_mul_of_nonneg_left hglip hβ.le
    have hb2 : ‖c₁ t • (p.1 - q.1)‖ ≤ M₁ * ‖p - q‖ := by
      rw [norm_smul]; exact mul_le_mul (hM₁ t ht) (norm_fst_le (p - q)) (norm_nonneg _) hM₁0
    exact (norm_sub_le _ _).trans <| (add_le_add (norm_sub_le _ _) le_rfl).trans <|
      (add_le_add (add_le_add hb1 hb2) hb_snd).trans (by nlinarith [norm_nonneg (p - q)])
  · change ‖(-c₂ t • p.1 - β⁻¹ • p.2) - (-c₂ t • q.1 - β⁻¹ • q.2)‖ ≤ _
    rw [show (-c₂ t • p.1 - β⁻¹ • p.2) - (-c₂ t • q.1 - β⁻¹ • q.2) =
        -c₂ t • (p.1 - q.1) - β⁻¹ • (p.2 - q.2) by module]
    have hb1 : ‖-c₂ t • (p.1 - q.1)‖ ≤ M₂ * ‖p - q‖ := by
      rw [norm_smul, norm_neg]
      exact mul_le_mul (hM₂ t ht) (norm_fst_le (p - q)) (norm_nonneg _) hM₂0
    have hblam : 0 ≤ β * lam₀⁻¹ := by positivity
    exact (norm_sub_le _ _).trans <| (add_le_add hb1 hb_snd).trans
      (by nlinarith [norm_nonneg (p - q)])

private lemma continuousOn_comp_curve {E E' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    {F : ℝ → E → E'} {γ : ℝ → E} {s u : Set ℝ} (hus : u ⊆ s)
    (hF : ContinuousOn (uncurry F) (s ×ˢ univ)) (hγ : ContinuousOn γ u) :
    ContinuousOn (fun t ↦ F t (γ t)) u :=
  hF.comp (continuousOn_id.prodMk hγ) fun _ ht ↦ ⟨hus ht, mem_univ _⟩

private lemma exists_halfline_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : ℝ → E → E} {t₀ : ℝ} (init : E)
    (hF : ∀ T ≥ t₀, ContinuousOn (uncurry F) (Icc t₀ T ×ˢ univ) ∧
      ∃ K : ℝ, ∀ t ∈ Icc t₀ T, ∀ p q : E, ‖F t p - F t q‖ ≤ K * ‖p - q‖) :
    ∃ γ : ℝ → E, γ t₀ = init ∧
      ∀ t ≥ t₀, HasDerivWithinAt γ (F t (γ t)) (Ici t₀) t := by
  let γ : ℝ → E := fun t ↦
    if t₀ ≤ t then ODE.nonautFlow F t₀ (max t (t₀ + 1)) t₀ init t else init
  have hagree : ∀ T ≥ t₀, EqOn γ (ODE.nonautFlow F t₀ T t₀ init) (Icc t₀ T) := fun T hT t ht ↦ by
    simp only [γ, ite_eq_left_iff.2 (fun h ↦ absurd ht.1 h)]
    set T' := max t (t₀ + 1); set Tmax := max T T'
    have hTmax : t₀ ≤ Tmax := hT.trans (le_max_left T T')
    obtain ⟨hcont, K, hlip⟩ := hF Tmax hTmax
    have ht₀_max : t₀ ∈ Icc t₀ Tmax := ⟨le_rfl, hTmax⟩
    have hflow : ∀ R, t₀ ≤ R → R ≤ Tmax → EqOn (ODE.nonautFlow F t₀ Tmax t₀ init)
        (ODE.nonautFlow F t₀ R t₀ init) (Icc t₀ R) := fun R hR0 hRmax ↦ by
      have hsub : Icc t₀ R ⊆ Icc t₀ Tmax := Icc_subset_Icc_right hRmax
      exact ODE.eq_nonautFlow_of_hasDerivWithinAt ⟨le_rfl, hR0⟩
        (hcont.mono (prod_mono_left hsub)) (fun s hs ↦ hlip s (hsub hs))
        ((ODE.continuousOn_nonautFlow ht₀_max hcont hlip init).mono hsub)
        (ODE.nonautFlow_init F ht₀_max init)
        (fun s hs ↦ (ODE.hasDerivWithinAt_nonautFlow ht₀_max hcont hlip init (hsub hs)).mono hsub)
    have h1 := hflow T' (ht.1.trans (le_max_left _ _)) (le_max_right _ _) ⟨ht.1, le_max_left _ _⟩
    exact h1.symm.trans (hflow T hT (le_max_left _ _) ht)
  refine ⟨γ, ?_, fun t ht ↦ ?_⟩
  · rw [hagree (t₀ + 1) (by linarith) ⟨le_rfl, by linarith⟩,
      ODE.nonautFlow_init F ⟨le_rfl, by linarith⟩ init]
  · obtain ⟨hcont, K, hlip⟩ := hF (t + 1) (by linarith)
    have hmem : t ∈ Icc t₀ (t + 1) := ⟨ht, by linarith⟩
    have hd := ODE.hasDerivWithinAt_nonautFlow ⟨le_rfl, by linarith⟩ hcont hlip init hmem
    have hcongr : HasDerivWithinAt γ (F t (γ t)) (Icc t₀ (t + 1)) t := by
      rw [hagree (t + 1) (by linarith) hmem]
      exact hd.congr (hagree (t + 1) (by linarith)) (hagree (t + 1) (by linarith) hmem)
    refine hcongr.mono_of_mem_nhdsWithin ?_
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (lt_add_one t)), self_mem_nhdsWithin]
      with s hs_lt hs_ge using ⟨hs_ge, hs_lt.le⟩

private lemma exists_lipschitzOnWith_flow_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → E → E} {γ : ℝ → E} {t₀ a b : ℝ} (ha : t₀ ≤ a) (hab : a ≤ b)
    (hγd : ∀ t ≥ t₀, HasDerivWithinAt γ (F t (γ t)) (Ici t₀) t)
    (hF : ContinuousOn (uncurry F) (Icc t₀ b ×ˢ univ)) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) :=
  have hγ_cont : ContinuousOn γ (Icc a b) := fun t ht ↦
    ((hγd t (ha.trans ht.1)).continuousWithinAt).mono fun _ hs ↦ ha.trans hs.1
  lipschitzOnWith_Icc_of_hasDerivWithinAt_continuousOn ha hab
    (fun t ht ↦ hγd t (ha.trans ht.1))
    (continuousOn_comp_curve (Icc_subset_Icc_left ha) hF hγ_cont)

private lemma lipschitzOnWith_fst_comp {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → E × E} {s : Set ℝ} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ s) : LipschitzOnWith K (fun t ↦ (γ t).1) s :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    have h := hγ.dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    exact (norm_fst_le (γ u - γ v)).trans h

private lemma lipschitzOnWith_snd_comp {E : Type*} [NormedAddCommGroup E]
    {γ : ℝ → E × E} {s : Set ℝ} {K : ℝ≥0}
    (hγ : LipschitzOnWith K γ s) : LipschitzOnWith K (fun t ↦ (γ t).2) s :=
  LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ by
    have h := hγ.dist_le_mul u hu v hv
    rw [dist_eq_norm, dist_eq_norm] at h ⊢
    exact (norm_snd_le (γ u - γ v)).trans h

private lemma hasDerivAt_of_lipschitz_ae_continuous {γ g : ℝ → H} {a b : ℝ} {K : ℝ≥0}
    (hγ_lip : LipschitzOnWith K γ (Icc a b)) (hg_cont : ContinuousOn g (Icc a b))
    (hae : ∀ᵐ t ∂volume.restrict (Ioo a b), deriv γ t = g t) :
    ∀ t ∈ Ioo a b, HasDerivAt γ (g t) t := fun t ht ↦ by
  have hab : a ≤ b := ht.1.le.trans ht.2.le
  let h : ℝ → H := fun s ↦ g (projIcc a b hab s)
  have hh_cont : Continuous h :=
    hg_cont.comp_continuous (continuous_subtype_val.comp (continuous_projIcc (h := hab)))
      fun s ↦ (projIcc a b hab s).2
  have hprim : HasDerivAt (fun r ↦ γ a + ∫ s in a..r, h s) (g t) t := by
    simpa only [h, projIcc_of_mem hab (Ioo_subset_Icc_self ht)] using
      (hh_cont.integral_hasStrictDerivAt a t).hasDerivAt.const_add (γ a)
  refine hprim.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with r hr
  have hftc := InnerProductSpace.integral_deriv_eq_sub_of_lipschitzOnWith hr.1
    (hγ_lip.mono (Icc_subset_Icc_right hr.2))
  have hcongr : ∫ s in a..r, deriv γ s = ∫ s in a..r, h s := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    rw [uIoc_of_le hr.1, Filter.EventuallyEq, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hr.2) hae] with s hs heq
    rw [heq]
    simp only [h, projIcc_of_mem hab (Ioo_subset_Icc_self (Ioo_subset_Ioo_right hr.2 hs))]
  rw [← hcongr, hftc, add_sub_cancel]

private lemma exists_strongGlobalSolution_zero (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {t₀ lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (x₀ x₁ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α 0 eps lam t₀ x₀ x₁ x := by
  obtain ⟨γ, hγ0, hγd⟩ := exists_halfline_flow (F := firstOrderFieldZero Φ α eps lam) (x₀, x₁)
    fun T hT ↦
      continuousOn_and_lip_firstOrderFieldZero hΦ hconv hlsc α hlam₀ hT hlam_lb hlam_c1 heps_c1
  have hx_d : ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ (γ s).1) (γ t).2 (Ici t₀) t := fun t ht ↦ by
    have h := (hγd t ht).fst; rwa [firstOrderFieldZero_apply] at h
  have hy_d : ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ (γ s).2)
      (-(α * Real.sqrt (eps t)) • (γ t).2 -
        ∇ (moreauEnvelope Φ (lam t).toNNReal) (γ t).1 - eps t • (γ t).1) (Ici t₀) t :=
    fun t ht ↦ by have h := (hγd t ht).snd; rwa [firstOrderFieldZero_apply] at h
  have hx_dw : ∀ t ≥ t₀, derivWithin (fun s ↦ (γ s).1) (Ici t₀) t = (γ t).2 := fun t ht ↦
    (hx_d t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hγ_lip : ∀ a b, t₀ ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) :=
    fun a b ha hab ↦ exists_lipschitzOnWith_flow_Icc ha hab hγd
      (continuousOn_and_lip_firstOrderFieldZero hΦ hconv hlsc α hlam₀ (ha.trans hab)
        hlam_lb hlam_c1 heps_c1).1
  refine ⟨fun s ↦ (γ s).1, isStrongGlobalSolution_iff.2
    ⟨congrArg Prod.fst hγ0, ?_, fun t ht ↦ ?_, fun a b ha hab ↦ ?_, fun a b ha hab ↦ ?_, ?_⟩⟩
  · rw [hx_dw t₀ le_rfl]; exact congrArg Prod.snd hγ0
  · rw [hx_dw t ht]; exact hx_d t ht
  · obtain ⟨K, hK⟩ := hγ_lip a b ha hab
    exact ⟨K, lipschitzOnWith_congr_set (lipschitzOnWith_snd_comp hK)
      fun t ht ↦ hx_dw t (ha.trans ht.1)⟩
  · obtain ⟨K, hK⟩ := hγ_lip a b ha hab
    exact lipschitzOnWith_gradient_moreauEnvelope_comp_Icc hΦ hconv hlsc ha hab
      (fun t ht ↦ hlam₀.trans_le (hlam_lb t ht)) hlam_c1 (lipschitzOnWith_fst_comp hK)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hxd_t := (hx_d t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hdx_eq : deriv (fun s ↦ (γ s).1) =ᶠ[𝓝 t] fun s ↦ (γ s).2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ((hx_d s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
    have hddx :=
      (((hy_d t ht.le).hasDerivAt (Ici_mem_nhds ht)).congr_of_eventuallyEq hdx_eq).deriv
    rw [hddx, hxd_t.deriv, zero_smul]; module

private lemma exists_strongGlobalSolution_pos (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β t₀ lam₀ : ℝ} (hβ : 0 < β) (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (x₀ x₁ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x := by
  obtain ⟨γ, hγ0, hγd⟩ := exists_halfline_flow
    (F := firstOrderFieldPos Φ α β eps lam t₀) (firstOrderInitPos Φ α β eps lam t₀ x₀ x₁)
    fun T hT ↦ continuousOn_and_lip_firstOrderFieldPos hΦ hconv hlsc α hβ hlam₀ hT hlam_lb
      heps_pos hlam_c1 heps_c1
  have hx_d : ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ (γ s).1)
      (-β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (γ t).1 -
        (α * Real.sqrt (eps t) - β⁻¹) • (γ t).1 - β⁻¹ • (γ t).2) (Ici t₀) t := fun t ht ↦ by
    have h := (hγd t ht).fst; rwa [firstOrderFieldPos_apply] at h
  have hy_d : ∀ t ≥ t₀, HasDerivWithinAt (fun s ↦ (γ s).2)
      (-((α * β * derivWithin eps (Ici t₀) t) / (2 * Real.sqrt (eps t)) -
          β * eps t - β⁻¹ + α * Real.sqrt (eps t)) • (γ t).1 - β⁻¹ • (γ t).2) (Ici t₀) t :=
    fun t ht ↦ by have h := (hγd t ht).snd; rwa [firstOrderFieldPos_apply] at h
  have hx_dw : ∀ t ≥ t₀, derivWithin (fun s ↦ (γ s).1) (Ici t₀) t =
      -β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (γ t).1 -
        (α * Real.sqrt (eps t) - β⁻¹) • (γ t).1 - β⁻¹ • (γ t).2 :=
    fun t ht ↦ (hx_d t ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hγ_lip : ∀ a b, t₀ ≤ a → a ≤ b → ∃ K : ℝ≥0, LipschitzOnWith K γ (Icc a b) :=
    fun a b ha hab ↦ exists_lipschitzOnWith_flow_Icc ha hab hγd
      (continuousOn_and_lip_firstOrderFieldPos hΦ hconv hlsc α hβ hlam₀ (ha.trans hab)
        hlam_lb heps_pos hlam_c1 heps_c1).1
  have hg_lip : ∀ a b, t₀ ≤ a → a ≤ b → ∃ K : ℝ≥0,
      LipschitzOnWith K (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (γ s).1) (Icc a b) := by
    intro a b ha hab
    obtain ⟨K, hK⟩ := hγ_lip a b ha hab
    exact lipschitzOnWith_gradient_moreauEnvelope_comp_Icc hΦ hconv hlsc ha hab
      (fun t ht ↦ hlam₀.trans_le (hlam_lb t ht)) hlam_c1 (lipschitzOnWith_fst_comp hK)
  have hdx_lip : ∀ a b, t₀ ≤ a → a ≤ b →
      ∃ K : ℝ≥0, LipschitzOnWith K (derivWithin (fun s ↦ (γ s).1) (Ici t₀)) (Icc a b) := by
    intro a b ha hab
    obtain ⟨Kg, hKg⟩ := hg_lip a b ha hab
    obtain ⟨K, hK⟩ := hγ_lip a b ha hab
    have hc_c1 : ContDiffOn ℝ 1 (fun t ↦ α * Real.sqrt (eps t) - β⁻¹) (Ici t₀) :=
      (contDiffOn_const.mul (heps_c1.sqrt fun t ht ↦ (heps_pos t ht).ne')).sub contDiffOn_const
    obtain ⟨Kc, hKc⟩ := exists_lipschitzOnWith_Icc_of_contDiffOn ha hab hc_c1
    obtain ⟨Kcx, hKcx⟩ := lipschitzOnWith_smul_Icc hab hKc (lipschitzOnWith_fst_comp hK)
    have hcomb := ((lipschitzOnWith_const_smul_Icc (-β) hKg).sub hKcx).sub
      (lipschitzOnWith_const_smul_Icc β⁻¹ (lipschitzOnWith_snd_comp hK))
    exact ⟨_, lipschitzOnWith_congr_set hcomb fun t ht ↦ hx_dw t (ha.trans ht.1)⟩
  refine ⟨fun s ↦ (γ s).1, isStrongGlobalSolution_iff.2
    ⟨congrArg Prod.fst hγ0, ?_, fun t ht ↦ ?_, hdx_lip, hg_lip, ?_⟩⟩
  · rw [hx_dw t₀ le_rfl, congrArg Prod.fst hγ0, congrArg Prod.snd hγ0, firstOrderInitPos_snd]
    exact firstOrderPos_init_cancel hβ.ne' (∇ (moreauEnvelope Φ (lam t₀).toNNReal) x₀) x₀ x₁
  · rw [hx_dw t ht]; exact hx_d t ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi,
      InnerProductSpace.ae_hasDerivAt_of_locally_lipschitzOn_Ioi hg_lip] with t ht hgd
    have hxd_t := (hx_d t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have hyd_t := (hy_d t ht.le).hasDerivAt (Ici_mem_nhds ht)
    have heps_t : HasDerivAt eps (derivWithin eps (Ici t₀) t) t :=
      ((heps_c1.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt
        (Ici_mem_nhds ht)
    have hc_t : HasDerivAt (fun s ↦ α * Real.sqrt (eps s) - β⁻¹)
        (α * (derivWithin eps (Ici t₀) t / (2 * Real.sqrt (eps t)))) t :=
      ((heps_t.sqrt (heps_pos t ht.le).ne').const_mul α).sub_const β⁻¹
    have hdx_eq : deriv (fun s ↦ (γ s).1) =ᶠ[𝓝 t] fun s ↦
        -β • ∇ (moreauEnvelope Φ (lam s).toNNReal) (γ s).1 -
          (α * Real.sqrt (eps s) - β⁻¹) • (γ s).1 - β⁻¹ • (γ s).2 := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact ((hx_d s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
    have hddx := (((hgd.const_smul (-β)).sub (hc_t.smul hxd_t)).sub
      (hyd_t.const_smul β⁻¹)).congr_of_eventuallyEq hdx_eq
    rw [hddx.deriv, hxd_t.deriv]
    exact firstOrderPos_ode_cancel hβ.ne' (Real.sqrt_pos.2 (heps_pos t ht.le)).ne'
      (deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (γ s).1) t)
      (∇ (moreauEnvelope Φ (lam t).toNNReal) (γ t).1) (γ t).1 (γ t).2

private lemma unique_strongGlobalSolution_zero (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {t₀ lam₀ : ℝ} (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    {x₀ x₁ : H} {x₁' x₂' : ℝ → H}
    (hx₁ : IsStrongGlobalSolution Φ α 0 eps lam t₀ x₀ x₁ x₁')
    (hx₂ : IsStrongGlobalSolution Φ α 0 eps lam t₀ x₀ x₁ x₂') :
    EqOn x₁' x₂' (Ici t₀) := by
  have hsol : ∀ {x : ℝ → H}, IsStrongGlobalSolution Φ α 0 eps lam t₀ x₀ x₁ x →
      ∀ T ≥ t₀, EqOn (fun t ↦ (x t, derivWithin x (Ici t₀) t))
        (ODE.nonautFlow (firstOrderFieldZero Φ α eps lam) t₀ T t₀ (x₀, x₁)) (Icc t₀ T) := by
    intro x hx T hT
    obtain ⟨hcont_F, K, hlip_F⟩ :=
      continuousOn_and_lip_firstOrderFieldZero hΦ hconv hlsc α hlam₀ hT hlam_lb hlam_c1 heps_c1
    obtain ⟨hx0, hdx0, hxd, hdx_lip, -, hode⟩ := isStrongGlobalSolution_iff.1 hx
    obtain ⟨Ky, hKy⟩ := hdx_lip t₀ T le_rfl hT
    have hx_cont : ContinuousOn x (Icc t₀ T) := fun t ht ↦
      ((hxd t ht.1).continuousWithinAt).mono fun _ hs ↦ hs.1
    have hγ_cont := hx_cont.prodMk hKy.continuousOn
    have hF2_cont := (continuousOn_comp_curve subset_rfl hcont_F hγ_cont).snd
    have hae_y : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
        deriv (derivWithin x (Ici t₀)) t =
          (firstOrderFieldZero Φ α eps lam t (x t, derivWithin x (Ici t₀) t)).2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hode] with t ht hode_t
      have hy_eq : deriv x =ᶠ[𝓝 t] derivWithin x (Ici t₀) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact ((hxd s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
      have hdx_t := ((hxd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).deriv
      rw [zero_smul, add_zero, hdx_t] at hode_t
      rw [hy_eq.deriv_eq.symm, firstOrderFieldZero_apply]
      calc deriv (deriv x) t
          = (deriv (deriv x) t + (α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t +
              ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t) -
            (α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t -
            ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by module
        _ = -(α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t -
            ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by rw [hode_t]; module
    have hy_d := hasDerivAt_of_lipschitz_ae_continuous hKy hF2_cont hae_y
    exact ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩ hcont_F hlip_F hγ_cont
      (Prod.ext hx0 hdx0) fun t ht ↦
        ((hxd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).prodMk (hy_d t ht)
  intro t ht
  exact (congrArg Prod.fst (hsol hx₁ t ht ⟨ht, le_rfl⟩)).trans
    (congrArg Prod.fst (hsol hx₂ t ht ⟨ht, le_rfl⟩)).symm

private def auxMomentumPos (Φ : H → EReal) (α β : ℝ) (eps lam : ℝ → ℝ) (t₀ : ℝ)
    (x : ℝ → H) (t : ℝ) : H :=
  -β • (derivWithin x (Ici t₀) t + β • ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)) +
    (1 - α * β * Real.sqrt (eps t)) • x t

private lemma unique_strongGlobalSolution_pos (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    (α : ℝ) {β t₀ lam₀ : ℝ} (hβ : 0 < β) (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    {x₀ x₁ : H} {x₁' x₂' : ℝ → H}
    (hx₁ : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x₁')
    (hx₂ : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x₂') :
    EqOn x₁' x₂' (Ici t₀) := by
  have hsol : ∀ {x : ℝ → H}, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x →
      ∀ T ≥ t₀, EqOn (fun t ↦ (x t, auxMomentumPos Φ α β eps lam t₀ x t))
        (ODE.nonautFlow (firstOrderFieldPos Φ α β eps lam t₀) t₀ T t₀
          (firstOrderInitPos Φ α β eps lam t₀ x₀ x₁)) (Icc t₀ T) := by
    intro x hx T hT
    obtain ⟨hcont_F, K, hlip_F⟩ :=
      continuousOn_and_lip_firstOrderFieldPos hΦ hconv hlsc α hβ hlam₀ hT hlam_lb heps_pos
        hlam_c1 heps_c1
    obtain ⟨hx0, hdx0, hxd, hdx_lip, hg_lip, hode⟩ := isStrongGlobalSolution_iff.1 hx
    obtain ⟨Kdx, hKdx⟩ := hdx_lip t₀ T le_rfl hT
    obtain ⟨Kg, hKg⟩ := hg_lip t₀ T le_rfl hT
    obtain ⟨Kx, hKx⟩ := lipschitzOnWith_Icc_of_hasDerivWithinAt_continuousOn le_rfl hT
      (fun t ht ↦ hxd t ht.1) hKdx.continuousOn
    have hc_c1 : ContDiffOn ℝ 1 (fun t ↦ 1 - α * β * Real.sqrt (eps t)) (Ici t₀) :=
      contDiffOn_const.sub
        (contDiffOn_const.mul (heps_c1.sqrt fun t ht ↦ (heps_pos t ht).ne'))
    obtain ⟨Kc, hKc⟩ := exists_lipschitzOnWith_Icc_of_contDiffOn le_rfl hT hc_c1
    obtain ⟨Kcx, hKcx⟩ := lipschitzOnWith_smul_Icc hT hKc hKx
    have hy_lip : LipschitzOnWith (‖-β‖₊ * (Kdx + ‖β‖₊ * Kg) + Kcx)
        (auxMomentumPos Φ α β eps lam t₀ x) (Icc t₀ T) :=
      lipschitzOnWith_congr_set
        ((lipschitzOnWith_const_smul_Icc (-β)
          (hKdx.add (lipschitzOnWith_const_smul_Icc β hKg))).add hKcx)
        fun _ _ ↦ rfl
    have hγ_cont := hKx.continuousOn.prodMk hy_lip.continuousOn
    have hF2_cont := (continuousOn_comp_curve subset_rfl hcont_F hγ_cont).snd
    have hdx_eq_F1 : ∀ t ≥ t₀, derivWithin x (Ici t₀) t =
        (firstOrderFieldPos Φ α β eps lam t₀ t
          (x t, auxMomentumPos Φ α β eps lam t₀ x t)).1 := fun t _ ↦ by
      rw [firstOrderFieldPos_apply]
      exact (firstOrderPos_init_cancel hβ.ne'
        (∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)) (x t) (derivWithin x (Ici t₀) t)).symm
    have hae_y : ∀ᵐ t ∂volume.restrict (Ioo t₀ T),
        deriv (auxMomentumPos Φ α β eps lam t₀ x) t =
          (firstOrderFieldPos Φ α β eps lam t₀ t
            (x t, auxMomentumPos Φ α β eps lam t₀ x t)).2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo hKdx,
        InnerProductSpace.lipschitzOnWith_ae_hasDerivAt_Ioo hKg,
        ae_restrict_of_ae_restrict_of_subset Ioo_subset_Ioi_self hode] with t ht hdxd hgd hode_t
      have hxt : HasDerivAt x (derivWithin x (Ici t₀) t) t :=
        (hxd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)
      have heps_t : HasDerivAt eps (derivWithin eps (Ici t₀) t) t :=
        ((heps_c1.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt).hasDerivAt
          (Ici_mem_nhds ht.1)
      have hc_t : HasDerivAt (fun s ↦ 1 - α * β * Real.sqrt (eps s))
          (-(α * β * (derivWithin eps (Ici t₀) t / (2 * Real.sqrt (eps t))))) t :=
        ((heps_t.sqrt (heps_pos t ht.1.le).ne').const_mul (α * β)).const_sub 1
      have hyd_t : HasDerivAt (auxMomentumPos Φ α β eps lam t₀ x)
          (-β • (deriv (derivWithin x (Ici t₀)) t +
              β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t) +
            ((1 - α * β * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t +
              (-(α * β * (derivWithin eps (Ici t₀) t / (2 * Real.sqrt (eps t))))) • x t)) t :=
        (((hdxd.add (hgd.const_smul β)).const_smul (-β)).add
          (hc_t.smul hxt)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      have hdx_ev : deriv x =ᶠ[𝓝 t] derivWithin x (Ici t₀) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact ((hxd s hs.le).hasDerivAt (Ici_mem_nhds hs)).deriv
      have hode_rel : deriv (deriv x) t +
            β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t =
          -(α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t -
            ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by
        rw [hxt.deriv] at hode_t
        calc deriv (deriv x) t +
              β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t
            = (deriv (deriv x) t + (α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t +
                β • deriv (fun s ↦ ∇ (moreauEnvelope Φ (lam s).toNNReal) (x s)) t +
                ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) + eps t • x t) -
              (α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t -
              ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by module
          _ = -(α * Real.sqrt (eps t)) • derivWithin x (Ici t₀) t -
              ∇ (moreauEnvelope Φ (lam t).toNNReal) (x t) - eps t • x t := by rw [hode_t]; module
      rw [hyd_t.deriv, hdx_ev.deriv_eq.symm, hode_rel, firstOrderFieldPos_apply]
      exact firstOrderPos_y_deriv_cancel hβ.ne' (derivWithin x (Ici t₀) t)
        (∇ (moreauEnvelope Φ (lam t).toNNReal) (x t)) (x t)
    have hy_d := hasDerivAt_of_lipschitz_ae_continuous hy_lip hF2_cont hae_y
    exact ODE.eq_nonautFlow_of_hasDerivAt ⟨le_rfl, hT⟩ hcont_F hlip_F hγ_cont
      (Prod.ext hx0 (by simp only [firstOrderInitPos_snd, auxMomentumPos, hx0, hdx0]))
      fun t ht ↦ ((hdx_eq_F1 t ht.1.le ▸ (hxd t ht.1.le).hasDerivAt (Ici_mem_nhds ht.1)).prodMk
        (hy_d t ht))
  intro t ht
  exact (congrArg Prod.fst (hsol hx₁ t ht ⟨ht, le_rfl⟩)).trans
    (congrArg Prod.fst (hsol hx₂ t ht ⟨ht, le_rfl⟩)).symm

/-- Global existence and uniqueness on `[t₀, +∞)` of strong global solutions for the
second-order Tikhonov-regularized Hessian-driven damped inertial system, assuming `0 ≤ β`,
`lam(t) ≥ lam₀ > 0`, `eps(t) > 0`, and `lam, eps ∈ C¹([t₀, +∞))`. -/
theorem exists_isStrongGlobalSolution_unique_on_Ici (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {α β t₀ lam₀ : ℝ} (hβ : 0 ≤ β) (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (x₀ x₁ : H) :
    (∃ x : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x) ∧
      ∀ x₁' x₂' : ℝ → H,
        IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x₁' →
        IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x₂' →
        EqOn x₁' x₂' (Ici t₀) := by
  rcases hβ.eq_or_lt with rfl | hβ_pos
  · exact ⟨exists_strongGlobalSolution_zero hΦ hconv hlsc α hlam₀ hlam_lb hlam_c1 heps_c1 x₀ x₁,
      fun _ _ h1 h2 ↦
        unique_strongGlobalSolution_zero hΦ hconv hlsc α hlam₀ hlam_lb hlam_c1 heps_c1 h1 h2⟩
  · exact ⟨exists_strongGlobalSolution_pos hΦ hconv hlsc α hβ_pos hlam₀ hlam_lb heps_pos
        hlam_c1 heps_c1 x₀ x₁,
      fun _ _ h1 h2 ↦
        unique_strongGlobalSolution_pos hΦ hconv hlsc α hβ_pos hlam₀ hlam_lb heps_pos
          hlam_c1 heps_c1 h1 h2⟩

/-- Existence and uniqueness on `[t₀, +∞)` packaged as a single witness trajectory `x : ℝ → H`
such that every strong global solution agrees with `x` for all `t ≥ t₀`. -/
theorem existsUnique_isStrongGlobalSolution (hΦ : IsProper Φ)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hlsc : LowerSemicontinuous Φ)
    {α β t₀ lam₀ : ℝ} (hβ : 0 ≤ β) (hlam₀ : 0 < lam₀)
    {eps lam : ℝ → ℝ} (hlam_lb : ∀ t ≥ t₀, lam₀ ≤ lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (x₀ x₁ : H) :
    ∃ x : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x ∧
      ∀ y : ℝ → H, IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ y →
        ∀ t ≥ t₀, y t = x t := by
  obtain ⟨⟨x, hx⟩, huniq⟩ := exists_isStrongGlobalSolution_unique_on_Ici hΦ hconv hlsc hβ hlam₀
    hlam_lb heps_pos hlam_c1 heps_c1 x₀ x₁
  exact ⟨x, hx, fun y hy t ht ↦ huniq y x hy hx ht⟩

end ExistenceUniqueness

/-! ### 5. Continuous-Time Opial's Lemma (Appendix Lemma 7) -/

section OpialLemma

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Continuous-time Opial weak convergence criterion on `[t₀, +∞)`: if `S` is nonempty,
`lim_{t → +∞} ‖x t - z‖` exists for every `z ∈ S`, and every weak sequential cluster point of `x`
along sequences `t_n ≥ t₀` with `t_n → +∞` lies in `S`, then `x t` converges weakly to a unique
element of `S`. -/
theorem opial_weak_convergence_Ici {S : Set H} (hS : S.Nonempty) {x : ℝ → H} (t₀ : ℝ)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), (∀ n, t₀ ≤ t_n n) → Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  InnerProductSpace.existsUnique_mem_and_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub_ge
    hS t₀ hlim hsub

/-- Continuous-time Opial weak convergence criterion on `[0, +∞)`: if `S` is nonempty,
`lim_{t → +∞} ‖x t - z‖` exists for every `z ∈ S`, and every weak sequential cluster point of `x`
as `t_n → +∞` lies in `S`, then `x t` converges weakly to some element of `S`. -/
theorem opial_weak_convergence {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t ↦ ‖x t - z‖) atTop (𝓝 l))
    (hsub : ∀ (t_n : ℕ → ℝ) (y : H), Tendsto t_n atTop atTop →
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (t_n n))) atTop (𝓝 (toWeakSpace ℝ H y)) → y ∈ S) :
    ∃ xStar ∈ S, Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H xStar)) :=
  InnerProductSpace.exists_mem_and_tendsto_toWeakSpace_atTop_of_forall_tendsto_norm_sub
    hS hlim hsub

end OpialLemma

end Papers.arxiv_2303_09980

end

end

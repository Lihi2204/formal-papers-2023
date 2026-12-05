module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Accelerated Potential, One-Iteration Descent, Schedule, and First Summable Bounds

This module develops the Lyapunov potential function, deterministic and conditional-expectation
one-iteration descent estimates, parameter schedule identities, explicit convergence constants,
initial bounds, and the first two summable convergence bounds for the Accelerated Randomized
Block-Coordinate Optimistic Gradient (ARCOG) algorithm of Quoc Tran-Dinh and Yang Luo, *Randomized
Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`).

## Main declarations

- **ARCOG Lyapunov potential**: `arcogPotential`, `arcogPotential_def`, `arcogPotential_self`,
  `arcogPotential_nonneg`, `arcogPotential_ge_dist_sq`.
- **Deterministic and conditional one-iteration descent**: `arcogPotential_one_step_det`,
  `arcog_one_iter_estimate`, `arcog_one_iter_estimate_of_blockCocoercive`.
- **Standard ARCOG parameter schedule**: `arcogT`, `arcogT_def`, `arcogT_zero`, `arcogTheta`,
  `arcogTheta_def`, `arcogEta`, `arcogEta_def`, `arcogEtaPrev`, `arcogEtaPrev_def`,
  `arcogEtaPrev_zero`, `arcogEtaPrev_succ`, `arcogT_pos`, `arcogT_sub_one_pos`,
  `arcogT_sub_two_pos`, `arcogTheta_eq`, `arcogEta_eq`, `arcogEtaPrev_eq`, `arcogTheta_pos`,
  `arcogTheta_ne_zero`, `arcogEta_pos`, `arcogEtaPrev_pos`, `arcogEta_ge_half`,
  `arcogEtaPrev_zero_le_half`, `arcogT_mul_etaPrev_zero`, `arcog_param_cond_1`,
  `arcog_param_cond_gamma`, `arcog_coeff_simplify`, `arcog_mu_coeff`,
  `arcog_theta_div_etaPrev_pos`, `arcog_theta_div_etaPrev_le`, `arcog_theta_div_etaPrev_lt_one`,
  `arcog_convex_coeff_bound`, `arcog_step_e_identities`.
- **Convergence constants**: `arcogLambda0`, `arcogLambda0_def`, `le_arcogLambda0`,
  `arcogLambda0_pos`, `arcogLambda1`, `arcogLambda1_def`, `arcogLambda1_le`, `arcogLambda1_pos`,
  `arcogLambda2`, `arcogLambda2_def`, `le_arcogLambda2`, `arcogLambda2_nonneg`, `arcogLambda3`,
  `arcogLambda3_def`, `arcogLambda3_le`, `arcogLambda3_pos`, `arcogC0`, `arcogC0_def`,
  `arcogC0_ge_four_nu`, `arcogC0_pos`, `arcogC1`, `arcogC1_def`, `arcogC1_pos`, `arcogC2`,
  `arcogC2_def`, `arcogC2_pos`.
- **Initial bounds, simplified descent, and first two summable bounds**: `arcogPotential_zero_le`,
  `arcog_condExp_potential_le_full`, `arcog_condExp_potential_le`, `arcog_sum_weighted_diff_G_le`,
  `arcog_sum_step_le`, `arcog_summable_diff_G`, `arcog_tsum_diff_G_le`, `arcog_summable_step`,
  `arcog_tsum_step_le`.

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- : `arcogPotential`, `arcogPotential_nonneg`,
  `arcogPotential_ge_dist_sq`.
- , :
  `arcogPotential_one_step_det`, `arcog_one_iter_estimate`,
  `arcog_one_iter_estimate_of_blockCocoercive`.
- : `arcogT`, `arcogTheta`, `arcogEta`, `arcogEtaPrev`, and
  schedule algebraic identities.
- , :
  `arcogLambda0`, `arcogLambda1`, `arcogLambda2`, `arcogLambda3`, `arcogC0`, `arcogC1`, `arcogC2`.
- , , ,
  and first two lines of : `arcogPotential_zero_le`,
  `arcog_condExp_potential_le`, `arcog_sum_weighted_diff_G_le`, `arcog_sum_step_le`,
  `arcog_summable_diff_G`, `arcog_tsum_diff_G_le`, `arcog_summable_step`, `arcog_tsum_step_le`.

## Formalization notes

In , the source sets $\theta_0 = 0$, which makes
$\tau_1 = \tau_0 \theta_0 = 0$ in  and . Here we
use the strictly positive schedule `arcogT ν k = (k + 2 * ν + 1) / ν`,
`arcogTheta ν k = (k + 1) / (k + 2 * ν + 2) > 0`, and
`arcogEta ν k = (k + ν + 1) / (k + 2 * ν + 2)` ($\nu > 3$, $\gamma_k = \theta_k$), with
 extrema `arcogLambda2` and `arcogLambda3`; see
`Papers/arxiv_2301_03113/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace MeasureTheory

/-! ### ARCOG Lyapunov Potential Function -/

section Potential

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Potential function for the ARCOG algorithm:
$\hat{\mathcal{P}}(x, x_{\mathrm{prev}}) = 2\omega t \eta_{\mathrm{prev}}
(\langle G x_{\mathrm{prev}}, x_{\mathrm{prev}} - x^\star \rangle -
\sum_i \beta_i \|[G x_{\mathrm{prev}}]_i\|^2) +
\|x_{\mathrm{prev}} - x^\star + t (x - x_{\mathrm{prev}})\|^2 +
\mu \|x_{\mathrm{prev}} - x^\star\|^2$. -/
noncomputable def arcogPotential (G : PiLp 2 E → PiLp 2 E) (ω : ℝ) (β : ι → ℝ)
    (t etaPrev mu : ℝ) (xStar x xPrev : PiLp 2 E) : ℝ :=
  2 * ω * t * etaPrev * (⟪G xPrev, xPrev - xStar⟫_ℝ - ∑ i : ι, β i * ‖G xPrev i‖ ^ 2) +
    ‖xPrev - xStar + t • (x - xPrev)‖ ^ 2 + mu * ‖xPrev - xStar‖ ^ 2

/-- Definitional equality for `arcogPotential`. -/
theorem arcogPotential_def (G : PiLp 2 E → PiLp 2 E) (ω : ℝ) (β : ι → ℝ)
    (t etaPrev mu : ℝ) (xStar x xPrev : PiLp 2 E) :
    arcogPotential G ω β t etaPrev mu xStar x xPrev =
      2 * ω * t * etaPrev * (⟪G xPrev, xPrev - xStar⟫_ℝ - ∑ i : ι, β i * ‖G xPrev i‖ ^ 2) +
        ‖xPrev - xStar + t • (x - xPrev)‖ ^ 2 + mu * ‖xPrev - xStar‖ ^ 2 :=
  by rfl

/-- Evaluation of `arcogPotential` when both iterate arguments coincide (`x = xPrev`). -/
@[simp, grind =]
theorem arcogPotential_self (G : PiLp 2 E → PiLp 2 E) (ω : ℝ) (β : ι → ℝ)
    (t etaPrev mu : ℝ) (xStar x : PiLp 2 E) :
    arcogPotential G ω β t etaPrev mu xStar x x =
      2 * ω * t * etaPrev * (⟪G x, x - xStar⟫_ℝ - ∑ i : ι, β i * ‖G x i‖ ^ 2) +
        (1 + mu) * ‖x - xStar‖ ^ 2 := by
  simp only [arcogPotential_def, sub_self, smul_zero, add_zero]
  ring

private lemma inner_sub_sum_beta_nonneg {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ}
    {xStar : PiLp 2 E} (hG : IsWeightedCocoercive G βBar) (hxStar : G xStar = 0)
    (hβ : ∀ i, β i ≤ βBar i) (u : PiLp 2 E) :
    0 ≤ ⟪G u, u - xStar⟫_ℝ - ∑ i : ι, β i * ‖G u i‖ ^ 2 := by
  have h1 : ∑ i : ι, βBar i * ‖G u i‖ ^ 2 ≤ ⟪G u, u - xStar⟫_ℝ := by
    simpa only [hxStar, sub_zero, PiLp.zero_apply] using (isWeightedCocoercive_iff.mp hG) u xStar
  have h2 : ∑ i : ι, β i * ‖G u i‖ ^ 2 ≤ ∑ i : ι, βBar i * ‖G u i‖ ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hβ i) (sq_nonneg _)
  linarith

/-- Nonnegativity of `arcogPotential` under weighted cocoercivity, $G x^\star = 0$,
$\beta_i \le \bar{\beta}_i$, and $\omega, t, \eta_{\mathrm{prev}}, \mu \ge 0$. -/
theorem arcogPotential_nonneg {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ}
    {ω t etaPrev mu : ℝ} {xStar : PiLp 2 E} (x xPrev : PiLp 2 E)
    (hG : IsWeightedCocoercive G βBar) (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i)
    (hω : 0 ≤ ω) (ht : 0 ≤ t) (heta : 0 ≤ etaPrev) (hmu : 0 ≤ mu) :
    0 ≤ arcogPotential G ω β t etaPrev mu xStar x xPrev := by
  rw [arcogPotential_def]
  have hR := inner_sub_sum_beta_nonneg hG hxStar hβ xPrev
  have h1 : 0 ≤ 2 * ω * t * etaPrev *
      (⟪G xPrev, xPrev - xStar⟫_ℝ - ∑ i : ι, β i * ‖G xPrev i‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hω) ht) heta) hR
  have h2 : 0 ≤ ‖xPrev - xStar + t • (x - xPrev)‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ mu * ‖xPrev - xStar‖ ^ 2 := mul_nonneg hmu (sq_nonneg _)
  linarith

/-- When $\mu = 1$, `arcogPotential` dominates $\|x_{\mathrm{prev}} - x^\star\|^2$ under weighted
cocoercivity, $G x^\star = 0$, $\beta_i \le \bar{\beta}_i$, and $\omega, t, \eta_{\mathrm{prev}}
\ge 0$. -/
theorem arcogPotential_ge_dist_sq {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ}
    {ω t etaPrev : ℝ} {xStar : PiLp 2 E} (x xPrev : PiLp 2 E)
    (hG : IsWeightedCocoercive G βBar) (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i)
    (hω : 0 ≤ ω) (ht : 0 ≤ t) (heta : 0 ≤ etaPrev) :
    ‖xPrev - xStar‖ ^ 2 ≤ arcogPotential G ω β t etaPrev 1 xStar x xPrev := by
  rw [arcogPotential_def]
  have hR := inner_sub_sum_beta_nonneg hG hxStar hβ xPrev
  have h1 : 0 ≤ 2 * ω * t * etaPrev *
      (⟪G xPrev, xPrev - xStar⟫_ℝ - ∑ i : ι, β i * ‖G xPrev i‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hω) ht) heta) hR
  have h2 : 0 ≤ ‖xPrev - xStar + t • (x - xPrev)‖ ^ 2 := sq_nonneg _
  linarith

end Potential

/-! ### Deterministic One-Iteration Bound and Conditional Expectation Descent -/

section OneStepDet

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma quad_step_weighted_sum {p : ι → ℝ} (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1)
    (ω tNext : ℝ) (z d : PiLp 2 E) :
    ∑ i : ι, p i * ‖z - (ω * tNext / p i) • blockProj i d‖ ^ 2 =
      ‖z‖ ^ 2 - 2 * ω * tNext * ⟪z, d⟫_ℝ + ∑ i : ι, (ω ^ 2 * tNext ^ 2 / p i) * ‖d i‖ ^ 2 := by
  have hterm : ∀ i : ι,
      p i * ‖z - (ω * tNext / p i) • blockProj i d‖ ^ 2 =
        p i * ‖z‖ ^ 2 - 2 * ω * tNext * ⟪z i, d i⟫_ℝ +
          (ω ^ 2 * tNext ^ 2 / p i) * ‖d i‖ ^ 2 := by
    intro i
    have hpi : p i ≠ 0 := (hp i).ne'
    rw [norm_sub_sq_real, inner_smul_right, inner_blockProj_right, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs, norm_blockProj_sq]
    field_simp [hpi]
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum, hpSum, one_mul, PiLp.inner_apply]

private lemma block_quad_identity {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) {η γ s : ℝ} (hη : η ≠ 0) (hs : s + 1 ≠ 0) (hγ : γ = s / (s + 1) * η) :
    η * ‖a‖ ^ 2 - γ * ‖b‖ ^ 2 + s * η * ‖a - b‖ ^ 2 =
      ((s + 1) / η) * ‖η • a - γ • b‖ ^ 2 := by
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right]
  simp only [conj_trivial]
  rw [hγ]
  field_simp [hη, hs]
  ring

/-- Deterministic weighted-sum one-iteration descent estimate for `arcogPotential`: averaging
over the block index $i$ with probabilities $p_i$ yields the key potential decrease under weighted
cocoercivity and the ARCOG parameter relations. -/
theorem arcogPotential_one_step_det {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {ω t tNext etaPrev mu θ η γ : ℝ} (muNext : ℝ) {xStar : PiLp 2 E} (x xPrev : PiLp 2 E)
    (hG : IsWeightedCocoercive G βBar) (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i)
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hω : 0 < ω) (htNext : 0 < tNext)
    (hθNonneg : 0 ≤ θ) (hη : 0 < η) (htMu : 0 < t - mu)
    (hCond1 : (1 - 1 / (t - mu)) * tNext * η ≤ t * etaPrev)
    (hθEq : θ = (t - mu - 1) / tNext)
    (hγEq : γ = (tNext * θ) / (tNext * θ + 1) * η) :
    mu * (2 * t - mu - 1) * ‖x - xPrev‖ ^ 2 - (muNext - mu) * ‖x - xStar‖ ^ 2 +
        ∑ i : ι, (ω * tNext * (2 * β i * p i * (tNext * θ + 1) - ω * tNext * η) / (η * p i)) *
          ‖η • G x i - γ • G xPrev i‖ ^ 2 +
        2 * ω * tNext ^ 2 * θ * η * ∑ i : ι, (βBar i - β i) * ‖G x i - G xPrev i‖ ^ 2 ≤
      arcogPotential G ω β t etaPrev mu xStar x xPrev -
        ∑ i : ι, p i *
          arcogPotential G ω β tNext η muNext xStar
            (x + θ • (x - xPrev) - (ω / p i) • blockProj i (η • G x - γ • G xPrev)) x := by
  set d := η • G x - γ • G xPrev
  set u := x - xStar
  set v := x - xPrev
  have hts : tNext * θ = t - mu - 1 := by rw [hθEq]; field_simp [htNext.ne']
  have hts1 : tNext * θ + 1 = t - mu := by linarith
  have hts1Ne : tNext * θ + 1 ≠ 0 := by linarith
  have hγDiff : tNext * θ * (η - γ) - γ = 0 := by rw [hγEq]; field_simp [hts1Ne]; ring
  have htγ : tNext * γ ≤ t * etaPrev := by
    have hEq : tNext * γ = (1 - 1 / (t - mu)) * tNext * η := by
      rw [hγEq, hts1, hts]; field_simp [htMu.ne']
    linarith
  have hStepShift : ∀ i : ι,
      x - xStar + tNext • (x + θ • (x - xPrev) - (ω / p i) • blockProj i d - x) =
        (u + (tNext * θ) • v) - (ω * tNext / p i) • blockProj i d := by
    intro i
    have h1 : x + θ • (x - xPrev) - (ω / p i) • blockProj i d - x =
        θ • v - (ω / p i) • blockProj i d := by simp only [v]; abel
    rw [h1, smul_sub, smul_smul, smul_smul, show tNext * (ω / p i) = ω * tNext / p i by ring]
    simp only [u]; abel
  have hSumPot :
      ∑ i : ι, p i *
          arcogPotential G ω β tNext η muNext xStar
            (x + θ • (x - xPrev) - (ω / p i) • blockProj i d) x =
        2 * ω * tNext * η * (⟪G x, u⟫_ℝ - ∑ i : ι, β i * ‖G x i‖ ^ 2) +
          (‖u + (tNext * θ) • v‖ ^ 2 - 2 * ω * tNext * ⟪u + (tNext * θ) • v, d⟫_ℝ +
            ∑ i : ι, (ω ^ 2 * tNext ^ 2 / p i) * ‖d i‖ ^ 2) +
          muNext * ‖u‖ ^ 2 := by
    have hExp : ∀ i : ι,
        p i * arcogPotential G ω β tNext η muNext xStar
            (x + θ • (x - xPrev) - (ω / p i) • blockProj i d) x =
          p i * (2 * ω * tNext * η * (⟪G x, u⟫_ℝ - ∑ j : ι, β j * ‖G x j‖ ^ 2)) +
            p i * ‖(u + (tNext * θ) • v) - (ω * tNext / p i) • blockProj i d‖ ^ 2 +
            p i * (muNext * ‖u‖ ^ 2) := by
      intro i; rw [arcogPotential_def, hStepShift i]; simp only [u]; ring
    rw [Finset.sum_congr rfl fun i _ ↦ hExp i, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, hpSum, one_mul, one_mul,
      quad_step_weighted_sum hp hpSum ω tNext (u + (tNext * θ) • v) d]
  have hQdiff :
      ‖xPrev - xStar + t • (x - xPrev)‖ ^ 2 + mu * ‖xPrev - xStar‖ ^ 2 -
          (‖u + (tNext * θ) • v‖ ^ 2 + muNext * ‖u‖ ^ 2) =
        mu * (2 * t - mu - 1) * ‖v‖ ^ 2 - (muNext - mu) * ‖u‖ ^ 2 := by
    have hPrev1 : xPrev - xStar + t • (x - xPrev) = u + (t - 1) • v := by
      rw [sub_smul, one_smul]; simp only [u, v]; abel
    have hPrev2 : xPrev - xStar = u - v := by simp only [u, v]; abel
    rw [hPrev1, hPrev2, norm_add_sq_real u ((t - 1) • v), norm_sub_sq_real u v,
      norm_add_sq_real u ((tNext * θ) • v), inner_smul_right, inner_smul_right, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, hts]
    ring
  have hInnerD :
      2 * ω * tNext * ⟪u + (tNext * θ) • v, d⟫_ℝ =
        2 * ω * tNext * η * ⟪G x, u⟫_ℝ - 2 * ω * tNext * γ * ⟪G xPrev, xPrev - xStar⟫_ℝ +
          2 * ω * tNext ^ 2 * θ * η * ⟪G x - G xPrev, v⟫_ℝ := by
    have hPrev2 : u = (xPrev - xStar) + v := by simp only [u, v]; abel
    have hSplit1 : ⟪u, G xPrev⟫_ℝ = ⟪xPrev - xStar, G xPrev⟫_ℝ + ⟪v, G xPrev⟫_ℝ := by
      rw [hPrev2, inner_add_left]
    have hLHS : ⟪u + (tNext * θ) • v, d⟫_ℝ =
        η * ⟪u, G x⟫_ℝ - γ * ⟪u, G xPrev⟫_ℝ +
          tNext * θ * (η * ⟪v, G x⟫_ℝ - γ * ⟪v, G xPrev⟫_ℝ) := by
      simp only [d, inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right,
        conj_trivial]
      ring
    rw [hLHS, hSplit1, inner_sub_left (G x) (G xPrev) v, real_inner_comm u (G x),
      real_inner_comm (xPrev - xStar) (G xPrev), real_inner_comm v (G x),
      real_inner_comm v (G xPrev)]
    have hZero : 2 * ω * tNext * (tNext * θ * (η - γ) - γ) * ⟪v, G xPrev⟫_ℝ = 0 := by
      rw [hγDiff, mul_zero, zero_mul]
    linarith
  have hCo :
      2 * ω * tNext ^ 2 * θ * η * ∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2 ≤
        2 * ω * tNext ^ 2 * θ * η * ⟪G x - G xPrev, v⟫_ℝ :=
    mul_le_mul_of_nonneg_left ((isWeightedCocoercive_iff.mp hG) x xPrev)
      (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hω.le) (sq_nonneg _)) hθNonneg)
        hη.le)
  have hRPrev :
      0 ≤ 2 * ω * (t * etaPrev - tNext * γ) *
        (⟪G xPrev, xPrev - xStar⟫_ℝ - ∑ i : ι, β i * ‖G xPrev i‖ ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hω.le) (by linarith))
      (inner_sub_sum_beta_nonneg hG hxStar hβ xPrev)
  have hSumQuad :
      2 * ω * tNext * η * (∑ i : ι, β i * ‖G x i‖ ^ 2) -
          2 * ω * tNext * γ * (∑ i : ι, β i * ‖G xPrev i‖ ^ 2) +
          2 * ω * tNext ^ 2 * θ * η * (∑ i : ι, βBar i * ‖G x i - G xPrev i‖ ^ 2) -
          ∑ i : ι, (ω ^ 2 * tNext ^ 2 / p i) * ‖d i‖ ^ 2 =
        ∑ i : ι, (ω * tNext * (2 * β i * p i * (tNext * θ + 1) - ω * tNext * η) / (η * p i)) *
            ‖η • G x i - γ • G xPrev i‖ ^ 2 +
          2 * ω * tNext ^ 2 * θ * η * ∑ i : ι, (βBar i - β i) * ‖G x i - G xPrev i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpi : p i ≠ 0 := (hp i).ne'
    have hdi : d i = η • G x i - γ • G xPrev i := by simp only [d, PiLp.sub_apply, PiLp.smul_apply]
    have hq := block_quad_identity (G x i) (G xPrev i) hη.ne' hts1Ne hγEq
    rw [hdi, show 2 * ω * tNext * η * (β i * ‖G x i‖ ^ 2) -
          2 * ω * tNext * γ * (β i * ‖G xPrev i‖ ^ 2) +
          2 * ω * tNext ^ 2 * θ * η * (βBar i * ‖G x i - G xPrev i‖ ^ 2) =
        2 * ω * tNext * β i *
            (η * ‖G x i‖ ^ 2 - γ * ‖G xPrev i‖ ^ 2 + tNext * θ * η * ‖G x i - G xPrev i‖ ^ 2) +
          2 * ω * tNext ^ 2 * θ * η * ((βBar i - β i) * ‖G x i - G xPrev i‖ ^ 2) by ring, hq]
    field_simp [hη.ne', hpi]
    ring
  rw [hSumPot, arcogPotential_def]
  linarith

end OneStepDet

section OneStepProb

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- **One-iteration conditional expectation estimate for ARCOG**: under `IsBlockSampling`,
weighted cocoercivity, $G x^\star = 0$, $\beta_i \le \bar{\beta}_i$, and the general ARCOG
parameter relations at step $k$, $\mathbb{E}[\hat{\mathcal{P}}_{k+1} \mid \mathcal{F}_k]$
satisfies the one-step Lyapunov descent inequality almost everywhere. -/
theorem arcog_one_iter_estimate {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω : ℝ} {t μSeq θ η γ etaPrev : ℕ → ℝ} {xStar : PiLp 2 E}
    (x₀ : PiLp 2 E) (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i) (hω : 0 < ω) (k : ℕ)
    (hetaPrev : etaPrev (k + 1) = η k) (htNext : 0 < t (k + 1)) (hθNonneg : 0 ≤ θ k)
    (hη : 0 < η k) (htMu : 0 < t k - μSeq k)
    (hCond1 : (1 - 1 / (t k - μSeq k)) * t (k + 1) * η k ≤ t k * etaPrev k)
    (hθEq : θ k = (t k - μSeq k - 1) / t (k + 1))
    (hγEq : γ k = (t (k + 1) * θ k) / (t (k + 1) * θ k + 1) * η k) :
    μ[fun ω' ↦ arcogPotential G ω β (t (k + 1)) (etaPrev (k + 1)) (μSeq (k + 1)) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        arcogPotential G ω β (t k) (etaPrev k) (μSeq k) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) -
        (μSeq k * (2 * t k - μSeq k - 1) *
            ‖arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k‖ ^ 2 -
          (μSeq (k + 1) - μSeq k) *
            ‖arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k - xStar‖ ^ 2 +
          ∑ i : ι,
            (ω * t (k + 1) * (2 * β i * p i * (t (k + 1) * θ k + 1) - ω * t (k + 1) * η k) /
              (η k * p i)) *
              ‖η k • G (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i -
                γ k • G (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 +
          2 * ω * t (k + 1) ^ 2 * θ k * η k *
            ∑ i : ι, (βBar i - β i) *
              ‖G (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i -
                G (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2) := by
  obtain ⟨hPair, hhPair⟩ := exists_hist_arcogPair G p ω θ η γ x₀ iSeq k
  let f : (Fin k → ι) → ι → ℝ := fun v i ↦
    let st := hPair v
    arcogPotential G ω β (t (k + 1)) (η k) (μSeq (k + 1)) xStar
      (st.1 + θ k • (st.1 - st.2) - (ω / p i) • blockProj i (η k • G st.1 - γ k • G st.2)) st.1
  have hFunEq :
      (fun ω' ↦ arcogPotential G ω β (t (k + 1)) (etaPrev (k + 1)) (μSeq (k + 1)) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1))) =
        fun ω' ↦ f (histMap iSeq k ω') (iSeq k ω') := by
    ext ω'
    simp only [f, hetaPrev, arcogSeq_succ, arcogPrev_succ, blockProj_sub, blockProj_smul,
      arcogSeq_def, arcogPrev_def, hhPair ω']
  rw [hFunEq]
  refine (hSamp.condExp_step_eq_sum k f).le.trans (Filter.Eventually.of_forall fun ω' ↦ ?_)
  have hDet := arcogPotential_one_step_det (μSeq (k + 1))
    (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)
    (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)
    hG hxStar hβ hSamp.pos hSamp.sum_eq_one hω htNext hθNonneg hη htMu hCond1 hθEq hγEq
  have hSumEq :
      ∑ i : ι, p i * f (histMap iSeq k ω') i =
        ∑ i : ι, p i * arcogPotential G ω β (t (k + 1)) (η k) (μSeq (k + 1)) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k +
              θ k • (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k -
                arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) -
              (ω / p i) • blockProj i
                (η k • G (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) -
                  γ k • G (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)))
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) := by
    simp only [f, arcogSeq_def, arcogPrev_def, hhPair ω']
  dsimp only
  rw [hSumEq]
  linarith

/-- Corollary of `arcog_one_iter_estimate` stated directly under block-coordinate-wise cocoercivity
`IsBlockCocoercive`. -/
theorem arcog_one_iter_estimate_of_blockCocoercive {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω : ℝ} {t μSeq θ η γ etaPrev : ℕ → ℝ} {xStar : PiLp 2 E}
    (x₀ : PiLp 2 E) (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsBlockCocoercive G βBar)
    (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i) (hω : 0 < ω) (k : ℕ)
    (hetaPrev : etaPrev (k + 1) = η k) (htNext : 0 < t (k + 1)) (hθNonneg : 0 ≤ θ k)
    (hη : 0 < η k) (htMu : 0 < t k - μSeq k)
    (hCond1 : (1 - 1 / (t k - μSeq k)) * t (k + 1) * η k ≤ t k * etaPrev k)
    (hθEq : θ k = (t k - μSeq k - 1) / t (k + 1))
    (hγEq : γ k = (t (k + 1) * θ k) / (t (k + 1) * θ k + 1) * η k) :
    μ[fun ω' ↦ arcogPotential G ω β (t (k + 1)) (etaPrev (k + 1)) (μSeq (k + 1)) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        arcogPotential G ω β (t k) (etaPrev k) (μSeq k) xStar
          (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) -
        (μSeq k * (2 * t k - μSeq k - 1) *
            ‖arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k‖ ^ 2 -
          (μSeq (k + 1) - μSeq k) *
            ‖arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k - xStar‖ ^ 2 +
          ∑ i : ι,
            (ω * t (k + 1) * (2 * β i * p i * (t (k + 1) * θ k + 1) - ω * t (k + 1) * η k) /
              (η k * p i)) *
              ‖η k • G (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i -
                γ k • G (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 +
          2 * ω * t (k + 1) ^ 2 * θ k * η k *
            ∑ i : ι, (βBar i - β i) *
              ‖G (arcogSeq G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i -
                G (arcogPrev G p ω θ η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2) :=
  arcog_one_iter_estimate x₀ hSamp hG.isWeightedCocoercive hxStar hβ hω k hetaPrev htNext hθNonneg
    hη htMu hCond1 hθEq hγEq

end OneStepProb

/-! ### Standard ARCOG Parameter Schedule -/

section Schedule

/-- Standard ARCOG scaling sequence $t_k = (k + 2\nu + 1) / \nu$. -/
noncomputable def arcogT (ν : ℝ) (k : ℕ) : ℝ :=
  ((k : ℝ) + 2 * ν + 1) / ν

/-- Definitional equality for `arcogT`. -/
theorem arcogT_def (ν : ℝ) (k : ℕ) : arcogT ν k = ((k : ℝ) + 2 * ν + 1) / ν :=
  by rfl

/-- Initial value of `arcogT` at $k = 0$. -/
@[simp, grind =]
theorem arcogT_zero (ν : ℝ) : arcogT ν 0 = (2 * ν + 1) / ν := by
  simp [arcogT_def]

/-- Standard ARCOG momentum sequence $\theta_k = (t_k - 2) / t_{k+1}$. -/
noncomputable def arcogTheta (ν : ℝ) (k : ℕ) : ℝ :=
  (arcogT ν k - 2) / arcogT ν (k + 1)

/-- Definitional equality for `arcogTheta`. -/
theorem arcogTheta_def (ν : ℝ) (k : ℕ) : arcogTheta ν k = (arcogT ν k - 2) / arcogT ν (k + 1) :=
  by rfl

/-- Standard ARCOG stepsize sequence $\eta_k = (t_k - 1) / t_{k+1}$. -/
noncomputable def arcogEta (ν : ℝ) (k : ℕ) : ℝ :=
  (arcogT ν k - 1) / arcogT ν (k + 1)

/-- Definitional equality for `arcogEta`. -/
theorem arcogEta_def (ν : ℝ) (k : ℕ) : arcogEta ν k = (arcogT ν k - 1) / arcogT ν (k + 1) :=
  by rfl

/-- Shifted stepsize sequence $\eta_{k-1}$ with $\eta_{-1} = \nu / (2\nu + 1)$ and
$\eta_{(k+1)-1} = \eta_k$. -/
noncomputable def arcogEtaPrev (ν : ℝ) : ℕ → ℝ
  | 0 => ν / (2 * ν + 1)
  | k + 1 => arcogEta ν k

/-- Stepwise definitional equation for `arcogEtaPrev`. -/
theorem arcogEtaPrev_def (ν : ℝ) :
    ∀ k : ℕ, arcogEtaPrev ν k = match k with | 0 => ν / (2 * ν + 1) | m + 1 => arcogEta ν m
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value `arcogEtaPrev ν 0 = ν / (2 * ν + 1)`. -/
@[simp, grind =]
theorem arcogEtaPrev_zero (ν : ℝ) : arcogEtaPrev ν 0 = ν / (2 * ν + 1) :=
  by rfl

/-- Successor value `arcogEtaPrev ν (k + 1) = arcogEta ν k`. -/
@[simp, grind =]
theorem arcogEtaPrev_succ (ν : ℝ) (k : ℕ) : arcogEtaPrev ν (k + 1) = arcogEta ν k :=
  by rfl

/-- Positivity of $t_k$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogT_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogT ν k := by
  rw [arcogT_def]; exact div_pos (by positivity) hν

/-- Positivity of $t_k - 1$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogT_sub_one_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogT ν k - 1 := by
  rw [arcogT_def, show ((k : ℝ) + 2 * ν + 1) / ν - 1 = ((k : ℝ) + ν + 1) / ν by
    field_simp [hν.ne']; ring]
  exact div_pos (by positivity) hν

/-- Positivity of $t_k - 2$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogT_sub_two_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogT ν k - 2 := by
  rw [arcogT_def, show ((k : ℝ) + 2 * ν + 1) / ν - 2 = ((k : ℝ) + 1) / ν by
    field_simp [hν.ne']; ring]
  exact div_pos (by positivity) hν

/-- Closed-form expression $\theta_k = (k + 1) / (k + 2\nu + 2)$ for $\nu > 0$. -/
theorem arcogTheta_eq {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    arcogTheta ν k = ((k : ℝ) + 1) / ((k : ℝ) + 2 * ν + 2) := by
  rw [arcogTheta_def, arcogT_def, arcogT_def]; push_cast
  have hden : (k : ℝ) + 2 * ν + 2 ≠ 0 := by positivity
  field_simp [hν.ne', hden]; ring

/-- Closed-form expression $\eta_k = (k + \nu + 1) / (k + 2\nu + 2)$ for $\nu > 0$. -/
theorem arcogEta_eq {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    arcogEta ν k = ((k : ℝ) + ν + 1) / ((k : ℝ) + 2 * ν + 2) := by
  rw [arcogEta_def, arcogT_def, arcogT_def]; push_cast
  have hden : (k : ℝ) + 2 * ν + 2 ≠ 0 := by positivity
  field_simp [hν.ne', hden]; ring

/-- Closed-form expression $\eta_{k-1} = (k + \nu) / (k + 2\nu + 1)$ for $\nu > 0$. -/
theorem arcogEtaPrev_eq {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    arcogEtaPrev ν k = ((k : ℝ) + ν) / ((k : ℝ) + 2 * ν + 1) := by
  cases k with
  | zero => simp [arcogEtaPrev_zero]
  | succ m => rw [arcogEtaPrev_succ, arcogEta_eq hν m]; push_cast; ring_nf

/-- Positivity of $\theta_k$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogTheta_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogTheta ν k := by
  rw [arcogTheta_eq hν k]; exact div_pos (by positivity) (by positivity)

/-- Nonvanishing of $\theta_k$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogTheta_ne_zero {ν : ℝ} (hν : 0 < ν) (k : ℕ) : arcogTheta ν k ≠ 0 :=
  (arcogTheta_pos hν k).ne'

/-- Positivity of $\eta_k$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogEta_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogEta ν k := by
  rw [arcogEta_eq hν k]; exact div_pos (by positivity) (by positivity)

/-- Positivity of $\eta_{k-1}$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogEtaPrev_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) : 0 < arcogEtaPrev ν k := by
  rw [arcogEtaPrev_eq hν k]; exact div_pos (by positivity) (by positivity)

/-- Lower bound $\eta_k \ge 1/2$ for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcogEta_ge_half {ν : ℝ} (hν : 0 < ν) (k : ℕ) : (1 / 2 : ℝ) ≤ arcogEta ν k := by
  rw [arcogEta_eq hν k, div_le_div_iff₀ zero_lt_two (by positivity)]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

/-- Upper bound $\eta_{-1} \le 1/2$ for all $\nu > 0$. -/
theorem arcogEtaPrev_zero_le_half {ν : ℝ} (hν : 0 < ν) : arcogEtaPrev ν 0 ≤ 1 / 2 := by
  rw [arcogEtaPrev_zero, div_le_div_iff₀ (by positivity) zero_lt_two]; linarith

/-- Initial normalization $t_0 \eta_{-1} = 1$ for all $\nu > 0$. -/
theorem arcogT_mul_etaPrev_zero {ν : ℝ} (hν : 0 < ν) : arcogT ν 0 * arcogEtaPrev ν 0 = 1 := by
  rw [arcogT_zero, arcogEtaPrev_zero]
  have h1 : 2 * ν + 1 ≠ 0 := by positivity
  field_simp [hν.ne', h1]

/-- First parameter condition $(1 - (t_k - 1)^{-1}) t_{k+1} \eta_k \le t_k \eta_{k-1}$ for
$\nu \ge 1$ and $k \in \mathbb{N}$. -/
theorem arcog_param_cond_1 {ν : ℝ} (hν : 1 ≤ ν) (k : ℕ) :
    (1 - 1 / (arcogT ν k - 1)) * arcogT ν (k + 1) * arcogEta ν k ≤
      arcogT ν k * arcogEtaPrev ν k := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have ht1 : arcogT ν k - 1 ≠ 0 := (arcogT_sub_one_pos hνPos k).ne'
  have htNext : arcogT ν (k + 1) ≠ 0 := (arcogT_pos hνPos (k + 1)).ne'
  have hLHS : (1 - 1 / (arcogT ν k - 1)) * arcogT ν (k + 1) * arcogEta ν k = ((k : ℝ) + 1) / ν := by
    rw [arcogEta_def, show (1 - 1 / (arcogT ν k - 1)) * arcogT ν (k + 1) *
        ((arcogT ν k - 1) / arcogT ν (k + 1)) = arcogT ν k - 2 by field_simp [ht1, htNext]; ring,
      arcogT_def]
    field_simp [hνPos.ne']; ring
  have hRHS : arcogT ν k * arcogEtaPrev ν k = ((k : ℝ) + ν) / ν := by
    rw [arcogT_def, arcogEtaPrev_eq hνPos k]
    have hden : (k : ℝ) + 2 * ν + 1 ≠ 0 := by positivity
    field_simp [hνPos.ne', hden]
  rw [hLHS, hRHS]
  exact div_le_div_of_nonneg_right (by linarith) hνPos.le

/-- Second parameter identity showing that the standard schedule satisfies $\gamma_k = \theta_k$. -/
theorem arcog_param_cond_gamma {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (arcogT ν (k + 1) * arcogTheta ν k) / (arcogT ν (k + 1) * arcogTheta ν k + 1) *
        arcogEta ν k = arcogTheta ν k := by
  have htNext : arcogT ν (k + 1) ≠ 0 := (arcogT_pos hν (k + 1)).ne'
  have ht1 : arcogT ν k - 1 ≠ 0 := (arcogT_sub_one_pos hν k).ne'
  rw [arcogTheta_def, arcogEta_def, mul_div_cancel₀ _ htNext,
    show arcogT ν k - 2 + 1 = arcogT ν k - 1 by ring]
  field_simp [ht1, htNext]

/-- Simplification of the block gradient-difference coefficient under the standard ARCOG schedule
for $\nu > 0$. -/
theorem arcog_coeff_simplify {ν : ℝ} (hν : 0 < ν) (k : ℕ) (ω βi pi : ℝ) :
    ω * arcogT ν (k + 1) *
        (2 * βi * pi * (arcogT ν (k + 1) * arcogTheta ν k + 1) -
          ω * arcogT ν (k + 1) * arcogEta ν k) / (arcogEta ν k * pi) =
      ω * (2 * βi * pi - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (pi * ν ^ 2) := by
  by_cases hpi : pi = 0
  · simp [hpi]
  · have htNext : arcogT ν (k + 1) ≠ 0 := (arcogT_pos hν (k + 1)).ne'
    have hηNe : arcogEta ν k ≠ 0 := (arcogEta_pos hν k).ne'
    have hEq1 : arcogT ν (k + 1) * arcogTheta ν k + 1 = arcogT ν (k + 1) * arcogEta ν k := by
      rw [arcogTheta_def, arcogEta_def, mul_div_cancel₀ _ htNext, mul_div_cancel₀ _ htNext]; ring
    rw [hEq1, show ω * arcogT ν (k + 1) *
        (2 * βi * pi * (arcogT ν (k + 1) * arcogEta ν k) -
          ω * arcogT ν (k + 1) * arcogEta ν k) / (arcogEta ν k * pi) =
        ω * (2 * βi * pi - ω) * arcogT ν (k + 1) ^ 2 / pi by field_simp [hηNe, hpi],
      arcogT_def]
    push_cast; field_simp [hν.ne', hpi]; ring

/-- Simplification of the step-norm coefficient $\mu_k (2 t_k - \mu_k - 1)$ for $\mu_k = 1$ and
$\nu > 0$. -/
theorem arcog_mu_coeff {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    1 * (2 * arcogT ν k - 1 - 1) = 2 * ((k : ℝ) + ν + 1) / ν := by
  rw [arcogT_def]; field_simp [hν.ne']; ring

/-- Positivity of the contraction ratio $\theta_k / \eta_{k-1}$ for $\nu > 0$. -/
theorem arcog_theta_div_etaPrev_pos {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    0 < arcogTheta ν k / arcogEtaPrev ν k :=
  div_pos (arcogTheta_pos hν k) (arcogEtaPrev_pos hν k)

/-- Upper bound $\theta_k / \eta_{k-1} \le (k + 1) / (k + \nu)$ for $\nu > 0$. -/
theorem arcog_theta_div_etaPrev_le {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    arcogTheta ν k / arcogEtaPrev ν k ≤ ((k : ℝ) + 1) / ((k : ℝ) + ν) := by
  rw [arcogTheta_eq hν k, arcogEtaPrev_eq hν k, div_div_div_eq,
    div_le_div_iff₀ (mul_pos (by positivity) (by positivity)) (by positivity)]
  nlinarith

/-- Strict contraction bound $\theta_k / \eta_{k-1} < 1$ for $\nu > 1$ and $k \in \mathbb{N}$. -/
theorem arcog_theta_div_etaPrev_lt_one {ν : ℝ} (hν : 1 < ν) (k : ℕ) :
    arcogTheta ν k / arcogEtaPrev ν k < 1 := by
  refine lt_of_le_of_lt (arcog_theta_div_etaPrev_le (lt_trans zero_lt_one hν) k) ?_
  rw [div_lt_one (by positivity)]; linarith

/-- Convexity coefficient bound used in the residual-summability recursion:
$(1 - \theta_k / \eta_{k-1}) (\theta_k (1 - \eta_{k-1}) / (\eta_{k-1} - \theta_k))^2 \le
4 (\nu - 1) / (k + \nu)$ for all $\nu > 3$ and $k \in \mathbb{N}$. -/
theorem arcog_convex_coeff_bound {ν : ℝ} (hν : 3 < ν) (k : ℕ) :
    (1 - arcogTheta ν k / arcogEtaPrev ν k) *
        (arcogTheta ν k * (1 - arcogEtaPrev ν k) / (arcogEtaPrev ν k - arcogTheta ν k)) ^ 2 ≤
      4 * (ν - 1) / ((k : ℝ) + ν) := by
  have hνPos : 0 < ν := by linarith
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hc : 0 < (k : ℝ) + 2 * ν + 1 := by linarith
  have hd : 0 < (k : ℝ) + 2 * ν + 2 := by linarith
  have hb : 0 < (k : ℝ) + ν := by linarith
  have hdiff : 0 < ν * (k : ℝ) + 2 * ν ^ 2 - 1 := by nlinarith
  have h1 : 1 - arcogTheta ν k / arcogEtaPrev ν k =
      (ν * (k : ℝ) + 2 * ν ^ 2 - 1) / (((k : ℝ) + ν) * ((k : ℝ) + 2 * ν + 2)) := by
    rw [arcogTheta_eq hνPos k, arcogEtaPrev_eq hνPos k]
    field_simp [hb.ne', hc.ne', hd.ne']; ring
  have h2 : arcogTheta ν k * (1 - arcogEtaPrev ν k) / (arcogEtaPrev ν k - arcogTheta ν k) =
      ((ν + 1) * ((k : ℝ) + 1)) / (ν * (k : ℝ) + 2 * ν ^ 2 - 1) := by
    rw [arcogTheta_eq hνPos k, arcogEtaPrev_eq hνPos k]
    have hsub :
        ((k : ℝ) + ν) / ((k : ℝ) + 2 * ν + 1) - ((k : ℝ) + 1) / ((k : ℝ) + 2 * ν + 2) =
          (ν * (k : ℝ) + 2 * ν ^ 2 - 1) / (((k : ℝ) + 2 * ν + 1) * ((k : ℝ) + 2 * ν + 2)) := by
      field_simp [hc.ne', hd.ne']; ring
    rw [hsub]; field_simp [hc.ne', hd.ne', hdiff.ne']; ring
  have hLHS :
      (1 - arcogTheta ν k / arcogEtaPrev ν k) *
          (arcogTheta ν k * (1 - arcogEtaPrev ν k) / (arcogEtaPrev ν k - arcogTheta ν k)) ^ 2 =
        ((ν + 1) ^ 2 * ((k : ℝ) + 1) ^ 2) /
          (((k : ℝ) + ν) * ((k : ℝ) + 2 * ν + 2) * (ν * (k : ℝ) + 2 * ν ^ 2 - 1)) := by
    rw [h1, h2]; field_simp [hb.ne', hd.ne', hdiff.ne']
  rw [hLHS, div_le_div_iff₀ (mul_pos (mul_pos hb hd) hdiff) hb]
  set s := ν - 3
  have hs : 0 < s := by linarith
  have hνEq : ν = s + 3 := by linarith
  rw [hνEq]
  have hPoly :
      0 ≤ ((k : ℝ) + (s + 3)) *
        ((3 * s ^ 2 + 12 * s + 8) * (k : ℝ) ^ 2 +
          (16 * s ^ 3 + 134 * s ^ 2 + 356 * s + 296) * (k : ℝ) +
          (s + 4) * (16 * s ^ 3 + 128 * s ^ 2 + 327 * s + 268)) := by positivity
  linarith

/-- Quadratic weight identities for the fourth summable bound under the standard ARCOG schedule
for all $\nu > 0$ and $k \in \mathbb{N}$. -/
theorem arcog_step_e_identities {ν : ℝ} (hν : 0 < ν) (k : ℕ) :
    (((k : ℝ) + 2 * ν + 2) ^ 2 *
        (arcogTheta ν k ^ 2 + 2 * arcogTheta ν k * (arcogEta ν k - arcogTheta ν k)) =
      ((k : ℝ) + 2 * ν + 1) ^ 2 - 2 * ν * ((k : ℝ) + 2 * ν + 1)) ∧
    (((k : ℝ) + 2 * ν + 2) ^ 2 * (arcogTheta ν k * (arcogEta ν k - arcogTheta ν k)) =
      ν * ((k : ℝ) + 1)) ∧
    (((k : ℝ) + 2 * ν + 2) ^ 2 * arcogTheta ν k ^ 2 = ((k : ℝ) + 1) ^ 2) := by
  have hd : (k : ℝ) + 2 * ν + 2 ≠ 0 := by positivity
  rw [arcogTheta_eq hν k, arcogEta_eq hν k]
  exact ⟨by field_simp [hd]; ring, by field_simp [hd]; ring, by field_simp [hd]⟩

end Schedule

/-! ### Explicit Convergence Constants -/

section Constants

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Maximum reciprocal cocoercivity constant $\bar{\Lambda}_0 = \max_i \bar{\beta}_i^{-1}$. -/
noncomputable def arcogLambda0 (βBar : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹)

/-- Definitional equality for `arcogLambda0`. -/
theorem arcogLambda0_def (βBar : ι → ℝ) :
    arcogLambda0 βBar = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (βBar i)⁻¹) := by rfl

/-- Upper bound $(\bar{\beta}_i)^{-1} \le \bar{\Lambda}_0$ for every block $i$. -/
theorem le_arcogLambda0 (βBar : ι → ℝ) (i : ι) : (βBar i)⁻¹ ≤ arcogLambda0 βBar :=
  Finset.le_sup' (fun j ↦ (βBar j)⁻¹) (Finset.mem_univ i)

/-- Positivity of `arcogLambda0` when all cocoercivity weights $\bar{\beta}_i$ are positive. -/
theorem arcogLambda0_pos {βBar : ι → ℝ} (hβBar : ∀ i, 0 < βBar i) : 0 < arcogLambda0 βBar := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact lt_of_lt_of_le (inv_pos.mpr (hβBar i₀)) (le_arcogLambda0 βBar i₀)

/-- Minimum weighted stepsize margin $\underline{\Lambda}_1 = \min_i (2\beta_i p_i - \omega) / p_i$.
-/
noncomputable def arcogLambda1 (p β : ι → ℝ) (ω : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (2 * β i * p i - ω) / p i)

/-- Definitional equality for `arcogLambda1`. -/
theorem arcogLambda1_def (p β : ι → ℝ) (ω : ℝ) :
    arcogLambda1 p β ω =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (2 * β i * p i - ω) / p i) := by rfl

/-- Lower bound $\underline{\Lambda}_1 \le (2\beta_i p_i - \omega) / p_i$ for every block $i$. -/
theorem arcogLambda1_le (p β : ι → ℝ) (ω : ℝ) (i : ι) :
    arcogLambda1 p β ω ≤ (2 * β i * p i - ω) / p i :=
  Finset.inf'_le (fun j ↦ (2 * β j * p j - ω) / p j) (Finset.mem_univ i)

/-- Positivity of `arcogLambda1` when $p_i > 0$ and $\omega < 2\beta_i p_i$ for all blocks $i$. -/
theorem arcogLambda1_pos {p β : ι → ℝ} {ω : ℝ} (hp : ∀ i, 0 < p i)
    (hωβ : ∀ i, ω < 2 * β i * p i) : 0 < arcogLambda1 p β ω := by
  rw [arcogLambda1_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (sub_pos.mpr (hωβ i)) (hp i)

/-- Block-variance constant $\Lambda_2 = \max_i (1 - p_i) / (2\beta_i p_i - \omega) \ge 0$,
handling all $n \ge 1$ including $n = 1$ (where it equals $0$). -/
noncomputable def arcogLambda2 (p β : ι → ℝ) (ω : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 - p i) / (2 * β i * p i - ω))

/-- Definitional equality for `arcogLambda2`. -/
theorem arcogLambda2_def (p β : ι → ℝ) (ω : ℝ) :
    arcogLambda2 p β ω =
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (1 - p i) / (2 * β i * p i - ω)) := by rfl

/-- Upper bound $(1 - p_i) / (2\beta_i p_i - \omega) \le \Lambda_2$ for every block $i$. -/
theorem le_arcogLambda2 (p β : ι → ℝ) (ω : ℝ) (i : ι) :
    (1 - p i) / (2 * β i * p i - ω) ≤ arcogLambda2 p β ω :=
  Finset.le_sup' (fun j ↦ (1 - p j) / (2 * β j * p j - ω)) (Finset.mem_univ i)

/-- Nonnegativity of `arcogLambda2` when $p_i > 0$, $\sum_i p_i = 1$, and $\omega < 2\beta_i p_i$
for all blocks $i$. -/
theorem arcogLambda2_nonneg {p β : ι → ℝ} {ω : ℝ} (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1)
    (hωβ : ∀ i, ω < 2 * β i * p i) : 0 ≤ arcogLambda2 p β ω := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hpiLe : p i₀ ≤ 1 :=
    hpSum ▸ Finset.single_le_sum (fun j _ ↦ (hp j).le) (Finset.mem_univ i₀)
  exact le_trans (div_nonneg (sub_nonneg.mpr hpiLe) (sub_pos.mpr (hωβ i₀)).le)
    (le_arcogLambda2 p β ω i₀)

/-- Minimum stepsize margin $\Lambda_3 = \min_i (2\beta_i p_i - \omega) > 0$. -/
noncomputable def arcogLambda3 (p β : ι → ℝ) (ω : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 2 * β i * p i - ω)

/-- Definitional equality for `arcogLambda3`. -/
theorem arcogLambda3_def (p β : ι → ℝ) (ω : ℝ) :
    arcogLambda3 p β ω = Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 2 * β i * p i - ω) := by rfl

/-- Lower bound $\Lambda_3 \le 2\beta_i p_i - \omega$ for every block $i$. -/
theorem arcogLambda3_le (p β : ι → ℝ) (ω : ℝ) (i : ι) :
    arcogLambda3 p β ω ≤ 2 * β i * p i - ω :=
  Finset.inf'_le (fun j ↦ 2 * β j * p j - ω) (Finset.mem_univ i)

/-- Positivity of `arcogLambda3` when $\omega < 2\beta_i p_i$ for all blocks $i$. -/
theorem arcogLambda3_pos {p β : ι → ℝ} {ω : ℝ} (hωβ : ∀ i, ω < 2 * β i * p i) :
    0 < arcogLambda3 p β ω := by
  rw [arcogLambda3_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ sub_pos.mpr (hωβ i)

/-- Explicit convergence constant $C_0$ incorporating the $\Lambda_2$ block-variance factor. -/
noncomputable def arcogC0 (p βBar β : ι → ℝ) (ω ν : ℝ) : ℝ :=
  2 * (1 + ω * arcogLambda0 βBar) * (2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω) +
    ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4

/-- Definitional equality for `arcogC0`. -/
theorem arcogC0_def (p βBar β : ι → ℝ) (ω ν : ℝ) :
    arcogC0 p βBar β ω ν =
      2 * (1 + ω * arcogLambda0 βBar) * (2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω) +
        ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4 := by rfl

/-- Lower bound $4\nu \le C_0$ for $\nu \ge 2$, $\omega > 0$, positive probabilities summing to $1$,
positive $\bar{\beta}_i$, and $\omega < 2\beta_i p_i$. -/
theorem arcogC0_ge_four_nu {p βBar β : ι → ℝ} {ω ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hβBar : ∀ i, 0 < βBar i)
    (hν : 2 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    4 * ν ≤ arcogC0 p βBar β ω ν := by
  rw [arcogC0_def]
  have hL0 := arcogLambda0_pos hβBar
  have hL2 := arcogLambda2_nonneg hp hpSum hωβ
  have hProd : 0 ≤ ω * ν ^ 2 * arcogLambda2 p β ω := by positivity
  have h1 : 1 ≤ 1 + ω * arcogLambda0 βBar := by nlinarith
  have h2 : 2 * ν ≤ 2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω := by nlinarith
  have h3 : 0 ≤ ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4 := by positivity
  nlinarith

/-- Positivity of `arcogC0` for $\nu > 1$, $\omega > 0$, positive probabilities summing to $1$,
positive $\bar{\beta}_i$, and $\omega < 2\beta_i p_i$. -/
theorem arcogC0_pos {p βBar β : ι → ℝ} {ω ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hβBar : ∀ i, 0 < βBar i)
    (hν : 1 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    0 < arcogC0 p βBar β ω ν := by
  rw [arcogC0_def]
  have hL0 := arcogLambda0_pos hβBar
  have hL2 := arcogLambda2_nonneg hp hpSum hωβ
  have hProd : 0 ≤ ω * ν ^ 2 * arcogLambda2 p β ω := by positivity
  have h1 : 0 < 1 + ω * arcogLambda0 βBar := by nlinarith
  have h2 : 0 < 2 * ν * (ν - 1) + ω * ν ^ 2 * arcogLambda2 p β ω := by nlinarith
  have h3 : 0 ≤ ω ^ 2 * (ν - 1) ^ 2 * arcogLambda0 βBar ^ 2 / 4 := by positivity
  nlinarith

/-- Explicit convergence constant $C_1$ governing $\sum (k + \nu + 1) \mathbb{E}[\|G x^k\|^2]$. -/
noncomputable def arcogC1 (p βBar β : ι → ℝ) (ω ν : ℝ) : ℝ :=
  4 * (2 * arcogC0 p βBar β ω ν + ν * (ν - 3) * (1 + ω * arcogLambda0 βBar)) /
    ((ν - 3) * ω ^ 2)

/-- Definitional equality for `arcogC1`. -/
theorem arcogC1_def (p βBar β : ι → ℝ) (ω ν : ℝ) :
    arcogC1 p βBar β ω ν =
      4 * (2 * arcogC0 p βBar β ω ν + ν * (ν - 3) * (1 + ω * arcogLambda0 βBar)) /
        ((ν - 3) * ω ^ 2) := by rfl

/-- Positivity of `arcogC1` for $\nu > 3$, $\omega > 0$, positive probabilities summing to $1$,
positive $\bar{\beta}_i$, and $\omega < 2\beta_i p_i$. -/
theorem arcogC1_pos {p βBar β : ι → ℝ} {ω ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hβBar : ∀ i, 0 < βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    0 < arcogC1 p βBar β ω ν := by
  rw [arcogC1_def]
  have hL0 := arcogLambda0_pos hβBar
  have hC0 := arcogC0_pos hp hpSum hβBar (by linarith : 1 < ν) hω hωβ
  have h1 : 0 < 1 + ω * arcogLambda0 βBar := by nlinarith
  have h2 : 0 < ν * (ν - 3) * (1 + ω * arcogLambda0 βBar) :=
    mul_pos (mul_pos (by linarith) (by linarith)) h1
  exact div_pos (by linarith) (mul_pos (by linarith) (sq_pos_of_pos hω))

/-- Explicit convergence constant $C_2$ incorporating the $\Lambda_3$ divisor. -/
noncomputable def arcogC2 (p βBar β : ι → ℝ) (ω ν : ℝ) : ℝ :=
  ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω + ω * ν * arcogC1 p βBar β ω ν / 4

/-- Definitional equality for `arcogC2`. -/
theorem arcogC2_def (p βBar β : ι → ℝ) (ω ν : ℝ) :
    arcogC2 p βBar β ω ν =
      ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω +
        ω * ν * arcogC1 p βBar β ω ν / 4 := by rfl

/-- Positivity of `arcogC2` for $\nu > 3$, $\omega > 0$, positive probabilities summing to $1$,
positive $\bar{\beta}_i$, and $\omega < 2\beta_i p_i$. -/
theorem arcogC2_pos {p βBar β : ι → ℝ} {ω ν : ℝ}
    (hp : ∀ i, 0 < p i) (hpSum : ∑ i, p i = 1) (hβBar : ∀ i, 0 < βBar i)
    (hν : 3 < ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    0 < arcogC2 p βBar β ω ν := by
  rw [arcogC2_def]
  have hL0 := arcogLambda0_pos hβBar
  have hL3 := arcogLambda3_pos hωβ
  have hC1 := arcogC1_pos hp hpSum hβBar hν hω hωβ
  have h1 : 0 < ν ^ 2 * (1 + ω * arcogLambda0 βBar) / arcogLambda3 p β ω :=
    div_pos (mul_pos (sq_pos_of_pos (by linarith)) (by nlinarith)) hL3
  have h2 : 0 < ω * ν * arcogC1 p βBar β ω ν / 4 := by
    have : 0 < ω * ν * arcogC1 p βBar β ω ν := mul_pos (mul_pos hω (by linarith)) hC1
    linarith
  linarith

end Constants

/-! ### Initial Potential Bound, Simplified Descent, and First Two Summable Bounds -/

section InitialBound

variable {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Upper bound on the initial ARCOG potential at $x^0 = x^{-1}$:
$\hat{\mathcal{P}}_0 \le 2 (1 + \omega \bar{\Lambda}_0) \|x_0 - x^\star\|^2$. -/
theorem arcogPotential_zero_le {G : PiLp 2 E → PiLp 2 E} {βBar β : ι → ℝ}
    {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hG : IsWeightedCocoercive G βBar) (hxStar : G xStar = 0)
    (hβPos : ∀ i, 0 ≤ β i) (hβBarPos : ∀ i, 0 < βBar i) (hν : 0 < ν) (hω : 0 ≤ ω) :
    arcogPotential G ω β (arcogT ν 0) (arcogEtaPrev ν 0) 1 xStar x₀ x₀ ≤
      2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
  rw [arcogPotential_self, show 2 * ω * arcogT ν 0 * arcogEtaPrev ν 0 = 2 * ω by
    rw [mul_assoc, arcogT_mul_etaPrev_zero hν, mul_one]]
  have hSumNonneg : 0 ≤ ∑ i : ι, β i * ‖G x₀ i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβPos i) (sq_nonneg _)
  have hInner : ⟪G x₀, x₀ - xStar⟫_ℝ ≤ arcogLambda0 βBar * ‖x₀ - xStar‖ ^ 2 := by
    rw [arcogLambda0_def]; exact hG.inner_le_of_zero hβBarPos hxStar x₀
  nlinarith

end InitialBound

section CondExpSchedule

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- Full specialized conditional-expectation descent bound under the standard ARCOG schedule
($\mu_k = 1$, $\gamma_k = \theta_k$), retaining the $(\bar{\beta}_i - \beta_i)$ dissipation term
needed for almost-sure convergence. -/
theorem arcog_condExp_potential_le_full {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i) (hν : 1 ≤ ν) (hω : 0 < ω) (k : ℕ) :
    μ[fun ω' ↦ arcogPotential G ω β (arcogT ν (k + 1)) (arcogEtaPrev ν (k + 1)) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k) -
        (∑ i : ι, (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k •
                G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
              arcogTheta ν k •
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2 +
          (2 * ((k : ℝ) + ν + 1) / ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2 +
          2 * ω * (arcogT ν k - 2) * (arcogT ν k - 1) *
            ∑ i : ι, (βBar i - β i) *
              ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hθEq : arcogTheta ν k = (arcogT ν k - 1 - 1) / arcogT ν (k + 1) := by
    rw [arcogTheta_def]; ring
  have hBase := arcog_one_iter_estimate (t := arcogT ν) (μSeq := fun _ ↦ 1)
    (θ := arcogTheta ν) (η := arcogEta ν) (γ := arcogTheta ν) (etaPrev := arcogEtaPrev ν)
    x₀ hSamp hG hxStar hβ hω k (arcogEtaPrev_succ ν k) (arcogT_pos hνPos (k + 1))
    (arcogTheta_pos hνPos k).le (arcogEta_pos hνPos k) (arcogT_sub_one_pos hνPos k)
    (arcog_param_cond_1 hν k) hθEq (arcog_param_cond_gamma hνPos k).symm
  refine hBase.trans (Filter.Eventually.of_forall fun ω' ↦ le_of_eq ?_)
  have htNextNe : arcogT ν (k + 1) ≠ 0 := (arcogT_pos hνPos (k + 1)).ne'
  have hProd : 2 * ω * arcogT ν (k + 1) ^ 2 * arcogTheta ν k * arcogEta ν k =
      2 * ω * (arcogT ν k - 2) * (arcogT ν k - 1) := by
    rw [arcogTheta_def, arcogEta_def]; field_simp [htNextNe]
  have hCoeff : ∀ i : ι,
      ω * arcogT ν (k + 1) *
          (2 * β i * p i * (arcogT ν (k + 1) * arcogTheta ν k + 1) -
            ω * arcogT ν (k + 1) * arcogEta ν k) / (arcogEta ν k * p i) =
        ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2) := fun i ↦
    arcog_coeff_simplify hνPos k ω (β i) (p i)
  simp only [arcog_mu_coeff hνPos k, sub_self, zero_mul, sub_zero, hCoeff, hProd]
  ring

/-- Simplified conditional-expectation descent bound under the standard ARCOG schedule
($\mu_k = 1$, $\gamma_k = \theta_k$), obtained by dropping the nonnegative $(\bar{\beta}_i -
\beta_i)$ dissipation term. -/
theorem arcog_condExp_potential_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβ : ∀ i, β i ≤ βBar i) (hν : 1 ≤ ν) (hω : 0 < ω) (k : ℕ) :
    μ[fun ω' ↦ arcogPotential G ω β (arcogT ν (k + 1)) (arcogEtaPrev ν (k + 1)) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1))
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦
        arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar
          (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k)
          (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k) -
        (∑ i : ι, (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k •
                G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
              arcogTheta ν k •
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2 +
          (2 * ((k : ℝ) + ν + 1) / ν) *
            ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k -
              arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k‖ ^ 2) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  refine (arcog_condExp_potential_le_full x₀ hSamp hG hxStar hβ hν hω k).trans
    (Filter.Eventually.of_forall fun ω' ↦ ?_)
  have hExtra :
      0 ≤ 2 * ω * (arcogT ν k - 2) * (arcogT ν k - 1) *
        ∑ i : ι, (βBar i - β i) *
          ‖G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i -
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i‖ ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hω.le)
      (arcogT_sub_two_pos hνPos k).le) (arcogT_sub_one_pos hνPos k).le)
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hβ i)) (sq_nonneg _))
  linarith

end CondExpSchedule

section FirstTwoBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {ι : Type*} [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

private lemma arcog_telescope_potential {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (K : ℕ) :
    (ω / ν ^ 2) *
        ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k •
                G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i -
              arcogTheta ν k •
                G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                  (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ +
      (2 / ν) *
        ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
          ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k -
            arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  set x : ℕ → Ω → PiLp 2 E := fun k ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set xP : ℕ → Ω → PiLp 2 E := fun k ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set Phat : ℕ → Ω → ℝ := fun k ω' ↦
    arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar (x k ω') (xP k ω')
  have hIntP : ∀ k, MeasureTheory.Integrable (Phat k) μ := fun k ↦
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ arcogPotential G ω β (arcogT ν k) (arcogEtaPrev ν k) 1 xStar st.1 st.2)
  have hIntDiff : ∀ k i,
      MeasureTheory.Integrable
        (fun ω' ↦ ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ :=
    fun k i ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
  have hIntStep : ∀ k, MeasureTheory.Integrable (fun ω' ↦ ‖x k ω' - xP k ω'‖ ^ 2) μ := fun k ↦
    hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
      (fun st ↦ ‖st.1 - st.2‖ ^ 2)
  have hStep : ∀ k : ℕ,
      (ω / ν ^ 2) * (((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) +
        (2 / ν) * (((k : ℝ) + ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ) ≤
        (∫ ω', Phat k ω' ∂μ) - (∫ ω', Phat (k + 1) ω' ∂μ) := by
    intro k
    have hCE := arcog_condExp_potential_le x₀ hSamp hG hxStar hβ hν hω k
    have hIntSum : MeasureTheory.Integrable
        (fun ω' ↦ ∑ i : ι,
          (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ :=
      MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hIntDiff k i).const_mul _
    have hIntStepMul : MeasureTheory.Integrable
        (fun ω' ↦ (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2) μ :=
      (hIntStep k).const_mul _
    have hIntBoth : MeasureTheory.Integrable
        (fun ω' ↦ (∑ i : ι,
          (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) +
          (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2) μ :=
      hIntSum.add hIntStepMul
    have hIntRHS : MeasureTheory.Integrable
        (fun ω' ↦ Phat k ω' - ((∑ i : ι,
          (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) +
          (2 * ((k : ℝ) + ν + 1) / ν) * ‖x k ω' - xP k ω'‖ ^ 2)) μ :=
      (hIntP k).sub hIntBoth
    have hMono := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp hIntRHS hCE
    rw [MeasureTheory.integral_condExp (ℱ.le k),
      MeasureTheory.integral_sub (hIntP k) hIntBoth,
      MeasureTheory.integral_add hIntSum hIntStepMul,
      MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ (fun i _ ↦ (hIntDiff k i).const_mul _)] at hMono
    have hSumRearr :
        (∑ i : ι, ∫ ω', (ω * (2 * β i * p i - ω) * ((k : ℝ) + 2 * ν + 2) ^ 2 / (p i * ν ^ 2)) *
            ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) =
          (ω / ν ^ 2) * (((k : ℝ) + 2 * ν + 2) ^ 2 *
            ∑ i : ι, ((2 * β i * p i - ω) / p i) *
              ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [MeasureTheory.integral_const_mul]; ring
    rw [hSumRearr] at hMono
    linarith [show (2 * ((k : ℝ) + ν + 1) / ν) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ =
      (2 / ν) * (((k : ℝ) + ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ) by ring]
  have hSumK :
      (ω / ν ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ +
        (2 / ν) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) * ∫ ω', ‖x k ω' - xP k ω'‖ ^ 2 ∂μ ≤
        (∫ ω', Phat 0 ω' ∂μ) - (∫ ω', Phat K ω' ∂μ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum fun k _ ↦ hStep k).trans_eq
      (Finset.sum_range_sub' (fun k ↦ ∫ ω', Phat k ω' ∂μ) K)
  have hPKNonneg : 0 ≤ ∫ ω', Phat K ω' ∂μ :=
    MeasureTheory.integral_nonneg fun ω' ↦
      arcogPotential_nonneg (x K ω') (xP K ω') hG hxStar hβ hω.le
        (arcogT_pos hνPos K).le (arcogEtaPrev_pos hνPos K).le zero_le_one
  have hP0Eq : ∫ ω', Phat 0 ω' ∂μ =
      arcogPotential G ω β (arcogT ν 0) (arcogEtaPrev ν 0) 1 xStar x₀ x₀ := by
    have hConst : Phat 0 = fun _ ↦
        arcogPotential G ω β (arcogT ν 0) (arcogEtaPrev ν 0) 1 xStar x₀ x₀ := by
      ext ω'; simp only [Phat, x, xP, arcogSeq_zero, arcogPrev_zero]
    rw [hConst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hP0Le := arcogPotential_zero_le x₀ hG hxStar (fun i ↦ (hβPos i).le)
    (fun i ↦ (hβPos i).trans_le (hβ i)) hνPos hω.le
  linarith

/-- Finite-horizon bound on the weighted block gradient-difference sum for ARCOG. -/
theorem arcog_sum_weighted_diff_G_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, ((2 * β i * p i - ω) / p i) *
          ∫ ω', ‖arcogEta ν k •
              G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i -
            arcogTheta ν k •
              G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
      (ν ^ 2 / ω) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hTel := arcog_telescope_potential x₀ hSamp hG hxStar hβPos hβ hν hω K
  have hStepNonneg :
      0 ≤ (2 / ν) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ :=
    mul_nonneg (div_nonneg zero_le_two hνPos.le) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
  have h1 : (ω / ν ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
      ∑ i : ι, ((2 * β i * p i - ω) / p i) *
        ∫ ω', ‖arcogEta ν k •
            G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i -
          arcogTheta ν k •
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
      2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by linarith
  have hCancel : (ν ^ 2 / ω) * (ω / ν ^ 2) = 1 := by field_simp [hω.ne', hνPos.ne']
  simpa only [← mul_assoc, hCancel, one_mul] using
    mul_le_mul_of_nonneg_left h1 (div_nonneg (sq_nonneg ν) hω.le)

/-- Finite-horizon bound on the weighted iterate-step sum for ARCOG. -/
theorem arcog_sum_step_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω ≤ 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      ν * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  have hTel := arcog_telescope_potential x₀ hSamp hG hxStar hβPos hβ hν hω K
  have hDiffNonneg :
      0 ≤ (ω / ν ^ 2) * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, ((2 * β i * p i - ω) / p i) *
          ∫ ω', ‖arcogEta ν k •
              G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i -
            arcogTheta ν k •
              G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
                (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ :=
    mul_nonneg (div_nonneg hω.le (sq_nonneg ν)) (Finset.sum_nonneg fun k _ ↦
      mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (sub_nonneg.mpr (hωβ i)) (hSamp.pos i).le)
          (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)))
  have h1 : (2 / ν) * ∑ k ∈ Finset.range K, ((k : ℝ) + ν + 1) *
      ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k -
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by linarith
  have hCancel : (ν / 2) * (2 / ν) = 1 := by field_simp [hνPos.ne']
  have hRHS : (ν / 2) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2) =
      ν * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by ring
  have hMul := mul_le_mul_of_nonneg_left h1 (div_nonneg hνPos.le zero_le_two)
  rw [← mul_assoc, hCancel, one_mul, hRHS] at hMul
  exact hMul

private lemma arcog_sum_diff_G_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖arcogEta ν k •
            G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) -
          arcogTheta ν k •
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      2 * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / (ω * arcogLambda1 p β ω) * ‖x₀ - xStar‖ ^ 2 := by
  set x : ℕ → Ω → PiLp 2 E := fun k ω' ↦
    arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  set xP : ℕ → Ω → PiLp 2 E := fun k ω' ↦
    arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ (fun j ↦ iSeq j ω') k
  have hL1Pos : 0 < arcogLambda1 p β ω := arcogLambda1_pos hSamp.pos hωβ
  have hDecomp : ∀ k : ℕ,
      arcogLambda1 p β ω * (((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∫ ω', ‖arcogEta ν k • G (x k ω') - arcogTheta ν k • G (xP k ω')‖ ^ 2 ∂μ) ≤
        ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∑ i : ι, ((2 * β i * p i - ω) / p i) *
            ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ := by
    intro k
    have hNorm :
        (fun ω' ↦ ‖arcogEta ν k • G (x k ω') - arcogTheta ν k • G (xP k ω')‖ ^ 2) =
          fun ω' ↦ ∑ i : ι, ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 := by
      ext ω'; rw [PiLp.norm_sq_eq_of_L2]; simp only [PiLp.sub_apply, PiLp.smul_apply]
    have hIntBlk : ∀ i : ι,
        MeasureTheory.Integrable
          (fun ω' ↦ ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2) μ :=
      fun i ↦ hSamp.integrable_of_arcogPair G ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀ k
        (fun st ↦ ‖arcogEta ν k • G st.1 i - arcogTheta ν k • G st.2 i‖ ^ 2)
    rw [hNorm, MeasureTheory.integral_finsetSum _ (fun i _ ↦ hIntBlk i),
      show arcogLambda1 p β ω * (((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∑ i : ι, ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ) =
        ((k : ℝ) + 2 * ν + 2) ^ 2 * ∑ i : ι, arcogLambda1 p β ω *
          ∫ ω', ‖arcogEta ν k • G (x k ω') i - arcogTheta ν k • G (xP k ω') i‖ ^ 2 ∂μ by
        rw [← Finset.mul_sum]; ring]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (arcogLambda1_le p β ω i)
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)) (sq_nonneg _)
  have hSum :
      arcogLambda1 p β ω * ∑ k ∈ Finset.range K, ((k : ℝ) + 2 * ν + 2) ^ 2 *
          ∫ ω', ‖arcogEta ν k • G (x k ω') - arcogTheta ν k • G (xP k ω')‖ ^ 2 ∂μ ≤
        (ν ^ 2 / ω) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact (Finset.sum_le_sum fun k _ ↦ hDecomp k).trans
      (arcog_sum_weighted_diff_G_le x₀ hSamp hG hxStar hβPos hβ hν hω K)
  have hDiv := (le_div_iff₀' hL1Pos).mpr hSum
  have hRHS :
      (ν ^ 2 / ω) * (2 * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2) /
          arcogLambda1 p β ω =
        2 * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / (ω * arcogLambda1 p β ω) *
          ‖x₀ - xStar‖ ^ 2 := by
    field_simp [hω.ne', hL1Pos.ne']
  rwa [hRHS] at hDiv

/-- Summability of the weighted optimistic-gradient difference series
$\sum_{k=0}^\infty (k + 2\nu + 2)^2 \mathbb{E}[\|\eta_k G x^k - \theta_k G x^{k-1}\|^2]$. -/
theorem arcog_summable_diff_G {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + 2 * ν + 2) ^ 2 *
      ∫ ω', ‖arcogEta ν k •
          G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k) -
        arcogTheta ν k •
          G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) :=
  summable_of_sum_range_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_diff_G_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- First summable bound of the ARCOG convergence theorem:
$\sum_{k=0}^\infty (k + 2\nu + 2)^2 \mathbb{E}[\|\eta_k G x^k - \theta_k G x^{k-1}\|^2] \le
\frac{2\nu^2(1 + \omega \bar{\Lambda}_0)}{\omega \underline{\Lambda}_1} \|x_0 - x^\star\|^2$. -/
theorem arcog_tsum_diff_G_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω < 2 * β i * p i) :
    ∑' k : ℕ, ((k : ℝ) + 2 * ν + 2) ^ 2 *
        ∫ ω', ‖arcogEta ν k •
            G (arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k) -
          arcogTheta ν k •
            G (arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
              (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
      2 * ν ^ 2 * (1 + ω * arcogLambda0 βBar) / (ω * arcogLambda1 p β ω) * ‖x₀ - xStar‖ ^ 2 :=
  Real.tsum_le_of_sum_range_le
    (fun _ ↦ mul_nonneg (sq_nonneg _) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_diff_G_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Summability of the weighted iterate-step series
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\|x^k - x^{k-1}\|^2]$. -/
theorem arcog_summable_step {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω ≤ 2 * β i * p i) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + ν + 1) *
      ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k -
        arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
          (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ) := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  exact summable_of_sum_range_le
    (fun k ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_step_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

/-- Second summable bound of the ARCOG convergence theorem:
$\sum_{k=0}^\infty (k + \nu + 1) \mathbb{E}[\|x^k - x^{k-1}\|^2] \le
\nu (1 + \omega \bar{\Lambda}_0) \|x_0 - x^\star\|^2$. -/
theorem arcog_tsum_step_le {G : PiLp 2 E → PiLp 2 E} {βBar β p : ι → ℝ}
    {iSeq : ℕ → Ω → ι} {ω ν : ℝ} {xStar : PiLp 2 E} (x₀ : PiLp 2 E)
    (hSamp : IsBlockSampling p iSeq ℱ μ) (hG : IsWeightedCocoercive G βBar)
    (hxStar : G xStar = 0) (hβPos : ∀ i, 0 < β i) (hβ : ∀ i, β i ≤ βBar i)
    (hν : 1 ≤ ν) (hω : 0 < ω) (hωβ : ∀ i, ω ≤ 2 * β i * p i) :
    ∑' k : ℕ, ((k : ℝ) + ν + 1) *
        ∫ ω', ‖arcogSeq G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k -
          arcogPrev G p ω (arcogTheta ν) (arcogEta ν) (arcogTheta ν) x₀
            (fun j ↦ iSeq j ω') k‖ ^ 2 ∂μ ≤
      ν * (1 + ω * arcogLambda0 βBar) * ‖x₀ - xStar‖ ^ 2 := by
  have hνPos : 0 < ν := lt_of_lt_of_le zero_lt_one hν
  exact Real.tsum_le_of_sum_range_le
    (fun k ↦ mul_nonneg (by positivity) (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _))
    (arcog_sum_step_le x₀ hSamp hG hxStar hβPos hβ hν hω hωβ)

end FirstTwoBounds

end Papers.arxiv_2301_03113

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Baiyu Liu, Shasha Xu, "Monotonicity of
   positive solutions for an indefinite logarithmic Laplacian equation", arXiv:2310.10440,
   https://arxiv.org/abs/2310.10440. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10440.Defs
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.MaximumPrinciple
public import PaperLib.Analysis.PDE.LogarithmicLaplacian.Scaling

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strong Maximum Principles and Nonexistence of Monotone Positive Solutions

This module formalizes the strong maximum principles and the Section 3 nonexistence argument for
the indefinite logarithmic Laplacian Dirichlet problem $L_\Delta u(x) = a(x_n) f(u(x))$ on a
Lipschitz coercive epigraph $\Omega_\varphi \subset \mathbb{R}^n$.

Specifically, it establishes:
1. The strong maximum principle for $L_\Delta$ on shifted unit balls $B_1(R e_n)$ in every
   dimension $n \ge 2$ (`unitBall_strong_max_principle`), together with the dimension $n = 1$
   sharpness counterexample (`unitBall_strong_max_principle_counterexample_dim_one`) caused by
   $\rho_1 = -2\gamma < 0$.
2. The two observations of Remark 3.2: the strong maximum principle for $L_\Delta$ on general
   bounded open domains satisfying the kernel-balance inequality
   (`boundedDomain_strong_max_principle`), and the strong maximum principle for the principal-value
   operator $(-\Delta)^L$ on unit balls in every dimension $n \ge 1$
   (`unitBall_pv_strong_max_principle`).
3. The nonexistence theorem (`no_pos_bounded_indefLogLaplacianSol_of_mono`): under conditions (i),
   (iii), and (iv), no positive bounded solution $u \in L_0(\mathbb{R}^n) \cap
   C^{1,1}_{\mathrm{loc}}(\Omega_\varphi) \cap C(\overline{\Omega_\varphi})$ ($n \ge 1$) can be
   monotone nondecreasing in the $x_n$-direction. Testing the equation on moving unit balls
   $B_1(R e_n) \subset \Omega_\varphi$ against a radial quadratic barrier via Green-type
   integration by parts yields a contradiction as $R \to +\infty$.

## Main declarations

- `Papers.arxiv_2310_10440.unitBall_strong_max_principle`: strong maximum principle for $L_\Delta$
  on $B_1(R e_n)$ for $n \ge 2$.
- `Papers.arxiv_2310_10440.unitBall_strong_max_principle_counterexample_dim_one`: sharpness
  counterexample on $B_1(R e_1)$ in dimension $n = 1$.
- `Papers.arxiv_2310_10440.boundedDomain_strong_max_principle`: bounded-domain strong maximum
  principle for $L_\Delta$ under the kernel-balance condition.
- `Papers.arxiv_2310_10440.unitBall_pv_strong_max_principle`: strong maximum principle for
  $(-\Delta)^L$ on $B_1(R e_n)$ for all $n \ge 1$.
- `Papers.arxiv_2310_10440.no_pos_bounded_indefLogLaplacianSol_of_mono`: nonexistence of a
  positive bounded solution monotone nondecreasing along $x_n$.

## Source correspondence

- Source preprint: `arXiv:2310.10440v1` (`ind-ellip-20230822.tex`):
  - Proposition 3.1 (Equations (36)–(39)): `Papers.arxiv_2310_10440.unitBall_strong_max_principle`,
    `Papers.arxiv_2310_10440.unitBall_strong_max_principle_counterexample_dim_one`.
  - Remark 3.2: `Papers.arxiv_2310_10440.boundedDomain_strong_max_principle`,
    `Papers.arxiv_2310_10440.unitBall_pv_strong_max_principle`.
  - Section 3, Theorem 1.2 (Equations (40)–(41)):
    `Papers.arxiv_2310_10440.no_pos_bounded_indefLogLaplacianSol_of_mono`.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_10440

open Filter MeasureTheory Metric Set Topology PaperLib.PDE
open scoped ENNReal NNReal

local notation "ℝ^[" m "]" => EuclideanSpace ℝ (Fin m)

/-! ### Strong maximum principles on unit balls and bounded domains -/

section StrongMaximumPrinciples

variable {n : ℕ}

/-- Strong maximum principle for $L_\Delta$ on the shifted unit ball $B_1(R e_n)$ in every
dimension $n \ge 2$. -/
theorem unitBall_strong_max_principle (hn : 2 ≤ n) (R : ℝ) {u : ℝ^[n] → ℝ}
    (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (ball (R • lastUnitVec (by omega)) 1))
    (hu_cont : ContinuousOn u (closedBall (R • lastUnitVec (by omega)) 1))
    (hsub : ∀ x ∈ ball (R • lastUnitVec (by omega)) 1, 0 ≤ logLaplacian u x)
    (hout : ∀ y ∈ (ball (R • lastUnitVec (by omega)) 1)ᶜ, 0 < u y) :
    ∀ x ∈ ball (R • lastUnitVec (by omega)) 1, 0 < u x :=
  pos_of_logLaplacian_nonneg_ball hn huL huC hu_cont hout hsub

/-- Sharpness counterexample in dimension $n = 1$: since $\rho_1 = -2\gamma < 0$, on every unit
interval $B_1(R e_1)$ there exists $u \in L_0(\mathbb{R}) \cap C^{1,1}_{\mathrm{loc}}(B_1(R e_1))
\cap C(\mathbb{R})$ with $u > 0$ outside $B_1(R e_1)$ and $L_\Delta u > 0$ on $B_1(R e_1)$, yet
$u(R e_1) < 0$. -/
theorem unitBall_strong_max_principle_counterexample_dim_one (R : ℝ) :
    ∃ u : ℝ^[1] → ℝ,
      InLogTailSpace u ∧
      IsC11LocOn u (ball (R • lastUnitVec le_rfl) 1) ∧
      Continuous u ∧
      (∀ y ∈ (ball (R • lastUnitVec le_rfl) 1)ᶜ, 0 < u y) ∧
      (∀ x ∈ ball (R • lastUnitVec le_rfl) 1, 0 < logLaplacian u x) ∧
      u (R • lastUnitVec le_rfl) < 0 :=
  exists_counterexample_unitBall_logLaplacian_one (R • lastUnitVec le_rfl)

/-- Strong maximum principle for $L_\Delta$ on any bounded open domain $\Omega \subset \mathbb{R}^n$
($n \ge 1$) satisfying the pointwise kernel-balance condition
$C_n \bigl(\int_{B_1(x)\setminus\Omega} \|x-y\|^{-n}\,\mathrm{d}y -
\int_{\Omega\setminus B_1(x)} \|x-y\|^{-n}\,\mathrm{d}y\bigr) + \rho_n \ge 0$. -/
theorem boundedDomain_strong_max_principle (hn : 1 ≤ n) {Ω : Set ℝ^[n]}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {u : ℝ^[n] → ℝ}
    (huL : InLogTailSpace u) (huC : IsC11LocOn u Ω)
    (hu_cont : ContinuousOn u (closure Ω))
    (hsub : ∀ x ∈ Ω, 0 ≤ logLaplacian u x)
    (hout : ∀ y ∈ Ωᶜ, 0 < u y)
    (hgeom : ∀ x ∈ Ω, 0 ≤ logLaplacianConst n *
        ((∫ y in ball x 1 \ Ω, 1 / ‖x - y‖ ^ n) -
          (∫ y in Ω \ ball x 1, 1 / ‖x - y‖ ^ n)) +
      logLaplacianShift n) :
    ∀ x ∈ Ω, 0 < u x :=
  pos_of_logLaplacian_nonneg_of_bounded hn hΩ hΩb huL huC hu_cont hout hsub hgeom

/-- Strong maximum principle for the principal-value logarithmic Laplacian $(-\Delta)^L$ on the
shifted unit ball $B_1(R e_n)$ in every dimension $n \ge 1$. -/
theorem unitBall_pv_strong_max_principle (hn : 1 ≤ n) (R : ℝ) {u : ℝ^[n] → ℝ}
    (huL : InLogTailSpace u)
    (huC : IsC11LocOn u (ball (R • lastUnitVec hn) 1))
    (hu_cont : ContinuousOn u (closedBall (R • lastUnitVec hn) 1))
    (hsub : ∀ x ∈ ball (R • lastUnitVec hn) 1, 0 ≤ logLaplacianPV u x)
    (hout : ∀ y ∈ (ball (R • lastUnitVec hn) 1)ᶜ, 0 < u y) :
    ∀ x ∈ ball (R • lastUnitVec hn) 1, 0 < u x :=
  pos_of_logLaplacianPV_nonneg_ball hn huL huC hu_cont hout hsub

end StrongMaximumPrinciples

/-! ### Radial quadratic barrier and nonexistence of monotone positive solutions -/

section Nonexistence

private def quadBump1D (t : ℝ) : ℝ :=
  (max 0 (1 - t)) ^ 2

private def quadBump1DDeriv (t : ℝ) : ℝ :=
  -2 * max 0 (1 - t)

private lemma hasDerivAt_quadBump1D (t : ℝ) :
    HasDerivAt quadBump1D (quadBump1DDeriv t) t := by
  rcases lt_trichotomy t 1 with hlt | rfl | hgt
  · have hev : quadBump1D =ᶠ[𝓝 t] fun s : ℝ ↦ (1 - s) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt] with s hs
      dsimp only [quadBump1D]
      rw [max_eq_right (sub_nonneg.mpr (mem_Iio.mp hs).le)]
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - t) ^ (2 - 1) * (-1)) t :=
      h1.pow 2
    have hderiv_eq : 2 * (1 - t) ^ (2 - 1) * (-1) = quadBump1DDeriv t := by
      dsimp only [quadBump1DDeriv]
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      ring
    rw [hderiv_eq] at h2
    exact h2.congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hquad1 : quadBump1D 1 = 0 := by simp [quadBump1D]
    have hderiv1 : quadBump1DDeriv 1 = 0 := by simp [quadBump1DDeriv]
    have hnorm0 : Tendsto (fun s : ℝ ↦ ‖s‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using (continuous_norm.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    rw [hquad1, hderiv1]
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0 ?_ ?_
    · exact Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := mem_compl_singleton_iff.mp hs
      have hmax_le : max 0 (1 - (1 + s)) ≤ |s| := by
        have h1s : 1 - (1 + s) = -s := by ring
        rw [h1s]
        exact max_le (abs_nonneg s) (neg_le_abs s)
      have hsq_le : (max 0 (1 - (1 + s))) ^ 2 ≤ |s| ^ 2 :=
        pow_le_pow_left₀ (le_max_left _ _) hmax_le 2
      dsimp only [quadBump1D, Function.comp_def]
      rw [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_of_nonneg (sq_nonneg (max 0 (1 - (1 + s))))]
      calc |s|⁻¹ * (max 0 (1 - (1 + s))) ^ 2
        ≤ |s|⁻¹ * |s| ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (inv_nonneg.mpr (abs_nonneg s))
        _ = |s| := by
          have habs_ne : |s| ≠ 0 := abs_ne_zero.mpr hs0
          field_simp [habs_ne]
  · have hev : quadBump1D =ᶠ[𝓝 t] fun _ : ℝ ↦ (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      dsimp only [quadBump1D]
      rw [max_eq_left (sub_nonpos.mpr (mem_Ioi.mp hs).le), zero_pow (by norm_num)]
    have hderiv_eq : (0 : ℝ) = quadBump1DDeriv t := by
      dsimp only [quadBump1DDeriv]
      rw [max_eq_left (sub_nonpos.mpr hgt.le), mul_zero]
    rw [← hderiv_eq]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

private lemma lipschitzWith_quadBump1DDeriv : LipschitzWith 2 quadBump1DDeriv := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro t₁ t₂
  dsimp only [quadBump1DDeriv]
  rw [Real.dist_eq, Real.dist_eq, show -2 * max 0 (1 - t₁) - -2 * max 0 (1 - t₂) =
      (-2) * (max 0 (1 - t₁) - max 0 (1 - t₂)) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
  have hmax : |max 0 (1 - t₁) - max 0 (1 - t₂)| ≤ |(1 - t₁) - (1 - t₂)| := by
    rw [max_comm 0 (1 - t₁), max_comm 0 (1 - t₂)]
    exact abs_max_sub_max_le_abs (1 - t₁) (1 - t₂) 0
  have hsub : |(1 - t₁) - (1 - t₂)| = |t₁ - t₂| := by
    rw [show (1 - t₁) - (1 - t₂) = -(t₁ - t₂) by ring, abs_neg]
  rw [hsub] at hmax
  exact_mod_cast mul_le_mul_of_nonneg_left hmax (by norm_num : (0 : ℝ) ≤ 2)

private def radialQuadBump0 {n : ℕ} (x : ℝ^[n]) : ℝ :=
  quadBump1D (‖x‖ ^ 2)

private def radialQuadBump {n : ℕ} (x₀ x : ℝ^[n]) : ℝ :=
  radialQuadBump0 (x - x₀)

private lemma hasFDerivAt_radialQuadBump0 {n : ℕ} (x : ℝ^[n]) :
    HasFDerivAt radialQuadBump0 ((2 * quadBump1DDeriv (‖x‖ ^ 2)) • innerSL ℝ x) x := by
  have hsq : HasFDerivAt (fun y : ℝ^[n] ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq).congr_fderiv ?_
    ext v
    simp [two_smul]
  have hc := (hasDerivAt_quadBump1D (‖x‖ ^ 2)).comp_hasFDerivAt x hsq
  have hlin : quadBump1DDeriv (‖x‖ ^ 2) • ((2 : ℝ) • innerSL ℝ x) =
      (2 * quadBump1DDeriv (‖x‖ ^ 2)) • innerSL ℝ x := by
    rw [smul_smul, mul_comm]
  rw [hlin] at hc
  exact hc

private lemma isC11LocOn_radialQuadBump0 {n : ℕ} :
    IsC11LocOn (radialQuadBump0 (n := n)) Set.univ := by
  rw [isC11LocOn_iff]
  refine ⟨fun x _ ↦ (hasFDerivAt_radialQuadBump0 x).differentiableAt.differentiableWithinAt,
    fun x₀ _ ↦ ?_⟩
  let R : ℝ := ‖x₀‖ + 1
  have hR_nonneg : 0 ≤ R := by positivity
  let K : ℝ≥0 := ⟨8 * R ^ 2 + 4 * (1 + R ^ 2), by positivity⟩
  refine ⟨K, ball x₀ 1, nhdsWithin_le_nhds (ball_mem_nhds x₀ one_pos), fun x hx y hy ↦ ?_⟩
  have hx_norm : ‖x‖ ≤ R := by
    have hdx : ‖x - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hx
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by linarith
      _ = R := add_comm _ _
  have hy_norm : ‖y‖ ≤ R := by
    have hdy : ‖y - x₀‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hy
    calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖x₀‖ := by linarith
      _ = R := add_comm _ _
  rw [(hasFDerivAt_radialQuadBump0 x).fderiv, (hasFDerivAt_radialQuadBump0 y).fderiv,
    edist_dist, dist_eq_norm]
  have hsplit :
      (2 * quadBump1DDeriv (‖x‖ ^ 2)) • innerSL ℝ x -
        (2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ y =
      (2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ x +
        (2 * quadBump1DDeriv (‖y‖ ^ 2)) • (innerSL ℝ x - innerSL ℝ y) := by
    rw [sub_smul, smul_sub]
    abel
  have hdiff_deriv :
      |2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)| ≤
        8 * R * ‖x - y‖ := by
    have hlip := lipschitzWith_quadBump1DDeriv.norm_sub_le (‖x‖ ^ 2) (‖y‖ ^ 2)
    rw [Real.norm_eq_abs] at hlip
    have hsq_diff : |‖x‖ ^ 2 - ‖y‖ ^ 2| ≤ 2 * R * ‖x - y‖ := by
      have hfac : ‖x‖ ^ 2 - ‖y‖ ^ 2 = (‖x‖ + ‖y‖) * (‖x‖ - ‖y‖) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖x‖ + ‖y‖)]
      calc (‖x‖ + ‖y‖) * |‖x‖ - ‖y‖|
        _ ≤ (2 * R) * ‖x - y‖ :=
          mul_le_mul (by linarith) (abs_norm_sub_norm_le x y) (abs_nonneg _) (by positivity)
    calc
      |2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)|
      _ = 2 * |quadBump1DDeriv (‖x‖ ^ 2) - quadBump1DDeriv (‖y‖ ^ 2)| := by
        rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * (2 * |‖x‖ ^ 2 - ‖y‖ ^ 2|) := by
        gcongr
        exact_mod_cast hlip
      _ ≤ 2 * (2 * (2 * R * ‖x - y‖)) := by gcongr
      _ = 8 * R * ‖x - y‖ := by ring
  have hbound_deriv : |2 * quadBump1DDeriv (‖y‖ ^ 2)| ≤ 4 * (1 + R ^ 2) := by
    dsimp only [quadBump1DDeriv]
    rw [show 2 * (-2 * max 0 (1 - ‖y‖ ^ 2)) = (-4) * max 0 (1 - ‖y‖ ^ 2) by ring,
      abs_mul, show |(-4 : ℝ)| = 4 by norm_num, abs_of_nonneg (le_max_left _ _)]
    have hmax_le : max 0 (1 - ‖y‖ ^ 2) ≤ 1 + R ^ 2 :=
      max_le (by positivity) (by nlinarith [sq_nonneg ‖y‖])
    linarith
  have hinner_sub : innerSL ℝ x - innerSL ℝ y = innerSL ℝ (x - y) :=
    (map_sub (innerSL ℝ) x y).symm
  have hnorm_le :
      ‖(2 * quadBump1DDeriv (‖x‖ ^ 2)) • innerSL ℝ x -
        (2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ y‖ ≤ (K : ℝ) * ‖x - y‖ := by
    rw [hsplit]
    calc
      ‖(2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ x +
          (2 * quadBump1DDeriv (‖y‖ ^ 2)) • (innerSL ℝ x - innerSL ℝ y)‖
      _ ≤ ‖(2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ x‖ +
          ‖(2 * quadBump1DDeriv (‖y‖ ^ 2)) • (innerSL ℝ x - innerSL ℝ y)‖ :=
        norm_add_le _ _
      _ = |2 * quadBump1DDeriv (‖x‖ ^ 2) - 2 * quadBump1DDeriv (‖y‖ ^ 2)| * ‖x‖ +
          |2 * quadBump1DDeriv (‖y‖ ^ 2)| * ‖x - y‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hinner_sub,
          innerSL_apply_norm, innerSL_apply_norm]
      _ ≤ (8 * R * ‖x - y‖) * R + (4 * (1 + R ^ 2)) * ‖x - y‖ :=
        add_le_add
          (mul_le_mul hdiff_deriv hx_norm (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right hbound_deriv (norm_nonneg _))
      _ = (K : ℝ) * ‖x - y‖ := by
        change _ = (8 * R ^ 2 + 4 * (1 + R ^ 2)) * ‖x - y‖
        ring
  calc
    ENNReal.ofReal
      ‖(2 * quadBump1DDeriv (‖x‖ ^ 2)) • innerSL ℝ x -
        (2 * quadBump1DDeriv (‖y‖ ^ 2)) • innerSL ℝ y‖
    _ ≤ ENNReal.ofReal ((K : ℝ) * ‖x - y‖) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = (K : ℝ≥0∞) * edist x y := by
      rw [ENNReal.ofReal_mul K.coe_nonneg, ENNReal.ofReal_coe_nnreal, edist_dist, dist_eq_norm]

private lemma radialQuadBump0_nonneg {n : ℕ} (x : ℝ^[n]) : 0 ≤ radialQuadBump0 x :=
  sq_nonneg _

private lemma radialQuadBump0_le_one {n : ℕ} (x : ℝ^[n]) : radialQuadBump0 x ≤ 1 := by
  dsimp only [radialQuadBump0, quadBump1D]
  have h1 : 0 ≤ max 0 (1 - ‖x‖ ^ 2) := le_max_left _ _
  have h2 : max 0 (1 - ‖x‖ ^ 2) ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖x‖])
  calc (max 0 (1 - ‖x‖ ^ 2)) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ h1 h2 2
    _ = 1 := one_pow 2

private lemma radialQuadBump0_pos_of_mem_ball {n : ℕ} {x : ℝ^[n]} (hx : x ∈ ball (0 : ℝ^[n]) 1) :
    0 < radialQuadBump0 x := by
  have hx_lt : ‖x‖ < 1 := by simpa [mem_ball, dist_zero_right] using hx
  have hsq_lt : ‖x‖ ^ 2 < 1 := by
    have : ‖x‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hx_lt (norm_nonneg x) (by norm_num)
    linarith
  dsimp only [radialQuadBump0, quadBump1D]
  rw [max_eq_right (by linarith)]
  exact sq_pos_of_pos (by linarith)

private lemma radialQuadBump0_eq_zero_of_notMem_ball {n : ℕ} {x : ℝ^[n]}
    (hx : x ∈ (ball (0 : ℝ^[n]) 1)ᶜ) :
    radialQuadBump0 x = 0 := by
  have hx_ge : 1 ≤ ‖x‖ := by simpa [mem_compl_iff, mem_ball, dist_zero_right, not_lt] using hx
  have hsq_ge : 1 ≤ ‖x‖ ^ 2 := one_le_pow₀ hx_ge
  dsimp only [radialQuadBump0, quadBump1D]
  rw [max_eq_left (by linarith), zero_pow (by norm_num)]

private lemma inLogTailSpace_radialQuadBump0 {n : ℕ} :
    InLogTailSpace (radialQuadBump0 (n := n)) := by
  rw [inLogTailSpace_iff]
  have hdom : Integrable ((ball (0 : ℝ^[n]) 1).indicator fun _ : ℝ^[n] ↦ (1 : ℝ)) volume :=
    (integrable_indicator_iff isOpen_ball.measurableSet).mpr
      (integrableOn_const measure_ball_lt_top.ne)
  have hcont : Continuous (radialQuadBump0 (n := n)) :=
    ((continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).pow 2)
  have hmeas : AEStronglyMeasurable (fun y : ℝ^[n] ↦ radialQuadBump0 y / (1 + ‖y‖ ^ n)) volume :=
    (hcont.div (continuous_const.add (continuous_norm.pow n))
      fun y ↦ (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n).ne').aestronglyMeasurable
  refine hdom.mono' hmeas (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ ball (0 : ℝ^[n]) 1
  · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (radialQuadBump0_nonneg y),
      abs_of_pos (by positivity : (0 : ℝ) < 1 + ‖y‖ ^ n)]
    exact (div_le_one (by positivity)).mpr
      ((radialQuadBump0_le_one y).trans (by linarith [pow_nonneg (norm_nonneg y) n]))
  · rw [indicator_of_notMem hy, radialQuadBump0_eq_zero_of_notMem_ball hy, zero_div, norm_zero]

private lemma radialQuadBump_eq_comp_vaddConst {n : ℕ} (x₀ : ℝ^[n]) :
    radialQuadBump x₀ = radialQuadBump0 ∘ AffineIsometryEquiv.vaddConst ℝ (-x₀) := by
  ext y
  simp [radialQuadBump, vadd_eq_add, sub_eq_add_neg]

private lemma isC11LocOn_radialQuadBump {n : ℕ} (x₀ : ℝ^[n]) :
    IsC11LocOn (radialQuadBump x₀) Set.univ := by
  rw [radialQuadBump_eq_comp_vaddConst]
  have h := isC11LocOn_radialQuadBump0.comp_affineIsometry isOpen_univ
    (AffineIsometryEquiv.vaddConst ℝ (-x₀))
  rwa [preimage_univ] at h

private lemma inLogTailSpace_radialQuadBump {n : ℕ} (x₀ : ℝ^[n]) :
    InLogTailSpace (radialQuadBump x₀) := by
  rw [radialQuadBump_eq_comp_vaddConst]
  exact inLogTailSpace_radialQuadBump0.comp_affineIsometry
    (AffineIsometryEquiv.vaddConst ℝ (-x₀))

private lemma radialQuadBump_nonneg {n : ℕ} (x₀ x : ℝ^[n]) :
    0 ≤ radialQuadBump x₀ x :=
  radialQuadBump0_nonneg (x - x₀)

private lemma radialQuadBump_pos_of_mem_ball {n : ℕ} {x₀ x : ℝ^[n]} (hx : x ∈ ball x₀ 1) :
    0 < radialQuadBump x₀ x := by
  have hx0 : x - x₀ ∈ ball (0 : ℝ^[n]) 1 := by simpa [mem_ball, dist_eq_norm] using hx
  exact radialQuadBump0_pos_of_mem_ball hx0

private lemma radialQuadBump_eq_zero_of_notMem_ball {n : ℕ} {x₀ x : ℝ^[n]}
    (hx : x ∈ (ball x₀ 1)ᶜ) :
    radialQuadBump x₀ x = 0 := by
  have hx0 : x - x₀ ∈ (ball (0 : ℝ^[n]) 1)ᶜ := by
    simpa [mem_compl_iff, mem_ball, dist_eq_norm] using hx
  exact radialQuadBump0_eq_zero_of_notMem_ball hx0

private lemma integral_radialQuadBump0_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∫ z in ball (0 : ℝ^[n]) 1, radialQuadBump0 z := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcont : Continuous (radialQuadBump0 (n := n)) :=
    ((continuous_const.max (continuous_const.sub (continuous_norm.pow 2))).pow 2)
  have hint : IntegrableOn (radialQuadBump0 (n := n)) (ball (0 : ℝ^[n]) 1) volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)).mono_set
      ball_subset_closedBall
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun z ↦ radialQuadBump0_nonneg z) hint).mpr ?_
  have hsub : ball (0 : ℝ^[n]) 1 ⊆
      Function.support (radialQuadBump0 (n := n)) ∩ ball (0 : ℝ^[n]) 1 :=
    fun z hz ↦ ⟨(radialQuadBump0_pos_of_mem_ball hz).ne', hz⟩
  exact (measure_ball_pos volume (0 : ℝ^[n]) one_pos).trans_le (measure_mono hsub)

private lemma integral_radialQuadBump_eq {n : ℕ} (x₀ : ℝ^[n]) :
    ∫ x in ball x₀ 1, radialQuadBump x₀ x =
      ∫ z in ball (0 : ℝ^[n]) 1, radialQuadBump0 z := by
  have hpres := measurePreserving_add_right (volume : Measure ℝ^[n]) (-x₀)
  have hemb := (MeasurableEquiv.addRight (-x₀) : ℝ^[n] ≃ᵐ ℝ^[n]).measurableEmbedding
  have hpre : (fun x : ℝ^[n] ↦ x + (-x₀)) ⁻¹' ball (0 : ℝ^[n]) 1 = ball x₀ 1 := by
    ext x
    simp [mem_ball, dist_eq_norm, sub_eq_add_neg]
  have h := hpres.setIntegral_preimage_emb hemb (radialQuadBump0 (n := n)) (ball (0 : ℝ^[n]) 1)
  rw [hpre] at h
  rw [← h]
  refine setIntegral_congr_fun isOpen_ball.measurableSet fun x _ ↦ ?_
  simp [radialQuadBump, sub_eq_add_neg]

private lemma exists_bound_abs_logLaplacian_radialQuadBump {n : ℕ} (hn : 1 ≤ n) :
    ∃ B₀ > 0, ∀ (x₀ x : ℝ^[n]), x ∈ ball x₀ 1 → |logLaplacian (radialQuadBump x₀) x| ≤ B₀ := by
  obtain ⟨M, ε₀, hε0, hM⟩ := exists_bound_abs_logLaplacianPVTrunc_ball isOpen_univ
    (inLogTailSpace_radialQuadBump0 (n := n)) isC11LocOn_radialQuadBump0 one_pos (subset_univ _)
  let B₀ : ℝ := max (M + |logLaplacianShift n| + 1) 1
  refine ⟨B₀, by positivity, fun x₀ x hx ↦ ?_⟩
  have hsub : x - x₀ ∈ ball (0 : ℝ^[n]) 1 := by simpa [mem_ball, dist_eq_norm] using hx
  have hpv_abs : |logLaplacianPV radialQuadBump0 (x - x₀)| ≤ M := by
    refine le_of_tendsto (tendsto_logLaplacianPVTrunc hn isOpen_univ
      inLogTailSpace_radialQuadBump0 isC11LocOn_radialQuadBump0 (mem_univ (x - x₀))).abs ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with ε hε
    exact hM ε hε (x - x₀) hsub
  have hshift_abs : |logLaplacianShift n * radialQuadBump0 (x - x₀)| ≤ |logLaplacianShift n| := by
    rw [abs_mul, abs_of_nonneg (radialQuadBump0_nonneg _)]
    calc |logLaplacianShift n| * radialQuadBump0 (x - x₀)
      _ ≤ |logLaplacianShift n| * 1 :=
        mul_le_mul_of_nonneg_left (radialQuadBump0_le_one _) (abs_nonneg _)
      _ = |logLaplacianShift n| := mul_one _
  have h0_abs : |logLaplacian radialQuadBump0 (x - x₀)| ≤ B₀ := by
    rw [logLaplacian_def]
    have htri := abs_add_le (logLaplacianPV radialQuadBump0 (x - x₀))
      (logLaplacianShift n * radialQuadBump0 (x - x₀))
    have hB0 : M + |logLaplacianShift n| + 1 ≤ B₀ :=
      le_max_left (M + |logLaplacianShift n| + 1) 1
    linarith
  rw [radialQuadBump_eq_comp_vaddConst,
    logLaplacian_comp_affineIsometry radialQuadBump0 (AffineIsometryEquiv.vaddConst ℝ (-x₀)) x]
  have hT_apply : (AffineIsometryEquiv.vaddConst ℝ (-x₀)) x = x - x₀ := by
    simp [vadd_eq_add, sub_eq_add_neg]
  simpa [Function.comp_apply, hT_apply] using h0_abs

private lemma aestronglyMeasurable_logLaplacian_radialQuadBump {n : ℕ} (hn : 1 ≤ n)
    (x₀ : ℝ^[n]) :
    AEStronglyMeasurable (logLaplacian (radialQuadBump x₀))
      ((volume : Measure ℝ^[n]).restrict (ball x₀ 1)) := by
  let ψ : ℝ^[n] → ℝ := radialQuadBump x₀
  have hψL : InLogTailSpace ψ := inLogTailSpace_radialQuadBump x₀
  have hψC : IsC11LocOn ψ Set.univ := isC11LocOn_radialQuadBump x₀
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun y ↦
    ((isC11LocOn_iff.mp hψC).1.continuousOn.continuousAt Filter.univ_mem)
  have htrunc_meas : ∀ ε > 0, AEStronglyMeasurable (logLaplacianPVTrunc ε ψ)
      ((volume : Measure ℝ^[n]).restrict (ball x₀ 1)) := by
    intro ε _
    let μB : Measure ℝ^[n] := (volume : Measure ℝ^[n]).restrict (ball x₀ 1)
    let Kε : ℝ^[n] → ℝ^[n] → ℝ := fun x y ↦ if ε ≤ ‖x - y‖ then (1 : ℝ) / ‖x - y‖ ^ n else 0
    let B1 : ℝ^[n] → ℝ^[n] → ℝ := fun x y ↦ if dist x y < 1 then 1 else 0
    have hKε : Measurable (Function.uncurry Kε) :=
      Measurable.ite
        (measurableSet_le measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
        (measurable_const.div ((continuous_fst.sub continuous_snd).norm.pow n).measurable)
        measurable_const
    have hB1 : Measurable (Function.uncurry B1) :=
      Measurable.ite (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
        measurable_const measurable_const
    have hG : AEStronglyMeasurable
        (fun p : ℝ^[n] × ℝ^[n] ↦ Kε p.1 p.2 * (B1 p.1 p.2 * ψ p.1 - ψ p.2))
        (μB.prod volume) :=
      hKε.aestronglyMeasurable.mul
        (((hB1.aestronglyMeasurable.mul
          (hψ_cont.comp continuous_fst).aestronglyMeasurable)).sub
          (hψ_cont.comp continuous_snd).aestronglyMeasurable)
    refine (hG.integral_prod_right'.const_mul (logLaplacianConst n)).congr
      (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [logLaplacianPVTrunc_def]
    congr 1
    rw [← integral_indicator isOpen_ball.measurableSet.compl]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    have hmem : y ∈ (ball x ε)ᶜ ↔ ε ≤ ‖x - y‖ := by
      simp [mem_compl_iff, mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
    have hball : y ∈ ball x 1 ↔ dist x y < 1 := by rw [mem_ball, dist_comm]
    dsimp only [Kε, B1]
    by_cases hy : y ∈ (ball x ε)ᶜ
    · rw [indicator_of_mem hy]
      by_cases hy1 : y ∈ ball x 1
      · simp [hmem.mp hy, indicator_of_mem hy1, hball.mp hy1]; ring
      · simp [hmem.mp hy, indicator_of_notMem hy1, mt hball.mpr hy1]; ring
    · rw [indicator_of_notMem hy]
      simp [mt hmem.mpr hy]
  have hseq : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    · exact Eventually.of_forall fun k ↦ one_div_pos.mpr (by positivity)
  have hpv_meas : AEStronglyMeasurable (logLaplacianPV ψ)
      ((volume : Measure ℝ^[n]).restrict (ball x₀ 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
      (fun k ↦ htrunc_meas ((1 : ℝ) / ((k : ℝ) + 1)) (one_div_pos.mpr (by positivity))) ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x _
    exact (tendsto_logLaplacianPVTrunc hn isOpen_univ hψL hψC (mem_univ x)).comp hseq
  have heq_lap : logLaplacian (radialQuadBump x₀) =
      fun x ↦ logLaplacianPV ψ x + logLaplacianShift n * ψ x :=
    funext fun x ↦ logLaplacian_def ψ x
  rw [heq_lap]
  refine hpv_meas.add (AEStronglyMeasurable.const_mul ?_ (logLaplacianShift n))
  exact hψ_cont.aestronglyMeasurable.restrict

/-- Nonexistence of a positive bounded solution monotone nondecreasing along $x_n$: under
hypotheses (i), (iii), and (iv), no solution $u$ of $L_\Delta u(x) = a(x_n) f(u(x))$ in
$\Omega_\varphi$ ($n \ge 1$) with $u = 0$ outside $\Omega_\varphi$ can be monotone nondecreasing
in the $x_n$-direction. -/
theorem no_pos_bounded_indefLogLaplacianSol_of_mono {n : ℕ} (hn : 1 ≤ n)
    {φ : ℝ^[n - 1] → ℝ} {a f : ℝ → ℝ} {u : ℝ^[n] → ℝ}
    (hφ : IsLipschitzCoerciveEpigraph φ)
    (ha_mono : HasMonotoneCoeff (epigraphInf φ) a)
    (ha_coerc : HasCoerciveCoeff a)
    (hf : HasPosMonotoneNonlin f)
    (hu : IsIndefLogLaplacianSol hn φ a f u)
    (hmono : ∀ x y : ℝ^[n], x ∈ epigraphSet hn φ → y ∈ epigraphSet hn φ →
      initCoords hn x = initCoords hn y → lastCoord hn x ≤ lastCoord hn y → u x ≤ u y) :
    False := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨B₀, hB₀_pos, hB₀⟩ := exists_bound_abs_logLaplacian_radialQuadBump (n := n) hn
  obtain ⟨R₁, hR₁⟩ := exists_closedBall_subset_epigraphSet hn hφ one_pos
  let R₂ : ℝ := max R₁ (epigraphInf φ + 2)
  have hR₂_sub : closedBall (R₂ • lastUnitVec hn) 1 ⊆ epigraphSet hn φ :=
    hR₁ R₂ (le_max_left _ _)
  have hK₂_comp : IsCompact (closedBall (R₂ • lastUnitVec hn) 1) :=
    isCompact_closedBall _ _
  have hK₂_ne : (closedBall (R₂ • lastUnitVec hn) 1).Nonempty :=
    ⟨R₂ • lastUnitVec hn, mem_closedBall_self zero_le_one⟩
  have hu_cont_K₂ : ContinuousOn u (closedBall (R₂ • lastUnitVec hn) 1) :=
    hu.continuousOn_closure.mono (hR₂_sub.trans subset_closure)
  obtain ⟨xmin, hxmin_mem, hxmin_min⟩ := hK₂_comp.exists_isMinOn hK₂_ne hu_cont_K₂
  let ξ₀ : ℝ := u xmin
  have hξ₀_pos : 0 < ξ₀ := hu.pos_of_mem (hR₂_sub hxmin_mem)
  have hfξ₀_pos : 0 < f ξ₀ := hf.pos_of_pos hξ₀_pos
  obtain ⟨Mu, hMu_nonneg, hMu⟩ := hu.u_le_bound
  let Iψ : ℝ := ∫ z in ball (0 : ℝ^[n]) 1, radialQuadBump0 z
  have hIψ_pos : 0 < Iψ := integral_radialQuadBump0_pos hn
  let C_rhs : ℝ := volume.real (ball (0 : ℝ^[n]) 1) * (B₀ * Mu)
  have hC_rhs_nonneg : 0 ≤ C_rhs := by positivity
  let thresh : ℝ := (C_rhs + 1) / (f ξ₀ * Iψ)
  have hev_a : ∀ᶠ t : ℝ in atTop, thresh < a t :=
    ha_coerc.tendsto.eventually (eventually_gt_atTop thresh)
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_a
  let R : ℝ := max R₂ (T₀ + 1)
  have hR_ge_R₂ : R₂ ≤ R := le_max_left _ _
  have hR_ge_R₁ : R₁ ≤ R := (le_max_left _ _).trans hR_ge_R₂
  have hR_sub : closedBall (R • lastUnitVec hn) 1 ⊆ epigraphSet hn φ := hR₁ R hR_ge_R₁
  have ha_R1 : thresh < a (R - 1) :=
    hT₀ (R - 1) (by linarith [le_max_right R₂ (T₀ + 1)])
  have ha_mul : C_rhs < (a (R - 1) * f ξ₀) * Iψ := by
    have hmul := (div_lt_iff₀ (mul_pos hfξ₀_pos hIψ_pos)).mp ha_R1
    linarith [show a (R - 1) * (f ξ₀ * Iψ) = (a (R - 1) * f ξ₀) * Iψ by ring]
  have ha_R1_pos : 0 < a (R - 1) := by
    have hprod_pos : 0 < (a (R - 1) * f ξ₀) * Iψ := lt_of_le_of_lt hC_rhs_nonneg ha_mul
    have hprod_pos' : 0 < a (R - 1) * (f ξ₀ * Iψ) := by linarith
    exact pos_of_mul_pos_left hprod_pos' (mul_pos hfξ₀_pos hIψ_pos).le
  let x₀ : ℝ^[n] := R • lastUnitVec hn
  let ψ : ℝ^[n] → ℝ := radialQuadBump x₀
  have hu_cont : ContinuousOn u (closedBall x₀ 1) :=
    hu.continuousOn_closure.mono (hR_sub.trans subset_closure)
  have hψ_cont : ContinuousOn ψ (closedBall x₀ 1) :=
    ((isC11LocOn_iff.mp (isC11LocOn_radialQuadBump x₀)).1.continuousOn).mono (subset_univ _)
  have hint_rhs : IntegrableOn (fun x : ℝ^[n] ↦ u x * logLaplacian ψ x) (ball x₀ 1) volume := by
    have hmeas : AEStronglyMeasurable (fun x : ℝ^[n] ↦ u x * logLaplacian ψ x)
        ((volume : Measure ℝ^[n]).restrict (ball x₀ 1)) :=
      ((hu_cont.mono ball_subset_closedBall).aestronglyMeasurable isOpen_ball.measurableSet).mul
        (aestronglyMeasurable_logLaplacian_radialQuadBump hn x₀)
    refine (integrableOn_const measure_ball_lt_top.ne (C := Mu * B₀)).mono' hmeas ?_
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hu.u_nonneg x)]
    exact mul_le_mul (hMu x) (hB₀ x₀ x hx) (abs_nonneg _) hMu_nonneg
  have hLu_eq_on : EqOn (fun x : ℝ^[n] ↦ ψ x * logLaplacian u x)
      (fun x : ℝ^[n] ↦ ψ x * (a (lastCoord hn x) * f (u x))) (closedBall x₀ 1) := by
    intro x hx
    dsimp only
    rw [hu.eq_of_mem (hR_sub hx)]
  have hint_lhs : IntegrableOn (fun x : ℝ^[n] ↦ ψ x * logLaplacian u x) (ball x₀ 1) volume := by
    have hcont_rhs : ContinuousOn (fun x : ℝ^[n] ↦ ψ x * (a (lastCoord hn x) * f (u x)))
        (closedBall x₀ 1) := by
      refine hψ_cont.mul (ContinuousOn.mul ?_ ?_)
      · refine ha_mono.continuousOn.comp (continuous_lastCoord hn).continuousOn ?_
        intro x hx
        exact epigraphInf_lt_lastCoord_of_mem hn hφ (hR_sub hx)
      · refine hf.locallyLipschitzOn.continuousOn.comp hu_cont ?_
        intro x hx
        exact hu.pos_of_mem (hR_sub hx)
    have hint_cl := (hcont_rhs.congr hLu_eq_on).integrableOn_compact
      (μ := volume) (isCompact_closedBall x₀ 1)
    exact hint_cl.mono_set ball_subset_closedBall
  have h_upper_rhs : ∫ x in ball x₀ 1, u x * logLaplacian ψ x ≤ C_rhs := by
    calc
      ∫ x in ball x₀ 1, u x * logLaplacian ψ x
      _ ≤ ∫ _ in ball x₀ 1, B₀ * Mu := by
        refine setIntegral_mono_on hint_rhs (integrableOn_const measure_ball_lt_top.ne)
          isOpen_ball.measurableSet fun x hx ↦ ?_
        calc u x * logLaplacian ψ x
          _ ≤ u x * B₀ := mul_le_mul_of_nonneg_left (abs_le.mp (hB₀ x₀ x hx)).2 (hu.u_nonneg x)
          _ = B₀ * u x := mul_comm _ _
          _ ≤ B₀ * Mu := mul_le_mul_of_nonneg_left (hMu x) hB₀_pos.le
      _ = volume.real (ball x₀ 1) * (B₀ * Mu) := by rw [setIntegral_const, smul_eq_mul]
      _ = C_rhs := by
        simp only [C_rhs, measureReal_def, Measure.addHaar_ball_center volume x₀ 1]
  have h_lower_lhs :
      (a (R - 1) * f ξ₀) * Iψ ≤ ∫ x in ball x₀ 1, ψ x * logLaplacian u x := by
    have hψ_int : IntegrableOn ψ (ball x₀ 1) volume :=
      (hψ_cont.integrableOn_compact (isCompact_closedBall x₀ 1)).mono_set ball_subset_closedBall
    calc
      (a (R - 1) * f ξ₀) * Iψ
      _ = ∫ x in ball x₀ 1, (a (R - 1) * f ξ₀) * ψ x := by
        rw [integral_const_mul, integral_radialQuadBump_eq]
      _ ≤ ∫ x in ball x₀ 1, ψ x * logLaplacian u x := by
        refine setIntegral_mono_on (hψ_int.const_mul _) hint_lhs isOpen_ball.measurableSet
          fun x hx ↦ ?_
        have hx_cl : x ∈ closedBall x₀ 1 := ball_subset_closedBall hx
        have hx_ep : x ∈ epigraphSet hn φ := hR_sub hx_cl
        let y : ℝ^[n] := x - (R - R₂) • lastUnitVec hn
        have hy_cl : y ∈ closedBall (R₂ • lastUnitVec hn) 1 := by
          have hdiff : y - R₂ • lastUnitVec hn = x - x₀ := by
            dsimp only [y, x₀]
            rw [sub_smul]
            abel
          rw [mem_closedBall, dist_eq_norm, hdiff]
          simpa [mem_closedBall, dist_eq_norm] using hx_cl
        have hy_ep : y ∈ epigraphSet hn φ := hR₂_sub hy_cl
        have hinit_eq : initCoords hn y = initCoords hn x := by simp [y]
        have hlast_le : lastCoord hn y ≤ lastCoord hn x := by
          simp only [y, lastCoord_sub, lastCoord_smul, lastCoord_lastUnitVec, mul_one]
          linarith
        have hux_ge : ξ₀ ≤ u x :=
          (hxmin_min hy_cl).trans (hmono y x hy_ep hx_ep hinit_eq hlast_le)
        have hfu_ge : f ξ₀ ≤ f (u x) :=
          hf.monotoneOn hξ₀_pos (hu.pos_of_mem hx_ep) hux_ge
        have hlast_ge_R1 : R - 1 ≤ lastCoord hn x := by
          have habs : |lastCoord hn x - R| ≤ 1 := by
            calc |lastCoord hn x - R|
              = |lastCoord hn (x - x₀)| := by simp [x₀]
              _ ≤ ‖x - x₀‖ := abs_lastCoord_le hn _
              _ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hx_cl
          linarith [(abs_le.mp habs).1]
        have hR1_gt_inf : epigraphInf φ < R - 1 := by
          have h2 : epigraphInf φ + 2 ≤ R₂ := le_max_right _ _
          linarith
        have ha_ge : a (R - 1) ≤ a (lastCoord hn x) :=
          ha_mono.monotoneOn hR1_gt_inf (hR1_gt_inf.trans_le hlast_ge_R1) hlast_ge_R1
        have hLu_ge : a (R - 1) * f ξ₀ ≤ logLaplacian u x := by
          rw [hu.eq_of_mem hx_ep]
          exact mul_le_mul ha_ge hfu_ge hfξ₀_pos.le (ha_R1_pos.trans_le ha_ge).le
        calc (a (R - 1) * f ξ₀) * ψ x
          = ψ x * (a (R - 1) * f ξ₀) := mul_comm _ _
          _ ≤ ψ x * logLaplacian u x :=
            mul_le_mul_of_nonneg_left hLu_ge (radialQuadBump_nonneg x₀ x)
  have hle_int := integral_mul_logLaplacian_ball_le hn (hφ.isOpen_epigraphSet hn)
    hu.inLogTailSpace hu.isC11LocOn one_pos hR_sub (isC11LocOn_radialQuadBump x₀)
    (fun y hy ↦ radialQuadBump_eq_zero_of_notMem_ball hy) hu.u_nonneg
    (fun x ↦ radialQuadBump_nonneg x₀ x)
  linarith

end Nonexistence

end Papers.arxiv_2310_10440

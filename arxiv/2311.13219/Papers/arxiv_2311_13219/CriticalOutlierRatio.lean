module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gao Huang, Song Li, Hang Xu, "Robust
   Outlier Bound Condition to Phase Retrieval with Adversarial Sparse Outliers",
   arXiv:2311.13219 (v1), https://arxiv.org/abs/2311.13219v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13219.BalanceFunction
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Probability.Distributions.Gaussian.CharFun

/-!
# Minimum Balance Function, Critical Outlier Ratio, and Quantitative Phase-Transition Bounds

Analytical properties of the minimum balance function $\mathcal{H}^*(s)$ and critical outlier
ratio $s^* \in (0, 1)$, repaired Lipschitz regularity on $[\delta, 1]$ alongside the $s_1 = 0$
divergent-slope counterexample, continuity in the correlation parameter $\rho \in [-1, 1]$ and
attainment of the minimum, the quantitative upper bound $s^* < 3 / 20$, and the strict gap
$s^* < s_0 < s_{\rho = 1}$ separating the global minimum root from the $\rho = 1$ root under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_13219.minBalanceFun_zero`, `Papers.arxiv_2311_13219.minBalanceFun_one`,
  `Papers.arxiv_2311_13219.strictAntiOn_minBalanceFun`,
  `Papers.arxiv_2311_13219.continuousOn_minBalanceFun`:
  boundary values, strict monotonicity, and continuity of $\mathcal{H}^*$ on $[0, 1]$.
* `Papers.arxiv_2311_13219.minBalanceFun_sub_le_of_ge`,
  `Papers.arxiv_2311_13219.exists_lipschitz_minBalanceFun_on_Icc`,
  `Papers.arxiv_2311_13219.not_exists_global_lipschitz_minBalanceFun`:
  repaired Lipschitz bound on $[\delta, 1]$ for $\delta > 0$ and refutation of global Lipschitz
  continuity on $[0, 1]$.
* `Papers.arxiv_2311_13219.criticalOutlierRatio`,
  `Papers.arxiv_2311_13219.criticalOutlierRatio_mem_Ioo`,
  `Papers.arxiv_2311_13219.minBalanceFun_eq_zero_iff`,
  `Papers.arxiv_2311_13219.minBalanceFun_sub_criticalOutlierRatio_ge`,
  `Papers.arxiv_2311_13219.exists_linear_lower_bound_minBalanceFun`,
  `Papers.arxiv_2311_13219.balanceFun_criticalOutlierRatio_sub_ge`:
  unique root $s^* \in (0, 1)$ of $\mathcal{H}^*(s) = 0$ and linear margin bounds near $s^*$.
* `Papers.arxiv_2311_13219.continuousOn_absCorrGaussianProdCDF_left`,
  `Papers.arxiv_2311_13219.continuousOn_absCorrGaussianProdQuantile_left`,
  `Papers.arxiv_2311_13219.continuousOn_balanceFun_left`,
  `Papers.arxiv_2311_13219.exists_rho_scaledBalanceFun_eq_minBalanceFun`,
  `Papers.arxiv_2311_13219.exists_rho_balanceFun_criticalOutlierRatio_eq_zero`:
  continuity in $\rho$ and attainment of $\mathcal{H}^*(s)$ on $[0, 1]$.
* `Papers.arxiv_2311_13219.criticalOutlierRatio_lt_three_twentieths`,
  `Papers.arxiv_2311_13219.exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos`:
  sharp upper bound $s^* < 3 / 20$ and strict separation witness $s_0 \in (s^*, 3 / 20)$ with
  $H(1, s_0) > 0$.

## Source correspondence

* Section 3.1 (Proposition 1, `Adversarial_PhaseLift.tex:425`), Section 2 & Section 6.1
  (Theorem 3, `Adversarial_PhaseLift.tex:278` critical threshold comparison), and Appendix A.2 of
  `arXiv:2311.13219v1`.

## Formalization Notes

* Proposition 1(c) states a global Lipschitz bound $\mathcal{H}^*(s_1) - \mathcal{H}^*(s_2) \le
  L_0 (s_2 - s_1)$ on all of $0 \le s_1 \le s_2 \le 1$, which fails at $s_1 = 0$ because
  $F_\rho^{-1}(1 - s) \to \infty$ as $s \to 0^+$; see `not_exists_global_lipschitz_minBalanceFun`
  and the repaired bound `minBalanceFun_sub_le_of_ge` on $[\delta, 1]$.
* Theorem 3 asserts impossibility of adversarial recovery for every $s > s^*$ and every
  $x_0 \in \mathbb{R}^n$ without excluding $n = 1$ or $x_0 = 0$, where only rank-one /
  collinear ($\rho = 1$) directions enter the feasibility cone; since the $\rho = 1$ balance
  root lies strictly above $s^*$, `exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos`
  exhibits $s_0 \in (s^*, 3 / 20)$ where $H(1, s_0) > 0$ while $H(4 / 5, s_0) < 0$.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219

local notation "μBiv" => bivariateStdGaussian
local notation "aPDF" => absCorrGaussianProdPDF
local notation "int_z_aPDF" => integral_mul_absCorrGaussianProdPDF_Ioi
local notation "int_z_aPDF_nn" => integral_mul_absCorrGaussianProdPDF_Ioi_of_nonneg
local notation "aCDF" => absCorrGaussianProdCDF
local notation "aQnt" => absCorrGaussianProdQuantile
local notation "aQnt_nn" => absCorrGaussianProdQuantile_nonneg
local notation "aCDF_qnt" => absCorrGaussianProdCDF_quantile
local notation "bH1" => balanceH1
local notation "bH2" => balanceH2
local notation "bFun" => balanceFun
local notation "sBFun" => scaledBalanceFun
local notation "mBFun" => minBalanceFun
local notation "bdd_sBFun" => bddBelow_image_scaledBalanceFun

/-! ### 1. Analytical Properties of $\mathcal{H}^*(s)$ and Critical Outlier Ratio $s^*$ -/

private lemma p_csInf_sub_ge {f₁ f₂ : ℝ → ℝ} {c : ℝ} (hb₂ : BddBelow (f₂ '' Icc (0 : ℝ) 1))
    (hle : ∀ ρ ∈ Icc (0 : ℝ) 1, f₂ ρ + c ≤ f₁ ρ) :
    c ≤ sInf (f₁ '' Icc (0 : ℝ) 1) - sInf (f₂ '' Icc (0 : ℝ) 1) := by
  rw [le_sub_iff_add_le]
  refine le_csInf (nonempty_Icc.mpr zero_le_one |>.image f₁) ?_
  rintro _ ⟨ρ, hρ, rfl⟩; linarith [csInf_le hb₂ ⟨ρ, hρ, rfl⟩, hle ρ hρ]

private lemma p_csInf_sub_le {f₁ f₂ : ℝ → ℝ} {C : ℝ} (hb₁ : BddBelow (f₁ '' Icc (0 : ℝ) 1))
    (hle : ∀ ρ ∈ Icc (0 : ℝ) 1, f₁ ρ ≤ f₂ ρ + C) :
    sInf (f₁ '' Icc (0 : ℝ) 1) - sInf (f₂ '' Icc (0 : ℝ) 1) ≤ C := by
  rw [sub_le_iff_le_add]
  have h2 : sInf (f₁ '' Icc (0 : ℝ) 1) - C ≤ sInf (f₂ '' Icc (0 : ℝ) 1) := by
    refine le_csInf (nonempty_Icc.mpr zero_le_one |>.image f₂) ?_
    rintro _ ⟨ρ, hρ, rfl⟩; linarith [csInf_le hb₁ ⟨ρ, hρ, rfl⟩, hle ρ hρ]
  linarith

private lemma p_sqrt_bounds {ρ : ℝ} (hρ : ρ ∈ Icc (0 : ℝ) 1) :
    1 ≤ sqrt (2 / (1 + ρ ^ 2)) ∧ sqrt (2 / (1 + ρ ^ 2)) ≤ sqrt 2 := by
  have hsq : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1 hρ.2
  refine ⟨?_, sqrt_le_sqrt (div_le_self zero_le_two (by linarith [sq_nonneg ρ]))⟩
  rw [one_le_sqrt, le_div_iff₀ (by positivity)]; linarith

private lemma p_deriv_mom {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ sqrt (1 - y ^ 2) + y * arcsin y) (arcsin x) x := by
  have h1x : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x :=
    ((hasDerivAt_const x 1).sub ((hasDerivAt_id' x).pow 2)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun y : ℝ ↦ sqrt (1 - y ^ 2)) (-x / sqrt (1 - x ^ 2)) x :=
    (hsub.sqrt h1x.ne').congr_deriv (by ring)
  have hd2 : HasDerivAt (fun y : ℝ ↦ y * arcsin y) (1 * arcsin x + x * (1 / sqrt (1 - x ^ 2))) x :=
    (hasDerivAt_id' x).mul (hasDerivAt_arcsin (by linarith [hx.1]) hx.2.ne)
  exact (hd1.add hd2).congr_deriv (by ring)

private lemma p_mono_scaled_mom :
    MonotoneOn (fun x : ℝ ↦ (sqrt (1 - x ^ 2) + x * arcsin x) / sqrt (1 + x ^ 2)) (Icc 0 1) := by
  have hcont : ContinuousOn
      (fun x : ℝ ↦ (sqrt (1 - x ^ 2) + x * arcsin x) / sqrt (1 + x ^ 2)) (Icc 0 1) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ ↦ (sqrt_pos.mpr (by positivity)).ne'
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt
      (fun y : ℝ ↦ (sqrt (1 - y ^ 2) + y * arcsin y) / sqrt (1 + y ^ 2))
      ((arcsin x * sqrt (1 + x ^ 2) - (sqrt (1 - x ^ 2) + x * arcsin x) *
        (x / sqrt (1 + x ^ 2))) / sqrt (1 + x ^ 2) ^ 2) x := by
    intro x hx; have h2 : 0 < 1 + x ^ 2 := by positivity
    have hadd : HasDerivAt (fun y : ℝ ↦ 1 + y ^ 2) (2 * x) x :=
      ((hasDerivAt_const x 1).add ((hasDerivAt_id' x).pow 2)).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun y : ℝ ↦ sqrt (1 + y ^ 2)) (x / sqrt (1 + x ^ 2)) x :=
      (hadd.sqrt h2.ne').congr_deriv (by ring)
    exact (p_deriv_mom hx).div hd_den (sqrt_pos.mpr h2).ne'
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont ?_ ?_
  · rw [interior_Icc]
    exact fun x hx ↦ (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [(hderiv x hx).deriv]; refine div_nonneg ?_ (sq_nonneg _)
    have h2 : 0 < 1 + x ^ 2 := by positivity
    have hs2 : sqrt (1 + x ^ 2) * sqrt (1 + x ^ 2) = 1 + x ^ 2 := mul_self_sqrt h2.le
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ (sqrt_pos.mpr h2), mul_assoc, hs2]
    have hle1 : x * sqrt (1 - x ^ 2) ≤ x * 1 :=
      mul_le_mul_of_nonneg_left (sqrt_le_one.mpr (by nlinarith [sq_nonneg x])) hx.1.le
    have hle2 : x ≤ arcsin x := by
      have hsin := sin_le (arcsin_nonneg.mpr hx.1.le)
      rwa [sin_arcsin (by linarith [hx.1]) hx.2.le] at hsin
    linarith

private lemma p_cont_of_anti {f : ℝ → ℝ} {C : ℝ} (hC : 0 < C) (hanti : AntitoneOn f (Icc 0 1))
    (hle : ∀ ⦃s₁ s₂⦄, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 → f s₁ - f s₂ ≤ C * sqrt (s₂ - s₁)) :
    ContinuousOn f (Icc 0 1) := by
  rw [Metric.continuousOn_iff]; intro s₁ hs₁ ε hε
  refine ⟨(ε / C) ^ 2, sq_pos_of_pos (div_pos hε hC), fun s₂ hs₂ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hsqrt_lt : sqrt |s₂ - s₁| < ε / C := by
    rw [← sqrt_sq (div_pos hε hC).le]; exact Real.sqrt_lt_sqrt (abs_nonneg _) hdist
  have hdiff : |f s₂ - f s₁| ≤ C * sqrt |s₂ - s₁| := by
    rcases le_total s₁ s₂ with h | h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hanti hs₁ hs₂ h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle hs₁.1 h hs₂.2
    · rw [abs_of_nonneg (sub_nonneg.mpr (hanti hs₂ hs₁ h)), abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact hle hs₂.1 h hs₁.2
  exact hdiff.trans_lt ((mul_lt_mul_of_pos_left hsqrt_lt hC).trans_eq (mul_div_cancel₀ ε hC.ne'))

/-- Boundary value of the minimum balance function at zero outlier fraction:
$\mathcal{H}^*(0) = \frac{2\sqrt{2}}{\pi}$. -/
theorem minBalanceFun_zero : minBalanceFun 0 = 2 * sqrt 2 / π := by
  rw [minBalanceFun_def]
  let g : ℝ → ℝ := fun ρ ↦
    (2 * sqrt 2 / π) * ((sqrt (1 - ρ ^ 2) + ρ * arcsin ρ) / sqrt (1 + ρ ^ 2))
  have hg_eq : ∀ ρ ∈ Icc (0 : ℝ) 1, sBFun ρ 0 = g ρ := by
    intro ρ hρ
    rw [scaledBalanceFun_def, balanceFun_zero, int_z_aPDF_nn hρ, sqrt_div zero_le_two]
    dsimp [g]; ring
  have hg_min : ∀ ρ ∈ Icc (0 : ℝ) 1, 2 * sqrt 2 / π ≤ sBFun ρ 0 := by
    intro ρ hρ; rw [hg_eq ρ hρ]; dsimp [g]
    have hle := p_mono_scaled_mom (left_mem_Icc.mpr zero_le_one) hρ hρ.1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, sqrt_one, arcsin_zero, mul_zero, add_zero, div_one] at hle
    exact le_mul_of_one_le_right (by positivity) hle
  refine le_antisymm ?_ ?_
  · have h0 : sBFun 0 0 = 2 * sqrt 2 / π := by
      rw [hg_eq 0 (left_mem_Icc.mpr zero_le_one)]; simp [g]
    rw [← h0]; exact csInf_le (bdd_sBFun 0) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  · refine le_csInf (nonempty_Icc.mpr zero_le_one |>.image _) ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact hg_min ρ hρ

/-- Boundary value of the minimum balance function at unit outlier fraction:
$\mathcal{H}^*(1) = -1$. -/
theorem minBalanceFun_one : minBalanceFun 1 = -1 := by
  rw [minBalanceFun_def]
  have h1_val : sBFun 1 1 = -1 := by
    rw [scaledBalanceFun_def, balanceFun_one, int_z_aPDF_nn (right_mem_Icc.mpr zero_le_one)]
    simp only [one_pow, sub_self, sqrt_zero, one_mul, zero_add, arcsin_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, div_self two_ne_zero, sqrt_one, one_mul]
    field_simp [pi_pos.ne']
  have hge : ∀ ρ ∈ Icc (0 : ℝ) 1, -1 ≤ sBFun ρ 1 := by
    intro ρ hρ; rw [scaledBalanceFun_def, balanceFun_one, int_z_aPDF_nn hρ]
    let φ : ℝ → ℝ := fun x ↦ (sqrt (1 - x ^ 2) + x * arcsin x) / sqrt (1 + x ^ 2)
    have hle1 : φ ρ ≤ φ 1 := p_mono_scaled_mom hρ (right_mem_Icc.mpr zero_le_one) hρ.2
    have hφ1 : φ 1 = π / (2 * sqrt 2) := by
      dsimp [φ]; rw [one_pow, sub_self, sqrt_zero, zero_add, one_mul, arcsin_one,
        show (1 : ℝ) + 1 = 2 by norm_num, div_div]
    rw [hφ1] at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (by positivity : 0 ≤ 2 * sqrt 2 / π)
    have hrhs : (2 * sqrt 2 / π) * (π / (2 * sqrt 2)) = 1 := by
      have hpi : π ≠ 0 := pi_pos.ne'
      have hs2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'
      field_simp [hpi, hs2]
    have hlhs : (2 * sqrt 2 / π) * φ ρ =
        sqrt (2 / (1 + ρ ^ 2)) * ((2 / π) * (sqrt (1 - ρ ^ 2) + ρ * arcsin ρ)) := by
      dsimp [φ]; rw [sqrt_div zero_le_two]; ring
    linarith
  refine le_antisymm ?_ ?_
  · rw [← h1_val]; exact csInf_le (bdd_sBFun 1) ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
  · refine le_csInf (nonempty_Icc.mpr zero_le_one |>.image _) ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact hge ρ hρ

/-- Quantitative decrease bound $\frac{(1 - s_1)^2}{128}(s_2 - s_1) \le
\mathcal{H}^*(s_1) - \mathcal{H}^*(s_2)$ on $[0, 1]$. -/
theorem minBalanceFun_sub_ge_one_sub_sq_div_128_mul_sub {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    ((1 - s₁) ^ 2 / 128) * (s₂ - s₁) ≤ minBalanceFun s₁ - minBalanceFun s₂ := by
  rw [minBalanceFun_def, minBalanceFun_def]
  refine p_csInf_sub_ge (bdd_sBFun s₂) ?_
  intro ρ hρ
  have h1 := balanceFun_sub_ge_one_sub_sq_div_128_mul_sub ⟨by linarith [hρ.1], hρ.2⟩ hs₁ hs hs₂
  have h2 := (p_sqrt_bounds hρ).1
  have hnn : 0 ≤ bFun ρ s₁ - bFun ρ s₂ :=
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs)).trans h1
  have h3 := le_mul_of_one_le_left hnn h2
  rw [scaledBalanceFun_def, scaledBalanceFun_def]; linarith

/-- Strict decrease of $\mathcal{H}^*$ on $[0, 1]$. -/
theorem strictAntiOn_minBalanceFun : StrictAntiOn minBalanceFun (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt; rw [← sub_pos]
  have h1 : 0 < 1 - s₁ := sub_pos.mpr (hlt.trans_le hs₂.2)
  have h2 : 0 < s₂ - s₁ := sub_pos.mpr hlt
  have hpos : 0 < ((1 - s₁) ^ 2 / 128) * (s₂ - s₁) := by positivity
  exact hpos.trans_le (minBalanceFun_sub_ge_one_sub_sq_div_128_mul_sub hs₁.1 hlt.le hs₂.2)

/-- Antitonicity of $\mathcal{H}^*$ on $[0, 1]$. -/
theorem antitoneOn_minBalanceFun : AntitoneOn minBalanceFun (Icc 0 1) :=
  strictAntiOn_minBalanceFun.antitoneOn

/-- Uniform $1/2$-Hölder upper bound on $\mathcal{H}^*(s_1) - \mathcal{H}^*(s_2)$ across
$[0, 1]$. -/
theorem minBalanceFun_sub_le_mul_sqrt {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    minBalanceFun s₁ - minBalanceFun s₂ ≤ sqrt 2 * (2 + 256 * sqrt 2) * sqrt (s₂ - s₁) := by
  rw [minBalanceFun_def, minBalanceFun_def]
  refine p_csInf_sub_le (bdd_sBFun s₁) ?_
  intro ρ hρ
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have h1 := balanceFun_sub_le_mul_sqrt hρ' hs₁ hs hs₂
  have hnn : 0 ≤ bFun ρ s₁ - bFun ρ s₂ :=
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs)).trans
      (balanceFun_sub_ge_one_sub_sq_div_128_mul_sub hρ' hs₁ hs hs₂)
  have hmul := mul_le_mul (p_sqrt_bounds hρ).2 h1 hnn (sqrt_nonneg 2)
  rw [scaledBalanceFun_def, scaledBalanceFun_def]; linarith

/-- Continuity of $\mathcal{H}^*$ on $[0, 1]$. -/
theorem continuousOn_minBalanceFun : ContinuousOn minBalanceFun (Icc 0 1) :=
  p_cont_of_anti (by positivity) antitoneOn_minBalanceFun fun _ _ ↦ minBalanceFun_sub_le_mul_sqrt

/-- Lipschitz upper bound $\mathcal{H}^*(s_1) - \mathcal{H}^*(s_2) \le
\frac{2\sqrt{2}}{\delta}(s_2 - s_1)$ on $[\delta, 1]$ for every $\delta > 0$. -/
theorem minBalanceFun_sub_le_of_ge {δ s₁ s₂ : ℝ} (hδ : 0 < δ) (hs₁ : δ ≤ s₁) (hs : s₁ ≤ s₂)
    (hs₂ : s₂ ≤ 1) : minBalanceFun s₁ - minBalanceFun s₂ ≤ (2 * sqrt 2 / δ) * (s₂ - s₁) := by
  rw [minBalanceFun_def, minBalanceFun_def]
  refine p_csInf_sub_le (bdd_sBFun s₁) ?_
  intro ρ hρ
  have hρ' : ρ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hs₁_pos : 0 < s₁ := hδ.trans_le hs₁
  have h1 := balanceFun_sub_le_two_mul_quantile_mul_sub hρ' hs₁_pos hs hs₂
  have hq_le : aQnt ρ (1 - s₁) ≤ δ⁻¹ := by
    have hinv := absCorrGaussianProdQuantile_le_inv_one_sub hρ' (p := 1 - s₁)
      ⟨by linarith, by linarith⟩
    rw [sub_sub_cancel] at hinv; exact hinv.trans (inv_anti₀ hδ hs₁)
  have hdiff_le : bFun ρ s₁ - bFun ρ s₂ ≤ (2 / δ) * (s₂ - s₁) := by
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_le zero_le_two)
      (sub_nonneg.mpr hs)
    rw [← div_eq_mul_inv] at hmul; exact h1.trans hmul
  have hnn : 0 ≤ bFun ρ s₁ - bFun ρ s₂ :=
    (mul_nonneg (by positivity) (sub_nonneg.mpr hs)).trans
      (balanceFun_sub_ge_one_sub_sq_div_128_mul_sub hρ' hs₁_pos.le hs hs₂)
  have hmul := mul_le_mul (p_sqrt_bounds hρ).2 hdiff_le hnn (sqrt_nonneg 2)
  rw [scaledBalanceFun_def, scaledBalanceFun_def]
  linarith [show sqrt 2 * ((2 / δ) * (s₂ - s₁)) = (2 * sqrt 2 / δ) * (s₂ - s₁) by ring]

/-- Existential Lipschitz bound on $[\delta, 1]$ for every $\delta > 0$. -/
theorem exists_lipschitz_minBalanceFun_on_Icc {δ : ℝ} (hδ : 0 < δ) :
    ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ s₁ s₂ : ℝ, δ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      minBalanceFun s₁ - minBalanceFun s₂ ≤ L₀ * (s₂ - s₁) :=
  ⟨2 * sqrt 2 / δ, by positivity, fun _ _ hs₁ hs hs₂ ↦ minBalanceFun_sub_le_of_ge hδ hs₁ hs hs₂⟩

/-- Nonexistence of a global Lipschitz constant for $\mathcal{H}^*$ on $[0, 1]$, since the
difference quotient at $s_1 = 0$ diverges as $s_2 \to 0^+$. -/
theorem not_exists_global_lipschitz_minBalanceFun :
    ¬ ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 →
      minBalanceFun s₁ - minBalanceFun s₂ ≤ L₀ * (s₂ - s₁) := by
  rintro ⟨L₀, hL₀, hlip⟩
  have h0_mem : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set M : ℝ := L₀ / (2 * sqrt 2) + 1
  have hM_pos : 0 < M := by positivity
  set s : ℝ := (1 - aCDF 0 M) / 2
  have hFM_lt : aCDF 0 M < 1 := absCorrGaussianProdCDF_lt_one h0_mem M
  have hFM_nn : 0 ≤ aCDF 0 M := absCorrGaussianProdCDF_nonneg 0 M
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_le1 : s ≤ 1 := by dsimp [s]; linarith
  have hp : 1 - s ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have hM_lt_q : M < aQnt 0 (1 - s) := by
    rw [lt_absCorrGaussianProdQuantile_iff h0_mem hp hM_pos.le]; dsimp [s]; linarith
  have hH0_eq : mBFun 0 = sBFun 0 0 := by
    rw [minBalanceFun_zero, scaledBalanceFun_def, balanceFun_zero,
      int_z_aPDF_nn (left_mem_Icc.mpr zero_le_one)]
    simp; ring
  have hHs_le : mBFun s ≤ sBFun 0 s := by
    rw [minBalanceFun_def]; exact csInf_le (bdd_sBFun s) ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
  have hscaled_diff : sBFun 0 0 - sBFun 0 s = sqrt 2 * (bFun 0 0 - bFun 0 s) := by
    rw [scaledBalanceFun_def, scaledBalanceFun_def]; simp [mul_sub]
  have hlow := two_mul_quantile_mul_sub_le_balanceFun_sub h0_mem le_rfl hs_pos.le hs_le1
  rw [sub_zero] at hlow
  have h1a := mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_left hM_lt_q (by positivity : 0 < 2 * sqrt 2)) hs_pos
  have h1b := mul_le_mul_of_nonneg_left hlow (sqrt_nonneg 2)
  have h1 : 2 * sqrt 2 * M * s < mBFun 0 - mBFun s := by linarith
  have h2 : mBFun 0 - mBFun s ≤ L₀ * s := by simpa using hlip 0 s le_rfl hs_pos.le hs_le1
  have h3 : 2 * sqrt 2 * M = L₀ + 2 * sqrt 2 := by
    dsimp [M]; have hs2 : sqrt 2 ≠ 0 := (sqrt_pos.mpr two_pos).ne'; field_simp [hs2]
  have h4 : (L₀ + 2 * sqrt 2) * s < L₀ * s := by rw [← h3]; exact h1.trans_le h2
  have h5 : L₀ + 2 * sqrt 2 < L₀ := lt_of_mul_lt_mul_right h4 hs_pos.le
  linarith [sqrt_pos.mpr two_pos]

private lemma p_exists_root : ∃! s, s ∈ Icc (0 : ℝ) 1 ∧ mBFun s = 0 := by
  have h0_pos : 0 < mBFun 0 := by rw [minBalanceFun_zero]; positivity
  have h1_neg : mBFun 1 < 0 := by rw [minBalanceFun_one]; norm_num
  rcases intermediate_value_Icc' zero_le_one continuousOn_minBalanceFun ⟨h1_neg.le, h0_pos.le⟩ with
    ⟨s₀, hs₀, hfs₀⟩
  refine ⟨s₀, ⟨hs₀, hfs₀⟩, ?_⟩
  rintro s ⟨hs, hfs⟩; by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [strictAntiOn_minBalanceFun hs hs₀ hlt]
  · linarith [strictAntiOn_minBalanceFun hs₀ hs hgt]

/-- The unique critical outlier ratio $s^* \in (0, 1)$ solving $\mathcal{H}^*(s^*) = 0$. -/
def criticalOutlierRatio : ℝ := Classical.choose p_exists_root
local notation "cRatio" => criticalOutlierRatio

/-- Closed-interval membership $s^* \in [0, 1]$. -/
theorem criticalOutlierRatio_mem_Icc : criticalOutlierRatio ∈ Icc (0 : ℝ) 1 :=
  (Classical.choose_spec p_exists_root).1.1
local notation "cRatio_Icc" => criticalOutlierRatio_mem_Icc

@[simp, grind =] theorem minBalanceFun_criticalOutlierRatio :
    minBalanceFun criticalOutlierRatio = 0 :=
  (Classical.choose_spec p_exists_root).1.2

/-- Defining specification of $s^*$: $s^* \in [0, 1]$ and $\mathcal{H}^*(s^*) = 0$. -/
theorem criticalOutlierRatio_spec :
    criticalOutlierRatio ∈ Icc (0 : ℝ) 1 ∧ minBalanceFun criticalOutlierRatio = 0 :=
  ⟨criticalOutlierRatio_mem_Icc, minBalanceFun_criticalOutlierRatio⟩

/-- Strict interior membership $s^* \in (0, 1)$. -/
theorem criticalOutlierRatio_mem_Ioo : criticalOutlierRatio ∈ Ioo (0 : ℝ) 1 := by
  have hmem := cRatio_Icc
  have h0 : cRatio ≠ 0 := by
    intro h; have hval := minBalanceFun_criticalOutlierRatio
    rw [h, minBalanceFun_zero] at hval; linarith [show 0 < 2 * sqrt 2 / π by positivity]
  have h1 : cRatio ≠ 1 := by
    intro h; have hval := minBalanceFun_criticalOutlierRatio
    rw [h, minBalanceFun_one] at hval; linarith
  exact ⟨lt_of_le_of_ne hmem.1 (Ne.symm h0), lt_of_le_of_ne hmem.2 h1⟩

/-- Strict upper bound $s^* < 1$. -/
theorem criticalOutlierRatio_lt_one : criticalOutlierRatio < 1 := criticalOutlierRatio_mem_Ioo.2

/-- Uniqueness characterization of $s^*$ as the root of $\mathcal{H}^*$ on $[0, 1]$. -/
theorem minBalanceFun_eq_zero_iff {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    minBalanceFun s = 0 ↔ s = criticalOutlierRatio :=
  ⟨fun h0 ↦ (Classical.choose_spec p_exists_root).2 s ⟨hs, h0⟩,
    fun h ↦ h ▸ minBalanceFun_criticalOutlierRatio⟩

/-- Strict positivity $\mathcal{H}^*(s) > 0$ for $0 \le s < s^*$. -/
theorem minBalanceFun_pos_of_lt_criticalOutlierRatio {s : ℝ} (hs0 : 0 ≤ s)
    (hslt : s < criticalOutlierRatio) : 0 < minBalanceFun s := by
  rw [← minBalanceFun_criticalOutlierRatio]
  exact strictAntiOn_minBalanceFun ⟨hs0, hslt.le.trans cRatio_Icc.2⟩ cRatio_Icc hslt

/-- Strict negativity $\mathcal{H}^*(s) < 0$ for $s^* < s \le 1$. -/
theorem minBalanceFun_neg_of_criticalOutlierRatio_lt {s : ℝ} (hsgt : criticalOutlierRatio < s)
    (hs1 : s ≤ 1) : minBalanceFun s < 0 := by
  rw [← minBalanceFun_criticalOutlierRatio]
  exact strictAntiOn_minBalanceFun cRatio_Icc ⟨cRatio_Icc.1.trans hsgt.le, hs1⟩ hsgt

/-- Quantitative linear lower bound $\mathcal{H}^*(s^* - \gamma) - \mathcal{H}^*(s^*) \ge
\frac{(1 - s^*)^2}{128}\,\gamma$ for $\gamma \in (0, s^*)$. -/
theorem minBalanceFun_sub_criticalOutlierRatio_ge {γ : ℝ}
    (hγ : γ ∈ Ioo (0 : ℝ) criticalOutlierRatio) :
    ((1 - criticalOutlierRatio) ^ 2 / 128) * γ ≤
      minBalanceFun (criticalOutlierRatio - γ) - minBalanceFun criticalOutlierRatio := by
  have hbound := minBalanceFun_sub_ge_one_sub_sq_div_128_mul_sub (s₁ := cRatio - γ) (s₂ := cRatio)
    (by linarith [hγ.2]) (by linarith [hγ.1]) cRatio_Icc.2
  rw [show cRatio - (cRatio - γ) = γ by ring] at hbound
  have hle : (1 - cRatio) ^ 2 / 128 ≤ (1 - (cRatio - γ)) ^ 2 / 128 :=
    div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith [criticalOutlierRatio_lt_one, hγ.1]) (by linarith [hγ.1]))
      (by norm_num)
  exact (mul_le_mul_of_nonneg_right hle hγ.1.le).trans hbound

/-- Existential linear lower bound below the critical outlier ratio $s^*$. -/
theorem exists_linear_lower_bound_minBalanceFun :
    ∃ l₀ : ℝ, 0 < l₀ ∧ ∀ γ ∈ Ioo (0 : ℝ) criticalOutlierRatio,
      l₀ * γ ≤ minBalanceFun (criticalOutlierRatio - γ) - minBalanceFun criticalOutlierRatio :=
  ⟨(1 - cRatio) ^ 2 / 128,
    div_pos (sq_pos_of_pos (sub_pos.mpr criticalOutlierRatio_lt_one)) (by norm_num),
    fun _ hγ ↦ minBalanceFun_sub_criticalOutlierRatio_ge hγ⟩

/-- Quantitative linear decrease bound above $s^*$:
$\frac{(1 - s^*)^2}{128}\,\gamma \le H(\rho, s^*) - H(\rho, s^* + \gamma)$ for $\rho \in [-1, 1]$
and $\gamma \in (0, 1 - s^*]$. -/
theorem balanceFun_criticalOutlierRatio_sub_ge {ρ γ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hγ : γ ∈ Ioc (0 : ℝ) (1 - criticalOutlierRatio)) :
    ((1 - criticalOutlierRatio) ^ 2 / 128) * γ ≤
      balanceFun ρ criticalOutlierRatio - balanceFun ρ (criticalOutlierRatio + γ) := by
  have h := balanceFun_sub_ge_one_sub_sq_div_128_mul_sub hρ (s₁ := cRatio) (s₂ := cRatio + γ)
    cRatio_Icc.1 (by linarith [hγ.1]) (by linarith [hγ.2])
  rwa [add_sub_cancel_left] at h

/-! ### 2. Continuity in $\rho$ and Attainment of the Minimum at $s^*$ -/

private lemma p_cdf_eq_prod_integral {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    aCDF ρ t = ∫ p : ℝ × ℝ, (Iic t).indicator (fun _ ↦ (1 : ℝ))
      |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)| ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have : IsProbabilityMeasure ((μBiv ρ).map absCorrProdRV) :=
    (Measure.isProbabilityMeasure_map_iff measurable_absCorrProdRV.aemeasurable).2 inferInstance
  rw [← cdf_map_absCorrProdRV hρ, cdf_eq_real]
  have h1 : ((μBiv ρ).map absCorrProdRV).real (Iic t) =
      ∫ z, (Iic t).indicator (fun _ ↦ (1 : ℝ)) z ∂((μBiv ρ).map absCorrProdRV) := by
    rw [integral_indicator_const 1 measurableSet_Iic, smul_eq_mul, mul_one]
  have h2 : ∫ z, (Iic t).indicator (fun _ ↦ (1 : ℝ)) z ∂((μBiv ρ).map absCorrProdRV) =
      ∫ q : ℝ × ℝ, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (absCorrProdRV q) ∂(μBiv ρ) :=
    integral_map measurable_absCorrProdRV.aemeasurable
      (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable
  have hT : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)) := by fun_prop
  have h3 : ∫ q : ℝ × ℝ, (Iic t).indicator (fun _ ↦ (1 : ℝ)) (absCorrProdRV q) ∂(μBiv ρ) =
      ∫ p : ℝ × ℝ, (Iic t).indicator (fun _ ↦ (1 : ℝ))
        |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)|
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    rw [bivariateStdGaussian_def]
    exact (integral_map hT.aemeasurable
      (((measurable_const.indicator measurableSet_Iic).comp
        measurable_absCorrProdRV).aestronglyMeasurable)).trans
      (integral_congr_ae (Eventually.of_forall fun p ↦ by simp [absCorrProdRV_apply]))
  exact h1.trans (h2.trans h3)

private lemma p_ae_ne_threshold {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∀ᵐ p : ℝ × ℝ ∂((gaussianReal 0 1).prod (gaussianReal 0 1)),
      |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)| ≠ t := by
  have : NullSingletonClass ((μBiv ρ).map absCorrProdRV) :=
    nullSingletonClass_map_absCorrProdRV hρ
  have hzero : ((μBiv ρ).map absCorrProdRV) {t} = 0 := measure_singleton t
  rw [Measure.map_apply measurable_absCorrProdRV (measurableSet_singleton t),
    bivariateStdGaussian_def, Measure.map_apply (by fun_prop)
      (measurable_absCorrProdRV (measurableSet_singleton t))] at hzero
  rw [ae_iff]
  convert hzero using 2
  ext p; simp [absCorrProdRV_apply]

private lemma p_continuousWithinAt_of_seq {f : ℝ → ℝ} {s : Set ℝ} {ρ₀ : ℝ}
    (hseq : ∀ u : ℕ → ℝ, (∀ n, u n ∈ s) → Tendsto u atTop (𝓝 ρ₀) →
      Tendsto (fun n ↦ f (u n)) atTop (𝓝 (f ρ₀))) :
    ContinuousWithinAt f s ρ₀ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  by_contra hnot; push Not at hnot
  choose u hu_mem hu_dist hu_far using fun n : ℕ ↦
    hnot ((n : ℝ) + 1)⁻¹ (inv_pos.mpr (by positivity))
  have hlim : Tendsto u atTop (𝓝 ρ₀) := Metric.tendsto_atTop.mpr fun δ hδ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt δ⁻¹
    refine ⟨N, fun n hn ↦ (hu_dist n).trans ((inv_lt_comm₀ (by positivity) hδ).mpr ?_)⟩
    exact hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hseq u hu_mem hlim) ε hε
  exact not_lt.mpr (hu_far N) (hN N le_rfl)

/-- For every fixed threshold $t \in \mathbb{R}$, the CDF $\rho \mapsto F_\rho(t)$ is continuous
on $[-1, 1]$. -/
theorem continuousOn_absCorrGaussianProdCDF_left (t : ℝ) :
    ContinuousOn (fun ρ ↦ absCorrGaussianProdCDF ρ t) (Icc (-1 : ℝ) 1) := by
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have : IsProbabilityMeasure μ₀ := inferInstance
  intro ρ₀ hρ₀
  refine p_continuousWithinAt_of_seq fun u hu hlim ↦ ?_
  have heq : (fun n ↦ aCDF (u n) t) = fun n ↦
      ∫ p : ℝ × ℝ, (Iic t).indicator (fun _ ↦ (1 : ℝ))
        |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)| ∂μ₀ :=
    funext fun n ↦ p_cdf_eq_prod_integral (hu n) t
  rw [heq, p_cdf_eq_prod_integral hρ₀ t]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
    (fun n ↦ ((measurable_const.indicator measurableSet_Iic).comp
      (by fun_prop : Measurable fun p : ℝ × ℝ ↦
        |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)|)).aestronglyMeasurable)
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun p ↦ by
      by_cases h : |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)| ∈ Iic t
      · rw [indicator_of_mem h]; simp
      · rw [indicator_of_notMem h]; simp) ?_
  filter_upwards [p_ae_ne_threshold hρ₀ t] with p hp
  have hval_lim : Tendsto (fun n ↦ |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)|) atTop
      (𝓝 |p.1 * (ρ₀ * p.1 + sqrt (1 - ρ₀ ^ 2) * p.2)|) :=
    ((by fun_prop : Continuous fun ρ : ℝ ↦
      |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)|).tendsto ρ₀).comp hlim
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hev := hval_lim.eventually (gt_mem_nhds hlt)
    rw [indicator_of_mem (mem_Iic.mpr hlt.le)]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
      (indicator_of_mem (mem_Iic.mpr hn.le) _).symm)
  · have hev := hval_lim.eventually (lt_mem_nhds hgt)
    rw [indicator_of_notMem (not_le.mpr hgt)]
    exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
      (indicator_of_notMem (not_le.mpr hn) _).symm)

/-- For every fixed probability level $p \in (0, 1)$, the quantile $\rho \mapsto F_\rho^{-1}(p)$
is continuous on $[-1, 1]$. -/
theorem continuousOn_absCorrGaussianProdQuantile_left {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun ρ ↦ absCorrGaussianProdQuantile ρ p) (Icc (-1 : ℝ) 1) := by
  intro ρ₀ hρ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  set q₀ : ℝ := aQnt ρ₀ p
  have hq₀_pos : 0 < q₀ := absCorrGaussianProdQuantile_pos hρ₀ hp
  set η : ℝ := min (ε / 2) (q₀ / 2)
  have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hq₀_pos)
  have hq_lo_nn : 0 ≤ q₀ - η := by linarith [min_le_right (ε / 2) (q₀ / 2)]
  have hlt_lo : aCDF ρ₀ (q₀ - η) < p := by
    rw [← aCDF_qnt hρ₀ ⟨hp.1.le, hp.2⟩]
    exact strictMonoOn_absCorrGaussianProdCDF hρ₀
      (mem_Ici.mpr hq_lo_nn) (mem_Ici.mpr hq₀_pos.le) (by linarith)
  have hgt_hi : p < aCDF ρ₀ (q₀ + η) := by
    rw [← aCDF_qnt hρ₀ ⟨hp.1.le, hp.2⟩]
    exact strictMonoOn_absCorrGaussianProdCDF hρ₀
      (mem_Ici.mpr hq₀_pos.le) (mem_Ici.mpr (by linarith)) (by linarith)
  rcases Metric.continuousWithinAt_iff.mp
    (continuousOn_absCorrGaussianProdCDF_left (q₀ - η) ρ₀ hρ₀) (p - aCDF ρ₀ (q₀ - η))
    (sub_pos.mpr hlt_lo) with ⟨δ₁, hδ₁, h1⟩
  rcases Metric.continuousWithinAt_iff.mp
    (continuousOn_absCorrGaussianProdCDF_left (q₀ + η) ρ₀ hρ₀) (aCDF ρ₀ (q₀ + η) - p)
    (sub_pos.mpr hgt_hi) with ⟨δ₂, hδ₂, h2⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ρ hρ hdist ↦ ?_⟩
  have hd1 := h1 hρ (hdist.trans_le (min_le_left _ _))
  have hd2 := h2 hρ (hdist.trans_le (min_le_right _ _))
  rw [Real.dist_eq] at hd1 hd2 ⊢
  have hlo : aCDF ρ (q₀ - η) < p := by linarith [(abs_lt.mp hd1).2]
  have hhi : p ≤ aCDF ρ (q₀ + η) := by linarith [(abs_lt.mp hd2).1]
  have hq_gt := (lt_absCorrGaussianProdQuantile_iff hρ ⟨hp.1.le, hp.2⟩ hq_lo_nn).mpr hlo
  have hq_le := (absCorrGaussianProdQuantile_le_iff hρ ⟨hp.1.le, hp.2⟩ (by linarith)).mpr hhi
  have hη_lt : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  rw [abs_lt]; constructor <;> linarith

private lemma p_bH1_eq_prod_integral {ρ s : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hs : s ∈ Ioo (0 : ℝ) 1) :
    bH1 ρ s = ∫ p : ℝ × ℝ, (Iic (aQnt ρ (1 - s))).indicator id
      |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)| ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  rw [balanceH1_of_mem_Ioo ρ hs, ← integral_indicator_Iic_absCorrProdRV hρ (aQnt ρ (1 - s)),
    bivariateStdGaussian_def]
  have hT : Measurable (fun p : ℝ × ℝ ↦ (p.1, ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)) := by fun_prop
  exact (integral_map hT.aemeasurable
    (((measurable_id.indicator measurableSet_Iic).comp
      measurable_absCorrProdRV).aestronglyMeasurable)).trans
    (integral_congr_ae (Eventually.of_forall fun p ↦ by simp [absCorrProdRV_apply]))

private lemma p_abs_prod_le_quad {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (p : ℝ × ℝ) :
    |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)| ≤ (3 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 := by
  have hρ_le : |ρ| ≤ 1 := abs_le.mpr ⟨hρ.1, hρ.2⟩
  have hsq_le : sqrt (1 - ρ ^ 2) ≤ 1 := sqrt_le_one.mpr (by nlinarith [sq_nonneg ρ])
  calc |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)|
      = |p.1| * |ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2| := abs_mul _ _
    _ ≤ |p.1| * (|ρ| * |p.1| + sqrt (1 - ρ ^ 2) * |p.2|) := by
          refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans_eq ?_) (abs_nonneg _)
          rw [abs_mul, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    _ ≤ |p.1| * (1 * |p.1| + 1 * |p.2|) := by gcongr
    _ ≤ (3 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2 := by
          nlinarith [sq_nonneg (|p.1| - |p.2|), sq_abs p.1, sq_abs p.2]

private lemma p_integrable_quad :
    Integrable (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  have hsq : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
  exact ((hsq.comp_fst _).const_mul (3 / 2)).add ((hsq.comp_snd _).const_mul (1 / 2))

/-- For every fixed $s \in [0, 1]$, the balance function $\rho \mapsto H(\rho, s)$ is continuous
on $[-1, 1]$. -/
theorem continuousOn_balanceFun_left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun ρ ↦ balanceFun ρ s) (Icc (-1 : ℝ) 1) := by
  have hmom_cont : ContinuousOn (fun ρ : ℝ ↦ ∫ z in Ioi (0 : ℝ), z * aPDF ρ z)
      (Icc (-1 : ℝ) 1) := by
    have hcont_rhs : Continuous (fun ρ : ℝ ↦ (2 / π) * (sqrt (1 - ρ ^ 2) + |ρ| * arcsin |ρ|)) := by
      fun_prop
    exact hcont_rhs.continuousOn.congr fun ρ hρ ↦ (int_z_aPDF hρ).1
  rcases hs.1.eq_or_lt with rfl | hs0
  · exact hmom_cont.congr fun ρ _ ↦ balanceFun_zero ρ
  · rcases hs.2.eq_or_lt with rfl | hs1
    · exact hmom_cont.neg.congr fun ρ _ ↦ balanceFun_one ρ
    · have hs_oo : s ∈ Ioo (0 : ℝ) 1 := ⟨hs0, hs1⟩
      have hp_oo : 1 - s ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      suffices hb1 : ContinuousOn (fun ρ ↦ bH1 ρ s) (Icc (-1 : ℝ) 1) by
        exact ((hb1.const_mul 2).sub hmom_cont).congr fun ρ hρ ↦
          balanceFun_eq_two_mul_balanceH1_sub hρ s
      let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
      intro ρ₀ hρ₀
      refine p_continuousWithinAt_of_seq fun u hu hlim ↦ ?_
      have heq : (fun n ↦ bH1 (u n) s) = fun n ↦
          ∫ p : ℝ × ℝ, (Iic (aQnt (u n) (1 - s))).indicator id
            |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)| ∂μ₀ :=
        funext fun n ↦ p_bH1_eq_prod_integral (hu n) hs_oo
      rw [heq, p_bH1_eq_prod_integral hρ₀ hs_oo]
      have hqlim : Tendsto (fun n ↦ aQnt (u n) (1 - s)) atTop (𝓝 (aQnt ρ₀ (1 - s))) :=
        (continuousOn_absCorrGaussianProdQuantile_left hp_oo ρ₀ hρ₀).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim (Eventually.of_forall hu))
      refine tendsto_integral_of_dominated_convergence
        (fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * p.1 ^ 2 + (1 / 2 : ℝ) * p.2 ^ 2)
        (fun n ↦ ((measurable_id.indicator measurableSet_Iic).comp
          (by fun_prop : Measurable fun p : ℝ × ℝ ↦
            |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)|)).aestronglyMeasurable)
        p_integrable_quad
        (fun n ↦ Eventually.of_forall fun p ↦ by
          set v : ℝ := |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)|
          by_cases hmem : v ∈ Iic (aQnt (u n) (1 - s))
          · rw [indicator_of_mem hmem, id, Real.norm_of_nonneg (abs_nonneg _)]
            exact p_abs_prod_le_quad (hu n) p
          · rw [indicator_of_notMem hmem, norm_zero]; positivity) ?_
      filter_upwards [p_ae_ne_threshold hρ₀ (aQnt ρ₀ (1 - s))] with p hp
      have hval_lim : Tendsto (fun n ↦ |p.1 * (u n * p.1 + sqrt (1 - (u n) ^ 2) * p.2)|) atTop
          (𝓝 |p.1 * (ρ₀ * p.1 + sqrt (1 - ρ₀ ^ 2) * p.2)|) :=
        ((by fun_prop : Continuous fun ρ : ℝ ↦
          |p.1 * (ρ * p.1 + sqrt (1 - ρ ^ 2) * p.2)|).tendsto ρ₀).comp hlim
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · have hev := (hqlim.sub hval_lim).eventually (lt_mem_nhds (sub_pos.mpr hlt))
        rw [indicator_of_mem (mem_Iic.mpr hlt.le), id]
        exact hval_lim.congr' (hev.mono fun n hn ↦
          (indicator_of_mem (mem_Iic.mpr (by linarith)) _).symm)
      · have hev := (hval_lim.sub hqlim).eventually (lt_mem_nhds (sub_pos.mpr hgt))
        rw [indicator_of_notMem (not_le.mpr hgt)]
        exact tendsto_const_nhds.congr' (hev.mono fun n hn ↦
          (indicator_of_notMem (not_le.mpr (by linarith)) _).symm)

/-- For every fixed $s \in [0, 1]$, the scaled balance function $\rho \mapsto
\sqrt{2/(1+\rho^2)}\,H(\rho, s)$ is continuous on $[0, 1]$. -/
theorem continuousOn_scaledBalanceFun_left {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (fun ρ ↦ scaledBalanceFun ρ s) (Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun ρ : ℝ ↦ sqrt (2 / (1 + ρ ^ 2))) (Icc (0 : ℝ) 1) :=
    (Continuous.div continuous_const (by fun_prop) fun ρ ↦ by positivity).sqrt.continuousOn
  have h2 : ContinuousOn (fun ρ ↦ bFun ρ s) (Icc (0 : ℝ) 1) :=
    (continuousOn_balanceFun_left hs).mono fun ρ hρ ↦ ⟨by linarith [hρ.1], hρ.2⟩
  exact (h1.mul h2).congr fun ρ _ ↦ scaledBalanceFun_def ρ s

/-- Attainment of $\mathcal{H}^*(s)$ by some correlation $\rho \in [0, 1]$ for $s \in [0, 1]$. -/
theorem exists_rho_scaledBalanceFun_eq_minBalanceFun {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ρ ∈ Icc (0 : ℝ) 1, scaledBalanceFun ρ s = minBalanceFun s := by
  obtain ⟨ρ₀, hρ₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuousOn_scaledBalanceFun_left hs)
  refine ⟨ρ₀, hρ₀, le_antisymm ?_ ?_⟩
  · rw [minBalanceFun_def]
    refine le_csInf (nonempty_Icc.mpr zero_le_one |>.image _) ?_
    rintro _ ⟨ρ, hρ, rfl⟩; exact hmin hρ
  · rw [minBalanceFun_def]; exact csInf_le (bdd_sBFun s) ⟨ρ₀, hρ₀, rfl⟩

/-- At the critical outlier ratio $s^*$, there exists $\rho \in [0, 1]$ with
$H(\rho, s^*) = 0$. -/
theorem exists_rho_balanceFun_criticalOutlierRatio_eq_zero :
    ∃ ρ ∈ Icc (0 : ℝ) 1, balanceFun ρ criticalOutlierRatio = 0 := by
  obtain ⟨ρ, hρ, hEq⟩ := exists_rho_scaledBalanceFun_eq_minBalanceFun cRatio_Icc
  rw [minBalanceFun_criticalOutlierRatio, scaledBalanceFun_def] at hEq
  have hpos : 0 < sqrt (2 / (1 + ρ ^ 2)) := sqrt_pos.mpr (by positivity)
  exact ⟨ρ, hρ, (mul_eq_zero.mp hEq).resolve_left hpos.ne'⟩

/-! ### 3. Quantitative Bounds $s^* < 3 / 20$ and Strict Separation $s^* < s_0 < s_{\rho = 1}$ -/

private lemma p_exp_neg_half_sq_integrable (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ exp (-x ^ 2 / 2)) (Ioi c) := by
  have h1 : Integrable (fun x : ℝ ↦ exp (-(1 / 2 : ℝ) * x ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  exact (h1.congr (Eventually.of_forall fun x ↦ by ring_nf)).integrableOn

private lemma p_sq_mul_exp_neg_half_sq_integrable (c : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2)) (Ioi c) := by
  have h1 : Integrable (fun x : ℝ ↦ x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
    simpa [mul_comm] using integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (-1 : ℝ) < 2)
  have heq : (fun x : ℝ ↦ x ^ 2 * exp (-(1 / 2 : ℝ) * x ^ 2)) =
      fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2) := by
    ext x; congr 2; ring
  rw [← heq]; exact h1.integrableOn

private lemma p_setIntegral_Ioi_sq_one {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    ∫ z in Ioi (c ^ 2), g z * aPDF 1 z =
      2 / sqrt (2 * π) * ∫ x in Ioi c, g (x ^ 2) * exp (-x ^ 2 / 2) := by
  have hchg : ∫ z in (fun x : ℝ ↦ x ^ 2) '' Ioi c, g z * aPDF 1 z =
      ∫ x in Ioi c, |(2 : ℝ) * x| • (g (x ^ 2) * aPDF 1 (x ^ 2)) :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ ↦ (((hasDerivAt_id' x).pow 2).congr_deriv (by ring)).hasDerivWithinAt)
      (fun x₁ (hx₁ : c < x₁) x₂ (hx₂ : c < x₂) h ↦ by
        have h' : x₁ ^ 2 = x₂ ^ 2 := h; nlinarith [hc.trans hx₁, hc.trans hx₂])
      (fun z ↦ g z * aPDF 1 z)
  have himg : (fun x : ℝ ↦ x ^ 2) '' Ioi c = Ioi (c ^ 2) := by
    ext z; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz]; nlinarith [hc.trans hx], fun hz ↦ ?_⟩
    have hz_pos : 0 < z := (sq_pos_of_pos hc).trans hz
    exact ⟨sqrt z, (sqrt_sq hc.le).symm ▸ Real.sqrt_lt_sqrt (sq_nonneg c) hz, sq_sqrt hz_pos.le⟩
  rw [← himg, hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : c < x) ↦ ?_
  have hx0 : 0 < x := hc.trans hx
  rw [absCorrGaussianProdPDF_of_pos_of_one_le_abs (by simp) (sq_pos_of_pos hx0),
    smul_eq_mul, abs_of_pos (by positivity : 0 < 2 * x),
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π), sqrt_sq hx0.le]
  have h2pi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
  field_simp [h2pi, hx0.ne']

private lemma p_setIntegral_aPDF_one_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ z in Ioi (c ^ 2), aPDF 1 z = 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
  simpa using p_setIntegral_Ioi_sq_one hc fun _ ↦ 1

private lemma p_setIntegral_mul_aPDF_one_Ioi {c : ℝ} (hc : 0 < c) :
    ∫ z in Ioi (c ^ 2), z * aPDF 1 z =
      2 / sqrt (2 * π) * ∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2) :=
  p_setIntegral_Ioi_sq_one hc id

private lemma p_tendsto_rat_mul_exp {r : ℝ → ℝ} (hr : ∀ᶠ x in atTop, |r x| ≤ 1) :
    Tendsto (fun x : ℝ ↦ r x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
  have hexp0 : Tendsto (fun x : ℝ ↦ exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    rw [tendsto_atBot]
    intro b
    filter_upwards [eventually_ge_atTop (max 1 (2 * |b| + 1))] with x hx
    have h1 : 1 ≤ x := (le_max_left _ _).trans hx
    have h2 : 2 * |b| + 1 ≤ x := (le_max_right _ _).trans hx
    have hsq : x ≤ x ^ 2 := by nlinarith
    have hb : -b ≤ |b| := neg_le_abs b
    linarith
  refine squeeze_zero_norm' ?_ hexp0
  filter_upwards [hr] with x hx
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_left (exp_pos _).le hx

private lemma p_ibp_gauss_tail (c : ℝ) :
    ∫ x in Ioi c, x ^ 2 * exp (-x ^ 2 / 2) =
      c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
  have hderiv : ∀ x ∈ Ici c, HasDerivAt (fun t : ℝ ↦ -t * exp (-t ^ 2 / 2))
      (x ^ 2 * exp (-x ^ 2 / 2) - exp (-x ^ 2 / 2)) x := fun x _ ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id' x).neg
    have hd2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      have := (((hasDerivAt_id' x).pow 2).neg).div_const 2
      exact this.congr_deriv (by ring)
    exact (hd1.mul hd2.exp).congr_deriv (by ring)
  have hint : IntegrableOn (fun x : ℝ ↦ x ^ 2 * exp (-x ^ 2 / 2) - exp (-x ^ 2 / 2)) (Ioi c) :=
    (p_sq_mul_exp_neg_half_sq_integrable c).sub (p_exp_neg_half_sq_integrable c)
  have hlim : Tendsto (fun x : ℝ ↦ -x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
    have hpos : Tendsto (fun x : ℝ ↦ x * exp (-x ^ 2 / 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ (2 : ℝ) * x⁻¹) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_inv_atTop_zero
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; positivity)
        ?_ h0
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have h1 : x ^ 2 / 2 ≤ exp (x ^ 2 / 2) := by linarith [add_one_le_exp (x ^ 2 / 2)]
      rw [neg_div, exp_neg]
      have h2 := mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h1) hx.le
      have h3 : x * (x ^ 2 / 2)⁻¹ = 2 * x⁻¹ := by field_simp [hx.ne']
      rwa [h3] at h2
    simpa using hpos.neg
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint hlim
  rw [integral_sub (p_sq_mul_exp_neg_half_sq_integrable c) (p_exp_neg_half_sq_integrable c)] at hftc
  linarith

private lemma p_gauss_tail_le {c : ℝ} (hc : 0 < c) :
    ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤ ((c ^ 2 + 2) / (c ^ 3 + 3 * c)) * exp (-c ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 2 + 2) / (x ^ 3 + 3 * x)) * exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x ↦ (1 + 6 / (x ^ 3 + 3 * x) ^ 2) * exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f' x) x := fun x (hx : c ≤ x) ↦ by
    have hx0 : 0 < x := hc.trans_le hx
    have hden : x ^ 3 + 3 * x ≠ 0 := (by positivity : 0 < x ^ 3 + 3 * x).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 2) (2 * x) x :=
      (((hasDerivAt_id' x).pow 2).add_const 2).congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 3 * t) (3 * x ^ 2 + 3) x :=
      (((hasDerivAt_id' x).pow 3).add (((hasDerivAt_id' x).const_mul 3).congr_deriv (mul_one 3)))
        |>.congr_deriv (by ring)
    have hd_rat : HasDerivAt (fun t : ℝ ↦ -((t ^ 2 + 2) / (t ^ 3 + 3 * t)))
        (-((2 * x * (x ^ 3 + 3 * x) - (x ^ 2 + 2) * (3 * x ^ 2 + 3)) / (x ^ 3 + 3 * x) ^ 2)) x :=
      (hd_num.div hd_den hden).neg
    have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (-t ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
        ((((hasDerivAt_id' x).pow 2).neg).div_const 2).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    refine (hd_rat.mul hd_exp).congr_deriv ?_
    dsimp only [f']
    field_simp [hden]; ring
  have hint_f' : IntegrableOn f' (Ioi c) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (1 + 6 / (c ^ 3 + 3 * c) ^ 2) * exp (-x ^ 2 / 2))
        (Ioi c) := (p_exp_neg_half_sq_integrable c).const_mul _
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : c < x)
    have h3 : c ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ hc.le hx.le 3
    have hcx : c ^ 3 + 3 * c ≤ x ^ 3 + 3 * x := by linarith
    have hden_pos : 0 < c ^ 3 + 3 * c := by positivity
    rw [Real.norm_of_nonneg (by dsimp [f']; positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have hsq_le : (c ^ 3 + 3 * c) ^ 2 ≤ (x ^ 3 + 3 * x) ^ 2 :=
      pow_le_pow_left₀ hden_pos.le hcx 2
    linarith [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (sq_pos_of_pos hden_pos) hsq_le]
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine p_tendsto_rat_mul_exp ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 2 + 2) / (x ^ 3 + 3 * x)),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hmono : ∫ x in Ioi c, exp (-x ^ 2 / 2) ≤ ∫ x in Ioi c, f' x := by
    refine setIntegral_mono_on (p_exp_neg_half_sq_integrable c) hint_f' measurableSet_Ioi
      fun x _ ↦ ?_
    dsimp [f']
    have hpos : 0 ≤ 6 / (x ^ 3 + 3 * x) ^ 2 := by positivity
    nlinarith [exp_pos (-x ^ 2 / 2)]
  dsimp [F] at hftc
  linarith

private lemma p_gauss_tail_ge_cubic (c : ℝ) :
    ((c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)) * exp (-c ^ 2 / 2) ≤
      ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
  let F : ℝ → ℝ := fun x ↦ -((x ^ 3 + 5 * x) / (x ^ 4 + 6 * x ^ 2 + 3)) * exp (-x ^ 2 / 2)
  let f' : ℝ → ℝ := fun x ↦ (1 - 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2) * exp (-x ^ 2 / 2)
  have hderiv : ∀ x ∈ Ici c, HasDerivAt F (f' x) x := fun x _ ↦ by
    have hden : x ^ 4 + 6 * x ^ 2 + 3 ≠ 0 := (by positivity : 0 < x ^ 4 + 6 * x ^ 2 + 3).ne'
    have hd_num : HasDerivAt (fun t : ℝ ↦ t ^ 3 + 5 * t) (3 * x ^ 2 + 5) x :=
      (((hasDerivAt_id' x).pow 3).add (((hasDerivAt_id' x).const_mul 5).congr_deriv (mul_one 5)))
        |>.congr_deriv (by ring)
    have hd_den : HasDerivAt (fun t : ℝ ↦ t ^ 4 + 6 * t ^ 2 + 3) (4 * x ^ 3 + 12 * x) x :=
      ((((hasDerivAt_id' x).pow 4).add (((hasDerivAt_id' x).pow 2).const_mul 6)).add_const 3)
        |>.congr_deriv (by ring)
    have hd_rat : HasDerivAt (fun t : ℝ ↦ -((t ^ 3 + 5 * t) / (t ^ 4 + 6 * t ^ 2 + 3)))
        (-(((3 * x ^ 2 + 5) * (x ^ 4 + 6 * x ^ 2 + 3) -
          (x ^ 3 + 5 * x) * (4 * x ^ 3 + 12 * x)) / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2)) x :=
      (hd_num.div hd_den hden).neg
    have hd_exp : HasDerivAt (fun t : ℝ ↦ exp (-t ^ 2 / 2)) (-x * exp (-x ^ 2 / 2)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
        ((((hasDerivAt_id' x).pow 2).neg).div_const 2).congr_deriv (by ring)
      exact h1.exp.congr_deriv (by ring)
    refine (hd_rat.mul hd_exp).congr_deriv ?_
    dsimp only [f']
    field_simp [hden]; ring
  have hint_f' : IntegrableOn f' (Ioi c) := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (4 : ℝ) * exp (-x ^ 2 / 2)) (Ioi c) :=
      (p_exp_neg_half_sq_integrable c).const_mul 4
    refine hdom.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x _
    dsimp only [f']
    have hden3 : (9 : ℝ) ≤ (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 := by
      have h0 : 3 ≤ x ^ 4 + 6 * x ^ 2 + 3 := by linarith [sq_nonneg (x ^ 2), sq_nonneg x]
      nlinarith
    have hdiv_le : 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have habs : |1 - 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2| ≤ 4 := by
      rw [abs_le]; constructor <;>
        linarith [show (0 : ℝ) ≤ 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 by positivity]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_right habs (exp_pos _).le
  have hlim : Tendsto F atTop (𝓝 0) := by
    refine p_tendsto_rat_mul_exp ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ (x ^ 3 + 5 * x) / (x ^ 4 + 6 * x ^ 2 + 3)),
      div_le_one (by positivity)]
    nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg (x - 1)]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint_f' hlim
  have hmono : ∫ x in Ioi c, f' x ≤ ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
    refine setIntegral_mono_on hint_f' (p_exp_neg_half_sq_integrable c) measurableSet_Ioi
      fun x _ ↦ ?_
    dsimp [f']
    have hpos : 0 ≤ 24 / (x ^ 4 + 6 * x ^ 2 + 3) ^ 2 := by positivity
    nlinarith [exp_pos (-x ^ 2 / 2)]
  dsimp [F] at hftc
  linarith

private lemma p_sqrt_two_pi_bounds :
    (25065 / 10000 : ℝ) < sqrt (2 * π) ∧ sqrt (2 * π) < 25067 / 10000 := by
  refine ⟨?_, ?_⟩
  · have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
    rw [← sqrt_sq (by norm_num : (0 : ℝ) ≤ 25065 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  · have hpi : π < (3.1416 : ℝ) := Real.pi_lt_d4
    have hlt : 2 * π < (25067 / 10000 : ℝ) ^ 2 := by linarith
    exact (Real.sqrt_lt_sqrt (by positivity) hlt).trans_eq
      (sqrt_sq (by norm_num : (0 : ℝ) ≤ 25067 / 10000))

private lemma p_phi_three_halves_bounds :
    129 / 1000 < exp (-(3 / 2 : ℝ) ^ 2 / 2) / sqrt (2 * π) ∧
      exp (-(3 / 2 : ℝ) ^ 2 / 2) / sqrt (2 * π) < 134 / 1000 := by
  have hexp_lo : (299 / 100 : ℝ) < exp (9 / 8 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8) 4
    simp [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hexp_hi : exp (9 / 8 : ℝ) < 309 / 100 := by
    have h1 := Real.exp_bound' (x := (9 / 32 : ℝ)) (by norm_num) (by norm_num)
      (n := 4) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    have hpow : exp (9 / 8 : ℝ) = (exp (9 / 32 : ℝ)) ^ 4 := by
      rw [← exp_nat_mul]; congr 1; norm_num
    rw [hpow]
    have h1' : exp (9 / 32 : ℝ) < 1325 / 1000 := by linarith
    have hnn : 0 ≤ exp (9 / 32 : ℝ) := (exp_pos _).le
    calc (exp (9 / 32 : ℝ)) ^ 4 < (1325 / 1000 : ℝ) ^ 4 := by gcongr
      _ < 309 / 100 := by norm_num
  obtain ⟨hsq_lo, hsq_hi⟩ := p_sqrt_two_pi_bounds
  have hexp_eq : exp (-(3 / 2 : ℝ) ^ 2 / 2) = 1 / exp (9 / 8 : ℝ) := by
    rw [one_div, ← exp_neg]; congr 1; ring
  rw [hexp_eq, div_div]
  have hden_pos : 0 < exp (9 / 8 : ℝ) * sqrt (2 * π) :=
    mul_pos (exp_pos _) (sqrt_pos.mpr (by positivity))
  constructor
  · rw [lt_div_iff₀ hden_pos]
    nlinarith [exp_pos (9 / 8 : ℝ), sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)]
  · rw [div_lt_iff₀ hden_pos]
    nlinarith [exp_pos (9 / 8 : ℝ), sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)]

/-- Quantitative upper bound $s^* < 3 / 20 = 0.15$ on the critical outlier ratio, proved by
evaluating the $\chi^2(1)$ branch at $\rho = 1$ and threshold $c = 3 / 2$. -/
theorem criticalOutlierRatio_lt_three_twentieths : criticalOutlierRatio < 3 / 20 := by
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  set c : ℝ := 3 / 2
  have hc : 0 < c := by norm_num [c]
  set s : ℝ := 1 - aCDF 1 (c ^ 2)
  have hs_eq : s = 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
    have hadd := absCorrGaussianProdCDF_add_setIntegral_Ioi h1_mem (sq_nonneg c)
    rw [p_setIntegral_aPDF_one_Ioi hc] at hadd
    dsimp [s]; linarith
  have hs_pos : 0 < s := by
    dsimp [s]; linarith [absCorrGaussianProdCDF_lt_one h1_mem (c ^ 2)]
  have hs_lt_one : s < 1 := by
    dsimp [s]
    have hpos : 0 < aCDF 1 (c ^ 2) := by
      rw [← absCorrGaussianProdCDF_zero 1]
      exact strictMonoOn_absCorrGaussianProdCDF h1_mem
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sq_nonneg c)) (sq_pos_of_pos hc)
    linarith
  have hq : aQnt 1 (1 - s) = c ^ 2 := by
    dsimp [s]; rw [sub_sub_cancel, absCorrGaussianProdQuantile_cdf h1_mem (sq_nonneg c)]
  have hphi := p_phi_three_halves_bounds
  have hs_lt : s < 3 / 20 := by
    have hup := p_gauss_tail_le hc
    have h1 : s ≤ 2 * ((c ^ 2 + 2) / (c ^ 3 + 3 * c)) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
      rw [hs_eq]
      calc 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2)
          ≤ 2 / sqrt (2 * π) * (((c ^ 2 + 2) / (c ^ 3 + 3 * c)) * exp (-c ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 2 * ((c ^ 2 + 2) / (c ^ 3 + 3 * c)) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by ring
    have hcoef : 2 * ((c ^ 2 + 2) / (c ^ 3 + 3 * c)) = 68 / 63 := by dsimp [c]; norm_num
    rw [hcoef] at h1
    dsimp [c] at h1
    linarith [hphi.2]
  have hH2_gt : (1 / 2 : ℝ) < bH2 1 s := by
    rw [balanceH2_of_mem_Ioo 1 ⟨hs_pos, hs_lt_one⟩, hq, p_setIntegral_mul_aPDF_one_Ioi hc,
      p_ibp_gauss_tail c]
    have hlo := p_gauss_tail_ge_cubic c
    set r : ℝ := (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)
    have hstep : 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + r * exp (-c ^ 2 / 2)) ≤
        2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcoef : 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + r * exp (-c ^ 2 / 2)) =
        (461 / 115 : ℝ) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
      dsimp [r, c]; ring
    rw [hcoef] at hstep
    dsimp [c] at hstep
    linarith [hphi.1]
  have hmom1 : (∫ z in Ioi (0 : ℝ), z * aPDF 1 z) = 1 := by
    rw [int_z_aPDF_nn (right_mem_Icc.mpr zero_le_one)]
    simp only [one_pow, sub_self, sqrt_zero, zero_add, one_mul, arcsin_one]
    field_simp [pi_pos.ne']
  have hH_neg : bFun 1 s < 0 := by
    rw [balanceFun_eq_sub_two_mul_balanceH2 h1_mem s, hmom1]; linarith
  have hm_neg : mBFun s < 0 := by
    have hle : mBFun s ≤ sBFun 1 s := by
      rw [minBalanceFun_def]; exact csInf_le (bdd_sBFun s) ⟨1, right_mem_Icc.mpr zero_le_one, rfl⟩
    have hs1_eq : sBFun 1 s = bFun 1 s := by
      rw [scaledBalanceFun_def]
      norm_num
    linarith
  have hc_lt_s : cRatio < s := by
    by_contra hle; push Not at hle
    have hge : 0 ≤ mBFun s := by
      rw [← minBalanceFun_criticalOutlierRatio]
      exact antitoneOn_minBalanceFun ⟨hs_pos.le, hs_lt_one.le⟩ cRatio_Icc hle
    linarith
  exact hc_lt_s.trans hs_lt

private lemma p_phi_31_20_bounds :
    1199 / 10000 < exp (-(31 / 20 : ℝ) ^ 2 / 2) / sqrt (2 * π) ∧
      exp (-(31 / 20 : ℝ) ^ 2 / 2) / sqrt (2 * π) < 1201 / 10000 := by
  have hpow : exp (961 / 800 : ℝ) = (exp (961 / 3200 : ℝ)) ^ 4 := by
    rw [← exp_nat_mul]; congr 1; norm_num
  have hexp_lo : (3324 / 1000 : ℝ) < exp (961 / 800 : ℝ) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 961 / 3200) 5
    simp [Finset.sum_range_succ, Nat.factorial] at h
    have hy : (1350259 / 1000000 : ℝ) < exp (961 / 3200 : ℝ) := by linarith
    rw [hpow]
    calc (3324 / 1000 : ℝ) < (1350259 / 1000000 : ℝ) ^ 4 := by norm_num
      _ < (exp (961 / 3200 : ℝ)) ^ 4 := by gcongr
  have hexp_hi : exp (961 / 800 : ℝ) < 3325 / 1000 := by
    have h1 := Real.exp_bound' (x := (961 / 3200 : ℝ)) (by norm_num) (by norm_num)
      (n := 5) (by norm_num)
    simp [Finset.sum_range_succ, Nat.factorial] at h1
    rw [hpow]
    have hy : exp (961 / 3200 : ℝ) < 13503 / 10000 := by linarith
    have hnn : 0 ≤ exp (961 / 3200 : ℝ) := (exp_pos _).le
    calc (exp (961 / 3200 : ℝ)) ^ 4 < (13503 / 10000 : ℝ) ^ 4 := by gcongr
      _ < 3325 / 1000 := by norm_num
  obtain ⟨hsq_lo, hsq_hi⟩ := p_sqrt_two_pi_bounds
  have hexp_eq : exp (-(31 / 20 : ℝ) ^ 2 / 2) = 1 / exp (961 / 800 : ℝ) := by
    rw [one_div, ← exp_neg]; congr 1; ring
  rw [hexp_eq, div_div]
  have hden_pos : 0 < exp (961 / 800 : ℝ) * sqrt (2 * π) :=
    mul_pos (exp_pos _) (sqrt_pos.mpr (by positivity))
  constructor
  · rw [lt_div_iff₀ hden_pos]
    nlinarith [exp_pos (961 / 800 : ℝ), sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)]
  · rw [div_lt_iff₀ hden_pos]
    nlinarith [exp_pos (961 / 800 : ℝ), sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * π)]

private lemma p_arcsin_four_fifths_lt : arcsin (4 / 5 : ℝ) < 931 / 1000 := by
  have hcos_ge : ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ ↦ Real.cos t - (1 - t ^ 2 / 2)) (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
      · intro t _
        have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-t) t :=
          ((hasDerivAt_const t 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
            (by ring)
        have hd : HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t + t) t :=
          ((Real.hasDerivAt_cos t).sub hd2).congr_deriv (by ring)
        exact hd.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        have hd2 : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2 / 2) (-t) t :=
          ((hasDerivAt_const t 1).sub (((hasDerivAt_id' t).pow 2).div_const 2)).congr_deriv
            (by ring)
        have hd : HasDerivAt (fun u : ℝ ↦ Real.cos u - (1 - u ^ 2 / 2)) (-Real.sin t + t) t :=
          ((Real.hasDerivAt_cos t).sub hd2).congr_deriv (by ring)
        rw [hd.deriv]; linarith [Real.sin_le ht.le]
    have h0 := hmono (mem_Ici.mpr le_rfl) hx hx
    simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero, sub_self] at h0
    linarith
  set u : ℝ := 931 / 2000
  have hu : 0 < u := by norm_num [u]
  have hsin_u : u - u ^ 3 / 6 < Real.sin u := Real.sin_gt_sub_cube hu
  have hcos_u : 1 - u ^ 2 / 2 ≤ Real.cos u := hcos_ge u hu.le
  have hsin_lo_pos : 0 < u - u ^ 3 / 6 := by norm_num [u]
  have hcos_lo_pos : 0 < 1 - u ^ 2 / 2 := by norm_num [u]
  have hprod_lt : 2 * (u - u ^ 3 / 6) * (1 - u ^ 2 / 2) < 2 * Real.sin u * Real.cos u := by
    have h1 : (u - u ^ 3 / 6) * (1 - u ^ 2 / 2) < Real.sin u * (1 - u ^ 2 / 2) :=
      mul_lt_mul_of_pos_right hsin_u hcos_lo_pos
    have h2 : Real.sin u * (1 - u ^ 2 / 2) ≤ Real.sin u * Real.cos u :=
      mul_le_mul_of_nonneg_left hcos_u (hsin_lo_pos.trans hsin_u).le
    linarith
  have h2u : 2 * u = 931 / 1000 := by norm_num [u]
  have hsin_gt : (4 / 5 : ℝ) < Real.sin (931 / 1000) := by
    rw [← h2u, Real.sin_two_mul]
    have hnum : (4 / 5 : ℝ) < 2 * (u - u ^ 3 / 6) * (1 - u ^ 2 / 2) := by norm_num [u]
    exact hnum.trans hprod_lt
  have hpi : (3.1415 : ℝ) < π := Real.pi_gt_d4
  have h_arcsin_eq : arcsin (Real.sin (931 / 1000)) = 931 / 1000 :=
    Real.arcsin_sin (by linarith) (by linarith)
  rw [← h_arcsin_eq]
  exact strictMonoOn_arcsin ⟨by norm_num, by norm_num⟩
    ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩ hsin_gt

private lemma p_map_orthogonal_four_fifths :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun p : ℝ × ℝ ↦ ((3 / sqrt 10) * p.1 + (1 / sqrt 10) * p.2,
        (3 / sqrt 10) * p.1 - (1 / sqrt 10) * p.2)) =
      bivariateStdGaussian (4 / 5) := by
  have hρ : (4 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((3 / sqrt 10) * p.1 + (1 / sqrt 10) * p.2, (3 / sqrt 10) * p.1 - (1 / sqrt 10) * p.2)
  apply Measure.ext_of_charFunDual; ext L
  set t₁ : ℝ := L (1, 0); set t₂ : ℝ := L (0, 1)
  rw [charFunDual_apply, integral_map (by fun_prop) (by fun_prop),
    charFunDual_bivariateStdGaussian hρ L]
  have hlhs : (fun p : ℝ × ℝ ↦ Complex.exp (↑(L (Φ p)) * Complex.I)) =
      fun p : ℝ × ℝ ↦ Complex.exp (↑((3 / sqrt 10) * (t₁ + t₂)) * ↑p.1 * Complex.I) *
        Complex.exp (↑((1 / sqrt 10) * (t₁ - t₂)) * ↑p.2 * Complex.I) := by
    ext p
    have hL : L (Φ p) = (Φ p).1 * t₁ + (Φ p).2 * t₂ := by
      have hpair : Φ p = (Φ p).1 • ((1 : ℝ), (0 : ℝ)) + (Φ p).2 • ((0 : ℝ), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hpair]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hL, ← Complex.exp_add]; congr 1
    dsimp only [Φ]; push_cast; ring
  rw [hlhs, integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
    (fun u : ℝ ↦ Complex.exp (↑((3 / sqrt 10) * (t₁ + t₂)) * ↑u * Complex.I))
    (fun v : ℝ ↦ Complex.exp (↑((1 / sqrt 10) * (t₁ - t₂)) * ↑v * Complex.I)),
    ← charFun_apply_real, ← charFun_apply_real, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add]
  congr 1
  have hs10 : (sqrt 10) ^ 2 = 10 := sq_sqrt (by norm_num)
  have hquad : ((3 / sqrt 10) * (t₁ + t₂)) ^ 2 + ((1 / sqrt 10) * (t₁ - t₂)) ^ 2 =
      t₁ ^ 2 + 2 * (4 / 5 : ℝ) * t₁ * t₂ + t₂ ^ 2 := by
    have h1 : (3 / sqrt 10) ^ 2 = 9 / 10 := by rw [div_pow, hs10]; norm_num
    have h2 : (1 / sqrt 10) ^ 2 = 1 / 10 := by rw [div_pow, hs10]; norm_num
    rw [mul_pow, mul_pow, h1, h2]; ring
  have hquadC := congrArg Complex.ofReal hquad
  simp only [Complex.ofReal_zero, zero_mul, mul_zero, zero_sub, NNReal.coe_one,
    Complex.ofReal_one, one_mul]
  push_cast at hquadC ⊢
  linear_combination -hquadC / 2

private lemma p_balanceH2_four_fifths_ge {c s₀ : ℝ}
    (hs₀_def : s₀ = 1 - aCDF 1 (c ^ 2)) (hs₀_oo : s₀ ∈ Ioo (0 : ℝ) 1) :
    (9 / 10 : ℝ) * bH2 1 s₀ - (1 / 10 : ℝ) * s₀ ≤ bH2 (4 / 5) s₀ := by
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h45_mem : (4 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let μ₀ : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have : IsProbabilityMeasure μ₀ := inferInstance
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦
    ((3 / sqrt 10) * p.1 + (1 / sqrt 10) * p.2, (3 / sqrt 10) * p.1 - (1 / sqrt 10) * p.2)
  let Z : ℝ × ℝ → ℝ := fun p ↦ absCorrProdRV (Φ p)
  have hZ_eq : ∀ p : ℝ × ℝ, Z p = |(9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2| := fun p ↦ by
    dsimp only [Z, Φ]; rw [absCorrProdRV_apply]; congr 1
    have hs10 : (sqrt 10) ^ 2 = 10 := sq_sqrt (by norm_num)
    have hne : sqrt 10 ≠ 0 := (sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; rw [hs10]; ring
  set q : ℝ := aQnt (4 / 5) (1 - s₀)
  have hq_nn : 0 ≤ q := aQnt_nn (4 / 5) (1 - s₀)
  have hH2_45 : bH2 (4 / 5) s₀ = ∫ p, (Ioi q).indicator id (Z p) ∂μ₀ := by
    rw [balanceH2_of_mem_Ioo (4 / 5) hs₀_oo, ← integral_indicator_Ioi_absCorrProdRV h45_mem q,
      ← p_map_orthogonal_four_fifths]
    exact integral_map (by fun_prop)
      (((measurable_id.indicator measurableSet_Ioi).comp
        measurable_absCorrProdRV).aestronglyMeasurable)
  have hs₀_45 : s₀ = ∫ p, (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) ∂μ₀ := by
    have h1 := integral_indicator_Ioi_one_absCorrProdRV h45_mem hq_nn
    rw [aCDF_qnt h45_mem ⟨by linarith [hs₀_oo.2], by linarith [hs₀_oo.1]⟩, sub_sub_cancel,
      ← p_map_orthogonal_four_fifths] at h1
    exact h1.symm.trans (integral_map (by fun_prop)
      (((measurable_const.indicator measurableSet_Ioi).comp
        measurable_absCorrProdRV).aestronglyMeasurable))
  let E₁ : Set ℝ := {u : ℝ | c ^ 2 < u ^ 2}
  have hE₁_meas : MeasurableSet E₁ := measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have hq1 : aQnt 1 (1 - s₀) = c ^ 2 := by
    rw [hs₀_def, sub_sub_cancel, absCorrGaussianProdQuantile_cdf h1_mem (sq_nonneg c)]
  let T₁ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, (1 : ℝ) * p.1 + sqrt (1 - 1 ^ 2) * p.2)
  have hT₁_meas : Measurable T₁ := by fun_prop
  have hT₁_abs : ∀ p : ℝ × ℝ, absCorrProdRV (T₁ p) = p.1 ^ 2 := fun p ↦ by
    dsimp only [T₁]
    rw [absCorrProdRV_apply, one_pow, sub_self, sqrt_zero, zero_mul, add_zero, one_mul, ← sq,
      abs_of_nonneg (sq_nonneg p.1)]
  have hE₁_prob : ∫ u, E₁.indicator (fun _ ↦ (1 : ℝ)) u ∂(gaussianReal 0 1) = s₀ := by
    have h1 := integral_indicator_Ioi_one_absCorrProdRV h1_mem (sq_nonneg c)
    rw [← hs₀_def, bivariateStdGaussian_def] at h1
    have hmap : ∫ p : ℝ × ℝ, (Ioi (c ^ 2)).indicator (fun _ ↦ (1 : ℝ)) (absCorrProdRV (T₁ p)) ∂μ₀ =
        s₀ :=
      (integral_map hT₁_meas.aemeasurable
        (((measurable_const.indicator measurableSet_Ioi).comp
          measurable_absCorrProdRV).aestronglyMeasurable)).symm.trans h1
    have hprod := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (E₁.indicator fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul, mul_one] at hprod
    refine hprod.symm.trans ((integral_congr_ae (Eventually.of_forall fun p ↦ ?_)).trans hmap)
    rw [mul_one, hT₁_abs p]; rfl
  have hE₁_mom : ∫ u, E₁.indicator (fun u ↦ u ^ 2) u ∂(gaussianReal 0 1) = bH2 1 s₀ := by
    have h1 : ∫ p : ℝ × ℝ, (Ioi (c ^ 2)).indicator id (absCorrProdRV p) ∂(μBiv 1) = bH2 1 s₀ := by
      rw [balanceH2_of_mem_Ioo 1 hs₀_oo, hq1, integral_indicator_Ioi_absCorrProdRV h1_mem (c ^ 2)]
    rw [bivariateStdGaussian_def] at h1
    have hmap : ∫ p : ℝ × ℝ, (Ioi (c ^ 2)).indicator id (absCorrProdRV (T₁ p)) ∂μ₀ = bH2 1 s₀ :=
      (integral_map hT₁_meas.aemeasurable
        (((measurable_id.indicator measurableSet_Ioi).comp
          measurable_absCorrProdRV).aestronglyMeasurable)).symm.trans h1
    have hprod := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (E₁.indicator fun u ↦ u ^ 2) (fun _ ↦ (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul, mul_one] at hprod
    refine hprod.symm.trans ((integral_congr_ae (Eventually.of_forall fun p ↦ ?_)).trans hmap)
    rw [mul_one, hT₁_abs p]
    by_cases hp : c ^ 2 < p.1 ^ 2
    · rw [indicator_of_mem hp, indicator_of_mem hp, id]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp]
  have hgauss_sq : ∫ v : ℝ, v ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h1 := integral_absCorrProdRV_bivariateStdGaussian h1_mem
    rw [bivariateStdGaussian_def] at h1
    have hmap := (integral_map hT₁_meas.aemeasurable
      measurable_absCorrProdRV.aestronglyMeasurable).symm.trans h1
    have hprod := integral_prod_mul (μ := gaussianReal 0 1) (ν := gaussianReal 0 1)
      (fun v : ℝ ↦ v ^ 2) (fun _ ↦ (1 : ℝ))
    rw [integral_const, probReal_univ, one_smul, mul_one] at hprod
    have hcongr : ∫ p : ℝ × ℝ, p.1 ^ 2 * (1 : ℝ) ∂μ₀ = ∫ p : ℝ × ℝ, absCorrProdRV (T₁ p) ∂μ₀ :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by dsimp only; rw [mul_one, hT₁_abs p])
    rw [← hprod, hcongr, hmap]
    simp only [one_pow, sub_self, sqrt_zero, abs_one, one_mul, zero_add, arcsin_one]
    field_simp [pi_pos.ne']
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) := by
    simpa using (memLp_id_gaussianReal (μ := (0 : ℝ)) (v := 1) 2).integrable_sq
  have hZ_int : Integrable Z μ₀ := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ (9 / 10 : ℝ) * p.1 ^ 2 + (1 / 10 : ℝ) * p.2 ^ 2) μ₀ :=
      ((hsq_int.comp_fst _).const_mul (9 / 10)).add ((hsq_int.comp_snd _).const_mul (1 / 10))
    refine h1.mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, hZ_eq p, abs_abs]
    refine (abs_sub _ _).trans_eq ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | c ^ 2 < p.1 ^ 2}
  have hE_meas : MeasurableSet E := hE₁_meas.preimage measurable_fst
  have hint_rhs1 : Integrable (fun p : ℝ × ℝ ↦ (Ioi q).indicator id (Z p)) μ₀ := by
    refine hZ_int.mono' ((measurable_id.indicator measurableSet_Ioi).comp (by fun_prop)
      |>.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    have hZnn : 0 ≤ Z p := by rw [hZ_eq p]; exact abs_nonneg _
    by_cases hp : Z p ∈ Ioi q
    · rw [indicator_of_mem hp, id, Real.norm_of_nonneg hZnn]
    · rw [indicator_of_notMem hp, norm_zero]; exact hZnn
  have hint_rhs2 :
      Integrable (fun p : ℝ × ℝ ↦ q * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)) μ₀ := by
    refine ((integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator measurableSet_Ioi).comp (by fun_prop) |>.aestronglyMeasurable)
      (Eventually.of_forall fun p ↦ ?_)).const_mul q
    change ‖(Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)‖ ≤ 1
    by_cases hp : Z p ∈ Ioi q
    · rw [indicator_of_mem hp]; simp
    · rw [indicator_of_notMem hp]; simp
  have hint_lhs1 : Integrable (fun p : ℝ × ℝ ↦
      E.indicator (fun p ↦ (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2) p) μ₀ :=
    (((hsq_int.comp_fst _).const_mul (9 / 10)).sub
      ((hsq_int.comp_snd _).const_mul (1 / 10))).indicator hE_meas
  have hint_lhs2 : Integrable (fun p : ℝ × ℝ ↦ q * E.indicator (fun _ ↦ (1 : ℝ)) p) μ₀ :=
    ((integrable_const (1 : ℝ)).indicator hE_meas).const_mul q
  have hpt : ∀ p : ℝ × ℝ,
      E.indicator (fun p ↦ (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2) p -
        q * E.indicator (fun _ ↦ (1 : ℝ)) p ≤
      (Ioi q).indicator id (Z p) - q * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p) := by
    intro p
    have hle_Z : (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2 ≤ Z p :=
      (hZ_eq p).symm ▸ le_abs_self _
    by_cases hpE : p ∈ E <;> by_cases hpZ : Z p ∈ Ioi q
    · rw [indicator_of_mem hpE, indicator_of_mem hpE, indicator_of_mem hpZ, indicator_of_mem hpZ]
      simp only [mul_one, id]; linarith
    · rw [indicator_of_mem hpE, indicator_of_mem hpE, indicator_of_notMem hpZ,
        indicator_of_notMem hpZ]
      have hZq : Z p ≤ q := not_lt.mp hpZ
      simp only [mul_one, mul_zero, sub_zero]; linarith
    · rw [indicator_of_notMem hpE, indicator_of_notMem hpE, indicator_of_mem hpZ,
        indicator_of_mem hpZ]
      have hZq : q < Z p := hpZ
      simp only [mul_zero, sub_zero, id, mul_one]; linarith
    · simp [indicator_of_notMem hpE, indicator_of_notMem hpZ]
  have hint_ineq :
      ∫ p : ℝ × ℝ, (E.indicator (fun p ↦ (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2) p -
        q * E.indicator (fun _ ↦ (1 : ℝ)) p) ∂μ₀ ≤
      ∫ p : ℝ × ℝ, ((Ioi q).indicator id (Z p) -
        q * (Ioi q).indicator (fun _ ↦ (1 : ℝ)) (Z p)) ∂μ₀ :=
    integral_mono (hint_lhs1.sub hint_lhs2) (hint_rhs1.sub hint_rhs2) hpt
  rw [integral_sub hint_lhs1 hint_lhs2, integral_sub hint_rhs1 hint_rhs2,
    integral_const_mul, integral_const_mul, ← hH2_45, ← hs₀_45] at hint_ineq
  have hE_prob_eq : ∫ p : ℝ × ℝ, E.indicator (fun _ ↦ (1 : ℝ)) p ∂μ₀ = s₀ := by
    have hfn : (fun p : ℝ × ℝ ↦ E.indicator (fun _ ↦ (1 : ℝ)) p) =
        fun p : ℝ × ℝ ↦ E₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * (1 : ℝ) := by
      ext p; simp only [mul_one]
      by_cases hp : c ^ 2 < p.1 ^ 2
      · rw [indicator_of_mem hp, indicator_of_mem hp]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp]
    rw [hfn, integral_prod_mul (E₁.indicator fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one, hE₁_prob]
  have hE_quad_eq : ∫ p : ℝ × ℝ,
      E.indicator (fun p ↦ (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2) p ∂μ₀ =
      (9 / 10 : ℝ) * bH2 1 s₀ - (1 / 10 : ℝ) * s₀ := by
    have hi1 : Integrable (fun p : ℝ × ℝ ↦ (9 / 10 : ℝ) * (E₁.indicator (fun u ↦ u ^ 2) p.1 * 1))
        μ₀ :=
      (((hsq_int.indicator hE₁_meas).comp_fst _).congr
        (Eventually.of_forall fun p ↦ by simp)).const_mul (9 / 10)
    have hi2 : Integrable
        (fun p : ℝ × ℝ ↦ (1 / 10 : ℝ) * (E₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 ^ 2)) μ₀ :=
      ((hsq_int.comp_snd _).mono'
        (((measurable_const.indicator hE₁_meas).comp measurable_fst).mul
          (measurable_snd.pow_const 2) |>.aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ by
          change ‖E₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 ^ 2‖ ≤ p.2 ^ 2
          by_cases hp : p.1 ∈ E₁
          · rw [indicator_of_mem hp, one_mul, Real.norm_of_nonneg (sq_nonneg p.2)]
          · rw [indicator_of_notMem hp, zero_mul, norm_zero]; exact sq_nonneg p.2)).const_mul
        (1 / 10)
    have hfn : E.indicator (fun p : ℝ × ℝ ↦ (9 / 10 : ℝ) * p.1 ^ 2 - (1 / 10 : ℝ) * p.2 ^ 2) =
        fun p : ℝ × ℝ ↦ (9 / 10 : ℝ) * (E₁.indicator (fun u ↦ u ^ 2) p.1 * 1) -
          (1 / 10 : ℝ) * (E₁.indicator (fun _ ↦ (1 : ℝ)) p.1 * p.2 ^ 2) := by
      ext p
      by_cases hp : c ^ 2 < p.1 ^ 2
      · rw [indicator_of_mem hp, indicator_of_mem hp, indicator_of_mem hp, mul_one, one_mul]
      · rw [indicator_of_notMem hp, indicator_of_notMem hp, indicator_of_notMem hp]; ring
    rw [hfn, integral_sub hi1 hi2, integral_const_mul, integral_const_mul,
      integral_prod_mul (E₁.indicator fun u ↦ u ^ 2) (fun _ ↦ (1 : ℝ)),
      integral_prod_mul (E₁.indicator fun _ ↦ (1 : ℝ)) (fun v ↦ v ^ 2),
      integral_const, probReal_univ, one_smul, mul_one, hE₁_mom, hE₁_prob, hgauss_sq, mul_one]
  rw [hE_prob_eq, hE_quad_eq] at hint_ineq
  linarith

/-- Strict separation between the global critical outlier ratio $s^*$ and the $\rho = 1$
collinear balance threshold: there exists $s_0 \in (s^*, 3 / 20)$ at which $H(1, s_0) > 0$. -/
theorem exists_outlierRatio_gt_criticalOutlierRatio_balanceFun_one_pos :
    ∃ s₀ ∈ Ioo criticalOutlierRatio (3 / 20), 0 < balanceFun 1 s₀ := by
  have h1_mem : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h45_mem : (4 / 5 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  set c : ℝ := 31 / 20
  have hc : 0 < c := by norm_num [c]
  set s₀ : ℝ := 1 - aCDF 1 (c ^ 2)
  have hs_eq : s₀ = 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2) := by
    have hadd := absCorrGaussianProdCDF_add_setIntegral_Ioi h1_mem (sq_nonneg c)
    rw [p_setIntegral_aPDF_one_Ioi hc] at hadd; dsimp [s₀]; linarith
  have hs_pos : 0 < s₀ := by
    dsimp [s₀]; linarith [absCorrGaussianProdCDF_lt_one h1_mem (c ^ 2)]
  have hs_lt_one : s₀ < 1 := by
    dsimp [s₀]
    have hpos : 0 < aCDF 1 (c ^ 2) := by
      rw [← absCorrGaussianProdCDF_zero 1]
      exact strictMonoOn_absCorrGaussianProdCDF h1_mem
        (mem_Ici.mpr le_rfl) (mem_Ici.mpr (sq_nonneg c)) (sq_pos_of_pos hc)
    linarith
  have hs_oo : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨hs_pos, hs_lt_one⟩
  have hq : aQnt 1 (1 - s₀) = c ^ 2 := by
    dsimp [s₀]; rw [sub_sub_cancel, absCorrGaussianProdQuantile_cdf h1_mem (sq_nonneg c)]
  have hphi := p_phi_31_20_bounds
  set r_up : ℝ := (c ^ 2 + 2) / (c ^ 3 + 3 * c)
  set r_lo : ℝ := (c ^ 3 + 5 * c) / (c ^ 4 + 6 * c ^ 2 + 3)
  have hs_up : s₀ ≤ 2 * r_up * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
    rw [hs_eq]
    calc 2 / sqrt (2 * π) * ∫ x in Ioi c, exp (-x ^ 2 / 2)
        ≤ 2 / sqrt (2 * π) * (r_up * exp (-c ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (p_gauss_tail_le hc) (by positivity)
      _ = 2 * r_up * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by ring
  have hs_lt_15 : s₀ < 3 / 20 := by
    have hcoef : 2 * r_up = 70440 / 66991 := by dsimp [r_up, c]; norm_num
    rw [hcoef] at hs_up; dsimp [c] at hs_up; linarith [hphi.2]
  have hH2_1_eq : bH2 1 s₀ =
      2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) := by
    rw [balanceH2_of_mem_Ioo 1 hs_oo, hq, p_setIntegral_mul_aPDF_one_Ioi hc, p_ibp_gauss_tail c]
  have hH2_1_lt_half : bH2 1 s₀ < 1 / 2 := by
    have hup := p_gauss_tail_le hc
    have h1 : bH2 1 s₀ ≤ 2 * (c + r_up) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by
      rw [hH2_1_eq]
      calc 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2))
          ≤ 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + r_up * exp (-c ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (c + r_up) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) := by ring
    have hcoef : 2 * (c + r_up) = 2781121 / 669910 := by dsimp [r_up, c]; norm_num
    rw [hcoef] at h1; dsimp [c] at h1; linarith [hphi.2]
  have hmom1 : (∫ z in Ioi (0 : ℝ), z * aPDF 1 z) = 1 := by
    rw [int_z_aPDF_nn (right_mem_Icc.mpr zero_le_one)]
    simp only [one_pow, sub_self, sqrt_zero, zero_add, one_mul, arcsin_one]
    field_simp [pi_pos.ne']
  have hb1_pos : 0 < balanceFun 1 s₀ := by
    rw [balanceFun_eq_sub_two_mul_balanceH2 h1_mem s₀, hmom1]; linarith
  have hH2_1_ge : 2 * (c + r_lo) * (exp (-c ^ 2 / 2) / sqrt (2 * π)) ≤ bH2 1 s₀ := by
    have hlo := p_gauss_tail_ge_cubic c
    rw [hH2_1_eq]
    calc 2 * (c + r_lo) * (exp (-c ^ 2 / 2) / sqrt (2 * π))
        = 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + r_lo * exp (-c ^ 2 / 2)) := by ring
      _ ≤ 2 / sqrt (2 * π) * (c * exp (-c ^ 2 / 2) + ∫ x in Ioi c, exp (-x ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hH2_45_gt : (4285 / 10000 : ℝ) < bH2 (4 / 5) s₀ := by
    have hcoup := p_balanceH2_four_fifths_ge (c := c) (s₀ := s₀) rfl hs_oo
    have hcoef_lo : 2 * (c + r_lo) = 151723951 / 37099210 := by dsimp [r_lo, c]; norm_num
    have hcoef_up : 2 * r_up = 70440 / 66991 := by dsimp [r_up, c]; norm_num
    rw [hcoef_lo] at hH2_1_ge; rw [hcoef_up] at hs_up
    dsimp [c] at hH2_1_ge hs_up
    linarith [hphi.1, hphi.2]
  have hmom45_lt : (∫ z in Ioi (0 : ℝ), z * aPDF (4 / 5) z) < 2 * (4285 / 10000 : ℝ) := by
    rw [int_z_aPDF_nn ⟨by norm_num, by norm_num⟩]
    have hsq45 : sqrt (1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
      rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [hsq45]
    have harcsin := p_arcsin_four_fifths_lt
    have hpi : (31415 / 10000 : ℝ) < π := by linarith [Real.pi_gt_d4]
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]; nlinarith
  have hb45_neg : bFun (4 / 5) s₀ < 0 := by
    rw [balanceFun_eq_sub_two_mul_balanceH2 h45_mem s₀]; linarith
  have hm_neg : mBFun s₀ < 0 := by
    have hle : mBFun s₀ ≤ sBFun (4 / 5) s₀ := by
      rw [minBalanceFun_def]
      exact csInf_le (bdd_sBFun s₀) ⟨4 / 5, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hs_neg : sBFun (4 / 5) s₀ < 0 := by
      rw [scaledBalanceFun_def]
      exact mul_neg_of_pos_of_neg (sqrt_pos.mpr (by positivity)) hb45_neg
    exact hle.trans_lt hs_neg
  have hc_lt_s₀ : cRatio < s₀ := by
    by_contra hle; push Not at hle
    have hge : 0 ≤ mBFun s₀ := by
      rw [← minBalanceFun_criticalOutlierRatio]
      exact antitoneOn_minBalanceFun ⟨hs_pos.le, hs_lt_one.le⟩ cRatio_Icc hle
    linarith
  exact ⟨s₀, ⟨hc_lt_s₀, hs_lt_15⟩, hb1_pos⟩

end Papers.arxiv_2311_13219
end

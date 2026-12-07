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

public import Mathlib.Probability.CDF
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2311_13219.GaussianProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Cumulative Distribution, Quantiles, and Balance Function for Correlated Gaussian Products

Asymptotic $\rho \to \pm 1$ density limits, cumulative distribution function $F_\rho$, quantile
function $F_\rho^{-1}$, partial moments $H_1(\rho, s)$ and $H_2(\rho, s)$, balance function
$H(\rho, s) = H_1(\rho, s) - H_2(\rho, s)$, scaled balance function
$\sqrt{2/(1+\rho^2)}\,H(\rho, s)$, and minimum balance function $\mathcal{H}^*(s)$ for products of
correlated standard Gaussian random variables under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_13219.corrGaussianProdPDF_neg_neg`,
  `Papers.arxiv_2311_13219.tendsto_corrGaussianProdPDF_nhdsLT_one`,
  `Papers.arxiv_2311_13219.tendsto_corrGaussianProdPDF_nhdsGT_neg_one`:
  joint sign-reflection symmetry and pointwise convergence of the correlated Gaussian product
  density to the $\chi^2(1)$ boundary densities as $\rho \to 1^-$ and $\rho \to (-1)^+$.
* `Papers.arxiv_2311_13219.absCorrGaussianProdCDF`,
  `Papers.arxiv_2311_13219.absCorrGaussianProdQuantile`:
  CDF $F_\rho(t) = \int_0^t f_\rho(z)\,dz$ and quantile $F_\rho^{-1}(p)$, bridged to
  `ProbabilityTheory.cdf` and `MeasureTheory.Measure.quantile` of
  `(bivariateStdGaussian ρ).map absCorrProdRV` via `cdf_map_absCorrProdRV` and
  `quantile_map_absCorrProdRV`.
* `Papers.arxiv_2311_13219.integral_indicator_Iic_absCorrProdRV`,
  `Papers.arxiv_2311_13219.integral_indicator_Ioi_absCorrProdRV`,
  `Papers.arxiv_2311_13219.integral_indicator_Ioi_one_absCorrProdRV`:
  pushforward indicator-moment and tail-probability identities for $|Z_\rho|$.
* `Papers.arxiv_2311_13219.balanceH1`, `Papers.arxiv_2311_13219.balanceH2`,
  `Papers.arxiv_2311_13219.balanceFun`, `Papers.arxiv_2311_13219.scaledBalanceFun`,
  `Papers.arxiv_2311_13219.minBalanceFun`:
  lower and upper partial moments, balance function, scaled balance function, and minimum balance
  function, together with strict monotonicity, difference bounds, and $1/2$-Hölder continuity of
  $s \mapsto H(\rho, s)$.

## Source correspondence

* Section 3.1 (Lemma 1, `Adversarial_PhaseLift.tex:359` asymptotic boundary limit, Definition 3
  at `Adversarial_PhaseLift.tex:408-414`, and Eq. (10) at `Adversarial_PhaseLift.tex:418`) of
  `arXiv:2311.13219v1`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2311_13219

local notation "μBiv" => bivariateStdGaussian
local notation "cPDF" => corrGaussianProdPDF
local notation "aPDF" => absCorrGaussianProdPDF
local notation "aPDF_nn" => absCorrGaussianProdPDF_nonneg
local notation "int_aPDF" => integral_absCorrGaussianProdPDF_Ioi
local notation "int_z_aPDF" => integral_mul_absCorrGaussianProdPDF_Ioi

/-! ### 1. Asymptotic Boundary Limits of the Product Density as $\rho \to \pm 1$ -/

@[simp, grind =] theorem corrGaussianProdPDF_neg_neg (ρ z : ℝ) :
    cPDF (-ρ) (-z) = cPDF ρ z := by
  rw [corrGaussianProdPDF_def, corrGaussianProdPDF_def]
  simp only [abs_neg, neg_sq, neg_eq_zero, neg_mul_neg]
  by_cases hρ : |ρ| < 1
  · simp [hρ]
  · simp only [hρ, ↓reduceIte, Left.neg_pos_iff, Left.neg_neg_iff]
    have hρ_ne : ρ ≠ 0 := by intro h0; simp [h0] at hρ
    rcases lt_or_gt_of_ne hρ_ne with hneg | hpos
    · have hn : ¬ 0 < ρ := not_lt.mpr hneg.le
      simp only [hneg, hn, ↓reduceIte]
      congr 1
      rw [show 2 * π * -z = -2 * π * z by ring, show -(-z) / 2 = z / 2 by ring]
    · have hn : ¬ ρ < 0 := not_lt.mpr hpos.le
      simp only [hpos, hn, ↓reduceIte]
      congr 1
      rw [show -2 * π * -z = 2 * π * z by ring, show -z / 2 = -z / 2 by rfl]

private lemma p_one_le_cosh (y : ℝ) : 1 ≤ cosh y := by
  rw [cosh_eq]
  have h1 : 0 ≤ (exp y - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ exp (-y) * (exp y - 1) ^ 2 := mul_nonneg (exp_nonneg _) h1
  have h3 : exp (-y) * (exp y - 1) ^ 2 = exp y + exp (-y) - 2 := by
    have he : exp (-y) * exp y = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    linear_combination (exp y - 2) * he
  linarith

private lemma p_sq_div_two_le_cosh_sub_one (y : ℝ) : y ^ 2 / 2 ≤ cosh y - 1 := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → t ^ 2 / 2 ≤ cosh t - 1 by
    have h := hnn |y| (abs_nonneg y)
    rwa [sq_abs, cosh_abs] at h
  intro t ht
  have hsinh_mono : MonotoneOn (fun x : ℝ ↦ sinh x - x) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
    · exact fun x _ ↦ ((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).differentiableAt
        |>.differentiableWithinAt
    · intro x _
      have hd : HasDerivAt (fun u : ℝ ↦ sinh u - u) (cosh x - 1) x :=
        (hasDerivAt_sinh x).sub (hasDerivAt_id' x)
      rw [hd.deriv]
      linarith [p_one_le_cosh x]
  have hsinh_ge : ∀ x : ℝ, 0 ≤ x → 0 ≤ sinh x - x := fun x hx ↦ by
    simpa using hsinh_mono (mem_Ici.mpr le_rfl) hx hx
  have hcosh_mono : MonotoneOn (fun x : ℝ ↦ cosh x - 1 - x ^ 2 / 2) (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) ?_ ?_
    · intro x _
      have hd : HasDerivAt (fun u : ℝ ↦ cosh u - 1 - u ^ 2 / 2) (sinh x - x) x := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
          (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by ring)
        exact ((hasDerivAt_cosh x).sub_const 1 |>.sub hsq)
      exact hd.differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hd : HasDerivAt (fun u : ℝ ↦ cosh u - 1 - u ^ 2 / 2) (sinh x - x) x := by
        have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
          (((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by ring)
        exact ((hasDerivAt_cosh x).sub_const 1 |>.sub hsq)
      rw [hd.deriv]
      exact hsinh_ge x hx.le
  have h0 := hcosh_mono (mem_Ici.mpr le_rfl) ht ht
  simp only [cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h0
  linarith

private lemma p_cosh_sub_one_le_of_le_half {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) :
    cosh y - 1 ≤ y ^ 2 / 2 + y ^ 3 := by
  have hexp_le : ∀ x ∈ Icc (0 : ℝ) (1 / 2), cosh x ≤ 2 := fun x hx ↦ by
    have h1 : 1 / 2 ≤ exp (-x) := by linarith [add_one_le_exp (-x), hx.2]
    have h2 : exp x ≤ 2 := by
      rw [← inv_inv (exp x), ← exp_neg]
      exact (inv_anti₀ (by norm_num) h1).trans_eq (by norm_num)
    have h3 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith [hx.1])
    rw [cosh_eq]; linarith
  have hA : AntitoneOn (fun x : ℝ ↦ sinh x - 2 * x) (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro x _
      exact ((hasDerivAt_sinh x).sub
        (((hasDerivAt_id' x).const_mul 2).congr_deriv (mul_one 2))).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have hd : HasDerivAt (fun u : ℝ ↦ sinh u - 2 * u) (cosh x - 2) x :=
        (hasDerivAt_sinh x).sub (((hasDerivAt_id' x).const_mul 2).congr_deriv (mul_one 2))
      rw [hd.deriv]; linarith [hexp_le x ⟨hx.1.le, hx.2.le⟩]
  have hsinh2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), sinh x ≤ 2 * x := fun x hx ↦ by
    have h := hA (left_mem_Icc.mpr (by norm_num)) hx hx.1
    simp only [sinh_zero, mul_zero, sub_self] at h; linarith
  have hB : AntitoneOn (fun x : ℝ ↦ cosh x - 1 - x ^ 2) (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro x _
      exact (((hasDerivAt_cosh x).sub_const 1).sub ((hasDerivAt_id' x).pow 2)).differentiableAt
        |>.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have hd : HasDerivAt (fun u : ℝ ↦ cosh u - 1 - u ^ 2) (sinh x - 2 * x) x :=
        ((hasDerivAt_cosh x).sub_const 1).sub
          (((hasDerivAt_id' x).pow 2).congr_deriv (by ring))
      rw [hd.deriv]; linarith [hsinh2 x ⟨hx.1.le, hx.2.le⟩]
  have hcosh_sq : ∀ x ∈ Icc (0 : ℝ) (1 / 2), cosh x - 1 ≤ 6 * x := fun x hx ↦ by
    have h := hB (left_mem_Icc.mpr (by norm_num)) hx hx.1
    simp only [cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h
    nlinarith [hx.1, hx.2]
  have hC : AntitoneOn (fun x : ℝ ↦ sinh x - x - 3 * x ^ 2) (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro x _
      exact (((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub
        (((hasDerivAt_id' x).pow 2).const_mul 3)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have hd : HasDerivAt (fun u : ℝ ↦ sinh u - u - 3 * u ^ 2) (cosh x - 1 - 6 * x) x :=
        ((hasDerivAt_sinh x).sub (hasDerivAt_id' x)).sub
          ((((hasDerivAt_id' x).pow 2).const_mul 3).congr_deriv (by ring))
      rw [hd.deriv]; linarith [hcosh_sq x ⟨hx.1.le, hx.2.le⟩]
  have hsinh_quad : ∀ x ∈ Icc (0 : ℝ) (1 / 2), sinh x - x ≤ 3 * x ^ 2 := fun x hx ↦ by
    have h := hC (left_mem_Icc.mpr (by norm_num)) hx hx.1
    simp only [sinh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] at h
    linarith
  have hD : AntitoneOn (fun x : ℝ ↦ cosh x - 1 - x ^ 2 / 2 - x ^ 3) (Icc 0 (1 / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (1 / 2)) (by fun_prop) ?_ ?_
    · intro x _
      exact ((((hasDerivAt_cosh x).sub_const 1).sub
        (((hasDerivAt_id' x).pow 2).div_const 2)).sub
        ((hasDerivAt_id' x).pow 3)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx
      have hd : HasDerivAt (fun u : ℝ ↦ cosh u - 1 - u ^ 2 / 2 - u ^ 3)
          (sinh x - x - 3 * x ^ 2) x :=
        (((hasDerivAt_cosh x).sub_const 1).sub
          ((((hasDerivAt_id' x).pow 2).div_const 2).congr_deriv (by ring))).sub
          (((hasDerivAt_id' x).pow 3).congr_deriv (by ring))
      rw [hd.deriv]; linarith [hsinh_quad x ⟨hx.1.le, hx.2.le⟩]
  have h := hD (left_mem_Icc.mpr (by norm_num)) ⟨hy0, hy⟩ hy0
  simp only [cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at h
  linarith

private lemma p_cPDF_eq_scaled_integral {ρ z : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hz : 0 < z) :
    cPDF ρ z = exp (-z / (1 + ρ)) * ((1 / π) *
      ∫ u in Ioi (0 : ℝ), exp (-z * (cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2))) := by
  have habs : |ρ| < 1 := by rwa [abs_of_pos hρ0]
  set ε : ℝ := 1 - ρ ^ 2
  have hε : 0 < ε := by dsimp [ε]; nlinarith [hρ0, hρ1]
  have hsε : 0 < sqrt ε := sqrt_pos.mpr hε
  rw [corrGaussianProdPDF_of_abs_lt_one_of_ne_zero habs hz.ne', abs_of_pos hz, besselK_zero_eq]
  have hexp_split : exp (ρ * z / ε) = exp (-z / (1 + ρ)) * exp (z / ε) := by
    rw [← exp_add]; congr 1
    have h1 : 1 + ρ ≠ 0 := by linarith
    have h2 : ε = (1 - ρ) * (1 + ρ) := by dsimp [ε]; ring
    rw [h2]
    have h3 : 1 - ρ ≠ 0 := by linarith
    field_simp [h1, h3]; ring
  have hchg : ∫ t in (fun u : ℝ ↦ sqrt ε * u) '' Ioi (0 : ℝ),
        exp (-z * (cosh t - 1) / ε) =
      ∫ u in Ioi (0 : ℝ), |sqrt ε| • exp (-z * (cosh (sqrt ε * u) - 1) / ε) :=
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun u _ ↦ (((hasDerivAt_id' u).const_mul (sqrt ε)).congr_deriv (mul_one _))
        |>.hasDerivWithinAt)
      (mul_right_injective₀ hsε.ne').injOn
      (fun t ↦ exp (-z * (cosh t - 1) / ε))
  have himg : (fun u : ℝ ↦ sqrt ε * u) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext t; simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, hut⟩ ↦ hut ▸ mul_pos hsε hu, fun ht ↦ ⟨t / sqrt ε, div_pos ht hsε, ?_⟩⟩
    exact mul_div_cancel₀ t hsε.ne'
  rw [himg] at hchg
  have hpull : exp (z / ε) * ∫ t in Ioi (0 : ℝ), exp (-(z / ε) * cosh t) =
      ∫ t in Ioi (0 : ℝ), exp (-z * (cosh t - 1) / ε) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [← exp_add]; congr 1; field_simp [hε.ne']; ring
  have hrhs_int : ∫ u in Ioi (0 : ℝ), |sqrt ε| • exp (-z * (cosh (sqrt ε * u) - 1) / ε) =
      sqrt ε * ∫ u in Ioi (0 : ℝ), exp (-z * (cosh (sqrt ε * u) - 1) / ε) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [smul_eq_mul, abs_of_pos hsε]
  calc (1 / (π * sqrt ε)) * exp (ρ * z / ε) * ∫ t in Ioi (0 : ℝ), exp (-(z / ε) * cosh t)
      = exp (-z / (1 + ρ)) * ((1 / (π * sqrt ε)) *
          (exp (z / ε) * ∫ t in Ioi (0 : ℝ), exp (-(z / ε) * cosh t))) := by
          rw [hexp_split]; ring
    _ = exp (-z / (1 + ρ)) * ((1 / (π * sqrt ε)) *
          (sqrt ε * ∫ u in Ioi (0 : ℝ), exp (-z * (cosh (sqrt ε * u) - 1) / ε))) := by
          rw [hpull, hchg, hrhs_int]
    _ = exp (-z / (1 + ρ)) * ((1 / π) *
          ∫ u in Ioi (0 : ℝ), exp (-z * (cosh (sqrt ε * u) - 1) / ε)) := by
          congr 1; field_simp [pi_pos.ne', hsε.ne']

/-- Pointwise left-hand limit of the correlated Gaussian product density at $\rho = 1$: for every
$z \ne 0$, $\lim_{\rho \to 1^-} f_{Z_\rho}(z) = f_{Z_1}(z)$. -/
theorem tendsto_corrGaussianProdPDF_nhdsLT_one {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ρ ↦ corrGaussianProdPDF ρ z) (𝓝[<] 1) (𝓝 (corrGaussianProdPDF 1 z)) := by
  have hev_pos : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hev_lt : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ < 1 := self_mem_nhdsWithin
  have hev_Ioo : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := hev_pos.and hev_lt
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · rw [corrGaussianProdPDF_one, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hz_neg.le h).elim]
    have hupper_lim : Tendsto (fun ρ : ℝ ↦ (sqrt 2 / sqrt (-z)) * ((1 - ρ) / (-z)))
        (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun ρ : ℝ ↦ (sqrt 2 / sqrt (-z)) * ((1 - ρ) / (-z))) := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
      (Eventually.of_forall fun ρ ↦ corrGaussianProdPDF_nonneg ρ z) ?_
    filter_upwards [hev_Ioo] with ρ ⟨hρ0, hρ1⟩
    have habs : |ρ| < 1 := by rwa [abs_of_pos hρ0]
    have hε : 0 < 1 - ρ ^ 2 := by nlinarith
    have hnz : 0 < -z := neg_pos.mpr hz_neg
    rw [corrGaussianProdPDF_of_abs_lt_one_of_ne_zero habs hz_neg.ne, abs_of_neg hz_neg]
    have hK := besselK_zero_le_sqrt_two_mul_pi_div_sqrt_mul_exp_neg (div_pos hnz hε)
    have h1 := mul_le_mul_of_nonneg_left hK
      (by positivity : 0 ≤ (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)))
    have hfac : (1 / (π * sqrt (1 - ρ ^ 2))) * (sqrt 2 * π / sqrt (-z / (1 - ρ ^ 2))) =
        sqrt 2 / sqrt (-z) := by
      rw [sqrt_div hnz.le]
      have hpi : π ≠ 0 := pi_pos.ne'
      have hsε : sqrt (1 - ρ ^ 2) ≠ 0 := (sqrt_pos.mpr hε).ne'
      have hsz : sqrt (-z) ≠ 0 := (sqrt_pos.mpr hnz).ne'
      field_simp [hpi, hsε, hsz]
    have hexp_prod : exp (ρ * z / (1 - ρ ^ 2)) * exp (-(-z / (1 - ρ ^ 2))) =
        exp (-((-z) / (1 - ρ))) := by
      rw [← exp_add]; congr 1
      have h2 : 1 - ρ ^ 2 = (1 - ρ) * (1 + ρ) := by ring
      have hne1 : 1 - ρ ≠ 0 := by linarith
      have hne2 : 1 + ρ ≠ 0 := by linarith
      rw [h2]; field_simp [hne1, hne2]; ring
    have hexp_le : exp (-((-z) / (1 - ρ))) ≤ (1 - ρ) / (-z) := by
      have hpos_q : 0 < (-z) / (1 - ρ) := div_pos hnz (by linarith)
      rw [exp_neg]
      have hle : (-z) / (1 - ρ) ≤ exp ((-z) / (1 - ρ)) := by
        linarith [add_one_le_exp ((-z) / (1 - ρ))]
      exact (inv_anti₀ hpos_q hle).trans_eq (inv_div (-z) (1 - ρ))
    calc (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)) *
            besselK 0 (-z / (1 - ρ ^ 2))
        ≤ (1 / (π * sqrt (1 - ρ ^ 2))) * exp (ρ * z / (1 - ρ ^ 2)) *
            ((sqrt 2 * π / sqrt (-z / (1 - ρ ^ 2))) * exp (-(-z / (1 - ρ ^ 2)))) := h1
      _ = (sqrt 2 / sqrt (-z)) *
            (exp (ρ * z / (1 - ρ ^ 2)) * exp (-(-z / (1 - ρ ^ 2)))) := by
            rw [← hfac]; ring
      _ = (sqrt 2 / sqrt (-z)) * exp (-((-z) / (1 - ρ))) := by rw [hexp_prod]
      _ ≤ (sqrt 2 / sqrt (-z)) * ((1 - ρ) / (-z)) :=
            mul_le_mul_of_nonneg_left hexp_le (by positivity)
  · rw [corrGaussianProdPDF_one, ite_eq_left_iff.mpr fun h ↦ (h hz_pos).elim]
    let μ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ → ℝ → ℝ := fun ρ u ↦ exp (-z * (cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2))
    let g : ℝ → ℝ := fun u ↦ exp (-(z / 2) * u ^ 2)
    have hg_int : Integrable g μ :=
      (integrable_exp_neg_mul_sq (half_pos hz_pos)).integrableOn
    have hint_lim : Tendsto (fun ρ ↦ ∫ u, F ρ u ∂μ) (𝓝[<] 1) (𝓝 (∫ u, g u ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg_int ?_
      · exact Eventually.of_forall fun ρ ↦ (by fun_prop : Continuous (F ρ)).aestronglyMeasurable
      · filter_upwards [hev_Ioo] with ρ ⟨hρ0, hρ1⟩
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
        dsimp only [F, g]
        rw [Real.norm_of_nonneg (exp_nonneg _)]
        refine exp_le_exp.mpr ?_
        have hε : 0 < 1 - ρ ^ 2 := by nlinarith
        have h1 := p_sq_div_two_le_cosh_sub_one (sqrt (1 - ρ ^ 2) * u)
        rw [mul_pow, sq_sqrt hε.le] at h1
        have h2 : u ^ 2 / 2 ≤ (cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2) := by
          rw [le_div_iff₀ hε]; linarith
        have h3 := mul_le_mul_of_nonneg_left h2 hz_pos.le
        have h4 : -(z / 2) * u ^ 2 = -(z * (u ^ 2 / 2)) := by ring
        have h5 : -z * (cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2) =
            -(z * ((cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2))) := by ring
        linarith
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
        dsimp only [F, g]
        have hs_lim : Tendsto (fun ρ : ℝ ↦ sqrt (1 - ρ ^ 2) * u) (𝓝[<] 1) (𝓝 0) := by
          have hc : Continuous (fun ρ : ℝ ↦ sqrt (1 - ρ ^ 2) * u) := by fun_prop
          simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
        have hev_half : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), sqrt (1 - ρ ^ 2) * u < 1 / 2 :=
          hs_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        have hq_lim : Tendsto (fun ρ : ℝ ↦ (cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2))
            (𝓝[<] 1) (𝓝 (u ^ 2 / 2)) := by
          have hup_lim : Tendsto (fun ρ : ℝ ↦ u ^ 2 / 2 + sqrt (1 - ρ ^ 2) * u ^ 3)
              (𝓝[<] 1) (𝓝 (u ^ 2 / 2)) := by
            have hc : Continuous (fun ρ : ℝ ↦ u ^ 2 / 2 + sqrt (1 - ρ ^ 2) * u ^ 3) := by
              fun_prop
            simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_lim ?_ ?_
          · filter_upwards [hev_Ioo] with ρ ⟨hρ0, hρ1⟩
            have hε : 0 < 1 - ρ ^ 2 := by nlinarith
            have h1 := p_sq_div_two_le_cosh_sub_one (sqrt (1 - ρ ^ 2) * u)
            rw [mul_pow, sq_sqrt hε.le] at h1
            rw [le_div_iff₀ hε]; linarith
          · filter_upwards [hev_Ioo, hev_half] with ρ ⟨hρ0, hρ1⟩ hhalf
            have hε : 0 < 1 - ρ ^ 2 := by nlinarith
            have hy0 : 0 ≤ sqrt (1 - ρ ^ 2) * u := mul_nonneg (sqrt_nonneg _) hu.le
            have h1 := p_cosh_sub_one_le_of_le_half hy0 hhalf.le
            rw [div_le_iff₀ hε]
            have hcube : (sqrt (1 - ρ ^ 2) * u) ^ 3 =
                (sqrt (1 - ρ ^ 2) * u ^ 3) * (1 - ρ ^ 2) := by
              have hsq : sqrt (1 - ρ ^ 2) * sqrt (1 - ρ ^ 2) = 1 - ρ ^ 2 := mul_self_sqrt hε.le
              calc (sqrt (1 - ρ ^ 2) * u) ^ 3
                  = (sqrt (1 - ρ ^ 2) * sqrt (1 - ρ ^ 2)) * sqrt (1 - ρ ^ 2) * u ^ 3 := by ring
                _ = (sqrt (1 - ρ ^ 2) * u ^ 3) * (1 - ρ ^ 2) := by rw [hsq]; ring
            have hsq2 : (sqrt (1 - ρ ^ 2) * u) ^ 2 / 2 = (u ^ 2 / 2) * (1 - ρ ^ 2) := by
              rw [mul_pow, sq_sqrt hε.le]; ring
            linarith
        have hexp_arg : Tendsto
            (fun ρ : ℝ ↦ -z * ((cosh (sqrt (1 - ρ ^ 2) * u) - 1) / (1 - ρ ^ 2)))
            (𝓝[<] 1) (𝓝 (-(z / 2) * u ^ 2)) := by
          have hmul := hq_lim.const_mul (-z)
          rwa [show -z * (u ^ 2 / 2) = -(z / 2) * u ^ 2 by ring] at hmul
        exact ((continuous_exp.tendsto _).comp hexp_arg).congr fun ρ ↦ by
          dsimp only [Function.comp_apply]; congr 1; ring
    have hexp_pre : Tendsto (fun ρ : ℝ ↦ exp (-z / (1 + ρ))) (𝓝[<] 1) (𝓝 (exp (-z / 2))) := by
      have hc : ContinuousAt (fun ρ : ℝ ↦ exp (-z / (1 + ρ))) 1 :=
        continuous_exp.continuousAt.comp
          (continuousAt_const.div (continuousAt_const.add continuousAt_id) (by norm_num))
      simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hprod := hexp_pre.mul (hint_lim.const_mul (1 / π))
    have hgauss : ∫ u, g u ∂μ = sqrt (π / (z / 2)) / 2 := integral_gaussian_Ioi (z / 2)
    have hval : exp (-z / 2) * ((1 / π) * (∫ u, g u ∂μ)) =
        (1 / sqrt (2 * π * z)) * exp (-z / 2) := by
      rw [hgauss, show π / (z / 2) = (2 * π) / z by ring, sqrt_div (by positivity : 0 ≤ 2 * π),
        sqrt_mul (by positivity : 0 ≤ 2 * π)]
      have hpi : π ≠ 0 := pi_pos.ne'
      have hs2pi : sqrt (2 * π) ≠ 0 := (sqrt_pos.mpr (by positivity)).ne'
      have hsz : sqrt z ≠ 0 := (sqrt_pos.mpr hz_pos).ne'
      field_simp [hpi, hs2pi, hsz]
      rw [sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * π)]
    rw [hval] at hprod
    exact hprod.congr' (hev_Ioo.mono fun ρ ⟨hρ0, hρ1⟩ ↦
      (p_cPDF_eq_scaled_integral hρ0 hρ1 hz_pos).symm)

/-- Pointwise right-hand limit of the correlated Gaussian product density at $\rho = -1$: for every
$z \ne 0$, $\lim_{\rho \to (-1)^+} f_{Z_\rho}(z) = f_{Z_{-1}}(z)$. -/
theorem tendsto_corrGaussianProdPDF_nhdsGT_neg_one {z : ℝ} (hz : z ≠ 0) :
    Tendsto (fun ρ ↦ corrGaussianProdPDF ρ z) (𝓝[>] (-1)) (𝓝 (corrGaussianProdPDF (-1) z)) := by
  have hneg_map : Tendsto (fun ρ : ℝ ↦ -ρ) (𝓝[>] (-1)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ρ (hρ : -1 < ρ)
      exact mem_Iio.mpr (by linarith)
  have h1 := (tendsto_corrGaussianProdPDF_nhdsLT_one (neg_ne_zero.mpr hz)).comp hneg_map
  have hlim_eq : cPDF 1 (-z) = cPDF (-1) z := by
    have hsymm := corrGaussianProdPDF_neg_neg 1 (-z)
    rw [neg_neg] at hsymm
    exact hsymm.symm
  rw [hlim_eq] at h1
  exact h1.congr fun ρ ↦ corrGaussianProdPDF_neg_neg ρ z

/-! ### 2. Cumulative Distribution Function $F_\rho$ and Quantile Function $F_\rho^{-1}$ -/

/-- Cumulative distribution function $F_\rho(t) = \int_0^t f_\rho(z)\,dz$ of $|Z_\rho| = |X Y|$. -/
def absCorrGaussianProdCDF (ρ t : ℝ) : ℝ := ∫ z in Ioc 0 t, aPDF ρ z
local notation "aCDF" => absCorrGaussianProdCDF

theorem absCorrGaussianProdCDF_def (ρ t : ℝ) :
    absCorrGaussianProdCDF ρ t = ∫ z in Ioc 0 t, absCorrGaussianProdPDF ρ z := by rfl

@[simp, grind =] theorem absCorrGaussianProdCDF_neg_left (ρ t : ℝ) :
    aCDF (-ρ) t = aCDF ρ t := by
  simp [absCorrGaussianProdCDF_def]

/-- Vanishing of $F_\rho(t)$ for $t \le 0$. -/
@[grind =] theorem absCorrGaussianProdCDF_of_nonpos (ρ : ℝ) {t : ℝ} (ht : t ≤ 0) :
    aCDF ρ t = 0 := by
  rw [absCorrGaussianProdCDF_def, Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
local notation "aCDF_np" => absCorrGaussianProdCDF_of_nonpos

@[simp, grind =] theorem absCorrGaussianProdCDF_zero (ρ : ℝ) : aCDF ρ 0 = 0 :=
  aCDF_np ρ le_rfl

/-- Integrability of the folded product density on $(0, t]$ for $\rho \in [-1, 1]$. -/
theorem integrableOn_absCorrGaussianProdPDF_Ioc {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    IntegrableOn (aPDF ρ) (Ioc 0 t) :=
  (int_aPDF hρ).2.mono_set Ioc_subset_Ioi_self

/-- Nonnegativity of $F_\rho(t)$ for all $\rho, t \in \mathbb{R}$. -/
theorem absCorrGaussianProdCDF_nonneg (ρ t : ℝ) : 0 ≤ aCDF ρ t :=
  setIntegral_nonneg measurableSet_Ioc fun z _ ↦ aPDF_nn ρ z

private lemma p_disj_Ioc (a b c : ℝ) : Disjoint (Ioc a b) (Ioc b c) := by
  rw [disjoint_iff_inter_eq_empty]
  ext x; simp only [mem_inter_iff, mem_Ioc, mem_empty_iff_false, iff_false]
  rintro ⟨⟨_, h1⟩, ⟨h2, _⟩⟩; linarith

/-- Interval increment identity $F_\rho(b) - F_\rho(a) = \int_a^b f_\rho(z)\,dz$ for
$0 \le a \le b$. -/
theorem absCorrGaussianProdCDF_sub_eq_setIntegral {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) : aCDF ρ b - aCDF ρ a = ∫ z in Ioc a b, aPDF ρ z := by
  rw [absCorrGaussianProdCDF_def, absCorrGaussianProdCDF_def, ← Ioc_union_Ioc_eq_Ioc ha hab,
    setIntegral_union (p_disj_Ioc 0 a b) measurableSet_Ioc
      (integrableOn_absCorrGaussianProdPDF_Ioc hρ a)
      ((int_aPDF hρ).2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))),
    add_sub_cancel_left]
local notation "aCDF_sub" => absCorrGaussianProdCDF_sub_eq_setIntegral

/-- Monotonicity of $t \mapsto F_\rho(t)$ on $\mathbb{R}$ for $\rho \in [-1, 1]$. -/
theorem monotone_absCorrGaussianProdCDF {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Monotone (aCDF ρ) := by
  intro a b hab
  rcases le_or_gt b 0 with hb | hb
  · rw [aCDF_np ρ (hab.trans hb), aCDF_np ρ hb]
  · rcases le_or_gt a 0 with ha | ha
    · rw [aCDF_np ρ ha]; exact absCorrGaussianProdCDF_nonneg ρ b
    · rw [← sub_nonneg, aCDF_sub hρ ha.le hab]
      exact setIntegral_nonneg measurableSet_Ioc fun z _ ↦ aPDF_nn ρ z

/-- Strict monotonicity of $t \mapsto F_\rho(t)$ on $[0, \infty)$ for $\rho \in [-1, 1]$. -/
theorem strictMonoOn_absCorrGaussianProdCDF {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    StrictMonoOn (aCDF ρ) (Ici 0) := by
  intro a (ha : 0 ≤ a) b _ hab
  rw [← sub_pos, aCDF_sub hρ ha hab.le]
  have hint : IntegrableOn (aPDF ρ) (Ioc a b) :=
    (int_aPDF hρ).2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z ↦ aPDF_nn ρ z) hint]
  have hsupp : Function.support (aPDF ρ) ∩ Ioc a b = Ioc a b :=
    inter_eq_self_of_subset_right fun z hz ↦ (absCorrGaussianProdPDF_pos ρ (ha.trans_lt hz.1)).ne'
  rw [hsupp, Real.volume_Ioc]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- Complementary tail identity $F_\rho(t) + \int_t^\infty f_\rho(z)\,dz = 1$ for $t \ge 0$. -/
theorem absCorrGaussianProdCDF_add_setIntegral_Ioi {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) : aCDF ρ t + ∫ z in Ioi t, aPDF ρ z = 1 := by
  rw [absCorrGaussianProdCDF_def, ← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_absCorrGaussianProdPDF_Ioc hρ t) ((int_aPDF hρ).2.mono_set (Ioi_subset_Ioi ht)),
    Ioc_union_Ioi_eq_Ioi ht]
  exact (int_aPDF hρ).1

/-- Strict upper bound $F_\rho(t) < 1$ for every finite threshold $t \in \mathbb{R}$. -/
theorem absCorrGaussianProdCDF_lt_one {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    aCDF ρ t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [aCDF_np ρ ht]; exact zero_lt_one
  · have h2 : aCDF ρ t < aCDF ρ (t + 1) :=
      strictMonoOn_absCorrGaussianProdCDF hρ (mem_Ici.mpr ht.le)
        (mem_Ici.mpr (by linarith)) (by linarith)
    have h3 : aCDF ρ (t + 1) ≤ 1 := by
      have := absCorrGaussianProdCDF_add_setIntegral_Ioi hρ (show 0 ≤ t + 1 by linarith)
      have hnn : 0 ≤ ∫ z in Ioi (t + 1), aPDF ρ z :=
        setIntegral_nonneg measurableSet_Ioi fun z _ ↦ aPDF_nn ρ z
      linarith
    exact h2.trans_le h3

/-- Upper bound $F_\rho(t) \le 1$ for $\rho \in [-1, 1]$ and $t \in \mathbb{R}$. -/
theorem absCorrGaussianProdCDF_le_one {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    aCDF ρ t ≤ 1 :=
  (absCorrGaussianProdCDF_lt_one hρ t).le

/-- Uniform square-root increment bound $F_\rho(b) - F_\rho(a) \le 4\sqrt{2}(\sqrt{b} - \sqrt{a})$
for $0 \le a \le b$. -/
theorem absCorrGaussianProdCDF_sub_le_four_sqrt_two_mul_sqrt_sub {ρ a b : ℝ}
    (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ha : 0 ≤ a) (hab : a ≤ b) :
    aCDF ρ b - aCDF ρ a ≤ 4 * sqrt 2 * (sqrt b - sqrt a) := by
  rw [aCDF_sub hρ ha hab]
  have hcongr : ∫ z in Ioc a b, (2 * sqrt 2 / sqrt z) =
      (2 * sqrt 2) * ∫ z in a..b, z ^ (-(1 / 2) : ℝ) := by
    rw [intervalIntegral.integral_of_le hab, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ ?_
    have hz0 : 0 < z := ha.trans_lt hz.1
    rw [Real.rpow_neg hz0.le, ← sqrt_eq_rpow, div_eq_mul_inv]
  have hint_rpow : IntervalIntegrable (fun z : ℝ ↦ z ^ (-(1 / 2) : ℝ)) volume a b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint_rhs : IntegrableOn (fun z : ℝ ↦ 2 * sqrt 2 / sqrt z) (Ioc a b) := by
    have h1 : IntegrableOn (fun z : ℝ ↦ (2 * sqrt 2) * z ^ (-(1 / 2) : ℝ)) (Ioc a b) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_rpow).const_mul (2 * sqrt 2)
    refine h1.congr_fun (fun z hz ↦ ?_) measurableSet_Ioc
    dsimp only; have hz0 : 0 < z := ha.trans_lt hz.1
    rw [Real.rpow_neg hz0.le, ← sqrt_eq_rpow, div_eq_mul_inv]
  have hint_lhs : IntegrableOn (aPDF ρ) (Ioc a b) :=
    (int_aPDF hρ).2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi ha))
  have hmono : ∫ z in Ioc a b, aPDF ρ z ≤ ∫ z in Ioc a b, (2 * sqrt 2 / sqrt z) :=
    setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioc fun z hz ↦
      absCorrGaussianProdPDF_le_two_sqrt_two_div_sqrt hρ (ha.trans_lt hz.1)
  rw [hcongr, integral_rpow (Or.inl (by norm_num)),
    show -(1 / 2 : ℝ) + 1 = 1 / 2 by ring, ← sqrt_eq_rpow, ← sqrt_eq_rpow] at hmono
  linarith

/-- Near-zero square-root bound $F_\rho(t) \le 4\sqrt{2}\sqrt{t}$ for $t \ge 0$. -/
theorem absCorrGaussianProdCDF_le_four_sqrt_two_mul_sqrt {ρ t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) : absCorrGaussianProdCDF ρ t ≤ 4 * sqrt 2 * sqrt t := by
  simpa using absCorrGaussianProdCDF_sub_le_four_sqrt_two_mul_sqrt_sub hρ le_rfl ht

/-- Continuity of $t \mapsto F_\rho(t)$ on $\mathbb{R}$ for $\rho \in [-1, 1]$. -/
theorem continuous_absCorrGaussianProdCDF {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Continuous (aCDF ρ) := by
  have hg : Continuous (fun t : ℝ ↦ 4 * sqrt 2 * sqrt (max t 0)) := by fun_prop
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff]; intro ε hε
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := t₀)) ε hε
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have h1 := hδg ht; rw [Real.dist_eq] at h1 ⊢
  have hmax_eq : ∀ u : ℝ, aCDF ρ u = aCDF ρ (max u 0) := by
    intro u; rcases le_or_gt u 0 with hu | hu
    · rw [max_eq_right hu, aCDF_np ρ hu, absCorrGaussianProdCDF_zero]
    · rw [max_eq_left hu.le]
  have hdiff : |aCDF ρ t - aCDF ρ t₀| ≤
      |4 * sqrt 2 * sqrt (max t 0) - 4 * sqrt 2 * sqrt (max t₀ 0)| := by
    rw [hmax_eq t, hmax_eq t₀]
    rcases le_total (max t 0) (max t₀ 0) with hle | hle
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (monotone_absCorrGaussianProdCDF hρ hle)),
        abs_sub_comm (4 * sqrt 2 * sqrt (max t 0)), ← mul_sub,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (sqrt_le_sqrt hle)))]
      exact absCorrGaussianProdCDF_sub_le_four_sqrt_two_mul_sqrt_sub hρ (le_max_right t 0) hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (monotone_absCorrGaussianProdCDF hρ hle)), ← mul_sub,
        abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr (sqrt_le_sqrt hle)))]
      exact absCorrGaussianProdCDF_sub_le_four_sqrt_two_mul_sqrt_sub hρ (le_max_right t₀ 0) hle
  exact hdiff.trans_lt h1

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

/-- Uniform first-moment bound $\int_0^\infty z f_\rho(z)\,dz \le 1$ for $\rho \in [-1, 1]$. -/
theorem integral_mul_absCorrGaussianProdPDF_Ioi_le_one {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (∫ z in Ioi (0 : ℝ), z * aPDF ρ z) ≤ 1 := by
  rw [(int_z_aPDF hρ).1, ← sq_abs ρ]
  have hu : |ρ| ∈ Icc (0 : ℝ) 1 := ⟨abs_nonneg ρ, abs_le.mpr ⟨hρ.1, hρ.2⟩⟩
  let φ : ℝ → ℝ := fun x ↦ sqrt (1 - x ^ 2) + x * arcsin x
  have hmono : MonotoneOn φ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) (by fun_prop) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx ↦ (p_deriv_mom hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro x hx; rw [(p_deriv_mom hx).deriv]; exact arcsin_nonneg.mpr hx.1.le
  have hle1 : φ |ρ| ≤ φ 1 := hmono hu (right_mem_Icc.mpr zero_le_one) hu.2
  have hφ1 : φ 1 = π / 2 := by simp [φ, arcsin_one]
  rw [hφ1] at hle1
  have := mul_le_mul_of_nonneg_left hle1 (div_nonneg zero_le_two pi_pos.le)
  have hcancel : (2 / π) * (π / 2) = 1 := by field_simp [pi_pos.ne']
  linarith

/-- Lower tail-moment inequality $t (1 - F_\rho(t)) \le \int_t^\infty z f_\rho(z)\,dz$ for
$t \ge 0$. -/
theorem mul_one_sub_absCorrGaussianProdCDF_le {ρ t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ht : 0 ≤ t) :
    t * (1 - aCDF ρ t) ≤ ∫ z in Ioi t, z * aPDF ρ z := by
  have h1 : 1 - aCDF ρ t = ∫ z in Ioi t, aPDF ρ z := by
    linarith [absCorrGaussianProdCDF_add_setIntegral_Ioi hρ ht]
  rw [h1, ← integral_const_mul]
  exact setIntegral_mono_on (((int_aPDF hρ).2.mono_set (Ioi_subset_Ioi ht)).const_mul t)
    ((int_z_aPDF hρ).2.mono_set (Ioi_subset_Ioi ht)) measurableSet_Ioi
    fun z (hz : t < z) ↦ mul_le_mul_of_nonneg_right hz.le (aPDF_nn ρ z)

/-- Markov tail bound $1 - F_\rho(t) \le t^{-1}$ for $\rho \in [-1, 1]$ and $t > 0$. -/
theorem one_sub_absCorrGaussianProdCDF_le_inv {ρ t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ht : 0 < t) :
    1 - aCDF ρ t ≤ t⁻¹ := by
  rw [← one_div, le_div_iff₀' ht]
  have h1 := mul_one_sub_absCorrGaussianProdCDF_le hρ ht.le
  have h2 : ∫ z in Ioi t, z * aPDF ρ z ≤ ∫ z in Ioi (0 : ℝ), z * aPDF ρ z :=
    setIntegral_mono_set (int_z_aPDF hρ).2
      (Eventually.of_forall fun z ↦ by
        rcases le_or_gt z 0 with hz | hz
        · simp [hz]
        · exact mul_nonneg hz.le (aPDF_nn ρ z))
      (Eventually.of_forall fun z (hz : t < z) ↦ ht.trans hz)
  exact (h1.trans h2).trans (integral_mul_absCorrGaussianProdPDF_Ioi_le_one hρ)

/-- Right-tail normalization $\lim_{t \to \infty} F_\rho(t) = 1$ for $\rho \in [-1, 1]$. -/
theorem tendsto_absCorrGaussianProdCDF_atTop {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    Tendsto (aCDF ρ) atTop (𝓝 1) := by
  have hsub : Tendsto (fun t : ℝ ↦ 1 - aCDF ρ t) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun t ↦ sub_nonneg.mpr
      (absCorrGaussianProdCDF_le_one hρ t)) ?_ tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact one_sub_absCorrGaussianProdCDF_le_inv hρ ht
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hsub
  rw [sub_zero] at h1
  exact h1.congr fun t ↦ by ring

/-- Quantile function (inverse CDF) of $|Z_\rho|$ on $[0, 1)$. -/
def absCorrGaussianProdQuantile (ρ p : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ p ≤ aCDF ρ t}
local notation "aQnt" => absCorrGaussianProdQuantile

theorem absCorrGaussianProdQuantile_def (ρ p : ℝ) :
    absCorrGaussianProdQuantile ρ p =
      sInf {t : ℝ | 0 ≤ t ∧ p ≤ absCorrGaussianProdCDF ρ t} := by rfl

@[simp, grind =] theorem absCorrGaussianProdQuantile_neg_left (ρ p : ℝ) :
    aQnt (-ρ) p = aQnt ρ p := by
  simp [absCorrGaussianProdQuantile_def]

/-- Nonnegativity of $F_\rho^{-1}(p)$ for all $\rho, p \in \mathbb{R}$. -/
theorem absCorrGaussianProdQuantile_nonneg (ρ p : ℝ) :
    0 ≤ absCorrGaussianProdQuantile ρ p :=
  Real.sInf_nonneg fun _ ht ↦ ht.1
local notation "aQnt_nn" => absCorrGaussianProdQuantile_nonneg

/-- Vanishing of $F_\rho^{-1}(p)$ for $p \le 0$. -/
theorem absCorrGaussianProdQuantile_of_nonpos (ρ : ℝ) {p : ℝ} (hp : p ≤ 0) : aQnt ρ p = 0 := by
  rw [absCorrGaussianProdQuantile_def]
  have hset : {t : ℝ | 0 ≤ t ∧ p ≤ aCDF ρ t} = Ici 0 := by
    ext t; simp only [mem_ofPred_eq, mem_Ici, and_iff_left_iff_imp]
    intro _; exact hp.trans (absCorrGaussianProdCDF_nonneg ρ t)
  rw [hset, csInf_Ici]

@[simp, grind =] theorem absCorrGaussianProdQuantile_zero (ρ : ℝ) : aQnt ρ 0 = 0 :=
  absCorrGaussianProdQuantile_of_nonpos ρ le_rfl

private lemma p_exists_cdf {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hp : p ∈ Ico (0 : ℝ) 1) :
    ∃ t ≥ 0, aCDF ρ t = p := by
  set T : ℝ := (1 - p)⁻¹
  have hT_pos : 0 < T := inv_pos.mpr (sub_pos.mpr hp.2)
  have hFT : p ≤ aCDF ρ T := by
    have h1 := one_sub_absCorrGaussianProdCDF_le_inv hρ hT_pos
    rw [inv_inv] at h1; linarith
  rcases intermediate_value_Icc hT_pos.le (continuous_absCorrGaussianProdCDF hρ).continuousOn
    ⟨by rw [absCorrGaussianProdCDF_zero]; exact hp.1, hFT⟩ with ⟨t, ht, hft⟩
  exact ⟨t, ht.1, hft⟩

private lemma p_quant_Ici {ρ p t₀ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (ht₀ : 0 ≤ t₀)
    (hft₀ : aCDF ρ t₀ = p) : {t : ℝ | 0 ≤ t ∧ p ≤ aCDF ρ t} = Ici t₀ := by
  ext t; simp only [mem_ofPred_eq, mem_Ici]; rw [← hft₀]
  refine ⟨fun ⟨ht, hle⟩ ↦ ?_, fun hle ↦ ⟨ht₀.trans hle, monotone_absCorrGaussianProdCDF hρ hle⟩⟩
  by_contra hlt; push Not at hlt
  linarith [strictMonoOn_absCorrGaussianProdCDF hρ (mem_Ici.mpr ht) (mem_Ici.mpr ht₀) hlt]

@[simp, grind =] theorem absCorrGaussianProdCDF_quantile {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ico (0 : ℝ) 1) : aCDF ρ (aQnt ρ p) = p := by
  obtain ⟨t₀, ht₀, hft₀⟩ := p_exists_cdf hρ hp
  rw [absCorrGaussianProdQuantile_def, p_quant_Ici hρ ht₀ hft₀, csInf_Ici, hft₀]
local notation "aCDF_qnt" => absCorrGaussianProdCDF_quantile

@[simp, grind =] theorem absCorrGaussianProdQuantile_cdf {ρ t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) : aQnt ρ (aCDF ρ t) = t := by
  rw [absCorrGaussianProdQuantile_def, p_quant_Ici hρ ht rfl, csInf_Ici]

/-- Galois connection $F_\rho^{-1}(p) \le t \iff p \le F_\rho(t)$ for $p \in [0, 1)$ and
$t \ge 0$. -/
theorem absCorrGaussianProdQuantile_le_iff {ρ p t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ico (0 : ℝ) 1) (ht : 0 ≤ t) : aQnt ρ p ≤ t ↔ p ≤ aCDF ρ t := by
  obtain ⟨t₀, ht₀, hft₀⟩ := p_exists_cdf hρ hp
  have hq : aQnt ρ p = t₀ := by
    rw [absCorrGaussianProdQuantile_def, p_quant_Ici hρ ht₀ hft₀, csInf_Ici]
  rw [hq, ← mem_Ici, ← p_quant_Ici hρ ht₀ hft₀, mem_ofPred_eq, and_iff_right ht]

/-- Strict threshold characterization $t < F_\rho^{-1}(p) \iff F_\rho(t) < p$ for $p \in [0, 1)$
and $t \ge 0$. -/
theorem lt_absCorrGaussianProdQuantile_iff {ρ p t : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ico (0 : ℝ) 1) (ht : 0 ≤ t) :
    t < absCorrGaussianProdQuantile ρ p ↔ absCorrGaussianProdCDF ρ t < p := by
  rw [← not_le, absCorrGaussianProdQuantile_le_iff hρ hp ht, not_le]

/-- Strict positivity $0 < F_\rho^{-1}(p)$ for $\rho \in [-1, 1]$ and $p \in (0, 1)$. -/
theorem absCorrGaussianProdQuantile_pos {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ioo (0 : ℝ) 1) : 0 < aQnt ρ p := by
  rw [lt_absCorrGaussianProdQuantile_iff hρ ⟨hp.1.le, hp.2⟩ le_rfl, absCorrGaussianProdCDF_zero]
  exact hp.1

/-- Strict monotonicity of $p \mapsto F_\rho^{-1}(p)$ on $[0, 1)$. -/
theorem strictMonoOn_absCorrGaussianProdQuantile {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    StrictMonoOn (aQnt ρ) (Ico 0 1) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  rw [lt_absCorrGaussianProdQuantile_iff hρ hp₂ (aQnt_nn ρ p₁), aCDF_qnt hρ hp₁]
  exact hlt

/-- Monotonicity of $p \mapsto F_\rho^{-1}(p)$ on $[0, 1)$. -/
theorem monotoneOn_absCorrGaussianProdQuantile {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    MonotoneOn (aQnt ρ) (Ico 0 1) :=
  (strictMonoOn_absCorrGaussianProdQuantile hρ).monotoneOn

/-- Uniform quadratic lower bound $p^2 / 32 \le F_\rho^{-1}(p)$ for $p \in [0, 1)$. -/
theorem sq_div_thirty_two_le_absCorrGaussianProdQuantile {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ico (0 : ℝ) 1) : p ^ 2 / 32 ≤ aQnt ρ p := by
  set q : ℝ := aQnt ρ p
  have hq : 0 ≤ q := aQnt_nn ρ p
  have hle : p ≤ 4 * sqrt 2 * sqrt q := by
    have h1 := absCorrGaussianProdCDF_le_four_sqrt_two_mul_sqrt hρ hq
    rwa [aCDF_qnt hρ hp] at h1
  have hsq := sq_le_sq' (by linarith [hp.1]) hle
  rw [mul_pow, mul_pow, sq_sqrt two_pos.le, sq_sqrt hq] at hsq
  linarith

/-- Uniform reciprocal upper bound $F_\rho^{-1}(p) \le (1 - p)^{-1}$ for $p \in [0, 1)$. -/
theorem absCorrGaussianProdQuantile_le_inv_one_sub {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hp : p ∈ Ico (0 : ℝ) 1) : aQnt ρ p ≤ (1 - p)⁻¹ := by
  have hpos : 0 < 1 - p := sub_pos.mpr hp.2
  rw [absCorrGaussianProdQuantile_le_iff hρ hp (inv_nonneg.mpr hpos.le)]
  have h1 := one_sub_absCorrGaussianProdCDF_le_inv hρ (inv_pos.mpr hpos)
  rw [inv_inv] at h1; linarith

/-! ### 3. Pushforward Bridges to `ProbabilityTheory.cdf` and `Measure.quantile` -/

/-- The canonical CDF `ProbabilityTheory.cdf` of `(bivariateStdGaussian ρ).map absCorrProdRV`
coincides pointwise with `absCorrGaussianProdCDF ρ`. -/
theorem cdf_map_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    cdf ((μBiv ρ).map absCorrProdRV) t = aCDF ρ t := by
  have : IsProbabilityMeasure ((μBiv ρ).map absCorrProdRV) :=
    (Measure.isProbabilityMeasure_map_iff measurable_absCorrProdRV.aemeasurable).2 inferInstance
  rw [cdf_eq_real, map_absCorrProdRV_bivariateStdGaussian hρ, Measure.real,
    withDensity_apply _ measurableSet_Iic]
  have hint_Iic : IntegrableOn (aPDF ρ) (Iic t) := by
    have hunion : Iic t ⊆ Iic 0 ∪ Ioc 0 t := fun z hz ↦ by
      rcases le_or_gt z 0 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, hz⟩
    refine ((integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
      (f := fun _ : ℝ ↦ (0 : ℝ)) (g := aPDF ρ)
      (fun z (hz : z ≤ 0) ↦ by simp [hz]) measurableSet_Iic |>.union
      (integrableOn_absCorrGaussianProdPDF_Ioc hρ t)).mono_set hunion
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Iic (Eventually.of_forall fun z ↦ aPDF_nn ρ z),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun z _ ↦ aPDF_nn ρ z),
    absCorrGaussianProdCDF_def]
  rcases le_or_gt t 0 with ht | ht
  · rw [Ioc_eq_empty (not_lt.mpr ht), setIntegral_empty]
    exact setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z ≤ t) ↦ by
      simp [hz.trans ht]
  · have hsplit : Iic t = Iic 0 ∪ Ioc 0 t := by
      ext z; simp only [mem_Iic, mem_union, mem_Ioc]
      exact ⟨fun h ↦ (le_or_gt z 0).imp id fun hz ↦ ⟨hz, h⟩,
        fun h ↦ h.elim (fun hz ↦ hz.trans ht.le) (fun hz ↦ hz.2)⟩
    have hdisj : Disjoint (Iic (0 : ℝ)) (Ioc 0 t) :=
      disjoint_left.mpr fun z (h1 : z ≤ 0) h2 ↦ not_lt.mpr h1 h2.1
    have h0 : IntegrableOn (aPDF ρ) (Iic 0) :=
      (integrableOn_zero (μ := volume) (s := Iic (0 : ℝ))).congr_fun
        (f := fun _ : ℝ ↦ (0 : ℝ)) (g := aPDF ρ)
        (fun z (hz : z ≤ 0) ↦ by simp [hz]) measurableSet_Iic
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc h0
      (integrableOn_absCorrGaussianProdPDF_Ioc hρ t),
      setIntegral_eq_zero_of_forall_eq_zero fun z (hz : z ≤ 0) ↦ by simp [hz], zero_add]

/-- The canonical quantile `Measure.quantile` of `(bivariateStdGaussian ρ).map absCorrProdRV`
agrees with `absCorrGaussianProdQuantile ρ` on `(0, 1)`. -/
theorem quantile_map_absCorrProdRV {ρ p : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hp : p ∈ Ioo (0 : ℝ) 1) :
    ((μBiv ρ).map absCorrProdRV).quantile p = aQnt ρ p := by
  have hmono : StrictMonoOn (cdf ((μBiv ρ).map absCorrProdRV))
      (cdf ((μBiv ρ).map absCorrProdRV) ⁻¹' Ioo 0 1) := by
    intro a ha b hb hab
    rw [Set.mem_preimage, cdf_map_absCorrProdRV hρ] at ha hb
    rw [cdf_map_absCorrProdRV hρ, cdf_map_absCorrProdRV hρ]
    have ha0 : 0 ≤ a := by
      by_contra hlt; push Not at hlt
      rw [aCDF_np ρ hlt.le] at ha; exact lt_irrefl 0 ha.1
    have hb0 : 0 ≤ b := ha0.trans hab.le
    exact strictMonoOn_absCorrGaussianProdCDF hρ (mem_Ici.mpr ha0) (mem_Ici.mpr hb0) hab
  exact Measure.quantile_eq_of_cdf_eq _ hmono
    (by rw [cdf_map_absCorrProdRV hρ, aCDF_qnt hρ ⟨hp.1.le, hp.2⟩]) hp

/-- Lower indicator-moment pushforward identity: for every $t \in \mathbb{R}$,
$\mathbb{E}[|Z_\rho| \mathbf{1}_{|Z_\rho| \le t}] = \int_0^t z f_\rho(z)\,dz$ (with $(0, t] =
\emptyset$ when $t \le 0$). -/
theorem integral_indicator_Iic_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∫ p, (Iic t).indicator id (absCorrProdRV p) ∂(μBiv ρ) = ∫ z in Ioc 0 t, z * aPDF ρ z := by
  have hmeas_ind : Measurable ((Iic t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Iic
  have hmap : ∫ p, (Iic t).indicator id (absCorrProdRV p) ∂(μBiv ρ) =
      ∫ z, (Iic t).indicator id z ∂((μBiv ρ).map absCorrProdRV) :=
    (integral_map measurable_absCorrProdRV.aemeasurable hmeas_ind.aestronglyMeasurable).symm
  rw [hmap, map_absCorrProdRV_bivariateStdGaussian hρ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfn : (fun z : ℝ ↦ (ENNReal.ofReal (aPDF ρ z)).toReal • (Iic t).indicator id z) =
      (Ioc 0 t).indicator (fun z ↦ z * aPDF ρ z) := by
    ext z
    rw [ENNReal.toReal_ofReal (aPDF_nn ρ z), smul_eq_mul]
    by_cases hz0 : 0 < z
    · by_cases hzt : z ≤ t
      · simp [mem_Iic, mem_Ioc, hz0, hzt, mul_comm]
      · simp [mem_Iic, mem_Ioc, hzt]
    · push Not at hz0
      simp [mem_Ioc, not_lt.mpr hz0, absCorrGaussianProdPDF_of_nonpos ρ hz0]
  rw [hfn, integral_indicator measurableSet_Ioc]

/-- Upper indicator-moment pushforward identity: for every $t \in \mathbb{R}$,
$\mathbb{E}[|Z_\rho| \mathbf{1}_{|Z_\rho| > t}] = \int_t^\infty z f_\rho(z)\,dz$. -/
theorem integral_indicator_Ioi_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (t : ℝ) :
    ∫ p, (Ioi t).indicator id (absCorrProdRV p) ∂(μBiv ρ) = ∫ z in Ioi t, z * aPDF ρ z := by
  have hmeas_ind : Measurable ((Ioi t).indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator measurableSet_Ioi
  have hmap : ∫ p, (Ioi t).indicator id (absCorrProdRV p) ∂(μBiv ρ) =
      ∫ z, (Ioi t).indicator id z ∂((μBiv ρ).map absCorrProdRV) :=
    (integral_map measurable_absCorrProdRV.aemeasurable hmeas_ind.aestronglyMeasurable).symm
  rw [hmap, map_absCorrProdRV_bivariateStdGaussian hρ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfn : (fun z : ℝ ↦ (ENNReal.ofReal (aPDF ρ z)).toReal • (Ioi t).indicator id z) =
      (Ioi t).indicator (fun z ↦ z * aPDF ρ z) := by
    ext z
    rw [ENNReal.toReal_ofReal (aPDF_nn ρ z), smul_eq_mul]
    by_cases hzt : t < z
    · rw [indicator_of_mem (mem_Ioi.mpr hzt), indicator_of_mem (mem_Ioi.mpr hzt), id, mul_comm]
    · rw [indicator_of_notMem hzt, indicator_of_notMem hzt, mul_zero]
  rw [hfn, integral_indicator measurableSet_Ioi]

/-- Upper tail-indicator probability identity: for every $t \ge 0$,
$\mathbb{E}[\mathbf{1}_{|Z_\rho| > t}] = 1 - F_\rho(t)$. -/
theorem integral_indicator_Ioi_one_absCorrProdRV {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) {t : ℝ}
    (ht : 0 ≤ t) :
    ∫ p, (Ioi t).indicator (1 : ℝ → ℝ) (absCorrProdRV p) ∂(μBiv ρ) = 1 - aCDF ρ t := by
  have hmeas_ind : Measurable ((Ioi t).indicator (1 : ℝ → ℝ)) :=
    measurable_const.indicator measurableSet_Ioi
  have hmap : ∫ p, (Ioi t).indicator (1 : ℝ → ℝ) (absCorrProdRV p) ∂(μBiv ρ) =
      ∫ z, (Ioi t).indicator (1 : ℝ → ℝ) z ∂((μBiv ρ).map absCorrProdRV) :=
    (integral_map measurable_absCorrProdRV.aemeasurable hmeas_ind.aestronglyMeasurable).symm
  rw [hmap, map_absCorrProdRV_bivariateStdGaussian hρ,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hfn : (fun z : ℝ ↦ (ENNReal.ofReal (aPDF ρ z)).toReal • (Ioi t).indicator (1 : ℝ → ℝ) z) =
      (Ioi t).indicator (aPDF ρ) := by
    ext z
    rw [ENNReal.toReal_ofReal (aPDF_nn ρ z), smul_eq_mul]
    by_cases hzt : t < z
    · rw [indicator_of_mem (mem_Ioi.mpr hzt), indicator_of_mem (mem_Ioi.mpr hzt),
        Pi.one_apply, mul_one]
    · rw [indicator_of_notMem hzt, indicator_of_notMem hzt, mul_zero]
  rw [hfn, integral_indicator measurableSet_Ioi]
  linarith [absCorrGaussianProdCDF_add_setIntegral_Ioi hρ ht]

/-! ### 4. Partial Moments $H_1, H_2$, Balance Function $H$, and Minimum Balance Function -/

/-- Lower partial moment $H_1(\rho, s) = \int_0^{F_\rho^{-1}(1-s)} z f_\rho(z)\,dz$ of
$|Z_\rho|$ up to the $(1 - s)$-quantile. -/
def balanceH1 (ρ s : ℝ) : ℝ :=
  if s ≤ 0 then ∫ z in Ioi 0, z * aPDF ρ z
  else if 1 ≤ s then 0
  else ∫ z in Ioc 0 (aQnt ρ (1 - s)), z * aPDF ρ z
local notation "bH1" => balanceH1

theorem balanceH1_def (ρ s : ℝ) : balanceH1 ρ s =
    if s ≤ 0 then ∫ z in Ioi 0, z * absCorrGaussianProdPDF ρ z
    else if 1 ≤ s then 0
    else ∫ z in Ioc 0 (absCorrGaussianProdQuantile ρ (1 - s)),
      z * absCorrGaussianProdPDF ρ z := by rfl

/-- Upper partial moment $H_2(\rho, s) = \int_{F_\rho^{-1}(1-s)}^\infty z f_\rho(z)\,dz$ of
$|Z_\rho|$ above the $(1 - s)$-quantile. -/
def balanceH2 (ρ s : ℝ) : ℝ :=
  if s ≤ 0 then 0
  else if 1 ≤ s then ∫ z in Ioi 0, z * aPDF ρ z
  else ∫ z in Ioi (aQnt ρ (1 - s)), z * aPDF ρ z
local notation "bH2" => balanceH2

theorem balanceH2_def (ρ s : ℝ) : balanceH2 ρ s =
    if s ≤ 0 then 0
    else if 1 ≤ s then ∫ z in Ioi 0, z * absCorrGaussianProdPDF ρ z
    else ∫ z in Ioi (absCorrGaussianProdQuantile ρ (1 - s)),
      z * absCorrGaussianProdPDF ρ z := by rfl

/-- The balance function $H(\rho, s) = H_1(\rho, s) - H_2(\rho, s)$. -/
def balanceFun (ρ s : ℝ) : ℝ := bH1 ρ s - bH2 ρ s
local notation "bFun" => balanceFun

theorem balanceFun_def (ρ s : ℝ) : balanceFun ρ s = balanceH1 ρ s - balanceH2 ρ s := by rfl

/-- The scaled balance function $\sqrt{\frac{2}{1+\rho^2}}\,H(\rho, s)$. -/
def scaledBalanceFun (ρ s : ℝ) : ℝ := sqrt (2 / (1 + ρ ^ 2)) * bFun ρ s
local notation "sBFun" => scaledBalanceFun

theorem scaledBalanceFun_def (ρ s : ℝ) :
    scaledBalanceFun ρ s = sqrt (2 / (1 + ρ ^ 2)) * balanceFun ρ s := by rfl

/-- The minimum balance function $\mathcal{H}^*(s) = \inf_{\rho \in [0, 1]}
\sqrt{\frac{2}{1+\rho^2}}\,H(\rho, s)$. -/
def minBalanceFun (s : ℝ) : ℝ := sInf ((fun ρ ↦ sBFun ρ s) '' Icc 0 1)
local notation "mBFun" => minBalanceFun

theorem minBalanceFun_def (s : ℝ) :
    minBalanceFun s = sInf ((fun ρ ↦ scaledBalanceFun ρ s) '' Icc 0 1) := by rfl

@[simp, grind =] theorem balanceH1_neg_left (ρ s : ℝ) : bH1 (-ρ) s = bH1 ρ s := by
  simp [balanceH1_def]

@[simp, grind =] theorem balanceH2_neg_left (ρ s : ℝ) : bH2 (-ρ) s = bH2 ρ s := by
  simp [balanceH2_def]

@[simp, grind =] theorem balanceFun_neg_left (ρ s : ℝ) : bFun (-ρ) s = bFun ρ s := by
  simp [balanceFun_def]

@[simp, grind =] theorem scaledBalanceFun_neg_left (ρ s : ℝ) : sBFun (-ρ) s = sBFun ρ s := by
  simp [scaledBalanceFun_def]

/-- Evaluation of $H_1(\rho, s)$ for $s \le 0$. -/
@[grind =] theorem balanceH1_of_nonpos (ρ : ℝ) {s : ℝ} (hs : s ≤ 0) :
    bH1 ρ s = ∫ z in Ioi 0, z * aPDF ρ z := by
  rw [balanceH1_def, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

@[simp, grind =] theorem balanceH1_zero (ρ : ℝ) : bH1 ρ 0 = ∫ z in Ioi 0, z * aPDF ρ z :=
  balanceH1_of_nonpos ρ le_rfl

/-- Vanishing of $H_1(\rho, s)$ for $1 \le s$. -/
@[grind =] theorem balanceH1_of_one_le (ρ : ℝ) {s : ℝ} (hs : 1 ≤ s) : bH1 ρ s = 0 := by
  rw [balanceH1_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (zero_lt_one.trans_le hs) h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

@[simp, grind =] theorem balanceH1_one (ρ : ℝ) : bH1 ρ 1 = 0 := balanceH1_of_one_le ρ le_rfl

/-- Integral representation of $H_1(\rho, s)$ for $s \in (0, 1)$. -/
theorem balanceH1_of_mem_Ioo (ρ : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    bH1 ρ s = ∫ z in Ioc 0 (aQnt ρ (1 - s)), z * aPDF ρ z := by
  rw [balanceH1_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.2 h).elim]

/-- Integral representation of $H_1(\rho, s)$ on $(0, 1]$. -/
theorem balanceH1_eq_setIntegral_of_mem_Ioc (ρ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    bH1 ρ s = ∫ z in Ioc 0 (aQnt ρ (1 - s)), z * aPDF ρ z := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · simp
  · exact balanceH1_of_mem_Ioo ρ ⟨hs.1, hlt⟩

/-- Vanishing of $H_2(\rho, s)$ for $s \le 0$. -/
@[grind =] theorem balanceH2_of_nonpos (ρ : ℝ) {s : ℝ} (hs : s ≤ 0) : bH2 ρ s = 0 := by
  rw [balanceH2_def, ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

@[simp, grind =] theorem balanceH2_zero (ρ : ℝ) : bH2 ρ 0 = 0 := balanceH2_of_nonpos ρ le_rfl

/-- Evaluation of $H_2(\rho, s)$ for $1 \le s$. -/
@[grind =] theorem balanceH2_of_one_le (ρ : ℝ) {s : ℝ} (hs : 1 ≤ s) :
    bH2 ρ s = ∫ z in Ioi 0, z * aPDF ρ z := by
  rw [balanceH2_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr (zero_lt_one.trans_le hs) h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hs).elim]

@[simp, grind =] theorem balanceH2_one (ρ : ℝ) : bH2 ρ 1 = ∫ z in Ioi 0, z * aPDF ρ z :=
  balanceH2_of_one_le ρ le_rfl

/-- Integral representation of $H_2(\rho, s)$ for $s \in (0, 1)$. -/
theorem balanceH2_of_mem_Ioo (ρ : ℝ) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    bH2 ρ s = ∫ z in Ioi (aQnt ρ (1 - s)), z * aPDF ρ z := by
  rw [balanceH2_def, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.1 h).elim,
    ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs.2 h).elim]

/-- Integral representation of $H_2(\rho, s)$ on $(0, 1]$. -/
theorem balanceH2_eq_setIntegral_of_mem_Ioc (ρ : ℝ) {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    bH2 ρ s = ∫ z in Ioi (aQnt ρ (1 - s)), z * aPDF ρ z := by
  rcases hs.2.eq_or_lt with rfl | hlt
  · simp
  · exact balanceH2_of_mem_Ioo ρ ⟨hs.1, hlt⟩

/-- Partition of the first moment $H_1(\rho, s) + H_2(\rho, s) = \int_0^\infty z f_\rho(z)\,dz$. -/
theorem balanceH1_add_balanceH2 {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    bH1 ρ s + bH2 ρ s = ∫ z in Ioi 0, z * aPDF ρ z := by
  by_cases hs0 : s ≤ 0
  · rw [balanceH1_of_nonpos ρ hs0, balanceH2_of_nonpos ρ hs0, add_zero]
  · push Not at hs0
    by_cases hs1 : 1 ≤ s
    · rw [balanceH1_of_one_le ρ hs1, balanceH2_of_one_le ρ hs1, zero_add]
    · push Not at hs1
      rw [balanceH1_of_mem_Ioo ρ ⟨hs0, hs1⟩, balanceH2_of_mem_Ioo ρ ⟨hs0, hs1⟩]
      have hq : 0 ≤ aQnt ρ (1 - s) := aQnt_nn ρ (1 - s)
      have hint := (int_z_aPDF hρ).2
      rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hq)),
        Ioc_union_Ioi_eq_Ioi hq]

/-- Representation $H(\rho, s) = 2 H_1(\rho, s) - \int_0^\infty z f_\rho(z)\,dz$. -/
theorem balanceFun_eq_two_mul_balanceH1_sub {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    balanceFun ρ s = 2 * balanceH1 ρ s - ∫ z in Ioi 0, z * absCorrGaussianProdPDF ρ z := by
  rw [balanceFun_def]; linarith [balanceH1_add_balanceH2 hρ s]

/-- Representation $H(\rho, s) = \int_0^\infty z f_\rho(z)\,dz - 2 H_2(\rho, s)$. -/
theorem balanceFun_eq_sub_two_mul_balanceH2 {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    balanceFun ρ s = (∫ z in Ioi 0, z * absCorrGaussianProdPDF ρ z) - 2 * balanceH2 ρ s := by
  rw [balanceFun_def]; linarith [balanceH1_add_balanceH2 hρ s]

@[simp, grind =] theorem balanceFun_zero (ρ : ℝ) :
    bFun ρ 0 = ∫ z in Ioi 0, z * aPDF ρ z := by simp [balanceFun_def]

@[simp, grind =] theorem balanceFun_one (ρ : ℝ) :
    bFun ρ 1 = -∫ z in Ioi 0, z * aPDF ρ z := by simp [balanceFun_def]

/-- Nonnegativity of $H_1(\rho, s)$. -/
theorem balanceH1_nonneg (ρ s : ℝ) : 0 ≤ bH1 ρ s := by
  rw [balanceH1_def]; split_ifs
  · exact setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ mul_nonneg hz.le (aPDF_nn ρ z)
  · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioc fun z hz ↦ mul_nonneg hz.1.le (aPDF_nn ρ z)

/-- Nonnegativity of $H_2(\rho, s)$. -/
theorem balanceH2_nonneg (ρ s : ℝ) : 0 ≤ bH2 ρ s := by
  rw [balanceH2_def]; split_ifs
  · exact le_rfl
  · exact setIntegral_nonneg measurableSet_Ioi fun z (hz : 0 < z) ↦ mul_nonneg hz.le (aPDF_nn ρ z)
  · exact setIntegral_nonneg measurableSet_Ioi fun z hz ↦
      mul_nonneg ((aQnt_nn ρ (1 - s)).trans_lt hz).le (aPDF_nn ρ z)

/-- Uniform bound $|H(\rho, s)| \le 1$ for $\rho \in [-1, 1]$ and $s \in \mathbb{R}$. -/
theorem abs_balanceFun_le_one {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) : |bFun ρ s| ≤ 1 := by
  rw [balanceFun_def, abs_le]
  have := balanceH1_add_balanceH2 hρ s
  have := balanceH1_nonneg ρ s
  have := balanceH2_nonneg ρ s
  have := integral_mul_absCorrGaussianProdPDF_Ioi_le_one hρ
  constructor <;> linarith

/-- Uniform bound $|\sqrt{2/(1+\rho^2)}\,H(\rho, s)| \le \sqrt{2}$ for $\rho \in [-1, 1]$. -/
theorem abs_scaledBalanceFun_le_sqrt_two {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (s : ℝ) :
    |sBFun ρ s| ≤ sqrt 2 := by
  rw [scaledBalanceFun_def, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have h1 : sqrt (2 / (1 + ρ ^ 2)) ≤ sqrt 2 :=
    sqrt_le_sqrt (div_le_self zero_le_two (by linarith [sq_nonneg ρ]))
  have h2 := abs_balanceFun_le_one hρ s
  nlinarith [sqrt_nonneg (2 / (1 + ρ ^ 2)), abs_nonneg (bFun ρ s)]

/-- Lower boundedness of $\{\sqrt{2/(1+\rho^2)}\,H(\rho, s) : \rho \in [0, 1]\}$. -/
theorem bddBelow_image_scaledBalanceFun (s : ℝ) :
    BddBelow ((fun ρ ↦ sBFun ρ s) '' Icc 0 1) := by
  refine ⟨-sqrt 2, ?_⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact (abs_le.mp (abs_scaledBalanceFun_le_sqrt_two ⟨by linarith [hρ.1], hρ.2⟩ s)).1

/-- Difference identity
$H(\rho, s_1) - H(\rho, s_2) = 2 \int_{F_\rho^{-1}(1-s_2)}^{F_\rho^{-1}(1-s_1)} z f_\rho(z)\,dz$
for $0 < s_1 \le s_2 \le 1$. -/
theorem balanceFun_sub_eq_two_mul_setIntegral {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    bFun ρ s₁ - bFun ρ s₂ = 2 * ∫ z in Ioc (aQnt ρ (1 - s₂)) (aQnt ρ (1 - s₁)), z * aPDF ρ z := by
  rw [balanceFun_eq_two_mul_balanceH1_sub hρ s₁, balanceFun_eq_two_mul_balanceH1_sub hρ s₂]
  have hsub : (2 * bH1 ρ s₁ - ∫ z in Ioi 0, z * aPDF ρ z) -
      (2 * bH1 ρ s₂ - ∫ z in Ioi 0, z * aPDF ρ z) = 2 * (bH1 ρ s₁ - bH1 ρ s₂) := by ring
  rw [hsub, balanceH1_eq_setIntegral_of_mem_Ioc ρ ⟨hs₁, hs.trans hs₂⟩,
    balanceH1_eq_setIntegral_of_mem_Ioc ρ ⟨hs₁.trans_le hs, hs₂⟩]
  congr 1
  set q₁ : ℝ := aQnt ρ (1 - s₁)
  set q₂ : ℝ := aQnt ρ (1 - s₂)
  have hq₂ : 0 ≤ q₂ := aQnt_nn ρ (1 - s₂)
  have hq_le : q₂ ≤ q₁ := monotoneOn_absCorrGaussianProdQuantile hρ
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hint := (int_z_aPDF hρ).2
  rw [← Ioc_union_Ioc_eq_Ioc hq₂ hq_le,
    setIntegral_union (p_disj_Ioc 0 q₂ q₁) measurableSet_Ioc
      (hint.mono_set Ioc_subset_Ioi_self)
      (hint.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hq₂))),
    add_sub_cancel_left]

/-- Difference identity at $s_1 = 0$: $H(\rho, 0) - H(\rho, s) =
2 \int_{F_\rho^{-1}(1-s)}^\infty z f_\rho(z)\,dz$ for $0 < s \le 1$. -/
theorem balanceFun_zero_sub_eq_two_mul_setIntegral {ρ s : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    bFun ρ 0 - bFun ρ s = 2 * ∫ z in Ioi (aQnt ρ (1 - s)), z * aPDF ρ z := by
  rw [balanceFun_zero, balanceFun_def, ← balanceH1_add_balanceH2 hρ s,
    balanceH2_eq_setIntegral_of_mem_Ioc ρ ⟨hs0, hs1⟩]
  ring

private lemma p_int_Ioc_quant {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hs₁ : 0 < s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    ∫ z in Ioc (aQnt ρ (1 - s₂)) (aQnt ρ (1 - s₁)), aPDF ρ z = s₂ - s₁ := by
  have hp₁ : 1 - s₁ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hp₂ : 1 - s₂ ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  rw [← aCDF_sub hρ (aQnt_nn ρ (1 - s₂))
    (monotoneOn_absCorrGaussianProdQuantile hρ hp₂ hp₁ (by linarith)),
    aCDF_qnt hρ hp₁, aCDF_qnt hρ hp₂]
  ring

/-- Quantile lower bound $2 F_\rho^{-1}(1 - s_2)(s_2 - s_1) \le H(\rho, s_1) - H(\rho, s_2)$ for
$0 \le s_1 \le s_2 \le 1$. -/
theorem two_mul_quantile_mul_sub_le_balanceFun_sub {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    2 * aQnt ρ (1 - s₂) * (s₂ - s₁) ≤ bFun ρ s₁ - bFun ρ s₂ := by
  set q₂ : ℝ := aQnt ρ (1 - s₂)
  have hq₂ : 0 ≤ q₂ := aQnt_nn ρ (1 - s₂)
  rcases hs.eq_or_lt with rfl | hlt
  · simp
  · rcases hs₁.eq_or_lt with rfl | hs₁_pos
    · rw [balanceFun_zero_sub_eq_two_mul_setIntegral hρ hlt hs₂, sub_zero]
      have h1 : q₂ * s₂ = q₂ * (1 - aCDF ρ q₂) := by
        rw [aCDF_qnt hρ ⟨by linarith, by linarith⟩]; ring
      linarith [mul_one_sub_absCorrGaussianProdCDF_le hρ hq₂]
    · rw [balanceFun_sub_eq_two_mul_setIntegral hρ hs₁_pos hs hs₂]
      set q₁ : ℝ := aQnt ρ (1 - s₁)
      have hmono : q₂ * (s₂ - s₁) ≤ ∫ z in Ioc q₂ q₁, z * aPDF ρ z := by
        rw [← p_int_Ioc_quant hρ hs₁_pos hs hs₂, ← integral_const_mul]
        exact setIntegral_mono_on (((int_aPDF hρ).2.mono_set
          (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hq₂))).const_mul q₂)
          ((int_z_aPDF hρ).2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hq₂)))
          measurableSet_Ioc fun z hz ↦ mul_le_mul_of_nonneg_right hz.1.le (aPDF_nn ρ z)
      linarith
local notation "two_qnt_le" => two_mul_quantile_mul_sub_le_balanceFun_sub

/-- Quantile upper bound $H(\rho, s_1) - H(\rho, s_2) \le 2 F_\rho^{-1}(1 - s_1)(s_2 - s_1)$ for
$0 < s_1 \le s_2 \le 1$. -/
theorem balanceFun_sub_le_two_mul_quantile_mul_sub {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hs₁ : 0 < s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    bFun ρ s₁ - bFun ρ s₂ ≤ 2 * aQnt ρ (1 - s₁) * (s₂ - s₁) := by
  rw [balanceFun_sub_eq_two_mul_setIntegral hρ hs₁ hs hs₂]
  set q₁ : ℝ := aQnt ρ (1 - s₁)
  set q₂ : ℝ := aQnt ρ (1 - s₂)
  have hq₂ : 0 ≤ q₂ := aQnt_nn ρ (1 - s₂)
  have hmono : ∫ z in Ioc q₂ q₁, z * aPDF ρ z ≤ q₁ * (s₂ - s₁) := by
    rw [← p_int_Ioc_quant hρ hs₁ hs hs₂, ← integral_const_mul]
    exact setIntegral_mono_on
      ((int_z_aPDF hρ).2.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hq₂)))
      (((int_aPDF hρ).2.mono_set
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hq₂))).const_mul q₁)
      measurableSet_Ioc fun z hz ↦ mul_le_mul_of_nonneg_right hz.2 (aPDF_nn ρ z)
  linarith

/-- Uniform quantitative decrease bound $\frac{(1 - s_1)^2}{128}(s_2 - s_1) \le
H(\rho, s_1) - H(\rho, s_2)$ for $0 \le s_1 \le s_2 \le 1$. -/
theorem balanceFun_sub_ge_one_sub_sq_div_128_mul_sub {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (hs₁ : 0 ≤ s₁) (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    ((1 - s₁) ^ 2 / 128) * (s₂ - s₁) ≤ bFun ρ s₁ - bFun ρ s₂ := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp
  · set sm : ℝ := (s₁ + s₂) / 2
    have hsm1 : s₁ ≤ sm := by dsimp [sm]; linarith
    have hsm2 : sm ≤ s₂ := by dsimp [sm]; linarith
    have h1 := two_qnt_le hρ hs₁ hsm1 (hsm2.trans hs₂)
    have h2 := two_qnt_le hρ (hs₁.trans hsm1) hsm2 hs₂
    have h2_nn : 0 ≤ bFun ρ sm - bFun ρ s₂ :=
      (mul_nonneg (mul_nonneg zero_le_two (aQnt_nn ρ (1 - s₂))) (by linarith)).trans h2
    have hq_low : ((1 - s₁) / 2) ^ 2 / 32 ≤ aQnt ρ (1 - sm) := by
      have hp_sm : 1 - sm ∈ Ico (0 : ℝ) 1 := ⟨by dsimp [sm]; linarith, by dsimp [sm]; linarith⟩
      exact (div_le_div_of_nonneg_right
        (sq_le_sq' (by dsimp [sm]; linarith) (show (1 - s₁) / 2 ≤ 1 - sm by dsimp [sm]; linarith))
        (by norm_num)).trans (sq_div_thirty_two_le_absCorrGaussianProdQuantile hρ hp_sm)
    have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq_low zero_le_two)
      (show 0 ≤ sm - s₁ by linarith)
    have hsub_sm : ((1 - s₁) ^ 2 / 128) * (s₂ - s₁) =
        2 * (((1 - s₁) / 2) ^ 2 / 32) * (sm - s₁) := by dsimp [sm]; ring
    linarith

/-- Strict decrease of $s \mapsto H(\rho, s)$ on $[0, 1]$ for $\rho \in [-1, 1]$. -/
theorem strictAntiOn_balanceFun {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    StrictAntiOn (bFun ρ) (Icc 0 1) := by
  intro s₁ hs₁ s₂ hs₂ hlt
  rw [← sub_pos]
  have h1 : 0 < 1 - s₁ := sub_pos.mpr (hlt.trans_le hs₂.2)
  have h2 : 0 < s₂ - s₁ := sub_pos.mpr hlt
  have hpos : 0 < ((1 - s₁) ^ 2 / 128) * (s₂ - s₁) := by positivity
  exact hpos.trans_le (balanceFun_sub_ge_one_sub_sq_div_128_mul_sub hρ hs₁.1 hlt.le hs₂.2)

/-- Antitonicity of $s \mapsto H(\rho, s)$ on $[0, 1]$ for $\rho \in [-1, 1]$. -/
theorem antitoneOn_balanceFun {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) : AntitoneOn (bFun ρ) (Icc 0 1) :=
  (strictAntiOn_balanceFun hρ).antitoneOn

private lemma p_int_exp_quarter : IntegrableOn (fun u : ℝ ↦ exp (-(1 / 4 : ℝ) * u)) (Ioi 0) :=
  integrableOn_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) 0

private lemma p_int_mul_le_add {ρ M : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hM : 0 < M) {A : Set ℝ}
    (hA : MeasurableSet A) (hA_sub : A ⊆ Ioi 0) :
    (∫ z in A, z * aPDF ρ z) ≤ M * (∫ z in A, aPDF ρ z) + 128 * sqrt 2 / M := by
  have hint_f : IntegrableOn (aPDF ρ) A := (int_aPDF hρ).2.mono_set hA_sub
  have hint_zf : IntegrableOn (fun z : ℝ ↦ z * aPDF ρ z) A := (int_z_aPDF hρ).2.mono_set hA_sub
  let env : ℝ → ℝ := (Ioi M).indicator (fun u ↦ 8 * sqrt 2 * exp (-(1 / 4 : ℝ) * u))
  have hint_env_Ioi : IntegrableOn env (Ioi 0) :=
    (p_int_exp_quarter.const_mul (8 * sqrt 2)).indicator measurableSet_Ioi
  have hint_env : IntegrableOn env A := hint_env_Ioi.mono_set hA_sub
  have hpt : ∀ z ∈ A, z * aPDF ρ z ≤ M * aPDF ρ z + env z := by
    intro z hz; have hz0 : 0 < z := hA_sub hz
    by_cases hzM : z ≤ M
    · dsimp [env]; rw [indicator_of_notMem (not_lt.mpr hzM), add_zero]
      exact mul_le_mul_of_nonneg_right hzM (aPDF_nn ρ z)
    · push Not at hzM; dsimp [env]; rw [indicator_of_mem hzM]
      have h1 := mul_absCorrGaussianProdPDF_le_eight_sqrt_two_mul_exp hρ hz0
      rw [show -z / 4 = -(1 / 4 : ℝ) * z by ring] at h1
      linarith [mul_nonneg hM.le (aPDF_nn ρ z)]
  have hmono : (∫ z in A, z * aPDF ρ z) ≤ ∫ z in A, (M * aPDF ρ z + env z) :=
    setIntegral_mono_on hint_zf ((hint_f.const_mul M).add hint_env) hA hpt
  rw [integral_add (hint_f.const_mul M) hint_env, integral_const_mul] at hmono
  have htail_le : (∫ z in A, env z) ≤ 128 * sqrt 2 / M := by
    have hle_Ioi : (∫ z in A, env z) ≤ ∫ z in Ioi (0 : ℝ), env z :=
      setIntegral_mono_set hint_env_Ioi
        (Eventually.of_forall fun z ↦ by
          dsimp [env]
          by_cases h : z ∈ Ioi M
          · rw [indicator_of_mem h]; positivity
          · rw [indicator_of_notMem h])
        (Eventually.of_forall fun z hz ↦ hA_sub hz)
    have hrhs : (∫ z in Ioi (0 : ℝ), env z) = 32 * sqrt 2 * exp (-(1 / 4 : ℝ) * M) := by
      dsimp [env]
      rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_self_of_subset_right (Ioi_subset_Ioi hM.le), integral_const_mul,
        integral_exp_mul_Ioi (by norm_num : -(1 / 4 : ℝ) < 0) M]
      ring
    rw [hrhs] at hle_Ioi
    have hexp_inv : exp (-(1 / 4 : ℝ) * M) ≤ 4 / M := by
      rw [neg_mul, exp_neg, le_div_iff₀ hM]
      have h1 := add_one_le_exp (1 / 4 * M)
      have h2 : M / 4 ≤ 1 / 4 * M + 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_left (h2.trans h1)
        (by positivity : 0 ≤ 4 * (exp (1 / 4 * M))⁻¹)
      have h5 : 4 * (exp (1 / 4 * M))⁻¹ * exp (1 / 4 * M) = 4 := by
        rw [mul_assoc, inv_mul_cancel₀ (exp_pos _).ne', mul_one]
      linarith
    exact hle_Ioi.trans ((mul_le_mul_of_nonneg_left hexp_inv (by positivity)).trans_eq (by ring))
  linarith

/-- Uniform $1/2$-Hölder upper bound $H(\rho, s_1) - H(\rho, s_2) \le
(2 + 256\sqrt{2})\sqrt{s_2 - s_1}$ on $[0, 1]$. -/
theorem balanceFun_sub_le_mul_sqrt {ρ s₁ s₂ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) (hs₁ : 0 ≤ s₁)
    (hs : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1) :
    bFun ρ s₁ - bFun ρ s₂ ≤ (2 + 256 * sqrt 2) * sqrt (s₂ - s₁) := by
  rcases hs.eq_or_lt with rfl | hlt
  · simp
  · set M : ℝ := (sqrt (s₂ - s₁))⁻¹
    have hsq_pos : 0 < sqrt (s₂ - s₁) := sqrt_pos.mpr (sub_pos.mpr hlt)
    have hM_pos : 0 < M := inv_pos.mpr hsq_pos
    have hM_mul : M * (s₂ - s₁) = sqrt (s₂ - s₁) := by
      dsimp [M]; field_simp [hsq_pos.ne']; rw [sq_sqrt (sub_nonneg.mpr hs)]
    have hM_div : 128 * sqrt 2 / M = 128 * sqrt 2 * sqrt (s₂ - s₁) := by
      dsimp [M]; rw [div_inv_eq_mul]
    rcases hs₁.eq_or_lt with rfl | hs₁_pos
    · rw [balanceFun_zero_sub_eq_two_mul_setIntegral hρ hlt hs₂, sub_zero]
      set q₂ : ℝ := aQnt ρ (1 - s₂)
      have hq₂ : 0 ≤ q₂ := aQnt_nn ρ (1 - s₂)
      have hf_tail : ∫ z in Ioi q₂, aPDF ρ z = s₂ := by
        have h1 := absCorrGaussianProdCDF_add_setIntegral_Ioi hρ hq₂
        rw [aCDF_qnt hρ ⟨by linarith, by linarith⟩] at h1; linarith
      have hbound := p_int_mul_le_add hρ hM_pos (A := Ioi q₂) measurableSet_Ioi (Ioi_subset_Ioi hq₂)
      rw [hf_tail] at hbound; rw [sub_zero] at hM_mul hM_div; linarith
    · rw [balanceFun_sub_eq_two_mul_setIntegral hρ hs₁_pos hs hs₂]
      set q₁ : ℝ := aQnt ρ (1 - s₁)
      set q₂ : ℝ := aQnt ρ (1 - s₂)
      have hbound := p_int_mul_le_add hρ hM_pos (A := Ioc q₂ q₁) measurableSet_Ioc
        (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (aQnt_nn ρ (1 - s₂))))
      rw [p_int_Ioc_quant hρ hs₁_pos hs hs₂] at hbound; linarith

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

/-- Continuity of $s \mapsto H(\rho, s)$ on $[0, 1]$ for $\rho \in [-1, 1]$. -/
theorem continuousOn_balanceFun {ρ : ℝ} (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    ContinuousOn (bFun ρ) (Icc 0 1) :=
  p_cont_of_anti (by positivity) (antitoneOn_balanceFun hρ) fun _ _ ↦ balanceFun_sub_le_mul_sqrt hρ

end Papers.arxiv_2311_13219
end

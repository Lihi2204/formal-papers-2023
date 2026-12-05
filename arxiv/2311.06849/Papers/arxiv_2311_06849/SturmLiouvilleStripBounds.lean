module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Constantinou, C. Xenophontos, "Analytic
   regularity for a singularly perturbed fourth order reaction-diffusion boundary value
   problem", arXiv:2311.06849, https://arxiv.org/abs/2311.06849. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06849.SturmLiouvilleComplexStrip
public import Papers.arxiv_2311_06849.SturmLiouvilleRealEnergy

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex Strip Cauchy Estimates and Bounded-Forcing Absorption

This module establishes Cauchy estimates on `stripDomain R`, constructs a common strip radius
$R_0 > 0$ for `IsModelBVPData`, proves the base-case strip absorption bound for bounded forcing
(`j = 0, 1`), and derives uniform derivative bounds from weighted holomorphic strip bounds.

## Main declarations

- `differentiableOn_iteratedDeriv_of_isOpen`, `complex_deriv_le_on_strip`,
  `complex_iteratedDeriv2_strip_weight_le`, `complex_iteratedDeriv_eq_within_of_Icc`: Cauchy
  estimates on `stripDomain R` and agreement with real interval derivatives on $[0, 1]$.
- `complex_analytic_data_strip_setup`: choice of common strip radius $R_0 > 0$ and holomorphic
  coefficient bounds for `IsModelBVPData`.
- `strip_weight_integral_le`, `strip_ratio_mono`: weighted ray-integral absorption helpers.
- `complex_sl_strip_bound_of_bounded`, `exists_complex_sl_strip_bound_of_bounded`: complex strip
  bounds for $-(\alpha w')' + \beta w = g$ with uniformly bounded holomorphic $g_{\mathrm{ext}}$.
- `supNormI_iteratedDerivWithin_of_strip_weight`, `supNormI_iteratedDeriv_of_strip_weight`: uniform
  Cauchy derivative estimates $\|w^{(n)}\|_{\infty, I} \le M_W e^k (e / R_0)^n n!$.

## Source correspondence

- Supports Section 3.2 (`\label{thm:main0}`) outer asymptotic regularity bounds.
-/

namespace Papers.arxiv_2311_06849

open scoped BigOperators ContDiff Interval NNReal Topology
open Filter MeasureTheory Metric Set

public section

/-! ### Section 1: Cauchy Strip Helpers and Analytic Data Setup -/

/-- Every iterated derivative of a holomorphic function on an open set `U ⊆ ℂ` is holomorphic
on `U`. -/
theorem differentiableOn_iteratedDeriv_of_isOpen {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (n : ℕ) : DifferentiableOn ℂ (iteratedDeriv n F) U := by
  induction n with
  | zero => simpa using hF
  | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv hU

/-- Cauchy first-derivative bound between nested strips `stripDomain R₁ ⊂ stripDomain R₂`. -/
theorem complex_deriv_le_on_strip {R₁ R₂ M : ℝ} (hR : R₁ < R₂) (_hM : 0 ≤ M) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (stripDomain R₂))
    (hbound : ∀ z ∈ stripDomain R₂, ‖F z‖ ≤ M) {z : ℂ} (hz : z ∈ stripDomain R₁) :
    ‖deriv F z‖ ≤ M / (R₂ - R₁) := by
  set ρ : ℝ := R₂ - R₁
  have hρ_pos : 0 < ρ := sub_pos.mpr hR
  have hρ_lt : ρ < stripDist R₂ z := by
    rw [stripDist_def]
    have hz1 : ‖z - (projI z : ℂ)‖ < R₁ := mem_stripDomain_iff R₁ z |>.mp hz
    dsimp [ρ]; linarith
  have hcb_sub : Metric.closedBall z ρ ⊆ stripDomain R₂ :=
    closedBall_subset_stripDomain_of_lt hρ_lt
  have hdc : DiffContOnCl ℂ F (Metric.ball z ρ) :=
    (hF.mono (Metric.closure_ball_subset_closedBall.trans hcb_sub)).diffContOnCl
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ_pos hdc fun ζ hζ ↦ ?_
  exact hbound ζ (hcb_sub (Metric.sphere_subset_closedBall hζ))

/-- Cauchy second-derivative estimate on `stripDomain R` preserving strip-weight growth
with an $O((m + 3)^2 / R^2)$ prefactor. -/
theorem complex_iteratedDeriv2_strip_weight_le {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M) (m : ℕ)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F (stripDomain R))
    (hbound : ∀ z ∈ stripDomain R, ‖F z‖ ≤ M * (R / stripDist R z) ^ m)
    {z : ℂ} (hz : z ∈ stripDomain R) :
    ‖iteratedDeriv 2 F z‖ ≤
      (2 * Real.exp 1 * ((m : ℝ) + 3) ^ 2 / R ^ 2) * M * (R / stripDist R z) ^ (m + 2) := by
  set d : ℝ := stripDist R z
  have hd_pos : 0 < d := stripDist_pos hz
  set ρ : ℝ := d / ((m : ℝ) + 3)
  have hm3_pos : (0 : ℝ) < (m : ℝ) + 3 := by positivity
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  have hρ_pos : 0 < ρ := div_pos hd_pos hm3_pos
  have hρ_lt : ρ < d := (div_lt_iff₀ hm3_pos).mpr (by nlinarith)
  have hcb_sub : Metric.closedBall z ρ ⊆ stripDomain R :=
    closedBall_subset_stripDomain_of_lt hρ_lt
  have hdc : DiffContOnCl ℂ F (Metric.ball z ρ) :=
    (hF.mono (Metric.closure_ball_subset_closedBall.trans hcb_sub)).diffContOnCl
  have hexp_ratio : (((m : ℝ) + 3) / ((m : ℝ) + 2)) ^ m ≤ Real.exp 1 := by
    have hge1 : (1 : ℝ) ≤ ((m : ℝ) + 3) / ((m : ℝ) + 2) := by rw [one_le_div hm2_pos]; linarith
    have hpow_le : (((m : ℝ) + 3) / ((m : ℝ) + 2)) ^ m ≤
        (((m : ℝ) + 3) / ((m : ℝ) + 2)) ^ (m + 2) :=
      pow_le_pow_right₀ hge1 (Nat.le_add_right m 2)
    have h1_add : ((m : ℝ) + 3) / ((m : ℝ) + 2) = 1 / ((m : ℝ) + 2) + 1 := by
      field_simp [hm2_pos.ne']; ring
    have hexp_step : (((m : ℝ) + 3) / ((m : ℝ) + 2)) ^ (m + 2) ≤ Real.exp 1 := by
      rw [h1_add]
      calc (1 / ((m : ℝ) + 2) + 1) ^ (m + 2)
          ≤ (Real.exp (1 / ((m : ℝ) + 2))) ^ (m + 2) :=
            pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) (m + 2)
        _ = Real.exp (((m + 2 : ℕ) : ℝ) * (1 / ((m : ℝ) + 2))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp 1 := by congr 1; push_cast; field_simp [hm2_pos.ne']
    exact hpow_le.trans hexp_step
  have hsphere : ∀ ζ ∈ Metric.sphere z ρ, ‖F ζ‖ ≤ M * Real.exp 1 * (R / d) ^ m := by
    intro ζ hζ
    have hdist : ‖ζ - z‖ = ρ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hζ
    have hζ_mem : ζ ∈ stripDomain R := hcb_sub (Metric.sphere_subset_closedBall hζ)
    have hζ_dist : d * ((m : ℝ) + 2) / ((m : ℝ) + 3) ≤ stripDist R ζ := by
      have hlip := stripDist_sub_norm_le R z ζ
      rw [hdist] at hlip
      calc d * ((m : ℝ) + 2) / ((m : ℝ) + 3) = d - d / ((m : ℝ) + 3) := by
            field_simp [hm3_pos.ne']; ring
        _ ≤ stripDist R ζ := hlip
    have hζ_dpos : 0 < d * ((m : ℝ) + 2) / ((m : ℝ) + 3) := by positivity
    have hratio : R / stripDist R ζ ≤ (R / d) * (((m : ℝ) + 3) / ((m : ℝ) + 2)) := by
      calc R / stripDist R ζ ≤ R / (d * ((m : ℝ) + 2) / ((m : ℝ) + 3)) :=
            div_le_div_of_nonneg_left hR.le hζ_dpos hζ_dist
        _ = (R / d) * (((m : ℝ) + 3) / ((m : ℝ) + 2)) := by
            field_simp [hd_pos.ne', hm2_pos.ne', hm3_pos.ne']
    calc ‖F ζ‖ ≤ M * (R / stripDist R ζ) ^ m := hbound ζ hζ_mem
      _ ≤ M * ((R / d) * (((m : ℝ) + 3) / ((m : ℝ) + 2))) ^ m := by
          gcongr; exact div_nonneg hR.le (stripDist_pos hζ_mem).le
      _ = M * ((((m : ℝ) + 3) / ((m : ℝ) + 2)) ^ m) * (R / d) ^ m := by rw [mul_pow]; ring
      _ ≤ M * Real.exp 1 * (R / d) ^ m := by gcongr
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hρ_pos hdc hsphere
  calc ‖iteratedDeriv 2 F z‖
      ≤ ((2 : ℕ).factorial : ℝ) * (M * Real.exp 1 * (R / d) ^ m) / ρ ^ 2 := hcauchy
    _ = (2 * Real.exp 1 * ((m : ℝ) + 3) ^ 2 / R ^ 2) * M * (R / d) ^ (m + 2) := by
        dsimp [ρ]; rw [pow_add]
        field_simp [hR.ne', hd_pos.ne', hm3_pos.ne']

/-- Agreement of holomorphic derivatives on `stripDomain R₀` with real within-interval
derivatives on $[0, 1]$ (including at the endpoints $0$ and $1$). -/
theorem complex_iteratedDeriv_eq_within_of_Icc {R₀ : ℝ} (hR₀ : 0 < R₀) {w : ℝ → ℝ}
    (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1)) {W : ℂ → ℂ}
    (hW : DifferentiableOn ℂ W (stripDomain R₀))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) (n : ℕ) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      iteratedDeriv n W (x : ℂ) = ((iteratedDerivWithin n w (Icc (0 : ℝ) 1) x : ℝ) : ℂ) := by
  let s : Set ℝ := Icc (0 : ℝ) 1
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc zero_lt_one
  have hU_open : IsOpen (stripDomain R₀) := isOpen_stripDomain R₀
  induction n with
  | zero => intro x hx; simpa using hW_eq x hx
  | succ n ih =>
      intro x hx
      have hWn_diff := differentiableOn_iteratedDeriv_of_isOpen hU_open hW n
      have hx_mem : (x : ℂ) ∈ stripDomain R₀ := Icc_subset_stripDomain hR₀ hx
      have hd_W : HasDerivAt (iteratedDeriv n W) (iteratedDeriv (n + 1) W (x : ℂ)) (x : ℂ) := by
        rw [iteratedDeriv_succ]
        exact (hWn_diff.differentiableAt (hU_open.mem_nhds hx_mem)).hasDerivAt
      have hd_W_real : HasDerivWithinAt (fun t : ℝ ↦ iteratedDeriv n W (t : ℂ))
          (iteratedDeriv (n + 1) W (x : ℂ)) s x := by
        have hd1 := hasDerivAt_comp_affine_ofReal (a := 0) (b := 1) (by simpa using hd_W)
        simpa using hd1.hasDerivWithinAt
      have hd_w_within : HasDerivWithinAt (iteratedDerivWithin n w s)
          (iteratedDerivWithin (n + 1) w s x) s x := by
        rw [iteratedDerivWithin_succ]
        exact (hw.differentiableOn_iteratedDerivWithin (by simp : (n : ℕ∞ω) < ⊤) hs x
          hx).hasDerivWithinAt
      have hd_w_real := hd_w_within.ofReal_comp
      have heq_s : EqOn (fun t : ℝ ↦ iteratedDeriv n W (t : ℂ))
          (fun t : ℝ ↦ ((iteratedDerivWithin n w s t : ℝ) : ℂ)) s := ih
      exact (hs x hx).eq_deriv s (hd_W_real.congr heq_s.symm (heq_s hx).symm) hd_w_real

/-- Choice of common strip radius $R_0 > 0$ for `IsModelBVPData` together with holomorphic
Taylor extensions `taylorStripExt α`, `taylorStripExt β`, `taylorStripExt f` and all strip
coercivity/boundedness estimates on `stripDomain (2 * R₀)` and `stripDomain R₀`. -/
theorem complex_analytic_data_strip_setup {α β f : ℝ → ℝ} {Cα γα Cβ γβ Cf γf αmin : ℝ}
    (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ) (hCf : 0 < Cf) (hγf : 0 < γf)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hf : IsAnalyticBoundOnI f Cf γf)
    (hαmin : 0 < αmin) (hα_lb : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x) :
    ∃ R₀ : ℝ, 0 < R₀ ∧ (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2 ∧
      let α_ext := taylorStripExt α
      let β_ext := taylorStripExt β
      let f_ext := taylorStripExt f
      DifferentiableOn ℂ α_ext (stripDomain (2 * R₀)) ∧
      DifferentiableOn ℂ β_ext (stripDomain (2 * R₀)) ∧
      DifferentiableOn ℂ f_ext (stripDomain (2 * R₀)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, α_ext (x : ℂ) = (α x : ℂ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, β_ext (x : ℂ) = (β x : ℂ)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, f_ext (x : ℂ) = (f x : ℂ)) ∧
      (∀ z ∈ stripDomain (2 * R₀), αmin / 2 ≤ ‖α_ext z‖) ∧
      (∀ z ∈ stripDomain (2 * R₀), ‖α_ext z‖ ≤ 2 * Cα) ∧
      (∀ z ∈ stripDomain R₀, ‖deriv α_ext z‖ ≤ 2 * Cα / R₀) ∧
      (∀ z ∈ stripDomain (2 * R₀), ‖β_ext z‖ ≤ 2 * Cβ) ∧
      (∀ z ∈ stripDomain (2 * R₀), ‖f_ext z‖ ≤ 2 * Cf) := by
  set γmax : ℝ := max γα (max γβ (max γf 1))
  have hγmax_ge1 : (1 : ℝ) ≤ γmax :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  set A : ℝ := max (4 * γmax) (max (4 * Cα * γα / αmin) (4 * Cβ / αmin + 1))
  have hA3 : 4 * Cβ / αmin + 1 ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA_pos : 0 < A := by
    have : (1 : ℝ) ≤ 4 * Cβ / αmin + 1 := by
      linarith [show (0 : ℝ) ≤ 4 * Cβ / αmin by positivity]
    exact lt_of_lt_of_le zero_lt_one (this.trans hA3)
  set R₀ : ℝ := 1 / (2 * A)
  have hR₀_pos : 0 < R₀ := by positivity
  have h2R₀_eq : 2 * R₀ = 1 / A := by dsimp [R₀]; ring
  have hA1 : 4 * γmax ≤ A := le_max_left _ _
  have hA2 : 4 * Cα * γα / αmin ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have h2R₀_γα : 2 * R₀ ≤ 1 / (4 * γα) := by
    rw [h2R₀_eq]; exact one_div_le_one_div_of_le (by positivity)
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)).trans hA1)
  have h2R₀_γβ : 2 * R₀ ≤ 1 / (4 * γβ) := by
    rw [h2R₀_eq]; refine one_div_le_one_div_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left ((le_max_left _ _).trans (le_max_right _ _))
      (by norm_num)).trans hA1
  have h2R₀_γf : 2 * R₀ ≤ 1 / (4 * γf) := by
    rw [h2R₀_eq]; refine one_div_le_one_div_of_le (by positivity) ?_
    exact (mul_le_mul_of_nonneg_left
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      (by norm_num)).trans hA1
  have h2R₀_γα2 : 2 * R₀ ≤ 1 / (2 * γα) := h2R₀_γα.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have h2R₀_γβ2 : 2 * R₀ ≤ 1 / (2 * γβ) := h2R₀_γβ.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have h2R₀_γf2 : 2 * R₀ ≤ 1 / (2 * γf) := h2R₀_γf.trans (by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith)
  have hR₀_small : (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2 := by
    have hA_sq : 16 * Cβ / αmin ≤ A ^ 2 := by
      have h1 : 16 * Cβ / αmin ≤ 4 * (4 * Cβ / αmin + 1) := by
        rw [show 16 * Cβ / αmin = 4 * (4 * Cβ / αmin) by ring]; linarith
      have hA_ge4 : 4 ≤ A := by linarith
      calc 16 * Cβ / αmin ≤ 4 * (4 * Cβ / αmin + 1) := h1
        _ ≤ A * A := mul_le_mul hA_ge4 hA3 (by positivity) hA_pos.le
        _ = A ^ 2 := by ring
    calc (8 * Cβ / αmin) * R₀ ^ 2 = (16 * Cβ / αmin) / (8 * A ^ 2) := by dsimp [R₀]; ring
      _ ≤ A ^ 2 / (8 * A ^ 2) := div_le_div_of_nonneg_right hA_sq (by positivity)
      _ = 1 / 8 := by field_simp [hA_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hα_diff := taylorStripExt_differentiableOn hCα hγα hα (by positivity) h2R₀_γα
  have hβ_diff := taylorStripExt_differentiableOn hCβ hγβ hβ (by positivity) h2R₀_γβ
  have hf_diff := taylorStripExt_differentiableOn hCf hγf hf (by positivity) h2R₀_γf
  have hα_ub : ∀ z ∈ stripDomain (2 * R₀), ‖taylorStripExt α z‖ ≤ 2 * Cα := fun _ hz ↦
    taylorStripExt_norm_le hCα hγα hα h2R₀_γα2 hz
  have hβ_ub : ∀ z ∈ stripDomain (2 * R₀), ‖taylorStripExt β z‖ ≤ 2 * Cβ := fun _ hz ↦
    taylorStripExt_norm_le hCβ hγβ hβ h2R₀_γβ2 hz
  have hf_ub : ∀ z ∈ stripDomain (2 * R₀), ‖taylorStripExt f z‖ ≤ 2 * Cf := fun _ hz ↦
    taylorStripExt_norm_le hCf hγf hf h2R₀_γf2 hz
  have hα_lb_c : ∀ z ∈ stripDomain (2 * R₀), αmin / 2 ≤ ‖taylorStripExt α z‖ := by
    intro z hz
    have hdev := taylorStripExt_sub_projI_norm_le hCα hγα hα h2R₀_γα2 hz
    have hdev_le : 2 * Cα * γα * (2 * R₀) ≤ αmin / 2 := by
      rw [h2R₀_eq]
      calc 2 * Cα * γα * (1 / A) = (4 * Cα * γα / A) * (1 / 2) := by ring
        _ ≤ αmin * (1 / 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
            rw [div_le_iff₀ hA_pos]
            calc 4 * Cα * γα = αmin * (4 * Cα * γα / αmin) := by field_simp [hαmin.ne']
              _ ≤ αmin * A := mul_le_mul_of_nonneg_left hA2 hαmin.le
        _ = αmin / 2 := by ring
    have hproj_lb : αmin ≤ ‖(α (projI z) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (lt_of_lt_of_le hαmin (hα_lb _
        (projI_mem_Icc z))).le]
      exact hα_lb _ (projI_mem_Icc z)
    have htri := norm_sub_norm_le (α (projI z) : ℂ) (taylorStripExt α z)
    rw [norm_sub_rev (α (projI z) : ℂ)] at htri
    linarith
  have hα'_ub : ∀ z ∈ stripDomain R₀, ‖deriv (taylorStripExt α) z‖ ≤ 2 * Cα / R₀ := by
    intro z hz
    simpa [show 2 * R₀ - R₀ = R₀ by ring] using
      complex_deriv_le_on_strip (by linarith : R₀ < 2 * R₀) (by positivity) hα_diff hα_ub hz
  refine ⟨R₀, hR₀_pos, hR₀_small, hα_diff, hβ_diff, hf_diff,
    (fun _ hx ↦ taylorStripExt_eq_of_mem_Icc α hx),
    (fun _ hx ↦ taylorStripExt_eq_of_mem_Icc β hx),
    (fun _ hx ↦ taylorStripExt_eq_of_mem_Icc f hx),
    hα_lb_c, hα_ub, hα'_ub, hβ_ub, hf_ub⟩


/-- Weighted ray-integral estimate for $(r / (r - t a))^p$ on $[0, t_1]$. -/
theorem strip_weight_integral_le {p : ℕ} (hp : 2 ≤ p) {r a t₁ : ℝ}
    (hr : 0 < r) (ha0 : 0 ≤ a) (har : a < r) (ht0 : 0 ≤ t₁) (ht1 : t₁ ≤ 1) :
    a * ∫ t in (0 : ℝ)..t₁, (r / (r - t * a)) ^ p ≤
      (r / ((p : ℝ) - 1)) * (r / (r - t₁ * a)) ^ (p - 1) := by
  set q : ℕ := p - 1
  have hq1 : 1 ≤ q := by omega
  have hp_eq : p = q + 1 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_real : (p : ℝ) - 1 = (q : ℝ) := by rw [hp_eq]; push_cast; ring
  have hden_pos : ∀ t ∈ Icc (0 : ℝ) t₁, 0 < r - t * a := fun t ht ↦ by
    have hta : t * a ≤ 1 * a := mul_le_mul_of_nonneg_right (ht.2.trans ht1) ha0
    linarith
  let G : ℝ → ℝ := fun t ↦ (r ^ (q + 1) / (q : ℝ)) * ((r - t * a) ^ q)⁻¹
  have hG_deriv : ∀ t ∈ Icc (0 : ℝ) t₁, HasDerivAt G (a * (r / (r - t * a)) ^ p) t := by
    intro t ht
    have hrt := hden_pos t ht
    have hlin : HasDerivAt (fun s : ℝ ↦ r - s * a) (-a) t := by
      simpa using (hasDerivAt_const t r).fun_sub ((hasDerivAt_id t).mul_const a)
    have hpow : HasDerivAt (fun s : ℝ ↦ (r - s * a) ^ q)
        ((q : ℝ) * (r - t * a) ^ (q - 1) * (-a)) t := by
      convert hlin.pow q using 1
    have hinv := (hpow.fun_inv (pow_ne_zero q hrt.ne')).const_mul (r ^ (q + 1) / (q : ℝ))
    refine hinv.congr_deriv ?_
    have hpow_q : (r - t * a) ^ q = (r - t * a) ^ (q - 1) * (r - t * a) := by
      conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ]
    rw [hp_eq, div_pow]
    have h1 : (r - t * a) ^ (q - 1) ≠ 0 := pow_ne_zero _ hrt.ne'
    have h2 : (r - t * a) ^ q ≠ 0 := pow_ne_zero _ hrt.ne'
    calc (r ^ (q + 1) / (q : ℝ)) *
          (-((q : ℝ) * (r - t * a) ^ (q - 1) * (-a)) / ((r - t * a) ^ q) ^ 2)
        = (r ^ (q + 1) * a) *
            ((r - t * a) ^ (q - 1) / ((r - t * a) ^ q * (r - t * a) ^ q)) := by
          field_simp [hq_pos.ne', h2]
      _ = (r ^ (q + 1) * a) / ((r - t * a) ^ q * (r - t * a)) := by
          rw [hpow_q]; field_simp [h1, hrt.ne']
      _ = a * (r ^ (q + 1) / (r - t * a) ^ (q + 1)) := by rw [pow_succ]; ring
  have hcont_int : ContinuousOn (fun t : ℝ ↦ a * (r / (r - t * a)) ^ p) (Icc (0 : ℝ) t₁) :=
    continuousOn_const.mul ((continuousOn_const.div (continuousOn_const.sub
      (continuousOn_id.mul continuousOn_const)) fun t ht ↦ (hden_pos t ht).ne').pow p)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht ↦ by
    rw [uIcc_of_le ht0] at ht; exact hG_deriv t ht) (hcont_int.intervalIntegrable_of_Icc ht0)
  rw [← intervalIntegral.integral_const_mul, hftc]
  have hG0 : 0 ≤ G 0 := by dsimp [G]; rw [zero_mul, sub_zero]; positivity
  have hGt₁ : G t₁ = (r / ((p : ℝ) - 1)) * (r / (r - t₁ * a)) ^ (p - 1) := by
    dsimp [G]; rw [hq_real, div_pow, pow_succ]; ring
  linarith

/-- Monotonicity of the strip weight ratio $r / \mathrm{dist}(w, \partial S_r)$ in $r$. -/
theorem strip_ratio_mono {r R₀ : ℝ} (hrR : r < R₀) {w : ℂ} (hw : w ∈ stripDomain r) :
    R₀ / stripDist R₀ w ≤ r / stripDist r w := by
  have hdw : 0 < stripDist r w := stripDist_pos hw
  have hd0 : 0 < stripDist R₀ w := stripDist_pos (stripDomain_mono hrR.le hw)
  have hdist_nn : 0 ≤ ‖w - (projI w : ℂ)‖ := norm_nonneg _
  simp only [stripDist_def] at hdw hd0 ⊢
  rw [div_le_div_iff₀ hd0 hdw]
  nlinarith

/-- Complex strip bound for $-(\alpha w')' + \beta w = g$ when `g_ext` is uniformly bounded by
`Mg` on `stripDomain R₀` (`j = 0, 1` cases). -/
theorem complex_sl_strip_bound_of_bounded {α β : ℝ → ℝ} {R₀ Cα γα Cβ γβ αmin : ℝ}
    (hR₀ : 0 < R₀) (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    {α_ext β_ext : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hα_lb_c : ∀ z ∈ stripDomain R₀, αmin / 2 ≤ ‖α_ext z‖)
    (hβ_ub_c : ∀ z ∈ stripDomain R₀, ‖β_ext z‖ ≤ 2 * Cβ)
    (hR₀_small : (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2) :
    ∃ C_base : ℝ, 0 < C_base ∧
      ∀ (g : ℝ → ℝ) (g_ext : ℂ → ℂ) (w : ℝ → ℝ) (W P : ℂ → ℂ) (Mg : ℝ),
        0 ≤ Mg →
        ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
        DifferentiableOn ℂ g_ext (stripDomain R₀) →
        (∀ x ∈ Icc (0 : ℝ) 1, g_ext (x : ℂ) = (g x : ℂ)) →
        (∀ z ∈ stripDomain R₀, ‖g_ext z‖ ≤ Mg) →
        DifferentiableOn ℂ W (stripDomain R₀) →
        DifferentiableOn ℂ P (stripDomain R₀) →
        (∀ z ∈ stripDomain R₀, HasDerivAt W (P z / α_ext z) z) →
        (∀ z ∈ stripDomain R₀, HasDerivAt P (β_ext z * W z - g_ext z) z) →
        (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) →
        (∀ x ∈ Icc (0 : ℝ) 1, P (x : ℂ) = ((α x * derivWithin w (Icc (0 : ℝ) 1) x : ℝ) : ℂ)) →
        ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ C_base * (Mg + |w 0| + |w 1|) := by
  obtain ⟨Cw, Cq, hCw, hCq, hreal⟩ :=
    sturmLiouville_real_bound_of_bounded hCα hγα hCβ hγβ hα hβ hαmin hα_lb_real hβ_lb_real
  set C_base : ℝ := 2 * (Cw + (2 * R₀ / αmin) * Cq + 2 * R₀ ^ 2 / αmin)
  have hC_base_pos : 0 < C_base := by positivity
  refine ⟨C_base, hC_base_pos, fun g g_ext w W P Mg hMg hg hw hode hg_ext _hg_eq hg_ub
      hW hP hW_deriv hP_deriv hW_eq hP_eq z hz ↦ ?_⟩
  have hg_real_ub : ∀ x ∈ Icc (0 : ℝ) 1, |g x| ≤ Mg := fun x hx ↦ by
    simpa [_hg_eq x hx] using hg_ub (x : ℂ) (Icc_subset_stripDomain hR₀ hx)
  obtain ⟨hw_sup, hp_real⟩ := hreal g w Mg hMg hg hw hode hg_real_ub
  set r : ℝ := (‖z - (projI z : ℂ)‖ + R₀) / 2
  have hz_norm_lt : ‖z - (projI z : ℂ)‖ < R₀ := mem_stripDomain_iff R₀ z |>.mp hz
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg (z - (projI z : ℂ))]
  have hr_lt : r < R₀ := by dsimp [r]; linarith
  have hz_r : z ∈ stripDomain r := by rw [mem_stripDomain_iff]; dsimp [r]; linarith
  have hcomp := isCompact_closure_stripDomain r
  have hcl_sub : closure (stripDomain r) ⊆ stripDomain R₀ := closure_stripDomain_subset hr_lt
  have hne : (closure (stripDomain r)).Nonempty := ⟨0, subset_closure (zero_mem_stripDomain hr_pos)⟩
  obtain ⟨zmax, hzmax_cl, hzmax_max⟩ :=
    hcomp.exists_isMaxOn hne (hW.continuousOn.mono hcl_sub).norm
  set Mr : ℝ := ‖W zmax‖
  have hMr_nn : 0 ≤ Mr := norm_nonneg _
  have hW_r : ∀ w' ∈ closure (stripDomain r), ‖W w'‖ ≤ Mr := fun w' hw' ↦ hzmax_max hw'
  have hzmax_norm_le : ‖zmax - (projI zmax : ℂ)‖ ≤ r := by
    have hcont : Continuous (fun w' : ℂ ↦ ‖w' - (projI w' : ℂ)‖) :=
      (continuous_id.sub (Complex.continuous_ofReal.comp continuous_projI)).norm
    exact (isClosed_Iic.preimage hcont).closure_subset_iff.mpr
      (fun w' hw' ↦ (mem_stripDomain_iff r w' |>.mp hw').le) hzmax_cl
  let x₀ : ℝ := projI zmax
  have hx₀ : x₀ ∈ Icc (0 : ℝ) 1 := projI_mem_Icc zmax
  let c₀ : ℂ := (x₀ : ℂ)
  let ζ : ℂ := zmax - c₀
  let γ : ℝ → ℂ := fun t ↦ c₀ + (t : ℂ) * ζ
  have hγ_mem_R₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ stripDomain R₀ := fun t ht ↦ by
    have hsmul : γ t = (1 - t) • c₀ + t • zmax := by simp [γ, ζ, Complex.real_smul]; ring
    rw [hsmul]
    exact convex_stripDomain R₀ (Icc_subset_stripDomain hR₀ hx₀) (hcl_sub hzmax_cl)
      (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hγ_mem_cl : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ closure (stripDomain r) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa [γ, ζ] using hzmax_cl
    · refine subset_closure ?_; rw [mem_stripDomain_iff]
      have hdist : ‖γ t - (projI (γ t) : ℂ)‖ = t * ‖zmax - (projI zmax : ℂ)‖ := by
        rw [projI_segment_eq zmax ht]
        have hsub : γ t - (projI zmax : ℂ) = (t : ℂ) * (zmax - (projI zmax : ℂ)) := by
          dsimp [γ, ζ, c₀, x₀]; ring
        rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      rw [hdist]
      calc t * ‖zmax - (projI zmax : ℂ)‖ ≤ t * r := mul_le_mul_of_nonneg_left hzmax_norm_le ht.1
        _ < 1 * r := mul_lt_mul_of_pos_right ht_lt hr_pos
        _ = r := one_mul r
  have hγ_cont : Continuous γ := by dsimp [γ]; fun_prop
  have hW_ftc : W zmax - W c₀ = ∫ t in (0 : ℝ)..1, ζ * (P (γ t) / α_ext (γ t)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ W (γ s)) (ζ * (P (γ t) / α_ext (γ t))) t := fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht
      simpa [Complex.real_smul, smul_eq_mul] using
        hasDerivAt_comp_affine_ofReal (a := c₀) (b := ζ) (hW_deriv (γ t) (hγ_mem_R₀ t ht))
    have hcont : ContinuousOn (fun t : ℝ ↦ ζ * (P (γ t) / α_ext (γ t))) (Icc (0 : ℝ) 1) :=
      continuousOn_const.mul ((hP.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem_R₀ t ht).div (hα_ext.continuousOn.comp hγ_cont.continuousOn fun t ht ↦
        hγ_mem_R₀ t ht) fun t ht ↦
          norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hα_lb_c (γ t) (hγ_mem_R₀ t ht))))
    simpa [γ, ζ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc zero_le_one)).symm
  have hP_ftc : ∀ t ∈ Icc (0 : ℝ) 1, P (γ t) - P c₀ =
      ∫ s in (0 : ℝ)..t, ζ * (β_ext (γ s) * W (γ s) - g_ext (γ s)) := fun t ht ↦ by
    have hd : ∀ s ∈ uIcc (0 : ℝ) t,
        HasDerivAt (fun u : ℝ ↦ P (γ u)) (ζ * (β_ext (γ s) * W (γ s) - g_ext (γ s))) s :=
      fun s hs ↦ by
        rw [uIcc_of_le ht.1] at hs
        simpa [Complex.real_smul, smul_eq_mul] using
          hasDerivAt_comp_affine_ofReal (a := c₀) (b := ζ)
            (hP_deriv (γ s) (hγ_mem_R₀ s (Icc_subset_Icc_right ht.2 hs)))
    have hcont : ContinuousOn (fun s : ℝ ↦ ζ * (β_ext (γ s) * W (γ s) - g_ext (γ s)))
        (Icc (0 : ℝ) t) :=
      continuousOn_const.mul (((hβ_ext.continuousOn.comp hγ_cont.continuousOn fun s hs ↦
        hγ_mem_R₀ s (Icc_subset_Icc_right ht.2 hs)).mul (hW.continuousOn.comp hγ_cont.continuousOn
        fun s hs ↦ hγ_mem_R₀ s (Icc_subset_Icc_right ht.2 hs))).sub
        (hg_ext.continuousOn.comp hγ_cont.continuousOn fun s hs ↦
          hγ_mem_R₀ s (Icc_subset_Icc_right ht.2 hs)))
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont.intervalIntegrable_of_Icc ht.1)).symm
  have hζ_le : ‖ζ‖ ≤ R₀ := le_trans hzmax_norm_le hr_lt.le
  set E : ℝ := Mg + |w 0| + |w 1|
  have hE_eq : |w 0| + |w 1| + Mg = E := by dsimp [E]; ring
  have hWc₀_bd : ‖W c₀‖ ≤ Cw * E := by
    rw [hW_eq x₀ hx₀, Complex.norm_real, Real.norm_eq_abs, ← hE_eq]
    exact (abs_le_supNormI hw.continuousOn hx₀).trans hw_sup
  have hPc₀_bd : ‖P c₀‖ ≤ Cq * E := by
    rw [hP_eq x₀ hx₀, Complex.norm_real, Real.norm_eq_abs, ← hE_eq]
    exact hp_real x₀ hx₀
  have hP_bd : ∀ t ∈ Icc (0 : ℝ) 1, ‖P (γ t)‖ ≤ Cq * E + R₀ * (2 * Cβ * Mr + Mg) := fun t ht ↦ by
    have hsub : ‖P (γ t) - P c₀‖ ≤ R₀ * (2 * Cβ * Mr + Mg) := by
      rw [hP_ftc t ht]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := R₀ * (2 * Cβ * Mr + Mg)) fun s hs ↦ ?_).trans ?_
      · rw [uIoc_of_le ht.1] at hs
        have hsm := Icc_subset_Icc_right ht.2 (Ioc_subset_Icc_self hs)
        have hγs := hγ_mem_R₀ s hsm
        rw [norm_mul]
        refine mul_le_mul hζ_le ?_ (norm_nonneg _) hR₀.le
        calc ‖β_ext (γ s) * W (γ s) - g_ext (γ s)‖
            ≤ ‖β_ext (γ s)‖ * ‖W (γ s)‖ + ‖g_ext (γ s)‖ := by
              simpa [norm_mul] using norm_sub_le (β_ext (γ s) * W (γ s)) (g_ext (γ s))
          _ ≤ (2 * Cβ) * Mr + Mg := by
              gcongr; exacts [hβ_ub_c (γ s) hγs, hW_r (γ s) (hγ_mem_cl s hsm), hg_ub (γ s) hγs]
      · rw [sub_zero, abs_of_nonneg ht.1]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left ht.2 (by positivity : 0 ≤ R₀ * (2 * Cβ * Mr + Mg))
    calc ‖P (γ t)‖ = ‖P c₀ + (P (γ t) - P c₀)‖ := by ring_nf
      _ ≤ ‖P c₀‖ + ‖P (γ t) - P c₀‖ := norm_add_le _ _
      _ ≤ Cq * E + R₀ * (2 * Cβ * Mr + Mg) := add_le_add hPc₀_bd hsub
  have hW_int_bd : ‖W zmax - W c₀‖ ≤
      (2 * R₀ / αmin) * (Cq * E + R₀ * (2 * Cβ * Mr + Mg)) := by
    rw [hW_ftc]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := (2 * R₀ / αmin) * (Cq * E + R₀ * (2 * Cβ * Mr + Mg))) fun t ht ↦ ?_).trans (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    have htm := Ioc_subset_Icc_self ht
    rw [norm_mul, norm_div]
    have hdiv_le : ‖P (γ t)‖ / ‖α_ext (γ t)‖ ≤
        (Cq * E + R₀ * (2 * Cβ * Mr + Mg)) / (αmin / 2) :=
      div_le_div₀ (by positivity) (hP_bd t htm) (by positivity) (hα_lb_c (γ t) (hγ_mem_R₀ t htm))
    calc ‖ζ‖ * (‖P (γ t)‖ / ‖α_ext (γ t)‖)
        ≤ R₀ * ((Cq * E + R₀ * (2 * Cβ * Mr + Mg)) / (αmin / 2)) :=
          mul_le_mul hζ_le hdiv_le (by positivity) hR₀.le
      _ = (2 * R₀ / αmin) * (Cq * E + R₀ * (2 * Cβ * Mr + Mg)) := by ring
  have hMg_E : Mg ≤ E := by dsimp [E]; linarith [abs_nonneg (w 0), abs_nonneg (w 1)]
  have hW_int_E : ‖W zmax - W c₀‖ ≤ (2 * R₀ / αmin) * (Cq * E + R₀ * (2 * Cβ * Mr + E)) :=
    hW_int_bd.trans (by gcongr)
  have hMr_step : Mr ≤ (Cw + (2 * R₀ / αmin) * Cq + 2 * R₀ ^ 2 / αmin) * E +
      ((4 * Cβ / αmin) * R₀ ^ 2) * Mr := by
    calc Mr = ‖W c₀ + (W zmax - W c₀)‖ := by dsimp [Mr]; ring_nf
      _ ≤ ‖W c₀‖ + ‖W zmax - W c₀‖ := norm_add_le _ _
      _ ≤ Cw * E + (2 * R₀ / αmin) * (Cq * E + R₀ * (2 * Cβ * Mr + E)) :=
          add_le_add hWc₀_bd hW_int_E
      _ = (Cw + (2 * R₀ / αmin) * Cq + 2 * R₀ ^ 2 / αmin) * E +
            ((4 * Cβ / αmin) * R₀ ^ 2) * Mr := by ring
  have hcoeff : (4 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2 := by
    rw [show (8 * Cβ / αmin) * R₀ ^ 2 = 2 * ((4 * Cβ / αmin) * R₀ ^ 2) by ring] at hR₀_small
    linarith [show 0 ≤ (4 * Cβ / αmin) * R₀ ^ 2 by positivity]
  have hMr_le : Mr ≤ C_base * E := by
    have h1 := hMr_step.trans (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff hMr_nn) _)
    dsimp [C_base]; linarith
  exact (hW_r z (subset_closure hz_r)).trans hMr_le

/-- Bundled holomorphic extension + strip bound for $-(\alpha w')' + \beta w = g$ with bounded
`g_ext` on `stripDomain R₀`. -/
theorem exists_complex_sl_strip_bound_of_bounded {α β : ℝ → ℝ} {R₀ Cα γα Cβ γβ αmin : ℝ}
    (hR₀ : 0 < R₀) (hCα : 0 < Cα) (hγα : 0 < γα) (hCβ : 0 < Cβ) (hγβ : 0 < γβ)
    (hα : IsAnalyticBoundOnI α Cα γα) (hβ : IsAnalyticBoundOnI β Cβ γβ)
    (hαmin : 0 < αmin) (hα_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, αmin ≤ α x)
    (hβ_lb_real : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ β x)
    {α_ext β_ext : ℂ → ℂ}
    (hα_ext : DifferentiableOn ℂ α_ext (stripDomain R₀))
    (hβ_ext : DifferentiableOn ℂ β_ext (stripDomain R₀))
    (hα_eq : ∀ x ∈ Icc (0 : ℝ) 1, α_ext (x : ℂ) = (α x : ℂ))
    (hβ_eq : ∀ x ∈ Icc (0 : ℝ) 1, β_ext (x : ℂ) = (β x : ℂ))
    (hα_lb_c : ∀ z ∈ stripDomain R₀, αmin / 2 ≤ ‖α_ext z‖)
    (hβ_ub_c : ∀ z ∈ stripDomain R₀, ‖β_ext z‖ ≤ 2 * Cβ)
    (hR₀_small : (8 * Cβ / αmin) * R₀ ^ 2 ≤ 1 / 2) :
    ∃ C_base : ℝ, 0 < C_base ∧
      ∀ (g : ℝ → ℝ) (g_ext : ℂ → ℂ) (w : ℝ → ℝ) (Mg : ℝ),
        0 ≤ Mg →
        ContDiffOn ℝ ⊤ g (Icc (0 : ℝ) 1) →
        ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1) →
        (∀ x ∈ Ioo (0 : ℝ) 1, SturmLiouvilleOp α β w x = g x) →
        DifferentiableOn ℂ g_ext (stripDomain R₀) →
        (∀ x ∈ Icc (0 : ℝ) 1, g_ext (x : ℂ) = (g x : ℂ)) →
        (∀ z ∈ stripDomain R₀, ‖g_ext z‖ ≤ Mg) →
        ∃ W : ℂ → ℂ,
          DifferentiableOn ℂ W (stripDomain R₀) ∧
          (∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ)) ∧
          ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ C_base * (Mg + |w 0| + |w 1|) := by
  obtain ⟨C_base, hC_base, hbound⟩ := complex_sl_strip_bound_of_bounded hR₀ hCα hγα hCβ hγβ
    hα hβ hαmin hα_lb_real hβ_lb_real hα_ext hβ_ext hα_lb_c hβ_ub_c hR₀_small
  refine ⟨C_base, hC_base, fun g g_ext w Mg hMg hg hw hode hg_ext hg_eq hg_ub ↦ ?_⟩
  have hα_ne : ∀ z ∈ stripDomain R₀, α_ext z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hα_lb_c z hz))
  have hα_pos_real : ∀ x ∈ Icc (0 : ℝ) 1, 0 < α x :=
    fun x hx ↦ lt_of_lt_of_le hαmin (hα_lb_real x hx)
  obtain ⟨W, P, hW, _, hW_deriv, hP_deriv, hWP_eq⟩ :=
    exists_complex_sturmLiouville_ext hR₀ hα.contDiffOn hβ.contDiffOn hg hw hα_pos_real hode
      hα_ext hβ_ext hg_ext hα_ne hα_eq hβ_eq hg_eq
  exact ⟨W, hW, fun x hx ↦ (hWP_eq x hx).1, hbound g g_ext w W P Mg hMg hg hw hode hg_ext hg_eq
    hg_ub hW (fun z hz ↦ (hP_deriv z hz).differentiableAt.differentiableWithinAt)
    hW_deriv hP_deriv (fun x hx ↦ (hWP_eq x hx).1) (fun x hx ↦ (hWP_eq x hx).2)⟩


/-! ### Section 4: Single-Constant Derivative Bounds via Strip Cauchy Estimate -/

/-- Uniform within-interval derivative bound on $[0, 1]$ from a weighted holomorphic bound on
`stripDomain R₀`: `supNormI (iteratedDerivWithin n w (Icc 0 1)) ≤ M_W * e^k * (e / R₀)^n * n!`.
-/
theorem supNormI_iteratedDerivWithin_of_strip_weight {R₀ M_W : ℝ} {k : ℕ}
    (hR₀ : 0 < R₀) (hMW : 0 ≤ M_W) {w : ℝ → ℝ} (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (stripDomain R₀))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ))
    (hW_bound : ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ M_W * (R₀ / stripDist R₀ z) ^ k) (n : ℕ) :
    supNormI (iteratedDerivWithin n w (Icc (0 : ℝ) 1)) ≤
      M_W * (Real.exp 1) ^ k * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by
  have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  apply supNormI_le (by positivity)
  intro x hx
  have heq := complex_iteratedDeriv_eq_within_of_Icc hR₀ hw hW hW_eq n x hx
  have hnorm_eq : |iteratedDerivWithin n w (Icc (0 : ℝ) 1) x| = ‖iteratedDeriv n W (x : ℂ)‖ := by
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_eq]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have h0 := hW_bound (x : ℂ) (Icc_subset_stripDomain hR₀ hx)
    rw [stripDist_of_mem_Icc R₀ hx, div_self hR₀.ne', one_pow, mul_one] at h0
    simp only [iteratedDeriv_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]
    exact h0.trans (le_mul_of_one_le_right hMW (one_le_pow₀ hexp1))
  · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have hr_bd : ∀ r : ℝ, 0 < r → r < R₀ →
          ‖iteratedDeriv n W (x : ℂ)‖ ≤ (n.factorial : ℝ) * M_W / r ^ n := fun r hr hrR ↦ by
        have hlt : r < stripDist R₀ (x : ℂ) := by rw [stripDist_of_mem_Icc R₀ hx]; exact hrR
        have hcb := closedBall_subset_stripDomain_of_lt hlt
        have hdc : DiffContOnCl ℂ W (Metric.ball (x : ℂ) r) :=
          (hW.mono (Metric.closure_ball_subset_closedBall.trans hcb)).diffContOnCl
        refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hdc fun ζ hζ ↦ ?_
        simpa using hW_bound ζ (hcb (Metric.sphere_subset_closedBall hζ))
      have hne_bot : (𝓝[<] R₀).NeBot := nhdsWithin_Iio_neBot (le_refl R₀)
      have htend : Tendsto (fun r : ℝ ↦ (n.factorial : ℝ) * M_W / r ^ n)
          (𝓝[<] R₀) (𝓝 ((n.factorial : ℝ) * M_W / R₀ ^ n)) :=
        tendsto_const_nhds.div ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow n)
          (pow_ne_zero n hR₀.ne')
      have hev : ∀ᶠ r in 𝓝[<] R₀, 0 < r ∧ r < R₀ :=
        eventually_nhdsWithin_iff.mpr ((isOpen_Ioi.eventually_mem hR₀).mono fun r hr hr_lt ↦
          ⟨hr, hr_lt⟩)
      have hlim := ge_of_tendsto htend (hev.mono fun r ⟨h1, h2⟩ ↦ hr_bd r h1 h2)
      calc ‖iteratedDeriv n W (x : ℂ)‖ ≤ (n.factorial : ℝ) * M_W / R₀ ^ n := hlim
        _ = M_W * 1 * (1 / R₀) ^ n * (n.factorial : ℝ) := by rw [div_pow, one_pow]; ring
        _ ≤ M_W * (Real.exp 1) ^ 0 * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by
            rw [pow_zero]; gcongr
    · have hn_real : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
      have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
      set ρ : ℝ := R₀ * (n : ℝ) / ((n : ℝ) + (k : ℝ))
      have hρ_pos : 0 < ρ := by positivity
      have hρ_lt : ρ < stripDist R₀ (x : ℂ) := by
        rw [stripDist_of_mem_Icc R₀ hx]; exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)
      have hcb := closedBall_subset_stripDomain_of_lt hρ_lt
      have hdc : DiffContOnCl ℂ W (Metric.ball (x : ℂ) ρ) :=
        (hW.mono (Metric.closure_ball_subset_closedBall.trans hcb)).diffContOnCl
      have hsphere : ∀ ζ ∈ Metric.sphere (x : ℂ) ρ, ‖W ζ‖ ≤ M_W * (Real.exp 1) ^ n := by
        intro ζ hζ
        have hdist : ‖ζ - (x : ℂ)‖ = ρ := by simpa [dist_eq_norm] using Metric.mem_sphere.mp hζ
        have hζ_mem := hcb (Metric.sphere_subset_closedBall hζ)
        have hζ_dist : R₀ * (k : ℝ) / ((n : ℝ) + (k : ℝ)) ≤ stripDist R₀ ζ := by
          have hlip := stripDist_sub_norm_le R₀ (x : ℂ) ζ
          rw [stripDist_of_mem_Icc R₀ hx, hdist] at hlip
          calc R₀ * (k : ℝ) / ((n : ℝ) + (k : ℝ)) = R₀ - ρ := by
                dsimp [ρ]; field_simp [(by positivity : (n : ℝ) + (k : ℝ) ≠ 0)]; ring
            _ ≤ stripDist R₀ ζ := hlip
        have hratio : R₀ / stripDist R₀ ζ ≤ 1 + (n : ℝ) / (k : ℝ) := by
          calc R₀ / stripDist R₀ ζ ≤ R₀ / (R₀ * (k : ℝ) / ((n : ℝ) + (k : ℝ))) :=
                div_le_div_of_nonneg_left hR₀.le (by positivity) hζ_dist
            _ = 1 + (n : ℝ) / (k : ℝ) := by
                field_simp [hR₀.ne', hk_real.ne', (by positivity : (n : ℝ) + (k : ℝ) ≠ 0)]; ring
        have hexp_n : (1 + (n : ℝ) / (k : ℝ)) ^ k ≤ (Real.exp 1) ^ n := by
          rw [add_comm]
          calc ((n : ℝ) / (k : ℝ) + 1) ^ k ≤ (Real.exp ((n : ℝ) / (k : ℝ))) ^ k :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) k
            _ = Real.exp ((k : ℝ) * ((n : ℝ) / (k : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp ((n : ℝ) * 1) := by congr 1; field_simp [hk_real.ne']
            _ = (Real.exp 1) ^ n := Real.exp_nat_mul 1 n
        calc ‖W ζ‖ ≤ M_W * (R₀ / stripDist R₀ ζ) ^ k := hW_bound ζ hζ_mem
          _ ≤ M_W * (1 + (n : ℝ) / (k : ℝ)) ^ k := by
              gcongr; exact div_nonneg hR₀.le (stripDist_pos hζ_mem).le
          _ ≤ M_W * (Real.exp 1) ^ n := by gcongr
      have hcauchy :=
        Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hρ_pos hdc hsphere
      have hexp_k : (1 / ρ) ^ n ≤ (Real.exp 1) ^ k * (1 / R₀) ^ n := by
        have h1ρ : 1 / ρ = (1 / R₀) * ((k : ℝ) / (n : ℝ) + 1) := by
          dsimp [ρ]; field_simp [hR₀.ne', hn_real.ne']; ring
        have hpow_k : ((k : ℝ) / (n : ℝ) + 1) ^ n ≤ (Real.exp 1) ^ k := by
          calc ((k : ℝ) / (n : ℝ) + 1) ^ n ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
                pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
            _ = Real.exp ((n : ℝ) * ((k : ℝ) / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
            _ = Real.exp ((k : ℝ) * 1) := by congr 1; field_simp [hn_real.ne']
            _ = (Real.exp 1) ^ k := Real.exp_nat_mul 1 k
        calc (1 / ρ) ^ n = (1 / R₀) ^ n * ((k : ℝ) / (n : ℝ) + 1) ^ n := by rw [h1ρ, mul_pow]
          _ ≤ (1 / R₀) ^ n * (Real.exp 1) ^ k := by gcongr
          _ = (Real.exp 1) ^ k * (1 / R₀) ^ n := by ring
      calc ‖iteratedDeriv n W (x : ℂ)‖
          ≤ (n.factorial : ℝ) * (M_W * (Real.exp 1) ^ n) / ρ ^ n := hcauchy
        _ = M_W * (Real.exp 1) ^ n * (1 / ρ) ^ n * (n.factorial : ℝ) := by
            rw [div_eq_mul_inv, ← inv_pow, ← one_div]; ring
        _ ≤ M_W * (Real.exp 1) ^ n * ((Real.exp 1) ^ k * (1 / R₀) ^ n) * (n.factorial : ℝ) := by
            gcongr
        _ = M_W * (Real.exp 1) ^ k * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) := by
            rw [div_pow]; ring

/-- Uniform derivative bound on $[0, 1]$ for `iteratedDeriv n w` from a weighted holomorphic
bound on `stripDomain R₀`: `supNormI (iteratedDeriv n w) ≤ M_W * e^k * (e / R₀)^n * n!`. -/
theorem supNormI_iteratedDeriv_of_strip_weight {R₀ M_W : ℝ} {k : ℕ}
    (hR₀ : 0 < R₀) (hMW : 0 ≤ M_W) {w : ℝ → ℝ} (hw : ContDiffOn ℝ ⊤ w (Icc (0 : ℝ) 1))
    {W : ℂ → ℂ} (hW : DifferentiableOn ℂ W (stripDomain R₀))
    (hW_eq : ∀ x ∈ Icc (0 : ℝ) 1, W (x : ℂ) = (w x : ℂ))
    (hW_bound : ∀ z ∈ stripDomain R₀, ‖W z‖ ≤ M_W * (R₀ / stripDist R₀ z) ^ k) (n : ℕ) :
    supNormI (iteratedDeriv n w) ≤
      M_W * (Real.exp 1) ^ k * (Real.exp 1 / R₀) ^ n * (n.factorial : ℝ) :=
  (supNormI_iteratedDeriv_le_within hw n).trans
    (supNormI_iteratedDerivWithin_of_strip_weight hR₀ hMW hw hW hW_eq hW_bound n)


end

end Papers.arxiv_2311_06849

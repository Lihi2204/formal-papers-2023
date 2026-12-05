module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milutin Obradovic, Nikola Tuneski, "Simple
   proofs of certain inequalities with logarithmic coefficients of univalent functions",
   arXiv:2311.09901, https://arxiv.org/abs/2311.09901. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.UnivalentFunctions.BiUnivalent

/-!
# Sharp Logarithmic Coefficient Difference Bounds for the Schlicht Class

This module formalizes the logarithmic coefficient formulas, the Fekete–Szegö bound
$|a_3 - a_2^2| \le 1$, and the sharp two-sided estimate
$-\frac{\sqrt{2}}{2} \le |\gamma_2| - |\gamma_1| \le \frac{1}{2}$ for normalized univalent
(schlicht) functions $f \in \mathcal{S}$ on `Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`),
together with explicit one-parameter extremal families attaining both endpoints, proved under
standard Lean axioms (using Gronwall's area theorem and Bieberbach's $|a_2| \le 2$ bound).

## Main declarations

- `Papers.arxiv_2311_09901.logCoeff_one_eq_taylorCoeffZero`,
  `Papers.arxiv_2311_09901.logCoeff_two_eq_taylorCoeffZero`: expressions for $\gamma_1$ and
  $\gamma_2$ in terms of $a_2$ and $a_3$.
- `Papers.arxiv_2311_09901.norm_a3_sub_a2_sq_le_one_of_isSchlicht`,
  `Papers.arxiv_2311_09901.norm_iteratedDeriv_three_div_six_sub_sq_le_one_of_isSchlicht`:
  proof of $|a_3 - a_2^2| \le 1$ on `Complex.IsSchlicht`.
- `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_bounds_of_isSchlicht`,
  `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_sharp_of_isSchlicht`: sharp two-sided
  bounds $-\frac{\sqrt{2}}{2} \le |\gamma_2| - |\gamma_1| \le \frac{1}{2}$ for `Complex.IsSchlicht`.
- `Papers.arxiv_2311_09901.extremalOddS`, `Papers.arxiv_2311_09901.isSchlicht_extremalOddS`,
  `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_extremalOddS`: upper-endpoint extremal
  family $z / (1 + e^{i\theta} z^2)$.
- `Papers.arxiv_2311_09901.extremalQuadS`, `Papers.arxiv_2311_09901.isSchlicht_extremalQuadS`,
  `Papers.arxiv_2311_09901.diff_norm_logCoeff_two_one_extremalQuadS`: lower-endpoint extremal
  family $z / (1 - \sqrt{2} e^{i\theta} z + e^{2i\theta} z^2)$.

## Source correspondence

In `main.tex`:

- Section 1, `\eqref{eqc}`: `logCoeff_one_eq_taylorCoeffZero`,
  `logCoeff_two_eq_taylorCoeffZero` (with `\eqref{eq2}` modeled by `Complex.logCoeff` and
  `Complex.IsSchlicht.exists_holomorphic_half_log_dslope`).
- Section 2, `\eqref{e3}`: `norm_a3_sub_a2_sq_le_one_of_isSchlicht`,
  `norm_iteratedDeriv_three_div_six_sub_sq_le_one_of_isSchlicht`.
- Section 2, Theorem 1 and `\eqref{e2}`: `diff_norm_logCoeff_two_one_bounds_of_isSchlicht`,
  `norm_a3_sub_half_a2_sq_ge_of_isSchlicht`, `diff_norm_logCoeff_two_one_sharp_of_isSchlicht`,
  `extremalOddS`, `isSchlicht_extremalOddS`, `taylorCoeffZero_extremalOddS_two`,
  `taylorCoeffZero_extremalOddS_three`, `logCoeff_extremalOddS_one`, `logCoeff_extremalOddS_two`,
  `diff_norm_logCoeff_two_one_extremalOddS`, `norm_a3_sub_a2_sq_extremalOddS`,
  `extremalQuadS`, `isSchlicht_extremalQuadS`, `taylorCoeffZero_extremalQuadS_two`,
  `taylorCoeffZero_extremalQuadS_three`, `norm_taylorCoeffZero_extremalQuadS_two`,
  `norm_a3_sub_a2_sq_extremalQuadS`, `logCoeff_extremalQuadS_one`,
  `logCoeff_extremalQuadS_two`, `diff_norm_logCoeff_two_one_extremalQuadS`.

## Formalization Notes

None.
-/

public section

open Filter Metric Set Topology
open scoped Real

namespace Papers.arxiv_2311_09901

/-! ### Logarithmic coefficient formulas in terms of Taylor coefficients -/

section LogCoeffFormulas

/-- For any normalized analytic function on the open unit disc, the first logarithmic
coefficient equals half the second Taylor coefficient: $\gamma_1 = a_2 / 2$. -/
theorem logCoeff_one_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.logCoeff f 1 = Complex.taylorCoeffZero f 2 / 2 := by
  rw [hf.logCoeff_one, Complex.taylorCoeffZero_two]

/-- For any normalized analytic function on the open unit disc, the second logarithmic
coefficient satisfies $\gamma_2 = \frac{1}{2}(a_3 - a_2^2 / 2)$. -/
theorem logCoeff_two_eq_taylorCoeffZero {f : ℂ → ℂ} (hf : Complex.IsNormalizedAnalytic f) :
    Complex.logCoeff f 2 =
      (1 / 2 : ℂ) * (Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2 / 2) := by
  rw [hf.logCoeff_two, Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three]
  ring

end LogCoeffFormulas

/-! ### The coefficient inequality $|a_3 - a_2^2| \le 1$ on $\mathcal{S}$ -/

section A3SubA2Sq

private lemma dslope_zero_ne_zero_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl | hz0
  · rw [hf.isNormalizedAnalytic.dslope_zero]; exact one_ne_zero
  · rw [hf.isNormalizedAnalytic.dslope_eq_div hz0]
    refine div_ne_zero (fun hfz ↦ hz0 (hf.injOn hz (mem_ball_self one_pos) ?_)) hz0
    exact hfz.trans hf.map_zero.symm

private lemma dslope_derivs_zero_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    dslope f 0 0 = 1 ∧ deriv (dslope f 0) 0 = Complex.taylorCoeffZero f 2 ∧
      deriv (deriv (dslope f 0)) 0 = 2 * Complex.taylorCoeffZero f 3 := by
  let p : ℂ → ℂ := dslope f 0
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hp1 := hp.deriv isOpen_ball
  have hp2 := hp1.deriv isOpen_ball
  have hp0 : p 0 = 1 := hf.isNormalizedAnalytic.dslope_zero
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hf_eq : f = fun z ↦ z * p z := funext hf.isNormalizedAnalytic.eq_mul_dslope
  have hd1 : deriv f =ᶠ[𝓝 (0 : ℂ)] fun z ↦ p z + z * deriv p z := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    have h := (hasDerivAt_id' z).fun_mul (hd hp z hz)
    rw [← hf_eq] at h
    simpa using h.deriv
  have hd2 : deriv (deriv f) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 2 * deriv p z + z * deriv (deriv p) z := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1.eventuallyEq_nhds] with z hz hev
    linear_combination hev.deriv_eq.trans
      ((hd hp z hz).fun_add ((hasDerivAt_id' z).fun_mul (hd hp1 z hz))).deriv
  have hp'0 : deriv p 0 = Complex.taylorCoeffZero f 2 := by
    have h := hd2.self_of_nhds
    simp only [zero_mul, add_zero] at h
    rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, h]
    ring
  have hp''0 : deriv (deriv p) 0 = 2 * Complex.taylorCoeffZero f 3 := by
    have hEq := hd2.deriv_eq.trans
      (((hd hp1 0 h0).const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hp2 0 h0))).deriv
    simp only [one_mul, zero_mul, add_zero] at hEq
    rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
    linear_combination -hEq / 3
  exact ⟨hp0, hp'0, hp''0⟩

private lemma inv_dslope_taylorCoeffs_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
    Complex.taylorCoeffZero q 0 = 1 ∧
      Complex.taylorCoeffZero q 1 = -Complex.taylorCoeffZero f 2 ∧
      Complex.taylorCoeffZero q 2 =
        Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3 := by
  let p : ℂ → ℂ := dslope f 0
  let q : ℂ → ℂ := fun z ↦ (p z)⁻¹
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hp : DifferentiableOn ℂ p (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope
  have hq : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hp.inv fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht hf hz
  have hp1 := hp.deriv isOpen_ball
  have hq1 := hq.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  obtain ⟨hp0, hp'0, hp''0⟩ := dslope_derivs_zero_of_isSchlicht hf
  have hp0' : p 0 = 1 := hp0
  have hp'0' : deriv p 0 = Complex.taylorCoeffZero f 2 := hp'0
  have hp''0' : deriv (deriv p) 0 = 2 * Complex.taylorCoeffZero f 3 := hp''0
  have hq0 : q 0 = 1 := by simp [q, hp0']
  have hpq_ev : (fun z ↦ p z * q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    exact mul_inv_cancel₀ (dslope_zero_ne_zero_of_isSchlicht hf hz)
  have hd1_ev : (fun z ↦ deriv p z * q z + p z * deriv q z) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hpq_ev.eventuallyEq_nhds] with z hz hev
    exact ((hd hp z hz).fun_mul (hd hq z hz)).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const z 1))
  have hq'0 : deriv q 0 = -Complex.taylorCoeffZero f 2 := by
    have h := hd1_ev.self_of_nhds
    dsimp only at h
    rw [hp0', hq0, hp'0'] at h
    linear_combination h
  have hq''0 : deriv (deriv q) 0 =
      2 * (Complex.taylorCoeffZero f 2 ^ 2 - Complex.taylorCoeffZero f 3) := by
    have hL := ((hd hp1 0 h0).fun_mul (hd hq 0 h0)).fun_add
      ((hd hp 0 h0).fun_mul (hd hq1 0 h0))
    have hEq := hL.deriv.symm.trans (hd1_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
    rw [hp0', hq0, hp'0', hp''0', hq'0] at hEq
    linear_combination hEq
  refine ⟨by rw [Complex.taylorCoeffZero_zero]; exact hq0,
    by rw [Complex.taylorCoeffZero_one]; exact hq'0, ?_⟩
  rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hq''0]
  ring

/-- For every normalized schlicht function $f \in \mathcal{S}$, $|a_3 - a_2^2| \le 1$, where
$a_k = f^{(k)}(0) / k!$ are the Taylor coefficients of $f$ at $0$. -/
theorem norm_a3_sub_a2_sq_le_one_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2‖ ≤ 1 := by
  let q : ℂ → ℂ := fun z ↦ (dslope f 0 z)⁻¹
  let b : ℕ → ℂ := Complex.taylorCoeffZero q
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hq_hol : DifferentiableOn ℂ q (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn_dslope.inv
      fun z hz ↦ dslope_zero_ne_zero_of_isSchlicht hf hz
  obtain ⟨hb0, _, hb2⟩ := inv_dslope_taylorCoeffs_of_isSchlicht hf
  have hinv_mem : ∀ {ζ : ℂ}, 1 < ‖ζ‖ → ζ⁻¹ ∈ Metric.ball (0 : ℂ) 1 := fun hζ ↦ by
    rw [mem_ball_zero_iff, norm_inv]
    exact inv_lt_one_of_one_lt₀ hζ
  have hf_ne : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 → z ≠ 0 → f z ≠ 0 := fun hz hz0 hfz ↦
    hz0 (hf.injOn hz h0 (hfz.trans hf.map_zero.symm))
  let g : ℂ → ℂ := fun ζ ↦ (f ζ⁻¹)⁻¹
  have hg_diff : DifferentiableOn ℂ g {z : ℂ | 1 < ‖z‖} := fun ζ hζ ↦ by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    exact ((hf.differentiableOn ζ⁻¹ (hinv_mem hζ)).comp ζ
      (differentiableWithinAt_inv hζ0 {z : ℂ | 1 < ‖z‖})
      fun _ hw ↦ hinv_mem hw).inv (hf_ne (hinv_mem hζ) (inv_ne_zero hζ0))
  have hg_inj : Set.InjOn g {z : ℂ | 1 < ‖z‖} := fun ζ₁ hζ₁ ζ₂ hζ₂ heq ↦
    inv_inj.mp (hf.injOn (hinv_mem hζ₁) (hinv_mem hζ₂) (inv_inj.mp heq))
  have hg_exp : Complex.HasExteriorSchlichtExpansion g (b 1) (fun m ↦ b (m + 1)) := by
    refine Complex.hasExteriorSchlichtExpansion_iff.mpr ⟨hg_diff, hg_inj, fun ζ hζ ↦ ?_⟩
    have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hζ)
    have hinv_ne : ζ⁻¹ ≠ 0 := inv_ne_zero hζ0
    have hfz_ne : f ζ⁻¹ ≠ 0 := hf_ne (hinv_mem hζ) hinv_ne
    have hsum_q := Complex.hasSum_taylorCoeffZero_mul_pow hq_hol (hinv_mem hζ)
    have hshift : HasSum (fun n : ℕ ↦ b (n + 2) * (ζ⁻¹) ^ (n + 2))
        (q ζ⁻¹ - (1 + b 1 * ζ⁻¹)) := by
      have h := (hasSum_nat_add_iff' 2).mpr hsum_q
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one] at h
      change HasSum (fun n : ℕ ↦ b (n + 2) * (ζ⁻¹) ^ (n + 2)) (q ζ⁻¹ - (b 0 + b 1 * ζ⁻¹)) at h
      have hb0' : b 0 = 1 := hb0
      rwa [hb0'] at h
    have hg_eq : g ζ - ζ - b 1 = ζ * (q ζ⁻¹ - (1 + b 1 * ζ⁻¹)) := by
      dsimp only [g, q]
      rw [hf.isNormalizedAnalytic.dslope_eq_div hinv_ne]
      field_simp [hζ0, hfz_ne]
      ring
    rw [hg_eq]
    refine (hshift.mul_left ζ).congr_fun fun n ↦ ?_
    have hexp : ζ * (ζ⁻¹) ^ (n + 2) = ζ ^ (-((n + 1 : ℕ) : ℤ)) := by
      rw [zpow_neg, zpow_natCast, inv_pow, show n + 2 = (n + 1) + 1 by omega, pow_succ ζ (n + 1)]
      field_simp [hζ0]
    rw [show b (n + 1 + 1) = b (n + 2) from rfl, ← hexp]
    ring
  have hle := Complex.norm_coeff_one_le_one_of_hasExteriorSchlichtExpansion hg_exp
  have hneg : Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2 = -b 2 := by
    change _ = -(Complex.taylorCoeffZero q 2)
    rw [hb2]
    ring
  rw [hneg, norm_neg]
  exact hle

/-- Derivative form of $|a_3 - a_2^2| \le 1$ for every normalized schlicht function $f$:
$\|f'''(0)/6 - (f''(0)/2)^2\| \le 1$. -/
theorem norm_iteratedDeriv_three_div_six_sub_sq_le_one_of_isSchlicht {f : ℂ → ℂ}
    (hf : Complex.IsSchlicht f) :
    ‖iteratedDeriv 3 f 0 / 6 - (iteratedDeriv 2 f 0 / 2) ^ 2‖ ≤ 1 := by
  simpa [Complex.taylorCoeffZero_two, Complex.taylorCoeffZero_three] using
    norm_a3_sub_a2_sq_le_one_of_isSchlicht hf

end A3SubA2Sq

/-! ### Sharp bounds on $|\gamma_2| - |\gamma_1|$ for $\mathcal{S}$ and extremal families -/

section SchlichtLogCoeffBounds

/-- Auxiliary lower bound on $|a_3 - a_2^2 / 2|$ for $f \in \mathcal{S}$:
$|a_2| - \sqrt{2} \le |a_3 - a_2^2 / 2|$. -/
theorem norm_a3_sub_half_a2_sq_ge_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    ‖Complex.taylorCoeffZero f 2‖ - Real.sqrt 2 ≤
      ‖Complex.taylorCoeffZero f 3 - Complex.taylorCoeffZero f 2 ^ 2 / 2‖ := by
  set a₂ : ℂ := Complex.taylorCoeffZero f 2
  set a₃ : ℂ := Complex.taylorCoeffZero f 3
  rcases lt_or_ge ‖a₂‖ (Real.sqrt 2) with hlt | hge
  · exact (sub_neg.mpr hlt).le.trans (norm_nonneg (a₃ - a₂ ^ 2 / 2))
  · have he3 : ‖a₃ - a₂ ^ 2‖ ≤ 1 := norm_a3_sub_a2_sq_le_one_of_isSchlicht hf
    have htri : ‖a₂‖ ^ 2 / 2 ≤ ‖a₃ - a₂ ^ 2 / 2‖ + ‖a₃ - a₂ ^ 2‖ := by
      have hid : a₂ ^ 2 / 2 = (a₃ - a₂ ^ 2 / 2) - (a₃ - a₂ ^ 2) := by ring
      have hnorm : ‖a₂ ^ 2 / 2‖ = ‖a₂‖ ^ 2 / 2 := by
        rw [norm_div, norm_pow, Complex.norm_ofNat]
      calc ‖a₂‖ ^ 2 / 2 = ‖a₂ ^ 2 / 2‖ := hnorm.symm
        _ = ‖(a₃ - a₂ ^ 2 / 2) - (a₃ - a₂ ^ 2)‖ := congrArg norm hid
        _ ≤ ‖a₃ - a₂ ^ 2 / 2‖ + ‖a₃ - a₂ ^ 2‖ := norm_sub_le _ _
    have hsq_ge : ‖a₃ - a₂ ^ 2 / 2‖ ≥ ‖a₂‖ ^ 2 / 2 - 1 := by linarith
    have hsqrt_gt_one : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hquad : 0 ≤ (1 / 2 : ℝ) * (‖a₂‖ - Real.sqrt 2) * (‖a₂‖ + Real.sqrt 2 - 2) := by
      have h1 : 0 ≤ ‖a₂‖ - Real.sqrt 2 := sub_nonneg.mpr hge
      have h2 : 0 ≤ ‖a₂‖ + Real.sqrt 2 - 2 := by linarith
      positivity
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    linarith

/-- Sharp two-sided bounds on the difference of moduli of the second and first logarithmic
coefficients for every normalized schlicht function $f \in \mathcal{S}$:
$-\frac{\sqrt{2}}{2} \le |\gamma_2| - |\gamma_1| \le \frac{1}{2}$. -/
theorem diff_norm_logCoeff_two_one_bounds_of_isSchlicht {f : ℂ → ℂ} (hf : Complex.IsSchlicht f) :
    -Real.sqrt 2 / 2 ≤ ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ ∧
      ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ ≤ 1 / 2 := by
  have hna := hf.isNormalizedAnalytic
  rw [logCoeff_one_eq_taylorCoeffZero hna, logCoeff_two_eq_taylorCoeffZero hna]
  set a₂ : ℂ := Complex.taylorCoeffZero f 2
  set a₃ : ℂ := Complex.taylorCoeffZero f 3
  have hγ1 : ‖a₂ / 2‖ = ‖a₂‖ / 2 := by rw [norm_div, Complex.norm_ofNat]
  have hγ2 : ‖(1 / 2 : ℂ) * (a₃ - a₂ ^ 2 / 2)‖ = ‖a₃ - a₂ ^ 2 / 2‖ / 2 := by
    rw [norm_mul, one_div, norm_inv, Complex.norm_ofNat]
    ring
  rw [hγ1, hγ2]
  constructor
  · have hlo := norm_a3_sub_half_a2_sq_ge_of_isSchlicht hf
    linarith
  · have ha2 : ‖a₂‖ ≤ 2 := by
      simpa [a₂, Complex.taylorCoeffZero_two] using
        Complex.norm_iteratedDeriv_two_zero_div_two_le_two hf
    have ha2_half : ‖a₂‖ / 2 ≤ 1 := by linarith
    have hmul : (‖a₂‖ / 2) * (‖a₂‖ / 2) ≤ (‖a₂‖ / 2) * 1 :=
      mul_le_mul_of_nonneg_left ha2_half (by positivity)
    have hquad : ‖a₂‖ ^ 2 / 2 ≤ ‖a₂‖ := by linarith
    have hnorm_half : ‖a₂ ^ 2 / 2‖ = ‖a₂‖ ^ 2 / 2 := by
      rw [norm_div, norm_pow, Complex.norm_ofNat]
    have hrev : ‖a₃ - a₂ ^ 2 / 2‖ - ‖a₂ ^ 2 / 2‖ ≤ ‖(a₃ - a₂ ^ 2 / 2) - a₂ ^ 2 / 2‖ :=
      norm_sub_norm_le _ _
    have hid : (a₃ - a₂ ^ 2 / 2) - a₂ ^ 2 / 2 = a₃ - a₂ ^ 2 := by ring
    rw [hnorm_half, hid] at hrev
    have he3 : ‖a₃ - a₂ ^ 2‖ ≤ 1 := norm_a3_sub_a2_sq_le_one_of_isSchlicht hf
    linarith

private lemma isSchlicht_and_taylorCoeff_div_quadratic {c₁ c₂ : ℂ} (hc₂ : ‖c₂‖ = 1)
    (hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 + c₁ * z + c₂ * z ^ 2 ≠ 0) :
    let f : ℂ → ℂ := fun z ↦ z / (1 + c₁ * z + c₂ * z ^ 2)
    Complex.IsSchlicht f ∧
      Complex.taylorCoeffZero f 2 = -c₁ ∧
      Complex.taylorCoeffZero f 3 = c₁ ^ 2 - c₂ := by
  intro f
  let D : ℂ → ℂ := fun z ↦ 1 + c₁ * z + c₂ * z ^ 2
  have hD_deriv : ∀ z : ℂ, HasDerivAt D (c₁ + 2 * c₂ * z) z := fun z ↦ by
    have d1 : HasDerivAt (fun w : ℂ ↦ 1 + c₁ * w) c₁ z := by
      simpa using ((hasDerivAt_id z).const_mul c₁).const_add 1
    have d2 := ((hasDerivAt_id z).pow 2).const_mul c₂
    exact (d1.add d2).congr_deriv (by simp; ring)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦
    (differentiableAt_id.div (hD_deriv z).differentiableAt (hne z hz)).differentiableWithinAt
  have hf0 : f 0 = 0 := by simp [f]
  have hdf0 : deriv f 0 = 1 := by
    have hd0 := ((hasDerivAt_id' (0 : ℂ)).fun_div (hD_deriv 0)
      (hne 0 (mem_ball_self one_pos))).deriv
    simpa [f, D] using hd0
  have hf_inj : Set.InjOn f (Metric.ball 0 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    dsimp only [f] at heq
    rw [div_eq_div_iff (hne z₁ hz₁) (hne z₂ hz₂)] at heq
    have hfac : (z₁ - z₂) * (1 - c₂ * z₁ * z₂) = 0 := by linear_combination heq
    rcases mul_eq_zero.mp hfac with hsub | hprod
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hn : ‖c₂ * z₁ * z₂‖ = 1 := by rw [(sub_eq_zero.mp hprod).symm, norm_one]
      rw [norm_mul, norm_mul, hc₂, one_mul] at hn
      nlinarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂,
        norm_nonneg z₁, norm_nonneg z₂]
  have hf_sch : Complex.IsSchlicht f :=
    Complex.isSchlicht_iff.mpr ⟨hf_diff, hf_inj, hf0, hdf0⟩
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf1 := hf_diff.deriv isOpen_ball
  have hf2 := hf1.deriv isOpen_ball
  have hd : ∀ {F : ℂ → ℂ}, DifferentiableOn ℂ F (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F (deriv F z) z :=
    fun hF _ hz ↦ (hF.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hD'_deriv : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ c₁ + 2 * c₂ * w) (2 * c₂) z := fun z ↦ by
    simpa using ((hasDerivAt_id z).const_mul (2 * c₂)).const_add c₁
  have hmul_ev : (fun z ↦ f z * D z) =ᶠ[𝓝 (0 : ℂ)] id := by
    filter_upwards [isOpen_ball.mem_nhds h0] with z hz
    dsimp only [f, D, id_eq]
    exact div_mul_cancel₀ z (hne z hz)
  have hd1_ev : (fun z ↦ deriv f z * D z + f z * (c₁ + 2 * c₂ * z)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hmul_ev.eventuallyEq_nhds] with z hz hev
    exact ((hd hf_diff z hz).fun_mul (hD_deriv z)).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_id z))
  have hd2_ev : (fun z ↦ deriv (deriv f) z * D z + 2 * deriv f z * (c₁ + 2 * c₂ * z) +
      f z * (2 * c₂)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hd1_ev.eventuallyEq_nhds] with z hz hev
    have hL := ((hd hf1 z hz).fun_mul (hD_deriv z)).fun_add
      ((hd hf_diff z hz).fun_mul (hD'_deriv z))
    have hEq := hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const z 1))
    linear_combination hEq
  have hf''0 : deriv (deriv f) 0 = -2 * c₁ := by
    have h := hd2_ev.self_of_nhds
    simp only [D, hf0, hdf0, mul_zero, add_zero, mul_one, zero_mul] at h
    linear_combination h
  have hf'''0 : deriv (deriv (deriv f)) 0 = 6 * (c₁ ^ 2 - c₂) := by
    have ht1 := (hd hf2 0 h0).fun_mul (hD_deriv 0)
    have ht2' := ((hd hf1 0 h0).const_mul (2 : ℂ)).fun_mul (hD'_deriv 0)
    have ht3' := (hd hf_diff 0 h0).mul_const (2 * c₂)
    have hEq := ((ht1.fun_add ht2').fun_add ht3').deriv.symm.trans
      (hd2_ev.deriv_eq.trans (deriv_const (0 : ℂ) 0))
    simp only [D, hdf0, hf''0, mul_zero, add_zero, mul_one] at hEq
    linear_combination hEq
  refine ⟨hf_sch, ?_, ?_⟩
  · rw [Complex.taylorCoeffZero_two, iteratedDeriv_succ, iteratedDeriv_one, hf''0]
    ring
  · rw [Complex.taylorCoeffZero_three, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one,
      hf'''0]
    ring

/-- The odd univalent extremal family $f_1(z) = z / (1 + e^{i\theta} z^2)$ attaining
$|\gamma_2| - |\gamma_1| = 1 / 2$. -/
noncomputable def extremalOddS (θ : ℝ) (z : ℂ) : ℂ :=
  z / (1 + Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2)

/-- Definitional formula for `extremalOddS θ` as a function `ℂ → ℂ`. -/
theorem extremalOddS_def (θ : ℝ) :
    extremalOddS θ = fun z : ℂ ↦ z / (1 + Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2) := by rfl

/-- Pointwise evaluation formula for `extremalOddS θ`. -/
@[simp, grind =]
theorem extremalOddS_apply (θ : ℝ) (z : ℂ) :
    extremalOddS θ z = z / (1 + Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2) := by rfl

/-- Every `extremalOddS θ` vanishes at the origin. -/
theorem extremalOddS_zero (θ : ℝ) : extremalOddS θ 0 = 0 := by simp

private lemma extremalOddS_spec (θ : ℝ) :
    Complex.IsSchlicht (extremalOddS θ) ∧
      Complex.taylorCoeffZero (extremalOddS θ) 2 = 0 ∧
      Complex.taylorCoeffZero (extremalOddS θ) 3 = -Complex.exp ((θ : ℂ) * Complex.I) := by
  have hc₂ : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + 0 * z + Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2 ≠ 0 := by
    intro z hz
    have hlt : ‖-(Complex.exp ((θ : ℂ) * Complex.I) * z ^ 2)‖ < 1 := by
      rw [norm_neg, norm_mul, norm_pow, hc₂, one_mul]
      exact pow_lt_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz) two_ne_zero
    simpa [sub_eq_add_neg] using (isUnit_one_sub_of_norm_lt_one hlt).ne_zero
  simpa [extremalOddS_def] using isSchlicht_and_taylorCoeff_div_quadratic hc₂ hne

/-- For every $\theta \in \mathbb{R}$, `extremalOddS θ` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_extremalOddS (θ : ℝ) : Complex.IsSchlicht (extremalOddS θ) :=
  (extremalOddS_spec θ).1

/-- The second Taylor coefficient of `extremalOddS θ` vanishes. -/
theorem taylorCoeffZero_extremalOddS_two (θ : ℝ) :
    Complex.taylorCoeffZero (extremalOddS θ) 2 = 0 :=
  (extremalOddS_spec θ).2.1

/-- The third Taylor coefficient of `extremalOddS θ` is $-e^{i\theta}$. -/
theorem taylorCoeffZero_extremalOddS_three (θ : ℝ) :
    Complex.taylorCoeffZero (extremalOddS θ) 3 = -Complex.exp ((θ : ℂ) * Complex.I) :=
  (extremalOddS_spec θ).2.2

/-- The first logarithmic coefficient of `extremalOddS θ` is $0$. -/
theorem logCoeff_extremalOddS_one (θ : ℝ) :
    Complex.logCoeff (extremalOddS θ) 1 = 0 := by
  rw [logCoeff_one_eq_taylorCoeffZero (isSchlicht_extremalOddS θ).isNormalizedAnalytic,
    taylorCoeffZero_extremalOddS_two]
  simp

/-- The second logarithmic coefficient of `extremalOddS θ` is $-e^{i\theta} / 2$. -/
theorem logCoeff_extremalOddS_two (θ : ℝ) :
    Complex.logCoeff (extremalOddS θ) 2 = -Complex.exp ((θ : ℂ) * Complex.I) / 2 := by
  rw [logCoeff_two_eq_taylorCoeffZero (isSchlicht_extremalOddS θ).isNormalizedAnalytic,
    taylorCoeffZero_extremalOddS_two, taylorCoeffZero_extremalOddS_three]
  ring

/-- `extremalOddS θ` attains equality in $|a_3 - a_2^2| \le 1$. -/
theorem norm_a3_sub_a2_sq_extremalOddS (θ : ℝ) :
    ‖Complex.taylorCoeffZero (extremalOddS θ) 3 -
        Complex.taylorCoeffZero (extremalOddS θ) 2 ^ 2‖ = 1 := by
  rw [taylorCoeffZero_extremalOddS_two, taylorCoeffZero_extremalOddS_three]
  simp [Complex.norm_exp_ofReal_mul_I]

/-- `extremalOddS θ` attains the upper bound $|\gamma_2| - |\gamma_1| = 1 / 2$. -/
theorem diff_norm_logCoeff_two_one_extremalOddS (θ : ℝ) :
    ‖Complex.logCoeff (extremalOddS θ) 2‖ - ‖Complex.logCoeff (extremalOddS θ) 1‖ = 1 / 2 := by
  rw [logCoeff_extremalOddS_one, logCoeff_extremalOddS_two, norm_zero, sub_zero,
    norm_div, norm_neg, Complex.norm_exp_ofReal_mul_I, Complex.norm_ofNat]

/-- The quadratic-denominator extremal family
$f(z) = z / (1 - \sqrt{2} e^{i\theta} z + e^{2i\theta} z^2)$ attaining
$|\gamma_2| - |\gamma_1| = -\sqrt{2} / 2$. -/
noncomputable def extremalQuadS (θ : ℝ) (z : ℂ) : ℂ :=
  z / (1 - (Real.sqrt 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z +
    Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2)

/-- Definitional formula for `extremalQuadS θ` as a function `ℂ → ℂ`. -/
theorem extremalQuadS_def (θ : ℝ) :
    extremalQuadS θ = fun z : ℂ ↦
      z / (1 - (Real.sqrt 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z +
        Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2) := by rfl

/-- Pointwise evaluation formula for `extremalQuadS θ`. -/
@[simp, grind =]
theorem extremalQuadS_apply (θ : ℝ) (z : ℂ) :
    extremalQuadS θ z =
      z / (1 - (Real.sqrt 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * z +
        Complex.exp (2 * (θ : ℂ) * Complex.I) * z ^ 2) := by rfl

/-- Every `extremalQuadS θ` vanishes at the origin. -/
theorem extremalQuadS_zero (θ : ℝ) : extremalQuadS θ 0 = 0 := by simp

private lemma extremalQuadS_spec (θ : ℝ) :
    Complex.IsSchlicht (extremalQuadS θ) ∧
      Complex.taylorCoeffZero (extremalQuadS θ) 2 =
        (Real.sqrt 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∧
      Complex.taylorCoeffZero (extremalQuadS θ) 3 = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
  let e := Complex.exp ((θ : ℂ) * Complex.I)
  let e2 := Complex.exp (2 * (θ : ℂ) * Complex.I)
  have he_norm : ‖e‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have he2_eq : e2 = e ^ 2 := by
    dsimp only [e, e2]
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  have hc₂ : ‖e2‖ = 1 := by
    simpa [e2, mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * θ)
  let u₁ : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) + ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I
  let u₂ : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) - ((Real.sqrt 2 / 2 : ℝ) : ℂ) * Complex.I
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num)
  have hu₁_norm : ‖u₁‖ = 1 := by
    have hns : Complex.normSq u₁ = 1 := by
      simp [u₁, Complex.normSq_apply]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq : ‖u₁‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg u₁]
  have hu₂_norm : ‖u₂‖ = 1 := by
    have hns : Complex.normSq u₂ = 1 := by
      simp [u₂, Complex.normSq_apply]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq : ‖u₂‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hns]
    nlinarith [norm_nonneg u₂]
  have hu_add : u₁ + u₂ = (Real.sqrt 2 : ℂ) := by
    simp only [u₁, u₂]
    push_cast
    ring
  have hu_mul : u₁ * u₂ = 1 := by
    have h1 : u₁ * u₂ =
        (Real.sqrt 2 : ℂ) ^ 2 / 4 - (Real.sqrt 2 : ℂ) ^ 2 / 4 * Complex.I ^ 2 := by
      simp only [u₁, u₂]
      push_cast
      ring
    rw [h1, Complex.I_sq, hsq2]
    norm_num
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      1 + (-(Real.sqrt 2 : ℂ) * e) * z + e2 * z ^ 2 ≠ 0 := by
    intro z hz
    have hlt1 : ‖u₁ * e * z‖ < 1 := by
      rw [norm_mul, norm_mul, hu₁_norm, he_norm, one_mul, one_mul]
      exact mem_ball_zero_iff.mp hz
    have hlt2 : ‖u₂ * e * z‖ < 1 := by
      rw [norm_mul, norm_mul, hu₂_norm, he_norm, one_mul, one_mul]
      exact mem_ball_zero_iff.mp hz
    have h1 := (isUnit_one_sub_of_norm_lt_one hlt1).ne_zero
    have h2 := (isUnit_one_sub_of_norm_lt_one hlt2).ne_zero
    have hfac : 1 + (-(Real.sqrt 2 : ℂ) * e) * z + e2 * z ^ 2 =
        (1 - u₁ * e * z) * (1 - u₂ * e * z) := by
      rw [he2_eq]
      calc 1 + (-(Real.sqrt 2 : ℂ) * e) * z + e ^ 2 * z ^ 2
          = 1 - (u₁ + u₂) * e * z + (u₁ * u₂) * e ^ 2 * z ^ 2 := by rw [hu_add, hu_mul]; ring
        _ = (1 - u₁ * e * z) * (1 - u₂ * e * z) := by ring
    rw [hfac]
    exact mul_ne_zero h1 h2
  have hres := isSchlicht_and_taylorCoeff_div_quadratic hc₂ hne
  have hf_eq :
      (fun z : ℂ ↦ z / (1 + (-(Real.sqrt 2 : ℂ) * e) * z + e2 * z ^ 2)) = extremalQuadS θ :=
    funext fun z ↦ by dsimp only [extremalQuadS, e, e2]; ring_nf
  dsimp only at hres
  rw [hf_eq] at hres
  refine ⟨hres.1, by rw [hres.2.1]; ring, ?_⟩
  rw [hres.2.2, he2_eq]
  calc (-(Real.sqrt 2 : ℂ) * e) ^ 2 - e ^ 2
      = ((Real.sqrt 2 : ℂ) ^ 2 - 1) * e ^ 2 := by ring
    _ = e ^ 2 := by rw [hsq2]; ring
    _ = e2 := he2_eq.symm

/-- For every $\theta \in \mathbb{R}$, `extremalQuadS θ` belongs to `Complex.IsSchlicht`. -/
theorem isSchlicht_extremalQuadS (θ : ℝ) : Complex.IsSchlicht (extremalQuadS θ) :=
  (extremalQuadS_spec θ).1

/-- The second Taylor coefficient of `extremalQuadS θ` is $\sqrt{2} e^{i\theta}$. -/
theorem taylorCoeffZero_extremalQuadS_two (θ : ℝ) :
    Complex.taylorCoeffZero (extremalQuadS θ) 2 =
      (Real.sqrt 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) :=
  (extremalQuadS_spec θ).2.1

/-- The third Taylor coefficient of `extremalQuadS θ` is $e^{2i\theta}$. -/
theorem taylorCoeffZero_extremalQuadS_three (θ : ℝ) :
    Complex.taylorCoeffZero (extremalQuadS θ) 3 = Complex.exp (2 * (θ : ℂ) * Complex.I) :=
  (extremalQuadS_spec θ).2.2

/-- The second Taylor coefficient of `extremalQuadS θ` has modulus $\sqrt{2}$. -/
theorem norm_taylorCoeffZero_extremalQuadS_two (θ : ℝ) :
    ‖Complex.taylorCoeffZero (extremalQuadS θ) 2‖ = Real.sqrt 2 := by
  rw [taylorCoeffZero_extremalQuadS_two, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg 2), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- `extremalQuadS θ` attains equality in $|a_3 - a_2^2| \le 1$. -/
theorem norm_a3_sub_a2_sq_extremalQuadS (θ : ℝ) :
    ‖Complex.taylorCoeffZero (extremalQuadS θ) 3 -
        Complex.taylorCoeffZero (extremalQuadS θ) 2 ^ 2‖ = 1 := by
  rw [taylorCoeffZero_extremalQuadS_two, taylorCoeffZero_extremalQuadS_three]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have he2 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  rw [mul_pow, hsq2, he2,
    show Complex.exp (2 * (θ : ℂ) * Complex.I) - 2 * Complex.exp (2 * (θ : ℂ) * Complex.I) =
      -Complex.exp (2 * (θ : ℂ) * Complex.I) by ring, norm_neg]
  simpa [mul_assoc] using Complex.norm_exp_ofReal_mul_I (2 * θ)

/-- The first logarithmic coefficient of `extremalQuadS θ` is $(\sqrt{2}/2) e^{i\theta}$. -/
theorem logCoeff_extremalQuadS_one (θ : ℝ) :
    Complex.logCoeff (extremalQuadS θ) 1 =
      (Real.sqrt 2 / 2 : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
  rw [logCoeff_one_eq_taylorCoeffZero (isSchlicht_extremalQuadS θ).isNormalizedAnalytic,
    taylorCoeffZero_extremalQuadS_two]
  ring

/-- The second logarithmic coefficient of `extremalQuadS θ` vanishes. -/
theorem logCoeff_extremalQuadS_two (θ : ℝ) :
    Complex.logCoeff (extremalQuadS θ) 2 = 0 := by
  rw [logCoeff_two_eq_taylorCoeffZero (isSchlicht_extremalQuadS θ).isNormalizedAnalytic,
    taylorCoeffZero_extremalQuadS_two, taylorCoeffZero_extremalQuadS_three]
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num)
  have he2 : Complex.exp ((θ : ℂ) * Complex.I) ^ 2 = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
    rw [sq, ← Complex.exp_add]
    congr 1
    ring
  rw [mul_pow, hsq2, he2]
  ring

/-- `extremalQuadS θ` attains the lower bound $|\gamma_2| - |\gamma_1| = -\sqrt{2} / 2$. -/
theorem diff_norm_logCoeff_two_one_extremalQuadS (θ : ℝ) :
    ‖Complex.logCoeff (extremalQuadS θ) 2‖ - ‖Complex.logCoeff (extremalQuadS θ) 1‖ =
      -Real.sqrt 2 / 2 := by
  rw [logCoeff_extremalQuadS_one, logCoeff_extremalQuadS_two, norm_zero, zero_sub,
    norm_mul, show (Real.sqrt 2 / 2 : ℂ) = ((Real.sqrt 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_exp_ofReal_mul_I, mul_one]
  ring

/-- Sharp two-sided logarithmic coefficient difference estimate for the normalized schlicht class
$\mathcal{S}$: for every $f \in \mathcal{S}$,
$-\frac{\sqrt{2}}{2} \le |\gamma_2| - |\gamma_1| \le \frac{1}{2}$, and both bounds are attained
in $\mathcal{S}$. -/
theorem diff_norm_logCoeff_two_one_sharp_of_isSchlicht :
    (∀ {f : ℂ → ℂ}, Complex.IsSchlicht f →
      -Real.sqrt 2 / 2 ≤ ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ ∧
        ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ ≤ 1 / 2) ∧
      (∃ f : ℂ → ℂ, Complex.IsSchlicht f ∧
        ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ = -Real.sqrt 2 / 2) ∧
      (∃ f : ℂ → ℂ, Complex.IsSchlicht f ∧
        ‖Complex.logCoeff f 2‖ - ‖Complex.logCoeff f 1‖ = 1 / 2) :=
  ⟨fun hf ↦ diff_norm_logCoeff_two_one_bounds_of_isSchlicht hf,
    ⟨extremalQuadS 0, isSchlicht_extremalQuadS 0, diff_norm_logCoeff_two_one_extremalQuadS 0⟩,
    ⟨extremalOddS 0, isSchlicht_extremalOddS 0, diff_norm_logCoeff_two_one_extremalOddS 0⟩⟩

end SchlichtLogCoeffBounds

end Papers.arxiv_2311_09901

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamika P. Kekulthotuwage Don, Kevin
   Burrage, Kate J. Helmstedt, Pamela M. Burrage, "Stability switching in Lotka-Volterra and
   Ricker-type predator-prey systems with arbitrary step size", arXiv:2303.00967 (v1),
   https://arxiv.org/abs/2303.00967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00967.ModelsAndEquilibria
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Parameter-Space Stability Switching Regimes and Errata Counterexamples

Formalization of the parameter-space stability boundaries in $(\beta, h)$ and $(\beta, c)$ where
$\beta = \alpha \gamma$, the step-size monotonicity of the fixed-point convergence region, the
exact parameter specializations for the discrete Ricker-type and Lotka–Volterra predator–prey
models at the interior equilibrium $E_3$, and genuine-carrier counterexamples documenting three
exact discrepancies in Section 3 and Table 1 of `arXiv:2303.00967v1`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00967.stabilityThreshold_pos_iff_beta_gt`,
  `Papers.arxiv_2303_00967.inv_stabilityThreshold_gt_iff_beta_lt`,
  `Papers.arxiv_2303_00967.coexistence_oscillatory_stability_region_iff`,
  `Papers.arxiv_2303_00967.stabilityWindow_monotone_stepSize`: exact lower and upper parameter
  boundaries $\beta = c / K$ and $\beta = c / K + 1 / (h K)$ and strict expansion under
  decreasing step size $h$.
* `Papers.arxiv_2303_00967.baxter_threshold_and_trace`,
  `Papers.arxiv_2303_00967.baxter_eigenvalue_im_abs`,
  `Papers.arxiv_2303_00967.baxter_unit_step_repelling`,
  `Papers.arxiv_2303_00967.baxter_boundary_step_nonhyperbolic`: stability switching at $E_3$ for
  the Baxter parameter set $(r, K, \alpha, \gamma, c) = (1/2, 2500, 1/20, 1/100, 1/5)$ across
  $h = 1$ and $h = 20 / 21$.
* `Papers.arxiv_2303_00967.alpha_critical_nonhyperbolic`,
  `Papers.arxiv_2303_00967.alpha_stable_attracting`,
  `Papers.arxiv_2303_00967.mortality_perturbation_attracting`: stability transitions under
  variations in attack rate $\alpha \in \{0.05, 0.048, 0.04\}$ and predator mortality
  $c = 1/4 + \varepsilon$.
* `Papers.arxiv_2303_00967.erratum_eq2_ricker_saddle_counterexample`,
  `Papers.arxiv_2303_00967.erratum_eq2_lv_saddle_counterexample`,
  `Papers.arxiv_2303_00967.erratum_eq3_repeated_root_counterexample`: genuine-carrier
  counterexamples for the three stability boundary inaccuracies in Section 3 and Table 1.

## Source correspondence

Formalizes Section 4 (, Figures ,
, , , )
and documents counterexamples to Section 3 (, Table ) of
`arXiv:2303.00967v1`.

## Formalization Notes

* Captions of Figures  and  write the upper
  stability curve as $\beta = c / K + 1 / h$, omitting the $1 / K$ factor; the exact curve for
  $h < 1 / \theta$ with $\theta = \alpha \gamma K - c > 0$ is $\beta = c / K + 1 / (h K)$
  (`inv_stabilityThreshold_gt_iff_beta_lt`).
* Section 3 item (i) / Table 1 for $E_2$ in the discrete Ricker-type map states the saddle
  condition $\theta < -r$ and $2 / r < h < 2 / (1 - e^\theta)$;
  `erratum_eq2_ricker_saddle_counterexample` exhibits $(r, K, \alpha, \gamma, c, h) =
  (1/2, 1, 2/5, 1, 7/5, 7/2)$ where $E_2$ is a saddle yet $2 / r = 4 \not< 7 / 2 = h$.
* Section 3 items (i)–(ii) / Table 1 for $E_2$ in the discrete Lotka–Volterra map state the
  saddle conditions using $\ln(1 - r)$ instead of $-r$ and reversed step-size inequalities;
  `erratum_eq2_lv_saddle_counterexample` exhibits $(r, K, \alpha, \gamma, c, h) =
  (1/2, 1, 1, 1, 7/5, 9/2)$ where $E_2$ is a saddle with $\theta > \ln(1 - r)$ yet
  $2 / r = 4 \not> 9 / 2 = h$.
* Section 3 item (i) / Table 1 for $E_3$ with repeated real eigenvalues ($T = 4\theta > 0$)
  states asymptotic stability for $h < T / 4$; `erratum_eq3_repeated_root_counterexample`
  exhibits $(r, K, \alpha, \gamma, c, h) = (4/3, 1, 1, 1, 3/4, 1)$ where $E_3$ is attracting
  yet $h = 1 \not< 1 / 4 = T / 4$.
-/

public section

namespace Papers.arxiv_2303_00967

open PaperLib

section ParameterBoundaries

/-- With $\beta = \alpha\gamma$ and $K > 0$, the threshold $\theta = \alpha\gamma K - c$ is
strictly positive if and only if $\beta > c / K$ (the lower boundary of the coexistence stability
region in Figures 2 and 3). -/
theorem stabilityThreshold_pos_iff_beta_gt {α γ K c : ℝ} (hK : 0 < K) :
    0 < stabilityThreshold α γ K c ↔ c / K < α * γ := by
  simp only [stabilityThreshold_apply, sub_pos, div_lt_iff₀ hK]

/-- With $\beta = \alpha\gamma$, $K > 0$, $h > 0$, and $\theta = \alpha\gamma K - c > 0$, the
oscillatory step-size bound $h < 1 / \theta$ holds if and only if $\beta < c / K + 1 / (h K)$
(the exact upper boundary curve plotted in Figures 2 and 3). -/
theorem inv_stabilityThreshold_gt_iff_beta_lt {α γ K c h : ℝ}
    (hK : 0 < K) (hh : 0 < h) (hθ : 0 < stabilityThreshold α γ K c) :
    h < 1 / stabilityThreshold α γ K c ↔ α * γ < c / K + 1 / (h * K) := by
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hh_ne : h ≠ 0 := ne_of_gt hh
  have hhK : 0 < h * K := mul_pos hh hK
  rw [lt_div_iff₀ hθ]
  simp only [stabilityThreshold_apply]
  have hrew : c / K + 1 / (h * K) = (h * c + 1) / (h * K) := by
    field_simp
  rw [hrew, lt_div_iff₀ hhK]
  constructor <;> intro h_ineq <;> linarith

/-- Combined characterization of the oscillatory coexistence stability region in $(\beta, h)$ space:
for $K > 0$ and $h > 0$, $\theta > 0$ and $h < 1 / \theta$ hold simultaneously if and only if
$\beta = \alpha\gamma$ lies in the open interval $(c / K, c / K + 1 / (h K))$. -/
theorem coexistence_oscillatory_stability_region_iff {α γ K c h : ℝ}
    (hK : 0 < K) (hh : 0 < h) :
    (0 < stabilityThreshold α γ K c ∧ h < 1 / stabilityThreshold α γ K c) ↔
      α * γ ∈ Set.Ioo (c / K) (c / K + 1 / (h * K)) := by
  simp only [Set.mem_Ioo]
  constructor
  · rintro ⟨hθ, hh_lt⟩
    exact ⟨(stabilityThreshold_pos_iff_beta_gt hK).mp hθ,
      (inv_stabilityThreshold_gt_iff_beta_lt hK hh hθ).mp hh_lt⟩
  · rintro ⟨hlo, hhi⟩
    have hθ : 0 < stabilityThreshold α γ K c := (stabilityThreshold_pos_iff_beta_gt hK).mpr hlo
    exact ⟨hθ, (inv_stabilityThreshold_gt_iff_beta_lt hK hh hθ).mpr hhi⟩

/-- Decreasing the step size $0 < h_1 < h_2$ strictly enlarges the fixed-point convergence window
$(c / K, c / K + 1 / (h K))$ in parameter space (Figure 3). -/
theorem stabilityWindow_monotone_stepSize {K c h₁ h₂ : ℝ}
    (hK : 0 < K) (hh₁ : 0 < h₁) (hh : h₁ < h₂) :
    Set.Ioo (c / K) (c / K + 1 / (h₂ * K)) ⊂ Set.Ioo (c / K) (c / K + 1 / (h₁ * K)) := by
  have hh₂ : 0 < h₂ := hh₁.trans hh
  have hh₁K : 0 < h₁ * K := mul_pos hh₁ hK
  have hh₂K : 0 < h₂ * K := mul_pos hh₂ hK
  have hmul : h₁ * K < h₂ * K := mul_lt_mul_of_pos_right hh hK
  have hinv_pos : 0 < 1 / (h₂ * K) := one_div_pos.mpr hh₂K
  have hinv_lt : 1 / (h₂ * K) < 1 / (h₁ * K) := one_div_lt_one_div_of_lt hh₁K hmul
  rw [Set.ssubset_iff_subset_ne]
  refine ⟨fun β hβ ↦ ⟨hβ.1, by linarith [hβ.2]⟩, ?_⟩
  intro heq
  have hmem : c / K + 1 / (h₂ * K) ∈ Set.Ioo (c / K) (c / K + 1 / (h₁ * K)) :=
    ⟨by linarith, by linarith⟩
  rw [← heq] at hmem
  exact lt_irrefl _ hmem.2

end ParameterBoundaries

section JacobianCharacteristicHelpers

private lemma discreteRickerJacobianMat_eq3_eq_discreteLVJacobianMat {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    discreteRickerJacobianMat r K α γ c h (eq3 r K α γ c) =
      discreteLVJacobianMat r K α γ c h (eq3 r K α γ c) := by
  obtain ⟨hX, hY⟩ :=
    (preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one,
      discreteRickerJacobianMat_zero_zero, discreteRickerJacobianMat_zero_one,
      discreteRickerJacobianMat_one_zero, discreteRickerJacobianMat_one_one,
      discreteLVJacobianMat_zero_zero, discreteLVJacobianMat_zero_one,
      discreteLVJacobianMat_one_zero, discreteLVJacobianMat_one_one,
      hX, hY, Real.exp_zero, sub_self, mul_one, zero_sub] <;> ring

private lemma planarCharPolyB_discreteRickerMap_eq3 {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.planarCharPolyB (discreteRickerMap r K α γ c h) (eq3 r K α γ c) =
      h * coexistenceTrace r c α γ K - 2 := by
  obtain ⟨hX, hY⟩ :=
    (preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl
  rw [Dynamics.planarCharPolyB_apply, planarJacobianMatrix_discreteRickerMap, Matrix.trace_fin_two]
  simp only [discreteRickerJacobianMat_zero_zero, discreteRickerJacobianMat_one_one, hX, hY,
    Real.exp_zero, sub_self, zero_sub, eq3_fst, coexistenceTrace_apply]
  field_simp
  ring

private lemma planarCharPolyC_discreteRickerMap_eq3 {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.planarCharPolyC (discreteRickerMap r K α γ c h) (eq3 r K α γ c) =
      1 - h * coexistenceTrace r c α γ K +
        h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  obtain ⟨hX, hY⟩ :=
    (preyRate_eq_zero_and_predatorRate_eq_zero_iff hK hα hγ (eq3 r K α γ c)).mpr rfl
  rw [Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteRickerMap, Matrix.det_fin_two]
  simp only [discreteRickerJacobianMat_zero_zero, discreteRickerJacobianMat_zero_one,
    discreteRickerJacobianMat_one_zero, discreteRickerJacobianMat_one_one, hX, hY, Real.exp_zero,
    sub_self, mul_one, zero_sub, eq3_fst, eq3_snd, coexistenceTrace_apply,
    stabilityThreshold_apply]
  field_simp
  ring

private lemma planarCharPolyB_discreteLVMap_eq3 {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq3 r K α γ c) =
      h * coexistenceTrace r c α γ K - 2 := by
  rw [Dynamics.planarCharPolyB_apply, planarJacobianMatrix_discreteLVMap,
    ← discreteRickerJacobianMat_eq3_eq_discreteLVJacobianMat hK hα hγ,
    ← planarJacobianMatrix_discreteRickerMap, ← Dynamics.planarCharPolyB_apply]
  exact planarCharPolyB_discreteRickerMap_eq3 hK hα hγ

private lemma planarCharPolyC_discreteLVMap_eq3 {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq3 r K α γ c) =
      1 - h * coexistenceTrace r c α γ K +
        h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  rw [Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteLVMap,
    ← discreteRickerJacobianMat_eq3_eq_discreteLVJacobianMat hK hα hγ,
    ← planarJacobianMatrix_discreteRickerMap, ← Dynamics.planarCharPolyC_apply]
  exact planarCharPolyC_discreteRickerMap_eq3 hK hα hγ

private lemma monicQuadraticEval_discreteRickerMap_eq3_one {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteRickerMap r K α γ c h) (eq3 r K α γ c)) 1 =
      h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  rw [Dynamics.monicQuadraticEval_one, planarCharPolyB_discreteRickerMap_eq3 hK hα hγ,
    planarCharPolyC_discreteRickerMap_eq3 hK hα hγ]
  ring

private lemma monicQuadraticEval_discreteRickerMap_eq3_neg_one {r K α γ c h : ℝ}
    (hK : K ≠ 0) (hα : α ≠ 0) (hγ : γ ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap r K α γ c h) (eq3 r K α γ c))
      (Dynamics.planarCharPolyC (discreteRickerMap r K α γ c h) (eq3 r K α γ c)) (-1) =
      4 - 2 * h * coexistenceTrace r c α γ K +
        h ^ 2 * stabilityThreshold α γ K c * coexistenceTrace r c α γ K := by
  rw [Dynamics.monicQuadraticEval_neg_one, planarCharPolyB_discreteRickerMap_eq3 hK hα hγ,
    planarCharPolyC_discreteRickerMap_eq3 hK hα hγ]
  ring

private lemma monicQuadraticEval_discreteRickerMap_eq2_one {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap r K α γ c h) (eq2 K))
      (Dynamics.planarCharPolyC (discreteRickerMap r K α γ c h) (eq2 K)) 1 =
      -h ^ 2 * r * (Real.exp (stabilityThreshold α γ K c) - 1) := by
  rw [Dynamics.monicQuadraticEval_one, Dynamics.planarCharPolyB_apply,
    Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteRickerMap,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [discreteRickerJacobianMat_zero_zero, discreteRickerJacobianMat_zero_one,
    discreteRickerJacobianMat_one_zero, discreteRickerJacobianMat_one_one, eq2_fst, eq2_snd,
    preyRate_apply, predatorRate_apply, div_self hK, sub_self, mul_zero, Real.exp_zero,
    zero_mul, zero_sub, stabilityThreshold_apply]
  have hrK : r / K * K = r := div_mul_cancel₀ r hK
  rw [hrK]
  ring

private lemma monicQuadraticEval_discreteRickerMap_eq2_neg_one {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap r K α γ c h) (eq2 K))
      (Dynamics.planarCharPolyC (discreteRickerMap r K α γ c h) (eq2 K)) (-1) =
      (2 - h * r) * (2 + h * (Real.exp (stabilityThreshold α γ K c) - 1)) := by
  rw [Dynamics.monicQuadraticEval_neg_one, Dynamics.planarCharPolyB_apply,
    Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteRickerMap,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [discreteRickerJacobianMat_zero_zero, discreteRickerJacobianMat_zero_one,
    discreteRickerJacobianMat_one_zero, discreteRickerJacobianMat_one_one, eq2_fst, eq2_snd,
    preyRate_apply, predatorRate_apply, div_self hK, sub_self, mul_zero, Real.exp_zero,
    zero_mul, zero_sub, stabilityThreshold_apply]
  have hrK : r / K * K = r := div_mul_cancel₀ r hK
  rw [hrK]
  ring

private lemma monicQuadraticEval_discreteLVMap_eq2_one {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq2 K))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq2 K)) 1 =
      -h ^ 2 * r * stabilityThreshold α γ K c := by
  rw [Dynamics.monicQuadraticEval_one, Dynamics.planarCharPolyB_apply,
    Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteLVMap,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [discreteLVJacobianMat_zero_zero, discreteLVJacobianMat_zero_one,
    discreteLVJacobianMat_one_zero, discreteLVJacobianMat_one_one, eq2_fst, eq2_snd,
    preyRate_apply, predatorRate_apply, div_self hK, sub_self, mul_zero, zero_sub,
    stabilityThreshold_apply]
  have hrK : r / K * K = r := div_mul_cancel₀ r hK
  rw [hrK]
  ring

private lemma monicQuadraticEval_discreteLVMap_eq2_neg_one {r K α γ c h : ℝ} (hK : K ≠ 0) :
    Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap r K α γ c h) (eq2 K))
      (Dynamics.planarCharPolyC (discreteLVMap r K α γ c h) (eq2 K)) (-1) =
      (2 - h * r) * (2 + h * stabilityThreshold α γ K c) := by
  rw [Dynamics.monicQuadraticEval_neg_one, Dynamics.planarCharPolyB_apply,
    Dynamics.planarCharPolyC_apply, planarJacobianMatrix_discreteLVMap,
    Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [discreteLVJacobianMat_zero_zero, discreteLVJacobianMat_zero_one,
    discreteLVJacobianMat_one_zero, discreteLVJacobianMat_one_one, eq2_fst, eq2_snd,
    preyRate_apply, predatorRate_apply, div_self hK, sub_self, mul_zero, zero_sub,
    stabilityThreshold_apply]
  have hrK : r / K * K = r := div_mul_cancel₀ r hK
  rw [hrK]
  ring

end JacobianCharacteristicHelpers

section ParameterSpecializations

/-- Exact threshold $\theta = 21 / 20$, trace $T = 2 / 25$, and discriminant quantity
$T - 4\theta = -103 / 25 < 0$ for the Baxter parameter set
$(r, K, \alpha, \gamma, c) = (1/2, 2500, 1/20, 1/100, 1/5)$ (Section 4). -/
theorem baxter_threshold_and_trace :
    stabilityThreshold (1 / 20) (1 / 100) 2500 (1 / 5) = 21 / 20 ∧
      coexistenceTrace (1 / 2) (1 / 5) (1 / 20) (1 / 100) 2500 = 2 / 25 ∧
      coexistenceTrace (1 / 2) (1 / 5) (1 / 20) (1 / 100) 2500 -
        4 * stabilityThreshold (1 / 20) (1 / 100) 2500 (1 / 5) = -103 / 25 := by
  simp only [stabilityThreshold_apply, coexistenceTrace_apply]
  norm_num

/-- At unit step size $h = 1$, every complex Jacobian eigenvalue of the discrete Ricker-type map
at $E_3$ for the Baxter parameter set has imaginary part of magnitude $\sqrt{206} / 50$. -/
theorem baxter_eigenvalue_im_abs {μ : ℂ}
    (hμ : Dynamics.IsPlanarJacobianEigenvalue
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) μ) :
    |μ.im| = Real.sqrt 206 / 50 := by
  rw [Dynamics.isPlanarJacobianEigenvalue_iff_quad_eq_zero,
    planarCharPolyB_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num),
    planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)] at hμ
  simp only [stabilityThreshold_apply, coexistenceTrace_apply] at hμ
  have hre := congr_arg Complex.re hμ
  have him := congr_arg Complex.im hμ
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.zero_im] at hre him
  have him_ne : μ.im ≠ 0 := by
    intro h0
    rw [h0] at hre
    nlinarith [sq_nonneg (μ.re - 24 / 25)]
  have hre_val : μ.re = 24 / 25 := by
    have hfac : μ.im * (2 * μ.re - 48 / 25) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | hlin
    · exact absurd h0 him_ne
    · linarith
  have hsq : μ.im ^ 2 = (Real.sqrt 206 / 50) ^ 2 := by
    have hsq_sqrt : Real.sqrt 206 ^ 2 = 206 := Real.sq_sqrt (by norm_num)
    rw [div_pow, hsq_sqrt]
    rw [hre_val] at hre
    linarith
  have hnonneg : 0 ≤ Real.sqrt 206 / 50 := div_nonneg (Real.sqrt_nonneg 206) (by norm_num)
  rcases abs_cases μ.im with ⟨h1, _⟩ | ⟨h1, _⟩ <;> nlinarith [hsq, hnonneg]

/-- For the Baxter parameter set at unit step size $h = 1 > 20 / 21 = 1 / \theta$, the coexistence
equilibrium $E_3$ of the discrete Ricker-type map is repelling (Figure 1, blue curve). -/
theorem baxter_unit_step_repelling :
    Dynamics.IsPlanarRepellingFixedPt
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) := by
  have hfix : Function.IsFixedPt
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) :=
    (isFixedPt_discreteRickerMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _).mpr (Or.inr (Or.inr rfl))
  have hdiff : DifferentiableAt ℝ
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) :=
    (hasFDerivAt_discreteRickerMap _ _ _ _ _ _ _).differentiableAt
  have hF1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
      (Dynamics.planarCharPolyC (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5))) 1 := by
    rw [monicQuadraticEval_discreteRickerMap_eq3_one (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  have hFm1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
      (Dynamics.planarCharPolyC (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5))) (-1) := by
    rw [monicQuadraticEval_discreteRickerMap_eq3_neg_one (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  have hC : 1 < Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) := by
    rw [planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
    (Dynamics.planarCharPolyC (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
  obtain ⟨hz₁, hz₂⟩ := (Dynamics.jury_norm_gt_one_of_pos_iff hroots hF1).mpr ⟨hFm1, hC⟩
  refine ⟨hfix, hdiff, fun μ hμ ↦ ?_⟩
  rcases (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mp hμ with
    rfl | rfl <;> assumption

/-- At the critical step size $h = 20 / 21 = 1 / \theta$ for the Baxter parameter set, the
coexistence equilibrium $E_3$ is non-hyperbolic (eigenvalues on the unit circle) for both the
discrete Ricker-type map and the discrete Lotka–Volterra map (Figure 5). -/
theorem baxter_boundary_step_nonhyperbolic :
    ¬ Dynamics.IsPlanarHyperbolicFixedPt
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) ∧
      ¬ Dynamics.IsPlanarHyperbolicFixedPt
        (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) := by
  have hB : Dynamics.planarCharPolyB
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) = -202 / 105 := by
    rw [planarCharPolyB_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [coexistenceTrace_apply]
    norm_num
  have hC : Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) = 1 := by
    rw [planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
    (Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
  obtain ⟨_, _, hn1, _⟩ := (Dynamics.jury_nonreal_unit_circle_iff hroots).mpr
    ⟨by linarith, by linarith, hC⟩
  have heig_rk : Dynamics.IsPlanarJacobianEigenvalue
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) z₁ :=
    (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)
  have hB_lv : Dynamics.planarCharPolyB
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) = -202 / 105 := by
    rw [planarCharPolyB_discreteLVMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [coexistenceTrace_apply]
    norm_num
  have hC_lv : Dynamics.planarCharPolyC
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) = 1 := by
    rw [planarCharPolyC_discreteLVMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  obtain ⟨w₁, w₂, hroots_lv⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
    (Dynamics.planarCharPolyC
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)))
  obtain ⟨_, _, hn1_lv, _⟩ := (Dynamics.jury_nonreal_unit_circle_iff hroots_lv).mpr
    ⟨by linarith, by linarith, hC_lv⟩
  have heig_lv : Dynamics.IsPlanarJacobianEigenvalue
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5) (20 / 21))
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 5)) w₁ :=
    (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots_lv).mpr (Or.inl rfl)
  exact ⟨fun hhyp ↦ hhyp.2.2 z₁ heig_rk hn1, fun hhyp ↦ hhyp.2.2 w₁ heig_lv hn1_lv⟩

/-- At the critical boundary attack rate $\alpha = 0.048 = 6 / 125$ with unit step size $h = 1$,
$\theta = 1 = 1 / h$ and the coexistence equilibrium $E_3$ of the discrete Ricker-type map is
non-hyperbolic (Figure 1, red curve). -/
theorem alpha_critical_nonhyperbolic :
    stabilityThreshold (6 / 125) (1 / 100) 2500 (1 / 5) = 1 ∧
      ¬ Dynamics.IsPlanarHyperbolicFixedPt
        (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
        (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)) := by
  have hθ : stabilityThreshold (6 / 125) (1 / 100) 2500 (1 / 5) = 1 := by
    simp only [stabilityThreshold_apply]
    norm_num
  have hB : Dynamics.planarCharPolyB
      (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)) = -23 / 12 := by
    rw [planarCharPolyB_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [coexistenceTrace_apply]
    norm_num
  have hC : Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)) = 1 := by
    rw [planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
    simp only [stabilityThreshold_apply, coexistenceTrace_apply]
    norm_num
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB
      (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)))
    (Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)))
  obtain ⟨_, _, hn1, _⟩ := (Dynamics.jury_nonreal_unit_circle_iff hroots).mpr
    ⟨by linarith, by linarith, hC⟩
  have heig : Dynamics.IsPlanarJacobianEigenvalue
      (discreteRickerMap (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (6 / 125) (1 / 100) (1 / 5)) z₁ :=
    (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl)
  exact ⟨hθ, fun hhyp ↦ hhyp.2.2 z₁ heig hn1⟩

/-- At the reduced attack rate $\alpha = 0.04 = 1 / 25$ with unit step size $h = 1$,
$\theta = 4 / 5 < 1 / h$, the coexistence equilibrium is $E_3 = (500, 10)$, and $E_3$ is an
attracting fixed point of the discrete Ricker-type map (Figure 1, black curve). -/
theorem alpha_stable_attracting :
    stabilityThreshold (1 / 25) (1 / 100) 2500 (1 / 5) = 4 / 5 ∧
      eq3 (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5) = (500, 10) ∧
      Dynamics.IsPlanarAttractingFixedPt
        (discreteRickerMap (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5) 1) (500, 10) := by
  have hθ : stabilityThreshold (1 / 25) (1 / 100) 2500 (1 / 5) = 4 / 5 := by
    simp only [stabilityThreshold_apply]
    norm_num
  have heq3 : eq3 (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5) = (500, 10) := by
    ext <;> simp <;> norm_num
  refine ⟨hθ, heq3, ?_⟩
  rw [← heq3]
  have hfix : Function.IsFixedPt
      (discreteRickerMap (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5)) :=
    (isFixedPt_discreteRickerMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _).mpr (Or.inr (Or.inr rfl))
  have hdiff : DifferentiableAt ℝ
      (discreteRickerMap (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5) 1)
      (eq3 (1 / 2) 2500 (1 / 25) (1 / 100) (1 / 5)) :=
    (hasFDerivAt_discreteRickerMap _ _ _ _ _ _ _).differentiableAt
  rw [Dynamics.isPlanarAttractingFixedPt_iff_jury hfix hdiff,
    monicQuadraticEval_discreteRickerMap_eq3_one (by norm_num) (by norm_num) (by norm_num),
    monicQuadraticEval_discreteRickerMap_eq3_neg_one (by norm_num) (by norm_num) (by norm_num),
    planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
  simp only [stabilityThreshold_apply, coexistenceTrace_apply]
  norm_num

/-- Perturbing predator mortality to $c = 1 / 4 + \varepsilon$ with $0 < \varepsilon < 1$ yields
$\theta = 1 - \varepsilon > 0$ and $1 < 1 / (1 - \varepsilon)$, stabilizing $E_3$ as an attracting
fixed point at unit step size $h = 1$ for both the discrete Ricker-type and discrete
Lotka–Volterra maps (Section 4). -/
theorem mortality_perturbation_attracting {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    stabilityThreshold (1 / 20) (1 / 100) 2500 (1 / 4 + ε) = 1 - ε ∧
      1 < 1 / (1 - ε) ∧
      Dynamics.IsPlanarAttractingFixedPt
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) ∧
      Dynamics.IsPlanarAttractingFixedPt
        (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) := by
  have hθ : stabilityThreshold (1 / 20) (1 / 100) 2500 (1 / 4 + ε) = 1 - ε := by
    simp only [stabilityThreshold_apply]
    ring
  have hinv : 1 < 1 / (1 - ε) := one_lt_one_div (by linarith) (by linarith)
  have hc_ne : (1 / 4 + ε : ℝ) ≠ 0 := by linarith
  have hT_eq : coexistenceTrace (1 / 2) (1 / 4 + ε) (1 / 20) (1 / 100) 2500 =
      (2 / 5) * (1 / 4 + ε) := by
    simp only [coexistenceTrace_apply]
    ring
  have hT_pos : 0 < coexistenceTrace (1 / 2) (1 / 4 + ε) (1 / 20) (1 / 100) 2500 := by
    rw [hT_eq]; linarith
  have hT_lt : coexistenceTrace (1 / 2) (1 / 4 + ε) (1 / 20) (1 / 100) 2500 < 1 / 2 := by
    rw [hT_eq]; linarith
  have hF1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)))
      (Dynamics.planarCharPolyC
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε))) 1 := by
    rw [monicQuadraticEval_discreteRickerMap_eq3_one (by norm_num) (by norm_num) (by norm_num), hθ]
    nlinarith
  have hFm1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)))
      (Dynamics.planarCharPolyC
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε))) (-1) := by
    rw [monicQuadraticEval_discreteRickerMap_eq3_neg_one (by norm_num) (by norm_num) (by norm_num),
      hθ]
    nlinarith
  have hC : Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) < 1 := by
    rw [planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num), hθ]
    nlinarith
  have hfix_rk : Function.IsFixedPt
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) :=
    (isFixedPt_discreteRickerMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hc_ne (by norm_num) _).mpr (Or.inr (Or.inr rfl))
  have hdiff_rk : DifferentiableAt ℝ
      (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) :=
    (hasFDerivAt_discreteRickerMap _ _ _ _ _ _ _).differentiableAt
  have hfix_lv : Function.IsFixedPt
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) :=
    (isFixedPt_discreteLVMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hc_ne (by norm_num) _).mpr (Or.inr (Or.inr rfl))
  have hdiff_lv : DifferentiableAt ℝ
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) :=
    (hasFDerivAt_discreteLVMap _ _ _ _ _ _ _).differentiableAt
  have hB_eq : Dynamics.planarCharPolyB
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) =
      Dynamics.planarCharPolyB
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) := by
    rw [planarCharPolyB_discreteLVMap_eq3 (by norm_num) (by norm_num) (by norm_num),
      planarCharPolyB_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
  have hC_eq : Dynamics.planarCharPolyC
      (discreteLVMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
      (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) =
      Dynamics.planarCharPolyC
        (discreteRickerMap (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε) 1)
        (eq3 (1 / 2) 2500 (1 / 20) (1 / 100) (1 / 4 + ε)) := by
    rw [planarCharPolyC_discreteLVMap_eq3 (by norm_num) (by norm_num) (by norm_num),
      planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num)]
  refine ⟨hθ, hinv,
    (Dynamics.isPlanarAttractingFixedPt_iff_jury hfix_rk hdiff_rk).mpr ⟨hF1, hFm1, hC⟩,
    (Dynamics.isPlanarAttractingFixedPt_iff_jury hfix_lv hdiff_lv).mpr ?_⟩
  rw [hB_eq, hC_eq]
  exact ⟨hF1, hFm1, hC⟩

end ParameterSpecializations

section ErrataCounterexamples

private lemma exp_neg_one_lt_three_sevenths : Real.exp (-1) < 3 / 7 := by
  have h1 : (4 / 3 : ℝ) ≤ Real.exp (1 / 3) := by
    have h := Real.add_one_le_exp (1 / 3 : ℝ)
    linarith
  have h2 : (4 / 3 : ℝ) ^ 3 ≤ Real.exp 1 := by
    calc (4 / 3 : ℝ) ^ 3 ≤ Real.exp (1 / 3) ^ 3 := by gcongr
      _ = Real.exp (3 * (1 / 3 : ℝ)) := (Real.exp_nat_mul (1 / 3) 3).symm
      _ = Real.exp 1 := by norm_num
  have h3 : (7 / 3 : ℝ) < Real.exp 1 := by linarith [show (7 / 3 : ℝ) < (4 / 3 : ℝ) ^ 3 by norm_num]
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma log_half_lt_neg_two_fifths : Real.log (1 - (1 / 2 : ℝ)) < -2 / 5 := by
  have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
    have h := Real.add_one_le_exp (-1 / 5 : ℝ)
    linarith
  have h2 : (4 / 5 : ℝ) ^ 2 ≤ Real.exp (-2 / 5) := by
    calc (4 / 5 : ℝ) ^ 2 ≤ Real.exp (-1 / 5) ^ 2 := by gcongr
      _ = Real.exp (2 * (-1 / 5 : ℝ)) := (Real.exp_nat_mul (-1 / 5) 2).symm
      _ = Real.exp (-2 / 5) := by norm_num
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  linarith [show 1 - (1 / 2 : ℝ) < (4 / 5 : ℝ) ^ 2 by norm_num]

/-- Counterexample to Section 3 item (i) / Table 1 for $E_2$ in the discrete Ricker-type map:
at $(r, K, \alpha, \gamma, c, h) = (1/2, 1, 2/5, 1, 7/5, 7/2)$, all parameters are positive,
$\theta = -1 < -1/2 = -r$, and $E_2 = (1, 0)$ is a hyperbolic saddle fixed point, yet
$2 / r = 4 \not< 7 / 2 = h$. -/
theorem erratum_eq2_ricker_saddle_counterexample :
    (0 < (1 / 2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (2 / 5 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < (7 / 5 : ℝ) ∧ 0 < (7 / 2 : ℝ)) ∧
      stabilityThreshold (2 / 5) 1 1 (7 / 5) = -1 ∧
      stabilityThreshold (2 / 5) 1 1 (7 / 5) < -(1 / 2 : ℝ) ∧
      Dynamics.IsPlanarSaddleFixedPt
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1) ∧
      ¬ (2 / (1 / 2 : ℝ) < (7 / 2 : ℝ) ∧ (7 / 2 : ℝ) < 2 / (1 - Real.exp (-1))) := by
  have hθ : stabilityThreshold (2 / 5) 1 1 (7 / 5) = -1 := by
    simp only [stabilityThreshold_apply]
    norm_num
  have hfix : Function.IsFixedPt
      (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1) :=
    (isFixedPt_discreteRickerMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _).mpr (Or.inr (Or.inl rfl))
  have hdiff : DifferentiableAt ℝ
      (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1) :=
    (hasFDerivAt_discreteRickerMap _ _ _ _ _ _ _).differentiableAt
  have hexp_lt : Real.exp (-1) < 3 / 7 := exp_neg_one_lt_three_sevenths
  have hF1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1))
      (Dynamics.planarCharPolyC
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1)) 1 := by
    rw [monicQuadraticEval_discreteRickerMap_eq2_one (by norm_num), hθ]
    nlinarith
  have hFm1 : Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1))
      (Dynamics.planarCharPolyC
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1)) (-1) < 0 := by
    rw [monicQuadraticEval_discreteRickerMap_eq2_neg_one (by norm_num), hθ]
    nlinarith
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB
      (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1))
    (Dynamics.planarCharPolyC
      (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1))
  obtain ⟨h1, h2⟩ | ⟨h2, h1⟩ := (Dynamics.jury_saddle_roots_of_pos_iff hroots hF1).mpr hFm1
  · have hsad : Dynamics.IsPlanarSaddleFixedPt
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1) :=
      Dynamics.isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr ⟨hfix, hdiff, z₁, z₂,
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl),
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl),
        h1, h2⟩
    refine ⟨by norm_num, hθ, by linarith, hsad, fun hcond ↦ ?_⟩
    norm_num at hcond
  · have hsad : Dynamics.IsPlanarSaddleFixedPt
        (discreteRickerMap (1 / 2) 1 (2 / 5) 1 (7 / 5) (7 / 2)) (eq2 1) :=
      Dynamics.isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr ⟨hfix, hdiff, z₂, z₁,
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl),
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl),
        h2, h1⟩
    refine ⟨by norm_num, hθ, by linarith, hsad, fun hcond ↦ ?_⟩
    norm_num at hcond

/-- Counterexample to Section 3 items (i)–(ii) / Table 1 for $E_2$ in the discrete Lotka–Volterra
map: at $(r, K, \alpha, \gamma, c, h) = (1/2, 1, 1, 1, 7/5, 9/2)$, all parameters are positive,
$\theta = -2/5 > \ln(1 - 1/2)$, and $E_2 = (1, 0)$ is a hyperbolic saddle fixed point, yet
$2 / r = 4 \not> 9 / 2 = h$ (and $\theta \not< \ln(1 - r)$). -/
theorem erratum_eq2_lv_saddle_counterexample :
    (0 < (1 / 2 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < (7 / 5 : ℝ) ∧ 0 < (9 / 2 : ℝ)) ∧
      stabilityThreshold 1 1 1 (7 / 5) = -2 / 5 ∧
      Real.log (1 - (1 / 2 : ℝ)) < -2 / 5 ∧
      Dynamics.IsPlanarSaddleFixedPt
        (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1) ∧
      ¬ (2 / (1 / 2 : ℝ) > (9 / 2 : ℝ) ∧ (9 / 2 : ℝ) > -2 / (-2 / 5 : ℝ)) := by
  have hθ : stabilityThreshold 1 1 1 (7 / 5) = -2 / 5 := by
    simp only [stabilityThreshold_apply]
    norm_num
  have hfix : Function.IsFixedPt
      (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1) :=
    (isFixedPt_discreteLVMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _).mpr (Or.inr (Or.inl rfl))
  have hdiff : DifferentiableAt ℝ
      (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1) :=
    (hasFDerivAt_discreteLVMap _ _ _ _ _ _ _).differentiableAt
  have hF1 : 0 < Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1))
      (Dynamics.planarCharPolyC (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1)) 1 := by
    rw [monicQuadraticEval_discreteLVMap_eq2_one (by norm_num), hθ]
    norm_num
  have hFm1 : Dynamics.monicQuadraticEval
      (Dynamics.planarCharPolyB (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1))
      (Dynamics.planarCharPolyC (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1))
      (-1) < 0 := by
    rw [monicQuadraticEval_discreteLVMap_eq2_neg_one (by norm_num), hθ]
    norm_num
  obtain ⟨z₁, z₂, hroots⟩ := Dynamics.exists_isQuadraticRootPair
    (Dynamics.planarCharPolyB (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1))
    (Dynamics.planarCharPolyC (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1))
  obtain ⟨h1, h2⟩ | ⟨h2, h1⟩ := (Dynamics.jury_saddle_roots_of_pos_iff hroots hF1).mpr hFm1
  · have hsad : Dynamics.IsPlanarSaddleFixedPt
        (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1) :=
      Dynamics.isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr ⟨hfix, hdiff, z₁, z₂,
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl),
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl),
        h1, h2⟩
    refine ⟨by norm_num, hθ, log_half_lt_neg_two_fifths, hsad, fun hcond ↦ ?_⟩
    norm_num at hcond
  · have hsad : Dynamics.IsPlanarSaddleFixedPt
        (discreteLVMap (1 / 2) 1 1 1 (7 / 5) (9 / 2)) (eq2 1) :=
      Dynamics.isPlanarSaddleFixedPt_iff_exists_eigenvalues.mpr ⟨hfix, hdiff, z₂, z₁,
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inr rfl),
        (Dynamics.isPlanarJacobianEigenvalue_iff_of_isQuadraticRootPair hroots).mpr (Or.inl rfl),
        h2, h1⟩
    refine ⟨by norm_num, hθ, log_half_lt_neg_two_fifths, hsad, fun hcond ↦ ?_⟩
    norm_num at hcond

/-- Counterexample to Section 3 item (i) / Table 1 for $E_3$ in the repeated-root regime
$T = 4\theta > 0$: at $(r, K, \alpha, \gamma, c, h) = (4/3, 1, 1, 1, 3/4, 1)$, all parameters
are positive, $\theta = 1 / 4 > 0$, $T = 1 = 4\theta$, and $E_3$ is an attracting fixed point of
the discrete Ricker-type map (with repeated eigenvalue $1 / 2$), yet $h = 1 \not< 1 / 4 = T / 4$. -/
theorem erratum_eq3_repeated_root_counterexample :
    (0 < (4 / 3 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < (3 / 4 : ℝ) ∧ 0 < (1 : ℝ)) ∧
      stabilityThreshold 1 1 1 (3 / 4) = 1 / 4 ∧
      coexistenceTrace (4 / 3) (3 / 4) 1 1 1 = 1 ∧
      coexistenceTrace (4 / 3) (3 / 4) 1 1 1 = 4 * stabilityThreshold 1 1 1 (3 / 4) ∧
      Dynamics.IsPlanarAttractingFixedPt
        (discreteRickerMap (4 / 3) 1 1 1 (3 / 4) 1) (eq3 (4 / 3) 1 1 1 (3 / 4)) ∧
      ¬ ((1 : ℝ) < (1 : ℝ) / 4) := by
  have hθ : stabilityThreshold 1 1 1 (3 / 4) = 1 / 4 := by
    simp only [stabilityThreshold_apply]
    norm_num
  have hT : coexistenceTrace (4 / 3) (3 / 4) 1 1 1 = 1 := by
    simp only [coexistenceTrace_apply]
    norm_num
  have hfix : Function.IsFixedPt
      (discreteRickerMap (4 / 3) 1 1 1 (3 / 4) 1) (eq3 (4 / 3) 1 1 1 (3 / 4)) :=
    (isFixedPt_discreteRickerMap_iff (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) _).mpr (Or.inr (Or.inr rfl))
  have hdiff : DifferentiableAt ℝ
      (discreteRickerMap (4 / 3) 1 1 1 (3 / 4) 1) (eq3 (4 / 3) 1 1 1 (3 / 4)) :=
    (hasFDerivAt_discreteRickerMap _ _ _ _ _ _ _).differentiableAt
  have hattr : Dynamics.IsPlanarAttractingFixedPt
      (discreteRickerMap (4 / 3) 1 1 1 (3 / 4) 1) (eq3 (4 / 3) 1 1 1 (3 / 4)) := by
    rw [Dynamics.isPlanarAttractingFixedPt_iff_jury hfix hdiff,
      monicQuadraticEval_discreteRickerMap_eq3_one (by norm_num) (by norm_num) (by norm_num),
      monicQuadraticEval_discreteRickerMap_eq3_neg_one (by norm_num) (by norm_num) (by norm_num),
      planarCharPolyC_discreteRickerMap_eq3 (by norm_num) (by norm_num) (by norm_num), hθ, hT]
    norm_num
  exact ⟨by norm_num, hθ, hT, by linarith, hattr, by norm_num⟩

end ErrataCounterexamples

end Papers.arxiv_2303_00967

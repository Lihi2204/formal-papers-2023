module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Eva G. Villalba, Juan R.
   Torregrosa, Paula Triguero-Navarro, "Introducing memory to a family of multi-step
   multidimensional iterative methods with weight function", arXiv:2301.07991,
   https://arxiv.org/abs/2301.07991, DOI: https://doi.org/10.1016/j.exmath.2023.04.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07991.BenchmarkSystems
public import Papers.arxiv_2301_07991.MemorylessConvergence

import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local Convergence Analysis of Memory-Based Multi-Step Iterative Schemes

Local R-order convergence theorems for the Genocchi–Hermite memory family `SWD_m`, the Kurchatov
memory family `SWK_m`, and their sign-corrected variants `SWD_m^corr` and `SWK_m^corr`, together
with finite-dimensional matrix-weight specializations and non-vacuous benchmark instantiations for
the Section 5 nonlinear test problems from A. Cordero, E. G. Villalba, J. R. Torregrosa, and
P. Triguero-Navarro, *Introducing memory to a family of multi-step multidimensional iterative
methods with weight function* (`arXiv:2301.07991`, `arXiv:2301.07991v1`, *Expositiones
Mathematicae*, 2023), formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swdIterates`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swdIterates_two`: local R-order
  `swdOrder m` (`m + √(m^2 + m)`) convergence of `swdIterates` for `m ≥ 1` and `swdCorrOrder 2`
  (`2 + √6`) at `m = 2`.
* `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swkIterates`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swkIterates_two`: local R-order
  `swkOrder m` (`m + √(m^2 + 2m)`) convergence of `swkIterates` for `m ≥ 1` and `swkCorrOrder 2`
  (`2 + √8`) at `m = 2`.
* `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swdCorrIterates`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swkCorrIterates`: local R-order
  `swdCorrOrder m` (`m + √(m^2 + 2m - 2)`) and `swkCorrOrder m` (`m + √(m^2 + 4m - 4)`)
  convergence for `m ≥ 2` under the sign-corrected auxiliary point `v^{(k)} = z₁^{(k)} - δ F(z₁)`.
* `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swdIterates_matrix`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swkIterates_matrix`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swdCorrIterates_matrix`,
  `Papers.arxiv_2301_07991.exists_ball_hasROrderAtLeast_swkCorrIterates_matrix`:
  finite-dimensional matrix-weight specializations on `EuclideanSpace ℝ (Fin n)`.
* `Papers.arxiv_2301_07991.exists_ball_trigBenchmarkSystem_convergence`,
  `Papers.arxiv_2301_07991.exists_ball_quadBenchmarkSystem_convergence`,
  `Papers.arxiv_2301_07991.exists_ball_cubicBenchmarkPoly_convergence`: non-vacuous benchmark
  instantiations of both memoryless and memory convergence theorems on Section 5 nonlinear systems.

## Source correspondence

* Section 3 (`\label{TeoremaM1}`,
  lines 227–331): `exists_ball_hasROrderAtLeast_swdIterates`,
  `exists_ball_hasROrderAtLeast_swdIterates_two`, `exists_ball_hasROrderAtLeast_swkIterates`,
  `exists_ball_hasROrderAtLeast_swkIterates_two`, `exists_ball_hasROrderAtLeast_swdCorrIterates`,
  `exists_ball_hasROrderAtLeast_swkCorrIterates`, and their matrix specializations.
* Section 5 (`Articulo_sinformato.tex`, lines 434–495, Table 1 lines 461–470):
  `exists_ball_trigBenchmarkSystem_convergence`, `exists_ball_quadBenchmarkSystem_convergence`,
  `exists_ball_cubicBenchmarkPoly_convergence`.

## Formalization Notes

In `\label{TeoremaM1}` (`Articulo_sinformato.tex`, line 251), the weight hypotheses are printed as
`H(0) = 1`, `H₁ = -1`, `H₂ = 2`, whereas lines 105–106 and 178–179 expand around `I` (`1`),
formalized here via `IsSecondOrderWeight H (-1) 2`. Moreover, under the Eq. `\label{Method}` sign
`v^{(k)} = z₁^{(k)} + δ F(z₁^{(k)})` (line 72), `SWD_m` and `SWK_m` achieve R-orders
`swdOrder m = m + √(m^2 + m)` and `swkOrder m = m + √(m^2 + 2m)` (matching Theorem 2 at `m = 2`),
while `swdCorrOrder m` and `swkCorrOrder m` hold for `m ≥ 2` under the line 162 sign
`v^{(k)} = z₁^{(k)} - δ F(z₁^{(k)})`.
-/

public section

namespace Papers.arxiv_2301_07991

open Filter Metric Set
open scoped ContDiff Matrix.Norms.L2Operator Topology

/-! ### 1. Local Divided-Difference Parameter Bounds and Delayed-Sum Driver -/

private lemma exists_pos_le5 {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) (h₃ : 0 < a₃) (h₄ : 0 < a₄) (h₅ : 0 < a₅) :
    ∃ ρ > 0, ρ ≤ a₁ ∧ ρ ≤ a₂ ∧ ρ ≤ a₃ ∧ ρ ≤ a₄ ∧ ρ ≤ a₅ := by
  let m3 := min a₄ a₅
  let m2 := min a₃ m3
  let m1 := min a₂ m2
  refine ⟨min a₁ m1, lt_min h₁ (lt_min h₂ (lt_min h₃ (lt_min h₄ h₅))),
    min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))
  · exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))

private lemma exists_ball_c3_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E} (hF : ContDiffOn ℝ 3 F D) :
    ∃ r > 0, ∃ M₂ > 0, ∃ M₃ > 0, r ≤ 1 ∧ Metric.ball α r ⊆ D ∧
      ContDiffOn ℝ 3 F (Metric.ball α r) ∧
      (∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂) ∧
      ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃ := by
  obtain ⟨r₀, hr₀, M₂₀, _, M₃₀, _, hball₀, hM₂_bd, hM₃_bd⟩ :=
    exists_ball_norm_fderiv_two_three_le hD hα hF
  let r : ℝ := min 1 r₀
  have hsub : Metric.ball α r ⊆ Metric.ball α r₀ := Metric.ball_subset_ball (min_le_right _ _)
  have hDsub : Metric.ball α r ⊆ D := hsub.trans hball₀
  refine ⟨r, lt_min zero_lt_one hr₀, M₂₀ + 1, by positivity, M₃₀ + 1, by positivity,
    min_le_left _ _, hDsub, hF.mono hDsub,
    fun z hz ↦ (hM₂_bd z (hsub hz)).trans (le_add_of_nonneg_right zero_le_one),
    fun z hz ↦ (hM₃_bd z (hsub hz)).trans (le_add_of_nonneg_right zero_le_one)⟩

private lemma add_pow_le_two_pow_sum_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ 2 ^ k * (u ^ k + v ^ k) := by
  have hmax_le : (u + v) ^ k ≤ (2 * max u v) ^ k :=
    pow_le_pow_left₀ (add_nonneg hu hv) (by linarith [le_max_left u v, le_max_right u v]) k
  have hmax_pow : (max u v) ^ k ≤ u ^ k + v ^ k := by
    rcases le_total u v with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg hu k)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg hv k)
  calc (u + v) ^ k ≤ 2 ^ k * (max u v) ^ k := hmax_le.trans_eq (mul_pow 2 (max u v) k)
    _ ≤ 2 ^ k * (u ^ k + v ^ k) := mul_le_mul_of_nonneg_left hmax_pow (by positivity)

private lemma pow_three_le_sq_mem {x : ℝ} (hx1 : x ≤ 1) : x ^ 3 ≤ x ^ 2 := by
  calc x ^ 3 = x ^ 2 * x := pow_succ x 2
    _ ≤ x ^ 2 * 1 := mul_le_mul_of_nonneg_left hx1 (sq_nonneg x)
    _ = x ^ 2 := mul_one _

private lemma pow_four_le_three_mem {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ^ 4 ≤ x ^ 3 := by
  calc x ^ 4 = x ^ 3 * x := pow_succ x 3
    _ ≤ x ^ 3 * 1 := mul_le_mul_of_nonneg_left hx1 (pow_nonneg hx0 3)
    _ = x ^ 3 := mul_one _

private lemma genocchi_param_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r M₂ K : ℝ} (hF2 : ContDiffOn ℝ 2 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hinv : (fderiv ℝ F α).IsInvertible) (hK : ‖(fderiv ℝ F α).inverse‖ ≤ K)
    {x y : E} (hx : x ∈ Metric.ball α r) (hy : y ∈ Metric.ball α r)
    (hlt : K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) ≤ 1 / 2) :
    let J := fderiv ℝ F α
    let D := genocchiDivDiff F x y
    D.IsInvertible ∧ ‖D.inverse‖ ≤ 2 * K ∧
      ‖(1 : E →L[ℝ] E) + (-D.inverse).comp J‖ ≤ K * M₂ * (‖x - α‖ + ‖y - α‖) ∧
      ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • D.inverse).comp J‖ ≤
        2 * (K * M₂ * (‖x - α‖ + ‖y - α‖)) := by
  intro J D
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hdiff : ‖D - J‖ ≤ (M₂ / 2) * (‖x - α‖ + ‖y - α‖) :=
    norm_genocchiDivDiff_sub_fderiv_le hF2 hM₂ hx hy
  have hlt' : K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) < 1 := hlt.trans_lt (by norm_num)
  have hDinv : D.IsInvertible := isInvertible_genocchiDivDiff_of_norm_lt hF2 hM₂ hinv hK hx hy hlt'
  have hDinv_norm : ‖D.inverse‖ ≤ 2 * K := by
    refine (norm_inverse_genocchiDivDiff_le hF2 hM₂ hinv hK hx hy hlt').trans ?_
    calc K / (1 - K * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖))) ≤ K / (1 / 2) :=
          div_le_div_of_nonneg_left hK0 (by norm_num) (by linarith)
      _ = 2 * K := by ring
  have hDD : D.inverse.comp D = 1 := hDinv.inverse_comp_self
  have h1 : (1 : E →L[ℝ] E) + (-D.inverse).comp J = D.inverse.comp (D - J) := by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_sub, hDD]; abel
  have h1_norm : ‖(1 : E →L[ℝ] E) + (-D.inverse).comp J‖ ≤ K * M₂ * (‖x - α‖ + ‖y - α‖) := by
    rw [h1]
    calc ‖D.inverse.comp (D - J)‖ ≤ ‖D.inverse‖ * ‖D - J‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (2 * K) * ((M₂ / 2) * (‖x - α‖ + ‖y - α‖)) :=
          mul_le_mul hDinv_norm hdiff (norm_nonneg _) (by positivity)
      _ = K * M₂ * (‖x - α‖ + ‖y - α‖) := by ring
  have h2 : (2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • D.inverse).comp J =
      (2 : ℝ) • ((1 : E →L[ℝ] E) + (-D.inverse).comp J) := by
    rw [show (-2 : ℝ) • D.inverse = (2 : ℝ) • (-D.inverse) by rw [smul_neg]; norm_num,
      ContinuousLinearMap.smul_comp, smul_add]
  have h2_norm : ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • D.inverse).comp J‖ ≤
      2 * (K * M₂ * (‖x - α‖ + ‖y - α‖)) := by
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact mul_le_mul_of_nonneg_left h1_norm (by norm_num)
  exact ⟨hDinv, hDinv_norm, h1_norm, h2_norm⟩

private lemma kurchatov_param_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : E → E} {α : E} {r M₂ M₃ K : ℝ} (hF3 : ContDiffOn ℝ 3 F (Metric.ball α r))
    (hM₂ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ F) z‖ ≤ M₂)
    (hM₃ : ∀ z ∈ Metric.ball α r, ‖fderiv ℝ (fderiv ℝ (fderiv ℝ F)) z‖ ≤ M₃)
    (hinv : (fderiv ℝ F α).IsInvertible) (hK : ‖(fderiv ℝ F α).inverse‖ ≤ K)
    {x y : E} (hr : 0 < r) (hx : ‖x - α‖ < r / 3) (hy : ‖y - α‖ < r / 3)
    (hlt : K * (M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2) ≤ 1 / 2) :
    let J := fderiv ℝ F α
    let K_op := kurchatovDivDiff F x y
    K_op.IsInvertible ∧ ‖K_op.inverse‖ ≤ 2 * K ∧
      ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ ≤
        2 * K * (M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2) ∧
      ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • K_op.inverse).comp J‖ ≤
        4 * K * (M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2) := by
  intro J K_op
  have hK0 : 0 ≤ K := (norm_nonneg _).trans hK
  have hy_ball : y ∈ Metric.ball α r :=
    Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)
  have hxy_ball : (2 : ℝ) • x - y ∈ Metric.ball α r := by
    rw [Metric.mem_ball, dist_eq_norm,
      show (2 : ℝ) • x - y - α = (2 : ℝ) • (x - α) - (y - α) by module]
    calc ‖(2 : ℝ) • (x - α) - (y - α)‖ ≤ ‖(2 : ℝ) • (x - α)‖ + ‖y - α‖ := norm_sub_le _ _
      _ = 2 * ‖x - α‖ + ‖y - α‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ < 2 * (r / 3) + (r / 3) := add_lt_add (by linarith) hy
      _ = r := by ring
  have hdiff : ‖K_op - J‖ ≤ M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2 :=
    norm_kurchatovDivDiff_sub_fderiv_le hF3 hM₂ hM₃ hy_ball hxy_ball
  have hmul : K * ‖K_op - J‖ < 1 :=
    ((mul_le_mul_of_nonneg_left hdiff hK0).trans hlt).trans_lt (by norm_num)
  have hKinv : K_op.IsInvertible := hinv.of_mul_norm_sub_lt hK hmul
  have hKinv_norm : ‖K_op.inverse‖ ≤ 2 * K := by
    refine (hinv.norm_inverse_le_of_mul_norm_sub_lt hK hmul).trans ?_
    have hmul_le : K * ‖K_op - J‖ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hdiff hK0).trans hlt
    calc K / (1 - K * ‖K_op - J‖) ≤ K / (1 / 2) :=
          div_le_div_of_nonneg_left hK0 (by norm_num) (by linarith)
      _ = 2 * K := by ring
  have hKK : K_op.inverse.comp K_op = 1 := hKinv.inverse_comp_self
  have h1 : (1 : E →L[ℝ] E) + (-K_op.inverse).comp J = K_op.inverse.comp (K_op - J) := by
    rw [ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_sub, hKK]; abel
  have h1_norm : ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ ≤
      2 * K * (M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2) := by
    rw [h1]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hKinv_norm hdiff (norm_nonneg _) (by positivity)).trans_eq (by ring))
  have h2 : (2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • K_op.inverse).comp J =
      (2 : ℝ) • ((1 : E →L[ℝ] E) + (-K_op.inverse).comp J) := by
    rw [show (-2 : ℝ) • K_op.inverse = (2 : ℝ) • (-K_op.inverse) by rw [smul_neg]; norm_num,
      ContinuousLinearMap.smul_comp, smul_add]
  have h2_norm : ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • K_op.inverse).comp J‖ ≤
      4 * K * (M₂ * ‖x - α‖ + 2 * M₃ * (‖x - α‖ + ‖y - α‖) ^ 2) := by
    rw [h2, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left h1_norm (by norm_num)).trans_eq (by ring)
  exact ⟨hKinv, hKinv_norm, h1_norm, h2_norm⟩

private lemma exists_ball_twoStep_hasROrderAtLeast
    {E : Type*} [NormedAddCommGroup E]
    (step : E → E → E) {D : Set E} {α : E} {p : ℝ} (hp : 1 < p)
    {ι : Type*} [Fintype ι] [Nonempty ι] (exps : ι → ℕ × ℕ)
    (hsum_ge : ∀ i, 2 ≤ (exps i).1 + (exps i).2)
    (hchar : ∀ i, p ^ 2 ≤ (exps i).1 * p + (exps i).2)
    (hstep_bd : ∃ η₀ > 0, ∃ C > 0, Metric.ball α η₀ ⊆ D ∧
      ∀ x ∈ Metric.ball α η₀, ∀ y ∈ Metric.ball α η₀,
        ‖step x y - α‖ ≤ C * ∑ i : ι, ‖x - α‖ ^ (exps i).1 * ‖y - α‖ ^ (exps i).2) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, twoStepIterates step xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (twoStepIterates step xNegOne x₀) α p := by
  obtain ⟨η₀, hη₀, C, hC, hDsub, hbd⟩ := hstep_bd
  let N_ι : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N_ι := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨η, hη_pos, hη_eq⟩ : ∃ η > 0, η = 1 / (2 * (C * N_ι + 1)) := ⟨_, by positivity, rfl⟩
  let δ₀ : ℝ := min η₀ (η / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hη₀ (half_pos hη_pos)
  have hδ₀_η₀ : δ₀ ≤ η₀ := min_le_left _ _
  have hδ₀_η : δ₀ ≤ η / 2 := min_le_right _ _
  have hη_le1 : η ≤ 1 := by
    rw [hη_eq, div_le_one (by positivity)]; nlinarith
  have hCNη : C * N_ι * η ≤ 1 / 2 := by
    rw [hη_eq]
    calc C * N_ι * (1 / (2 * (C * N_ι + 1))) = (C * N_ι) / (2 * (C * N_ι + 1)) := by ring
      _ ≤ (C * N_ι + 1) / (2 * (C * N_ι + 1)) :=
          div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = 1 / 2 := by field_simp [(show 0 < C * N_ι + 1 by positivity).ne']
  refine ⟨δ₀, hδ₀_pos, (Metric.ball_subset_ball hδ₀_η₀).trans hDsub, fun xNegOne hx1 x₀ hx0 ↦ ?_⟩
  let seq : ℕ → E := twoStepIterates step xNegOne x₀
  have hstay : ∀ k, seq k ∈ Metric.ball α δ₀ := fun k ↦ by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · exact hx0
      · have hk : seq k ∈ Metric.ball α δ₀ := ih k (Nat.lt_succ_self k)
        have hprev : twoStepPrev step xNegOne x₀ k ∈ Metric.ball α δ₀ := by
          cases k with
          | zero => exact hx1
          | succ j => exact ih j (Nat.lt_trans (Nat.lt_succ_self j) (Nat.lt_succ_self _))
        have hkx : ‖seq k - α‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hk
        have hky : ‖twoStepPrev step xNegOne x₀ k - α‖ < δ₀ := by
          simpa [Metric.mem_ball, dist_eq_norm] using hprev
        have hmax_lt : max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ < δ₀ :=
          max_lt hkx hky
        have hmax_0 : 0 ≤ max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ :=
          le_trans (norm_nonneg _) (le_max_left _ _)
        have hmax_le_η : max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ ≤ η :=
          hmax_lt.le.trans (hδ₀_η.trans (half_le_self hη_pos.le))
        have hmax_le_1 : max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ ≤ 1 :=
          hmax_le_η.trans hη_le1
        have hterm : ∀ i : ι, ‖seq k - α‖ ^ (exps i).1 *
            ‖twoStepPrev step xNegOne x₀ k - α‖ ^ (exps i).2 ≤
            η * max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ := by
          intro i
          let M := max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖
          calc ‖seq k - α‖ ^ (exps i).1 * ‖twoStepPrev step xNegOne x₀ k - α‖ ^ (exps i).2
              ≤ M ^ (exps i).1 * M ^ (exps i).2 := mul_le_mul
                  (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _)
                  (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _)
                  (pow_nonneg (norm_nonneg _) _) (by positivity)
            _ = M ^ ((exps i).1 + (exps i).2) := (pow_add _ _ _).symm
            _ ≤ M ^ 2 := pow_le_pow_of_le_one hmax_0 hmax_le_1 (hsum_ge i)
            _ = M * M := sq M
            _ ≤ η * M := mul_le_mul_of_nonneg_right hmax_le_η hmax_0
        have hstep_le : ‖seq (k + 1) - α‖ ≤
            (1 / 2 : ℝ) * max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ := by
          rw [show seq (k + 1) = step (seq k) (twoStepPrev step xNegOne x₀ k) from
            twoStepIterates_succ step xNegOne x₀ k]
          calc ‖step (seq k) (twoStepPrev step xNegOne x₀ k) - α‖
              ≤ C * ∑ i : ι, ‖seq k - α‖ ^ (exps i).1 *
                  ‖twoStepPrev step xNegOne x₀ k - α‖ ^ (exps i).2 :=
                hbd _ (Metric.ball_subset_ball hδ₀_η₀ hk) _
                  (Metric.ball_subset_ball hδ₀_η₀ hprev)
            _ ≤ C * ∑ _i : ι, η * max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hC.le
            _ = (C * N_ι * η) * max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp [N_ι]; ring
            _ ≤ (1 / 2 : ℝ) * max ‖seq k - α‖ ‖twoStepPrev step xNegOne x₀ k - α‖ :=
                mul_le_mul_of_nonneg_right hCNη hmax_0
        rw [Metric.mem_ball, dist_eq_norm]
        exact hstep_le.trans_lt ((mul_le_of_le_one_left hmax_0 (by norm_num)).trans_lt hmax_lt)
  have hrec : ∀ k ≥ 1, ‖seq (k + 1) - α‖ ≤
      C * ∑ i : ι, ‖seq k - α‖ ^ (exps i).1 * ‖seq (k - 1) - α‖ ^ (exps i).2 := by
    intro k hk
    rw [show seq (k + 1) = step (seq k) (seq (k - 1)) from
      twoStepIterates_succ_of_one_le step xNegOne x₀ hk]
    exact hbd _ (Metric.ball_subset_ball hδ₀_η₀ (hstay k)) _
      (Metric.ball_subset_ball hδ₀_η₀ (hstay (k - 1)))
  have h0_lt : ‖seq 0 - α‖ ≤ η / 2 := by
    simpa [seq, Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp hx0).le.trans hδ₀_η
  have h1_lt : ‖seq 1 - α‖ ≤ η / 2 := by
    simpa [seq, Metric.mem_ball, dist_eq_norm] using (Metric.mem_ball.mp (hstay 1)).le.trans hδ₀_η
  rw [hη_eq] at h0_lt h1_lt
  exact ⟨hstay, hasROrderAtLeast_of_delayed_sum_recurrence hp hC exps hsum_ge hchar
    hrec h0_lt h1_lt⟩

/-! ### 2. Delayed-Sum Recurrence Bounds for `SWD_m`, `SWK_m`, `SWD_m^corr`, and `SWK_m^corr` -/

private lemma exists_ball_swdStep_monomial_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ η₀ > 0, ∃ C > 0, Metric.ball α η₀ ⊆ D ∧
      ∀ x ∈ Metric.ball α η₀, ∀ y ∈ Metric.ball α η₀,
        ‖swdStep F H m x y - α‖ ≤
          C * ∑ i : Fin 2,
            ‖x - α‖ ^ (![(2 * m, m), (3 * m, 0)] i).1 *
              ‖y - α‖ ^ (![(2 * m, m), (3 * m, 0)] i).2 := by
  obtain ⟨r, hr, M₂, hM₂_pos, _, _, _, hball_D, hF3_r, hM₂, _⟩ :=
    exists_ball_c3_bounds hD hα hF
  have hF2_r : ContDiffOn ℝ 2 F (Metric.ball α r) := hF3_r.of_le (by norm_num)
  let J := fderiv ℝ F α
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  let B : ℝ := 4 * K
  obtain ⟨ρ, hρ_pos, C₀, hC₀_pos, _, hstep⟩ :=
    exists_ball_swOpStep_secondOrder_le hD hα hF hroot hinv hH B (by positivity) hm
  obtain ⟨Q_D, hQD_pos, hQD_eq⟩ : ∃ Q_D > 0, Q_D = 2 * K * M₂ + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨η₀, hη₀_pos, hη₀_r, hη₀_ρ, hη₀_inv, hη₀_1, _⟩ := exists_pos_le5
    hr hρ_pos (by positivity : 0 < 1 / (2 * K * M₂)) zero_lt_one zero_lt_one
  refine ⟨η₀, hη₀_pos, C₀ * Q_D ^ m * 2 ^ m, by positivity,
    (Metric.ball_subset_ball hη₀_r).trans hball_D, fun x hx y hy ↦ ?_⟩
  let ex : ℝ := ‖x - α‖
  let ey : ℝ := ‖y - α‖
  have hx_lt : ex < η₀ := by simpa [ex, Metric.mem_ball, dist_eq_norm] using hx
  have hx1 : ex ≤ 1 := hx_lt.le.trans hη₀_1
  have hlt : K * ((M₂ / 2) * (ex + ey)) ≤ 1 / 2 := by
    have hy_lt : ey < η₀ := by simpa [ey, Metric.mem_ball, dist_eq_norm] using hy
    calc K * ((M₂ / 2) * (ex + ey)) ≤ K * ((M₂ / 2) * (η₀ + η₀)) := by gcongr
      _ = (K * M₂) * η₀ := by ring
      _ ≤ (K * M₂) * (1 / (2 * K * M₂)) := mul_le_mul_of_nonneg_left hη₀_inv (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', hM₂_pos.ne']
  obtain ⟨_, hDinv, h1_norm, _⟩ :=
    genocchi_param_bounds hF2_r hM₂ hinv ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm)
      (Metric.ball_subset_ball hη₀_r hx) (Metric.ball_subset_ball hη₀_r hy) hlt
  let D_op := genocchiDivDiff F x y
  have hβ_le : ‖-D_op.inverse‖ ≤ B := by
    rw [norm_neg]; exact hDinv.trans (by dsimp [B]; linarith)
  have hδ_le : ‖(2 : ℝ) • D_op.inverse‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hDinv (by norm_num)).trans_eq (by dsimp [B]; ring)
  have hst := hstep x (Metric.ball_subset_ball hη₀_ρ hx) (-D_op.inverse) ((2 : ℝ) • D_op.inverse)
    hβ_le hδ_le
  have hE1_bound : ‖(1 : E →L[ℝ] E) + (-D_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3 ≤
      Q_D * (ex ^ 2 * ey + ex ^ 3) := by
    have hx_le : ex ^ 3 ≤ ex ^ 2 := pow_three_le_sq_mem hx1
    calc ‖(1 : E →L[ℝ] E) + (-D_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
        ≤ (K * M₂ * (ex + ey)) * ex ^ 2 + ex ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right h1_norm (sq_nonneg ex)) le_rfl
      _ = (K * M₂) * (ex ^ 3 + ex ^ 2 * ey) + 1 * ex ^ 3 := by ring
      _ ≤ (K * M₂) * (ex ^ 2 * ey + ex ^ 3) + 1 * ex ^ 3 := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
      _ ≤ (2 * K * M₂) * (ex ^ 2 * ey + ex ^ 3) + 1 * (ex ^ 2 * ey + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ K * M₂ by positivity])
            (by positivity))
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) zero_le_one)
      _ = Q_D * (ex ^ 2 * ey + ex ^ 3) := by rw [hQD_eq]; ring
  have hpow : (ex ^ 2 * ey + ex ^ 3) ^ m ≤ 2 ^ m * (ex ^ (2 * m) * ey ^ m + ex ^ (3 * m)) :=
    (add_pow_le_two_pow_sum_pow (by positivity) (by positivity) m).trans_eq (by
      rw [mul_pow, ← pow_mul, ← pow_mul])
  rw [swdStep_def]
  calc ‖swOpStep F H m (-D_op.inverse) ((2 : ℝ) • D_op.inverse) x - α‖
      ≤ C₀ * (‖(1 : E →L[ℝ] E) + (-D_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3) ^ m := hst
    _ ≤ C₀ * (Q_D * (ex ^ 2 * ey + ex ^ 3)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE1_bound m) hC₀_pos.le
    _ = C₀ * Q_D ^ m * (ex ^ 2 * ey + ex ^ 3) ^ m := by rw [mul_pow]; ring
    _ ≤ C₀ * Q_D ^ m * (2 ^ m * (ex ^ (2 * m) * ey ^ m + ex ^ (3 * m))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C₀ * Q_D ^ m * 2 ^ m * ∑ i : Fin 2,
          ex ^ (![(2 * m, m), (3 * m, 0)] i).1 * ey ^ (![(2 * m, m), (3 * m, 0)] i).2 := by
        simp [Fin.sum_univ_two]; ring

private lemma exists_ball_swkStep_monomial_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ η₀ > 0, ∃ C > 0, Metric.ball α η₀ ⊆ D ∧
      ∀ x ∈ Metric.ball α η₀, ∀ y ∈ Metric.ball α η₀,
        ‖swkStep F H m x y - α‖ ≤
          C * ∑ i : Fin 2,
            ‖x - α‖ ^ (![(2 * m, 2 * m), (3 * m, 0)] i).1 *
              ‖y - α‖ ^ (![(2 * m, 2 * m), (3 * m, 0)] i).2 := by
  obtain ⟨r, hr, M₂, hM₂_pos, M₃, hM₃_pos, _, hball_D, hF3_r, hM₂, hM₃⟩ :=
    exists_ball_c3_bounds hD hα hF
  let J := fderiv ℝ F α
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  let B : ℝ := 4 * K
  obtain ⟨ρ, hρ_pos, C₀, hC₀_pos, _, hstep⟩ :=
    exists_ball_swOpStep_secondOrder_le hD hα hF hroot hinv hH B (by positivity) hm
  obtain ⟨Q_K, hQK_pos, hQK_eq⟩ : ∃ Q_K > 0, Q_K = 2 * K * (M₂ + 8 * M₃) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨η₀, hη₀_pos, hη₀_r3, hη₀_ρ, hη₀_inv, hη₀_1, _⟩ := exists_pos_le5
    (div_pos hr (by norm_num : (0 : ℝ) < 3)) hρ_pos
    (by positivity : 0 < 1 / (2 * K * (M₂ + 8 * M₃))) zero_lt_one zero_lt_one
  have hη₀_r : η₀ ≤ r := hη₀_r3.trans (div_le_self hr.le (by norm_num))
  refine ⟨η₀, hη₀_pos, C₀ * Q_K ^ m * 2 ^ m, by positivity,
    (Metric.ball_subset_ball hη₀_r).trans hball_D, fun x hx y hy ↦ ?_⟩
  let ex : ℝ := ‖x - α‖
  let ey : ℝ := ‖y - α‖
  have hx_lt : ex < η₀ := by simpa [ex, Metric.mem_ball, dist_eq_norm] using hx
  have hy_lt : ey < η₀ := by simpa [ey, Metric.mem_ball, dist_eq_norm] using hy
  have hx1 : ex ≤ 1 := hx_lt.le.trans hη₀_1
  have hlt : K * (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2) ≤ 1 / 2 := by
    have hsum_sq : (ex + ey) ^ 2 ≤ 4 * η₀ := by
      have h1 : ex + ey ≤ 2 * η₀ := by linarith
      have h2 : ex + ey ≤ 2 := by linarith
      calc (ex + ey) ^ 2 = (ex + ey) * (ex + ey) := sq _
        _ ≤ 2 * (2 * η₀) := mul_le_mul h2 h1 (by positivity) zero_le_two
        _ = 4 * η₀ := by ring
    calc K * (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2)
        ≤ K * (M₂ * η₀ + 2 * M₃ * (4 * η₀)) := by gcongr
      _ = K * (M₂ + 8 * M₃) * η₀ := by ring
      _ ≤ K * (M₂ + 8 * M₃) * (1 / (2 * K * (M₂ + 8 * M₃))) :=
          mul_le_mul_of_nonneg_left hη₀_inv (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', (show 0 < M₂ + 8 * M₃ by positivity).ne']
  obtain ⟨_, hKinv, h1_norm, _⟩ :=
    kurchatov_param_bounds hF3_r hM₂ hM₃ hinv
      ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm)
      hr (hx_lt.trans_le hη₀_r3) (hy_lt.trans_le hη₀_r3) hlt
  let K_op := kurchatovDivDiff F x y
  have hβ_le : ‖-K_op.inverse‖ ≤ B := by
    rw [norm_neg]; exact hKinv.trans (by dsimp [B]; linarith)
  have hδ_le : ‖(2 : ℝ) • K_op.inverse‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hKinv (by norm_num)).trans_eq (by dsimp [B]; ring)
  have hst := hstep x (Metric.ball_subset_ball hη₀_ρ hx) (-K_op.inverse) ((2 : ℝ) • K_op.inverse)
    hβ_le hδ_le
  have hprod_le : (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2) * ex ^ 2 ≤
      (M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
    have hxy_sq : (ex + ey) ^ 2 * ex ^ 2 ≤ 4 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
      have h1 : (ex + ey) ^ 2 ≤ 2 * (ex ^ 2 + ey ^ 2) := by nlinarith [sq_nonneg (ex - ey)]
      have hex4_le : ex ^ 4 ≤ ex ^ 3 := pow_four_le_three_mem (norm_nonneg _) hx1
      calc (ex + ey) ^ 2 * ex ^ 2 ≤ 2 * (ex ^ 2 + ey ^ 2) * ex ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg ex)
        _ = 2 * ex ^ 4 + 2 * (ex ^ 2 * ey ^ 2) := by ring
        _ ≤ 2 * ex ^ 3 + 2 * (ex ^ 2 * ey ^ 2) := by linarith
        _ ≤ 4 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
            have h0 : 0 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := by positivity
            linarith
    have hx3_le : ex * ex ^ 2 = ex ^ 3 := by ring
    have hx3_sum : ex ^ 3 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    calc (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2) * ex ^ 2
        = M₂ * (ex * ex ^ 2) + 2 * M₃ * ((ex + ey) ^ 2 * ex ^ 2) := by ring
      _ ≤ M₂ * (ex ^ 2 * ey ^ 2 + ex ^ 3) + 2 * M₃ * (4 * (ex ^ 2 * ey ^ 2 + ex ^ 3)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hx3_le ▸ hx3_sum) hM₂_pos.le)
            (mul_le_mul_of_nonneg_left hxy_sq (by positivity))
      _ = (M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by ring
  have hE1_bound : ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3 ≤
      Q_K * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
    have hsum_le : ex ^ 3 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    calc ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
        ≤ 2 * K * ((M₂ * ex + 2 * M₃ * (ex + ey) ^ 2) * ex ^ 2) + ex ^ 3 :=
          add_le_add ((mul_le_mul_of_nonneg_right h1_norm (sq_nonneg ex)).trans_eq (by ring)) le_rfl
      _ ≤ 2 * K * ((M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3)) + 1 * (ex ^ 2 * ey ^ 2 + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hprod_le (by positivity))
            (by simpa [one_mul] using hsum_le)
      _ = Q_K * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by rw [hQK_eq]; ring
  have hpow : (ex ^ 2 * ey ^ 2 + ex ^ 3) ^ m ≤
      2 ^ m * (ex ^ (2 * m) * ey ^ (2 * m) + ex ^ (3 * m)) :=
    (add_pow_le_two_pow_sum_pow (by positivity) (by positivity) m).trans_eq (by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul])
  rw [swkStep_def]
  calc ‖swOpStep F H m (-K_op.inverse) ((2 : ℝ) • K_op.inverse) x - α‖
      ≤ C₀ * (‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3) ^ m := hst
    _ ≤ C₀ * (Q_K * (ex ^ 2 * ey ^ 2 + ex ^ 3)) ^ m :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hE1_bound m) hC₀_pos.le
    _ = C₀ * Q_K ^ m * (ex ^ 2 * ey ^ 2 + ex ^ 3) ^ m := by rw [mul_pow]; ring
    _ ≤ C₀ * Q_K ^ m * (2 ^ m * (ex ^ (2 * m) * ey ^ (2 * m) + ex ^ (3 * m))) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = C₀ * Q_K ^ m * 2 ^ m * ∑ i : Fin 2,
          ex ^ (![(2 * m, 2 * m), (3 * m, 0)] i).1 *
            ey ^ (![(2 * m, 2 * m), (3 * m, 0)] i).2 := by
        simp [Fin.sum_univ_two]; ring

private lemma exists_ball_swdCorrStep_monomial_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ η₀ > 0, ∃ C > 0, Metric.ball α η₀ ⊆ D ∧
      ∀ x ∈ Metric.ball α η₀, ∀ y ∈ Metric.ball α η₀,
        ‖swdCorrStep F H m x y - α‖ ≤
          C * ∑ i : Fin 4,
            ‖x - α‖ ^ (![(2 * m, 2 * m - 2), (2 * m + 2, 2 * (m - 2)),
              (3 * m - 2, 2), (3 * m, 0)] i).1 *
              ‖y - α‖ ^ (![(2 * m, 2 * m - 2), (2 * m + 2, 2 * (m - 2)),
                (3 * m - 2, 2), (3 * m, 0)] i).2 := by
  obtain ⟨r, hr, M₂, hM₂_pos, _, _, _, hball_D, hF3_r, hM₂, _⟩ :=
    exists_ball_c3_bounds hD hα hF
  have hF2_r : ContDiffOn ℝ 2 F (Metric.ball α r) := hF3_r.of_le (by norm_num)
  let J := fderiv ℝ F α
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  let B : ℝ := 4 * K
  obtain ⟨ρ, hρ_pos, C₀, hC₀_pos, _, hstep⟩ :=
    exists_ball_swOpStep_secondOrder_corr_le hD hα hF hroot hinv hH B (by positivity) hm
  obtain ⟨Q_1, hQ1_pos, hQ1_eq⟩ : ∃ Q_1 > 0, Q_1 = 2 * K * M₂ + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨Q_2, hQ2_pos, hQ2_eq⟩ : ∃ Q_2 > 0, Q_2 = 4 * (K * M₂) ^ 2 + 1 := ⟨_, by positivity, rfl⟩
  obtain ⟨η₀, hη₀_pos, hη₀_r, hη₀_ρ, hη₀_inv, hη₀_1, _⟩ := exists_pos_le5
    hr hρ_pos (by positivity : 0 < 1 / (2 * K * M₂)) zero_lt_one zero_lt_one
  let C_tot : ℝ := C₀ * (4 * Q_1 ^ 2) * (2 ^ (m - 2) * Q_2 ^ (m - 2))
  refine ⟨η₀, hη₀_pos, C_tot, by positivity,
    (Metric.ball_subset_ball hη₀_r).trans hball_D, fun x hx y hy ↦ ?_⟩
  let ex : ℝ := ‖x - α‖
  let ey : ℝ := ‖y - α‖
  have hx_lt : ex < η₀ := by simpa [ex, Metric.mem_ball, dist_eq_norm] using hx
  have hx1 : ex ≤ 1 := hx_lt.le.trans hη₀_1
  have hlt : K * ((M₂ / 2) * (ex + ey)) ≤ 1 / 2 := by
    have hy_lt : ey < η₀ := by simpa [ey, Metric.mem_ball, dist_eq_norm] using hy
    calc K * ((M₂ / 2) * (ex + ey)) ≤ K * ((M₂ / 2) * (η₀ + η₀)) := by gcongr
      _ = (K * M₂) * η₀ := by ring
      _ ≤ (K * M₂) * (1 / (2 * K * M₂)) := mul_le_mul_of_nonneg_left hη₀_inv (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', hM₂_pos.ne']
  obtain ⟨_, hDinv, h1_norm, h2_norm⟩ :=
    genocchi_param_bounds hF2_r hM₂ hinv ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm)
      (Metric.ball_subset_ball hη₀_r hx) (Metric.ball_subset_ball hη₀_r hy) hlt
  let D_op := genocchiDivDiff F x y
  have hβ_le : ‖-D_op.inverse‖ ≤ B := by
    rw [norm_neg]; exact hDinv.trans (by dsimp [B]; linarith)
  have hδ_le : ‖(-2 : ℝ) • D_op.inverse‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonpos (by norm_num)]
    calc -(-2 : ℝ) * ‖D_op.inverse‖ ≤ 2 * (2 * K) := by
          have : ‖D_op.inverse‖ ≤ 2 * K := hDinv
          linarith
      _ = B := by dsimp [B]; ring
  have hst := hstep x (Metric.ball_subset_ball hη₀_ρ hx) (-D_op.inverse) ((-2 : ℝ) • D_op.inverse)
    hβ_le hδ_le
  let E₁ : ℝ := ‖(1 : E →L[ℝ] E) + (-D_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
  let E₂ : ℝ := ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • D_op.inverse).comp J‖ *
    ‖(1 : E →L[ℝ] E) + (-D_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
  have hx_32 : ex ^ 3 ≤ ex ^ 2 := pow_three_le_sq_mem hx1
  have hE1_bound : E₁ ≤ Q_1 * (ex ^ 2 * ey + ex ^ 3) := by
    calc E₁ ≤ (K * M₂ * (ex + ey)) * ex ^ 2 + ex ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right h1_norm (sq_nonneg ex)) le_rfl
      _ = (K * M₂) * (ex ^ 3 + ex ^ 2 * ey) + 1 * ex ^ 3 := by ring
      _ ≤ (K * M₂) * (ex ^ 2 * ey + ex ^ 3) + 1 * ex ^ 3 := by
          refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
      _ ≤ (2 * K * M₂) * (ex ^ 2 * ey + ex ^ 3) + 1 * (ex ^ 2 * ey + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_right (by linarith [show 0 ≤ K * M₂ by positivity])
            (by positivity))
            (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) zero_le_one)
      _ = Q_1 * (ex ^ 2 * ey + ex ^ 3) := by rw [hQ1_eq]; ring
  have hE1_sq : E₁ ^ 2 ≤ 4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 2 + ex ^ 6) := by
    have hpow2 : (ex ^ 2 * ey + ex ^ 3) ^ 2 ≤ 4 * (ex ^ 4 * ey ^ 2 + ex ^ 6) :=
      (add_pow_le_two_pow_sum_pow (u := ex ^ 2 * ey) (v := ex ^ 3) (by positivity)
        (by positivity) 2).trans_eq (by ring)
    calc E₁ ^ 2 ≤ (Q_1 * (ex ^ 2 * ey + ex ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hE1_bound 2
      _ = Q_1 ^ 2 * (ex ^ 2 * ey + ex ^ 3) ^ 2 := by ring
      _ ≤ Q_1 ^ 2 * (4 * (ex ^ 4 * ey ^ 2 + ex ^ 6)) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 2 + ex ^ 6) := by ring
  have hE2_bound : E₂ ≤ Q_2 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
    have hsum_sq : (ex + ey) ^ 2 ≤ 2 * (ex ^ 2 + ey ^ 2) := by nlinarith [sq_nonneg (ex - ey)]
    have hx43 : ex ^ 4 ≤ ex ^ 3 := pow_four_le_three_mem (norm_nonneg _) hx1
    have hex_le_sum : ex ^ 3 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    calc E₂ ≤ (2 * (K * M₂ * (ex + ey))) * (K * M₂ * (ex + ey)) * ex ^ 2 + ex ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul h2_norm h1_norm (norm_nonneg _) (by positivity)) (sq_nonneg ex)) le_rfl
      _ = 2 * (K * M₂) ^ 2 * ((ex + ey) ^ 2 * ex ^ 2) + ex ^ 3 := by ring
      _ ≤ 2 * (K * M₂) ^ 2 * (2 * (ex ^ 2 + ey ^ 2) * ex ^ 2) + ex ^ 3 := by gcongr
      _ = 4 * (K * M₂) ^ 2 * (ex ^ 4 + ex ^ 2 * ey ^ 2) + ex ^ 3 := by ring
      _ ≤ 4 * (K * M₂) ^ 2 * (ex ^ 3 + ex ^ 2 * ey ^ 2) + 1 * (ex ^ 2 * ey ^ 2 + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
            (by simpa [one_mul] using hex_le_sum)
      _ = Q_2 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by rw [hQ2_eq]; ring
  have hE2_pow : E₂ ^ (m - 2) ≤ 2 ^ (m - 2) * Q_2 ^ (m - 2) *
      (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2))) := by
    have hpowm := (add_pow_le_two_pow_sum_pow (u := ex ^ 2 * ey ^ 2) (v := ex ^ 3)
      (by positivity) (by positivity) (m - 2)).trans_eq (by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul])
    calc E₂ ^ (m - 2) ≤ (Q_2 * (ex ^ 2 * ey ^ 2 + ex ^ 3)) ^ (m - 2) :=
          pow_le_pow_left₀ (by positivity) hE2_bound (m - 2)
      _ = Q_2 ^ (m - 2) * (ex ^ 2 * ey ^ 2 + ex ^ 3) ^ (m - 2) := mul_pow _ _ _
      _ ≤ Q_2 ^ (m - 2) * (2 ^ (m - 2) * (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) +
            ex ^ (3 * (m - 2)))) := mul_le_mul_of_nonneg_left hpowm (by positivity)
      _ = 2 ^ (m - 2) * Q_2 ^ (m - 2) *
            (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2))) := by ring
  have hexp_split :
      (ex ^ 4 * ey ^ 2 + ex ^ 6) *
        (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2))) =
        ∑ i : Fin 4,
          ex ^ (![(2 * m, 2 * m - 2), (2 * m + 2, 2 * (m - 2)),
            (3 * m - 2, 2), (3 * m, 0)] i).1 *
            ey ^ (![(2 * m, 2 * m - 2), (2 * m + 2, 2 * (m - 2)),
              (3 * m - 2, 2), (3 * m, 0)] i).2 := by
    have h1 : 4 + 2 * (m - 2) = 2 * m := by omega
    have h2 : 2 + 2 * (m - 2) = 2 * m - 2 := by omega
    have h3 : 6 + 2 * (m - 2) = 2 * m + 2 := by omega
    have h4 : 4 + 3 * (m - 2) = 3 * m - 2 := by omega
    have h6 : 6 + 3 * (m - 2) = 3 * m := by omega
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, mul_one]
    calc (ex ^ 4 * ey ^ 2 + ex ^ 6) *
          (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2)))
        = (ex ^ (4 + 2 * (m - 2)) * ey ^ (2 + 2 * (m - 2))) +
          (ex ^ (6 + 2 * (m - 2)) * ey ^ (2 * (m - 2))) +
          (ex ^ (4 + 3 * (m - 2)) * ey ^ 2) + ex ^ (6 + 3 * (m - 2)) := by
            simp only [pow_add]; ring
      _ = ex ^ (2 * m) * ey ^ (2 * m - 2) + ex ^ (2 * m + 2) * ey ^ (2 * (m - 2)) +
          ex ^ (3 * m - 2) * ey ^ 2 + ex ^ (3 * m) := by rw [h1, h2, h3, h4, h6]
  rw [swdCorrStep_def]
  calc ‖swOpStep F H m (-D_op.inverse) ((-2 : ℝ) • D_op.inverse) x - α‖
      ≤ C₀ * E₁ ^ 2 * E₂ ^ (m - 2) := hst
    _ ≤ C₀ * (4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 2 + ex ^ 6)) *
          (2 ^ (m - 2) * Q_2 ^ (m - 2) *
            (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE1_sq hC₀_pos.le) hE2_pow (by positivity)
          (by positivity)
    _ = C_tot * ((ex ^ 4 * ey ^ 2 + ex ^ 6) *
          (ex ^ (2 * (m - 2)) * ey ^ (2 * (m - 2)) + ex ^ (3 * (m - 2)))) := by
        dsimp [C_tot]; ring
    _ = C_tot * _ := by rw [hexp_split]

private lemma exists_ball_swkCorrStep_monomial_sum
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ η₀ > 0, ∃ C > 0, Metric.ball α η₀ ⊆ D ∧
      ∀ x ∈ Metric.ball α η₀, ∀ y ∈ Metric.ball α η₀,
        ‖swkCorrStep F H m x y - α‖ ≤
          C * ∑ i : Fin 4,
            ‖x - α‖ ^ (![(2 * m, 4 * m - 4), (2 * m + 2, 4 * (m - 2)),
              (3 * m - 2, 4), (3 * m, 0)] i).1 *
              ‖y - α‖ ^ (![(2 * m, 4 * m - 4), (2 * m + 2, 4 * (m - 2)),
                (3 * m - 2, 4), (3 * m, 0)] i).2 := by
  obtain ⟨r, hr, M₂, hM₂_pos, M₃, hM₃_pos, _, hball_D, hF3_r, hM₂, hM₃⟩ :=
    exists_ball_c3_bounds hD hα hF
  let J := fderiv ℝ F α
  obtain ⟨K, hK_pos, hK_eq⟩ : ∃ K > 0, K = ‖J.inverse‖ + 1 := ⟨_, by positivity, rfl⟩
  let B : ℝ := 4 * K
  obtain ⟨ρ, hρ_pos, C₀, hC₀_pos, _, hstep⟩ :=
    exists_ball_swOpStep_secondOrder_corr_le hD hα hF hroot hinv hH B (by positivity) hm
  obtain ⟨Q_1, hQ1_pos, hQ1_eq⟩ : ∃ Q_1 > 0, Q_1 = 2 * K * (M₂ + 8 * M₃) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨Q_2, hQ2_pos, hQ2_eq⟩ : ∃ Q_2 > 0, Q_2 = 16 * K ^ 2 * (2 * M₂ ^ 2 + 128 * M₃ ^ 2) + 1 :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨η₀, hη₀_pos, hη₀_r3, hη₀_ρ, hη₀_inv, hη₀_1, _⟩ := exists_pos_le5
    (div_pos hr (by norm_num : (0 : ℝ) < 3)) hρ_pos
    (by positivity : 0 < 1 / (2 * K * (M₂ + 8 * M₃))) zero_lt_one zero_lt_one
  have hη₀_r : η₀ ≤ r := hη₀_r3.trans (div_le_self hr.le (by norm_num))
  let C_tot : ℝ := C₀ * (4 * Q_1 ^ 2) * (2 ^ (m - 2) * Q_2 ^ (m - 2))
  refine ⟨η₀, hη₀_pos, C_tot, by positivity,
    (Metric.ball_subset_ball hη₀_r).trans hball_D, fun x hx y hy ↦ ?_⟩
  let ex : ℝ := ‖x - α‖
  let ey : ℝ := ‖y - α‖
  have hx_lt : ex < η₀ := by simpa [ex, Metric.mem_ball, dist_eq_norm] using hx
  have hy_lt : ey < η₀ := by simpa [ey, Metric.mem_ball, dist_eq_norm] using hy
  have hx1 : ex ≤ 1 := hx_lt.le.trans hη₀_1
  have hy1 : ey ≤ 1 := hy_lt.le.trans hη₀_1
  have hlt : K * (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2) ≤ 1 / 2 := by
    have hsum_sq : (ex + ey) ^ 2 ≤ 4 * η₀ := by
      have h1 : ex + ey ≤ 2 * η₀ := by linarith
      have h2 : ex + ey ≤ 2 := by linarith
      calc (ex + ey) ^ 2 = (ex + ey) * (ex + ey) := sq _
        _ ≤ 2 * (2 * η₀) := mul_le_mul h2 h1 (by positivity) zero_le_two
        _ = 4 * η₀ := by ring
    calc K * (M₂ * ex + 2 * M₃ * (ex + ey) ^ 2)
        ≤ K * (M₂ * η₀ + 2 * M₃ * (4 * η₀)) := by gcongr
      _ = K * (M₂ + 8 * M₃) * η₀ := by ring
      _ ≤ K * (M₂ + 8 * M₃) * (1 / (2 * K * (M₂ + 8 * M₃))) :=
          mul_le_mul_of_nonneg_left hη₀_inv (by positivity)
      _ = 1 / 2 := by field_simp [hK_pos.ne', (show 0 < M₂ + 8 * M₃ by positivity).ne']
  obtain ⟨_, hKinv, h1_norm, h2_norm⟩ :=
    kurchatov_param_bounds hF3_r hM₂ hM₃ hinv
      ((le_add_of_nonneg_right zero_le_one).trans_eq hK_eq.symm)
      hr (hx_lt.trans_le hη₀_r3) (hy_lt.trans_le hη₀_r3) hlt
  let K_op := kurchatovDivDiff F x y
  have hβ_le : ‖-K_op.inverse‖ ≤ B := by
    rw [norm_neg]; exact hKinv.trans (by dsimp [B]; linarith)
  have hδ_le : ‖(-2 : ℝ) • K_op.inverse‖ ≤ B := by
    rw [norm_smul, Real.norm_of_nonpos (by norm_num)]
    calc -(-2 : ℝ) * ‖K_op.inverse‖ ≤ 2 * (2 * K) := by
          have : ‖K_op.inverse‖ ≤ 2 * K := hKinv
          linarith
      _ = B := by dsimp [B]; ring
  have hst := hstep x (Metric.ball_subset_ball hη₀_ρ hx) (-K_op.inverse) ((-2 : ℝ) • K_op.inverse)
    hβ_le hδ_le
  let errK : ℝ := M₂ * ex + 2 * M₃ * (ex + ey) ^ 2
  let E₁ : ℝ := ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
  let E₂ : ℝ := ‖(2 : ℝ) • (1 : E →L[ℝ] E) + ((-2 : ℝ) • K_op.inverse).comp J‖ *
    ‖(1 : E →L[ℝ] E) + (-K_op.inverse).comp J‖ * ex ^ 2 + ex ^ 3
  have hex4_le : ex ^ 4 ≤ ex ^ 3 := pow_four_le_three_mem (norm_nonneg _) hx1
  have hE1_prod : errK * ex ^ 2 ≤ (M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
    have hxy_sq : (ex + ey) ^ 2 * ex ^ 2 ≤ 4 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
      have h1 : (ex + ey) ^ 2 ≤ 2 * (ex ^ 2 + ey ^ 2) := by nlinarith [sq_nonneg (ex - ey)]
      calc (ex + ey) ^ 2 * ex ^ 2 ≤ 2 * (ex ^ 2 + ey ^ 2) * ex ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (sq_nonneg ex)
        _ = 2 * ex ^ 4 + 2 * (ex ^ 2 * ey ^ 2) := by ring
        _ ≤ 2 * ex ^ 3 + 2 * (ex ^ 2 * ey ^ 2) := by linarith
        _ ≤ 4 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
            have h0 : 0 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := by positivity
            linarith
    have hx3_sum : ex ^ 3 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    calc errK * ex ^ 2 = M₂ * (ex * ex ^ 2) + 2 * M₃ * ((ex + ey) ^ 2 * ex ^ 2) := by
          dsimp [errK]; ring
      _ ≤ M₂ * (ex ^ 2 * ey ^ 2 + ex ^ 3) + 2 * M₃ * (4 * (ex ^ 2 * ey ^ 2 + ex ^ 3)) :=
          add_le_add (mul_le_mul_of_nonneg_left (by simpa [pow_succ, mul_comm] using hx3_sum)
            hM₂_pos.le) (mul_le_mul_of_nonneg_left hxy_sq (by positivity))
      _ = (M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by ring
  have hE1_bound : E₁ ≤ Q_1 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by
    have hsum_le : ex ^ 3 ≤ ex ^ 2 * ey ^ 2 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    calc E₁ ≤ 2 * K * (errK * ex ^ 2) + ex ^ 3 :=
          add_le_add ((mul_le_mul_of_nonneg_right h1_norm (sq_nonneg ex)).trans_eq (by ring)) le_rfl
      _ ≤ 2 * K * ((M₂ + 8 * M₃) * (ex ^ 2 * ey ^ 2 + ex ^ 3)) + 1 * (ex ^ 2 * ey ^ 2 + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hE1_prod (by positivity))
            (by simpa [one_mul] using hsum_le)
      _ = Q_1 * (ex ^ 2 * ey ^ 2 + ex ^ 3) := by rw [hQ1_eq]; ring
  have hE1_sq : E₁ ^ 2 ≤ 4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 4 + ex ^ 6) := by
    have hpow2 : (ex ^ 2 * ey ^ 2 + ex ^ 3) ^ 2 ≤ 4 * (ex ^ 4 * ey ^ 4 + ex ^ 6) :=
      (add_pow_le_two_pow_sum_pow (u := ex ^ 2 * ey ^ 2) (v := ex ^ 3) (by positivity)
        (by positivity) 2).trans_eq (by ring)
    calc E₁ ^ 2 ≤ (Q_1 * (ex ^ 2 * ey ^ 2 + ex ^ 3)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hE1_bound 2
      _ = Q_1 ^ 2 * (ex ^ 2 * ey ^ 2 + ex ^ 3) ^ 2 := by ring
      _ ≤ Q_1 ^ 2 * (4 * (ex ^ 4 * ey ^ 4 + ex ^ 6)) :=
          mul_le_mul_of_nonneg_left hpow2 (by positivity)
      _ = 4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 4 + ex ^ 6) := by ring
  have hE2_prod : errK ^ 2 * ex ^ 2 ≤
      (2 * M₂ ^ 2 + 128 * M₃ ^ 2) * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by
    have hcs : errK ^ 2 ≤ 2 * (M₂ ^ 2 * ex ^ 2 + 4 * M₃ ^ 2 * (ex + ey) ^ 4) := by
      have hsq : 0 ≤ (M₂ * ex - 2 * M₃ * (ex + ey) ^ 2) ^ 2 := sq_nonneg _
      have hid : 2 * (M₂ ^ 2 * ex ^ 2 + 4 * M₃ ^ 2 * (ex + ey) ^ 4) - errK ^ 2 =
          (M₂ * ex - 2 * M₃ * (ex + ey) ^ 2) ^ 2 := by dsimp [errK]; ring
      linarith only [hsq, hid]
    have hxy_pow4 : (ex + ey) ^ 4 * ex ^ 2 ≤ 16 * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by
      have h4 := (add_pow_le_two_pow_sum_pow (norm_nonneg (x - α)) (norm_nonneg (y - α)) 4)
      have hex6 : ex ^ 6 ≤ ex ^ 3 := by
        calc ex ^ 6 = ex ^ 3 * ex ^ 3 := by ring
          _ ≤ 1 * ex ^ 3 := mul_le_mul_of_nonneg_right
              (pow_le_one₀ (norm_nonneg _) hx1) (by positivity)
          _ = ex ^ 3 := one_mul _
      calc (ex + ey) ^ 4 * ex ^ 2 ≤ (2 ^ 4 * (ex ^ 4 + ey ^ 4)) * ex ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg ex)
        _ = 16 * ex ^ 6 + 16 * (ex ^ 2 * ey ^ 4) := by ring
        _ ≤ 16 * ex ^ 3 + 16 * (ex ^ 2 * ey ^ 4) := by linarith only [hex6]
        _ = 16 * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by ring
    have hx4_sum : ex ^ 4 ≤ ex ^ 2 * ey ^ 4 + ex ^ 3 :=
      hex4_le.trans (le_add_of_nonneg_left (by positivity))
    calc errK ^ 2 * ex ^ 2
        ≤ 2 * (M₂ ^ 2 * ex ^ 2 + 4 * M₃ ^ 2 * (ex + ey) ^ 4) * ex ^ 2 :=
          mul_le_mul_of_nonneg_right hcs (sq_nonneg ex)
      _ = 2 * M₂ ^ 2 * ex ^ 4 + 8 * M₃ ^ 2 * ((ex + ey) ^ 4 * ex ^ 2) := by ring
      _ ≤ 2 * M₂ ^ 2 * (ex ^ 2 * ey ^ 4 + ex ^ 3) +
            8 * M₃ ^ 2 * (16 * (ex ^ 2 * ey ^ 4 + ex ^ 3)) :=
          add_le_add (mul_le_mul_of_nonneg_left hx4_sum (by positivity))
            (mul_le_mul_of_nonneg_left hxy_pow4 (by positivity))
      _ = (2 * M₂ ^ 2 + 128 * M₃ ^ 2) * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by ring
  have hE2_bound : E₂ ≤ Q_2 * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by
    have hex_le_sum : ex ^ 3 ≤ ex ^ 2 * ey ^ 4 + ex ^ 3 := le_add_of_nonneg_left (by positivity)
    have hmul : 8 * K ^ 2 * (errK ^ 2 * ex ^ 2) ≤ 16 * K ^ 2 * (errK ^ 2 * ex ^ 2) := by
      have h0 : 0 ≤ K ^ 2 * (errK ^ 2 * ex ^ 2) := by positivity
      linarith only [h0]
    have hprod_err : (4 * K * errK) * (2 * K * errK) * ex ^ 2 ≤
        8 * K ^ 2 * (errK ^ 2 * ex ^ 2) := by
      have hid : (4 * K * errK) * (2 * K * errK) * ex ^ 2 =
          8 * K ^ 2 * (errK ^ 2 * ex ^ 2) := by ring
      exact hid.le
    calc E₂ ≤ (4 * K * errK) * (2 * K * errK) * ex ^ 2 + ex ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_right
            (mul_le_mul h2_norm h1_norm (norm_nonneg _) (by positivity)) (sq_nonneg ex)) le_rfl
      _ ≤ 8 * K ^ 2 * (errK ^ 2 * ex ^ 2) + ex ^ 3 := add_le_add hprod_err le_rfl
      _ ≤ 16 * K ^ 2 * (errK ^ 2 * ex ^ 2) + ex ^ 3 := add_le_add hmul le_rfl
      _ ≤ 16 * K ^ 2 * ((2 * M₂ ^ 2 + 128 * M₃ ^ 2) * (ex ^ 2 * ey ^ 4 + ex ^ 3)) +
            1 * (ex ^ 2 * ey ^ 4 + ex ^ 3) :=
          add_le_add (mul_le_mul_of_nonneg_left hE2_prod (by positivity))
            (by simpa [one_mul] using hex_le_sum)
      _ = Q_2 * (ex ^ 2 * ey ^ 4 + ex ^ 3) := by rw [hQ2_eq]; ring
  have hE2_pow : E₂ ^ (m - 2) ≤ 2 ^ (m - 2) * Q_2 ^ (m - 2) *
      (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2))) := by
    have hpowm := (add_pow_le_two_pow_sum_pow (u := ex ^ 2 * ey ^ 4) (v := ex ^ 3)
      (by positivity) (by positivity) (m - 2)).trans_eq (by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul])
    calc E₂ ^ (m - 2) ≤ (Q_2 * (ex ^ 2 * ey ^ 4 + ex ^ 3)) ^ (m - 2) :=
          pow_le_pow_left₀ (by positivity) hE2_bound (m - 2)
      _ = Q_2 ^ (m - 2) * (ex ^ 2 * ey ^ 4 + ex ^ 3) ^ (m - 2) := mul_pow _ _ _
      _ ≤ Q_2 ^ (m - 2) * (2 ^ (m - 2) * (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) +
            ex ^ (3 * (m - 2)))) := mul_le_mul_of_nonneg_left hpowm (by positivity)
      _ = 2 ^ (m - 2) * Q_2 ^ (m - 2) *
            (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2))) := by ring
  have hexp_split :
      (ex ^ 4 * ey ^ 4 + ex ^ 6) *
        (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2))) =
        ∑ i : Fin 4,
          ex ^ (![(2 * m, 4 * m - 4), (2 * m + 2, 4 * (m - 2)),
            (3 * m - 2, 4), (3 * m, 0)] i).1 *
            ey ^ (![(2 * m, 4 * m - 4), (2 * m + 2, 4 * (m - 2)),
              (3 * m - 2, 4), (3 * m, 0)] i).2 := by
    have h1 : 4 + 2 * (m - 2) = 2 * m := by omega
    have h2 : 4 + 4 * (m - 2) = 4 * m - 4 := by omega
    have h3 : 6 + 2 * (m - 2) = 2 * m + 2 := by omega
    have h4 : 4 + 3 * (m - 2) = 3 * m - 2 := by omega
    have h6 : 6 + 3 * (m - 2) = 3 * m := by omega
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      pow_zero, mul_one]
    calc (ex ^ 4 * ey ^ 4 + ex ^ 6) *
          (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2)))
        = (ex ^ (4 + 2 * (m - 2)) * ey ^ (4 + 4 * (m - 2))) +
          (ex ^ (6 + 2 * (m - 2)) * ey ^ (4 * (m - 2))) +
          (ex ^ (4 + 3 * (m - 2)) * ey ^ 4) + ex ^ (6 + 3 * (m - 2)) := by
            simp only [pow_add]; ring
      _ = ex ^ (2 * m) * ey ^ (4 * m - 4) + ex ^ (2 * m + 2) * ey ^ (4 * (m - 2)) +
          ex ^ (3 * m - 2) * ey ^ 4 + ex ^ (3 * m) := by rw [h1, h2, h3, h4, h6]
  rw [swkCorrStep_def]
  calc ‖swOpStep F H m (-K_op.inverse) ((-2 : ℝ) • K_op.inverse) x - α‖
      ≤ C₀ * E₁ ^ 2 * E₂ ^ (m - 2) := hst
    _ ≤ C₀ * (4 * Q_1 ^ 2 * (ex ^ 4 * ey ^ 4 + ex ^ 6)) *
          (2 ^ (m - 2) * Q_2 ^ (m - 2) *
            (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2)))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hE1_sq hC₀_pos.le) hE2_pow (by positivity)
          (by positivity)
    _ = C_tot * ((ex ^ 4 * ey ^ 4 + ex ^ 6) *
          (ex ^ (2 * (m - 2)) * ey ^ (4 * (m - 2)) + ex ^ (3 * (m - 2)))) := by
        dsimp [C_tot]; ring
    _ = C_tot * _ := by rw [hexp_split]

/-! ### 3. Local R-Order Convergence Theorems for `SWD_m`, `SWK_m`, `SWD_m^corr`, `SWK_m^corr` -/

/-- Local R-order `swdOrder m` (`m + √(m^2 + m)`) convergence of the Genocchi–Hermite memory
family `swdIterates` (`v = z₁ + δ F(z₁)`) for all `m ≥ 1` around a simple zero `α` of a `C³`
Banach-space map `F` under `IsSecondOrderWeight H (-1) 2`. -/
theorem exists_ball_hasROrderAtLeast_swdIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swdIterates F H m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swdIterates F H m xNegOne x₀) α (swdOrder m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp_gt1 : 1 < swdOrder m := by
    rw [swdOrder_def]
    have hsq : 0 < Real.sqrt ((m : ℝ) ^ 2 + (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hsq := swdOrder_sq m
  have hsum := exists_ball_swdStep_monomial_sum hD hα hF hroot hinv hH hm
  refine exists_ball_twoStep_hasROrderAtLeast (swdStep F H m) hp_gt1
    ![(2 * m, m), (3 * m, 0)] (fun i ↦ by fin_cases i <;> simp <;> omega) (fun i ↦ ?_) hsum
  fin_cases i
  · simp [hsq]
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      add_zero]
    rw [hsq]
    have hsm : (m : ℝ) ≤ (m : ℝ) * swdOrder m :=
      le_mul_of_one_le_right (by positivity) hp_gt1.le
    linarith

/-- Local R-order `swkOrder m` (`m + √(m^2 + 2m)`) convergence of the Kurchatov memory family
`swkIterates` (`v = z₁ + δ F(z₁)`) for all `m ≥ 1` around a simple zero `α` of a `C³` Banach-space
map `F` under `IsSecondOrderWeight H (-1) 2`. -/
theorem exists_ball_hasROrderAtLeast_swkIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swkIterates F H m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swkIterates F H m xNegOne x₀) α (swkOrder m) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hp_gt1 : 1 < swkOrder m := by
    rw [swkOrder_def]
    have hsq : 0 < Real.sqrt ((m : ℝ) ^ 2 + 2 * (m : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hsq := swkOrder_sq m
  have hsum := exists_ball_swkStep_monomial_sum hD hα hF hroot hinv hH hm
  refine exists_ball_twoStep_hasROrderAtLeast (swkStep F H m) hp_gt1
    ![(2 * m, 2 * m), (3 * m, 0)] (fun i ↦ by fin_cases i <;> simp <;> omega) (fun i ↦ ?_) hsum
  fin_cases i
  · simp [hsq]
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      add_zero]
    rw [hsq]
    have hsm : 2 * (m : ℝ) ≤ (m : ℝ) * swkOrder m := by
      have h2 : 2 ≤ swkOrder m := by
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simpa using two_lt_swkMemOneOrder.le
        · exact (by norm_num : (2 : ℝ) ≤ 4).trans (four_lt_swkOrder hm2).le
      nlinarith
    linarith

/-- For `m = 2`, the Genocchi–Hermite memory iterates `swdIterates` attain R-order `swdCorrOrder 2`
(`2 + √6`, matching `\label{TeoremaM1}` at `m = 2` since `swdOrder 2 = swdCorrOrder 2`). -/
theorem exists_ball_hasROrderAtLeast_swdIterates_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swdIterates F H 2 xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swdIterates F H 2 xNegOne x₀) α (swdCorrOrder 2) := by
  simpa [swdOrder_two_eq, swdCorrOrder_two_eq] using
    exists_ball_hasROrderAtLeast_swdIterates hD hα hF hroot hinv hH (by omega : 1 ≤ 2)

/-- For `m = 2`, the Kurchatov memory iterates `swkIterates` attain R-order `swkCorrOrder 2`
(`2 + √8`, matching `\label{TeoremaM1}` at `m = 2` since `swkOrder 2 = swkCorrOrder 2`). -/
theorem exists_ball_hasROrderAtLeast_swkIterates_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swkIterates F H 2 xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swkIterates F H 2 xNegOne x₀) α (swkCorrOrder 2) := by
  simpa [swkOrder_two_eq, swkCorrOrder_two_eq] using
    exists_ball_hasROrderAtLeast_swkIterates hD hα hF hroot hinv hH (by omega : 1 ≤ 2)

/-- Local R-order `swdCorrOrder m` (`m + √(m^2 + 2m - 2)`) convergence of the sign-corrected
Genocchi–Hermite memory iterates `swdCorrIterates` (`v = z₁ - δ F(z₁)`) for all `m ≥ 2` around a
simple zero `α` of a `C³` Banach-space map `F` under `IsSecondOrderWeight H (-1) 2`. -/
theorem exists_ball_hasROrderAtLeast_swdCorrIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swdCorrIterates F H m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swdCorrIterates F H m xNegOne x₀) α (swdCorrOrder m) := by
  have hp4 : 4 < swdCorrOrder m := four_lt_swdCorrOrder hm
  have hp_gt1 : 1 < swdCorrOrder m := by linarith
  have hsq := swdCorrOrder_sq (by omega : 1 ≤ m)
  have hsum := exists_ball_swdCorrStep_monomial_sum hD hα hF hroot hinv hH hm
  refine exists_ball_twoStep_hasROrderAtLeast (swdCorrStep F H m) hp_gt1
    ![(2 * m, 2 * m - 2), (2 * m + 2, 2 * (m - 2)), (3 * m - 2, 2), (3 * m, 0)]
    (fun i ↦ by fin_cases i <;> simp <;> omega) (fun i ↦ ?_) hsum
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  fin_cases i
  · simp [Nat.cast_sub (by omega : 2 ≤ 2 * m), hsq]; ring_nf; rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm]
    rw [hsq]
    nlinarith
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_sub (by omega : 2 ≤ 3 * m),
      Nat.cast_mul, Nat.cast_ofNat]
    rw [hsq]
    nlinarith
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      add_zero]
    rw [hsq]
    have h1 : 2 * (m : ℝ) - 2 ≤ (m : ℝ) * swdCorrOrder m := by nlinarith
    linarith

/-- Local R-order `swkCorrOrder m` (`m + √(m^2 + 4m - 4)`) convergence of the sign-corrected
Kurchatov memory iterates `swkCorrIterates` (`v = z₁ - δ F(z₁)`) for all `m ≥ 2` around a simple
zero `α` of a `C³` Banach-space map `F` under `IsSecondOrderWeight H (-1) 2`. -/
theorem exists_ball_hasROrderAtLeast_swkCorrIterates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {D : Set E} (hD : IsOpen D) {α : E} (hα : α ∈ D) {F : E → E}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {H : (E →L[ℝ] E) → (E →L[ℝ] E)} (hH : IsSecondOrderWeight H (-1) 2)
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swkCorrIterates F H m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swkCorrIterates F H m xNegOne x₀) α (swkCorrOrder m) := by
  have hp4 : 4 < swkCorrOrder m := four_lt_swkCorrOrder hm
  have hp_gt1 : 1 < swkCorrOrder m := by linarith
  have hsq := swkCorrOrder_sq (by omega : 1 ≤ m)
  have hsum := exists_ball_swkCorrStep_monomial_sum hD hα hF hroot hinv hH hm
  refine exists_ball_twoStep_hasROrderAtLeast (swkCorrStep F H m) hp_gt1
    ![(2 * m, 4 * m - 4), (2 * m + 2, 4 * (m - 2)), (3 * m - 2, 4), (3 * m, 0)]
    (fun i ↦ by fin_cases i <;> simp <;> omega) (fun i ↦ ?_) hsum
  have hm_real : (2 : ℝ) ≤ m := by exact_mod_cast hm
  fin_cases i
  · simp [Nat.cast_sub (by omega : 4 ≤ 4 * m), hsq]; ring_nf; rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hm]
    rw [hsq]; nlinarith
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_sub (by omega : 2 ≤ 3 * m),
      Nat.cast_mul, Nat.cast_ofNat]
    rw [hsq]; nlinarith
  · simp only [Fin.reduceFinMk, Matrix.cons_val, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
      add_zero]
    rw [hsq]; nlinarith

/-! ### 4. Finite-Dimensional Matrix-Weight Specializations -/

/-- Finite-dimensional matrix-weight specialization of
`exists_ball_hasROrderAtLeast_swdIterates`. -/
theorem exists_ball_hasROrderAtLeast_swdIterates_matrix
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ∈ D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH : IsSecondOrderWeight Hmat (-1) 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swdIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast
          (swdIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀) α (swdOrder m) :=
  exists_ball_hasROrderAtLeast_swdIterates hD hα hF hroot hinv
    (isSecondOrderWeight_ofMatrixWeightFun hH) hm

/-- Finite-dimensional matrix-weight specialization of
`exists_ball_hasROrderAtLeast_swkIterates`. -/
theorem exists_ball_hasROrderAtLeast_swkIterates_matrix
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ∈ D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH : IsSecondOrderWeight Hmat (-1) 2) {m : ℕ} (hm : 1 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swkIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast
          (swkIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀) α (swkOrder m) :=
  exists_ball_hasROrderAtLeast_swkIterates hD hα hF hroot hinv
    (isSecondOrderWeight_ofMatrixWeightFun hH) hm

/-- Finite-dimensional matrix-weight specialization of
`exists_ball_hasROrderAtLeast_swdCorrIterates`. -/
theorem exists_ball_hasROrderAtLeast_swdCorrIterates_matrix
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ∈ D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH : IsSecondOrderWeight Hmat (-1) 2) {m : ℕ} (hm : 2 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swdCorrIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swdCorrIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀) α
          (swdCorrOrder m) :=
  exists_ball_hasROrderAtLeast_swdCorrIterates hD hα hF hroot hinv
    (isSecondOrderWeight_ofMatrixWeightFun hH) hm

/-- Finite-dimensional matrix-weight specialization of
`exists_ball_hasROrderAtLeast_swkCorrIterates`. -/
theorem exists_ball_hasROrderAtLeast_swkCorrIterates_matrix
    {n : ℕ} {D : Set (EuclideanSpace ℝ (Fin n))} (hD : IsOpen D)
    {α : EuclideanSpace ℝ (Fin n)} (hα : α ∈ D)
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffOn ℝ 3 F D) (hroot : F α = 0) (hinv : (fderiv ℝ F α).IsInvertible)
    {Hmat : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hH : IsSecondOrderWeight Hmat (-1) 2) {m : ℕ} (hm : 2 ≤ m) :
    ∃ δ₀ > 0, Metric.ball α δ₀ ⊆ D ∧
      ∀ xNegOne ∈ Metric.ball α δ₀, ∀ x₀ ∈ Metric.ball α δ₀,
        (∀ k, swkCorrIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀ k ∈ Metric.ball α δ₀) ∧
        HasROrderAtLeast (swkCorrIterates F (ofMatrixWeightFun Hmat) m xNegOne x₀) α
          (swkCorrOrder m) :=
  exists_ball_hasROrderAtLeast_swkCorrIterates hD hα hF hroot hinv
    (isSecondOrderWeight_ofMatrixWeightFun hH) hm

/-! ### 5. Non-Vacuous Section 5 Benchmark Convergence Instantiations -/

/-- Non-vacuous Section 5 convergence theorem for the cyclic trigonometric system
`trigBenchmarkSystem n` (`n ≥ 1`) at its constant-coordinate root `trigBenchmarkDiagRoot n` under
the polynomial matrix weight `polyWeightFun` (matching Table 1): local `2m`-order `SW_m`,
`swdOrder m` `SWD_m`, `swkOrder m` `SWK_m`, and (for `m ≥ 2`) `swdCorrOrder m` `SWD_m^corr` and
`swkCorrOrder m` `SWK_m^corr` convergence. -/
theorem exists_ball_trigBenchmarkSystem_convergence (n : ℕ) [NeZero n] (β δ : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    let F := trigBenchmarkSystem n
    let α := trigBenchmarkDiagRoot n
    let H := ofMatrixWeightFun (polyWeightFun (X := Matrix (Fin n) (Fin n) ℝ))
    (∃ r₀ > 0, ∀ x₀ ∈ Metric.ball α r₀,
      HasQOrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ))) ∧
    (∃ r₁ > 0, ∀ y₀ ∈ Metric.ball α r₁, ∀ x₀ ∈ Metric.ball α r₁,
      HasROrderAtLeast (swdIterates F H m y₀ x₀) α (swdOrder m) ∧
      HasROrderAtLeast (swkIterates F H m y₀ x₀) α (swkOrder m)) ∧
    (2 ≤ m → ∃ r₂ > 0, ∀ y₀ ∈ Metric.ball α r₂, ∀ x₀ ∈ Metric.ball α r₂,
      HasROrderAtLeast (swdCorrIterates F H m y₀ x₀) α (swdCorrOrder m) ∧
      HasROrderAtLeast (swkCorrIterates F H m y₀ x₀) α (swkCorrOrder m)) := by
  have hF3 : ContDiffOn ℝ 3 (trigBenchmarkSystem n) Set.univ :=
    (contDiff_trigBenchmarkSystem n).of_le le_top |>.contDiffOn
  have hF2 : ContDiffOn ℝ 2 (trigBenchmarkSystem n) Set.univ :=
    hF3.of_le (by norm_num)
  have hroot : trigBenchmarkSystem n (trigBenchmarkDiagRoot n) = 0 :=
    trigBenchmarkSystem_diagRoot n
  have hinv : (fderiv ℝ (trigBenchmarkSystem n) (trigBenchmarkDiagRoot n)).IsInvertible :=
    isInvertible_fderiv_trigBenchmarkSystem_diagRoot n
  have hH2 : IsSecondOrderWeight (polyWeightFun (X := Matrix (Fin n) (Fin n) ℝ)) (-1) 2 :=
    isSecondOrderWeight_polyWeightFun
  have hH1 : IsFirstOrderWeight (polyWeightFun (X := Matrix (Fin n) (Fin n) ℝ)) (-1) :=
    hH2.isFirstOrderWeight
  obtain ⟨r₀, hr₀, _, hSW⟩ := exists_ball_hasQOrderAtLeast_swIterates_matrix
    isOpen_univ (Set.mem_univ _) hF2 hroot hinv hH1 β δ hm
  obtain ⟨rd, hrd, _, hSWD⟩ := exists_ball_hasROrderAtLeast_swdIterates_matrix
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm
  obtain ⟨rk, hrk, _, hSWK⟩ := exists_ball_hasROrderAtLeast_swkIterates_matrix
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm
  refine ⟨⟨r₀, hr₀, fun x₀ hx₀ ↦ (hSW x₀ hx₀).2.1⟩,
    ⟨min rd rk, lt_min hrd hrk, fun y₀ hy₀ x₀ hx₀ ↦
      ⟨(hSWD y₀ (Metric.ball_subset_ball (min_le_left _ _) hy₀) x₀
          (Metric.ball_subset_ball (min_le_left _ _) hx₀)).2,
        (hSWK y₀ (Metric.ball_subset_ball (min_le_right _ _) hy₀) x₀
          (Metric.ball_subset_ball (min_le_right _ _) hx₀)).2⟩⟩, fun hm2 ↦ ?_⟩
  obtain ⟨rcd, hrcd, _, hSWDc⟩ := exists_ball_hasROrderAtLeast_swdCorrIterates_matrix
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm2
  obtain ⟨rck, hrck, _, hSWKc⟩ := exists_ball_hasROrderAtLeast_swkCorrIterates_matrix
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm2
  exact ⟨min rcd rck, lt_min hrcd hrck, fun y₀ hy₀ x₀ hx₀ ↦
    ⟨(hSWDc y₀ (Metric.ball_subset_ball (min_le_left _ _) hy₀) x₀
        (Metric.ball_subset_ball (min_le_left _ _) hx₀)).2,
      (hSWKc y₀ (Metric.ball_subset_ball (min_le_right _ _) hy₀) x₀
        (Metric.ball_subset_ball (min_le_right _ _) hx₀)).2⟩⟩

/-- Non-vacuous Section 5 convergence theorem for the planar quadratic system
`quadBenchmarkSystem` (`p₂(x, y) = (x² - 1, y² - 1)`) at each of its four exact roots
`quadBenchmarkRoot s₀ s₁` under both `invWeightFun` and `polyWeightFun`. -/
theorem exists_ball_quadBenchmarkSystem_convergence (s₀ s₁ : Bool) (β δ : ℝ)
    {m : ℕ} (hm : 1 ≤ m) :
    let F := quadBenchmarkSystem
    let α := quadBenchmarkRoot s₀ s₁
    let H := invWeightFun (E := EuclideanSpace ℝ (Fin 2))
    (∃ r₀ > 0, ∀ x₀ ∈ Metric.ball α r₀,
      HasQOrderAtLeast (swIterates F H m β δ x₀) α (2 * (m : ℝ))) ∧
    (∃ r₁ > 0, ∀ y₀ ∈ Metric.ball α r₁, ∀ x₀ ∈ Metric.ball α r₁,
      HasROrderAtLeast (swdIterates F H m y₀ x₀) α (swdOrder m) ∧
      HasROrderAtLeast (swkIterates F H m y₀ x₀) α (swkOrder m)) ∧
    (2 ≤ m → ∃ r₂ > 0, ∀ y₀ ∈ Metric.ball α r₂, ∀ x₀ ∈ Metric.ball α r₂,
      HasROrderAtLeast (swdCorrIterates F H m y₀ x₀) α (swdCorrOrder m) ∧
      HasROrderAtLeast (swkCorrIterates F H m y₀ x₀) α (swkCorrOrder m)) := by
  have hF3 : ContDiffOn ℝ 3 quadBenchmarkSystem Set.univ :=
    contDiff_quadBenchmarkSystem.of_le le_top |>.contDiffOn
  have hF2 : ContDiffOn ℝ 2 quadBenchmarkSystem Set.univ := hF3.of_le (by norm_num)
  have hroot : quadBenchmarkSystem (quadBenchmarkRoot s₀ s₁) = 0 :=
    quadBenchmarkSystem_root s₀ s₁
  have hinv : (fderiv ℝ quadBenchmarkSystem (quadBenchmarkRoot s₀ s₁)).IsInvertible :=
    isInvertible_fderiv_quadBenchmarkSystem_root s₀ s₁
  have hH2 : IsSecondOrderWeight (invWeightFun (E := EuclideanSpace ℝ (Fin 2))) (-1) 2 :=
    isSecondOrderWeight_invWeightFun
  have hH1 : IsFirstOrderWeight (invWeightFun (E := EuclideanSpace ℝ (Fin 2))) (-1) :=
    hH2.isFirstOrderWeight
  obtain ⟨r₀, hr₀, _, hSW⟩ := exists_ball_hasQOrderAtLeast_swIterates
    isOpen_univ (Set.mem_univ _) hF2 hroot hinv hH1 β δ hm
  obtain ⟨rd, hrd, _, hSWD⟩ := exists_ball_hasROrderAtLeast_swdIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm
  obtain ⟨rk, hrk, _, hSWK⟩ := exists_ball_hasROrderAtLeast_swkIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm
  refine ⟨⟨r₀, hr₀, fun x₀ hx₀ ↦ (hSW x₀ hx₀).2.1⟩,
    ⟨min rd rk, lt_min hrd hrk, fun y₀ hy₀ x₀ hx₀ ↦
      ⟨(hSWD y₀ (Metric.ball_subset_ball (min_le_left _ _) hy₀) x₀
          (Metric.ball_subset_ball (min_le_left _ _) hx₀)).2,
        (hSWK y₀ (Metric.ball_subset_ball (min_le_right _ _) hy₀) x₀
          (Metric.ball_subset_ball (min_le_right _ _) hx₀)).2⟩⟩, fun hm2 ↦ ?_⟩
  obtain ⟨rcd, hrcd, _, hSWDc⟩ := exists_ball_hasROrderAtLeast_swdCorrIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm2
  obtain ⟨rck, hrck, _, hSWKc⟩ := exists_ball_hasROrderAtLeast_swkCorrIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH2 hm2
  exact ⟨min rcd rck, lt_min hrcd hrck, fun y₀ hy₀ x₀ hx₀ ↦
    ⟨(hSWDc y₀ (Metric.ball_subset_ball (min_le_left _ _) hy₀) x₀
        (Metric.ball_subset_ball (min_le_left _ _) hx₀)).2,
      (hSWKc y₀ (Metric.ball_subset_ball (min_le_right _ _) hy₀) x₀
        (Metric.ball_subset_ball (min_le_right _ _) hx₀)).2⟩⟩

/-- Non-vacuous Section 5 convergence theorem for the scalar complex cubic benchmark
`cubicBenchmarkPoly` (`p₁(z) = (z - 1)³ - 1`) at each of its three simple roots over `ℂ` under
both `invWeightFun` and `polyWeightFun`. -/
theorem exists_ball_cubicBenchmarkPoly_convergence {α : ℂ} (hroot : cubicBenchmarkPoly α = 0)
    (β δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    (∃ r₀ > 0, ∀ z₀ ∈ Metric.ball α r₀,
      HasQOrderAtLeast (swIterates cubicBenchmarkPoly (invWeightFun (E := ℂ)) m β δ z₀) α
        (2 * (m : ℝ)) ∧
      HasQOrderAtLeast (swIterates cubicBenchmarkPoly (polyWeightFun (X := ℂ →L[ℝ] ℂ)) m β δ z₀)
        α (2 * (m : ℝ))) ∧
    (∃ r₁ > 0, ∀ y₀ ∈ Metric.ball α r₁, ∀ z₀ ∈ Metric.ball α r₁,
      HasROrderAtLeast (swdIterates cubicBenchmarkPoly (invWeightFun (E := ℂ)) m y₀ z₀) α
        (swdOrder m) ∧
      HasROrderAtLeast (swkIterates cubicBenchmarkPoly (invWeightFun (E := ℂ)) m y₀ z₀) α
        (swkOrder m)) := by
  have hF3 : ContDiffOn ℝ 3 cubicBenchmarkPoly Set.univ :=
    ((contDiff_cubicBenchmarkPoly.restrict_scalars ℝ).of_le le_top).contDiffOn
  have hF2 : ContDiffOn ℝ 2 cubicBenchmarkPoly Set.univ := hF3.of_le (by norm_num)
  have hinv : (fderiv ℝ cubicBenchmarkPoly α).IsInvertible :=
    isInvertible_fderiv_real_cubicBenchmarkPoly_of_eq_zero hroot
  have hH_inv2 : IsSecondOrderWeight (invWeightFun (E := ℂ)) (-1) 2 :=
    isSecondOrderWeight_invWeightFun
  have hH_poly2 : IsSecondOrderWeight (polyWeightFun (X := ℂ →L[ℝ] ℂ)) (-1) 2 :=
    isSecondOrderWeight_polyWeightFun
  obtain ⟨r_i, hr_i, _, hSW_inv⟩ := exists_ball_hasQOrderAtLeast_swIterates
    isOpen_univ (Set.mem_univ _) hF2 hroot hinv hH_inv2.isFirstOrderWeight β δ hm
  obtain ⟨r_p, hr_p, _, hSW_poly⟩ := exists_ball_hasQOrderAtLeast_swIterates
    isOpen_univ (Set.mem_univ _) hF2 hroot hinv hH_poly2.isFirstOrderWeight β δ hm
  obtain ⟨rd, hrd, _, hSWD⟩ := exists_ball_hasROrderAtLeast_swdIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH_inv2 hm
  obtain ⟨rk, hrk, _, hSWK⟩ := exists_ball_hasROrderAtLeast_swkIterates
    isOpen_univ (Set.mem_univ _) hF3 hroot hinv hH_inv2 hm
  exact ⟨⟨min r_i r_p, lt_min hr_i hr_p, fun z₀ hz₀ ↦
      ⟨(hSW_inv z₀ (Metric.ball_subset_ball (min_le_left _ _) hz₀)).2.1,
        (hSW_poly z₀ (Metric.ball_subset_ball (min_le_right _ _) hz₀)).2.1⟩⟩,
    ⟨min rd rk, lt_min hrd hrk, fun y₀ hy₀ z₀ hz₀ ↦
      ⟨(hSWD y₀ (Metric.ball_subset_ball (min_le_left _ _) hy₀) z₀
          (Metric.ball_subset_ball (min_le_left _ _) hz₀)).2,
        (hSWK y₀ (Metric.ball_subset_ball (min_le_right _ _) hy₀) z₀
          (Metric.ball_subset_ball (min_le_right _ _) hz₀)).2⟩⟩⟩

end Papers.arxiv_2301_07991

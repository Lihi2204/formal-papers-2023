module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarit Khirirat, Eduard Gorbunov, Samuel
   Horváth, Rustem Islamov, Fakhri Karray, Peter Richtárik, "Clip21: Error Feedback for Gradient
   Clipping", arXiv:2305.18929 (v1), https://arxiv.org/abs/2305.18929. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2305_18929.MultiNode

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# Multi-Node `Clip21-GD`: Explicit Complexity Bound and Non-Vacuity Witness

Formalization, under standard Lean axioms, of the explicit non-asymptotic `O(1 / K)` complexity
bound for multi-node `Clip21-GD` under the full repaired three-branch stepsize rule and a concrete
2-client heterogeneous witness on `EuclideanSpace ℝ (Fin 2)` (`arXiv:2305.18929v1`).

## Main declarations

* `Papers.arxiv_2305_18929.multiNodeClip21_complexity`: explicit closed-form `O(1 / K)`
  complexity bound for multi-node `Clip21-GD` at the full repaired three-branch stepsize whenever
  `0 < F₀ ∨ B ≤ τ ∨ (B - τ)^2 ≤ c_η * D_0^2`.
* `Papers.arxiv_2305_18929.multiNodeClip21_nonvacuity_witness`: concrete heterogeneous 2-client
  quadratic witness on `EuclideanSpace ℝ (Fin 2)` jointly instantiating `multiNodeClip21_descent`,
  `multiNodeClip21_descent_explicit`, `multiNodeClip21_finite_time_no_clipping`,
  `multiNodeClip21_convergence_succ`, and `multiNodeClip21_complexity` in both the active
  clipping (`B > τ`) and inactive clipping (`B ≤ τ`) regimes.

## Source correspondence

From `Clip21-neurIPS.tex` (`arXiv:2305.18929v1`):

* Section 5.2 (Theorem 5.6, second displayed rate bound, lines 522–534) and Appendix K
  (lines 1681–1735): `multiNodeClip21_complexity`.

## Formalization Notes

* Because the first branch of Lemma 5.4, Equation (13) (lines 499–506 of `Clip21-neurIPS.tex`,
  `arXiv:2305.18929v1`) is implicit in `γ` (see `not_exists_pos_stepsize_multiNode_literal` in
  `MultiNodeLyapunov`), `multiNodeClip21_complexity` uses the exact repaired closed-form
  three-branch stepsize from `multiNodeClip21_descent_explicit`, yielding `γ > 0` and the
  `O(((1 + C₁ / τ) * C₂ + LMax^2 * F₀^2 / τ^2) / K)` rate whenever
  `0 < F₀ ∨ B ≤ τ ∨ (B - τ)^2 ≤ c_η * D_0^2` (without extra large-`F₀` restrictions).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_18929

/-! ### Explicit multi-node complexity bound -/

section MultiNodeComplexity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma multiNode_inv_quad_stepsize_le {L LMax η B τ : ℝ}
    (hL : 0 < L) (hLMax : 0 < LMax) (hη_pos : 0 < η) (hη_le : η ≤ 1)
    (hinv_eta : 1 / η ≤ 1 + B / τ) :
    1 / (((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - η) ^ 2 * (1 + 2 / η)) / (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2)))) ≤
      20 * max L LMax * (1 + B / τ) := by
  set β₁ : ℝ := 2 * ((1 - η) ^ 2 * (1 + 2 / η)) /
    (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2
  set γ₁ : ℝ := ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 * β₁))
  set ML : ℝ := max L LMax
  have hML_pos : 0 < ML := lt_max_of_lt_left hL
  have hden1_pos : 0 < 1 - (1 - η) * (1 - η / 2) := by
    linarith [two_mul_eta_le_denom hη_pos hη_le]
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    linarith [(div_lt_one (Real.sqrt_pos.2 two_pos)).2 hsqrt2_gt]
  have h1m_ge : 1 / 4 ≤ 1 - 1 / Real.sqrt 2 := by
    have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    linarith [one_div_le_one_div_of_le (by norm_num) h43]
  have h2β₁ : 2 * L ^ 2 * β₁ ≤ 12 * ML ^ 2 / η ^ 2 := by
    have h1m_le1 : (1 - η) ^ 2 ≤ 1 := by
      have h1 : 0 ≤ 1 - η := sub_nonneg.2 hη_le; have h2 : 1 - η ≤ 1 := by linarith
      nlinarith
    have h1p_le : 1 + 2 / η ≤ 3 / η := by
      linarith [(one_le_div hη_pos).2 hη_le, show 1 / η + 2 / η = 3 / η by ring]
    have hden_eta : η ≤ 1 - (1 - η) * (1 - η / 2) := by
      linarith [two_mul_eta_le_denom hη_pos hη_le]
    have hLMax_le : LMax ^ 2 ≤ ML ^ 2 := pow_le_pow_left₀ hLMax.le (le_max_right L LMax) 2
    rw [show 2 * L ^ 2 * β₁ =
        4 * ((1 - η) ^ 2 * (1 + 2 / η)) / (1 - (1 - η) * (1 - η / 2)) * LMax ^ 2 by
      dsimp only [β₁]; field_simp [hL.ne', hden1_pos.ne']; ring]
    exact (by gcongr : 4 * ((1 - η) ^ 2 * (1 + 2 / η)) / (1 - (1 - η) * (1 - η / 2)) * LMax ^ 2 ≤
      4 * (1 * (3 / η)) / η * ML ^ 2).trans_eq (by ring)
  have hrad1 : L * Real.sqrt (1 + 2 * β₁) ≤ 4 * ML / η := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hL_div : L ^ 2 ≤ ML ^ 2 / η ^ 2 :=
      (mul_le_mul (pow_le_pow_left₀ hL.le (le_max_left L LMax) 2)
        ((one_le_div (sq_pos_of_pos hη_pos)).2 (pow_le_one₀ hη_pos.le hη_le))
        zero_le_one (sq_nonneg ML)).trans_eq' (by ring) |>.trans_eq (by ring)
    rw [show (4 * ML / η) ^ 2 = 16 * (ML / η) ^ 2 by ring]
    linarith [show L ^ 2 * (1 + 2 * β₁) = L ^ 2 + 2 * L ^ 2 * β₁ by ring,
      show ML ^ 2 / η ^ 2 + 12 * ML ^ 2 / η ^ 2 = 13 * (ML / η) ^ 2 by ring,
      sq_nonneg (ML / η)]
  have hnum_le : L * (1 + Real.sqrt (1 + 2 * β₁)) ≤ 5 * ML / η := by
    have hL_le : L ≤ ML / η :=
      (le_max_left L LMax).trans ((mul_le_mul_of_nonneg_left ((one_le_div hη_pos).2 hη_le)
        hML_pos.le).trans_eq' (mul_one ML) |>.trans_eq (mul_one_div ML η))
    linarith [show L * (1 + Real.sqrt (1 + 2 * β₁)) = L + L * Real.sqrt (1 + 2 * β₁) by ring,
      show ML / η + 4 * ML / η = 5 * ML / η by ring]
  change 1 / γ₁ ≤ 20 * ML * (1 + B / τ)
  rw [show 1 / γ₁ = L * (1 + Real.sqrt (1 + 2 * β₁)) / (1 - 1 / Real.sqrt 2) by
    dsimp only [γ₁]; field_simp [hL.ne', h1m_pos.ne']]
  exact ((by gcongr : L * (1 + Real.sqrt (1 + 2 * β₁)) / (1 - 1 / Real.sqrt 2) ≤
      (5 * ML / η) / (1 / 4)).trans_eq (by ring)).trans
    (mul_le_mul_of_nonneg_left hinv_eta (by positivity))

private lemma multiNode_f0_div_gamma3_le {F₀ G₀ LMax τ η C₁ C₂ : ℝ}
    (hτ : 0 < τ) (hLMax : 0 < LMax) (hη_pos : 0 < η)
    (hF₀_nn : 0 ≤ F₀) (hG₀_nn : 0 ≤ G₀) (hC₁_nn : 0 ≤ C₁) (hC₂_nn : 0 ≤ C₂)
    (hFC : LMax * F₀ ≤ C₂) (hCC : C₁ ^ 2 ≤ C₂) (hG₀_le : G₀ ≤ max C₁ τ)
    (hη_one : C₁ ≤ τ → η = 1) (hη_div : τ < C₁ → η = τ / C₁) :
    let β₂ := F₀ + G₀ * τ / (2 * Real.sqrt (2 * η) * LMax)
    let γ₃ := τ ^ 2 / (16 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2)
    F₀ / γ₃ ≤ 16 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
  intro β₂ γ₃
  have hβ₂_nn : 0 ≤ β₂ := by dsimp only [β₂]; positivity
  have hdiv : F₀ / γ₃ = 16 * LMax ^ 2 * F₀ * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 / τ ^ 2 := by
    dsimp only [γ₃]; field_simp [hτ.ne']
  have hsum_sq : (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 ≤ 2 * F₀ + 2 * β₂ := by
    have h2 := two_mul_le_add_sq (Real.sqrt F₀) (Real.sqrt β₂)
    rw [Real.sq_sqrt hF₀_nn, Real.sq_sqrt hβ₂_nn] at h2
    linarith [show (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 =
      Real.sqrt F₀ ^ 2 + Real.sqrt β₂ ^ 2 + 2 * Real.sqrt F₀ * Real.sqrt β₂ by ring,
      Real.sq_sqrt hF₀_nn, Real.sq_sqrt hβ₂_nn]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hdiv_rt : 16 / Real.sqrt 2 ≤ 12 := by
    have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    rw [div_le_iff₀ hsqrt2_pos]; nlinarith
  have hrt2η : Real.sqrt (2 * η) = Real.sqrt 2 * Real.sqrt η := Real.sqrt_mul zero_le_two η
  have hcross : 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ) ≤
      16 * (1 + C₁ / τ) * C₂ + 6 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
    by_cases hC₁τ : C₁ ≤ τ
    · have hη1 : η = 1 := hη_one hC₁τ
      have hG₀_τ : G₀ ≤ τ := hG₀_le.trans_eq (max_eq_right hC₁τ)
      have h1 : 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ) ≤ 12 * (LMax * F₀) := by
        rw [hrt2η, hη1, Real.sqrt_one, mul_one]
        calc 16 * LMax * F₀ * G₀ / (Real.sqrt 2 * τ)
            ≤ 16 * LMax * F₀ * τ / (Real.sqrt 2 * τ) := by gcongr
          _ = (16 / Real.sqrt 2) * (LMax * F₀) := by field_simp [hτ.ne']
          _ ≤ 12 * (LMax * F₀) := mul_le_mul_of_nonneg_right hdiv_rt (by positivity)
      have h1_le : 1 ≤ 1 + C₁ / τ := by linarith [show 0 ≤ C₁ / τ by positivity]
      have h3 : 16 * C₂ ≤ 16 * (1 + C₁ / τ) * C₂ := by
        calc 16 * C₂ = 16 * 1 * C₂ := by ring
          _ ≤ 16 * (1 + C₁ / τ) * C₂ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1_le (by norm_num)) hC₂_nn
      have h6 : 0 ≤ 6 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by positivity
      linarith
    · have hτC₁ : τ < C₁ := not_le.1 hC₁τ
      have hη_eq : η = τ / C₁ := hη_div hτC₁
      have hG₀_C₁ : G₀ ≤ C₁ := hG₀_le.trans_eq (max_eq_left hτC₁.le)
      have hinv_rt : 1 / Real.sqrt η = Real.sqrt (C₁ / τ) := by
        rw [hη_eq, Real.sqrt_div hτ.le, one_div_div, ← Real.sqrt_div hC₁_nn]
      have hstep1 : 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ) ≤
          12 * ((LMax * F₀ / τ) * (C₁ * Real.sqrt (C₁ / τ))) := by
        calc 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ)
            ≤ 16 * LMax * F₀ * C₁ / (Real.sqrt (2 * η) * τ) := by gcongr
          _ = (16 / Real.sqrt 2) * ((LMax * F₀ / τ) * (C₁ * Real.sqrt (C₁ / τ))) := by
              rw [hrt2η, ← hinv_rt]; ring
          _ ≤ 12 * ((LMax * F₀ / τ) * (C₁ * Real.sqrt (C₁ / τ))) :=
              mul_le_mul_of_nonneg_right hdiv_rt (by positivity)
      have ham := two_mul_le_add_sq (LMax * F₀ / τ) (C₁ * Real.sqrt (C₁ / τ))
      have hsq_rt : (C₁ * Real.sqrt (C₁ / τ)) ^ 2 = (C₁ / τ) * C₁ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      have hsq_a : (LMax * F₀ / τ) ^ 2 = LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by ring
      have hstep2 : 12 * ((LMax * F₀ / τ) * (C₁ * Real.sqrt (C₁ / τ))) ≤
          6 * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) + 6 * ((C₁ / τ) * C₁ ^ 2) := by
        rw [hsq_rt, hsq_a] at ham; linarith
      have hC₁C₂ : (C₁ / τ) * C₁ ^ 2 ≤ (1 + C₁ / τ) * C₂ := by
        have hle1 : C₁ / τ ≤ 1 + C₁ / τ := by linarith
        calc (C₁ / τ) * C₁ ^ 2 ≤ (1 + C₁ / τ) * C₁ ^ 2 :=
              mul_le_mul_of_nonneg_right hle1 (sq_nonneg C₁)
          _ ≤ (1 + C₁ / τ) * C₂ := mul_le_mul_of_nonneg_left hCC (by positivity)
      have hprod_nn : 0 ≤ (1 + C₁ / τ) * C₂ := by positivity
      have h16 : 6 * ((1 + C₁ / τ) * C₂) ≤ 16 * (1 + C₁ / τ) * C₂ := by
        rw [mul_assoc]; linarith
      calc 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ)
          ≤ 12 * ((LMax * F₀ / τ) * (C₁ * Real.sqrt (C₁ / τ))) := hstep1
        _ ≤ 6 * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) + 6 * ((C₁ / τ) * C₁ ^ 2) := hstep2
        _ ≤ 6 * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) + 6 * ((1 + C₁ / τ) * C₂) := by gcongr
        _ ≤ 16 * (1 + C₁ / τ) * C₂ + 6 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
            linarith [show 6 * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) = 6 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 by ring]
  rw [hdiv]
  calc 16 * LMax ^ 2 * F₀ * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2 / τ ^ 2
      ≤ 16 * LMax ^ 2 * F₀ * (2 * F₀ + 2 * β₂) / τ ^ 2 := by gcongr
    _ = 64 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 + 16 * LMax * F₀ * G₀ / (Real.sqrt (2 * η) * τ) := by
        dsimp only [β₂]; field_simp [hτ.ne', (Real.sqrt_pos.2 (mul_pos two_pos hη_pos)).ne']
        ring
    _ ≤ 16 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
        linarith [show 64 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 + 6 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 =
          70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 by ring]

/-- **Explicit closed-form `O(1 / K)` complexity bound for multi-node `Clip21-GD`:**
under the full repaired three-branch explicit stepsize `γ` (taking the active first branch
`F₀ / ((B - τ)^2 - c_η * D₀^2)` only when `B > τ` and `(B - τ)^2 > c_η * D₀^2`), whenever
`0 < F₀ ∨ B ≤ τ ∨ (B - τ)^2 ≤ c_η * D₀^2`, one has `γ > 0` and both the `{x_0, ..., x_{K-1}}`
and `{x_0, ..., x_K}` uniform averages satisfy
`𝔼[‖gradient F x̂_K‖^2] ≤ (192 / K) * ((1 + C₁ / τ) * C₂ + LMax^2 * F₀^2 / τ^2)`
where `C₁ = B` and `C₂ = max (F₀ * max L LMax) C₁^2`. -/
theorem multiNodeClip21_complexity {n : ℕ} (hn : 0 < n) {f : Fin n → E → ℝ}
    {L_i : Fin n → ℝ} {L LMax fInf τ : ℝ} (hτ : 0 < τ) (hL : 0 < L) (hLMax : 0 < LMax)
    (hf_i : ∀ i : Fin n, TauCeti.HasLipschitzGrad (L_i i) (f i) (gradient (f i)))
    (hLMax_i : ∀ i : Fin n, L_i i ≤ LMax)
    (hf : TauCeti.HasLipschitzGrad L (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
      (gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)))
    (hlow : ∀ y : E, fInf ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, f i y) (x₀ : E)
    (h_feas :
      let B := multiNodeMaxGradNorm hn f x₀
      let η := multiNodeEta hn f τ x₀
      let cη := (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹
      let D₀Sq := (n : ℝ)⁻¹ * ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2
      let F₀ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
      0 < F₀ ∨ B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq)
    {K : ℕ} (hK : 0 < K) :
    let B := multiNodeMaxGradNorm hn f x₀
    let η := multiNodeEta hn f τ x₀
    let cη := (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹
    let D₀Sq := (n : ℝ)⁻¹ * ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2
    let F₀ := ((n : ℝ)⁻¹ * ∑ i : Fin n, f i x₀) - fInf
    let G₀ := Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2)
    let β₁ := 2 * ((1 - η) ^ 2 * (1 + 2 / η)) /
      (1 - (1 - η) * (1 - η / 2)) * (LMax / L) ^ 2
    let β₂ := F₀ + G₀ * τ / (2 * Real.sqrt (2 * η) * LMax)
    let γ₂ := ((1 - 1 / Real.sqrt 2) / L) / (1 + Real.sqrt (1 + 2 * β₁))
    let γ₃ := if F₀ + G₀ = 0 then γ₂
      else τ ^ 2 / (16 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2)
    let γ := if B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq then min γ₂ γ₃
      else min (F₀ / ((B - τ) ^ 2 - cη * D₀Sq)) (min γ₂ γ₃)
    let C₁ := B
    let C₂ := max (F₀ * max L LMax) (C₁ ^ 2)
    0 < γ ∧
      ∫ k : Fin K, ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2
          ∂(uniformFinPMF K hK).toMeasure ≤
        192 / K * ((1 + C₁ / τ) * C₂ + LMax ^ 2 * F₀ ^ 2 / τ ^ 2) ∧
      ∫ k : Fin (K + 1), ‖gradient (fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f i x)
          (multiNodeIter f γ τ x₀ (fun _ ↦ 0) k)‖ ^ 2
          ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
        192 / K * ((1 + C₁ / τ) * C₂ + LMax ^ 2 * F₀ ^ 2 / τ ^ 2) := by
  intro B η cη D₀Sq F₀ G₀ β₁ β₂ γ₂ γ₃ γ C₁ C₂
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hB_nn : 0 ≤ B := multiNodeMaxGradNorm_nonneg hn f x₀
  have hη_pos : 0 < η := multiNodeEta_pos hn f hτ x₀
  have hη_le : η ≤ 1 := multiNodeEta_le_one hn f hτ.le x₀
  have hF₀_nn : 0 ≤ F₀ := sub_nonneg.2 (hlow x₀)
  have hG₀_nn : 0 ≤ G₀ := Real.sqrt_nonneg _
  have hden1_pos : 0 < 1 - (1 - η) * (1 - η / 2) := by
    linarith [two_mul_eta_le_denom hη_pos hη_le]
  have hcη_nn : 0 ≤ cη := by dsimp only [cη]; positivity
  have hD₀_nn : 0 ≤ D₀Sq := by
    dsimp only [D₀Sq]
    exact mul_nonneg (inv_nonneg.2 hn_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsqrt2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h1m_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    linarith [(div_lt_one (Real.sqrt_pos.2 two_pos)).2 hsqrt2_gt]
  have hγ₂_pos : 0 < γ₂ := by dsimp only [γ₂]; positivity
  have hγ₃_pos : 0 < γ₃ := by
    dsimp only [γ₃]; split_ifs with hFG
    · exact hγ₂_pos
    · have hFG_pos : 0 < F₀ + G₀ := lt_of_le_of_ne (add_nonneg hF₀_nn hG₀_nn) (Ne.symm hFG)
      have hsum_pos : 0 < Real.sqrt F₀ + Real.sqrt β₂ := by
        rcases lt_or_ge 0 F₀ with hF | hF
        · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.2 hF) (Real.sqrt_nonneg _)
        · have hG_pos : 0 < G₀ := by linarith
          have hβ₂_pos : 0 < β₂ := by dsimp only [β₂]; positivity
          exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 hβ₂_pos)
      positivity
  have hγ_pos : 0 < γ := by
    dsimp only [γ]; split_ifs with hcond
    · exact lt_min hγ₂_pos hγ₃_pos
    · push Not at hcond
      have hF₀_pos : 0 < F₀ := by
        rcases h_feas with hF | hB | hD
        · exact hF
        · exact absurd hB hcond.1.not_ge
        · exact absurd hD hcond.2.not_ge
      have hdiff_pos : 0 < (B - τ) ^ 2 - cη * D₀Sq := sub_pos.2 hcond.2
      exact lt_min (div_pos hF₀_pos hdiff_pos) (lt_min hγ₂_pos hγ₃_pos)
  have hγ_le_min23 : γ ≤ min γ₂ γ₃ := by
    dsimp only [γ]; split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  have hγ_le2 : γ ≤ γ₂ := hγ_le_min23.trans (min_le_left _ _)
  have hγ_rad : F₀ + G₀ = 0 ∨ γ ≤ τ ^ 2 / (16 * LMax ^ 2 * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2) := by
    by_cases hFG : F₀ + G₀ = 0
    · exact Or.inl hFG
    · right
      have h3 : γ ≤ γ₃ := hγ_le_min23.trans (min_le_right _ _)
      dsimp only [γ₃] at h3; rw [ite_eq_right_iff.2 fun h ↦ absurd h hFG] at h3; exact h3
  have hφ₀_eq : multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 = F₀ + γ * (cη * D₀Sq) := by
    rw [multiNodeLyapunov_zero, multiNodeLyapunovCoeff_def]
    have herr_eq : ∑ i : Fin n,
        ‖gradient (f i) x₀ - ((0 : E) + clip τ (gradient (f i) x₀ - 0))‖ ^ 2 =
        ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [sub_zero, zero_add]
      rw [show gradient (f i) x₀ - clip τ (gradient (f i) x₀) =
        -(clip τ (gradient (f i) x₀) - gradient (f i) x₀) by module,
        norm_neg, norm_clip_sub_eq_max hτ.le]
    rw [herr_eq]; dsimp only [F₀, cη, D₀Sq, η]; ring
  have hB_cond : B ≤ τ ∨
      γ * (B - τ) ^ 2 ≤ multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 := by
    by_cases hcond : B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq
    · rcases hcond with h1 | h2
      · exact Or.inl h1
      · right; rw [hφ₀_eq]; linarith [mul_le_mul_of_nonneg_left h2 hγ_pos.le]
    · right; rw [hφ₀_eq]
      have hγ_le1 : γ ≤ F₀ / ((B - τ) ^ 2 - cη * D₀Sq) := by
        dsimp only [γ]; rw [ite_eq_right_iff.2 fun h ↦ absurd h hcond]; exact min_le_left _ _
      push Not at hcond
      linarith [(le_div_iff₀ (sub_pos.2 hcond.2)).1 hγ_le1]
  have hconv_fin := multiNodeClip21_convergence hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow x₀
    hB_cond hγ_le2 hγ_rad hK
  have hconv_succ := (multiNodeClip21_convergence_succ hn hτ hL hLMax hγ_pos hf_i hLMax_i hf hlow
    x₀ hB_cond hγ_le2 hγ_rad hK).2
  have hinv_eta : 1 / η ≤ 1 + C₁ / τ := by
    by_cases hBτ : B ≤ τ
    · dsimp only [η]; rw [multiNodeEta_of_le hn hBτ, div_one]
      linarith [show 0 ≤ C₁ / τ by positivity]
    · dsimp only [η]; rw [multiNodeEta_of_lt hn (not_le.1 hBτ), one_div_div]; linarith
  have herr_le_C1 : D₀Sq ≤ C₁ ^ 2 := by
    have hs : ∑ i : Fin n, max 0 (‖gradient (f i) x₀‖ - τ) ^ 2 ≤ ∑ _ : Fin n, C₁ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hiB := norm_grad_le_multiNodeMaxGradNorm hn f x₀ i
      exact pow_le_pow_left₀ (le_max_left _ _) (max_le hB_nn (by linarith)) 2
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hcη_le : cη ≤ (1 + C₁ / τ) / 2 := by
    have hc1 : cη ≤ 1 / (2 * η) := by
      dsimp only [cη]; rw [inv_eq_one_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith [two_mul_eta_le_denom hη_pos hη_le]
    exact hc1.trans (by rw [show 1 / (2 * η) = (1 / η) / 2 by ring]; linarith)
  have hC₂_nn : 0 ≤ C₂ := le_trans (sq_nonneg C₁) (le_max_right _ _)
  have herr_mul : cη * D₀Sq ≤ (1 + C₁ / τ) * C₂ := by
    calc cη * D₀Sq ≤ ((1 + C₁ / τ) / 2) * C₁ ^ 2 :=
          mul_le_mul hcη_le herr_le_C1 hD₀_nn (by positivity)
      _ ≤ (1 + C₁ / τ) * C₁ ^ 2 := by linarith [show 0 ≤ (1 + C₁ / τ) * C₁ ^ 2 by positivity]
      _ ≤ (1 + C₁ / τ) * C₂ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  set ML : ℝ := max L LMax
  have hF₀_div_γ₂ : F₀ / γ₂ ≤ 20 * (1 + C₁ / τ) * C₂ := by
    have hinv_γ₂ := multiNode_inv_quad_stepsize_le hL hLMax hη_pos hη_le hinv_eta
    have hF₀ML : F₀ * ML ≤ C₂ := le_max_left _ _
    calc F₀ / γ₂ = F₀ * (1 / γ₂) := by ring
      _ ≤ F₀ * (20 * ML * (1 + C₁ / τ)) := mul_le_mul_of_nonneg_left hinv_γ₂ hF₀_nn
      _ = 20 * (1 + C₁ / τ) * (F₀ * ML) := by ring
      _ ≤ 20 * (1 + C₁ / τ) * C₂ := by gcongr
  have hG₀_le : G₀ ≤ max C₁ τ := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have hs : ∑ i : Fin n, (‖gradient (f i) x₀‖ - τ) ^ 2 ≤
        ∑ _ : Fin n, (max C₁ τ) ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hiB := norm_grad_le_multiNodeMaxGradNorm hn f x₀ i
      have habs : |‖gradient (f i) x₀‖ - τ| ≤ max C₁ τ :=
        abs_le.2 ⟨by linarith [norm_nonneg (gradient (f i) x₀), le_max_right C₁ τ],
          by linarith [le_max_left C₁ τ]⟩
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) habs 2)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hn_pos.le)).trans_eq
      (by field_simp [hn_pos.ne'])
  have hF₀_div_γ₃ : F₀ / γ₃ ≤ 16 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
    dsimp only [γ₃]; split_ifs with hFG
    · have hF₀_eq : F₀ = 0 := by linarith
      rw [hF₀_eq, zero_div]; positivity
    · exact multiNode_f0_div_gamma3_le hτ hLMax hη_pos hF₀_nn hG₀_nn hB_nn hC₂_nn
        ((mul_le_mul_of_nonneg_right (le_max_right L LMax) hF₀_nn).trans_eq (mul_comm _ _)
          |>.trans (le_max_left _ _))
        (le_max_right _ _) hG₀_le (multiNodeEta_of_le hn) (multiNodeEta_of_lt hn)
  have hφ₀_div_γ : multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / γ ≤
      21 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
    have hφ₀_split : multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / γ =
        F₀ / γ + cη * D₀Sq := by
      rw [hφ₀_eq]; field_simp [hγ_pos.ne']
    rw [hφ₀_split]
    have hmin23 : F₀ / min γ₂ γ₃ + cη * D₀Sq ≤
        21 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 := by
      rcases min_cases γ₂ γ₃ with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        linarith [show 0 ≤ 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 by positivity]
      · rw [hmin]
        have h1 : 0 ≤ 4 * (1 + C₁ / τ) * C₂ := by positivity
        linarith
    dsimp only [γ]
    split_ifs with hcond
    · exact hmin23
    · push Not at hcond
      rcases min_cases (F₀ / ((B - τ) ^ 2 - cη * D₀Sq)) (min γ₂ γ₃) with
        ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]
        have hdiff_pos : 0 < (B - τ) ^ 2 - cη * D₀Sq := sub_pos.2 hcond.2
        have hF₀_pos : 0 < F₀ := by
          rcases h_feas with hF | hB | hD
          · exact hF
          · exact absurd hB hcond.1.not_ge
          · exact absurd hD hcond.2.not_ge
        have hcancel : F₀ / (F₀ / ((B - τ) ^ 2 - cη * D₀Sq)) + cη * D₀Sq = (B - τ) ^ 2 := by
          field_simp [hF₀_pos.ne', hdiff_pos.ne']; ring
        have hBτ_sq : (B - τ) ^ 2 ≤ C₁ ^ 2 := by
          have h1 : 0 ≤ B - τ := sub_nonneg.2 hcond.1.le
          have h2 : B - τ ≤ C₁ := by dsimp only [C₁]; linarith
          exact pow_le_pow_left₀ h1 h2 2
        have h1_le : 1 ≤ 1 + C₁ / τ := by linarith [show 0 ≤ C₁ / τ by positivity]
        have hC₁C₂ : C₁ ^ 2 ≤ 21 * (1 + C₁ / τ) * C₂ := by
          calc C₁ ^ 2 ≤ C₂ := le_max_right _ _
            _ = 1 * 1 * C₂ := by ring
            _ ≤ 21 * (1 + C₁ / τ) * C₂ := mul_le_mul_of_nonneg_right
                (mul_le_mul (by norm_num) h1_le zero_le_one (by norm_num)) hC₂_nn
        rw [hcancel]
        linarith [show 0 ≤ 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2 by positivity]
      · rw [hmin]; exact hmin23
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hfinal_bd : 2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / K) ≤
      192 / K * ((1 + C₁ / τ) * C₂ + LMax ^ 2 * F₀ ^ 2 / τ ^ 2) := by
    have hstep1 : 2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / K) ≤
        (2 / K) * (21 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2) :=
      (by ring : 2 / γ * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / K) =
        (2 / K) * (multiNodeLyapunov hn f fInf γ τ x₀ (fun _ ↦ 0) 0 / γ)).trans_le
        (mul_le_mul_of_nonneg_left hφ₀_div_γ (by positivity))
    have h1 : 42 / K * ((1 + C₁ / τ) * C₂) ≤ 192 / K * ((1 + C₁ / τ) * C₂) := by
      gcongr; norm_num
    have h2 : 140 / K * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) ≤
        192 / K * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) := by gcongr; norm_num
    linarith [show (2 / K) * (21 * (1 + C₁ / τ) * C₂ + 70 * LMax ^ 2 * F₀ ^ 2 / τ ^ 2) =
      42 / K * ((1 + C₁ / τ) * C₂) + 140 / K * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) by ring,
      show 192 / K * ((1 + C₁ / τ) * C₂ + LMax ^ 2 * F₀ ^ 2 / τ ^ 2) =
      192 / K * ((1 + C₁ / τ) * C₂) + 192 / K * (LMax ^ 2 * F₀ ^ 2 / τ ^ 2) by ring]
  exact ⟨hγ_pos, hconv_fin.trans hfinal_bd, hconv_succ.trans hfinal_bd⟩

end MultiNodeComplexity

/-! ### Heterogeneous 2-client non-vacuity witness -/

section MultiNodeNonVacuity

private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - a‖ ^ 2 / 2) (fun x : E ↦ x - a) := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simpa [Function.comp_def] using
      (TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (x - a)).comp x
        ((hasFDerivAt_id x).sub_const a)
  · rw [show (x - a) - (y - a) = x - y by abel, one_mul]

/-- **Concrete 2-client non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`:**
jointly instantiates `multiNodeClip21_descent_explicit`, `multiNodeClip21_finite_time_no_clipping`,
`multiNodeClip21_convergence_succ`, and `multiNodeClip21_complexity` on non-degenerate
heterogeneous 2-client objectives over `EuclideanSpace ℝ (Fin 2)` in both:
1. the active clipping regime (`τ = 1 < 3 = B`, `F₀ = 1 / 2`, active branch 1 of
   `multiNodeClip21_complexity` with `(B - τ)^2 > c_η * D₀^2`), and
2. the inactive clipping regime (`τ = 10 ≥ 3 = B`, `F₀ = 1 / 2`, where `(τ - B)^2 > L * F₀`). -/
theorem multiNodeClip21_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let a₀ : E := !₂[3, 0]
    let a₁ : E := !₂[-1, 0]
    let f : Fin 2 → E → ℝ := ![fun x ↦ ‖x - a₀‖ ^ 2 / 2, fun x ↦ ‖x - a₁‖ ^ 2 / 2]
    let fAvg : E → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x
    let γ : ℝ := 1 / 200
    let τ : ℝ := 1
    let fInf : ℝ := 2
    let B := multiNodeMaxGradNorm two_pos f 0
    let η := multiNodeEta two_pos f τ 0
    let cη := (2 * (1 - (1 - η) * (1 - η / 2)))⁻¹
    let D₀Sq := (2 : ℝ)⁻¹ * ∑ i : Fin 2, max 0 (‖gradient (f i) 0‖ - τ) ^ 2
    let F₀ := ((2 : ℝ)⁻¹ * ∑ i : Fin 2, f i 0) - fInf
    let G₀ := Real.sqrt ((2 : ℝ)⁻¹ * ∑ i : Fin 2, (‖gradient (f i) 0‖ - τ) ^ 2)
    let β₁ := 2 * ((1 - η) ^ 2 * (1 + 2 / η)) / (1 - (1 - η) * (1 - η / 2)) * (1 / 1 : ℝ) ^ 2
    let β₂ := F₀ + G₀ * τ / (2 * Real.sqrt (2 * η) * 1)
    let γ₂ := ((1 - 1 / Real.sqrt 2) / 1) / (1 + Real.sqrt (1 + 2 * β₁))
    let γ₃ := if F₀ + G₀ = 0 then γ₂
      else τ ^ 2 / (16 * (1 : ℝ) ^ 2 * (Real.sqrt F₀ + Real.sqrt β₂) ^ 2)
    let γ_active := if B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq then min γ₂ γ₃
      else min (F₀ / ((B - τ) ^ 2 - cη * D₀Sq)) (min γ₂ γ₃)
    let C₂ := max (F₀ * max (1 : ℝ) 1) (B ^ 2)
    TauCeti.HasLipschitzGrad 1 (f 0) (gradient (f 0)) ∧
      TauCeti.HasLipschitzGrad 1 (f 1) (gradient (f 1)) ∧
      TauCeti.HasLipschitzGrad 1 fAvg (gradient fAvg) ∧
      (∀ y : E, fInf ≤ fAvg y) ∧
      ‖gradient (f 0) 0‖ = 3 ∧
      ‖gradient (f 1) 0‖ = 1 ∧
      ‖gradient fAvg 0‖ = 1 ∧
      (∀ k : ℕ, multiNodeLyapunov two_pos f fInf γ τ 0 (fun _ ↦ 0) (k + 1) ≤
        multiNodeLyapunov two_pos f fInf γ τ 0 (fun _ ↦ 0) k -
          γ / 2 * ‖gradient fAvg (multiNodeIter f γ τ 0 (fun _ ↦ 0) k)‖ ^ 2) ∧
      (∀ k : ℕ, ‖gradient (f 1) (multiNodeIter f γ τ 0 (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ 0 (fun _ ↦ 0) k 1‖ ≤ τ) ∧
      (∀ k : ℕ, (5 : ℝ) ≤ k → ‖gradient (f 0) (multiNodeIter f γ τ 0 (fun _ ↦ 0) k) -
        multiNodePrevVel f γ τ 0 (fun _ ↦ 0) k 0‖ ≤ τ) ∧
      (∀ K : ℕ, (hK : 0 < K) →
        ∫ k : Fin (K + 1), ‖gradient fAvg (multiNodeIter f γ τ 0 (fun _ ↦ 0) k)‖ ^ 2
            ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
          2 / γ * (multiNodeLyapunov two_pos f fInf γ τ 0 (fun _ ↦ 0) 0 / K)) ∧
      0 < γ_active ∧
      (∀ K : ℕ, (hK : 0 < K) →
        ∫ k : Fin (K + 1), ‖gradient fAvg (multiNodeIter f γ_active τ 0 (fun _ ↦ 0) k)‖ ^ 2
            ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
          192 / K * ((1 + B / τ) * C₂ + (1 : ℝ) ^ 2 * F₀ ^ 2 / τ ^ 2)) ∧
      (let b₀ : E := !₂[2, 0]; let b₁ : E := !₂[-2, 0]
       let g : Fin 2 → E → ℝ := ![fun x ↦ ‖x - b₀‖ ^ 2 / 2, fun x ↦ ‖x - b₁‖ ^ 2 / 2]
       let gAvg : E → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, g i x
       let x₀_inact : E := !₂[1, 0]; let τ_inact : ℝ := 10
       let B_inact := multiNodeMaxGradNorm two_pos g x₀_inact
       let η_inact := multiNodeEta two_pos g τ_inact x₀_inact
       let cη_inact := (2 * (1 - (1 - η_inact) * (1 - η_inact / 2)))⁻¹
       let D₀Sq_inact := (2 : ℝ)⁻¹ * ∑ i : Fin 2, max 0 (‖gradient (g i) x₀_inact‖ - τ_inact) ^ 2
       let F₀_inact := ((2 : ℝ)⁻¹ * ∑ i : Fin 2, g i x₀_inact) - fInf
       let G₀_inact :=
         Real.sqrt ((2 : ℝ)⁻¹ * ∑ i : Fin 2, (‖gradient (g i) x₀_inact‖ - τ_inact) ^ 2)
       let β₁_inact := 2 * ((1 - η_inact) ^ 2 * (1 + 2 / η_inact)) /
         (1 - (1 - η_inact) * (1 - η_inact / 2)) * (1 / 1 : ℝ) ^ 2
       let β₂_inact := F₀_inact + G₀_inact * τ_inact / (2 * Real.sqrt (2 * η_inact) * 1)
       let γ₂_inact := ((1 - 1 / Real.sqrt 2) / 1) / (1 + Real.sqrt (1 + 2 * β₁_inact))
       let γ₃_inact := if F₀_inact + G₀_inact = 0 then γ₂_inact
         else τ_inact ^ 2 / (16 * (1 : ℝ) ^ 2 * (Real.sqrt F₀_inact + Real.sqrt β₂_inact) ^ 2)
       let γ_inact := if B_inact ≤ τ_inact ∨ (B_inact - τ_inact) ^ 2 ≤ cη_inact * D₀Sq_inact
         then min γ₂_inact γ₃_inact
         else min (F₀_inact / ((B_inact - τ_inact) ^ 2 - cη_inact * D₀Sq_inact))
           (min γ₂_inact γ₃_inact)
       let C₂_inact := max (F₀_inact * max (1 : ℝ) 1) (B_inact ^ 2)
       B_inact = 3 ∧ B_inact ≤ τ_inact ∧ 0 < γ_inact ∧
         (∀ K : ℕ, (hK : 0 < K) →
           ∫ k : Fin (K + 1),
               ‖gradient gAvg (multiNodeIter g γ_inact τ_inact x₀_inact (fun _ ↦ 0) k)‖ ^ 2
               ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
             192 / K * ((1 + B_inact / τ_inact) * C₂_inact +
               (1 : ℝ) ^ 2 * F₀_inact ^ 2 / τ_inact ^ 2))) := by
  intro E a₀ a₁ f fAvg γ τ fInf B η cη D₀Sq F₀ G₀ β₁ β₂ γ₂ γ₃ γ_active C₂
  have hf₀_raw := hasLipschitzGrad_half_norm_sub_sq a₀
  have hf₁_raw := hasLipschitzGrad_half_norm_sub_sq a₁
  have hf₀ : TauCeti.HasLipschitzGrad 1 (f 0) (gradient (f 0)) := by
    rw [show gradient (f 0) = fun x : E ↦ x - a₀ from
      funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₀_raw)]
    exact hf₀_raw
  have hf₁ : TauCeti.HasLipschitzGrad 1 (f 1) (gradient (f 1)) := by
    rw [show gradient (f 1) = fun x : E ↦ x - a₁ from
      funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₁_raw)]
    exact hf₁_raw
  have hf_all : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (gradient (f i)) := fun i ↦ by
    fin_cases i <;> [exact hf₀; exact hf₁]
  have hfAvg := PaperLib.Optimization.hasLipschitzGrad_avg zero_le_one hf_all
  have ha₀_norm : ‖a₀‖ = 3 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [a₀]
  have ha₁_norm : ‖a₁‖ = 1 := by rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]; simp [a₁]
  have ha_diff : ‖a₀ - a₁‖ ^ 2 = 16 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    change ‖a₀.ofLp 0 - a₁.ofLp 0‖ ^ 2 + ‖a₀.ofLp 1 - a₁.ofLp 1‖ ^ 2 = 16
    simp [a₀, a₁]; norm_num
  have hlow : ∀ y : E, fInf ≤ fAvg y := fun y ↦ by
    have hpar : ‖y - a₀‖ ^ 2 + ‖y - a₁‖ ^ 2 =
        2 * ‖y - (2 : ℝ)⁻¹ • (a₀ + a₁)‖ ^ 2 + (2 : ℝ)⁻¹ * ‖a₀ - a₁‖ ^ 2 := by
      have h1 := norm_add_sq_real (y - a₀) (y - a₁)
      have h2 := norm_sub_sq_real (y - a₀) (y - a₁)
      rw [show (y - a₀) + (y - a₁) = (2 : ℝ) • (y - (2 : ℝ)⁻¹ • (a₀ + a₁)) by
        rw [smul_sub, smul_smul]; norm_num; module,
        norm_smul, Real.norm_of_nonneg zero_le_two] at h1
      rw [show (y - a₀) - (y - a₁) = -(a₀ - a₁) by module, norm_neg] at h2
      linarith
    have hf_eq : fAvg y = ‖y - (2 : ℝ)⁻¹ • (a₀ + a₁)‖ ^ 2 / 2 + 2 := by
      dsimp only [fAvg, f]; rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    rw [hf_eq]; linarith [sq_nonneg ‖y - (2 : ℝ)⁻¹ • (a₀ + a₁)‖]
  have hg0 : ‖gradient (f 0) 0‖ = 3 := by
    rw [show gradient (f 0) 0 = -a₀ by
        simpa [f] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₀_raw 0,
      norm_neg, ha₀_norm]
  have hg1 : ‖gradient (f 1) 0‖ = 1 := by
    rw [show gradient (f 1) 0 = -a₁ by
        simpa [f] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₁_raw 0,
      norm_neg, ha₁_norm]
  have hgAvg : ‖gradient fAvg 0‖ = 1 := by
    have hgrad : gradient fAvg 0 = (2 : ℝ)⁻¹ • ∑ i : Fin 2, gradient (f i) 0 :=
      PaperLib.Optimization.gradient_avg f
        (fun i ↦ PaperLib.Optimization.HasLipschitzGrad.differentiable (hf_all i) 0)
    rw [hgrad, Fin.sum_univ_two,
      show gradient (f 0) 0 = -a₀ by
        simpa [f] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₀_raw 0,
      show gradient (f 1) 0 = -a₁ by
        simpa [f] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hf₁_raw 0,
      PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    change Real.sqrt (‖(2 : ℝ)⁻¹ * (-a₀.ofLp 0 + -a₁.ofLp 0)‖ ^ 2 +
      ‖(2 : ℝ)⁻¹ * (-a₀.ofLp 1 + -a₁.ofLp 1)‖ ^ 2) = 1
    simp [a₀, a₁]; norm_num
  have hB : B = 3 := by
    dsimp only [B]; rw [multiNodeMaxGradNorm_def]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (hg0.symm.trans_le (by
        rw [← multiNodeMaxGradNorm_def]
        exact norm_grad_le_multiNodeMaxGradNorm two_pos f 0 0))
    fin_cases i <;> [exact hg0.le; exact hg1.le.trans (by norm_num)]
  have hη : η = 1 / 3 := by
    dsimp only [η]
    rw [multiNodeEta_of_lt two_pos (by change τ < B; rw [hB]; norm_num [τ]),
      show multiNodeMaxGradNorm two_pos f 0 = 3 from hB]
  have hF₀ : F₀ = 1 / 2 := by
    dsimp only [F₀]; rw [Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, zero_sub, norm_neg,
      ha₀_norm, ha₁_norm]
    norm_num [fInf]
  have hG₀ : G₀ = Real.sqrt 2 := by
    dsimp only [G₀]; rw [Fin.sum_univ_two, hg0, hg1]; norm_num [τ]
  have hB_exp : B ≤ τ ∨ (B - τ) ^ 2 ≤ cη * D₀Sq ∨ γ ≤ F₀ / ((B - τ) ^ 2 - cη * D₀Sq) := by
    right; right; dsimp only [cη, D₀Sq]; rw [hB, hη, hF₀, Fin.sum_univ_two, hg0, hg1]
    norm_num [γ, τ]
  have hγ_quad : γ ≤ ((1 - 1 / Real.sqrt 2) / 1) / (1 + Real.sqrt (1 + 2 *
      (2 * ((1 - multiNodeEta two_pos f τ 0) ^ 2 * (1 + 2 / multiNodeEta two_pos f τ 0)) /
        (1 - (1 - multiNodeEta two_pos f τ 0) * (1 - multiNodeEta two_pos f τ 0 / 2)) *
        (1 / 1) ^ 2))) := by
    change γ ≤ γ₂; dsimp only [γ₂, β₁]; rw [hη, show 2 * ((1 - (1 / 3 : ℝ)) ^ 2 *
      (1 + 2 / (1 / 3))) / (1 - (1 - (1 / 3)) * (1 - (1 / 3) / 2)) *
      ((1 : ℝ) / 1) ^ 2 = 14 by norm_num, div_one]
    have h43 : (4 : ℝ) / 3 ≤ Real.sqrt 2 := by rw [Real.le_sqrt' (by norm_num)]; norm_num
    have hsqrt2 : 1 / Real.sqrt 2 ≤ 3 / 4 :=
      (one_div_le_one_div_of_le (by norm_num) h43).trans (by norm_num)
    have hsqrt29 : Real.sqrt (1 + 2 * 14) ≤ 6 := by rw [Real.sqrt_le_iff]; norm_num
    have hdiv : ((1 : ℝ) / 4) / 7 ≤ (1 - 1 / Real.sqrt 2) / (1 + Real.sqrt (1 + 2 * 14)) :=
      (div_le_div_of_nonneg_right (by linarith) (by norm_num)).trans
        (div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith))
    exact (by norm_num [γ] : γ ≤ (1 / 4) / 7).trans hdiv
  have hγ_rad : F₀ + G₀ = 0 ∨ γ ≤ τ ^ 2 / (16 * (1 : ℝ) ^ 2 *
      (Real.sqrt F₀ + Real.sqrt β₂) ^ 2) := by
    right; dsimp only [β₂]; rw [hF₀, hG₀, hη, show Real.sqrt 2 * 1 / (2 * Real.sqrt (2 * (1 / 3)) *
      1) = Real.sqrt 3 / 2 by
      rw [show 2 * ((1 : ℝ) / 3) = 2 / 3 by ring, Real.sqrt_div zero_le_two]
      field_simp [(Real.sqrt_pos.2 two_pos).ne']]
    have hs12 : Real.sqrt (1 / 2 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; norm_num
    have hs3 : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hs_sum : Real.sqrt (1 / 2 + Real.sqrt 3 / 2) ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; exact ⟨by norm_num, by linarith⟩
    have hsum_pos : 0 < Real.sqrt (1 / 2) + Real.sqrt (1 / 2 + Real.sqrt 3 / 2) := by positivity
    have hdiv := one_div_le_one_div_of_le (by positivity : 0 < 16 * (Real.sqrt (1 / 2) +
      Real.sqrt (1 / 2 + Real.sqrt 3 / 2)) ^ 2) (by nlinarith : 16 * (Real.sqrt (1 / 2) +
      Real.sqrt (1 / 2 + Real.sqrt 3 / 2)) ^ 2 ≤ 16 * (5 / 2 : ℝ) ^ 2)
    dsimp only [τ]; rw [one_pow, mul_one]
    exact (by norm_num [γ] : γ ≤ 1 / (16 * (5 / 2) ^ 2)).trans hdiv
  have hB_cond :
      B ≤ τ ∨ γ * (B - τ) ^ 2 ≤ multiNodeLyapunov two_pos f fInf γ τ 0 (fun _ ↦ 0) 0 := by
    right; rw [multiNodeLyapunov_zero, show multiNodeEta two_pos f τ 0 = 1 / 3 from hη,
      multiNodeLyapunovCoeff_def]
    have hc0 : clip τ (gradient (f 0) 0) = (1 / 3 : ℝ) • gradient (f 0) 0 := by
      rw [clip_of_lt_norm (by rw [hg0]; norm_num [τ]), hg0]
    have hc1 : clip τ (gradient (f 1) 0) = gradient (f 1) 0 :=
      clip_of_norm_le (by rw [hg1])
    have herr_eq : ∑ i : Fin 2,
        ‖gradient (f i) 0 - ((0 : E) + clip τ (gradient (f i) 0 - 0))‖ ^ 2 = 4 := by
      rw [Fin.sum_univ_two]; simp only [sub_zero, zero_add]; rw [hc0, hc1]
      rw [sub_self, norm_zero, zero_pow two_ne_zero, add_zero,
        show gradient (f 0) 0 - (1 / 3 : ℝ) • gradient (f 0) 0 =
          (2 / 3 : ℝ) • gradient (f 0) 0 by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), hg0]
      norm_num
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num, herr_eq,
      show (2⁻¹ * ∑ i : Fin 2, f i 0) - fInf = 1 / 2 from hF₀, hB]; norm_num [γ, τ]
  have hcomp_act : ∀ K : ℕ, (hK : 0 < K) → 0 < γ_active ∧
      ∫ k : Fin (K + 1), ‖gradient fAvg (multiNodeIter f γ_active τ 0 (fun _ ↦ 0) k)‖ ^ 2
          ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
        192 / K * ((1 + B / τ) * C₂ + (1 : ℝ) ^ 2 * F₀ ^ 2 / τ ^ 2) := fun K hK ↦ by
    have hc := multiNodeClip21_complexity two_pos zero_lt_one zero_lt_one zero_lt_one hf_all
      (fun _ ↦ le_rfl) hfAvg hlow 0 (Or.inl (by change 0 < F₀; rw [hF₀]; norm_num)) hK
    exact ⟨hc.1, hc.2.2⟩
  have hcomp_inact :
      let b₀ : E := !₂[2, 0]; let b₁ : E := !₂[-2, 0]
      let g : Fin 2 → E → ℝ := ![fun x ↦ ‖x - b₀‖ ^ 2 / 2, fun x ↦ ‖x - b₁‖ ^ 2 / 2]
      let gAvg : E → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, g i x
      let x₀_inact : E := !₂[1, 0]; let τ_inact : ℝ := 10
      let B_inact := multiNodeMaxGradNorm two_pos g x₀_inact
      let η_inact := multiNodeEta two_pos g τ_inact x₀_inact
      let cη_inact := (2 * (1 - (1 - η_inact) * (1 - η_inact / 2)))⁻¹
      let D₀Sq_inact := (2 : ℝ)⁻¹ * ∑ i : Fin 2, max 0 (‖gradient (g i) x₀_inact‖ - τ_inact) ^ 2
      let F₀_inact := ((2 : ℝ)⁻¹ * ∑ i : Fin 2, g i x₀_inact) - fInf
      let G₀_inact := Real.sqrt ((2 : ℝ)⁻¹ * ∑ i : Fin 2, (‖gradient (g i) x₀_inact‖ - τ_inact) ^ 2)
      let β₁_inact := 2 * ((1 - η_inact) ^ 2 * (1 + 2 / η_inact)) /
        (1 - (1 - η_inact) * (1 - η_inact / 2)) * (1 / 1 : ℝ) ^ 2
      let β₂_inact := F₀_inact + G₀_inact * τ_inact / (2 * Real.sqrt (2 * η_inact) * 1)
      let γ₂_inact := ((1 - 1 / Real.sqrt 2) / 1) / (1 + Real.sqrt (1 + 2 * β₁_inact))
      let γ₃_inact := if F₀_inact + G₀_inact = 0 then γ₂_inact
        else τ_inact ^ 2 / (16 * (1 : ℝ) ^ 2 * (Real.sqrt F₀_inact + Real.sqrt β₂_inact) ^ 2)
      let γ_inact := if B_inact ≤ τ_inact ∨ (B_inact - τ_inact) ^ 2 ≤ cη_inact * D₀Sq_inact
        then min γ₂_inact γ₃_inact
        else min (F₀_inact / ((B_inact - τ_inact) ^ 2 - cη_inact * D₀Sq_inact))
          (min γ₂_inact γ₃_inact)
      let C₂_inact := max (F₀_inact * max (1 : ℝ) 1) (B_inact ^ 2)
      B_inact = 3 ∧ B_inact ≤ τ_inact ∧ 0 < γ_inact ∧
        (∀ K : ℕ, (hK : 0 < K) →
          ∫ k : Fin (K + 1),
              ‖gradient gAvg (multiNodeIter g γ_inact τ_inact x₀_inact (fun _ ↦ 0) k)‖ ^ 2
              ∂(uniformFinPMF (K + 1) (Nat.succ_pos K)).toMeasure ≤
            192 / K * ((1 + B_inact / τ_inact) * C₂_inact +
              (1 : ℝ) ^ 2 * F₀_inact ^ 2 / τ_inact ^ 2)) := by
    intro b₀ b₁ g gAvg x₀_inact τ_inact B_inact η_inact cη_inact D₀Sq_inact F₀_inact G₀_inact
      β₁_inact β₂_inact γ₂_inact γ₃_inact γ_inact C₂_inact
    have hb₀_raw := hasLipschitzGrad_half_norm_sub_sq b₀
    have hb₁_raw := hasLipschitzGrad_half_norm_sub_sq b₁
    have hg₀ : TauCeti.HasLipschitzGrad 1 (g 0) (gradient (g 0)) := by
      rw [show gradient (g 0) = fun x : E ↦ x - b₀ from
        funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hb₀_raw)]
      exact hb₀_raw
    have hg₁ : TauCeti.HasLipschitzGrad 1 (g 1) (gradient (g 1)) := by
      rw [show gradient (g 1) = fun x : E ↦ x - b₁ from
        funext (PaperLib.Optimization.HasLipschitzGrad.gradient_eq hb₁_raw)]
      exact hb₁_raw
    have hg_all : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (g i) (gradient (g i)) := fun i ↦ by
      fin_cases i <;> [exact hg₀; exact hg₁]
    have hgAvg := PaperLib.Optimization.hasLipschitzGrad_avg zero_le_one hg_all
    have hb_diff : ‖b₀ - b₁‖ ^ 2 = 16 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      change ‖b₀.ofLp 0 - b₁.ofLp 0‖ ^ 2 + ‖b₀.ofLp 1 - b₁.ofLp 1‖ ^ 2 = 16
      simp [b₀, b₁]; norm_num
    have hlow_g : ∀ y : E, fInf ≤ gAvg y := fun y ↦ by
      have hpar : ‖y - b₀‖ ^ 2 + ‖y - b₁‖ ^ 2 =
          2 * ‖y - (2 : ℝ)⁻¹ • (b₀ + b₁)‖ ^ 2 + (2 : ℝ)⁻¹ * ‖b₀ - b₁‖ ^ 2 := by
        have h1 := norm_add_sq_real (y - b₀) (y - b₁)
        have h2 := norm_sub_sq_real (y - b₀) (y - b₁)
        rw [show (y - b₀) + (y - b₁) = (2 : ℝ) • (y - (2 : ℝ)⁻¹ • (b₀ + b₁)) by
          rw [smul_sub, smul_smul]; norm_num; module,
          norm_smul, Real.norm_of_nonneg zero_le_two] at h1
        rw [show (y - b₀) - (y - b₁) = -(b₀ - b₁) by module, norm_neg] at h2
        linarith
      have hg_eq : gAvg y = ‖y - (2 : ℝ)⁻¹ • (b₀ + b₁)‖ ^ 2 / 2 + 2 := by
        dsimp only [gAvg, g]; rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
      rw [hg_eq]; linarith [sq_nonneg ‖y - (2 : ℝ)⁻¹ • (b₀ + b₁)‖]
    have hng0 : ‖gradient (g 0) x₀_inact‖ = 1 := by
      rw [show gradient (g 0) x₀_inact = x₀_inact - b₀ from
          by simpa [g] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hb₀_raw x₀_inact,
        PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      change Real.sqrt (‖x₀_inact.ofLp 0 - b₀.ofLp 0‖ ^ 2 +
        ‖x₀_inact.ofLp 1 - b₀.ofLp 1‖ ^ 2) = 1
      simp [x₀_inact, b₀]; norm_num
    have hng1 : ‖gradient (g 1) x₀_inact‖ = 3 := by
      rw [show gradient (g 1) x₀_inact = x₀_inact - b₁ from
          by simpa [g] using PaperLib.Optimization.HasLipschitzGrad.gradient_eq hb₁_raw x₀_inact,
        PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      change Real.sqrt (‖x₀_inact.ofLp 0 - b₁.ofLp 0‖ ^ 2 +
        ‖x₀_inact.ofLp 1 - b₁.ofLp 1‖ ^ 2) = 3
      have h9 : ‖x₀_inact.ofLp 0 - b₁.ofLp 0‖ ^ 2 +
          ‖x₀_inact.ofLp 1 - b₁.ofLp 1‖ ^ 2 = 3 ^ 2 := by
        simp [x₀_inact, b₁]; norm_num
      rw [h9, Real.sqrt_sq (by norm_num)]
    have hB_inact : B_inact = 3 := by
      dsimp only [B_inact]; rw [multiNodeMaxGradNorm_def]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
        (hng1.symm.trans_le (by
          rw [← multiNodeMaxGradNorm_def]
          exact norm_grad_le_multiNodeMaxGradNorm two_pos g x₀_inact 1))
      fin_cases i <;> [exact hng0.le.trans (by norm_num); exact hng1.le]
    have hB_le : B_inact ≤ τ_inact := by rw [hB_inact]; norm_num [τ_inact]
    have hc_in := fun (K : ℕ) (hK : 0 < K) ↦
      multiNodeClip21_complexity two_pos (by norm_num [τ_inact]) zero_lt_one zero_lt_one hg_all
        (fun _ ↦ le_rfl) hgAvg hlow_g x₀_inact (Or.inr (Or.inl hB_le)) hK
    exact ⟨hB_inact, hB_le, (hc_in 1 Nat.one_pos).1, fun K hK ↦ (hc_in K hK).2.2⟩
  refine ⟨hf₀, hf₁, hfAvg, hlow, hg0, hg1, hgAvg,
    fun k ↦ multiNodeClip21_descent_explicit two_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num [γ]) hf_all (fun _ ↦ le_rfl) hfAvg hlow 0 hB_exp hγ_quad hγ_rad k,
    fun k ↦ multiNodeClip21_inactive_of_norm_le two_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num [γ]) hf_all (fun _ ↦ le_rfl) hfAvg hlow 0 hB_cond hγ_quad hγ_rad 1
      (by rw [hg1]) k,
    fun k hk ↦ multiNodeClip21_inactive_of_le_steps two_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num [γ]) hf_all (fun _ ↦ le_rfl) hfAvg hlow 0 hB_cond hγ_quad hγ_rad 0
      (by rw [hg0]; norm_num [τ])
      (calc 2 / τ * (‖gradient (f 0) 0‖ - τ) + 1 = 5 := by rw [hg0]; norm_num [τ]
        _ ≤ (k : ℝ) := hk),
    fun K hK ↦ (multiNodeClip21_convergence_succ two_pos zero_lt_one zero_lt_one zero_lt_one
      (by norm_num [γ]) hf_all (fun _ ↦ le_rfl) hfAvg hlow 0 hB_cond hγ_quad hγ_rad hK).2,
    (hcomp_act 1 Nat.one_pos).1, fun K hK ↦ (hcomp_act K hK).2, hcomp_inact⟩

end MultiNodeNonVacuity

end Papers.arxiv_2305_18929

end

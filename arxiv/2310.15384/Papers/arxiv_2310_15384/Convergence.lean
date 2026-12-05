module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Tatiana Tatarenko and Angelia Nedić,
"Accelerating Distributed Nash Equilibrium Seeking", arXiv:2310.15384 (v1),
https://arxiv.org/abs/2310.15384. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import «Papers».arxiv_2310_15384.ThreePointPotential

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Geometric Convergence and Explicit Complexity Rate of the Accelerated Direct Method

This module formalizes Theorem 1 (`\label{th:main}`, `\label{eq:g}`, Eqs. (17)–(21)), Appendix
items 1–2, and Corollary 1 (`\label{cor:results}`) of Tatiana Tatarenko and Angelia Nedić,
*"Accelerating Distributed Nash Equilibrium Seeking"* (`arXiv:2310.15384v1`), together with an
end-to-end non-degenerate two-player witness jointly satisfying every hypothesis of Theorem 1 and
Corollary 1.

## Main declarations

- `Papers.«arxiv-2310.15384».admStepBound1`, `Papers.«arxiv-2310.15384».admStepBound2`,
  `Papers.«arxiv-2310.15384».admStepBound3`, `Papers.«arxiv-2310.15384».admStepBound4`: the four
  step-size thresholds $g_1, g_2, g_3, g_4$ in Theorem 1 (`\label{eq:g}`).
- `Papers.«arxiv-2310.15384».admRateEps`, `Papers.«arxiv-2310.15384».admEta`: the geometric
  acceleration rate parameter $\epsilon(\alpha)$ and auxiliary parameter $\eta(\alpha)$.
- `Papers.«arxiv-2310.15384».admRateEps_eq_zero_of_eq_stepBound3`: exact boundary identity
  $\epsilon(g_3) = 0$ when $\mu \le L$ and $1 \le n$.
- `Papers.«arxiv-2310.15384».adm_geometric_convergence`,
  `Papers.«arxiv-2310.15384».adm_geometric_convergence_of_isGlobal`,
  `Papers.«arxiv-2310.15384».adm_convergence_le_stepBound3`: Theorem 1 (`\label{th:main}`), proving
  geometric convergence of Algorithm 1 to the consensus Nash equilibrium $\mathbf{x}^*$.
- `Papers.«arxiv-2310.15384».adm_explicit_rate_corollary`: Corollary 1 (`\label{cor:results}`),
  establishing the $O(\exp(-c k / (\gamma^2 n^2)))$ convergence rate for $\alpha = c_\alpha \mu /
  (L^2 n)$ with $\gamma = L / \mu \ge 1$.
- `Papers.«arxiv-2310.15384».adm_skewQuadraticCost_lazyTwoMatrix_witness`: concrete non-degenerate
  two-player witness verifying joint satisfiability of all hypotheses of Theorem 1 and Corollary 1.

## Source correspondence

Anchored to `root.tex` (`arXiv:2310.15384v1`):

- `\label{th:main}` and `\label{eq:g}` (Theorem 1, lines 626–704, Eqs. (17)–(21), and Appendix
  lines 727–781): `Papers.«arxiv-2310.15384».admStepBound1`,
  `Papers.«arxiv-2310.15384».admStepBound2`, `Papers.«arxiv-2310.15384».admStepBound3`,
  `Papers.«arxiv-2310.15384».admStepBound4`, `Papers.«arxiv-2310.15384».admRateEps`,
  `Papers.«arxiv-2310.15384».admEta`,
  `Papers.«arxiv-2310.15384».admRateEps_eq_zero_of_eq_stepBound3`,
  `Papers.«arxiv-2310.15384».adm_geometric_convergence`,
  `Papers.«arxiv-2310.15384».adm_geometric_convergence_of_isGlobal`,
  `Papers.«arxiv-2310.15384».adm_convergence_le_stepBound3`.
- `\label{cor:results}` (Corollary 1, lines 706–708):
  `Papers.«arxiv-2310.15384».adm_explicit_rate_corollary`.

## Formalization notes

See `README.md#formalization-notes` for:
1. The strict inequality $\alpha < g_3$ needed for strict positivity $\epsilon(\alpha) > 0$ (as
   used at line 673 of the proof; at the boundary $\alpha = g_3$ one has $\epsilon(g_3) = 0$).
2. The sign typo in the intermediate display of Appendix item 1 (lines 739–740).
-/

@[expose] public section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius
open GameTheory

namespace Papers.arxiv_2310_15384

/-! ### 1. Step-Size Thresholds $g_1, g_2, g_3, g_4$ and Acceleration Rate $\epsilon(\alpha)$ -/

section StepSizeParameters

/-- First step-size threshold
$g_1 = \frac{n\mu(1-\sigma^2)}{4(\mu + 2nL)^2(1 + \|W - I\|^2)}$ in Theorem 1. -/
noncomputable def admStepBound1 (n : ℕ) (μ L σ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  n * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * (1 + ‖W - 1‖ ^ 2))

/-- Definitional unfolding of `admStepBound1`. -/
theorem admStepBound1_def (n : ℕ) (μ L σ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    admStepBound1 n μ L σ W =
      n * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * (1 + ‖W - 1‖ ^ 2)) :=
  rfl

/-- Second step-size threshold $g_2 = \frac{n(1 + \|W - I\|^2)}{2\mu}$ in Theorem 1. -/
noncomputable def admStepBound2 (n : ℕ) (μ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  n * (1 + ‖W - 1‖ ^ 2) / (2 * μ)

/-- Definitional unfolding of `admStepBound2`. -/
theorem admStepBound2_def (n : ℕ) (μ : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    admStepBound2 n μ W = n * (1 + ‖W - 1‖ ^ 2) / (2 * μ) :=
  rfl

/-- Third step-size threshold
$g_3 = \frac{\mu n (1 + \|W - I\|^2)}{\mu^2 + L^2(1 + \|W - I\|^2)^2 n^2}$ in Theorem 1. -/
noncomputable def admStepBound3 (n : ℕ) (μ L : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  μ * n * (1 + ‖W - 1‖ ^ 2) / (μ ^ 2 + L ^ 2 * (1 + ‖W - 1‖ ^ 2) ^ 2 * (n : ℝ) ^ 2)

/-- Definitional unfolding of `admStepBound3`. -/
theorem admStepBound3_def (n : ℕ) (μ L : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    admStepBound3 n μ L W =
      μ * n * (1 + ‖W - 1‖ ^ 2) / (μ ^ 2 + L ^ 2 * (1 + ‖W - 1‖ ^ 2) ^ 2 * (n : ℝ) ^ 2) :=
  rfl

/-- Fourth step-size threshold
$g_4 = \frac{\mu}{\sqrt{4L^2\mu^2 + 16(L\mu + 2nL^2)^2}}$ in Theorem 1. -/
noncomputable def admStepBound4 (n : ℕ) (μ L : ℝ) : ℝ :=
  μ / Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2)

/-- Definitional unfolding of `admStepBound4`. -/
theorem admStepBound4_def (n : ℕ) (μ L : ℝ) :
    admStepBound4 n μ L =
      μ / Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2) :=
  rfl

/-- Geometric convergence rate excess
$\epsilon(\alpha) = \frac{2\mu\alpha/n - (1 + \|W - I\|^2)(1 - \sqrt{1 - 4L^2\alpha^2})}
{2 + \|W - I\|^2(1 - \sqrt{1 - 4L^2\alpha^2})}$ in Theorem 1. -/
noncomputable def admRateEps (n : ℕ) (μ L : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) : ℝ :=
  (2 * μ * α / n - (1 + ‖W - 1‖ ^ 2) * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) /
    (2 + ‖W - 1‖ ^ 2 * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)))

/-- Definitional unfolding of `admRateEps`. -/
theorem admRateEps_def (n : ℕ) (μ L : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    admRateEps n μ L W α =
      (2 * μ * α / n - (1 + ‖W - 1‖ ^ 2) * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) /
        (2 + ‖W - 1‖ ^ 2 * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2))) :=
  rfl

/-- Auxiliary parameter $\eta(\alpha) = \frac{1 - \sqrt{1 - 4L^2\alpha^2}}{2}$ in the proof of
Theorem 1. -/
noncomputable def admEta (L α : ℝ) : ℝ :=
  (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2

/-- Definitional unfolding of `admEta`. -/
theorem admEta_def (L α : ℝ) :
    admEta L α = (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2 :=
  rfl

end StepSizeParameters

/-! ### 2. Analytic Parameter Bounds for Theorem 1 -/

section ParameterBounds

private lemma admStepBound4_bounds {n : ℕ} [NeZero n] {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    admStepBound4 n μ L < 1 / (2 * L) ∧
      admStepBound4 n μ L ≤ μ / (4 * (L * μ + 2 * n * L ^ 2)) ∧
      admStepBound4 n μ L ≤ Real.sqrt 3 / (4 * L) ∧
      admStepBound4 n μ L ≤ Real.sqrt 7 / (8 * L) := by
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set S := 4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2
  have hS_pos : 0 < S := by positivity
  have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hS_pos
  have h1 : 2 * L * μ < Real.sqrt S := by
    have hsq : (2 * L * μ) ^ 2 < S := by
      dsimp only [S]
      have : 0 < 16 * (L * μ + 2 * n * L ^ 2) ^ 2 := by positivity
      linarith [show (2 * L * μ) ^ 2 = 4 * L ^ 2 * μ ^ 2 by ring]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * L * μ)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have h2 : 4 * (L * μ + 2 * n * L ^ 2) < Real.sqrt S := by
    have hsq : (4 * (L * μ + 2 * n * L ^ 2)) ^ 2 < S := by
      dsimp only [S]
      have : 0 < 4 * L ^ 2 * μ ^ 2 := by positivity
      linarith [show (4 * (L * μ + 2 * n * L ^ 2)) ^ 2 = 16 * (L * μ + 2 * n * L ^ 2) ^ 2 by ring]
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * (L * μ + 2 * n * L ^ 2))]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  have h20 : 20 * L ^ 2 * μ ^ 2 ≤ S := by
    dsimp only [S]
    have hge : L * μ ≤ L * μ + 2 * n * L ^ 2 := by nlinarith
    have hsq_ge : (L * μ) ^ 2 ≤ (L * μ + 2 * n * L ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hge 2
    nlinarith
  have h_b1 : admStepBound4 n μ L < 1 / (2 * L) := by
    rw [admStepBound4_def, div_lt_div_iff₀ hsqrtS_pos (by positivity)]
    nlinarith
  have h_b2 : admStepBound4 n μ L ≤ μ / (4 * (L * μ + 2 * n * L ^ 2)) := by
    rw [admStepBound4_def, div_le_div_iff₀ hsqrtS_pos (by positivity)]
    nlinarith
  have h_b4 : admStepBound4 n μ L ≤ Real.sqrt 7 / (8 * L) := by
    rw [admStepBound4_def, div_le_div_iff₀ hsqrtS_pos (by positivity)]
    have hsq : (μ * (8 * L)) ^ 2 ≤ (Real.sqrt 7 * Real.sqrt S) ^ 2 := by
      calc (μ * (8 * L)) ^ 2 = 64 * L ^ 2 * μ ^ 2 := by ring
        _ ≤ 7 * S := by nlinarith
        _ = (Real.sqrt 7 * Real.sqrt S) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7), Real.sq_sqrt hS_pos.le]
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  have h_b3 : admStepBound4 n μ L ≤ Real.sqrt 3 / (4 * L) := by
    refine h_b4.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (Real.sqrt 7 * (4 * L)) ^ 2 ≤ (Real.sqrt 3 * (8 * L)) ^ 2 := by
      calc (Real.sqrt 7 * (4 * L)) ^ 2
          = Real.sqrt 7 ^ 2 * (4 * L) ^ 2 := mul_pow _ _ _
        _ = 112 * L ^ 2 := by rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)]; ring
        _ ≤ 192 * L ^ 2 := by nlinarith [sq_pos_of_pos hL]
        _ = Real.sqrt 3 ^ 2 * (8 * L) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; ring
        _ = (Real.sqrt 3 * (8 * L)) ^ 2 := (mul_pow _ _ _).symm
    exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq
  exact ⟨h_b1, h_b2, h_b3, h_b4⟩

private lemma admEta_props {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (hα_lt : α < 1 / (2 * L)) :
    0 < admEta L α ∧ admEta L α < 1 / 2 ∧
      admEta L α * (1 - admEta L α) = L ^ 2 * α ^ 2 := by
  have h2Lα : 2 * L * α < 1 := (lt_div_iff₀' (by positivity)).mp hα_lt
  have h4_lt : 4 * L ^ 2 * α ^ 2 < 1 := by nlinarith [mul_pos hL hα]
  have hdisc_pos : 0 < 1 - 4 * L ^ 2 * α ^ 2 := sub_pos.mpr h4_lt
  have hsqrt_pos : 0 < Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := Real.sqrt_pos.mpr hdisc_pos
  have hsqrt_lt : Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) < 1 := by
    conv_rhs => rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hdisc_pos.le (by nlinarith [sq_pos_of_pos (mul_pos hL hα)])
  refine ⟨?_, ?_, ?_⟩
  · rw [admEta_def]; linarith
  · rw [admEta_def]; linarith
  · rw [admEta_def]
    have hsq : Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) ^ 2 = 1 - 4 * L ^ 2 * α ^ 2 :=
      Real.sq_sqrt hdisc_pos.le
    calc ((1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2) *
          (1 - (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2)
        = (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) ^ 2) / 4 := by ring
      _ = L ^ 2 * α ^ 2 := by rw [hsq]; ring

private lemma potentialA2_and_tail_bounds {n : ℕ} [NeZero n] {μ L α : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hα : 0 < α) (hα4 : α ≤ admStepBound4 n μ L) :
    1 / 8 ≤ potentialA2 n (admEta L α) μ L α ∧
      L ^ 2 * α ^ 2 / (2 * (1 - admEta L α)) ≤ 1 / 16 := by
  obtain ⟨hb1, hb2, hb3, hb4⟩ := admStepBound4_bounds (n := n) hμ hL
  obtain ⟨_, hη_lt, _⟩ := admEta_props hL hα (hα4.trans_lt hb1)
  have hα_b2 : α ≤ μ / (4 * (L * μ + 2 * n * L ^ 2)) := hα4.trans hb2
  have hα_b3 : α ≤ Real.sqrt 3 / (4 * L) := hα4.trans hb3
  have hα_b4 : α ≤ Real.sqrt 7 / (8 * L) := hα4.trans hb4
  have h_lin : 8 * (L + 2 * n * L ^ 2 / μ) * α ≤ 2 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 4 * (L * μ + 2 * n * L ^ 2))).mp hα_b2
    have hid : 8 * (L + 2 * n * L ^ 2 / μ) * α * μ =
        2 * (α * (4 * (L * μ + 2 * n * L ^ 2))) := by
      field_simp [hμ.ne']
      ring
    nlinarith
  have h4Lα3 : 4 * L * α ≤ Real.sqrt 3 := (le_div_iff₀' (by positivity)).mp hα_b3
  have hdisc_ge3 : 1 / 4 ≤ 1 - 4 * L ^ 2 * α ^ 2 := by
    have hsq : (4 * L * α) ^ 2 ≤ 3 := by
      have := pow_le_pow_left₀ (by positivity) h4Lα3 2
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
    nlinarith
  have hsqrt_ge_half : 1 / 2 ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    have : Real.sqrt (1 / 4) ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) :=
      Real.sqrt_le_sqrt hdisc_ge3
    have hquarter : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have ha2 : 1 / 8 ≤ potentialA2 n (admEta L α) μ L α := by
    rw [potentialA2_def, admEta_def]
    linarith
  have h8Lα7 : 8 * L * α ≤ Real.sqrt 7 := (le_div_iff₀' (by positivity)).mp hα_b4
  have h64_le7 : 64 * L ^ 2 * α ^ 2 ≤ 7 := by
    have hsq : (8 * L * α) ^ 2 ≤ 7 := by
      have := pow_le_pow_left₀ (by positivity) h8Lα7 2
      rwa [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 7)] at this
    linarith [show (8 * L * α) ^ 2 = 64 * L ^ 2 * α ^ 2 by ring]
  have hdisc_ge7 : 9 / 16 ≤ 1 - 4 * L ^ 2 * α ^ 2 := by linarith
  have hsqrt_ge_three_quarters : 3 / 4 ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    have : Real.sqrt (9 / 16) ≤ Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) :=
      Real.sqrt_le_sqrt hdisc_ge7
    have h916 : Real.sqrt (9 / 16) = 3 / 4 := by
      rw [show (9 / 16 : ℝ) = (3 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have h1mη_pos : 0 < 1 - admEta L α := by linarith
  have htail : L ^ 2 * α ^ 2 / (2 * (1 - admEta L α)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), admEta_def]
    have h16_le : L ^ 2 * α ^ 2 * 16 ≤ 7 / 4 := by linarith
    linarith
  exact ⟨ha2, htail⟩

private lemma admEta_rel_stepBound3 {n : ℕ} [NeZero n] {μ L : ℝ}
    (W : Matrix (Fin n) (Fin n) ℝ) {α : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hα : 0 < α) (hα_lt_half : α < 1 / (2 * L))
    (hα2 : α ≤ admStepBound2 n μ W) :
    (α < admStepBound3 n μ L W →
        admEta L α < μ * α / (n * (1 + ‖W - 1‖ ^ 2))) ∧
      (α = admStepBound3 n μ L W → μ ≤ L →
        admEta L α = μ * α / (n * (1 + ‖W - 1‖ ^ 2))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  set D := 1 + ‖W - 1‖ ^ 2
  have hD_ge1 : 1 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  have hD_pos : 0 < D := by linarith
  set B := μ * α / (n * D)
  have hB_pos : 0 < B := by positivity
  have h2B_le1 : 2 * B ≤ 1 := by
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hα2
    dsimp only [B, D]
    rw [mul_div_assoc', div_le_one (by positivity : 0 < n * D)]
    nlinarith
  have hdisc_pos : 0 < 1 - 4 * L ^ 2 * α ^ 2 := by
    have h2Lα : 2 * L * α < 1 := (lt_div_iff₀' (by positivity)).mp hα_lt_half
    nlinarith [mul_pos hL hα]
  refine ⟨fun hα3 ↦ ?_, fun hα3_eq hμL ↦ ?_⟩
  · have hquad_lt : B ^ 2 + L ^ 2 * α ^ 2 < B := by
      have hmul := (lt_div_iff₀ (by positivity : 0 < μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)).mp hα3
      have hdiv_pos : 0 < (n * D) ^ 2 := by positivity
      have h_id : (B - (B ^ 2 + L ^ 2 * α ^ 2)) * (n * D) ^ 2 =
          α * (μ * n * D - α * (μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)) := by
        dsimp only [B]
        field_simp [hn_pos.ne', hD_pos.ne']
      have hpos : 0 < (B - (B ^ 2 + L ^ 2 * α ^ 2)) * (n * D) ^ 2 := by
        rw [h_id]
        exact mul_pos hα (sub_pos.mpr hmul)
      linarith [pos_of_mul_pos_left hpos hdiv_pos.le]
    have hsq_lt : (1 - 2 * B) ^ 2 < 1 - 4 * L ^ 2 * α ^ 2 := by nlinarith
    have h1m2B_lt : 1 - 2 * B < Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ 1 - 2 * B)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    rw [admEta_def]
    linarith
  · have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
    have h1m2B_nonneg : 0 ≤ 1 - 2 * B := by linarith
    have hquad_eq : B ^ 2 + L ^ 2 * α ^ 2 = B := by
      have h_id : (B - (B ^ 2 + L ^ 2 * α ^ 2)) * (n * D) ^ 2 =
          α * (μ * n * D - α * (μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)) := by
        dsimp only [B]
        field_simp [hn_pos.ne', hD_pos.ne']
      have hzero : α * (μ * n * D - α * (μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)) = 0 := by
        rw [hα3_eq, admStepBound3_def]
        dsimp only [D]
        field_simp [show μ ^ 2 + L ^ 2 * (1 + ‖W - 1‖ ^ 2) ^ 2 * (n : ℝ) ^ 2 ≠ 0 by positivity]
        ring
      rw [hzero] at h_id
      have hfac := (mul_eq_zero.mp h_id).resolve_right (by positivity)
      linarith
    have hsq_eq : (1 - 2 * B) ^ 2 = 1 - 4 * L ^ 2 * α ^ 2 := by nlinarith
    have h1m2B_eq : 1 - 2 * B = Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
      rw [← hsq_eq, Real.sqrt_sq h1m2B_nonneg]
    rw [admEta_def]
    linarith

/-- At the boundary $\alpha = g_3$ (with $0 < g_3 < 1/(2L)$, $g_3 \le g_2$, and $\mu \le L$), the
rate excess vanishes identically: `admRateEps n μ L W (admStepBound3 n μ L W) = 0`. -/
theorem admRateEps_eq_zero_of_eq_stepBound3 {n : ℕ} [NeZero n] {μ L : ℝ}
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hμ : 0 < μ) (hμL : μ ≤ L) (h3_lt : admStepBound3 n μ L W < 1 / (2 * L))
    (h3_le2 : admStepBound3 n μ L W ≤ admStepBound2 n μ W) :
    admRateEps n μ L W (admStepBound3 n μ L W) = 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hL : 0 < L := hμ.trans_le hμL
  have h3_pos : 0 < admStepBound3 n μ L W := by
    rw [admStepBound3_def]
    positivity
  have hη_eq := (admEta_rel_stepBound3 W hμ hL h3_pos h3_lt h3_le2).2 rfl hμL
  set g3 := admStepBound3 n μ L W
  set D := 1 + ‖W - 1‖ ^ 2
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hnum :
      2 * μ * g3 / n - D * (1 - Real.sqrt (1 - 4 * L ^ 2 * g3 ^ 2)) = 0 := by
    have h1 : (1 - Real.sqrt (1 - 4 * L ^ 2 * g3 ^ 2)) / 2 = μ * g3 / (n * D) := by
      simpa [admEta_def, D] using hη_eq
    have h2 : 1 - Real.sqrt (1 - 4 * L ^ 2 * g3 ^ 2) = 2 * (μ * g3 / (n * D)) := by linarith
    rw [h2]
    field_simp [hn_pos.ne', hD_pos.ne']
    ring
  rw [admRateEps_def]
  change (2 * μ * g3 / n - D * (1 - Real.sqrt (1 - 4 * L ^ 2 * g3 ^ 2))) /
    (2 + ‖W - 1‖ ^ 2 * (1 - Real.sqrt (1 - 4 * L ^ 2 * g3 ^ 2))) = 0
  rw [hnum, zero_div]

private lemma potential_ratio_le {n : ℕ} [NeZero n] {μ L σ α : ℝ}
    {W : Matrix (Fin n) (Fin n) ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hσ_nonneg : 0 ≤ σ) (hσ_lt : σ < 1)
    (hα : 0 < α) (hα1 : α ≤ admStepBound1 n μ L σ W) (hα4 : α ≤ admStepBound4 n μ L) :
    potentialA1 n (admEta L α) μ α / potentialB1 W (admEta L α) ≤
      potentialA2 n (admEta L α) μ L α / potentialB2 W (admEta L α) σ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨hb1, _, _, _⟩ := admStepBound4_bounds (n := n) hμ hL
  obtain ⟨hη_pos, hη_ltHalf, _⟩ := admEta_props hL hα (hα4.trans_lt hb1)
  set η := admEta L α
  set K := ‖W - 1‖ ^ 2
  have hK_nonneg : 0 ≤ K := sq_nonneg _
  have hD_pos : 0 < 1 + K := by linarith
  have h1mσ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
  have h1mη_gt_half : 1 / 2 < 1 - η := by linarith
  have h1mη_pos : 0 < 1 - η := by linarith
  have hb1_pos : 0 < potentialB1 W η := by
    rw [potentialB1_def]
    change 0 < (1 + η * K) / 2
    positivity
  have hb2_pos : 0 < potentialB2 W η σ := by
    rw [potentialB2_def]
    change 0 < ((1 - η) * σ ^ 2 + η * (1 + K)) / 2
    positivity
  rw [div_le_div_iff₀ hb1_pos hb2_pos, potentialA1_def, potentialA2_def,
    potentialB1_def, potentialB2_def]
  change ((1 - η) / 2 + μ / (2 * n) * α) * (((1 - η) * σ ^ 2 + η * (1 + K)) / 2) ≤
    ((1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α) * ((1 + η * K) / 2)
  have hmul1 := (le_div_iff₀ (by positivity : 0 < 4 * (μ + 2 * n * L) ^ 2 * (1 + K))).mp hα1
  have h_quarter :
      α * ((1 + 2 * n * L / μ) ^ 2 * (1 + K)) ≤ (n / μ) * (1 - σ ^ 2) * (1 - η) ^ 2 := by
    have hid1 :
        α * ((1 + 2 * n * L / μ) ^ 2 * (1 + K)) * (4 * μ ^ 2) =
          α * (4 * (μ + 2 * n * L) ^ 2 * (1 + K)) := by
      field_simp [hμ.ne']
    have hid2 :
        (n / μ) * (1 - σ ^ 2) * (1 - η) ^ 2 * (4 * μ ^ 2) =
          n * μ * (1 - σ ^ 2) * (4 * (1 - η) ^ 2) := by
      field_simp [hμ.ne']
    have h4sq : 1 ≤ 4 * (1 - η) ^ 2 := by nlinarith
    have hnonneg : 0 ≤ n * μ * (1 - σ ^ 2) := by positivity
    nlinarith [sq_pos_of_pos hμ]
  have h_bracket :
      (1 + 2 * n * L / μ) ^ 2 * (1 + η * K) - (1 - η) * (1 - σ ^ 2) ≤
        (1 + 2 * n * L / μ) ^ 2 * (1 + K) := by
    have hηK_le : 1 + η * K ≤ 1 + K := by nlinarith
    have hmul_le :
        (1 + 2 * n * L / μ) ^ 2 * (1 + η * K) ≤ (1 + 2 * n * L / μ) ^ 2 * (1 + K) :=
      mul_le_mul_of_nonneg_left hηK_le (sq_nonneg _)
    have hsub_nonneg : 0 ≤ (1 - η) * (1 - σ ^ 2) := mul_nonneg h1mη_pos.le h1mσ2_pos.le
    linarith
  have h_alpha_bracket :
      α * ((1 + 2 * n * L / μ) ^ 2 * (1 + η * K) - (1 - η) * (1 - σ ^ 2)) ≤
        (n / μ) * (1 - σ ^ 2) * (1 - η) ^ 2 :=
    (mul_le_mul_of_nonneg_left h_bracket hα.le).trans h_quarter
  have h_scaled :
      α * ((μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * K) -
          (1 - η) * (1 - σ ^ 2) * (μ / n)) ≤
        (1 - σ ^ 2) * (1 - η) ^ 2 := by
    have hmul_μn := mul_le_mul_of_nonneg_left h_alpha_bracket
      (div_nonneg hμ.le hn_pos.le)
    have hcoeff_le :
        μ / n + 2 * L + 4 * n * L ^ 2 / μ ≤ (μ / n) * (1 + 2 * n * L / μ) ^ 2 := by
      have hid : (μ / n) * (1 + 2 * n * L / μ) ^ 2 -
          (μ / n + 2 * L + 4 * n * L ^ 2 / μ) = 2 * L := by
        field_simp [hn_pos.ne', hμ.ne']
        ring
      linarith
    have h1pηK_nn : 0 ≤ 1 + η * K := by positivity
    have hL_le :
        α * ((μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * K) -
            (1 - η) * (1 - σ ^ 2) * (μ / n)) ≤
          (μ / n) * (α * ((1 + 2 * n * L / μ) ^ 2 * (1 + η * K) - (1 - η) * (1 - σ ^ 2))) := by
      have h1 := mul_le_mul_of_nonneg_right hcoeff_le h1pηK_nn
      have hid2 :
          (μ / n) * (α * ((1 + 2 * n * L / μ) ^ 2 * (1 + η * K) - (1 - η) * (1 - σ ^ 2))) =
            α * (((μ / n) * (1 + 2 * n * L / μ) ^ 2) * (1 + η * K) -
              (1 - η) * (1 - σ ^ 2) * (μ / n)) := by ring
      rw [hid2]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right h1 _) hα.le
    have hidR : (μ / n) * ((n / μ) * (1 - σ ^ 2) * (1 - η) ^ 2) =
        (1 - σ ^ 2) * (1 - η) ^ 2 := by
      field_simp [hn_pos.ne', hμ.ne']
    exact hL_le.trans (hidR ▸ hmul_μn)
  have h_diff_id :
      ((1 - η) / 2 + μ / (2 * n) * α) * (((1 - η) * σ ^ 2 + η * (1 + K)) / 2) -
          ((1 - η) / 2 - (L + 2 * n * L ^ 2 / μ) * α) * ((1 + η * K) / 2) =
        (1 / 4) *
          (α * ((μ / n + 2 * L + 4 * n * L ^ 2 / μ) * (1 + η * K) -
              (1 - η) * (1 - σ ^ 2) * (μ / n)) -
            (1 - σ ^ 2) * (1 - η) ^ 2) := by
    field_simp [hn_pos.ne', hμ.ne']
    ring
  linarith

private lemma potential_ratio_sub_one_eq_eps {n : ℕ} [NeZero n] {μ L α : ℝ}
    (W : Matrix (Fin n) (Fin n) ℝ) (hα_lt : α < 1 / (2 * L)) (hL : 0 < L) (hα : 0 < α) :
    potentialA1 n (admEta L α) μ α / potentialB1 W (admEta L α) - 1 =
      admRateEps n μ L W α := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨hη_pos, _, _⟩ := admEta_props hL hα hα_lt
  have hb1_pos : 0 < potentialB1 W (admEta L α) := by
    rw [potentialB1_def]
    have : 0 ≤ ‖W - 1‖ ^ 2 := sq_nonneg _
    positivity
  have hden_pos :
      0 < 2 + ‖W - 1‖ ^ 2 * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) := by
    have h1 : 0 < 1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
      have : (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) / 2 = admEta L α := rfl
      linarith
    have : 0 ≤ ‖W - 1‖ ^ 2 := sq_nonneg _
    positivity
  rw [potentialA1_def, potentialB1_def, admRateEps_def, admEta_def]
  field_simp [hb1_pos.ne', hden_pos.ne', hn_pos.ne']
  have hden2 : 2 + (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) * ‖W - 1‖ ^ 2 ≠ 0 := by
    linarith [show (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) * ‖W - 1‖ ^ 2 =
      ‖W - 1‖ ^ 2 * (1 - Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) by ring]
  rw [sub_eq_iff_eq_add, div_add' _ _ _ hden2]
  congr 1
  ring

private lemma telescoping_lyapunov_step {c a1 a2 b1 b2 R : ℝ} {u v : ℕ → ℝ}
    (hc : 0 < c) (hu : ∀ t : ℕ, 0 ≤ u t) (hv : ∀ t : ℕ, 0 ≤ v t)
    (hcb1 : c * b1 ≤ a1) (hcb2 : c * b2 ≤ a2)
    (k : ℕ) (hk : 1 ≤ k)
    (hsum : ∑ t ∈ Finset.Icc 1 k, (c ^ t * a1 * u (t + 1) + c ^ t * a2 * v (t + 1)) - R ≤
      ∑ t ∈ Finset.Icc 1 k, (c ^ t * b1 * u t + c ^ t * b2 * v t)) :
    c ^ k * (a1 * u (k + 1) + a2 * v (k + 1)) - R ≤
      c ^ 1 * (b1 * u 1 + b2 * v 1) := by
  have htel_diff : ∀ m : ℕ,
      ∑ t ∈ Finset.Icc 1 (m + 1), (c ^ t * b1 * u t + c ^ t * b2 * v t) -
        ∑ t ∈ Finset.Icc 1 (m + 1), (c ^ t * a1 * u (t + 1) + c ^ t * a2 * v (t + 1)) ≤
      c ^ 1 * (b1 * u 1 + b2 * v 1) -
        c ^ (m + 1) * (a1 * u (m + 1 + 1) + a2 * v (m + 1 + 1)) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
      linarith [show c ^ 1 * (b1 * u 1 + b2 * v 1) = c ^ 1 * b1 * u 1 + c ^ 1 * b2 * v 1 by ring,
        show c ^ 1 * (a1 * u (1 + 1) + a2 * v (1 + 1)) =
          c ^ 1 * a1 * u (1 + 1) + c ^ 1 * a2 * v (1 + 1) by ring]
    | succ p ih =>
      have hnotmem : p + 2 ∉ Finset.Icc 1 (p + 1) := by simp
      have hIcc : Finset.Icc 1 (p + 2) = insert (p + 2) (Finset.Icc 1 (p + 1)) := by
        ext t
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hp11 : p + 1 + 1 = p + 2 := by ring
      rw [hp11, hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      rw [hp11] at ih
      have hcancel_term :
          c ^ (p + 2) * b1 * u (p + 2) + c ^ (p + 2) * b2 * v (p + 2) ≤
            c ^ (p + 1) * (a1 * u (p + 2) + a2 * v (p + 2)) := by
        have hc_pow : 0 ≤ c ^ (p + 1) := pow_nonneg hc.le _
        have h1 : c ^ (p + 2) * b1 ≤ c ^ (p + 1) * a1 := by
          calc c ^ (p + 2) * b1 = c ^ (p + 1) * (c * b1) := by ring
            _ ≤ c ^ (p + 1) * a1 := mul_le_mul_of_nonneg_left hcb1 hc_pow
        have h2 : c ^ (p + 2) * b2 ≤ c ^ (p + 1) * a2 := by
          calc c ^ (p + 2) * b2 = c ^ (p + 1) * (c * b2) := by ring
            _ ≤ c ^ (p + 1) * a2 := mul_le_mul_of_nonneg_left hcb2 hc_pow
        have h3 := add_le_add
          (mul_le_mul_of_nonneg_right h1 (hu (p + 2)))
          (mul_le_mul_of_nonneg_right h2 (hv (p + 2)))
        linarith [show c ^ (p + 1) * (a1 * u (p + 2) + a2 * v (p + 2)) =
          c ^ (p + 1) * a1 * u (p + 2) + c ^ (p + 1) * a2 * v (p + 2) by ring]
      have hA_eq :
          c ^ (p + 2) * (a1 * u (p + 2 + 1) + a2 * v (p + 2 + 1)) =
            c ^ (p + 2) * a1 * u (p + 2 + 1) + c ^ (p + 2) * a2 * v (p + 2 + 1) := by
        ring
      linarith
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdiff := htel_diff m
  linarith

end ParameterBounds

/-! ### 3. Theorem 1: Geometric Convergence of the Accelerated Direct Method -/

section TheoremOne

private lemma admRateEps_param_props {n : ℕ} [NeZero n] {μ L : ℝ}
    (hμ : 0 < μ) (hL_pos : 0 < L)
    {W : Matrix (Fin n) (Fin n) ℝ} (hσ_lt : mixingContraction W < 1)
    {α : ℝ} (hα : 0 < α)
    (hα1 : α ≤ admStepBound1 n μ L (mixingContraction W) W)
    (hα2 : α ≤ admStepBound2 n μ W)
    (hα3 : α ≤ admStepBound3 n μ L W)
    (hα4 : α ≤ admStepBound4 n μ L) :
    let η := admEta L α
    let a1 := potentialA1 n η μ α
    let a2 := potentialA2 n η μ L α
    let b1 := potentialB1 W η
    let b2 := potentialB2 W η (mixingContraction W)
    let c := 1 + admRateEps n μ L W α
    0 ≤ admRateEps n μ L W α ∧
      (α < admStepBound3 n μ L W → 0 < admRateEps n μ L W α) ∧
      0 < η ∧ η < 1 ∧ 0 < c ∧
      c * b1 ≤ a1 ∧ c * b2 ≤ a2 ∧
      a2 ≤ a1 ∧ b2 ≤ b1 ∧
      (1 / 8 ≤ a2 ∧ L ^ 2 * α ^ 2 / (2 * (1 - η)) ≤ 1 / 16) ∧
      (∀ t : ℕ, 1 ≤ t →
        c ^ t * L ^ 2 * α ^ 2 * (1 / c) ^ 2 ≤ c ^ (t - 1) * η * (1 - η)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  obtain ⟨hb1, _, _, _⟩ := admStepBound4_bounds (n := n) hμ hL_pos
  have hα_lt_half : α < 1 / (2 * L) := hα4.trans_lt hb1
  obtain ⟨hη_pos, hη_ltHalf, hη_quad⟩ := admEta_props hL_pos hα hα_lt_half
  have hη_lt1 : admEta L α < 1 := by linarith
  obtain ⟨ha2_ge, htail_le⟩ := potentialA2_and_tail_bounds (n := n) hμ hL_pos hα hα4
  have hratio_le := potential_ratio_le (n := n) hμ hL_pos
    (mixingContraction_nonneg W) hσ_lt hα hα1 hα4
  have heps_eq := potential_ratio_sub_one_eq_eps (n := n) (μ := μ) W hα_lt_half hL_pos hα
  set η := admEta L α
  set a1 := potentialA1 n η μ α
  set a2 := potentialA2 n η μ L α
  set b1 := potentialB1 W η
  set b2 := potentialB2 W η (mixingContraction W)
  set c := a1 / b1
  have hb1_pos : 0 < b1 := by
    dsimp only [b1]; rw [potentialB1_def]
    have : 0 ≤ ‖W - 1‖ ^ 2 := sq_nonneg _
    positivity
  have hb2_pos : 0 < b2 := by
    dsimp only [b2]; rw [potentialB2_def]
    have h1mη : 0 < 1 - η := by linarith
    have hσ_sq : 0 ≤ mixingContraction W ^ 2 := sq_nonneg _
    have : 0 ≤ ‖W - 1‖ ^ 2 := sq_nonneg _
    positivity
  have hc_eq_eps : c = 1 + admRateEps n μ L W α := by
    dsimp only [c, a1, b1, η]; linarith [heps_eq]
  have hη_rel := admEta_rel_stepBound3 W hμ hL_pos hα hα_lt_half hα2
  have hc_ge1 : 1 ≤ c := by
    rcases lt_or_eq_of_le hα3 with hlt | heq
    · have hη_lt := hη_rel.1 hlt
      have ha1_gt_b1 : b1 < a1 := by
        dsimp only [a1, b1, η]; rw [potentialA1_def, potentialB1_def]
        have hD_pos : 0 < 1 + ‖W - 1‖ ^ 2 := by positivity
        have h1 : admEta L α * (1 + ‖W - 1‖ ^ 2) < μ * α / n := by
          rw [lt_div_iff₀ hn_pos]
          have hmul := (lt_div_iff₀ (by positivity : 0 < n * (1 + ‖W - 1‖ ^ 2))).mp hη_lt
          linarith [show admEta L α * (n * (1 + ‖W - 1‖ ^ 2)) =
            admEta L α * (1 + ‖W - 1‖ ^ 2) * n by ring]
        linarith [show μ / (2 * n) * α = (μ * α / n) / 2 by ring]
      exact (one_le_div hb1_pos).mpr ha1_gt_b1.le
    · have hB_eq : η = μ * α / (n * (1 + ‖W - 1‖ ^ 2)) := by
        set D := 1 + ‖W - 1‖ ^ 2
        have hD_pos : 0 < D := by dsimp only [D]; positivity
        set B := μ * α / (n * D)
        have h2B_le1 : 2 * B ≤ 1 := by
          have h2 := (le_div_iff₀ (by positivity : 0 < 2 * μ)).mp hα2
          dsimp only [B, D]
          rw [mul_div_assoc', div_le_one (by positivity : 0 < n * D)]
          nlinarith
        have h_id : (B - (B ^ 2 + L ^ 2 * α ^ 2)) * (n * D) ^ 2 =
            α * (μ * n * D - α * (μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)) := by
          dsimp only [B]; field_simp [hn_pos.ne', hD_pos.ne']
        have h0 : α * (μ * n * D - α * (μ ^ 2 + L ^ 2 * D ^ 2 * (n : ℝ) ^ 2)) = 0 := by
          rw [heq]; dsimp only [D]; rw [admStepBound3_def]
          field_simp [show μ ^ 2 + L ^ 2 * (1 + ‖W - 1‖ ^ 2) ^ 2 * (n : ℝ) ^ 2 ≠ 0 by positivity]
          ring
        rw [h0] at h_id
        have hq : B ^ 2 + L ^ 2 * α ^ 2 = B := by
          linarith [(mul_eq_zero.mp h_id).resolve_right (by positivity)]
        have hsq : (1 - 2 * B) ^ 2 = 1 - 4 * L ^ 2 * α ^ 2 := by nlinarith
        have h1m2B : 1 - 2 * B = Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
          rw [← hsq, Real.sqrt_sq (by linarith)]
        dsimp only [η, admEta]; linarith
      have ha1_eq_b1 : a1 = b1 := by
        dsimp only [a1, b1]; rw [potentialA1_def, potentialB1_def]
        have hD_pos : 0 < 1 + ‖W - 1‖ ^ 2 := by positivity
        have hmul : μ * α = η * (n * (1 + ‖W - 1‖ ^ 2)) :=
          (div_eq_iff (by positivity : n * (1 + ‖W - 1‖ ^ 2) ≠ 0)).mp hB_eq.symm
        have h1 : η * (1 + ‖W - 1‖ ^ 2) = μ * α / n := by
          rw [eq_div_iff hn_pos.ne']; linarith
        linarith [show μ / (2 * n) * α = (μ * α / n) / 2 by ring]
      dsimp only [c]; rw [ha1_eq_b1, div_self hb1_pos.ne']
  have heps_nonneg : 0 ≤ admRateEps n μ L W α := by linarith
  have heps_pos_of_lt : α < admStepBound3 n μ L W → 0 < admRateEps n μ L W α := by
    intro hlt
    have hη_lt := hη_rel.1 hlt
    have ha1_gt_b1 : b1 < a1 := by
      dsimp only [a1, b1, η]; rw [potentialA1_def, potentialB1_def]
      have hD_pos : 0 < 1 + ‖W - 1‖ ^ 2 := by positivity
      have h1 : admEta L α * (1 + ‖W - 1‖ ^ 2) < μ * α / n := by
        rw [lt_div_iff₀ hn_pos]
        have hmul := (lt_div_iff₀ (by positivity : 0 < n * (1 + ‖W - 1‖ ^ 2))).mp hη_lt
        linarith [show admEta L α * (n * (1 + ‖W - 1‖ ^ 2)) =
          admEta L α * (1 + ‖W - 1‖ ^ 2) * n by ring]
      linarith [show μ / (2 * n) * α = (μ * α / n) / 2 by ring]
    have hc_gt1 : 1 < c := (one_lt_div hb1_pos).mpr ha1_gt_b1
    linarith
  have hc_pos : 0 < c := by linarith
  have hcb1 : c * b1 ≤ a1 := by dsimp only [c]; rw [div_mul_cancel₀ _ hb1_pos.ne']
  have hcb2 : c * b2 ≤ a2 := (le_div_iff₀ hb2_pos).mp hratio_le
  have hquad_step : ∀ t : ℕ, 1 ≤ t →
      c ^ t * L ^ 2 * α ^ 2 * (1 / c) ^ 2 ≤ c ^ (t - 1) * η * (1 - η) := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht
    simp only [Nat.add_sub_cancel]
    dsimp only [η]
    calc c ^ (m + 1) * L ^ 2 * α ^ 2 * (1 / c) ^ 2
        = (c ^ m * (L ^ 2 * α ^ 2)) * (1 / c) := by
          rw [pow_succ]; field_simp [hc_pos.ne']
      _ ≤ (c ^ m * (L ^ 2 * α ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hc_pos).mpr hc_ge1)
            (mul_nonneg (pow_nonneg hc_pos.le _) (by positivity))
      _ = c ^ m * admEta L α * (1 - admEta L α) := by
          rw [mul_one, mul_assoc (c ^ m), hη_quad]
  have ha1_ge_a2 : a2 ≤ a1 := by
    dsimp only [a1, a2]; rw [potentialA1_def, potentialA2_def]
    have h1 : 0 ≤ (L + 2 * n * L ^ 2 / μ) * α := by positivity
    have h2 : 0 ≤ μ / (2 * n) * α := by positivity
    exact (sub_le_self _ h1).trans (le_add_of_nonneg_right h2)
  have hb2_le_b1 : b2 ≤ b1 := by
    dsimp only [b1, b2]; rw [potentialB1_def, potentialB2_def]
    have hσ_le1 : mixingContraction W ^ 2 ≤ 1 := by
      have h1 := pow_le_pow_left₀ (mixingContraction_nonneg W) hσ_lt.le 2
      rwa [one_pow] at h1
    have h1mη : 0 ≤ 1 - η := sub_nonneg.mpr hη_lt1.le
    have hmul : (1 - η) * mixingContraction W ^ 2 ≤ (1 - η) * 1 :=
      mul_le_mul_of_nonneg_left hσ_le1 h1mη
    have hadd := add_le_add_left hmul (η * (1 + ‖W - 1‖ ^ 2))
    have hid : (1 - η) * 1 + η * (1 + ‖W - 1‖ ^ 2) = 1 + η * ‖W - 1‖ ^ 2 := by ring
    exact div_le_div_of_nonneg_right (hid ▸ hadd) (zero_le_two : (0 : ℝ) ≤ 2)
  dsimp only
  rw [← hc_eq_eps]
  exact ⟨heps_nonneg, heps_pos_of_lt, hη_pos, hη_lt1, hc_pos,
    hcb1, hcb2, ha1_ge_a2, hb2_le_b1, ⟨ha2_ge, htail_le⟩, hquad_step⟩

private theorem adm_convergence_core {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ L : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hL_pos : 0 < L)
    {W : Matrix (Fin n) (Fin n) ℝ} (hσ_lt : mixingContraction W < 1)
    {α lam : ℝ} (hα : 0 < α)
    (hα1 : α ≤ admStepBound1 n μ L (mixingContraction W) W)
    (hα2 : α ≤ admStepBound2 n μ W)
    (hα3 : α ≤ admStepBound3 n μ L W)
    (hα4 : α ≤ admStepBound4 n μ L)
    (hlam : lam = 1 / (1 + admRateEps n μ L W α))
    (X0 : Matrix (Fin n) (Fin n) ℝ)
    (hpot : ∀ (_ : 0 < lam) (η : ℝ) (_ : 0 < η) (_ : η < 1)
      (θ : ℕ → ℝ) (_ : ∀ t : ℕ, 0 < θ t)
      (_ : ∀ t : ℕ, θ (t + 1) * lam = θ t)
      (_ : ∀ t : ℕ, 1 ≤ t →
        θ t * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η))
      (k : ℕ),
      ∑ t ∈ Finset.Icc 1 k,
          (θ t * potentialA1 n η μ α *
              ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1)) -
                replicateRowMatrix xStar‖ ^ 2 +
            θ t * potentialA2 n η μ L α *
              ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (t + 1))‖ ^ 2) -
        (θ k * L ^ 2 * α ^ 2 / (2 * (1 - η))) *
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 k,
        (θ t * potentialB1 W η *
            ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t) -
              replicateRowMatrix xStar‖ ^ 2 +
          θ t * potentialB2 W η (mixingContraction W) *
            ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)‖ ^ 2)) :
    0 ≤ admRateEps n μ L W α ∧
      (α < admStepBound3 n μ L W → 0 < admRateEps n μ L W α) ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
          (8 + 4 * ‖W - 1‖ ^ 2 -
              4 * ‖W - 1‖ ^ 2 * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)) /
            (1 + admRateEps n μ L W α) ^ (k - 1) *
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 := by
  obtain ⟨heps_nonneg, heps_pos_of_lt, hη_pos, hη_lt1, hc_pos,
    hcb1, hcb2, ha1_ge_a2, hb2_le_b1, ⟨ha2_ge, htail_le⟩, hquad_step⟩ :=
    admRateEps_param_props hrsm.mu_pos hL_pos hσ_lt hα hα1 hα2 hα3 hα4
  set η := admEta L α
  set a1 := potentialA1 n η μ α
  set a2 := potentialA2 n η μ L α
  set b1 := potentialB1 W η
  set b2 := potentialB2 W η (mixingContraction W)
  set c := 1 + admRateEps n μ L W α
  have hc_eq_eps : c = 1 + admRateEps n μ L W α := rfl
  have hlam_eq : lam = 1 / c := hlam
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  let θ : ℕ → ℝ := fun t ↦ c ^ t
  have hθ_pos : ∀ t : ℕ, 0 < θ t := fun t ↦ pow_pos hc_pos t
  have hθ_step : ∀ t : ℕ, θ (t + 1) * lam = θ t := fun t ↦ by
    dsimp only [θ]
    rw [hlam_eq, pow_succ]
    field_simp [hc_pos.ne']
  have hθ_quad : ∀ t : ℕ, 1 ≤ t → θ t * L ^ 2 * α ^ 2 * lam ^ 2 ≤ θ (t - 1) * η * (1 - η) := by
    intro t ht
    rw [hlam_eq]
    exact hquad_step t ht
  refine ⟨heps_nonneg, heps_pos_of_lt, fun k hk ↦ ?_⟩
  have htel := telescoping_lyapunov_step hc_pos
    (fun t ↦ sq_nonneg ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t) -
      replicateRowMatrix xStar‖)
    (fun t ↦ sq_nonneg ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 t)‖)
    hcb1 hcb2 k hk
    (by
      have hm := hpot hlam_pos η hη_pos hη_lt1 θ hθ_pos hθ_step hθ_quad k
      dsimp only [θ, a1, a2, b1, b2] at hm ⊢
      simpa only [mul_assoc] using hm)
  have hpyth_kp1 :
      ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 =
        ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1)) -
            replicateRowMatrix xStar‖ ^ 2 +
          ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1))‖ ^ 2 :=
    norm_sub_replicateRowMatrix_sq _ xStar
  have hpyth_1 :
      ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 =
        ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1) -
            replicateRowMatrix xStar‖ ^ 2 +
          ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1)‖ ^ 2 :=
    norm_sub_replicateRowMatrix_sq _ xStar
  have hu1_nn :
      0 ≤ ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1) -
        replicateRowMatrix xStar‖ ^ 2 := sq_nonneg _
  have hv1_nn :
      0 ≤ ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1)‖ ^ 2 := sq_nonneg _
  have hukp1_nn :
      0 ≤ ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1)) -
        replicateRowMatrix xStar‖ ^ 2 := sq_nonneg _
  have hvkp1_nn :
      0 ≤ ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1))‖ ^ 2 :=
    sq_nonneg _
  have hDkp1_nn :
      0 ≤ ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 :=
    sq_nonneg _
  generalize ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 =
    Dkp1 at htel hpyth_kp1 hDkp1_nn ⊢
  generalize ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 =
    D1 at hpyth_1 ⊢
  generalize ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1)) -
    replicateRowMatrix xStar‖ ^ 2 = ukp1 at htel hpyth_kp1 hukp1_nn
  generalize ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1))‖ ^ 2 =
    vkp1 at htel hpyth_kp1 hvkp1_nn
  generalize ‖consensusMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1) -
    replicateRowMatrix xStar‖ ^ 2 = u1 at htel hpyth_1 hu1_nn
  generalize ‖disagreementMatrix (admSeq Ω hne hclosed hconv_set J W α lam X0 1)‖ ^ 2 =
    v1 at htel hpyth_1 hv1_nn
  have hck_pos : 0 < c ^ k := pow_pos hc_pos k
  have hlhs_bound :
      c ^ k * (1 / 16) * Dkp1 ≤
        c ^ k * (a1 * ukp1 + a2 * vkp1) -
          c ^ k * (L ^ 2 * α ^ 2) / (2 * (1 - η)) * Dkp1 := by
    have h1 : a2 * Dkp1 ≤ a1 * ukp1 + a2 * vkp1 := by
      rw [hpyth_kp1]
      have : a2 * ukp1 ≤ a1 * ukp1 := mul_le_mul_of_nonneg_right ha1_ge_a2 hukp1_nn
      linarith [show a2 * (ukp1 + vkp1) = a2 * ukp1 + a2 * vkp1 by ring]
    have h2 : (1 / 16 : ℝ) ≤ a2 - L ^ 2 * α ^ 2 / (2 * (1 - η)) := by linarith
    calc c ^ k * (1 / 16) * Dkp1
        = c ^ k * Dkp1 * (1 / 16) := by ring
      _ ≤ c ^ k * Dkp1 * (a2 - L ^ 2 * α ^ 2 / (2 * (1 - η))) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hck_pos.le hDkp1_nn)
      _ = c ^ k * (a2 * Dkp1) - c ^ k * (L ^ 2 * α ^ 2) / (2 * (1 - η)) * Dkp1 := by ring
      _ ≤ c ^ k * (a1 * ukp1 + a2 * vkp1) - c ^ k * (L ^ 2 * α ^ 2) / (2 * (1 - η)) * Dkp1 :=
          sub_le_sub_right (mul_le_mul_of_nonneg_left h1 hck_pos.le) _
  have hrhs_bound : c ^ 1 * (b1 * u1 + b2 * v1) ≤ c * b1 * D1 := by
    have h1 : b2 * v1 ≤ b1 * v1 := mul_le_mul_of_nonneg_right hb2_le_b1 hv1_nn
    have h2 : b1 * u1 + b2 * v1 ≤ b1 * D1 := by
      rw [hpyth_1]
      linarith [show b1 * (u1 + v1) = b1 * u1 + b1 * v1 by ring]
    calc c ^ 1 * (b1 * u1 + b2 * v1) = c * (b1 * u1 + b2 * v1) := by rw [pow_one]
      _ ≤ c * (b1 * D1) := mul_le_mul_of_nonneg_left h2 hc_pos.le
      _ = c * b1 * D1 := by ring
  have hcombined : c ^ k * (1 / 16) * Dkp1 ≤ c * b1 * D1 :=
    hlhs_bound.trans (htel.trans hrhs_bound)
  have h16b1 :
      16 * b1 = 8 + 4 * ‖W - 1‖ ^ 2 - 4 * ‖W - 1‖ ^ 2 * Real.sqrt (1 - 4 * L ^ 2 * α ^ 2) := by
    dsimp only [b1, η]; rw [potentialB1_def, admEta_def]; ring
  have hck_split : c ^ k = c * c ^ (k - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  have hckm1_pos : 0 < c ^ (k - 1) := pow_pos hc_pos (k - 1)
  have hdiv_step : Dkp1 ≤ (16 * b1 / c ^ (k - 1)) * D1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hckm1_pos]
    rw [hck_split] at hcombined
    have hcancel_c : c * (16 * b1 * D1) ≥ c * (Dkp1 * c ^ (k - 1)) := by linarith
    exact le_of_mul_le_mul_left hcancel_c hc_pos
  rwa [h16b1, hc_eq_eps] at hdiv_step

/-- **Theorem 1 (`\label{th:main}`, `\label{eq:g}`) on `fullActionSet Ω`**: under Assumptions 1–4
(with positive self-loop weights `∀ i, 0 < W i i` ensuring `mixingContraction W < 1`), when the
step size satisfies $0 < \alpha \le \min\{g_1, g_2, g_4\}$ and $\alpha < g_3$ with
$\lambda = 1 / (1 + \epsilon(\alpha))$, the rate excess $\epsilon(\alpha) > 0$ is strictly
positive and Algorithm 1 initialized at $X_0 \in \mathrm{fullActionSet}\ \Omega$ converges
geometrically to the consensus Nash equilibrium $\mathbf{x}^* = \mathbf{1}(x^*)^\top$. -/
theorem adm_geometric_convergence {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (hdiag : ∀ i, 0 < W i i)
    (hL_pos : 0 < pseudoGradLipConst L_self L_opp)
    {α lam : ℝ} (hα : 0 < α)
    (hα1 : α ≤ admStepBound1 n μ (pseudoGradLipConst L_self L_opp) (mixingContraction W) W)
    (hα2 : α ≤ admStepBound2 n μ W)
    (hα3 : α < admStepBound3 n μ (pseudoGradLipConst L_self L_opp) W)
    (hα4 : α ≤ admStepBound4 n μ (pseudoGradLipConst L_self L_opp))
    (hlam : lam = 1 / (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α))
    {X0 : Matrix (Fin n) (Fin n) ℝ} (hX0 : X0 ∈ fullActionSet Ω) :
    0 < admRateEps n μ (pseudoGradLipConst L_self L_opp) W α ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
          (8 + 4 * ‖W - 1‖ ^ 2 -
              4 * ‖W - 1‖ ^ 2 * Real.sqrt (1 - 4 * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2)) /
            (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α) ^ (k - 1) *
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 := by
  have hσ_lt := mixingContraction_lt_one hW hdiag
  have hcore := adm_convergence_core hne hclosed hconv_set hrsm hL_pos hσ_lt hα
    hα1 hα2 hα3.le hα4 hlam X0
    (fun hlam_pos η hη_pos hη_lt θ hθ_pos hθ_step hθ_quad k ↦
      three_point_potential_bound hne hclosed hconv_set hconv hrsm hlip hW
        hα hlam_pos hη_pos hη_lt hθ_pos hθ_step hθ_quad hX0 k)
  exact ⟨hcore.2.1 hα3, hcore.2.2⟩

/-- **Inclusive-threshold version of Theorem 1** (`0 < α ≤ min {g_1, g_2, g_3, g_4}`): yields
`0 ≤ admRateEps` and the exact convergence inequality for all `k ≥ 1`. -/
theorem adm_convergence_le_stepBound3 {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (hdiag : ∀ i, 0 < W i i)
    (hL_pos : 0 < pseudoGradLipConst L_self L_opp)
    {α lam : ℝ} (hα : 0 < α)
    (hα1 : α ≤ admStepBound1 n μ (pseudoGradLipConst L_self L_opp) (mixingContraction W) W)
    (hα2 : α ≤ admStepBound2 n μ W)
    (hα3 : α ≤ admStepBound3 n μ (pseudoGradLipConst L_self L_opp) W)
    (hα4 : α ≤ admStepBound4 n μ (pseudoGradLipConst L_self L_opp))
    (hlam : lam = 1 / (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α))
    {X0 : Matrix (Fin n) (Fin n) ℝ} (hX0 : X0 ∈ fullActionSet Ω) :
    0 ≤ admRateEps n μ (pseudoGradLipConst L_self L_opp) W α ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
          (8 + 4 * ‖W - 1‖ ^ 2 -
              4 * ‖W - 1‖ ^ 2 * Real.sqrt (1 - 4 * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2)) /
            (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α) ^ (k - 1) *
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 := by
  have hσ_lt := mixingContraction_lt_one hW hdiag
  have hcore := adm_convergence_core hne hclosed hconv_set hrsm hL_pos hσ_lt hα
    hα1 hα2 hα3 hα4 hlam X0
    (fun hlam_pos η hη_pos hη_lt θ hθ_pos hθ_step hθ_quad k ↦
      three_point_potential_bound hne hclosed hconv_set hconv hrsm hlip hW
        hα hlam_pos hη_pos hη_lt hθ_pos hθ_step hθ_quad hX0 k)
  exact ⟨hcore.1, hcore.2.2⟩

/-- **Theorem 1 (`\label{th:main}`) under global coordinatewise Lipschitz regularity**: holds for
arbitrary initial matrices `X0 : Matrix (Fin n) (Fin n) ℝ`. -/
theorem adm_geometric_convergence_of_isGlobal {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsGlobalCoordLipschitzGame J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (hdiag : ∀ i, 0 < W i i)
    {α lam : ℝ} (hα : 0 < α)
    (hα1 : α ≤ admStepBound1 n μ (pseudoGradLipConst L_self L_opp) (mixingContraction W) W)
    (hα2 : α ≤ admStepBound2 n μ W)
    (hα3 : α < admStepBound3 n μ (pseudoGradLipConst L_self L_opp) W)
    (hα4 : α ≤ admStepBound4 n μ (pseudoGradLipConst L_self L_opp))
    (hlam : lam = 1 / (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α))
    (X0 : Matrix (Fin n) (Fin n) ℝ) :
    0 < admRateEps n μ (pseudoGradLipConst L_self L_opp) W α ∧
      ∀ k : ℕ, 1 ≤ k →
        ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
          (8 + 4 * ‖W - 1‖ ^ 2 -
              4 * ‖W - 1‖ ^ 2 * Real.sqrt (1 - 4 * pseudoGradLipConst L_self L_opp ^ 2 * α ^ 2)) /
            (1 + admRateEps n μ (pseudoGradLipConst L_self L_opp) W α) ^ (k - 1) *
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 := by
  have hσ_lt := mixingContraction_lt_one hW hdiag
  have hL_pos := pseudoGradLipConst_pos_of_isGlobal hrsm hlip
  have hcore := adm_convergence_core hne hclosed hconv_set hrsm hL_pos hσ_lt hα
    hα1 hα2 hα3.le hα4 hlam X0
    (fun hlam_pos η hη_pos hη_lt θ hθ_pos hθ_step hθ_quad k ↦
      three_point_potential_bound_of_isGlobal hne hclosed hconv_set hconv hrsm hlip hW
        hα hlam_pos hη_pos hη_lt hθ_pos hθ_step hθ_quad X0 k)
  exact ⟨hcore.2.1 hα3, hcore.2.2⟩

end TheoremOne

/-! ### 4. Corollary 1: Explicit $O(\mu/(L^2 n))$ Step Size and $O(\exp(-k/(\gamma^2 n^2)))$ Rate -/

section CorollaryOne

private lemma adm_corollary_param_witness {n : ℕ} [NeZero n] {μ L : ℝ}
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {W : Matrix (Fin n) (Fin n) ℝ} (hσ_lt : mixingContraction W < 1) :
    ∃ c_α : ℝ, 0 < c_α ∧
      let γ := L / μ
      let D := 1 + ‖W - 1‖ ^ 2
      let α := c_α * (μ / (L ^ 2 * n))
      let ε₀ := c_α / (2 * D * γ ^ 2 * (n : ℝ) ^ 2)
      0 < α ∧
        α ≤ admStepBound1 n μ L (mixingContraction W) W ∧
        α ≤ admStepBound2 n μ W ∧
        α < admStepBound3 n μ L W ∧
        α ≤ admStepBound4 n μ L ∧
        0 < ε₀ ∧ ε₀ ≤ 1 ∧
        ε₀ ≤ admRateEps n μ L W α := by
  have hL : 0 < L := hμ.trans_le hμL
  have hn_ge1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn_pos : (0 : ℝ) < n := by linarith
  have hσ_nonneg : 0 ≤ mixingContraction W := mixingContraction_nonneg W
  set σ := mixingContraction W
  set D := 1 + ‖W - 1‖ ^ 2
  have hD_ge1 : 1 ≤ D := le_add_of_nonneg_right (sq_nonneg _)
  have hD_pos : 0 < D := by linarith
  have h1mσ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
  set c_α := min (min ((1 - σ ^ 2) / (36 * D)) (D / (2 * (1 + D ^ 2))))
    (min (1 / 13) (1 / (4 * D)))
  have hc_α_pos : 0 < c_α := by
    dsimp only [c_α]
    positivity
  have hc_α_le1 : c_α ≤ (1 - σ ^ 2) / (36 * D) :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hc_α_le3 : c_α ≤ D / (2 * (1 + D ^ 2)) :=
    (min_le_left _ _).trans (min_le_right _ _)
  have hc_α_le13 : c_α ≤ 1 / 13 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hc_α_le4D : c_α ≤ 1 / (4 * D) :=
    (min_le_right _ _).trans (min_le_right _ _)
  set γ := L / μ
  have hγ_ge1 : 1 ≤ γ := (one_le_div hμ).mpr hμL
  have hγ_pos : 0 < γ := by linarith
  set α := c_α * (μ / (L ^ 2 * n))
  have hα_pos : 0 < α := by positivity
  have hα1 : α ≤ admStepBound1 n μ L σ W := by
    rw [admStepBound1_def]
    have h1 : μ + 2 * n * L ≤ 3 * n * L := by nlinarith
    have h2 : 4 * (μ + 2 * n * L) ^ 2 * D ≤ 36 * n ^ 2 * L ^ 2 * D := by
      have hsq : (μ + 2 * n * L) ^ 2 ≤ (3 * n * L) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith
    have h3 : (1 - σ ^ 2) * μ / (36 * D * L ^ 2 * n) ≤
        n * μ * (1 - σ ^ 2) / (4 * (μ + 2 * n * L) ^ 2 * D) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h4 : (1 - σ ^ 2) * μ * (4 * (μ + 2 * n * L) ^ 2 * D) ≤
          (1 - σ ^ 2) * μ * (36 * n ^ 2 * L ^ 2 * D) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      have hid : (1 - σ ^ 2) * μ * (36 * n ^ 2 * L ^ 2 * D) =
          n * μ * (1 - σ ^ 2) * (36 * D * L ^ 2 * n) := by ring
      linarith
    have h4 : α ≤ (1 - σ ^ 2) * μ / (36 * D * L ^ 2 * n) := by
      have hmul := mul_le_mul_of_nonneg_right hc_α_le1 (by positivity : 0 ≤ μ / (L ^ 2 * n))
      have hid : (1 - σ ^ 2) / (36 * D) * (μ / (L ^ 2 * n)) =
          (1 - σ ^ 2) * μ / (36 * D * L ^ 2 * n) := by
        field_simp [hD_pos.ne', hL.ne', hn_pos.ne']
      rwa [hid] at hmul
    exact h4.trans h3
  have hα2 : α ≤ admStepBound2 n μ W := by
    rw [admStepBound2_def]
    have hμ2 : μ ^ 2 ≤ L ^ 2 * n ^ 2 := by
      have h1 : μ ≤ L * n := by nlinarith
      have h2 := pow_le_pow_left₀ hμ.le h1 2
      linarith [show (L * n) ^ 2 = L ^ 2 * n ^ 2 by ring]
    have h_step : (1 / 2 : ℝ) * (μ / (L ^ 2 * n)) ≤ n * D / (2 * μ) := by
      rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hD_ge1, sq_pos_of_pos hL]
    have hc_le_half : c_α ≤ 1 / 2 := by linarith
    calc α = c_α * (μ / (L ^ 2 * n)) := rfl
      _ ≤ (1 / 2 : ℝ) * (μ / (L ^ 2 * n)) := mul_le_mul_of_nonneg_right hc_le_half (by positivity)
      _ ≤ n * D / (2 * μ) := h_step
  have hα3 : α < admStepBound3 n μ L W := by
    rw [admStepBound3_def]
    have hμ2 : μ ^ 2 ≤ L ^ 2 * n ^ 2 := by
      have h1 : μ ≤ L * n := by nlinarith
      have h2 := pow_le_pow_left₀ hμ.le h1 2
      linarith [show (L * n) ^ 2 = L ^ 2 * n ^ 2 by ring]
    have hden : μ ^ 2 + L ^ 2 * D ^ 2 * n ^ 2 ≤ (1 + D ^ 2) * L ^ 2 * n ^ 2 := by nlinarith
    have h_half : D / (2 * (1 + D ^ 2)) * (μ / (L ^ 2 * n)) <
        μ * n * D / (μ ^ 2 + L ^ 2 * D ^ 2 * n ^ 2) := by
      rw [div_mul_div_comm, div_lt_div_iff₀ (by positivity) (by positivity)]
      have h1 : D * μ * (μ ^ 2 + L ^ 2 * D ^ 2 * n ^ 2) ≤
          D * μ * ((1 + D ^ 2) * L ^ 2 * n ^ 2) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      have hid : D * μ * ((1 + D ^ 2) * L ^ 2 * n ^ 2) =
          μ * n * D * ((1 + D ^ 2) * (L ^ 2 * n)) := by ring
      have hpos : 0 < μ * n * D * ((1 + D ^ 2) * (L ^ 2 * n)) := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_right hc_α_le3 (by positivity)).trans_lt h_half
  have hα4 : α ≤ admStepBound4 n μ L := by
    rw [admStepBound4_def]
    have h1 : L * μ + 2 * n * L ^ 2 ≤ 3 * n * L ^ 2 := by nlinarith [sq_pos_of_pos hL]
    have h2 : 4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2 ≤ (13 * n * L ^ 2) ^ 2 := by
      have hsq1 : (L * μ + 2 * n * L ^ 2) ^ 2 ≤ (3 * n * L ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h1 2
      have hsq2 : 4 * L ^ 2 * μ ^ 2 ≤ 4 * n ^ 2 * L ^ 4 := by
        have hμ2 : μ ^ 2 ≤ L ^ 2 * n ^ 2 := by
          have : μ ≤ L * n := by nlinarith
          have := pow_le_pow_left₀ hμ.le this 2
          linarith [show (L * n) ^ 2 = L ^ 2 * n ^ 2 by ring]
        nlinarith [sq_pos_of_pos hL]
      nlinarith [show (3 * n * L ^ 2) ^ 2 = 9 * n ^ 2 * L ^ 4 by ring,
        show (13 * n * L ^ 2) ^ 2 = 169 * n ^ 2 * L ^ 4 by ring]
    have hsqrt_le :
        Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2) ≤ 13 * n * L ^ 2 := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 13 * n * L ^ 2)]
      exact Real.sqrt_le_sqrt h2
    have h4 : (1 / 13 : ℝ) * (μ / (L ^ 2 * n)) ≤
        μ / Real.sqrt (4 * L ^ 2 * μ ^ 2 + 16 * (L * μ + 2 * n * L ^ 2) ^ 2) := by
      rw [div_mul_div_comm, one_mul,
        div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr (by positivity))]
      nlinarith
    exact (mul_le_mul_of_nonneg_right hc_α_le13 (by positivity)).trans h4
  obtain ⟨hb1, _, _, _⟩ := admStepBound4_bounds (n := n) hμ hL
  have hα_lt_half : α < 1 / (2 * L) := hα4.trans_lt hb1
  obtain ⟨hη_pos, hη_ltHalf, _⟩ := admEta_props hL hα_pos hα_lt_half
  set s := Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)
  have hs_pos : 0 < s := by
    have : (1 - s) / 2 = admEta L α := rfl
    linarith
  have hs_lt1 : s < 1 := by
    have : (1 - s) / 2 = admEta L α := rfl
    linarith
  have hs_sq : s ^ 2 = 1 - 4 * L ^ 2 * α ^ 2 := by
    have h2Lα : 2 * L * α < 1 := (lt_div_iff₀' (by positivity)).mp hα_lt_half
    have hsq : (2 * L * α) ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (by positivity) h2Lα.le 2
    exact Real.sq_sqrt (by linarith [show (2 * L * α) ^ 2 = 4 * L ^ 2 * α ^ 2 by ring])
  have h1ms_le : 1 - s ≤ 4 * L ^ 2 * α ^ 2 := by
    have hprod : (1 - s) * (1 + s) = 4 * L ^ 2 * α ^ 2 := by
      calc (1 - s) * (1 + s) = 1 - s ^ 2 := by ring
        _ = 4 * L ^ 2 * α ^ 2 := by rw [hs_sq]; ring
    have h1_le : 1 - s ≤ (1 - s) * (1 + s) :=
      le_mul_of_one_le_right (sub_nonneg.mpr hs_lt1.le) (by linarith)
    exact h1_le.trans_eq hprod
  have h4DLα : 4 * D * L ^ 2 * α ≤ μ / n := by
    have hmul := mul_le_mul_of_nonneg_right hc_α_le4D (by positivity : 0 ≤ μ / (L ^ 2 * n))
    have hid : 4 * D * L ^ 2 * (c_α * (μ / (L ^ 2 * n))) =
        (4 * D * c_α) * (μ / n) := by
      field_simp [hL.ne', hn_pos.ne']
    have h4Dc : 4 * D * c_α ≤ 1 := by
      have := (le_div_iff₀' (by positivity : 0 < 4 * D)).mp hc_α_le4D
      linarith
    have h1 : (4 * D * c_α) * (μ / n) ≤ 1 * (μ / n) :=
      mul_le_mul_of_nonneg_right h4Dc (by positivity)
    calc 4 * D * L ^ 2 * α = (4 * D * c_α) * (μ / n) := hid
      _ ≤ 1 * (μ / n) := h1
      _ = μ / n := one_mul _
  set ε₀ := c_α / (2 * D * γ ^ 2 * (n : ℝ) ^ 2)
  have hε₀_pos : 0 < ε₀ := by positivity
  have hε₀_le1 : ε₀ ≤ 1 := by
    dsimp only [ε₀]
    rw [div_le_one (by positivity)]
    have h1 : 1 ≤ D * γ ^ 2 := one_le_mul_of_one_le_of_one_le hD_ge1 (one_le_pow₀ hγ_ge1)
    have h2 : 1 ≤ D * γ ^ 2 * (n : ℝ) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ hn_ge1)
    linarith
  have heps_ge : ε₀ ≤ admRateEps n μ L W α := by
    rw [admRateEps_def]
    change ε₀ ≤ (2 * μ * α / n - D * (1 - s)) / (2 + ‖W - 1‖ ^ 2 * (1 - s))
    have hnum_ge : c_α / (γ ^ 2 * (n : ℝ) ^ 2) ≤ 2 * μ * α / n - D * (1 - s) := by
      have h1 : D * (1 - s) ≤ 4 * D * L ^ 2 * α ^ 2 := by
        calc D * (1 - s) ≤ D * (4 * L ^ 2 * α ^ 2) :=
              mul_le_mul_of_nonneg_left h1ms_le hD_pos.le
          _ = 4 * D * L ^ 2 * α ^ 2 := by ring
      have h2 : 4 * D * L ^ 2 * α ^ 2 ≤ (μ / n) * α := by
        calc 4 * D * L ^ 2 * α ^ 2 = (4 * D * L ^ 2 * α) * α := by ring
          _ ≤ (μ / n) * α := mul_le_mul_of_nonneg_right h4DLα hα_pos.le
      have hid : μ * α / n = c_α / (γ ^ 2 * (n : ℝ) ^ 2) := by
        have hL2n : L ^ 2 * (n : ℝ) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hL.ne') hn_pos.ne'
        have hL2n2 : L ^ 2 * (n : ℝ) ^ 2 ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hL.ne') (pow_ne_zero 2 hn_pos.ne')
        have h1 : μ * (c_α * (μ / (L ^ 2 * n))) / n * (L ^ 2 * n ^ 2) = c_α * μ ^ 2 := by
          calc μ * (c_α * (μ / (L ^ 2 * n))) / n * (L ^ 2 * n ^ 2)
              = (μ * c_α * (μ / (L ^ 2 * n)) * (L ^ 2 * n)) * (n / n) := by ring
            _ = (μ * c_α * μ) * 1 := by
                  rw [mul_assoc (μ * c_α), div_mul_cancel₀ _ hL2n, div_self hn_pos.ne']
            _ = c_α * μ ^ 2 := by ring
        have h2 : c_α / ((L / μ) ^ 2 * (n : ℝ) ^ 2) * (L ^ 2 * n ^ 2) = c_α * μ ^ 2 := by
          field_simp [hL.ne', hμ.ne', hn_pos.ne']
        dsimp only [α, γ]
        exact mul_right_cancel₀ hL2n2 (h1.trans h2.symm)
      linarith [show 2 * μ * α / n = μ * α / n + (μ / n) * α by ring]
    have hden_pos : 0 < 2 + ‖W - 1‖ ^ 2 * (1 - s) :=
      add_pos_of_pos_of_nonneg zero_lt_two
        (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hs_lt1.le))
    have hden_le : 2 + ‖W - 1‖ ^ 2 * (1 - s) ≤ 2 * D := by
      have h1 : ‖W - 1‖ ^ 2 * (1 - s) ≤ ‖W - 1‖ ^ 2 * 1 :=
        mul_le_mul_of_nonneg_left (sub_le_self 1 hs_pos.le) (sq_nonneg _)
      dsimp only [D]
      linarith [show (2 : ℝ) * (1 + ‖W - 1‖ ^ 2) = 2 + ‖W - 1‖ ^ 2 * 1 + ‖W - 1‖ ^ 2 by ring,
        sq_nonneg ‖W - 1‖]
    have hnum_nn : 0 ≤ 2 * μ * α / n - D * (1 - s) :=
      (div_nonneg hc_α_pos.le (mul_nonneg (sq_nonneg γ) (sq_nonneg _))).trans hnum_ge
    calc ε₀ = (c_α / (γ ^ 2 * (n : ℝ) ^ 2)) / (2 * D) := by
          dsimp only [ε₀]; rw [div_div]; congr 1; ring
      _ ≤ (2 * μ * α / n - D * (1 - s)) / (2 * D) :=
          div_le_div_of_nonneg_right hnum_ge (mul_nonneg zero_le_two hD_pos.le)
      _ ≤ (2 * μ * α / n - D * (1 - s)) / (2 + ‖W - 1‖ ^ 2 * (1 - s)) :=
          div_le_div_of_nonneg_left hnum_nn hden_pos hden_le
  exact ⟨c_α, hc_α_pos, hα_pos, hα1, hα2, hα3, hα4, hε₀_pos, hε₀_le1, heps_ge⟩

/-- **Corollary 1 (`\label{cor:results}`)**: with condition number $\gamma = L / \mu \ge 1$, there
exist explicit network-dependent positive constants $c_\alpha > 0$, $c_{\mathrm{rate}} > 0$, and
$C > 0$ (depending only on $W$) such that choosing $\alpha = c_\alpha \frac{\mu}{L^2 n}$ and
$\lambda = \frac{1}{1 + \epsilon(\alpha)}$ yields
$$\|\mathbf{x}^{k+1} - \mathbf{x}^*\|^2 \le
  C \exp\left(-c_{\mathrm{rate}} \frac{k}{\gamma^2 n^2}\right) \|\mathbf{x}^1 - \mathbf{x}^*\|^2$$
for all $k \ge 1$. -/
theorem adm_explicit_rate_corollary {n : ℕ} [NeZero n] {Ω : Fin n → Set ℝ}
    (hne : ∀ i, (Ω i).Nonempty) (hclosed : ∀ i, IsClosed (Ω i)) (hconv_set : ∀ i, Convex ℝ (Ω i))
    {J : Fin n → (Fin n → ℝ) → ℝ} {μ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {L_self L_opp : Fin n → ℝ}
    (hconv : IsConvexGame Ω J) (hrsm : IsRestrictedStronglyMonotoneGame Ω J μ xStar)
    (hlip : IsCoordLipschitzGame Ω J L_self L_opp)
    {A : Set (Sym2 (Fin n))} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsConnectedMixingMatrix A W) (hdiag : ∀ i, 0 < W i i)
    (hμL : μ ≤ pseudoGradLipConst L_self L_opp) :
    ∃ c_α c_rate C : ℝ, 0 < c_α ∧ 0 < c_rate ∧ 0 < C ∧
      let L := pseudoGradLipConst L_self L_opp
      let γ := L / μ
      let α := c_α * (μ / (L ^ 2 * n))
      let lam := 1 / (1 + admRateEps n μ L W α)
      ∀ {X0 : Matrix (Fin n) (Fin n) ℝ}, X0 ∈ fullActionSet Ω →
        ∀ k : ℕ, 1 ≤ k →
          ‖admSeq Ω hne hclosed hconv_set J W α lam X0 (k + 1) - replicateRowMatrix xStar‖ ^ 2 ≤
            C * Real.exp (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2))) *
              ‖admSeq Ω hne hclosed hconv_set J W α lam X0 1 - replicateRowMatrix xStar‖ ^ 2 := by
  have hμ : 0 < μ := hrsm.mu_pos
  have hL : 0 < pseudoGradLipConst L_self L_opp := hμ.trans_le hμL
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hσ_lt : mixingContraction W < 1 := mixingContraction_lt_one hW hdiag
  obtain ⟨c_α, hc_α_pos, hα_pos, hα1, hα2, hα3, hα4, hε₀_pos, hε₀_le1, heps_ge⟩ :=
    adm_corollary_param_witness hμ hμL hσ_lt
  set L := pseudoGradLipConst L_self L_opp
  set γ := L / μ
  set D := 1 + ‖W - 1‖ ^ 2
  set α := c_α * (μ / (L ^ 2 * n))
  set ε₀ := c_α / (2 * D * γ ^ 2 * (n : ℝ) ^ 2)
  have hD_pos : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg _)
  have hγ_pos : 0 < γ := div_pos hL hμ
  set s := Real.sqrt (1 - 4 * L ^ 2 * α ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    obtain ⟨hb1, _, _, _⟩ := admStepBound4_bounds (n := n) hμ hL
    have hα_lt_half : α < 1 / (2 * L) := hα4.trans_lt hb1
    have h2Lα : 2 * L * α < 1 := (lt_div_iff₀' (mul_pos zero_lt_two hL)).mp hα_lt_half
    have hsq : (2 * L * α) ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ h2Lα (by positivity) (by norm_num)
    linarith [show (2 * L * α) ^ 2 = 4 * L ^ 2 * α ^ 2 by ring])
  set c_rate := c_α / (4 * D)
  set C := (8 + 4 * ‖W - 1‖ ^ 2) * Real.exp (ε₀ / 2)
  have hc_rate_pos : 0 < c_rate := div_pos hc_α_pos (mul_pos (by norm_num) hD_pos)
  have hC_pos : 0 < C :=
    mul_pos (add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _)))
      (Real.exp_pos _)
  refine ⟨c_α, c_rate, C, hc_α_pos, hc_rate_pos, hC_pos, ?_⟩
  dsimp only
  intro X0 hX0 k hk
  obtain ⟨_, hconv_k⟩ := adm_geometric_convergence hne hclosed hconv_set hconv hrsm hlip hW hdiag hL
    hα_pos hα1 hα2 hα3 hα4 rfl hX0
  have hk_bound := hconv_k k hk
  have hpref_le :
      8 + 4 * ‖W - 1‖ ^ 2 - 4 * ‖W - 1‖ ^ 2 * s ≤ 8 + 4 * ‖W - 1‖ ^ 2 := by
    have : 0 ≤ ‖W - 1‖ ^ 2 * s := mul_nonneg (sq_nonneg _) hs_pos.le
    linarith
  have hbase_le :
      1 / (1 + admRateEps n μ L W α) ≤ Real.exp (-(ε₀ / 2)) := by
    have h1 : 1 / (1 + admRateEps n μ L W α) ≤ 1 / (1 + ε₀) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have h2 : 1 / (1 + ε₀) = 1 - ε₀ / (1 + ε₀) := by
      field_simp [show 1 + ε₀ ≠ 0 by linarith]; ring
    have h3 : 1 - ε₀ / (1 + ε₀) ≤ Real.exp (-(ε₀ / (1 + ε₀))) := by
      linarith [Real.add_one_le_exp (-(ε₀ / (1 + ε₀)))]
    have h4 : ε₀ / 2 ≤ ε₀ / (1 + ε₀) :=
      div_le_div_of_nonneg_left hε₀_pos.le (by linarith) (by linarith)
    exact h1.trans (h2 ▸ h3.trans (Real.exp_le_exp.mpr (by linarith)))
  have hpow_le :
      1 / (1 + admRateEps n μ L W α) ^ (k - 1) ≤
        Real.exp (ε₀ / 2) * Real.exp (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2))) := by
    have h1 : 1 / (1 + admRateEps n μ L W α) ^ (k - 1) =
        (1 / (1 + admRateEps n μ L W α)) ^ (k - 1) := (one_div_pow _ _).symm
    have h2 : (1 / (1 + admRateEps n μ L W α)) ^ (k - 1) ≤
        (Real.exp (-(ε₀ / 2))) ^ (k - 1) :=
      pow_le_pow_left₀ (by positivity) hbase_le (k - 1)
    have h3 : (Real.exp (-(ε₀ / 2))) ^ (k - 1) =
        Real.exp (((k - 1 : ℕ) : ℝ) * (-(ε₀ / 2))) :=
      (Real.exp_nat_mul _ _).symm
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simp [Nat.cast_sub hk]
    have hexp_eq :
        ((k - 1 : ℕ) : ℝ) * (-(ε₀ / 2)) =
          ε₀ / 2 + (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2))) := by
      rw [hcast]
      dsimp only [c_rate, ε₀]
      field_simp [hD_pos.ne', hγ_pos.ne', hn_pos.ne']
      ring
    rw [← h1, h3, hexp_eq, Real.exp_add] at h2
    exact h2
  have hratio_bound :
      (8 + 4 * ‖W - 1‖ ^ 2 - 4 * ‖W - 1‖ ^ 2 * s) /
          (1 + admRateEps n μ L W α) ^ (k - 1) ≤
        C * Real.exp (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2))) := by
    rw [div_eq_mul_one_div]
    calc (8 + 4 * ‖W - 1‖ ^ 2 - 4 * ‖W - 1‖ ^ 2 * s) *
            (1 / (1 + admRateEps n μ L W α) ^ (k - 1))
        ≤ (8 + 4 * ‖W - 1‖ ^ 2) *
            (Real.exp (ε₀ / 2) * Real.exp (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2)))) :=
          mul_le_mul hpref_le hpow_le (by positivity) (by positivity)
      _ = C * Real.exp (-c_rate * ((k : ℝ) / (γ ^ 2 * (n : ℝ) ^ 2))) := by
          dsimp only [C]; ring
  exact hk_bound.trans (mul_le_mul_of_nonneg_right hratio_bound (sq_nonneg _))

end CorollaryOne

/-! ### 5. Joint Non-Degenerate Intended-Domain Witness -/

section JointWitness

/-- Non-trivial initial estimation matrix `((1, -1), (-1, 1))` in `fullActionSet` of `[-1, 1]^2`. -/
def skewWitnessInitMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 1 else -1

/-- Joint intended-domain witness instantiating every hypothesis of Theorem 1 and Corollary 1 on
the two-player coupled skew-quadratic game (`skewQuadraticCost` on `[-1, 1]^2`) with the lazy
symmetric mixing matrix `lazyTwoMatrix` and nontrivial initial state `skewWitnessInitMatrix`:
all hypotheses hold simultaneously with `0 < admRateEps` and nonzero initial distance to the
unique Nash equilibrium `0`. -/
theorem adm_skewQuadraticCost_lazyTwoMatrix_witness :
    let Ω : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
    let hne : ∀ i, (Ω i).Nonempty := fun _ ↦ ⟨0, by simp [Ω]⟩
    let hclosed : ∀ i, IsClosed (Ω i) := fun _ ↦ isClosed_Icc
    let hconv_set : ∀ i, Convex ℝ (Ω i) := fun _ ↦ convex_Icc (-1) 1
    let L_self : Fin 2 → ℝ := fun _ ↦ 1
    let L_opp : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let L := pseudoGradLipConst L_self L_opp
    let α : ℝ := 1 / 1000
    let lam := 1 / (1 + admRateEps 2 1 L lazyTwoMatrix α)
    IsConvexGame Ω skewQuadraticCost ∧
      IsRestrictedStronglyMonotoneGame Ω skewQuadraticCost 1 0 ∧
      IsCoordLipschitzGame Ω skewQuadraticCost L_self L_opp ∧
      IsConnectedMixingMatrix Set.univ lazyTwoMatrix ∧
      (∀ i : Fin 2, 0 < lazyTwoMatrix i i) ∧
      0 < L ∧
      0 < α ∧
      α ≤ admStepBound1 2 1 L (mixingContraction lazyTwoMatrix) lazyTwoMatrix ∧
      α ≤ admStepBound2 2 1 lazyTwoMatrix ∧
      α < admStepBound3 2 1 L lazyTwoMatrix ∧
      α ≤ admStepBound4 2 1 L ∧
      skewWitnessInitMatrix ∈ fullActionSet Ω ∧
      0 < admRateEps 2 1 L lazyTwoMatrix α ∧
      admSeq Ω hne hclosed hconv_set skewQuadraticCost lazyTwoMatrix α lam
        skewWitnessInitMatrix 1 ≠ replicateRowMatrix 0 := by
  dsimp only
  set Ω : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hne : ∀ i, (Ω i).Nonempty := fun _ ↦ ⟨0, by simp [Ω]⟩
  have hclosed : ∀ i, IsClosed (Ω i) := fun _ ↦ isClosed_Icc
  have hconv_set : ∀ i, Convex ℝ (Ω i) := fun _ ↦ convex_Icc (-1) 1
  set L_self : Fin 2 → ℝ := fun _ ↦ 1
  set L_opp : Fin 2 → ℝ := fun _ ↦ 1 / 2
  set L := pseudoGradLipConst L_self L_opp
  set α : ℝ := 1 / 1000
  have hconv := isConvexGame_Icc_skewQuadraticCost
  have hrsm := isRestrictedStronglyMonotoneGame_Icc_skewQuadraticCost
  have hlip := isGlobalCoordLipschitzGame_skewQuadraticCost.isCoordLipschitzGame Ω
  obtain ⟨hW, hdiag⟩ := isConnectedMixingMatrix_lazyTwoMatrix
  have hL_eq : L = Real.sqrt (5 / 4) := by
    refine le_antisymm ?_ ?_
    · rw [show L = pseudoGradLipConst L_self L_opp from rfl, pseudoGradLipConst_le_iff]
      intro i
      dsimp only [L_self, L_opp]
      norm_num
    · have h0 := sqrt_sq_add_sq_le_pseudoGradLipConst L_self L_opp 0
      dsimp only [L_self, L_opp, L] at *
      rw [Real.sqrt_div (by norm_num)]
      norm_num at h0
      exact h0
  have hL_pos : 0 < L := by rw [hL_eq]; positivity
  have hL_sq : L ^ 2 = 5 / 4 := by
    rw [hL_eq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5 / 4)]
  have hL_le2 : L ≤ 2 := by
    rw [hL_eq]
    have : Real.sqrt (5 / 4) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt (by norm_num)
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hW_norm_sq : ‖lazyTwoMatrix - 1‖ ^ 2 = 4 / 9 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply, lazyTwoMatrix_apply,
      Matrix.one_apply]
    norm_num
  have hσ_eq : mixingContraction lazyTwoMatrix = 1 / 3 := mixingContraction_lazyTwoMatrix_eq
  have hα1 : α ≤ admStepBound1 2 1 L (mixingContraction lazyTwoMatrix) lazyTwoMatrix := by
    rw [admStepBound1_def, hσ_eq, hW_norm_sq]
    have hlin : 1 + 2 * (2 : ℕ) * L ≤ 9 := by push_cast; linarith
    have hlin_nn : 0 ≤ 1 + 2 * (2 : ℕ) * L := by push_cast; linarith
    have hden : 4 * (1 + 2 * (2 : ℕ) * L) ^ 2 * (1 + (4 / 9 : ℝ)) ≤ 500 := by
      have : (1 + 2 * (2 : ℕ) * L) ^ 2 ≤ 81 := by nlinarith
      nlinarith
    rw [le_div_iff₀ (by positivity)]
    dsimp only [α]
    push_cast
    nlinarith
  have hα2 : α ≤ admStepBound2 2 1 lazyTwoMatrix := by
    rw [admStepBound2_def, hW_norm_sq]
    push_cast
    norm_num [α]
  have hα3 : α < admStepBound3 2 1 L lazyTwoMatrix := by
    rw [admStepBound3_def, hW_norm_sq, hL_sq]
    push_cast
    norm_num [α]
  have hα4 : α ≤ admStepBound4 2 1 L := by
    rw [admStepBound4_def]
    have hS : 4 * L ^ 2 * 1 ^ 2 + 16 * (L * 1 + 2 * (2 : ℕ) * L ^ 2) ^ 2 ≤ 1000 ^ 2 := by
      rw [hL_sq]
      push_cast
      nlinarith
    have hsqrt : Real.sqrt (4 * L ^ 2 * 1 ^ 2 + 16 * (L * 1 + 2 * (2 : ℕ) * L ^ 2) ^ 2) ≤ 1000 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1000)]
      exact Real.sqrt_le_sqrt hS
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
    dsimp only [α] at *
    have hmul : (1 / 1000 : ℝ) *
        Real.sqrt (4 * L ^ 2 * 1 ^ 2 + 16 * (L * 1 + 2 * (2 : ℕ) * L ^ 2) ^ 2) ≤
        (1 / 1000 : ℝ) * 1000 := by gcongr
    linarith
  have hX0 : skewWitnessInitMatrix ∈ fullActionSet Ω := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [skewWitnessInitMatrix, Ω]
  obtain ⟨heps_pos, _⟩ := adm_geometric_convergence hne hclosed hconv_set hconv hrsm hlip
    hW hdiag hL_pos (by norm_num [α]) hα1 hα2 hα3 hα4 rfl hX0
  have hx1_ne :
      admSeq Ω hne hclosed hconv_set skewQuadraticCost lazyTwoMatrix α
        (1 / (1 + admRateEps 2 1 L lazyTwoMatrix α)) skewWitnessInitMatrix 1 ≠
        replicateRowMatrix 0 := by
    intro heq
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) heq
    rw [admSeq_one, Matrix.mul_apply, Fin.sum_univ_two] at h00
    simp [lazyTwoMatrix_apply, skewWitnessInitMatrix, replicateRowMatrix_apply] at h00
    norm_num at h00
  exact ⟨hconv, hrsm, hlip, hW, hdiag, hL_pos, by norm_num [α],
    hα1, hα2, hα3, hα4, hX0, heps_pos, hx1_ne⟩

end JointWitness

end Papers.arxiv_2310_15384


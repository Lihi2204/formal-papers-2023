module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher an William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Cauchy3BProfile

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Problem 3b: Uniform `C¹` Convergence of Reversed Modal Difference Series (`2309.13617`)

Formalizes the modal difference series `modalDiffSeries` and its termwise `x`- and `y`-derivative
series (`modalDiffDerivXSeries`, `modalDiffDerivYSeries`) on any strict substrip
`[0, L] × [0, l_hi]` (`0 < l_hi < lbar`), together with `tendsto_modalDiffSeries_C1`
(`fracCauchy.tex:1221–1259`), establishing termwise `C¹` differentiability and uniform
`C¹([0, L] × [0, l_hi])` convergence to `0` as `α → 1⁻` using `mlf_stability_est`, `rateEbounds`,
and Weierstrass M-test / smooth-series differentiation.

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-- `k`-th modal difference term `c k * revModeProfileDiff α (√λ_k) lbar y * dirSineL L k x`. -/
def modalDiffTerm (L lbar α : ℝ) (c : ℕ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  c k * revModeProfileDiff α (√(dirEigVal L k)) lbar y * dirSineL L k x

/-- Infinite modal difference series `∑' k, c k * revModeProfileDiff α (√λ_k) lbar y * φ_k(x)`. -/
def modalDiffSeries (L lbar α : ℝ) (c : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, modalDiffTerm L lbar α c k x y

/-- `k`-th `x`-derivative modal difference term. -/
def modalDiffDerivXTerm (L lbar α : ℝ) (c : ℕ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  c k * revModeProfileDiff α (√(dirEigVal L k)) lbar y * (√(dirEigVal L k) * dirCosL L k x)

/-- Termwise `x`-derivative series of `modalDiffSeries`. -/
def modalDiffDerivXSeries (L lbar α : ℝ) (c : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, modalDiffDerivXTerm L lbar α c k x y

/-- `k`-th `y`-derivative modal difference term. -/
def modalDiffDerivYTerm (L lbar α : ℝ) (c : ℕ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  c k * deriv (revModeProfileDiff α (√(dirEigVal L k)) lbar) y * dirSineL L k x

/-- Termwise `y`-derivative series of `modalDiffSeries`. -/
def modalDiffDerivYSeries (L lbar α : ℝ) (c : ℕ → ℝ) (x y : ℝ) : ℝ :=
  ∑' k : ℕ, modalDiffDerivYTerm L lbar α c k x y

private lemma hasDerivAt_dirSineL {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    HasDerivAt (dirSineL L k) (√(dirEigVal L k) * dirCosL L k x) x := by
  have heq : dirSineL L k = fun t ↦ √(2 / L) * Real.sin (((k : ℝ) + 1) * Real.pi / L * t) :=
    funext (dirSineL_eq_sin hL k)
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ ↦ ((k : ℝ) + 1) * Real.pi / L * t)
      (((k : ℝ) + 1) * Real.pi / L) x :=
    ((hasDerivAt_id x).const_mul (((k : ℝ) + 1) * Real.pi / L)).congr_deriv (mul_one _)
  have h2 := ((Real.hasDerivAt_sin _).comp x h1).const_mul (√(2 / L))
  refine h2.congr_deriv ?_
  rw [sqrt_dirEigVal hL, dirCosL_def]; ring

private lemma one_sub_mul_Gamma_one_sub_le {α₀ : ℝ} (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) :
    ∃ G_max > 0, ∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 → (1 - α) * Real.Gamma (1 - α) ≤ G_max := by
  have hcont : ContinuousOn Real.Gamma (Icc 1 (2 - α₀)) := by
    intro t ht
    refine (Real.differentiableAt_Gamma fun m ↦ ?_).continuousAt.continuousWithinAt
    linarith [ht.1, Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun α hα ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmem : 2 - α ∈ Icc 1 (2 - α₀) := ⟨by linarith [hα.2], by linarith [hα.1]⟩
  have hgam : (1 - α) * Real.Gamma (1 - α) = Real.Gamma (2 - α) := by
    rw [show 2 - α = (1 - α) + 1 by ring, Real.Gamma_add_one h1α.ne']
  rw [hgam]
  exact (le_abs_self _).trans ((hM (2 - α) hmem).trans (le_max_left _ _))

private lemma abs_dirSineL_le {L : ℝ} (hL : 0 < L) (k : ℕ) (x : ℝ) :
    |dirSineL L k x| ≤ √(2 / L) := by
  rw [dirSineL_eq_sin hL, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

private lemma abs_dirCosL_le (L : ℝ) (k : ℕ) (x : ℝ) : |dirCosL L k x| ≤ √(2 / L) := by
  rw [dirCosL_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

private lemma rpow_le_max_one {lbar α : ℝ} (hl : 0 < lbar) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    lbar ^ α ≤ max 1 lbar := by
  rcases le_total lbar 1 with hle | hle
  · exact (Real.rpow_le_one hl.le hle hα0).trans (le_max_left _ _)
  · exact ((Real.rpow_le_rpow_of_exponent_le hle hα1).trans_eq (Real.rpow_one lbar)).trans
      (le_max_right _ _)

private lemma modalDiff_uniform_data {L lbar l_hi α₀ : ℝ} (hL : 0 < L) (hl_hi : 0 < l_hi)
    (hl_lt : l_hi < lbar) (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) :
    ∃ (C_tilde C_hat M_unif : ℝ), 0 < C_tilde ∧ 0 < C_hat ∧ 0 < M_unif ∧
      (∀ ⦃α : ℝ⦄ ⦃k : ℕ⦄, α ∈ Ico α₀ 1 →
        ∀ t ∈ Icc ((lbar - l_hi) / 2) (lbar + 1),
          |mlExpDiff α (√(dirEigVal L k)) t| ≤ C_tilde * (1 - α) ∧
          |deriv (mlExpDiff α (√(dirEigVal L k))) t| ≤ C_hat * √(dirEigVal L k) * (1 - α)) ∧
      (∀ ⦃α : ℝ⦄ ⦃k : ℕ⦄ {c : ℕ → ℝ} {x y : ℝ}, α ∈ Ico α₀ 1 → y ∈ Icc (-1) l_hi →
        |modalDiffTerm L lbar α c k x y| ≤
          M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) ∧
        |modalDiffDerivXTerm L lbar α c k x y| ≤
          M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) ∧
        |modalDiffDerivYTerm L lbar α c k x y| ≤
          M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|)) := by
  have hl_pos : 0 < lbar := hl_hi.trans hl_lt
  let l_lo := (lbar - l_hi) / 2
  have hl_lo_pos : 0 < l_lo := half_pos (sub_pos.mpr hl_lt)
  have hl_lo_lt : l_lo < lbar + 1 := by dsimp only [l_lo]; linarith
  obtain ⟨G_max, hG_max, hGam_bd⟩ := one_sub_mul_Gamma_one_sub_le hα₀ hα₀1
  obtain ⟨C_tilde, C_hat, hCt, hCh, hrate⟩ :=
    rateEbounds hl_lo_pos hl_lo_lt le_rfl hα₀ hα₀1
  let A : ℝ := G_max * max 1 lbar
  have hA_nn : 0 ≤ A := mul_nonneg hG_max.le (le_trans zero_le_one (le_max_left _ _))
  let M_unif : ℝ := ((2 * C_tilde + C_hat) * (1 + A)) * √(2 / L) + 1
  refine ⟨C_tilde, C_hat, M_unif, hCt, hCh, by positivity, ?_, ?_⟩
  · intro α k hα t ht
    have hμ : 0 < √(dirEigVal L k) := Real.sqrt_pos.mpr (dirEigVal_pos hL k)
    have hr := hrate hα hμ
    exact ⟨hr.1 t ht, hr.2.2.1 t ht⟩
  · intro α k c x y hα hy
    have hα_pos : 0 < α := hα₀.trans_le hα.1
    have hα_lt1 : α < 1 := hα.2
    have hμ_pos : 0 < √(dirEigVal L k) := Real.sqrt_pos.mpr (dirEigVal_pos hL k)
    have hμ_nn : 0 ≤ √(dirEigVal L k) := hμ_pos.le
    have hμ_sq : √(dirEigVal L k) ^ 2 = dirEigVal L k := Real.sq_sqrt (dirEigVal_pos hL k).le
    have hμ_quad : √(dirEigVal L k) * (1 + A * √(dirEigVal L k)) ≤
        (1 + A) * (dirEigVal L k + 1) := by
      have h1 : √(dirEigVal L k) * (1 + A * √(dirEigVal L k)) =
          √(dirEigVal L k) + A * dirEigVal L k := by
        calc √(dirEigVal L k) * (1 + A * √(dirEigVal L k))
            = √(dirEigVal L k) + A * (√(dirEigVal L k) ^ 2) := by ring
          _ = √(dirEigVal L k) + A * dirEigVal L k := by rw [hμ_sq]
      nlinarith [dirEigVal_pos hL k, sq_nonneg (√(dirEigVal L k) - 1)]
    have h1_le_quad : 1 + A * √(dirEigVal L k) ≤ (1 + A) * (dirEigVal L k + 1) := by
      nlinarith [dirEigVal_pos hL k, sq_nonneg (√(dirEigVal L k) - 1)]
    have hden_pos : 0 < Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α) :=
      mittagLefflerOne_neg_mul_rpow_pos hα_pos hα_lt1.le hμ_nn hl_pos.le
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    have hden_inv : (1 - α) / Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α) ≤
        1 + A * √(dirEigVal L k) := by
      have hst := mlf_stability_est hα_pos hα_lt1 hμ_nn hl_pos.le
      have hmul := mul_le_mul_of_nonneg_left hst h1α_pos.le
      rw [mul_one_div] at hmul
      have hpow : lbar ^ α ≤ max 1 lbar := rpow_le_max_one hl_pos hα_pos.le hα_lt1.le
      have hgam : (1 - α) * Real.Gamma (1 - α) ≤ G_max := hGam_bd hα
      calc (1 - α) / Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α)
          ≤ (1 - α) * (1 + Real.Gamma (1 - α) * √(dirEigVal L k) * lbar ^ α) := hmul
        _ = (1 - α) + ((1 - α) * Real.Gamma (1 - α)) * lbar ^ α * √(dirEigVal L k) := by ring
        _ ≤ 1 + (G_max * max 1 lbar) * √(dirEigVal L k) := by
            have h1 : 1 - α ≤ 1 := by linarith
            have h2 : ((1 - α) * Real.Gamma (1 - α)) * lbar ^ α ≤ G_max * max 1 lbar :=
              mul_le_mul hgam hpow (Real.rpow_nonneg hl_pos.le _) hG_max.le
            nlinarith
        _ = 1 + A * √(dirEigVal L k) := by dsimp only [A]
    have hr := hrate hα hμ_pos
    have hly : lbar - y ∈ Icc l_lo (lbar + 1) :=
      ⟨by dsimp only [l_lo]; linarith [hy.2, hl_lt], by linarith [hy.1]⟩
    have hl_mem : lbar ∈ Icc l_lo (lbar + 1) :=
      ⟨by dsimp only [l_lo]; linarith [hl_hi], by linarith⟩
    have hexp_le : Real.exp (√(dirEigVal L k) * y) ≤ Real.exp (√(dirEigVal L k) * l_hi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hμ_nn)
    have hexp_ge1 : 1 ≤ Real.exp (√(dirEigVal L k) * l_hi) :=
      Real.one_le_exp (mul_nonneg hμ_nn hl_hi.le)
    have hexp_pos : 0 < Real.exp (√(dirEigVal L k) * l_hi) := Real.exp_pos _
    have hdiff_bd : |revModeProfileDiff α (√(dirEigVal L k)) lbar y| ≤
        2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) *
          ((1 - α) / Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α)) := by
      rw [revModeProfileDiff_eq hα_pos hα_lt1.le hμ_nn hl_pos.le y, abs_div,
        abs_of_pos hden_pos]
      have hnum : |mlExpDiff α (√(dirEigVal L k)) (lbar - y) -
            Real.exp (√(dirEigVal L k) * y) * mlExpDiff α (√(dirEigVal L k)) lbar| ≤
          2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) * (1 - α) := by
        have p1 : |mlExpDiff α (√(dirEigVal L k)) (lbar - y)| ≤ C_tilde * (1 - α) := hr.1 _ hly
        have p2 : |Real.exp (√(dirEigVal L k) * y) * mlExpDiff α (√(dirEigVal L k)) lbar| ≤
            Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul hexp_le (hr.1 _ hl_mem) (abs_nonneg _) hexp_pos.le
        have p1' : C_tilde * (1 - α) ≤ Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) :=
          le_mul_of_one_le_left (by positivity) hexp_ge1
        exact (abs_sub _ _).trans (by linarith)
      exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq (by ring)
    have hy_lt : y < lbar := hy.2.trans_lt hl_lt
    have hderiv_y_bd : |deriv (revModeProfileDiff α (√(dirEigVal L k)) lbar) y| ≤
        (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) *
          ((1 - α) / Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α)) := by
      rw [(hasDerivAt_revModeProfileDiff hα_pos hα_lt1.le hμ_nn hl_pos.le hy_lt).deriv, abs_div,
        abs_of_pos hden_pos]
      have hnum : |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y) -
            √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
              mlExpDiff α (√(dirEigVal L k)) lbar| ≤
          (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) * (1 - α) := by
        have p1 : |deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y)| ≤
            C_hat * √(dirEigVal L k) * (1 - α) := hr.2.2.1 _ hly
        have p2 : |√(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
              mlExpDiff α (√(dirEigVal L k)) lbar| ≤
            √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hμ_nn, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hμ_nn) (hr.1 _ hl_mem)
            (abs_nonneg _) (mul_nonneg hμ_nn hexp_pos.le)
        have p1' : C_hat * √(dirEigVal L k) * (1 - α) ≤
            C_hat * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) * (1 - α) := by
          have : C_hat * √(dirEigVal L k) * (1 - α) * 1 ≤
              C_hat * √(dirEigVal L k) * (1 - α) * Real.exp (√(dirEigVal L k) * l_hi) :=
            mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
          linarith
        calc |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y) -
                √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                  mlExpDiff α (√(dirEigVal L k)) lbar|
            ≤ |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y)| +
                |√(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                  mlExpDiff α (√(dirEigVal L k)) lbar| := abs_sub _ _
          _ ≤ C_hat * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) * (1 - α) +
                √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
              rw [abs_neg]; linarith
          _ = (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) *
                (1 - α) := by ring
      exact (div_le_div_of_nonneg_right hnum hden_pos.le).trans_eq (by ring)
    have hM1 : ((2 * C_tilde) * (1 + A)) * √(2 / L) ≤ M_unif := by
      dsimp only [M_unif]
      have : 0 ≤ C_hat * (1 + A) * √(2 / L) := by positivity
      linarith
    have hM2 : ((C_hat + C_tilde) * (1 + A)) * √(2 / L) ≤ M_unif := by
      dsimp only [M_unif]
      have : 0 ≤ C_tilde * (1 + A) * √(2 / L) := by positivity
      linarith
    have hw_nn : 0 ≤ (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k| := by
      have := dirEigVal_pos hL k; positivity
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [modalDiffTerm]
      rw [abs_mul, abs_mul]
      calc |c k| * |revModeProfileDiff α (√(dirEigVal L k)) lbar y| * |dirSineL L k x|
          ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) *
              (1 + A * √(dirEigVal L k))) * √(2 / L) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hdiff_bd.trans
              (mul_le_mul_of_nonneg_left hden_inv (by positivity))) (abs_nonneg _))
              (abs_dirSineL_le hL k x) (abs_nonneg _) (by positivity)
        _ ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) *
              ((1 + A) * (dirEigVal L k + 1))) * √(2 / L) := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              h1_le_quad (by positivity)) (abs_nonneg _)) (Real.sqrt_nonneg _)
        _ = (((2 * C_tilde) * (1 + A)) * √(2 / L)) *
              ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) := by ring
        _ ≤ M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) :=
            mul_le_mul_of_nonneg_right hM1 hw_nn
    · dsimp only [modalDiffDerivXTerm]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ_nn]
      calc |c k| * |revModeProfileDiff α (√(dirEigVal L k)) lbar y| *
            (√(dirEigVal L k) * |dirCosL L k x|)
          ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) *
              (1 + A * √(dirEigVal L k))) * (√(dirEigVal L k) * √(2 / L)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hdiff_bd.trans
              (mul_le_mul_of_nonneg_left hden_inv (by positivity))) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left (abs_dirCosL_le L k x) hμ_nn) (by positivity)
              (by positivity)
        _ = |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi)) * √(2 / L) *
              (√(dirEigVal L k) * (1 + A * √(dirEigVal L k))) := by ring
        _ ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi)) * √(2 / L) *
              ((1 + A) * (dirEigVal L k + 1)) :=
            mul_le_mul_of_nonneg_left hμ_quad (by positivity)
        _ = (((2 * C_tilde) * (1 + A)) * √(2 / L)) *
              ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) := by ring
        _ ≤ M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) :=
            mul_le_mul_of_nonneg_right hM1 hw_nn
    · dsimp only [modalDiffDerivYTerm]
      rw [abs_mul, abs_mul]
      calc |c k| * |deriv (revModeProfileDiff α (√(dirEigVal L k)) lbar) y| * |dirSineL L k x|
          ≤ |c k| * ((C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) *
              √(dirEigVal L k) * (1 + A * √(dirEigVal L k))) * √(2 / L) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left (hderiv_y_bd.trans
              (mul_le_mul_of_nonneg_left hden_inv (by positivity))) (abs_nonneg _))
              (abs_dirSineL_le hL k x) (abs_nonneg _) (by positivity)
        _ = |c k| * ((C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi)) * √(2 / L) *
              (√(dirEigVal L k) * (1 + A * √(dirEigVal L k))) := by ring
        _ ≤ |c k| * ((C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi)) * √(2 / L) *
              ((1 + A) * (dirEigVal L k + 1)) :=
            mul_le_mul_of_nonneg_left hμ_quad (by positivity)
        _ = (((C_hat + C_tilde) * (1 + A)) * √(2 / L)) *
              ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) := by ring
        _ ≤ M_unif * ((dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|) :=
            mul_le_mul_of_nonneg_right hM2 hw_nn

/-- Termwise `C¹` differentiability and uniform `C¹([0, L] × [0, l_hi])` convergence of the
reversed modal difference series `modalDiffSeries` to `0` as `α → 1⁻`
(`fracCauchy.tex:1221–1259`). -/
theorem tendsto_modalDiffSeries_C1 {L lbar l_hi α₀ : ℝ} (hL : 0 < L) (hl_hi : 0 < l_hi)
    (hl_lt : l_hi < lbar) (hα₀ : 0 < α₀) (hα₀1 : α₀ < 1) {c : ℕ → ℝ}
    (hc : Summable (fun k : ℕ ↦
      (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|)) :
    (∀ ⦃α : ℝ⦄, α ∈ Ico α₀ 1 →
      (∀ x : ℝ, ∀ y ∈ Icc 0 l_hi,
        HasDerivAt (fun t ↦ modalDiffSeries L lbar α c t y)
          (modalDiffDerivXSeries L lbar α c x y) x) ∧
      (∀ x : ℝ, ∀ y ∈ Ioo (-1) l_hi,
        HasDerivAt (fun τ ↦ modalDiffSeries L lbar α c x τ)
          (modalDiffDerivYSeries L lbar α c x y) y)) ∧
    ∀ ε > 0, ∃ α₁ ∈ Ico α₀ 1, ∀ ⦃α : ℝ⦄, α ∈ Ico α₁ 1 →
      ∀ x ∈ Icc 0 L, ∀ y ∈ Icc 0 l_hi,
        |modalDiffSeries L lbar α c x y| < ε ∧
        |modalDiffDerivXSeries L lbar α c x y| < ε ∧
        |modalDiffDerivYSeries L lbar α c x y| < ε := by
  have hl_pos : 0 < lbar := hl_hi.trans hl_lt
  obtain ⟨C_tilde, C_hat, M_unif, hCt, hCh, hM_pos, hrate, hbd⟩ :=
    modalDiff_uniform_data hL hl_hi hl_lt hα₀ hα₀1
  let w : ℕ → ℝ := fun k ↦ (dirEigVal L k + 1) * Real.exp (√(dirEigVal L k) * l_hi) * |c k|
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    dsimp only [w]; have := dirEigVal_pos hL k; positivity
  have hM_sum : Summable (fun k ↦ M_unif * w k) := hc.mul_left M_unif
  constructor
  · intro α hα
    have hα_pos : 0 < α := hα₀.trans_le hα.1
    have hα_lt1 : α < 1 := hα.2
    refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
    · have hy_mem : y ∈ Icc (-1) l_hi := ⟨by linarith [hy.1], hy.2⟩
      have hsum0 : Summable (fun k ↦ modalDiffTerm L lbar α c k 0 y) :=
        Summable.of_norm_bounded hM_sum fun k ↦ by
          rw [Real.norm_eq_abs]; exact (hbd hα hy_mem (x := 0)).1
      refine hasDerivAt_tsum (g := fun k t ↦ modalDiffTerm L lbar α c k t y)
        (g' := fun k t ↦ modalDiffDerivXTerm L lbar α c k t y) (y₀ := (0 : ℝ))
        hM_sum (fun k t ↦ ?_) (fun k t ↦ ?_) hsum0 x
      · have hd := (hasDerivAt_dirSineL hL k t).const_mul
          (c k * revModeProfileDiff α (√(dirEigVal L k)) lbar y)
        exact hd.congr_deriv (by dsimp only [modalDiffDerivXTerm])
      · rw [Real.norm_eq_abs]; exact (hbd hα hy_mem (x := t)).2.1
    · have hy0_mem : (0 : ℝ) ∈ Ioo (-1) l_hi := ⟨by norm_num, hl_hi⟩
      have hsum0 : Summable (fun k ↦ modalDiffTerm L lbar α c k x 0) :=
        Summable.of_norm_bounded hM_sum fun k ↦ by
          rw [Real.norm_eq_abs]; exact (hbd hα ⟨by norm_num, hl_hi.le⟩ (x := x)).1
      refine hasDerivAt_tsum_of_isPreconnected (g := fun k τ ↦ modalDiffTerm L lbar α c k x τ)
        (g' := fun k τ ↦ modalDiffDerivYTerm L lbar α c k x τ) hM_sum isOpen_Ioo
        isPreconnected_Ioo (fun k τ hτ ↦ ?_) (fun k τ hτ ↦ ?_) hy0_mem hsum0 hy
      · have hτ_lt : τ < lbar := lt_trans hτ.2 hl_lt
        have hd := hasDerivAt_revModeProfileDiff hα_pos hα_lt1.le
          (Real.sqrt_nonneg (dirEigVal L k)) hl_pos.le hτ_lt
        have hd' := (hd.const_mul (c k)).mul_const (dirSineL L k x)
        refine hd'.congr_deriv ?_
        dsimp only [modalDiffDerivYTerm]
        rw [hd.deriv]
      · rw [Real.norm_eq_abs]
        exact (hbd hα ⟨hτ.1.le, hτ.2.le⟩ (x := x)).2.2
  · intro ε hε
    have htail_lim : Tendsto (fun N : ℕ ↦ ∑' m : ℕ, M_unif * w (m + N)) atTop (𝓝 0) := by
      have h_sum_lim := hM_sum.hasSum.tendsto_sum_nat
      have h_sub_lim : Tendsto (fun N : ℕ ↦ (∑' k : ℕ, M_unif * w k) -
          ∑ k ∈ Finset.range N, M_unif * w k) atTop (𝓝 0) := by
        simpa only [sub_self] using
          (tendsto_const_nhds (x := ∑' k : ℕ, M_unif * w k)).sub h_sum_lim
      refine h_sub_lim.congr fun N ↦ ?_
      rw [← hM_sum.sum_add_tsum_nat_add N, add_sub_cancel_left]
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htail_lim.eventually (gt_mem_nhds (half_pos hε)))
    let K : ℕ := max N₀ 1
    have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have htail_K : ∑' m : ℕ, M_unif * w (m + K) < ε / 2 := hN₀ K (le_max_left _ _)
    let E_vals := (Finset.range K).image fun k ↦ Real.exp (-√(dirEigVal L k) * lbar)
    have hE_ne : E_vals.Nonempty := ⟨_, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hK_pos, rfl⟩⟩
    let E_min : ℝ := E_vals.min' hE_ne
    have hE_min_pos : 0 < E_min := by
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp (Finset.min'_mem E_vals hE_ne)
      dsimp only [E_min]
      rw [← hk]; exact Real.exp_pos _
    have hE_min_le : ∀ k < K, E_min ≤ Real.exp (-√(dirEigVal L k) * lbar) := fun k hk ↦
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
    let H_const : ℝ := ∑ k ∈ Finset.range K,
      |c k| * (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) *
        Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * √(2 / L)
    have hH_nn : 0 ≤ H_const := Finset.sum_nonneg fun k _ ↦ by
      have := Real.sqrt_nonneg (dirEigVal L k)
      positivity
    let δ₁ : ℝ := min ((1 - α₀) / 2)
      (min (E_min / (2 * C_tilde)) (ε / (4 * (H_const + 1))))
    have hδ₁_pos : 0 < δ₁ := by positivity
    let α₁ : ℝ := 1 - δ₁
    have hα₁_lo : α₀ ≤ α₁ := by
      dsimp only [α₁, δ₁]
      linarith [min_le_left ((1 - α₀) / 2)
        (min (E_min / (2 * C_tilde)) (ε / (4 * (H_const + 1))))]
    have hα₁_mem : α₁ ∈ Ico α₀ 1 := ⟨hα₁_lo, by dsimp only [α₁]; linarith⟩
    refine ⟨α₁, hα₁_mem, fun {α} hα x _ y hy ↦ ?_⟩
    have hα_mem : α ∈ Ico α₀ 1 := ⟨hα₁_mem.1.trans hα.1, hα.2⟩
    have hα_pos : 0 < α := hα₀.trans_le hα_mem.1
    have hα_lt1 : α < 1 := hα.2
    have h1α_pos : 0 < 1 - α := sub_pos.mpr hα_lt1
    have h1α_le : 1 - α ≤ δ₁ := by dsimp only [α₁] at hα; linarith [hα.1]
    have hhead_est : ∀ k < K,
        |modalDiffTerm L lbar α c k x y| ≤
          (|c k| * (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) *
            Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * √(2 / L)) * (1 - α) ∧
        |modalDiffDerivXTerm L lbar α c k x y| ≤
          (|c k| * (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) *
            Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * √(2 / L)) * (1 - α) ∧
        |modalDiffDerivYTerm L lbar α c k x y| ≤
          (|c k| * (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) *
            Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * √(2 / L)) * (1 - α) := by
      intro k hk
      have hμ_nn : 0 ≤ √(dirEigVal L k) := Real.sqrt_nonneg _
      have hden_pos : 0 < Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α) :=
        mittagLefflerOne_neg_mul_rpow_pos hα_pos hα_lt1.le hμ_nn hl_pos.le
      have hly : lbar - y ∈ Icc ((lbar - l_hi) / 2) (lbar + 1) :=
        ⟨by linarith [hy.2, hl_lt], by linarith [hy.1]⟩
      have hl_mem : lbar ∈ Icc ((lbar - l_hi) / 2) (lbar + 1) :=
        ⟨by linarith [hl_hi], by linarith⟩
      have hr1 := hrate (k := k) hα_mem _ hly
      have hr2 := hrate (k := k) hα_mem _ hl_mem
      have hCt_le : C_tilde * (1 - α) ≤ Real.exp (-√(dirEigVal L k) * lbar) / 2 := by
        have h1 : 1 - α ≤ E_min / (2 * C_tilde) :=
          h1α_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        have h2 : C_tilde * (1 - α) ≤ E_min / 2 := by
          calc C_tilde * (1 - α) ≤ C_tilde * (E_min / (2 * C_tilde)) :=
                mul_le_mul_of_nonneg_left h1 hCt.le
            _ = E_min / 2 := by field_simp [hCt.ne']
        exact h2.trans (div_le_div_of_nonneg_right (hE_min_le k hk) zero_le_two)
      have hden_lb : E_min / 2 ≤ Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α) := by
        have hml_eq : Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α) =
            Real.exp (-√(dirEigVal L k) * lbar) + mlExpDiff α (√(dirEigVal L k)) lbar := by
          rw [mlExpDiff_def]; ring
        have habs : -(C_tilde * (1 - α)) ≤ mlExpDiff α (√(dirEigVal L k)) lbar :=
          neg_le_of_abs_le hr2.1
        linarith [hE_min_le k hk]
      have hden_inv : (Real.mittagLefflerOne α (-√(dirEigVal L k) * lbar ^ α))⁻¹ ≤ 2 / E_min := by
        rw [inv_eq_one_div]
        exact (one_div_le_one_div_of_le (half_pos hE_min_pos) hden_lb).trans_eq
          (by rw [one_div_div])
      have hexp_le : Real.exp (√(dirEigVal L k) * y) ≤ Real.exp (√(dirEigVal L k) * l_hi) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy.2 hμ_nn)
      have hexp_ge1 : 1 ≤ Real.exp (√(dirEigVal L k) * l_hi) :=
        Real.one_le_exp (mul_nonneg hμ_nn hl_hi.le)
      have hexp_pos : 0 < Real.exp (√(dirEigVal L k) * l_hi) := Real.exp_pos _
      have hdiff_bd : |revModeProfileDiff α (√(dirEigVal L k)) lbar y| ≤
          2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * (1 - α) := by
        rw [revModeProfileDiff_eq hα_pos hα_lt1.le hμ_nn hl_pos.le y, abs_div,
          abs_of_pos hden_pos, div_eq_mul_inv]
        have hnum : |mlExpDiff α (√(dirEigVal L k)) (lbar - y) -
              Real.exp (√(dirEigVal L k) * y) * mlExpDiff α (√(dirEigVal L k)) lbar| ≤
            2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) * (1 - α) := by
          have p1 : |mlExpDiff α (√(dirEigVal L k)) (lbar - y)| ≤ C_tilde * (1 - α) := hr1.1
          have p2 : |Real.exp (√(dirEigVal L k) * y) * mlExpDiff α (√(dirEigVal L k)) lbar| ≤
              Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul hexp_le hr2.1 (abs_nonneg _) hexp_pos.le
          have p1' : C_tilde * (1 - α) ≤ Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) :=
            le_mul_of_one_le_left (by positivity) hexp_ge1
          exact (abs_sub _ _).trans (by linarith)
        exact (mul_le_mul hnum hden_inv (inv_nonneg.mpr hden_pos.le) (by positivity)).trans_eq
          (by ring)
      have hy_lt : y < lbar := hy.2.trans_lt hl_lt
      have hdy_bd : |deriv (revModeProfileDiff α (√(dirEigVal L k)) lbar) y| ≤
          (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) *
            (2 / E_min) * (1 - α) := by
        rw [(hasDerivAt_revModeProfileDiff hα_pos hα_lt1.le hμ_nn hl_pos.le hy_lt).deriv, abs_div,
          abs_of_pos hden_pos, div_eq_mul_inv]
        have hnum : |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y) -
              √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                mlExpDiff α (√(dirEigVal L k)) lbar| ≤
            (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) *
              √(dirEigVal L k) * (1 - α) := by
          have p1 : |deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y)| ≤
              C_hat * √(dirEigVal L k) * (1 - α) := hr1.2
          have p2 : |√(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                mlExpDiff α (√(dirEigVal L k)) lbar| ≤
              √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg hμ_nn, abs_of_pos (Real.exp_pos _)]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hexp_le hμ_nn) hr2.1
              (abs_nonneg _) (mul_nonneg hμ_nn hexp_pos.le)
          have p1' : C_hat * √(dirEigVal L k) * (1 - α) ≤
              C_hat * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) * (1 - α) := by
            have : C_hat * √(dirEigVal L k) * (1 - α) * 1 ≤
                C_hat * √(dirEigVal L k) * (1 - α) * Real.exp (√(dirEigVal L k) * l_hi) :=
              mul_le_mul_of_nonneg_left hexp_ge1 (by positivity)
            linarith
          calc |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y) -
                  √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                    mlExpDiff α (√(dirEigVal L k)) lbar|
              ≤ |-deriv (mlExpDiff α (√(dirEigVal L k))) (lbar - y)| +
                  |√(dirEigVal L k) * Real.exp (√(dirEigVal L k) * y) *
                    mlExpDiff α (√(dirEigVal L k)) lbar| := abs_sub _ _
            _ ≤ C_hat * Real.exp (√(dirEigVal L k) * l_hi) * √(dirEigVal L k) * (1 - α) +
                  √(dirEigVal L k) * Real.exp (√(dirEigVal L k) * l_hi) * (C_tilde * (1 - α)) := by
                rw [abs_neg]; linarith
            _ = (C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) *
                  √(dirEigVal L k) * (1 - α) := by ring
        exact (mul_le_mul hnum hden_inv (inv_nonneg.mpr hden_pos.le) (by positivity)).trans_eq
          (by ring)
      have hfactor_le : 2 * C_tilde ≤ (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) := by
        nlinarith
      have hfactor_x : 2 * C_tilde * √(dirEigVal L k) ≤
          (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) := by
        nlinarith
      have hfactor_y : (C_hat + C_tilde) * √(dirEigVal L k) ≤
          (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) := by
        nlinarith
      have hrest_nn : 0 ≤ |c k| * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) *
          √(2 / L) * (1 - α) := by positivity
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [modalDiffTerm]; rw [abs_mul, abs_mul]
        calc |c k| * |revModeProfileDiff α (√(dirEigVal L k)) lbar y| * |dirSineL L k x|
            ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * (1 - α)) *
                √(2 / L) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg _))
                (abs_dirSineL_le hL k x) (abs_nonneg _) (by positivity)
          _ = (2 * C_tilde) * (|c k| * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) *
                √(2 / L) * (1 - α)) := by ring
          _ ≤ ((2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1)) *
                (|c k| * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) *
                  √(2 / L) * (1 - α)) :=
              mul_le_mul_of_nonneg_right hfactor_le hrest_nn
          _ = _ := by ring
      · dsimp only [modalDiffDerivXTerm]; rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hμ_nn]
        calc |c k| * |revModeProfileDiff α (√(dirEigVal L k)) lbar y| *
              (√(dirEigVal L k) * |dirCosL L k x|)
            ≤ |c k| * (2 * C_tilde * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * (1 - α)) *
                (√(dirEigVal L k) * √(2 / L)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdiff_bd (abs_nonneg _))
                (mul_le_mul_of_nonneg_left (abs_dirCosL_le L k x) hμ_nn)
                (by positivity) (by positivity)
          _ = (2 * C_tilde * √(dirEigVal L k)) * (|c k| * Real.exp (√(dirEigVal L k) * l_hi) *
                (2 / E_min) * √(2 / L) * (1 - α)) := by ring
          _ ≤ ((2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1)) *
                (|c k| * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) *
                  √(2 / L) * (1 - α)) :=
              mul_le_mul_of_nonneg_right hfactor_x hrest_nn
          _ = _ := by ring
      · dsimp only [modalDiffDerivYTerm]; rw [abs_mul, abs_mul]
        calc |c k| * |deriv (revModeProfileDiff α (√(dirEigVal L k)) lbar) y| * |dirSineL L k x|
            ≤ |c k| * ((C_hat + C_tilde) * Real.exp (√(dirEigVal L k) * l_hi) *
                √(dirEigVal L k) * (2 / E_min) * (1 - α)) * √(2 / L) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdy_bd (abs_nonneg _))
                (abs_dirSineL_le hL k x) (abs_nonneg _) (by positivity)
          _ = ((C_hat + C_tilde) * √(dirEigVal L k)) * (|c k| * Real.exp (√(dirEigVal L k) * l_hi) *
                (2 / E_min) * √(2 / L) * (1 - α)) := by ring
          _ ≤ ((2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1)) *
                (|c k| * Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) *
                  √(2 / L) * (1 - α)) :=
              mul_le_mul_of_nonneg_right hfactor_y hrest_nn
          _ = _ := by ring
    have hH_lt : H_const * (1 - α) < ε / 2 := by
      have h1 : 1 - α ≤ ε / (4 * (H_const + 1)) :=
        h1α_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      calc H_const * (1 - α) ≤ H_const * (ε / (4 * (H_const + 1))) :=
            mul_le_mul_of_nonneg_left h1 hH_nn
        _ < (H_const + 1) * (ε / (4 * (H_const + 1))) :=
            mul_lt_mul_of_pos_right (lt_add_one _) (div_pos hε (by positivity))
        _ = ε / 4 := by field_simp [(by positivity : 0 < H_const + 1)]
        _ < ε / 2 := by linarith
    have hy_mem : y ∈ Icc (-1) l_hi := ⟨by linarith [hy.1], hy.2⟩
    have h_split_bd : ∀ f : ℕ → ℝ,
        (∀ k, |f k| ≤ M_unif * w k) →
        (∀ k < K, |f k| ≤ (|c k| * (2 * C_tilde + C_hat + C_tilde) * (√(dirEigVal L k) + 1) *
          Real.exp (√(dirEigVal L k) * l_hi) * (2 / E_min) * √(2 / L)) * (1 - α)) →
        |∑' k : ℕ, f k| < ε := fun f hfb hfh ↦ by
      have hsum_f : Summable f := Summable.of_norm_bounded hM_sum fun k ↦ by
        rw [Real.norm_eq_abs]; exact hfb k
      rw [← hsum_f.sum_add_tsum_nat_add K]
      have h_head : |∑ k ∈ Finset.range K, f k| ≤ H_const * (1 - α) := by
        calc |∑ k ∈ Finset.range K, f k|
            ≤ ∑ k ∈ Finset.range K, |f k| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k ∈ Finset.range K, (|c k| * (2 * C_tilde + C_hat + C_tilde) *
                (√(dirEigVal L k) + 1) * Real.exp (√(dirEigVal L k) * l_hi) *
                (2 / E_min) * √(2 / L)) * (1 - α) :=
              Finset.sum_le_sum fun k hk ↦ hfh k (Finset.mem_range.mp hk)
          _ = H_const * (1 - α) := (Finset.sum_mul _ _ _).symm
      have h_tail : |∑' m : ℕ, f (m + K)| ≤ ∑' m : ℕ, M_unif * w (m + K) := by
        have hsum_shift : Summable (fun m ↦ f (m + K)) :=
          hsum_f.comp_injective (add_left_injective K)
        have hsum_M_shift : Summable (fun m ↦ M_unif * w (m + K)) :=
          hM_sum.comp_injective (add_left_injective K)
        calc |∑' m : ℕ, f (m + K)|
            ≤ ∑' m : ℕ, |f (m + K)| := by
              simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_shift.norm
          _ ≤ ∑' m : ℕ, M_unif * w (m + K) :=
              Summable.tsum_le_tsum (fun m ↦ hfb (m + K)) hsum_shift.abs hsum_M_shift
      exact (abs_add_le _ _).trans_lt (by linarith)
    exact ⟨h_split_bd _ (fun k ↦ (hbd hα_mem hy_mem).1) (fun k hk ↦ (hhead_est k hk).1),
      h_split_bd _ (fun k ↦ (hbd hα_mem hy_mem).2.1) (fun k hk ↦ (hhead_est k hk).2.1),
      h_split_bd _ (fun k ↦ (hbd hα_mem hy_mem).2.2) (fun k hk ↦ (hhead_est k hk).2.2)⟩

end Papers.arxiv_2309_13617

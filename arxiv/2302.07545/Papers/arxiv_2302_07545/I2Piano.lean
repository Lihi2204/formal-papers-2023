/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_07545.CompositeContinuity
public import Papers.arxiv_2302_07545.InexactProximalBounds

/-!
# Inertial Inexact Proximal Algorithm (`i²Piano`), Trajectories, and Lyapunov Decrease

Formalizes the inertial inexact proximal algorithm `i²Piano`, its adaptive Lipschitz backtracking
loop, step-size and inertial parameter relations, trajectory predicate and unconditional canonical
realization, Lyapunov potential $\Phi$, and sufficient decrease analysis in Section 4.2 and
Appendix A.2 of Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract
convergence framework with application to inertial inexact forward--backward methods*,
Computational Optimization and Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under
standard Lean axioms.

## Main declarations
- `xPrev`, `i2PianoBk`, `i2PianoBeta`, `i2PianoAlpha`, `LocalDescentCond`,
  `i2Piano_param_relations`, `exists_backtrack_localDescentCond`, `backtrack_accepted_bounds`.
- `IsI2PianoTrajectory`, `i2PianoBacktrackIdx`, `i2PianoIterPair`, `i2PianoCanonicalTrajectory`,
  `i2PianoCanonicalLSeq`, `isI2PianoTrajectory_canonical`.
- `i2PianoLyapunov`, `isProperPotential_i2PianoLyapunov`, `lowerSemicontinuous_i2PianoLyapunov`,
  `bddBelow_i2PianoLyapunov`, `i2PianoSubproblemVal`, `i2PianoDecreaseTerm`,
  `i2Piano_lyapunov_step_le`, `i2Piano_sufficientDecreaseCond`,
  `i2Piano_tendsto_step_and_subproblem`.

## Source correspondence (`arXiv:2302.07545v1`)
- `Section_applications_COAP.tex:143–202` (, `\eqref{eq:descent_inexact}`,
  ): `xPrev`, `i2PianoBk`, `i2PianoBeta`, `i2PianoAlpha`,
  `LocalDescentCond`, `IsI2PianoTrajectory`, `i2PianoBacktrackIdx`, `i2PianoIterPair`,
  `i2PianoCanonicalTrajectory`, `i2PianoCanonicalLSeq`, `isI2PianoTrajectory_canonical`.
- `Section_convergence_COAP.tex:153–194` (, `\eqref{betabound}`,
  `\eqref{eq:relation}`, `\eqref{eq:deltac}`, `\eqref{eq:alter_alpha}`): `i2PianoBeta_bounds`,
  `i2PianoBeta_pos_of_lt`, `i2PianoAlpha_eq_div_delta`, `i2PianoAlpha_pos`, `i2PianoAlpha_bounds`,
  `i2Piano_param_relations`, `exists_backtrack_localDescentCond`, `backtrack_accepted_bounds`,
  `IsI2PianoTrajectory.lseq_bounds`.
- `Section_convergence_COAP.tex:197–252` (`\eqref{eq:Phi}`, ,
  `\eqref{H1iPiano_inexact}`, `\eqref{eq:sk}`, `\eqref{eq:dk}`, `\eqref{fazzollo0}`,
  `\eqref{fazzollo}`): `i2PianoLyapunov`, `isProperPotential_i2PianoLyapunov`,
  `lowerSemicontinuous_i2PianoLyapunov`, `bddBelow_i2PianoLyapunov`, `i2PianoSubproblemVal`,
  `i2PianoDecreaseTerm`, `i2Piano_lyapunov_step_le`, `i2Piano_sufficientDecreaseCond`,
  `i2Piano_tendsto_step_and_subproblem`.

## Formalization Notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2302_07545
open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### Step-Size, Inertial Parameters, and Backtracking Termination -/
section ParametersAndBacktracking

/-- Lagged iterate sequence $s^{(k)} = x^{(k-1)}$ initialized at `x_prev₀` for `k = 0`. -/
def xPrev {H : Type*} (x_prev₀ : H) (x : ℕ → H) : ℕ → H | 0 => x_prev₀ | k + 1 => x k

/-- Definitional unfolding of `xPrev`. -/
theorem xPrev_def {H : Type*} (x_prev₀ : H) (x : ℕ → H) (k : ℕ) :
    xPrev x_prev₀ x k = match k with | 0 => x_prev₀ | m + 1 => x m := rfl

@[simp, grind =] theorem xPrev_zero {H : Type*} (x_prev₀ : H) (x : ℕ → H) :
    xPrev x_prev₀ x 0 = x_prev₀ := rfl
@[simp, grind =] theorem xPrev_succ {H : Type*} (x_prev₀ : H) (x : ℕ → H) (k : ℕ) :
    xPrev x_prev₀ x (k + 1) = x k := rfl

/-- Auxiliary ratio $b_k = (L_k + 2\delta) / (L_k + 2\gamma)$ in `i²Piano`. -/
noncomputable def i2PianoBk (δ γ L_cand : ℝ) : ℝ := (L_cand + 2 * δ) / (L_cand + 2 * γ)

/-- Definitional unfolding of `i2PianoBk`. -/
theorem i2PianoBk_def (δ γ L_cand : ℝ) :
    i2PianoBk δ γ L_cand = (L_cand + 2 * δ) / (L_cand + 2 * γ) := rfl

/-- Inertial extrapolation weight
$\beta_k = \frac{1 + \theta(\tau)\omega}{2} \cdot \frac{b_k - 1}{b_k - 1/2}$ in `i²Piano`. -/
noncomputable def i2PianoBeta (δ γ τ ω L_cand : ℝ) : ℝ :=
  (1 + inexactTheta τ * ω) / 2 * ((i2PianoBk δ γ L_cand - 1) / (i2PianoBk δ γ L_cand - 1 / 2))

/-- Definitional unfolding of `i2PianoBeta`. -/
theorem i2PianoBeta_def (δ γ τ ω L_cand : ℝ) : i2PianoBeta δ γ τ ω L_cand =
    (1 + inexactTheta τ * ω) / 2 *
      ((i2PianoBk δ γ L_cand - 1) / (i2PianoBk δ γ L_cand - 1 / 2)) := rfl

/-- Proximal-gradient step size
$\alpha_k = (1 + \theta(\tau)\omega - 2\beta_k) / (L_k + 2\gamma)$ in `i²Piano`. -/
noncomputable def i2PianoAlpha (δ γ τ ω L_cand : ℝ) : ℝ :=
  (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) / (L_cand + 2 * γ)

/-- Definitional unfolding of `i2PianoAlpha`. -/
theorem i2PianoAlpha_def (δ γ τ ω L_cand : ℝ) : i2PianoAlpha δ γ τ ω L_cand =
    (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) / (L_cand + 2 * γ) := rfl

/-- Two-sided bounds $0 \le \beta_k \le (1 + \theta(\tau)\omega) / 2$. -/
theorem i2PianoBeta_bounds {δ γ τ ω L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hτ : 0 ≤ τ) (hω : 0 ≤ ω) (hL : 0 < L_cand) :
    0 ≤ i2PianoBeta δ γ τ ω L_cand ∧
      i2PianoBeta δ γ τ ω L_cand ≤ (1 + inexactTheta τ * ω) / 2 := by
  have hden : 0 < L_cand + 2 * γ := by linarith
  have hb_ge1 : 1 ≤ i2PianoBk δ γ L_cand := by rw [i2PianoBk_def, le_div_iff₀ hden]; linarith
  have hb_sub_pos : 0 < i2PianoBk δ γ L_cand - 1 / 2 := by linarith
  have hθ_nn : 0 ≤ (1 + inexactTheta τ * ω) / 2 :=
    div_nonneg (by linarith [mul_nonneg (inexactTheta_pos hτ).le hω]) zero_le_two
  rw [i2PianoBeta_def]; exact ⟨mul_nonneg hθ_nn (div_nonneg (by linarith) hb_sub_pos.le),
    mul_le_of_le_one_right hθ_nn (div_le_one_of_le₀ (by linarith) hb_sub_pos.le)⟩

/-- Strict positivity $\beta_k > 0$ when $\delta > \gamma$. -/
theorem i2PianoBeta_pos_of_lt {δ γ τ ω L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ < δ)
    (hτ : 0 ≤ τ) (hω : 0 ≤ ω) (hL : 0 < L_cand) : 0 < i2PianoBeta δ γ τ ω L_cand := by
  have hden : 0 < L_cand + 2 * γ := by linarith
  have hb_gt1 : 1 < i2PianoBk δ γ L_cand := by rw [i2PianoBk_def, one_lt_div hden]; linarith
  have hθ_pos : 0 < (1 + inexactTheta τ * ω) / 2 :=
    div_pos (by linarith [mul_nonneg (inexactTheta_pos hτ).le hω]) zero_lt_two
  rw [i2PianoBeta_def]; exact mul_pos hθ_pos (div_pos (by linarith) (by linarith))

/-- Alternative formula $\alpha_k = (1 + \theta(\tau)\omega - \beta_k) / (L_k + 2\delta)$. -/
theorem i2PianoAlpha_eq_div_delta {δ γ τ ω L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hL : 0 < L_cand) : i2PianoAlpha δ γ τ ω L_cand =
      (1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand) / (L_cand + 2 * δ) := by
  set b := i2PianoBk δ γ L_cand
  have hden_γ : 0 < L_cand + 2 * γ := by linarith
  have hb_ge1 : 1 ≤ b := by dsimp only [b]; rw [i2PianoBk_def, le_div_iff₀ hden_γ]; linarith
  have hb_half : b - 1 / 2 ≠ 0 := by linarith
  have hb_prod : b * (L_cand + 2 * γ) = L_cand + 2 * δ := by
    dsimp only [b]; rw [i2PianoBk_def, div_mul_cancel₀ _ hden_γ.ne']
  have hnum_rel : 1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand =
      b * (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) := by
    set S := 1 + inexactTheta τ * ω
    have hβ_mul : i2PianoBeta δ γ τ ω L_cand * (b - 1 / 2) = S / 2 * (b - 1) := by
      rw [i2PianoBeta_def]; dsimp only [b, S]; rw [mul_assoc, div_mul_cancel₀ _ hb_half]
    refine mul_right_cancel₀ hb_half ?_
    calc (S - i2PianoBeta δ γ τ ω L_cand) * (b - 1 / 2)
        = S * (b - 1 / 2) - i2PianoBeta δ γ τ ω L_cand * (b - 1 / 2) := by ring
      _ = S * (b - 1 / 2) - S / 2 * (b - 1) := by rw [hβ_mul]
      _ = b * (S * (b - 1 / 2) - 2 * (S / 2 * (b - 1))) := by ring
      _ = b * (S * (b - 1 / 2) - 2 * (i2PianoBeta δ γ τ ω L_cand * (b - 1 / 2))) := by
            rw [hβ_mul]
      _ = b * (S - 2 * i2PianoBeta δ γ τ ω L_cand) * (b - 1 / 2) := by ring
  rw [i2PianoAlpha_def, ← hb_prod, hnum_rel, mul_div_mul_left _ _ (by linarith : b ≠ 0)]

/-- Strict positivity $0 < \alpha_k$ for valid `i²Piano` parameters. -/
theorem i2PianoAlpha_pos {δ γ τ ω L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hτ : 0 ≤ τ) (hω : 0 ≤ ω) (hL : 0 < L_cand) : 0 < i2PianoAlpha δ γ τ ω L_cand := by
  rw [i2PianoAlpha_eq_div_delta hγ hγδ hL]
  have hβ := (i2PianoBeta_bounds hγ hγδ hτ hω hL).2
  have hθ_nn : 0 ≤ inexactTheta τ * ω := mul_nonneg (inexactTheta_pos hτ).le hω
  exact div_pos (by linarith) (by linarith)

/-- Uniform bounds $\frac{1 + \theta(\tau)\omega}{2(\overline{L} + 2\delta)} \le \alpha_k \le
\frac{2}{L_{\min}}$ when $L_{\min} \le L_k \le \overline{L}$. -/
theorem i2PianoAlpha_bounds {δ γ τ ω L_min L_bar L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hτ : 0 ≤ τ) (hω_lo : 0 ≤ ω) (hω_hi : ω ≤ 1) (hL_min : 0 < L_min)
    (hlo : L_min ≤ L_cand) (hhi : L_cand ≤ L_bar) :
    (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ)) ≤ i2PianoAlpha δ γ τ ω L_cand ∧
      i2PianoAlpha δ γ τ ω L_cand ≤ 2 / L_min := by
  have hL : 0 < L_cand := lt_of_lt_of_le hL_min hlo
  obtain ⟨hβ_lo, hβ_hi⟩ := i2PianoBeta_bounds hγ hγδ hτ hω_lo hL
  have hθ_nn : 0 ≤ inexactTheta τ * ω := mul_nonneg (inexactTheta_pos hτ).le hω_lo
  have hθ_le1 : inexactTheta τ * ω ≤ 1 :=
    (mul_le_mul_of_nonneg_right (inexactTheta_le_one hτ) hω_lo).trans (by linarith)
  rw [i2PianoAlpha_eq_div_delta hγ hγδ hL]; refine ⟨?_, ?_⟩
  · have hden_c : L_cand + 2 * δ ≠ 0 := by linarith
    have h1 : (1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ)) ≤
        (1 + inexactTheta τ * ω) / (2 * (L_cand + 2 * δ)) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    have h2 : (1 + inexactTheta τ * ω) / (2 * (L_cand + 2 * δ)) ≤
        (1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand) / (L_cand + 2 * δ) := by
      have hid : (1 + inexactTheta τ * ω) / (2 * (L_cand + 2 * δ)) =
          ((1 + inexactTheta τ * ω) / 2) / (L_cand + 2 * δ) := by field_simp [hden_c]
      rw [hid]; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact h1.trans h2
  · calc (1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand) / (L_cand + 2 * δ)
        ≤ 2 / (L_cand + 2 * δ) := div_le_div_of_nonneg_right (by linarith) (by linarith)
      _ ≤ 2 / L_min := div_le_div_of_nonneg_left zero_le_two hL_min (by linarith)

/-- Exact Lyapunov parameter identities
$\frac{1 + \theta(\tau)\omega}{2\alpha_k} - \frac{L_k}{2} - \frac{\beta_k}{2\alpha_k} = \delta$
and $\delta - \frac{\beta_k}{2\alpha_k} = \gamma$, bundled with parameter bounds. -/
theorem i2Piano_param_relations {δ γ τ ω L_min L_bar L_cand : ℝ} (hγ : 0 < γ) (hγδ : γ ≤ δ)
    (hτ : 0 ≤ τ) (hω_lo : 0 ≤ ω) (hω_hi : ω ≤ 1) (hL_min : 0 < L_min)
    (hlo : L_min ≤ L_cand) (hhi : L_cand ≤ L_bar) :
    (0 ≤ i2PianoBeta δ γ τ ω L_cand ∧
        i2PianoBeta δ γ τ ω L_cand ≤ (1 + inexactTheta τ * ω) / 2) ∧
      ((1 + inexactTheta τ * ω) / (2 * (L_bar + 2 * δ)) ≤ i2PianoAlpha δ γ τ ω L_cand ∧
        i2PianoAlpha δ γ τ ω L_cand ≤ 2 / L_min) ∧
      (1 + inexactTheta τ * ω) / (2 * i2PianoAlpha δ γ τ ω L_cand) - L_cand / 2 -
        i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand) = δ ∧
      δ - i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand) = γ := by
  have hL : 0 < L_cand := lt_of_lt_of_le hL_min hlo
  have hα_pos := i2PianoAlpha_pos hγ hγδ hτ hω_lo hL
  have hα_δ := i2PianoAlpha_eq_div_delta (τ := τ) (ω := ω) hγ hγδ hL
  have hden_δ : L_cand + 2 * δ ≠ 0 := by linarith
  have hden_γ : L_cand + 2 * γ ≠ 0 := by linarith
  have hrel1 : (1 + inexactTheta τ * ω) / (2 * i2PianoAlpha δ γ τ ω L_cand) - L_cand / 2 -
      i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand) = δ := by
    have hnum_ne : 1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand ≠ 0 := by
      intro h0; rw [h0, zero_div] at hα_δ; exact hα_pos.ne' hα_δ
    have hq : (1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand) /
        (2 * i2PianoAlpha δ γ τ ω L_cand) = (L_cand + 2 * δ) / 2 := by
      rw [hα_δ]; field_simp [hden_δ, hnum_ne]
    calc (1 + inexactTheta τ * ω) / (2 * i2PianoAlpha δ γ τ ω L_cand) - L_cand / 2 -
          i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand)
        = (1 + inexactTheta τ * ω - i2PianoBeta δ γ τ ω L_cand) /
            (2 * i2PianoAlpha δ γ τ ω L_cand) - L_cand / 2 := by ring
      _ = (L_cand + 2 * δ) / 2 - L_cand / 2 := by rw [hq]
      _ = δ := by ring
  have hrel2 : δ - i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand) = γ := by
    have hnum2_ne : 1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand ≠ 0 := fun h0 ↦
      hα_pos.ne' (by rw [i2PianoAlpha_def, h0, zero_div])
    have hq2 : (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) /
        (2 * i2PianoAlpha δ γ τ ω L_cand) = (L_cand + 2 * γ) / 2 := by
      rw [i2PianoAlpha_def]; field_simp [hden_γ, hnum2_ne]
    have hsub : δ - i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand) =
        (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) /
          (2 * i2PianoAlpha δ γ τ ω L_cand) - L_cand / 2 := by
      have hid : (1 + inexactTheta τ * ω) / (2 * i2PianoAlpha δ γ τ ω L_cand) -
          2 * (i2PianoBeta δ γ τ ω L_cand / (2 * i2PianoAlpha δ γ τ ω L_cand)) =
          (1 + inexactTheta τ * ω - 2 * i2PianoBeta δ γ τ ω L_cand) /
            (2 * i2PianoAlpha δ γ τ ω L_cand) := by ring
      linarith [hrel1]
    rw [hsub, hq2]; ring
  exact ⟨i2PianoBeta_bounds hγ hγδ hτ hω_lo hL,
    i2PianoAlpha_bounds hγ hγδ hτ hω_lo hω_hi hL_min hlo hhi, hrel1, hrel2⟩

section HilbertBacktracking
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Local quadratic upper-bound descent check
$f_0(y) \le f_0(x) + \langle \nabla f_0(x), y - x \rangle + \frac{L_k}{2}\|y - x\|^2$. -/
def LocalDescentCond (f₀ : H → ℝ) (L_cand : ℝ) (x y : H) : Prop :=
  f₀ y ≤ f₀ x + ⟪gradient f₀ x, y - x⟫ + L_cand / 2 * ‖y - x‖ ^ 2

/-- Definitional unfolding of `LocalDescentCond`. -/
theorem localDescentCond_def (f₀ : H → ℝ) (L_cand : ℝ) (x y : H) :
    LocalDescentCond f₀ L_cand x y =
      (f₀ y ≤ f₀ x + ⟪gradient f₀ x, y - x⟫ + L_cand / 2 * ‖y - x‖ ^ 2) := rfl
@[simp, grind =] theorem localDescentCond_iff {f₀ : H → ℝ} {L_cand : ℝ} {x y : H} :
    LocalDescentCond f₀ L_cand x y ↔
      f₀ y ≤ f₀ x + ⟪gradient f₀ x, y - x⟫ + L_cand / 2 * ‖y - x‖ ^ 2 := Iff.rfl

/-- **Finite-step termination of backtracking**: for `1 < η`, `0 < L_init`, `x ∈ dom(f₁)`, and any
candidate sequence `y_cand : ℕ → H` in `effectiveDomain f₁`, there exists `j : ℕ` at which
`LocalDescentCond f₀ (η ^ j * L_init) x (y_cand j)` holds. -/
theorem exists_backtrack_localDescentCond {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L η L_init : ℝ} (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hη : 1 < η) (hL_init : 0 < L_init)
    {x : H} (hx : x ∈ effectiveDomain f₁) {y_cand : ℕ → H}
    (hy : ∀ j, y_cand j ∈ effectiveDomain f₁) :
    ∃ j : ℕ, LocalDescentCond f₀ (η ^ j * L_init) x (y_cand j) := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (L / L_init) hη; refine ⟨j, localDescentCond_iff.2 ?_⟩
  have hLj : L ≤ η ^ j * L_init := ((div_lt_iff₀ hL_init).1 hj).le
  have hdesc := descent_lemma_on_effectiveDomain hf₁ hsm hlip hx (hy j)
  have hmul : L / 2 * ‖y_cand j - x‖ ^ 2 ≤ (η ^ j * L_init) / 2 * ‖y_cand j - x‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  linarith

/-- **Backtracking acceptance bound**: if `L_init ∈ [L_min, L_max]` and every prior trial `m < j`
failed `LocalDescentCond` at some `y_prev ∈ effectiveDomain f₁`, then the accepted parameter
`η ^ j * L_init` lies in `[L_min, max L_max (η * L)]`. -/
theorem backtrack_accepted_bounds {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L η L_min L_max L_init : ℝ} {j : ℕ} {x : H}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L) (hη : 1 < η)
    (hL_min : 0 < L_min) (hinit : L_init ∈ Icc L_min L_max) (hx : x ∈ effectiveDomain f₁)
    (hfail : ∀ m < j, ∃ y_prev ∈ effectiveDomain f₁,
      ¬ LocalDescentCond f₀ (η ^ m * L_init) x y_prev) :
    L_min ≤ η ^ j * L_init ∧ η ^ j * L_init ≤ max L_max (η * L) := by
  refine ⟨hinit.1.trans (le_mul_of_one_le_left
    (lt_of_lt_of_le hL_min hinit.1).le (one_le_pow₀ hη.le)), ?_⟩
  rcases eq_or_ne j 0 with rfl | hj0
  · rw [pow_zero, one_mul]; exact hinit.2.trans (le_max_left _ _)
  · obtain ⟨y_prev, hy_dom, hnot⟩ := hfail (j - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hj0) one_pos)
    have hlt_L : η ^ (j - 1) * L_init < L := by
      by_contra hge; push Not at hge; refine hnot (localDescentCond_iff.2 ?_)
      have hdesc := descent_lemma_on_effectiveDomain hf₁ hsm hlip hx hy_dom
      have hmul : L / 2 * ‖y_prev - x‖ ^ 2 ≤ (η ^ (j - 1) * L_init) / 2 * ‖y_prev - x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have hstep : η ^ j * L_init = η * (η ^ (j - 1) * L_init) := by
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0), pow_succ', mul_assoc]
    exact (by nlinarith [hη] : η ^ j * L_init ≤ η * L).trans (le_max_right _ _)

/-- **Trajectory generated by `i²Piano`**: parameter validity, feasible initialization, adaptive
backtracking acceptance of `L_seq k` from `[L_min, L_max]`, inexact inertial proximal step, and
local quadratic descent at every iteration `k : ℕ`. -/
structure IsI2PianoTrajectory (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_min L_max τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) : Prop where
  mem_dom_prev : x_prev₀ ∈ effectiveDomain f₁
  mem_dom_zero : x 0 ∈ effectiveDomain f₁
  gamma_pos : 0 < γ
  gamma_le_delta : γ ≤ δ
  one_lt_eta : 1 < η
  lmin_pos : 0 < L_min
  lmin_le_lmax : L_min ≤ L_max
  tau_nonneg : 0 ≤ τ
  omega_nonneg : 0 ≤ ω
  omega_le_one : ω ≤ 1
  omega_lt_one_of_tau_pos : 0 < τ → ω < 1
  backtrack_step : ∀ k : ℕ, ∃ L_init ∈ Icc L_min L_max, ∃ j : ℕ, L_seq k = η ^ j * L_init ∧
    ∀ m < j, ∃ y_rej : H, IsInexactInertialProx f₀ f₁
      (i2PianoAlpha δ γ τ ω (η ^ m * L_init)) (i2PianoBeta δ γ τ ω (η ^ m * L_init))
      τ (x k) (xPrev x_prev₀ x k) y_rej ∧ ¬ LocalDescentCond f₀ (η ^ m * L_init) (x k) y_rej
  inexact_step : ∀ k : ℕ, IsInexactInertialProx f₀ f₁
    (i2PianoAlpha δ γ τ ω (L_seq k)) (i2PianoBeta δ γ τ ω (L_seq k))
    τ (x k) (xPrev x_prev₀ x k) (x (k + 1))
  descent_step : ∀ k : ℕ, LocalDescentCond f₀ (L_seq k) (x k) (x (k + 1))

/-- Every iterate `x k` of an `i²Piano` trajectory belongs to `effectiveDomain f₁`. -/
theorem IsI2PianoTrajectory.mem_dom {f₀ : H → ℝ} {f₁ : H → EReal} {δ γ η L_min L_max τ ω : ℝ}
    {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    x k ∈ effectiveDomain f₁ := by
  cases k with | zero => exact traj.mem_dom_zero | succ m => exact (traj.inexact_step m).1

/-- Every lagged iterate `xPrev x_prev₀ x k` belongs to `effectiveDomain f₁`. -/
theorem IsI2PianoTrajectory.mem_dom_xPrev {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    xPrev x_prev₀ x k ∈ effectiveDomain f₁ := by
  cases k with | zero => exact traj.mem_dom_prev | succ m => exact traj.mem_dom m

/-- Lower bound `L_min ≤ L_seq k` along any `i²Piano` trajectory. -/
theorem IsI2PianoTrajectory.lmin_le_lseq {f₀ : H → ℝ} {f₁ : H → EReal} {δ γ η L_min L_max τ ω : ℝ}
    {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    L_min ≤ L_seq k := by
  obtain ⟨L_init, hinit, j, hLj, -⟩ := traj.backtrack_step k; rw [hLj]
  exact hinit.1.trans (le_mul_of_one_le_left
    (lt_of_lt_of_le traj.lmin_pos hinit.1).le (one_le_pow₀ traj.one_lt_eta.le))

/-- Uniform bound `L_min ≤ L_seq k ≤ max L_max (η * L)` along any `i²Piano` trajectory. -/
theorem IsI2PianoTrajectory.lseq_bounds {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    L_min ≤ L_seq k ∧ L_seq k ≤ max L_max (η * L) := by
  obtain ⟨L_init, hinit, j, hLj, hfail⟩ := traj.backtrack_step k; rw [hLj]
  exact backtrack_accepted_bounds hf₁ hsm hlip traj.one_lt_eta traj.lmin_pos hinit
    (traj.mem_dom k) fun m hm ↦ let ⟨y_rej, hy_in, hy_not⟩ := hfail m hm; ⟨y_rej, hy_in.1, hy_not⟩

/-- First accepted backtracking exponent for the exact-proximal `i²Piano` trial at `(x, s)`. -/
noncomputable def i2PianoBacktrackIdx (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x s : H) : ℕ :=
  @dite ℕ (∃ j : ℕ, LocalDescentCond f₀ (η ^ j * L_init) x (exactInertialProx f₀ f₁
      (i2PianoAlpha δ γ τ ω (η ^ j * L_init)) (i2PianoBeta δ γ τ ω (η ^ j * L_init)) x s))
    (Classical.propDecidable _) (fun h ↦ @Nat.find _ (Classical.decPred _) h) (fun _ ↦ 0)

/-- Coupled lagged-and-current iterate pair `(x^{(k-1)}, x^{(k)})` for canonical `i²Piano`. -/
noncomputable def i2PianoIterPair (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x_prev₀ x₀ : H) : ℕ → H × H
  | 0 => (x_prev₀, x₀)
  | k + 1 =>
    let p := i2PianoIterPair f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k
    let L_acc := η ^ i2PianoBacktrackIdx f₀ f₁ δ γ η L_init τ ω p.2 p.1 * L_init
    (p.2, exactInertialProx f₀ f₁ (i2PianoAlpha δ γ τ ω L_acc)
      (i2PianoBeta δ γ τ ω L_acc) p.2 p.1)

/-- Canonical `i²Piano` iterate sequence generated via `exactInertialProx` and backtracking. -/
noncomputable def i2PianoCanonicalTrajectory (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x_prev₀ x₀ : H) (k : ℕ) : H :=
  (i2PianoIterPair f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k).2
@[simp, grind =] theorem i2PianoCanonicalTrajectory_zero (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x_prev₀ x₀ : H) :
    i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ 0 = x₀ := rfl

/-- Canonical accepted Lipschitz-estimate sequence accompanying `i2PianoCanonicalTrajectory`. -/
noncomputable def i2PianoCanonicalLSeq (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x_prev₀ x₀ : H) (k : ℕ) : ℝ :=
  η ^ i2PianoBacktrackIdx f₀ f₁ δ γ η L_init τ ω
    (i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k)
    (xPrev x_prev₀ (i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀) k) * L_init

/-- Definitional unfolding of `i2PianoCanonicalLSeq`. -/
theorem i2PianoCanonicalLSeq_def (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ η L_init τ ω : ℝ) (x_prev₀ x₀ : H) (k : ℕ) :
    i2PianoCanonicalLSeq f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k =
      η ^ i2PianoBacktrackIdx f₀ f₁ δ γ η L_init τ ω
        (i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k)
        (xPrev x_prev₀ (i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀) k) *
        L_init := rfl

/-- **Unconditional existence of `i²Piano` trajectories**: for every composite problem and valid
algorithm inputs, `i2PianoCanonicalTrajectory` and `i2PianoCanonicalLSeq` satisfy
`IsI2PianoTrajectory`. -/
theorem isI2PianoTrajectory_canonical {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H}
    {L δ γ η L_min L_max L_init τ ω : ℝ} {x_prev₀ x₀ : H}
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀)
    (hlip : HasLipschitzGradOnDomain f₀ f₁ L)
    (hprev : x_prev₀ ∈ effectiveDomain f₁) (hx₀ : x₀ ∈ effectiveDomain f₁)
    (hγ : 0 < γ) (hγδ : γ ≤ δ) (hη : 1 < η) (hL_min : 0 < L_min) (hL_max : L_min ≤ L_max)
    (hinit : L_init ∈ Icc L_min L_max) (hτ : 0 ≤ τ) (hω_lo : 0 ≤ ω) (hω_hi : ω ≤ 1)
    (hω_lt : 0 < τ → ω < 1) :
    IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀
      (i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀)
      (i2PianoCanonicalLSeq f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀) := by
  set x := i2PianoCanonicalTrajectory f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀
  set L_seq := i2PianoCanonicalLSeq f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀
  have hL_init_pos : 0 < L_init := lt_of_lt_of_le hL_min hinit.1
  have hfst_eq : ∀ k : ℕ, (i2PianoIterPair f₀ f₁ δ γ η L_init τ ω x_prev₀ x₀ k).1 =
      xPrev x_prev₀ x k := fun k ↦ by cases k <;> rfl
  have hx_succ : ∀ k : ℕ, x (k + 1) = exactInertialProx f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
      (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k) := fun k ↦ by
    dsimp only [x, i2PianoCanonicalTrajectory, i2PianoIterPair, L_seq, i2PianoCanonicalLSeq]
    rw [hfst_eq k]
  have hα_cand_pos : ∀ m : ℕ, 0 < i2PianoAlpha δ γ τ ω (η ^ m * L_init) := fun m ↦
    i2PianoAlpha_pos hγ hγδ hτ hω_lo (mul_pos (pow_pos (zero_lt_one.trans hη) m) hL_init_pos)
  have hx_dom : ∀ k : ℕ, x k ∈ effectiveDomain f₁ := fun k ↦ by
    cases k with
    | zero => exact hx₀
    | succ m =>
      rw [hx_succ m]; exact exactInertialProx_mem_effectiveDomain f₀ _ hf₁ (hα_cand_pos _) _ _
  have hex_bt : ∀ k : ℕ, ∃ j : ℕ, LocalDescentCond f₀ (η ^ j * L_init) (x k)
      (exactInertialProx f₀ f₁ (i2PianoAlpha δ γ τ ω (η ^ j * L_init))
        (i2PianoBeta δ γ τ ω (η ^ j * L_init)) (x k) (xPrev x_prev₀ x k)) := fun k ↦
    exists_backtrack_localDescentCond hf₁ hsm hlip hη hL_init_pos (hx_dom k) fun j ↦
      exactInertialProx_mem_effectiveDomain f₀ _ hf₁ (hα_cand_pos j) _ _
  have hbt_eq : ∀ k : ℕ, i2PianoBacktrackIdx f₀ f₁ δ γ η L_init τ ω (x k) (xPrev x_prev₀ x k) =
      @Nat.find _ (Classical.decPred _) (hex_bt k) := fun k ↦ by
    dsimp only [i2PianoBacktrackIdx]; cases Classical.propDecidable _ with
    | isFalse hnot => exact False.elim (hnot (hex_bt k)) | isTrue _ => rfl
  exact
    { mem_dom_prev := hprev, mem_dom_zero := hx₀, gamma_pos := hγ, gamma_le_delta := hγδ
      one_lt_eta := hη, lmin_pos := hL_min, lmin_le_lmax := hL_max, tau_nonneg := hτ
      omega_nonneg := hω_lo, omega_le_one := hω_hi, omega_lt_one_of_tau_pos := hω_lt
      backtrack_step := fun k ↦ ⟨L_init, hinit, _, rfl, fun m hm ↦ by
        rw [hbt_eq k] at hm
        exact ⟨_, isInexactInertialProx_exactInertialProx hf₁ (hα_cand_pos m) hτ _ (hx_dom k),
          @Nat.find_min _ (Classical.decPred _) (hex_bt k) m hm⟩⟩
      inexact_step := fun k ↦ by
        rw [hx_succ k]
        exact isInexactInertialProx_exactInertialProx hf₁ (hα_cand_pos _) hτ _ (hx_dom k)
      descent_step := fun k ↦ by
        rw [hx_succ k]; dsimp only [L_seq, i2PianoCanonicalLSeq]; rw [hbt_eq k]
        exact @Nat.find_spec _ (Classical.decPred _) (hex_bt k) }

end HilbertBacktracking
end ParametersAndBacktracking

/-! ### Lyapunov Potential and Sufficient Decrease -/
section LyapunovDefs
variable {H : Type*} [NormedAddCommGroup H]

/-- Lyapunov merit function $\Phi(x, s) = f(x) + \delta \|x - s\|^2$ on `WithLp 2 (H × H)`. -/
noncomputable def i2PianoLyapunov (f₀ : H → ℝ) (f₁ : H → EReal) (δ : ℝ)
    (z : WithLp 2 (H × H)) : EReal :=
  TauCeti.erealCompositeObj f₀ f₁ z.fst + ((δ * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `i2PianoLyapunov`. -/
theorem i2PianoLyapunov_def (f₀ : H → ℝ) (f₁ : H → EReal) (δ : ℝ) (z : WithLp 2 (H × H)) :
    i2PianoLyapunov f₀ f₁ δ z =
      TauCeti.erealCompositeObj f₀ f₁ z.fst + ((δ * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal) := rfl
@[simp, grind =] theorem i2PianoLyapunov_apply (f₀ : H → ℝ) (f₁ : H → EReal) (δ : ℝ) (x s : H) :
    i2PianoLyapunov f₀ f₁ δ (WithLp.toLp 2 (x, s)) =
      TauCeti.erealCompositeObj f₀ f₁ x + ((δ * ‖x - s‖ ^ 2 : ℝ) : EReal) := rfl

/-- Properness of `i2PianoLyapunov` when `f₁` is a proper potential. -/
theorem isProperPotential_i2PianoLyapunov (f₀ : H → ℝ) {f₁ : H → EReal} (δ : ℝ)
    (hf₁ : IsProperPotential f₁) : IsProperPotential (i2PianoLyapunov f₀ f₁ δ) := by
  obtain ⟨hbot, z₀, hz₀⟩ := isProperPotential_iff.1 (isProperPotential_erealCompositeObj f₀ hf₁)
  refine isProperPotential_iff.2 ⟨fun z ↦ ?_, WithLp.toLp 2 (z₀, z₀), ?_⟩
  · rw [i2PianoLyapunov_def, EReal.add_ne_bot_iff]; exact ⟨hbot z.fst, EReal.coe_ne_bot _⟩
  · rw [i2PianoLyapunov_apply]; exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _)

/-- Global lower boundedness of `i2PianoLyapunov` when `f₀ + f₁` is bounded below and `0 ≤ δ`. -/
theorem bddBelow_i2PianoLyapunov {f₀ : H → ℝ} {f₁ : H → EReal} {δ : ℝ}
    (hbdd : IsCompositeBoundedBelow f₀ f₁) (hδ : 0 ≤ δ) :
    ∃ M : ℝ, ∀ z : WithLp 2 (H × H), (M : EReal) ≤ i2PianoLyapunov f₀ f₁ δ z := by
  obtain ⟨m, hm⟩ := hbdd; exact ⟨m, fun z ↦
    (hm z.fst).trans (le_add_of_nonneg_right (EReal.coe_nonneg.2 (by positivity)))⟩

/-- Lower semicontinuity of `i2PianoLyapunov` on `WithLp 2 (H × H)`. -/
theorem lowerSemicontinuous_i2PianoLyapunov [NormedSpace ℝ H]
    {f₀ : H → ℝ} {f₁ : H → EReal} {Ω₀ : Set H} (δ : ℝ)
    (hf₁ : IsProperClosedConvex f₁) (hsm : IsSmoothOnDomainClosure f₀ f₁ Ω₀) :
    LowerSemicontinuous (i2PianoLyapunov f₀ f₁ δ) := by
  have h1 : LowerSemicontinuous (fun z : WithLp 2 (H × H) ↦
      TauCeti.erealCompositeObj f₀ f₁ z.fst) :=
    (lowerSemicontinuous_erealCompositeObj hf₁ hsm).comp (WithLp.continuous_fst 2 H H)
  have h2 : Continuous (fun z : WithLp 2 (H × H) ↦ ((δ * ‖z.fst - z.snd‖ ^ 2 : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.mul
      (((WithLp.continuous_fst 2 H H).sub (WithLp.continuous_snd 2 H H)).norm.pow 2))
  exact LowerSemicontinuous.add' h1 h2.lowerSemicontinuous fun _ ↦
    EReal.continuousAt_add (Or.inr (EReal.coe_ne_bot _)) (Or.inr (EReal.coe_ne_top _))
end LyapunovDefs

section LyapunovDecrease
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Real subproblem value $h^{(k)}(x^{(k+1)}; x^{(k)}, x^{(k-1)})$ at iteration `k`. -/
noncomputable def i2PianoSubproblemVal (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  (inertialSubproblem f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
    (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k) (x (k + 1))).toReal

/-- Definitional unfolding of `i2PianoSubproblemVal`. -/
theorem i2PianoSubproblemVal_def (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) :
    i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k =
      (inertialSubproblem f₀ f₁ (i2PianoAlpha δ γ τ ω (L_seq k))
        (i2PianoBeta δ γ τ ω (L_seq k)) (x k) (xPrev x_prev₀ x k) (x (k + 1))).toReal := rfl

/-- Nonpositivity $h^{(k)}(x^{(k+1)}; x^{(k)}, x^{(k-1)}) \le 0$ along an `i²Piano` trajectory. -/
theorem i2PianoSubproblemVal_nonpos {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k ≤ 0 :=
  toReal_inertialSubproblem_nonpos_of_isInexactInertialProx hf₁
    (i2PianoAlpha_pos traj.gamma_pos traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg
      (lt_of_lt_of_le traj.lmin_pos (traj.lmin_le_lseq k)))
    traj.tau_nonneg (traj.mem_dom k) (traj.inexact_step k)

/-- Step decrease quantity $d_k = \sqrt{\gamma \|x^{(k)} - x^{(k-1)}\|^2 -
(1 - \omega) h^{(k)}(x^{(k+1)}; x^{(k)}, x^{(k-1)})}$ in `i²Piano`. -/
noncomputable def i2PianoDecreaseTerm (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (γ * ‖x k - xPrev x_prev₀ x k‖ ^ 2 -
    (1 - ω) * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k)

/-- Definitional unfolding of `i2PianoDecreaseTerm`. -/
theorem i2PianoDecreaseTerm_def (f₀ : H → ℝ) (f₁ : H → EReal)
    (δ γ τ ω : ℝ) (x_prev₀ : H) (x : ℕ → H) (L_seq : ℕ → ℝ) (k : ℕ) :
    i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq k = Real.sqrt
      (γ * ‖x k - xPrev x_prev₀ x k‖ ^ 2 -
        (1 - ω) * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k) := rfl

/-- Squared formula for `i2PianoDecreaseTerm` along any `i²Piano` trajectory. -/
theorem sq_i2PianoDecreaseTerm {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq k ^ 2 =
      γ * ‖x k - xPrev x_prev₀ x k‖ ^ 2 -
        (1 - ω) * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k := by
  rw [i2PianoDecreaseTerm_def]; refine Real.sq_sqrt ?_
  have hh := i2PianoSubproblemVal_nonpos hf₁ traj k
  nlinarith [sub_nonneg.2 traj.omega_le_one,
    mul_nonneg traj.gamma_pos.le (sq_nonneg ‖x k - xPrev x_prev₀ x k‖)]

/-- **One-step Lyapunov decrease**: along any `i²Piano` trajectory,
$\Phi(x^{(k+1)}, x^{(k)}) \le \Phi(x^{(k)}, x^{(k-1)}) - \gamma \|x^{(k)} - x^{(k-1)}\|^2 +
(1 - \omega) h^{(k)}(x^{(k+1)}; x^{(k)}, x^{(k-1)})$. -/
theorem i2Piano_lyapunov_step_le {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) (k : ℕ) :
    i2PianoLyapunov f₀ f₁ δ (WithLp.toLp 2 (x (k + 1), x k)) ≤
      i2PianoLyapunov f₀ f₁ δ (WithLp.toLp 2 (x k, xPrev x_prev₀ x k)) +
        ((-(γ * ‖x k - xPrev x_prev₀ x k‖ ^ 2) +
          (1 - ω) * i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k : ℝ) : EReal) := by
  have hLk_lo := traj.lmin_le_lseq k
  have hLk_pos : 0 < L_seq k := lt_of_lt_of_le traj.lmin_pos hLk_lo
  obtain ⟨⟨hβ_nn, _⟩, _, hrel1, hrel2⟩ := i2Piano_param_relations traj.gamma_pos
    traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg traj.omega_le_one traj.lmin_pos
    hLk_lo le_rfl
  set α_k := i2PianoAlpha δ γ τ ω (L_seq k); set β_k := i2PianoBeta δ γ τ ω (L_seq k)
  set s_k := xPrev x_prev₀ x k; set h_k := i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k
  have hα_pos :=
    i2PianoAlpha_pos traj.gamma_pos traj.gamma_le_delta traj.tau_nonneg traj.omega_nonneg hLk_pos
  have hx_dom := traj.mem_dom k; have hx1_dom := traj.mem_dom (k + 1)
  have hdesc := localDescentCond_iff.1 (traj.descent_step k)
  have hh_eq : h_k = (f₁ (x (k + 1))).toReal - (f₁ (x k)).toReal +
      ⟪gradient f₀ (x k) - (β_k / α_k) • (x k - s_k), x (k + 1) - x k⟫ +
      1 / (2 * α_k) * ‖x (k + 1) - x k‖ ^ 2 :=
    toReal_inertialSubproblem f₀ α_k β_k (x k) s_k (hf₁.ne_bot _) hx1_dom
  have hinner_split : ⟪gradient f₀ (x k) - (β_k / α_k) • (x k - s_k), x (k + 1) - x k⟫ =
      ⟪gradient f₀ (x k), x (k + 1) - x k⟫ - (β_k / α_k) * ⟪x (k + 1) - x k, x k - s_k⟫ := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_comm (x k - s_k) (x (k + 1) - x k)]
  have hyoung : (β_k / α_k) * ⟪x (k + 1) - x k, x k - s_k⟫ ≤
      β_k / (2 * α_k) * (‖x (k + 1) - x k‖ ^ 2 + ‖x k - s_k‖ ^ 2) := by
    have h2 : 2 * ⟪x (k + 1) - x k, x k - s_k⟫ ≤ ‖x (k + 1) - x k‖ ^ 2 + ‖x k - s_k‖ ^ 2 := by
      have := norm_sub_sq_real (x (k + 1) - x k) (x k - s_k)
      nlinarith [sq_nonneg ‖(x (k + 1) - x k) - (x k - s_k)‖]
    have hm := mul_le_mul_of_nonneg_left h2 (div_nonneg hβ_nn (by positivity : 0 ≤ 2 * α_k))
    have hid : β_k / (2 * α_k) * (2 * ⟪x (k + 1) - x k, x k - s_k⟫) =
        (β_k / α_k) * ⟪x (k + 1) - x k, x k - s_k⟫ := by field_simp [hα_pos.ne']
    linarith
  have hdist33 : inexactTheta τ / (2 * α_k) * ‖x (k + 1) - x k‖ ^ 2 ≤ -h_k :=
    inexact_dist_approx_sq_le hf₁ hα_pos traj.tau_nonneg hx_dom (traj.inexact_step k)
  have hω_dist : ω * h_k ≤ -((inexactTheta τ * ω) / (2 * α_k) * ‖x (k + 1) - x k‖ ^ 2) := by
    have hm := mul_le_mul_of_nonneg_left hdist33 traj.omega_nonneg
    have hid : ω * (inexactTheta τ / (2 * α_k) * ‖x (k + 1) - x k‖ ^ 2) =
        (inexactTheta τ * ω) / (2 * α_k) * ‖x (k + 1) - x k‖ ^ 2 := by ring
    linarith
  have hcoeff : 1 / (2 * α_k) - L_seq k / 2 - β_k / (2 * α_k) +
      (inexactTheta τ * ω) / (2 * α_k) = δ := by
    have hid : (1 + inexactTheta τ * ω) / (2 * α_k) =
        1 / (2 * α_k) + (inexactTheta τ * ω) / (2 * α_k) := by ring
    dsimp only [α_k, β_k] at hrel1 ⊢; linarith
  have hβ_eq : β_k / (2 * α_k) = δ - γ := by dsimp only [α_k, β_k] at hrel2 ⊢; linarith
  have hreal_ineq : (f₀ (x (k + 1)) + (f₁ (x (k + 1))).toReal) + δ * ‖x (k + 1) - x k‖ ^ 2 ≤
      (f₀ (x k) + (f₁ (x k)).toReal + δ * ‖x k - s_k‖ ^ 2) +
        (-(γ * ‖x k - s_k‖ ^ 2) + (1 - ω) * h_k) := by
    have hstep1 : f₀ (x (k + 1)) + (f₁ (x (k + 1))).toReal ≤
        f₀ (x k) + (f₁ (x k)).toReal + (1 - ω) * h_k - (1 / (2 * α_k) - L_seq k / 2 -
          β_k / (2 * α_k) + (inexactTheta τ * ω) / (2 * α_k)) * ‖x (k + 1) - x k‖ ^ 2 +
          β_k / (2 * α_k) * ‖x k - s_k‖ ^ 2 := by linarith
    rw [hcoeff, hβ_eq] at hstep1; linarith
  rw [i2PianoLyapunov_apply, i2PianoLyapunov_apply,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot _) hx1_dom,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot _) hx_dom,
    TauCeti.compositeObj_def, TauCeti.compositeObj_def,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  exact hreal_ineq

/-- **Sufficient decrease (`SufficientDecreaseCond`) for `i²Piano`** with `a_k = 1`. -/
theorem i2Piano_sufficientDecreaseCond {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) :
    SufficientDecreaseCond (i2PianoLyapunov f₀ f₁ δ) x (xPrev x_prev₀ x)
      (i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq) (fun _ ↦ 1) := by
  refine ⟨fun _ ↦ one_pos, fun k ↦ ?_⟩
  rw [xPrev_succ, one_mul, sq_i2PianoDecreaseTerm hf₁ traj k]
  have hstep := i2Piano_lyapunov_step_le hf₁ traj k
  have hx_dom := traj.mem_dom k; have hx1_dom := traj.mem_dom (k + 1)
  rw [i2PianoLyapunov_apply, i2PianoLyapunov_apply,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot _) hx1_dom,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (hf₁.ne_bot _) hx_dom,
    ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hstep ⊢
  linarith

/-- Under `IsCompositeBoundedBelow f₀ f₁`, `i2PianoDecreaseTerm` is square-summable,
`‖x k - xPrev x_prev₀ x k‖ → 0`, and when `ω < 1`, `i2PianoSubproblemVal ... k → 0`. -/
theorem i2Piano_tendsto_step_and_subproblem {f₀ : H → ℝ} {f₁ : H → EReal}
    {δ γ η L_min L_max τ ω : ℝ} {x_prev₀ : H} {x : ℕ → H} {L_seq : ℕ → ℝ}
    (hf₁ : IsProperClosedConvex f₁) (hbdd : IsCompositeBoundedBelow f₀ f₁)
    (traj : IsI2PianoTrajectory f₀ f₁ δ γ η L_min L_max τ ω x_prev₀ x L_seq) :
    Summable (fun k ↦ i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq k ^ 2) ∧
      Tendsto (fun k ↦ ‖x k - xPrev x_prev₀ x k‖) atTop (𝓝 0) ∧
      (ω < 1 → Tendsto (i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq) atTop (𝓝 0)) := by
  obtain ⟨M, hM⟩ := bddBelow_i2PianoLyapunov hbdd (traj.gamma_pos.trans_le traj.gamma_le_delta).le
  set Φ := i2PianoLyapunov f₀ f₁ δ; set d := i2PianoDecreaseTerm f₀ f₁ δ γ τ ω x_prev₀ x L_seq
  let zk : ℕ → WithLp 2 (H × H) := fun k ↦ WithLp.toLp 2 (x k, xPrev x_prev₀ x k)
  have hΦ_fin : ∀ k, Φ (zk k) = ((Φ (zk k)).toReal : EReal) := fun k ↦ by
    have hbot := (isProperPotential_i2PianoLyapunov f₀ δ hf₁.isProperPotential).ne_bot (zk k)
    have htop : Φ (zk k) ≠ ⊤ := by
      dsimp only [Φ, zk]; rw [i2PianoLyapunov_apply]
      refine EReal.add_ne_top ?_ (EReal.coe_ne_top _)
      rw [← mem_effectiveDomain_iff, effectiveDomain_erealCompositeObj]; exact traj.mem_dom k
    exact (EReal.coe_toReal htop hbot).symm
  let e : ℕ → ℝ := fun k ↦ (Φ (zk k)).toReal
  have he_ge : ∀ k, M ≤ e k := fun k ↦ EReal.coe_le_coe_iff.1 ((hM (zk k)).trans_eq (hΦ_fin k))
  have hdesc := (i2Piano_sufficientDecreaseCond hf₁ traj).2
  have he_step : ∀ k, e (k + 1) + d k ^ 2 ≤ e k := fun k ↦ by
    have h : Φ (zk (k + 1)) + ((1 * d k ^ 2 : ℝ) : EReal) ≤ Φ (zk k) := hdesc k
    rw [hΦ_fin (k + 1), hΦ_fin k, one_mul, ← EReal.coe_add, EReal.coe_le_coe_iff] at h; exact h
  have htel : ∀ N, ∑ k ∈ Finset.range N, (e k - e (k + 1)) = e 0 - e N := fun N ↦ by
    induction N with | zero => simp | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : Summable (fun k ↦ d k ^ 2) := by
    refine summable_of_sum_range_le (fun k ↦ sq_nonneg (d k)) (c := e 0 - M) fun N ↦ ?_
    have hle : ∑ k ∈ Finset.range N, d k ^ 2 ≤ ∑ k ∈ Finset.range N, (e k - e (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [he_step k]
    linarith [htel N, he_ge N]
  have hd2_lim : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hstep_sq : Tendsto (fun k ↦ ‖x k - xPrev x_prev₀ x k‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (by simpa using hd2_lim.div_const γ)
    rw [le_div_iff₀' traj.gamma_pos, sq_i2PianoDecreaseTerm hf₁ traj k]
    have hh := i2PianoSubproblemVal_nonpos hf₁ traj k; nlinarith [sub_nonneg.2 traj.omega_le_one]
  have hstep_lim : Tendsto (fun k ↦ ‖x k - xPrev x_prev₀ x k‖) atTop (𝓝 0) :=
    ((by simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hstep_sq :
      Tendsto (fun k ↦ Real.sqrt (‖x k - xPrev x_prev₀ x k‖ ^ 2)) atTop (𝓝 0))).congr
      fun k ↦ Real.sqrt_sq (norm_nonneg _)
  refine ⟨hsum, hstep_lim, fun hω_lt ↦ ?_⟩
  have h1ω_pos : 0 < 1 - ω := sub_pos.2 hω_lt
  have hnh_lim : Tendsto (fun k ↦ -i2PianoSubproblemVal f₀ f₁ δ γ τ ω x_prev₀ x L_seq k)
      atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ neg_nonneg.2 (i2PianoSubproblemVal_nonpos hf₁ traj k))
      (fun k ↦ ?_) (by simpa using hd2_lim.div_const (1 - ω))
    rw [le_div_iff₀' h1ω_pos, sq_i2PianoDecreaseTerm hf₁ traj k]
    linarith [mul_nonneg traj.gamma_pos.le (sq_nonneg ‖x k - xPrev x_prev₀ x k‖)]
  simpa using hnh_lim.neg
end LyapunovDecrease
end Papers.arxiv_2302_07545

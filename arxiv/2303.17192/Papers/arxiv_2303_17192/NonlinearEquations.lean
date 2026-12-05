module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Sublinear Convergence
   Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments",
   arXiv:2303.17192, https://arxiv.org/abs/2303.17192. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2303_17192.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Extragradient Method for Nonlinear Equations (Section 3, Option 1)

Formalization of Section 2.4 (`fwNESeq` divergence example) and Section 3 (Option 1: Extragradient /
EG+ and general one-step estimates) of Quoc Tran-Dinh's survey *Sublinear Convergence Rates of
Extragradient-Type Methods: A Survey on Classical and Recent Developments* (`arXiv:2303.17192v1`):

- Section 2.4: divergence of constant-step
  forward / gradient iteration on a monotone Lipschitz planar rotation
  (`fw_monotone_lipschitz_diverges`).
- Extragradient template `\label{eq:EG4NE}` with Option 1 ($u^k = F(x^k)$, EG / EG+):
  $y^k = x^k - (\eta / \beta) F(x^k)$, $x^{k+1} = x^k - \eta F(y^k)$, and its equivalent
  forward–backward–forward form.
- Lemma 3.1: one-step distance inequality.
- Lemma 3.2: one-step residual inequality under
  $\rho$-co-hypomonotonicity and $L$-Lipschitz continuity.
- Theorem 3.1(a): best-iterate and last-iterate
  $\mathcal{O}(1/\sqrt{k})$ convergence rates for EG (with exact solvability threshold
  $L\rho < (\sqrt{6} - 2)/12$), plus Remark 3.3 linear
  rate under $\mu$-star strong monotonicity, and unconditional joint-hypothesis witnesses.

## Main declarations

- `Papers.arxiv_2303_17192.fw_monotone_lipschitz_diverges`
- `Papers.arxiv_2303_17192.egNEStep`, `Papers.arxiv_2303_17192.egNESeq`,
  `Papers.arxiv_2303_17192.egNEYSeq`, `Papers.arxiv_2303_17192.egNESeq_succ_eq_fbfs`
- `Papers.arxiv_2303_17192.egNE_key_estimate1`
- `Papers.arxiv_2303_17192.egNE_monotonicity`
- `Papers.arxiv_2303_17192.egNE_one_step_descent`, `Papers.arxiv_2303_17192.egNE_stepsize_pos`
- `Papers.arxiv_2303_17192.egNE_best_iterate`, `Papers.arxiv_2303_17192.egNE_last_iterate`
  (Theorem 3.1(a))
- `Papers.arxiv_2303_17192.egNE_star_strongly_monotone_linear_rate`
- `Papers.arxiv_2303_17192.egNE_nonempty_witness`,
  `Papers.arxiv_2303_17192.egNE_star_strongly_monotone_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 2.4: `fw_monotone_lipschitz_diverges`
- `SurveyEG_March2023_V7.tex`, Section 3:
  - `\label{eq:EG4NE}`, `\label{eq:FBFS4NE}`: `egNEStep`, `egNESeq`, `egNEYSeq`,
    `egNESeq_succ_eq_fbfs`
  - `\label{le:EG4NE_key_estimate1}`: `egNE_key_estimate1`
  - `\label{le:EG4NE_monotonicity}`: `egNE_monotonicity`
  - `\label{th:EG4NE_convergence}` (Part (a)): `egNE_stepsize_pos`, `egNE_best_iterate`,
    `egNE_last_iterate`
  - `\label{re:EG4NE_star_strong_mono}`: `egNE_star_strongly_monotone_linear_rate`

## Formalization Notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) regarding Theorem 3.1(a):
the algebraic solvability condition for $1 - 24 L\rho(3L\rho + 1) > 0$ is
$L\rho < (\sqrt{6} - 2)/12$ (rather than $L\rho \le (3\sqrt{2} - 2)/12$).
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section Equations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Extragradient Sequence for Nonlinear Equations (Option 1) -/

/-- One step of the extragradient (EG / EG+) method for nonlinear equations (`\label{eq:EG4NE}`,
Option 1): $y = x - (\eta / \beta) F(x)$, $x^+ = x - \eta F(y)$. -/
noncomputable def egNEStep (F : H → H) (η β : ℝ) (x : H) : H :=
  x - η • F (x - (η / β) • F x)

/-- Definitional unfolding of `egNEStep`. -/
theorem egNEStep_def (F : H → H) (η β : ℝ) (x : H) :
    egNEStep F η β x = x - η • F (x - (η / β) • F x) := rfl

/-- Iterates $x^k$ of the extragradient method (`\label{eq:EG4NE}`, Option 1) starting at $x^0$. -/
noncomputable def egNESeq (F : H → H) (η β : ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | k + 1 => egNEStep F η β (egNESeq F η β x₀ k)

/-- Midpoints $y^k = x^k - (\eta / \beta) F(x^k)$ of the extragradient method. -/
noncomputable def egNEYSeq (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) : H :=
  egNESeq F η β x₀ k - (η / β) • F (egNESeq F η β x₀ k)

@[simp] theorem egNESeq_zero (F : H → H) (η β : ℝ) (x₀ : H) :
    egNESeq F η β x₀ 0 = x₀ := rfl

@[simp] theorem egNESeq_succ (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    egNESeq F η β x₀ (k + 1) =
      egNESeq F η β x₀ k - η • F (egNEYSeq F η β x₀ k) := rfl

theorem egNEYSeq_def (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    egNEYSeq F η β x₀ k = egNESeq F η β x₀ k - (η / β) • F (egNESeq F η β x₀ k) := rfl

/-- Equivalent forward–backward–forward form:
$x^{k+1} = y^k - \eta (F(y^k) - \beta^{-1} F(x^k))$. -/
theorem egNESeq_succ_eq_fbfs (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    egNESeq F η β x₀ (k + 1) =
      egNEYSeq F η β x₀ k - η • (F (egNEYSeq F η β x₀ k) - β⁻¹ • F (egNESeq F η β x₀ k)) := by
  rw [egNESeq_succ, egNEYSeq_def, smul_sub, smul_smul, div_eq_mul_inv]
  abel

/-! ### Lemma 3.1 and Lemma 3.2 -/

/-- **Lemma 3.1**: one-step distance inequality for the
extragradient template `\label{eq:EG4NE}` ($y = x - (\eta/\beta) u$, $x^+ = x - \eta F(y)$).
For any $\gamma > 0$ and any $\hat{x} \in H$:
$$\|x^+ - \hat{x}\|^2 \le \|x - \hat{x}\|^2 - \beta \|y - x\|^2
  + \frac{\eta^2}{\gamma} \|F(y) - u\|^2 - 2\eta \langle F(y), y - \hat{x} \rangle
  - (\beta - \gamma) \|x^+ - y\|^2 - (1 - \beta) \|x^+ - x\|^2.$$ -/
theorem egNE_key_estimate1 {F : H → H} {η β γ : ℝ} (hβ : β ≠ 0) (hγ : 0 < γ)
    {x y xNext u xHat : H}
    (hy : y = x - (η / β) • u) (hxNext : xNext = x - η • F y) :
    ‖xNext - xHat‖ ^ 2 ≤
      ‖x - xHat‖ ^ 2 - β * ‖y - x‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2
      - 2 * η * ⟪F y, y - xHat⟫_ℝ - (β - γ) * ‖xNext - y‖ ^ 2
      - (1 - β) * ‖xNext - x‖ ^ 2 := by
  have hstep := norm_sub_sq_step x xNext xHat
  have hdiff : xNext - x = -(η • F y) := by rw [hxNext]; abel
  have hinner1 : 2 * ⟪xNext - x, xNext - xHat⟫_ℝ = -(2 * η * ⟪F y, xNext - xHat⟫_ℝ) := by
    rw [hdiff, inner_neg_left, real_inner_smul_left]; ring
  have hu : η • u = β • (x - y) := by
    rw [hy, sub_sub_cancel, smul_smul, mul_div_cancel₀ _ hβ]
  have hsplit : 2 * η * ⟪F y, xNext - xHat⟫_ℝ =
      2 * η * ⟪F y, y - xHat⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ
      + 2 * β * ⟪x - y, xNext - y⟫_ℝ := by
    have ha : xNext - xHat = (y - xHat) + (xNext - y) := by abel
    have hb : η • F y = η • (F y - u) + β • (x - y) := by
      rw [← hu, smul_sub]; abel
    calc
      2 * η * ⟪F y, xNext - xHat⟫_ℝ
        = 2 * η * ⟪F y, y - xHat⟫_ℝ + 2 * ⟪η • F y, xNext - y⟫_ℝ := by
          rw [ha, inner_add_right, real_inner_smul_left]; ring
      _ = 2 * η * ⟪F y, y - xHat⟫_ℝ + 2 * ⟪η • (F y - u), xNext - y⟫_ℝ
          + 2 * β * ⟪x - y, xNext - y⟫_ℝ := by
          rw [hb, inner_add_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hyoung : -(2 * ⟪η • (F y - u), xNext - y⟫_ℝ) ≤
      γ * ‖xNext - y‖ ^ 2 + η ^ 2 / γ * ‖F y - u‖ ^ 2 := by
    have h1 := two_inner_le_young hγ (xNext - y) (-(η • (F y - u)))
    rw [real_inner_comm, inner_neg_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      mul_div_right_comm] at h1
    linarith
  have hpol : 2 * ⟪x - y, xNext - y⟫_ℝ =
      ‖y - x‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2 := by
    have h := two_inner_sub_sub_eq x y xNext
    rw [norm_sub_rev x y] at h
    exact h
  have hβpol : 2 * β * ⟪x - y, xNext - y⟫_ℝ =
      β * (‖y - x‖ ^ 2 + ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2) := by
    rw [← hpol]; ring
  linarith

/-- **Lemma 3.2**: one-step residual inequality for
`\label{eq:EG4NE}` when $F$ is $\rho$-co-hypomonotone ($\rho \ge 0$) and $L$-Lipschitz continuous.
For any $c > 0$ and $\omega > 0$:
$$\|F(x^+)\|^2 \le \|F(x)\|^2 - \frac{c\eta - 2(1+c)\rho}{c\eta} \|F(y) - F(x)\|^2
  + \frac{(\eta\omega + 2(1+c)\rho) L^2 \eta}{\beta^2} \|\beta F(y) - u\|^2
  - (\omega - 1) \|F(x^+) - F(y)\|^2.$$ -/
theorem egNE_monotonicity {F : H → H} {L ρ η β c ω : ℝ}
    (hF_chm : IsCoHypomonotone ρ F) (hF_lip : IsLipschitzOp L F)
    (hρ : 0 ≤ ρ) (hη : 0 < η) (hβ : β ≠ 0) (hc : 0 < c) (hω : 0 < ω)
    {x y xNext u : H}
    (hy : y = x - (η / β) • u) (hxNext : xNext = x - η • F y) :
    ‖F xNext‖ ^ 2 ≤
      ‖F x‖ ^ 2 - (c * η - 2 * (1 + c) * ρ) / (c * η) * ‖F y - F x‖ ^ 2
      + (η * ω + 2 * (1 + c) * ρ) * L ^ 2 * η / β ^ 2 * ‖β • F y - u‖ ^ 2
      - (ω - 1) * ‖F xNext - F y‖ ^ 2 := by
  have hchm := hF_chm xNext x
  have hdiff : xNext - x = -(η • F y) := by rw [hxNext]; abel
  rw [hdiff, inner_neg_right, real_inner_smul_right, inner_sub_left] at hchm
  have h1 : 0 ≤ 2 * ⟪F x, F y⟫_ℝ - 2 * ⟪F xNext, F y⟫_ℝ +
      2 * ρ / η * ‖F xNext - F x‖ ^ 2 := by
    have hmul : 0 ≤ 2 / η * (⟪F x, F y⟫_ℝ * η - ⟪F xNext, F y⟫_ℝ * η +
        ρ * ‖F xNext - F x‖ ^ 2) :=
      mul_nonneg (by positivity) (by linarith)
    have heq : 2 / η * (⟪F x, F y⟫_ℝ * η - ⟪F xNext, F y⟫_ℝ * η +
        ρ * ‖F xNext - F x‖ ^ 2) =
        2 * ⟪F x, F y⟫_ℝ - 2 * ⟪F xNext, F y⟫_ℝ + 2 * ρ / η * ‖F xNext - F x‖ ^ 2 := by
      field_simp [hη.ne']
    linarith
  have hid1 : 2 * ⟪F x, F y⟫_ℝ = ‖F x‖ ^ 2 + ‖F y‖ ^ 2 - ‖F y - F x‖ ^ 2 := by
    have h := norm_sub_sq_real (F y) (F x)
    rw [real_inner_comm (F x) (F y)] at h; linarith
  have hid2 : 2 * ⟪F xNext, F y⟫_ℝ = ‖F xNext‖ ^ 2 + ‖F y‖ ^ 2 - ‖F xNext - F y‖ ^ 2 := by
    have h := norm_sub_sq_real (F xNext) (F y); linarith
  have hyoung : ‖F xNext - F x‖ ^ 2 ≤
      (1 + c) * ‖F xNext - F y‖ ^ 2 + (1 + 1 / c) * ‖F y - F x‖ ^ 2 := by
    have hrew : F xNext - F x = (F xNext - F y) + (F y - F x) := by abel
    rw [hrew]
    exact norm_add_sq_le_young hc (F xNext - F y) (F y - F x)
  have hlip : ‖F xNext - F y‖ ^ 2 ≤ L ^ 2 * ‖xNext - y‖ ^ 2 :=
    hF_lip.norm_sub_sq_le xNext y
  have hxny : xNext - y = -((η / β) • (β • F y - u)) := by
    rw [hxNext, hy, smul_sub, smul_smul, div_mul_cancel₀ _ hβ]; abel
  have hnorm_xny : ‖xNext - y‖ ^ 2 = η ^ 2 / β ^ 2 * ‖β • F y - u‖ ^ 2 := by
    rw [hxny, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hcoeff_nn : 0 ≤ ω + 2 * (1 + c) * ρ / η := by positivity
  have hlip_scaled : (ω + 2 * (1 + c) * ρ / η) * ‖F xNext - F y‖ ^ 2 ≤
      (η * ω + 2 * (1 + c) * ρ) * L ^ 2 * η / β ^ 2 * ‖β • F y - u‖ ^ 2 := by
    calc
      (ω + 2 * (1 + c) * ρ / η) * ‖F xNext - F y‖ ^ 2
        ≤ (ω + 2 * (1 + c) * ρ / η) * (L ^ 2 * (η ^ 2 / β ^ 2 * ‖β • F y - u‖ ^ 2)) := by
          rw [← hnorm_xny]
          exact mul_le_mul_of_nonneg_left hlip hcoeff_nn
      _ = (η * ω + 2 * (1 + c) * ρ) * L ^ 2 * η / β ^ 2 * ‖β • F y - u‖ ^ 2 := by
          field_simp [hη.ne', hβ]
  have hrho_mul : 2 * ρ / η * ‖F xNext - F x‖ ^ 2 ≤
      2 * (1 + c) * ρ / η * ‖F xNext - F y‖ ^ 2 +
        2 * (1 + c) * ρ / (c * η) * ‖F y - F x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hyoung (show 0 ≤ 2 * ρ / η by positivity)
    have heq : 2 * ρ / η * ((1 + c) * ‖F xNext - F y‖ ^ 2 + (1 + 1 / c) * ‖F y - F x‖ ^ 2) =
        2 * (1 + c) * ρ / η * ‖F xNext - F y‖ ^ 2 +
          2 * (1 + c) * ρ / (c * η) * ‖F y - F x‖ ^ 2 := by
      field_simp [hη.ne', hc.ne']; ring
    linarith
  have hc_alg : 1 - 2 * (1 + c) * ρ / (c * η) = (c * η - 2 * (1 + c) * ρ) / (c * η) := by
    field_simp [hc.ne', hη.ne']
  have hsplit : (ω + 2 * (1 + c) * ρ / η) * ‖F xNext - F y‖ ^ 2 =
      ω * ‖F xNext - F y‖ ^ 2 + 2 * (1 + c) * ρ / η * ‖F xNext - F y‖ ^ 2 := by ring
  have hsplit2 : (1 - 2 * (1 + c) * ρ / (c * η)) * ‖F y - F x‖ ^ 2 =
      (c * η - 2 * (1 + c) * ρ) / (c * η) * ‖F y - F x‖ ^ 2 := by rw [hc_alg]
  linarith

/-! ### Theorem 3.1(a): Extragradient Method for Nonlinear Equations -/

/-- One-step descent inequality (eq. `\label{eq:EG4NE_key_est1_for_EG2}`) for EG on nonlinear
equations under $\rho$-star co-hypomonotonicity and $L$-Lipschitz continuity. -/
theorem egNE_one_step_descent {F : H → H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarCoHypomonotoneAt ρ F xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η) (hβ0 : 0 < β)
    (x₀ : H) (k : ℕ) :
    ‖egNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖egNESeq F η β x₀ k - xStar‖ ^ 2
      - (β - L * η) * ‖egNESeq F η β x₀ (k + 1) - egNEYSeq F η β x₀ k‖ ^ 2
      - (1 - β) * ‖egNESeq F η β x₀ (k + 1) - egNESeq F η β x₀ k‖ ^ 2
      - η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
          ‖F (egNESeq F η β x₀ k)‖ ^ 2 := by
  set xk := egNESeq F η β x₀ k
  set yk := egNEYSeq F η β x₀ k
  set xk1 := egNESeq F η β x₀ (k + 1)
  have hkey := egNE_key_estimate1 (F := F) (η := η) (β := β) (γ := L * η) hβ0.ne'
    (mul_pos hL hη) (x := xk) (y := yk) (xNext := xk1) (u := F xk) (xHat := xStar) rfl rfl
  have hlip : ‖F yk - F xk‖ ^ 2 ≤ L ^ 2 * ‖yk - xk‖ ^ 2 := hF_lip.norm_sub_sq_le yk xk
  have hstar : -(ρ * ‖F yk‖ ^ 2) ≤ ⟪F yk, yk - xStar⟫_ℝ := hF_star yk
  have hxy : ‖yk - xk‖ ^ 2 = η ^ 2 / β ^ 2 * ‖F xk‖ ^ 2 := by
    have hsub : yk - xk = -((η / β) • F xk) := by simp only [yk, xk, egNEYSeq_def]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
  have hFyk : ‖F yk‖ ^ 2 ≤ 3 * (2 * β ^ 2 + L ^ 2 * η ^ 2) / (2 * η ^ 2) * ‖yk - xk‖ ^ 2 := by
    have hy1 : ‖F yk‖ ^ 2 ≤ (1 + (1 / 2 : ℝ)) * ‖F yk - F xk‖ ^ 2 +
        (1 + 1 / (1 / 2 : ℝ)) * ‖F xk‖ ^ 2 := by
      have h1 := norm_add_sq_le_young (show (0 : ℝ) < 1 / 2 by norm_num) (F yk - F xk) (F xk)
      simpa [sub_add_cancel] using h1
    have hFxk_eq : ‖F xk‖ ^ 2 = β ^ 2 / η ^ 2 * ‖yk - xk‖ ^ 2 := by
      rw [hxy]; field_simp [hβ0.ne', hη.ne']
    have halg : (1 + (1 / 2 : ℝ)) * (L ^ 2 * ‖yk - xk‖ ^ 2) +
        (1 + 1 / (1 / 2 : ℝ)) * (β ^ 2 / η ^ 2 * ‖yk - xk‖ ^ 2) =
        3 * (2 * β ^ 2 + L ^ 2 * η ^ 2) / (2 * η ^ 2) * ‖yk - xk‖ ^ 2 := by
      field_simp [hη.ne']; ring
    linarith
  have hlip_scaled : η ^ 2 / (L * η) * ‖F yk - F xk‖ ^ 2 ≤ L * η * ‖yk - xk‖ ^ 2 := by
    have hnn : 0 ≤ η ^ 2 / (L * η) := by positivity
    calc
      η ^ 2 / (L * η) * ‖F yk - F xk‖ ^ 2
        ≤ η ^ 2 / (L * η) * (L ^ 2 * ‖yk - xk‖ ^ 2) := mul_le_mul_of_nonneg_left hlip hnn
      _ = L * η * ‖yk - xk‖ ^ 2 := by field_simp [hL.ne', hη.ne']
  have hrho_scaled : 2 * η * ρ * ‖F yk‖ ^ 2 ≤
      3 * ρ * (2 * β ^ 2 + L ^ 2 * η ^ 2) / η * ‖yk - xk‖ ^ 2 := by
    have hnn : 0 ≤ 2 * η * ρ := by positivity
    calc
      2 * η * ρ * ‖F yk‖ ^ 2
        ≤ 2 * η * ρ * (3 * (2 * β ^ 2 + L ^ 2 * η ^ 2) / (2 * η ^ 2) * ‖yk - xk‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hFyk hnn
      _ = 3 * ρ * (2 * β ^ 2 + L ^ 2 * η ^ 2) / η * ‖yk - xk‖ ^ 2 := by
          field_simp [hη.ne']
  have hstar_scaled : -2 * η * ⟪F yk, yk - xStar⟫_ℝ ≤ 2 * η * ρ * ‖F yk‖ ^ 2 := by nlinarith
  have hcomb :
      (β - L * η - 3 * ρ * (2 * β ^ 2 + L ^ 2 * η ^ 2) / η) * ‖yk - xk‖ ^ 2 =
        η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 * ‖F xk‖ ^ 2 := by
    rw [hxy]; field_simp [hβ0.ne', hη.ne']; ring
  linarith

/-- Positivity of the EG stepsize quadratic $\eta\beta - 6\beta^2\rho - (3L\rho + 1) L \eta^2 > 0$
and $L\eta < \beta$ from the open-interval stepsize condition `\label{eq:EG4NE_stepsize1}` under
$1 - 24 L\rho (3L\rho + 1) > 0$ (equivalently $L\rho < (\sqrt{6} - 2) / 12$). -/
theorem egNE_stepsize_pos {L ρ η β : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β)
    (hdisc : 0 < 1 - 24 * L * ρ * (3 * L * ρ + 1))
    (hη_lo : β * (1 - Real.sqrt (1 - 24 * L * ρ * (3 * L * ρ + 1))) /
        (2 * L * (3 * L * ρ + 1)) < η)
    (hη_hi : η < β * (1 + Real.sqrt (1 - 24 * L * ρ * (3 * L * ρ + 1))) /
        (2 * L * (3 * L * ρ + 1))) :
    0 < η ∧ L * η < β ∧ 0 < η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 := by
  set D := 1 - 24 * L * ρ * (3 * L * ρ + 1)
  have hA : 0 < 2 * L * (3 * L * ρ + 1) := by positivity
  have hsqrt_le : Real.sqrt D ≤ 1 := by
    have hD_le : D ≤ 1 := by nlinarith
    exact (Real.sqrt_le_sqrt hD_le).trans_eq Real.sqrt_one
  have hη_pos : 0 < η := by
    have hlo_nn : 0 ≤ β * (1 - Real.sqrt D) / (2 * L * (3 * L * ρ + 1)) := by
      apply div_nonneg (mul_nonneg hβ0.le (by linarith)) hA.le
    linarith
  have hLη_lt : L * η < β := by
    have hhi_le : β * (1 + Real.sqrt D) / (2 * L * (3 * L * ρ + 1)) ≤ β / L := by
      rw [div_le_div_iff₀ hA hL]
      have h1 : 1 + Real.sqrt D ≤ 2 * (3 * L * ρ + 1) := by nlinarith
      nlinarith [mul_pos hβ0 hL]
    have h1 : η < β / L := hη_hi.trans_le hhi_le
    exact (lt_div_iff₀' hL).mp h1
  have hquad : 0 < η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 := by
    have h1 : β * (1 - Real.sqrt D) < 2 * L * (3 * L * ρ + 1) * η := by
      linarith [(div_lt_iff₀ hA).mp hη_lo]
    have h2 : 2 * L * (3 * L * ρ + 1) * η < β * (1 + Real.sqrt D) := by
      linarith [(lt_div_iff₀ hA).mp hη_hi]
    have hprod : 0 < (2 * L * (3 * L * ρ + 1) * η - β * (1 - Real.sqrt D)) *
        (β * (1 + Real.sqrt D) - 2 * L * (3 * L * ρ + 1) * η) :=
      mul_pos (by linarith) (by linarith)
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc.le
    have hfactor :
        (2 * L * (3 * L * ρ + 1) * η - β * (1 - Real.sqrt D)) *
          (β * (1 + Real.sqrt D) - 2 * L * (3 * L * ρ + 1) * η) =
          4 * L * (3 * L * ρ + 1) *
            (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) := by
      have : β ^ 2 * (Real.sqrt D ^ 2 - 1) =
          -24 * β ^ 2 * L * ρ * (3 * L * ρ + 1) := by
        rw [hsq]; simp only [D]; ring
      nlinarith
    rw [hfactor] at hprod
    have hpos4 : 0 < 4 * L * (3 * L * ρ + 1) := by positivity
    exact pos_of_mul_pos_right hprod hpos4.le
  exact ⟨hη_pos, hLη_lt, hquad⟩

/-- **Theorem 3.1(a)** (`\label{th:EG4NE_convergence}`, best-iterate rate):
for the extragradient method (`\label{eq:EG4NE}`, Option 1) with $\beta \in (0, 1]$, $L$-Lipschitz
$F$, $\rho$-star co-hypomonotone at $x^\star$, and stepsize $\eta > 0$ satisfying
$\eta\beta - 6\beta^2\rho - (3L\rho + 1)L\eta^2 > 0$:
- `‖x^{k+1} - x*‖ ≤ ‖x^k - x*‖` (Fejér monotonicity at `xStar`);
- best-iterate and average bound `\label{eq:EG4NE_convergence_est1a}` with
  $C_\rho = \beta^2 / (\eta(\eta\beta - 6\beta^2\rho - (3L\rho + 1)L\eta^2))$;
- vanishing limits $\lim_{k\to\infty} \|x^k - y^k\| = \lim_{k\to\infty} \|F(x^k)\| =
  \lim_{k\to\infty} \|F(y^k)\| = 0$. -/
theorem egNE_best_iterate {F : H → H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarCoHypomonotoneAt ρ F xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2)
    (x₀ : H) :
    let Cρ := β ^ 2 / (η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2))
    0 < Cρ ∧
    (∀ k, ‖egNESeq F η β x₀ (k + 1) - xStar‖ ≤ ‖egNESeq F η β x₀ k - xStar‖) ∧
    (∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (egNESeq F η β x₀ l)‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η β x₀ j)‖ ^ 2) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η β x₀ j)‖ ^ 2) / ((k : ℝ) + 1) ≤
        Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖egNESeq F η β x₀ k - egNEYSeq F η β x₀ k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (egNESeq F η β x₀ k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (egNEYSeq F η β x₀ k)‖) atTop (𝓝 0) := by
  intro Cρ
  have hCρ_pos : 0 < Cρ := by positivity
  have hLη_lt : L * η < β := by
    have hnn1 : 0 ≤ 6 * β ^ 2 * ρ := by positivity
    have hnn2 : 0 ≤ 3 * L ^ 2 * ρ * η ^ 2 := by positivity
    nlinarith
  have hcoeff_pos : 0 < η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 := by
    positivity
  have hstep : ∀ l,
      ‖egNESeq F η β x₀ (l + 1) - xStar‖ ^ 2 ≤
        ‖egNESeq F η β x₀ l - xStar‖ ^ 2 -
          η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
            ‖F (egNESeq F η β x₀ l)‖ ^ 2 := by
    intro l
    have hd := egNE_one_step_descent hF_lip hF_star hL hρ hη hβ0 x₀ l
    have h1 : 0 ≤ (β - L * η) * ‖egNESeq F η β x₀ (l + 1) - egNEYSeq F η β x₀ l‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (1 - β) * ‖egNESeq F η β x₀ (l + 1) - egNESeq F η β x₀ l‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith
  have hfejer : ∀ k, ‖egNESeq F η β x₀ (k + 1) - xStar‖ ≤ ‖egNESeq F η β x₀ k - xStar‖ := by
    intro k
    have hsq : ‖egNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 ≤ ‖egNESeq F η β x₀ k - xStar‖ ^ 2 := by
      have hs := hstep k
      have hnn : 0 ≤ η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
          ‖F (egNESeq F η β x₀ k)‖ ^ 2 := mul_nonneg hcoeff_pos.le (sq_nonneg _)
      linarith
    nlinarith [norm_nonneg (egNESeq F η β x₀ (k + 1) - xStar),
      norm_nonneg (egNESeq F η β x₀ k - xStar)]
  have hsum_bound : ∀ n,
      ∑ l ∈ Finset.range n, ‖F (egNESeq F η β x₀ l)‖ ^ 2 ≤ Cρ * ‖x₀ - xStar‖ ^ 2 := by
    intro n
    have htel := sum_le_sub_of_step_le
      (V := fun l ↦ ‖egNESeq F η β x₀ l - xStar‖ ^ 2)
      (d := fun l ↦ η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
        ‖F (egNESeq F η β x₀ l)‖ ^ 2) hstep n
    rw [← Finset.mul_sum, egNESeq_zero] at htel
    have hle : η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
        ∑ l ∈ Finset.range n, ‖F (egNESeq F η β x₀ l)‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
      linarith [sq_nonneg ‖egNESeq F η β x₀ n - xStar‖]
    have hmul := mul_le_mul_of_nonneg_left hle hCρ_pos.le
    have hcancel :
        Cρ * (η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2) = 1 := by
      set d := η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2
      have hd : d ≠ 0 := hdenom.ne'
      change β ^ 2 / (η * d) * (η * d / β ^ 2) = 1
      field_simp [hβ0.ne', hη.ne', hd]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have havg : ∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (egNESeq F η β x₀ l)‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η β x₀ j)‖ ^ 2) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η β x₀ j)‖ ^ 2) / ((k : ℝ) + 1) ≤
        Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) :=
    fun k ↦ exists_le_avg_of_sum_le k (hsum_bound (k + 1))
  have htend_Fx_sq : Tendsto (fun k ↦ ‖F (egNESeq F η β x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun l ↦ sq_nonneg _) hsum_bound
  have htend_Fx : Tendsto (fun k ↦ ‖F (egNESeq F η β x₀ k)‖) atTop (𝓝 0) := by
    have hsqrt := htend_Fx_sq.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have htend_xy : Tendsto (fun k ↦ ‖egNESeq F η β x₀ k - egNEYSeq F η β x₀ k‖) atTop (𝓝 0) := by
    have hrew : (fun k ↦ ‖egNESeq F η β x₀ k - egNEYSeq F η β x₀ k‖) =
        fun k ↦ (η / β) * ‖F (egNESeq F η β x₀ k)‖ := by
      funext k
      rw [egNEYSeq_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hη hβ0)]
    rw [hrew]
    simpa using htend_Fx.const_mul (η / β)
  have htend_Fy : Tendsto (fun k ↦ ‖F (egNEYSeq F η β x₀ k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (htend_xy.const_mul L).add htend_Fx)
    have htri : ‖F (egNEYSeq F η β x₀ k)‖ ≤
        ‖F (egNEYSeq F η β x₀ k) - F (egNESeq F η β x₀ k)‖ + ‖F (egNESeq F η β x₀ k)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (F (egNEYSeq F η β x₀ k) - F (egNESeq F η β x₀ k)) (F (egNESeq F η β x₀ k))
    have hlip := hF_lip (egNEYSeq F η β x₀ k) (egNESeq F η β x₀ k)
    rw [norm_sub_rev (egNEYSeq F η β x₀ k) (egNESeq F η β x₀ k)] at hlip
    linarith
  exact ⟨hCρ_pos, hfejer, havg, htend_xy, htend_Fx, htend_Fy⟩

/-- **Theorem 3.1(a)** (`\label{th:EG4NE_convergence}`, last-iterate rate
`\label{eq:EG4NE_convergence_est1b}`):
for $\beta = 1$ and $\rho$-co-hypomonotone $L$-Lipschitz $F$ with $F(x^\star) = 0$ and stepsize
$\eta > 0$ satisfying $\eta - 6\rho - (3L\rho + 1)L\eta^2 > 0$:
- $\psi := 1 - 4\rho / \eta - L^2 \eta (\eta + 4\rho) > 0$;
- $\|F(x^{k+1})\|^2 \le \|F(x^k)\|^2 - \psi \|F(y^k) - F(x^k)\|^2$;
- $\|F(x^k)\| \le \sqrt{C_\rho} \|x^0 - x^\star\| / \sqrt{k + 1}$. -/
theorem egNE_last_iterate {F : H → H} {L ρ η : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_chm : IsCoHypomonotone ρ F) (hxStar : F xStar = 0)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hdenom : 0 < η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2)
    (x₀ : H) :
    let Cρ := 1 / (η * (η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2))
    let ψ := 1 - 4 * ρ / η - L ^ 2 * η * (η + 4 * ρ)
    0 < ψ ∧
    (∀ k, ‖F (egNESeq F η 1 x₀ (k + 1))‖ ^ 2 ≤
      ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 -
        ψ * ‖F (egNEYSeq F η 1 x₀ k) - F (egNESeq F η 1 x₀ k)‖ ^ 2) ∧
    (∀ k, ‖F (egNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt Cρ * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1)) := by
  intro Cρ ψ
  have hLη_lt : L * η < 1 := by
    have h1 : 0 ≤ 6 * ρ + 3 * L ^ 2 * ρ * η ^ 2 := by positivity
    have h2 : L * η ^ 2 < η := by nlinarith
    have h3 : η * (L * η) < η * 1 := by nlinarith
    exact lt_of_mul_lt_mul_left h3 hη.le
  have hψ_pos : 0 < ψ := by
    have hmul : 0 < η * ψ := by
      have hrew : η * ψ = (η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2) +
          ρ * (2 - (L * η) ^ 2) + L * η ^ 2 * (1 - L * η) := by
        simp only [ψ]; field_simp [hη.ne']; ring
      have h1 : 0 ≤ ρ * (2 - (L * η) ^ 2) :=
        mul_nonneg hρ (by nlinarith [mul_nonneg hL.le hη.le])
      have h2 : 0 ≤ L * η ^ 2 * (1 - L * η) := mul_nonneg (by positivity) (by linarith)
      linarith
    exact pos_of_mul_pos_right hmul hη.le
  have hmono : ∀ k, ‖F (egNESeq F η 1 x₀ (k + 1))‖ ^ 2 ≤
      ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 -
        ψ * ‖F (egNEYSeq F η 1 x₀ k) - F (egNESeq F η 1 x₀ k)‖ ^ 2 := by
    intro k
    have hm := egNE_monotonicity hF_chm hF_lip hρ hη one_ne_zero zero_lt_one zero_lt_one
      (x := egNESeq F η 1 x₀ k) (y := egNEYSeq F η 1 x₀ k)
      (xNext := egNESeq F η 1 x₀ (k + 1)) (u := F (egNESeq F η 1 x₀ k)) rfl rfl
    simp only [one_smul, one_pow, div_one, sub_self, zero_mul, sub_zero] at hm
    have halg :
        (1 * η - 2 * (1 + 1) * ρ) / (1 * η) - (η * 1 + 2 * (1 + 1) * ρ) * L ^ 2 * η = ψ := by
      simp only [ψ]; field_simp [hη.ne']; ring
    rw [← halg]
    linarith
  have hantitone : Antitone (fun k ↦ ‖F (egNESeq F η 1 x₀ k)‖ ^ 2) :=
    antitone_nat_of_succ_le fun k ↦ by
      have hm := hmono k
      have hnn : 0 ≤ ψ * ‖F (egNEYSeq F η 1 x₀ k) - F (egNESeq F η 1 x₀ k)‖ ^ 2 :=
        mul_nonneg hψ_pos.le (sq_nonneg _)
      linarith
  have hbest := egNE_best_iterate hF_lip (hF_chm.isFunStarCoHypomonotoneAt hxStar)
    hL hρ zero_lt_one le_rfl hη (by simpa using hdenom) x₀
  have hlast : ∀ k, ‖F (egNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt Cρ * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, _, havg_all, _, _, _⟩ := hbest
    obtain ⟨_, _, _, havg_le⟩ := havg_all k
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcard : ((Finset.range (k + 1)).card : ℝ) = (k : ℝ) + 1 := by
      simp [Finset.card_range]
    have hle_sum : ((k : ℝ) + 1) * ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 ≤
        ∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η 1 x₀ j)‖ ^ 2 := by
      calc
        ((k : ℝ) + 1) * ‖F (egNESeq F η 1 x₀ k)‖ ^ 2
          = ∑ _j ∈ Finset.range (k + 1), ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η 1 x₀ j)‖ ^ 2 :=
            Finset.sum_le_sum fun j hj ↦ hantitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hsq : ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 ≤ Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
      have h1 : ‖F (egNESeq F η 1 x₀ k)‖ ^ 2 ≤
          (∑ j ∈ Finset.range (k + 1), ‖F (egNESeq F η 1 x₀ j)‖ ^ 2) / ((k : ℝ) + 1) :=
        (le_div_iff₀ hkpos).mpr (by linarith)
      have hC_eq : (1 : ℝ) ^ 2 / (η * (η * 1 - 6 * 1 ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2)) =
          Cρ := by simp only [Cρ]; ring
      rw [hC_eq] at havg_le
      exact h1.trans havg_le
    have hCρ_nn : 0 ≤ Cρ := by positivity
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg hCρ_nn (sq_nonneg _)),
      Real.sqrt_mul hCρ_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  exact ⟨hψ_pos, hmono, hlast⟩

/-! ### Remark 3.3: Linear Convergence under Star Strong Monotonicity -/

/-- **Remark 3.3**: if $F$ is $L$-Lipschitz continuous and
$\mu$-star strongly monotone at $x^\star$ ($\langle F(x), x - x^\star \rangle \ge
\mu \|x - x^\star\|^2$ for all $x \in H$), then for $\beta = 1$ and $\eta \in (0, 1/L)$, the
extragradient iterates satisfy the linear contraction
$\|x^{k+1} - x^\star\|^2 \le (1 - \eta^2 (1 - L^2 \eta^2) \mu^2) \|x^k - x^\star\|^2$
with contraction factor $\varphi = 1 - \eta^2 (1 - L^2 \eta^2) \mu^2 \in (0, 1)$. -/
theorem egNE_star_strongly_monotone_linear_rate {F : H → H} {L μ η : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F)
    (hF_smono : ∀ x : H, μ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L) (hη : 0 < η) (hLη : L * η < 1)
    (x₀ : H) :
    let φ := 1 - η ^ 2 * (1 - L ^ 2 * η ^ 2) * μ ^ 2
    0 < φ ∧ φ < 1 ∧
    (∀ k, ‖egNESeq F η 1 x₀ (k + 1) - xStar‖ ^ 2 ≤
      φ * ‖egNESeq F η 1 x₀ k - xStar‖ ^ 2) ∧
    (∀ k, ‖egNESeq F η 1 x₀ k - xStar‖ ^ 2 ≤ φ ^ k * ‖x₀ - xStar‖ ^ 2) := by
  intro φ
  have h1mL : 0 < 1 - L ^ 2 * η ^ 2 := by nlinarith [mul_nonneg hL.le hη.le]
  have hφ_lt : φ < 1 := by
    have : 0 < η ^ 2 * (1 - L ^ 2 * η ^ 2) * μ ^ 2 := by positivity
    simp only [φ]; linarith
  have hφ_pos : 0 < φ := by
    have h4 : μ ^ 2 ≤ L ^ 2 := by nlinarith
    have : 0 < 1 - μ ^ 2 * η ^ 2 + L ^ 2 * μ ^ 2 * η ^ 4 := by
      have : (L * μ * η ^ 2 - μ / (2 * L)) ^ 2 + (1 - μ ^ 2 / (4 * L ^ 2)) =
          1 - μ ^ 2 * η ^ 2 + L ^ 2 * μ ^ 2 * η ^ 4 := by
        field_simp [hL.ne']; ring
      have hq : μ ^ 2 / (4 * L ^ 2) ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      nlinarith [sq_nonneg (L * μ * η ^ 2 - μ / (2 * L))]
    simp only [φ]; linarith
  have hstep : ∀ k, ‖egNESeq F η 1 x₀ (k + 1) - xStar‖ ^ 2 ≤
      φ * ‖egNESeq F η 1 x₀ k - xStar‖ ^ 2 := by
    intro k
    set xk := egNESeq F η 1 x₀ k
    set yk := egNEYSeq F η 1 x₀ k
    set xk1 := egNESeq F η 1 x₀ (k + 1)
    have hkey := egNE_key_estimate1 (F := F) (η := η) (β := 1) (γ := 1) one_ne_zero zero_lt_one
      (x := xk) (y := yk) (xNext := xk1) (u := F xk) (xHat := xStar) rfl rfl
    simp only [sub_self, zero_mul, sub_zero, one_mul, div_one] at hkey
    have hlip := hF_lip.norm_sub_sq_le yk xk
    have hs_yk : 0 ≤ ⟪F yk, yk - xStar⟫_ℝ :=
      (mul_nonneg hμ.le (sq_nonneg _)).trans (hF_smono yk)
    have hxy : ‖yk - xk‖ ^ 2 = η ^ 2 * ‖F xk‖ ^ 2 := by
      have hsub : yk - xk = -(η • F xk) := by
        simp only [yk, xk, egNEYSeq_def, div_one]; abel
      rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hFx_lb : μ ^ 2 * ‖xk - xStar‖ ^ 2 ≤ ‖F xk‖ ^ 2 := by
      have hcs : ⟪F xk, xk - xStar⟫_ℝ ≤ ‖F xk‖ * ‖xk - xStar‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h1 : μ * ‖xk - xStar‖ ^ 2 ≤ ‖F xk‖ * ‖xk - xStar‖ := (hF_smono xk).trans hcs
      by_cases hx0 : ‖xk - xStar‖ = 0
      · rw [hx0]; simp
      · have hpos : 0 < ‖xk - xStar‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
        have h2 : μ * ‖xk - xStar‖ ≤ ‖F xk‖ := by nlinarith
        nlinarith [norm_nonneg (F xk)]
    have hmul : η ^ 2 * (1 - L ^ 2 * η ^ 2) * (μ ^ 2 * ‖xk - xStar‖ ^ 2) ≤
        (1 - L ^ 2 * η ^ 2) * ‖yk - xk‖ ^ 2 := by
      rw [hxy]
      have hnn : 0 ≤ η ^ 2 * (1 - L ^ 2 * η ^ 2) := by positivity
      have := mul_le_mul_of_nonneg_left hFx_lb hnn
      linarith
    have hlip' : η ^ 2 * ‖F yk - F xk‖ ^ 2 ≤ L ^ 2 * η ^ 2 * ‖yk - xk‖ ^ 2 := by
      nlinarith [sq_nonneg η]
    simp only [φ]
    nlinarith
  have hpow : ∀ k, ‖egNESeq F η 1 x₀ k - xStar‖ ^ 2 ≤ φ ^ k * ‖x₀ - xStar‖ ^ 2 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      calc
        ‖egNESeq F η 1 x₀ (m + 1) - xStar‖ ^ 2
          ≤ φ * ‖egNESeq F η 1 x₀ m - xStar‖ ^ 2 := hstep m
        _ ≤ φ * (φ ^ m * ‖x₀ - xStar‖ ^ 2) := mul_le_mul_of_nonneg_left ih hφ_pos.le
        _ = φ ^ (m + 1) * ‖x₀ - xStar‖ ^ 2 := by rw [pow_succ']; ring
  exact ⟨hφ_pos, hφ_lt, hstep, hpow⟩

end Equations

section ForwardDivergence

/-- **Section 2.4 divergence example**:
on `EuclideanSpace ℝ (Fin 2)`, the planar rotation $F(x_0, x_1) = (x_1, -x_0)$
(`MonotoneOperator.planarSpiralOp 0 (-1)`) is monotone and $1$-Lipschitz with $F(0) = 0$, yet for
every constant stepsize $\eta > 0$ and every nonzero starting point $x^0 \ne 0$, the forward
iterates $x^{k+1} = x^k - \eta F(x^k)$ satisfy $\|x^k\|^2 = (1 + \eta^2)^k \|x^0\|^2$ and
diverge to $+\infty$ in norm. -/
theorem fw_monotone_lipschitz_diverges :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      MonotoneOperator.planarSpiralOp 0 (-1)
    IsMonotoneOperator F ∧
    IsLipschitzOp 1 F ∧
    F 0 = 0 ∧
    ∀ (η : ℝ), 0 < η → ∀ (x₀ : EuclideanSpace ℝ (Fin 2)), x₀ ≠ 0 →
      (∀ k : ℕ, ‖fwNESeq F η x₀ k‖ ^ 2 = (1 + η ^ 2) ^ k * ‖x₀‖ ^ 2) ∧
      Tendsto (fun k ↦ ‖fwNESeq F η x₀ k‖) atTop atTop := by
  intro F
  have hmono : IsMonotoneOperator F := fun x y ↦ by
    rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.inner_planarSpiralOp_self,
      zero_mul]
  have hlip : IsLipschitzOp 1 F := fun x y ↦ by
    have hsq : ‖F x - F y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.norm_sq_planarSpiralOp]; ring
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  refine ⟨hmono, hlip, MonotoneOperator.planarSpiralOp_zero 0 (-1), fun η hη x₀ hx₀ ↦ ?_⟩
  have hnorm : ∀ k : ℕ, ‖fwNESeq F η x₀ k‖ ^ 2 = (1 + η ^ 2) ^ k * ‖x₀‖ ^ 2 := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      set xm := fwNESeq F η x₀ m
      have hin : ⟪xm, F xm⟫_ℝ = 0 := by
        rw [real_inner_comm, MonotoneOperator.inner_planarSpiralOp_self, zero_mul]
      have hF : ‖F xm‖ ^ 2 = ‖xm‖ ^ 2 := by rw [MonotoneOperator.norm_sq_planarSpiralOp]; ring
      rw [fwNESeq_succ, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right, hin, hF, ih, pow_succ']
      ring
  refine ⟨hnorm, ?_⟩
  have hx₀_pos : 0 < ‖x₀‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx₀)
  have hpow : Tendsto (fun k : ℕ ↦ (1 + η ^ 2) ^ k * ‖x₀‖ ^ 2) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by nlinarith)).atTop_mul_const hx₀_pos
  rw [Filter.tendsto_atTop_atTop] at hpow ⊢
  refine fun B ↦ (hpow (max B 0 ^ 2)).imp fun K hK k hk ↦ ?_
  have hle : max B 0 ^ 2 ≤ ‖fwNESeq F η x₀ k‖ ^ 2 := (hnorm k).symm ▸ hK k hk
  exact (le_max_left B 0).trans (by nlinarith [norm_nonneg (fwNESeq F η x₀ k), le_max_right B 0])

end ForwardDivergence

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` for
Section 3 (Option 1: extragradient method) using the non-monotone $1$-Lipschitz
$(200/10001)$-co-hypomonotone spiral operator `MonotoneOperator.planarSpiralOp (-200/10001)
(9999/10001)`, jointly witnessing `egNE_monotonicity`, `egNE_one_step_descent`,
`egNE_best_iterate`, and `egNE_last_iterate` with $x^0 \ne 0$, $F(x^0) \ne 0$, and $\rho > 0$. -/
theorem egNE_nonempty_witness :
    let ρ : ℝ := 200 / 10001
    let b : ℝ := 9999 / 10001
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      MonotoneOperator.planarSpiralOp (-ρ) b
    let L : ℝ := 1; let β : ℝ := 1; let η : ℝ := 1 / 2; let c : ℝ := 1; let ω : ℝ := 1
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let y₀ : EuclideanSpace ℝ (Fin 2) := egNEYSeq F η β x₀ 0
    let x₁ : EuclideanSpace ℝ (Fin 2) := egNESeq F η β x₀ 1
    x₀ ≠ 0 ∧ F x₀ ≠ 0 ∧ 0 < ρ ∧ 0 ≤ ρ ∧ ¬ IsMonotoneOperator F ∧
    IsCoHypomonotone ρ F ∧ IsLipschitzOp L F ∧ F xStar = 0 ∧
    IsFunStarCoHypomonotoneAt ρ F xStar ∧
    0 < L ∧ 0 < β ∧ β ≤ 1 ∧ β ≠ 0 ∧ 0 < η ∧ 0 < c ∧ 0 < ω ∧
    y₀ = x₀ - (η / β) • F x₀ ∧ x₁ = x₀ - η • F y₀ ∧
    0 < 1 - 24 * L * ρ * (3 * L * ρ + 1) ∧
    0 < η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 ∧
    0 < η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2 ∧
    (‖F x₁‖ ^ 2 ≤ ‖F x₀‖ ^ 2 - (c * η - 2 * (1 + c) * ρ) / (c * η) * ‖F y₀ - F x₀‖ ^ 2 +
      (η * ω + 2 * (1 + c) * ρ) * L ^ 2 * η / β ^ 2 * ‖β • F y₀ - F x₀‖ ^ 2 -
      (ω - 1) * ‖F x₁ - F y₀‖ ^ 2) ∧
    (‖egNESeq F η β x₀ 1 - xStar‖ ^ 2 ≤ ‖egNESeq F η β x₀ 0 - xStar‖ ^ 2 -
      (β - L * η) * ‖egNESeq F η β x₀ 1 - egNEYSeq F η β x₀ 0‖ ^ 2 -
      (1 - β) * ‖egNESeq F η β x₀ 1 - egNESeq F η β x₀ 0‖ ^ 2 -
      η * (η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2) / β ^ 2 *
        ‖F (egNESeq F η β x₀ 0)‖ ^ 2) ∧
    (∀ k, ‖egNESeq F η β x₀ (k + 1) - xStar‖ ≤ ‖egNESeq F η β x₀ k - xStar‖) ∧
    (∀ k, ‖F (egNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt (1 / (η * (η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2))) *
        ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1)) := by
  intro ρ b F L β η c ω xStar x₀ y₀ x₁
  have hab : (-ρ) ^ 2 + b ^ 2 = 1 := by norm_num [ρ, b]
  have hx₀_norm : ‖x₀‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial]
    change (1 : ℝ) * 1 + 0 * 0 = 1; norm_num
  have hFx₀_norm : ‖F x₀‖ ^ 2 = 1 := by
    rw [MonotoneOperator.norm_sq_planarSpiralOp, hab, one_mul, hx₀_norm]
  have hx₀_ne : x₀ ≠ 0 := fun h ↦ by simp [h] at hx₀_norm
  have hFx₀_ne : F x₀ ≠ 0 := fun h ↦ by simp [h] at hFx₀_norm
  have hρ_pos : 0 < ρ := by norm_num [ρ]
  have hxStar : F xStar = 0 := MonotoneOperator.planarSpiralOp_zero (-ρ) b
  have hnot_mono : ¬ IsMonotoneOperator F := fun hm ↦ by
    have h := hm x₀ 0
    rw [sub_zero, show F 0 = 0 from hxStar, sub_zero,
      MonotoneOperator.inner_planarSpiralOp_self, hx₀_norm, mul_one] at h
    linarith
  have hF_chm : IsCoHypomonotone ρ F := fun x y ↦ by
    rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.inner_planarSpiralOp_self,
      MonotoneOperator.norm_sq_planarSpiralOp, hab, one_mul]
    linarith
  have hF_lip : IsLipschitzOp L F := fun x y ↦ by
    have hsq : ‖F x - F y‖ ^ 2 = (L * ‖x - y‖) ^ 2 := by
      rw [← MonotoneOperator.planarSpiralOp_sub, MonotoneOperator.norm_sq_planarSpiralOp, hab]
      simp only [L]; ring
    nlinarith [norm_nonneg (F x - F y), norm_nonneg (x - y)]
  have hF_star : IsFunStarCoHypomonotoneAt ρ F xStar :=
    hF_chm.isFunStarCoHypomonotoneAt hxStar
  have hdenom : 0 < η * β - 6 * β ^ 2 * ρ - (3 * L * ρ + 1) * L * η ^ 2 := by
    norm_num [L, β, η, ρ]
  have hdenom1 : 0 < η - 6 * ρ - (3 * L * ρ + 1) * L * η ^ 2 := by
    norm_num [L, η, ρ]
  have hm := egNE_monotonicity hF_chm hF_lip hρ_pos.le (show 0 < η by norm_num [η])
    one_ne_zero zero_lt_one zero_lt_one (x := x₀) (y := y₀) (xNext := x₁) (u := F x₀) rfl rfl
  have hd := egNE_one_step_descent hF_lip hF_star zero_lt_one hρ_pos.le
    (show 0 < η by norm_num [η]) zero_lt_one x₀ 0
  have hbest := egNE_best_iterate hF_lip hF_star zero_lt_one hρ_pos.le zero_lt_one le_rfl
    (show 0 < η by norm_num [η]) hdenom x₀
  have hlast := egNE_last_iterate hF_lip hF_chm hxStar zero_lt_one hρ_pos.le
    (show 0 < η by norm_num [η]) hdenom1 x₀
  exact ⟨hx₀_ne, hFx₀_ne, hρ_pos, hρ_pos.le, hnot_mono, hF_chm, hF_lip, hxStar, hF_star,
    zero_lt_one, zero_lt_one, le_rfl, one_ne_zero, by norm_num [η], zero_lt_one, zero_lt_one,
    rfl, rfl, by norm_num [L, ρ], hdenom, hdenom1, hm, hd, hbest.2.1, hlast.2.2⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for Remark 3.3, using
$F = \mathrm{id}$, $L = \mu = \beta = 1$, $\eta = 1/2$, $x^\star = 0$, and $x^0 = 1 \ne 0$. -/
theorem egNE_star_strongly_monotone_witness :
    let F : ℝ → ℝ := id
    let L : ℝ := 1; let μ : ℝ := 1; let β : ℝ := 1; let η : ℝ := 1 / 2
    let xStar : ℝ := 0; let x₀ : ℝ := 1
    let φ := 1 - η ^ 2 * (1 - L ^ 2 * η ^ 2) * μ ^ 2
    x₀ ≠ 0 ∧ F x₀ ≠ 0 ∧
    IsLipschitzOp L F ∧
    (∀ x : ℝ, μ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ) ∧
    0 < L ∧ 0 < μ ∧ μ ≤ L ∧ 0 < η ∧ L * η < 1 ∧
    0 < φ ∧ φ < 1 ∧
    (∀ k, ‖egNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 ≤
      φ * ‖egNESeq F η β x₀ k - xStar‖ ^ 2) ∧
    (∀ k, ‖egNESeq F η β x₀ k - xStar‖ ^ 2 ≤ φ ^ k * ‖x₀ - xStar‖ ^ 2) := by
  intro F L μ β η xStar x₀ φ
  have hF_lip : IsLipschitzOp L F := fun x y ↦ by simp [F, L]
  have hF_smono : ∀ x : ℝ, μ * ‖x - xStar‖ ^ 2 ≤ ⟪F x, x - xStar⟫_ℝ := fun x ↦ by
    simp only [F, id_eq, μ, xStar, sub_zero, one_mul, real_inner_self_eq_norm_sq, le_rfl]
  have hrate := egNE_star_strongly_monotone_linear_rate (L := L) (μ := μ) (η := η)
    (xStar := xStar) hF_lip hF_smono zero_lt_one zero_lt_one le_rfl (by norm_num [η])
    (by norm_num [L, η]) x₀
  exact ⟨by norm_num [x₀], by norm_num [F, x₀], hF_lip, hF_smono, zero_lt_one, zero_lt_one,
    le_rfl, by norm_num [η], by norm_num [L, η], hrate.1, hrate.2.1, hrate.2.2.1, hrate.2.2.2⟩

end Witnesses

end Papers.arxiv_2303_17192

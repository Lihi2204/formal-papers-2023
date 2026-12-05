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
public import Papers.arxiv_2303_17192.NonlinearEquations

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Past-Extragradient Method for Nonlinear Equations (Section 3, Option 2)

Formalization of Section 3 (Option 2: Past-Extragradient / Popov / FRBS / Reflected Gradient /
Golden Ratio for nonlinear equations) of Quoc Tran-Dinh's survey *Sublinear Convergence Rates of
Extragradient-Type Methods: A Survey on Classical and Recent Developments* (`arXiv:2303.17192v1`):

- Past-extragradient template `\label{eq:EG4NE}` with Option 2 ($u^k = F(y^{k-1})$, $y^{-1} = x^0$)
  and algebraic equivalences with forward–reflected–backward, reflected
  gradient, and golden ratio.
- Theorem 3.1(b): best-iterate and last-iterate
  $\mathcal{O}(1/\sqrt{k})$ convergence rates for past-EG under $\rho$-co-hypomonotonicity and
  $L$-Lipschitz continuity (with exact stepsize solvability condition $L\rho < \beta^2 / 48$), and
  an unconditional joint-hypothesis witness.

## Main declarations

- `Papers.arxiv_2303_17192.pegNEPair`, `Papers.arxiv_2303_17192.pegNESeq`,
  `Papers.arxiv_2303_17192.pegNEYPrevSeq`, `Papers.arxiv_2303_17192.pegNEYSeq`
- `Papers.arxiv_2303_17192.pegNEYSeq_succ_eq_frbs`
- `Papers.arxiv_2303_17192.pegNEYSeq_succ_eq_reflected`,
  `Papers.arxiv_2303_17192.pegNESeq_succ_eq_rgd`
- `Papers.arxiv_2303_17192.pegNESeq_succ_eq_gr`,
  `Papers.arxiv_2303_17192.pegNEYSeq_succ_eq_gr`
- `Papers.arxiv_2303_17192.pegNE_stepsize_pos`,
  `Papers.arxiv_2303_17192.pegNE_one_step_descent`
- `Papers.arxiv_2303_17192.pegNE_best_iterate`,
  `Papers.arxiv_2303_17192.pegNE_last_iterate` (Theorem 3.1(b))
- `Papers.arxiv_2303_17192.pegNE_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 3:
  - `\label{eq:EG4NE}`,
    `\label{eq:GR4NE}`
  - `\label{th:EG4NE_convergence}` (Part (b)): `pegNE_stepsize_pos`, `pegNE_best_iterate`,
    `pegNE_last_iterate`

## Formalization Notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) regarding Theorem 3.1(b):
the discriminant of $3 L \eta^2 - \beta \eta + 4 \rho < 0$ is $\beta^2 - 48 L \rho > 0$,
requiring $L \rho < \beta^2 / 48$ rather than $L \rho \le \beta^2 / 12$.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section PastExtragradientEquations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Past-Extragradient Sequence and Algebraic Equivalences -/

/-- Paired iterates $(x^k, y^{k-1})$ of the past-extragradient (Popov) method (`\label{eq:EG4NE}`,
Option 2) with initialization $y^{-1} = x^0$:
$y^k = x^k - (\eta / \beta) F(y^{k-1})$, $x^{k+1} = x^k - \eta F(y^k)$. -/
noncomputable def pegNEPair (F : H → H) (η β : ℝ) (x₀ : H) : ℕ → H × H
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := pegNEPair F η β x₀ k
    let y := p.1 - (η / β) • F p.2
    (p.1 - η • F y, y)

/-- Primary iterates $x^k$ of the past-extragradient method (`\label{eq:EG4NE}`, Option 2). -/
noncomputable def pegNESeq (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) : H :=
  (pegNEPair F η β x₀ k).1

/-- Previous midpoints $y^{k-1}$ of the past-extragradient method (with $y^{-1} = x^0$). -/
noncomputable def pegNEYPrevSeq (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) : H :=
  (pegNEPair F η β x₀ k).2

/-- Midpoints $y^k = x^k - (\eta / \beta) F(y^{k-1})$ of the past-extragradient method. -/
noncomputable def pegNEYSeq (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) : H :=
  pegNESeq F η β x₀ k - (η / β) • F (pegNEYPrevSeq F η β x₀ k)

@[simp] theorem pegNESeq_zero (F : H → H) (η β : ℝ) (x₀ : H) :
    pegNESeq F η β x₀ 0 = x₀ := rfl

@[simp] theorem pegNEYPrevSeq_zero (F : H → H) (η β : ℝ) (x₀ : H) :
    pegNEYPrevSeq F η β x₀ 0 = x₀ := rfl

@[simp] theorem pegNEYPrevSeq_succ (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    pegNEYPrevSeq F η β x₀ (k + 1) = pegNEYSeq F η β x₀ k := rfl

@[simp] theorem pegNESeq_succ (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    pegNESeq F η β x₀ (k + 1) = pegNESeq F η β x₀ k - η • F (pegNEYSeq F η β x₀ k) := rfl

theorem pegNEYSeq_def (F : H → H) (η β : ℝ) (x₀ : H) (k : ℕ) :
    pegNEYSeq F η β x₀ k =
      pegNESeq F η β x₀ k - (η / β) • F (pegNEYPrevSeq F η β x₀ k) := rfl

/-- Equivalent forward–reflected–backward form:
$y^{k+1} = y^k - (\eta / \beta) ((1 + \beta) F(y^k) - F(y^{k-1}))$. -/
theorem pegNEYSeq_succ_eq_frbs (F : H → H) {η β : ℝ} (hβ : β ≠ 0) (x₀ : H) (k : ℕ) :
    pegNEYSeq F η β x₀ (k + 1) =
      pegNEYSeq F η β x₀ k -
        (η / β) • ((1 + β) • F (pegNEYSeq F η β x₀ k) - F (pegNEYPrevSeq F η β x₀ k)) := by
  rw [pegNEYSeq_def, pegNESeq_succ, pegNEYPrevSeq_succ, pegNEYSeq_def]
  have h1 : (η / β) * (1 + β) = η / β + η := by field_simp [hβ]
  rw [smul_sub, smul_smul, h1, add_smul]
  abel

/-- Reflected midpoint identity: for $k \ge 1$,
$y^k = \beta^{-1} ((1 + \beta) x^k - x^{k-1})$. -/
theorem pegNEYSeq_succ_eq_reflected (F : H → H) {η β : ℝ} (hβ : β ≠ 0) (x₀ : H) (k : ℕ) :
    pegNEYSeq F η β x₀ (k + 1) =
      β⁻¹ • ((1 + β) • pegNESeq F η β x₀ (k + 1) - pegNESeq F η β x₀ k) := by
  rw [pegNEYSeq_def, pegNEYPrevSeq_succ, pegNESeq_succ]
  have h1 : β⁻¹ * (1 + β) = β⁻¹ + 1 := by field_simp [hβ]
  rw [smul_sub, smul_smul, h1, add_smul, one_smul, smul_sub, smul_smul, div_eq_mul_inv, mul_comm]
  abel

/-- Equivalent reflected-gradient update: for $k \ge 1$ ($k + 1$),
$x^{k+2} = x^{k+1} - \eta F(\beta^{-1} ((1 + \beta) x^{k+1} - x^k))$. -/
theorem pegNESeq_succ_eq_rgd (F : H → H) {η β : ℝ} (hβ : β ≠ 0) (x₀ : H) (k : ℕ) :
    pegNESeq F η β x₀ (k + 2) =
      pegNESeq F η β x₀ (k + 1) -
        η • F (β⁻¹ • ((1 + β) • pegNESeq F η β x₀ (k + 1) - pegNESeq F η β x₀ k)) := by
  rw [pegNESeq_succ, pegNEYSeq_succ_eq_reflected F hβ x₀ k]

/-- Equivalent golden-ratio state relation: with $\omega = 1 + \beta$,
$x^{k+1} = \frac{\omega - 1}{\omega} y^{k+1} + \frac{1}{\omega} x^k$. -/
theorem pegNESeq_succ_eq_gr (F : H → H) {η β : ℝ} (hβ : β ≠ 0) (hω : 1 + β ≠ 0)
    (x₀ : H) (k : ℕ) :
    let ω := 1 + β
    pegNESeq F η β x₀ (k + 1) =
      ((ω - 1) / ω) • pegNEYSeq F η β x₀ (k + 1) + (1 / ω) • pegNESeq F η β x₀ k := by
  intro ω
  rw [pegNEYSeq_succ_eq_reflected F hβ x₀ k, smul_smul, smul_sub, smul_smul]
  have h1 : (ω - 1) / ω * β⁻¹ * (1 + β) = 1 := by
    simp only [ω]; field_simp [hβ, hω]; ring
  have h2 : (ω - 1) / ω * β⁻¹ = 1 / ω := by
    simp only [ω]; field_simp [hβ, hω]; ring
  rw [h1, h2, one_smul]
  abel

/-- Equivalent golden-ratio midpoint update:
$y^{k+1} = x^k - \frac{\eta (1 + \beta)}{\beta} F(y^k)$ (giving $y^{k+2}$ at $k + 1$). -/
theorem pegNEYSeq_succ_eq_gr (F : H → H) {η β : ℝ} (hβ : β ≠ 0) (x₀ : H) (k : ℕ) :
    pegNEYSeq F η β x₀ (k + 1) =
      pegNESeq F η β x₀ k - (η * (1 + β) / β) • F (pegNEYSeq F η β x₀ k) := by
  rw [pegNEYSeq_def, pegNESeq_succ, pegNEYPrevSeq_succ, sub_sub, ← add_smul]
  congr 2
  field_simp [hβ]
  ring

/-! ### Theorem 3.1(b): Past-Extragradient Method for Nonlinear Equations -/

/-- Positivity of the past-EG stepsize quadratic $\beta\eta - 3L\eta^2 - 4\rho > 0$ and
$3L\eta < \beta$ from the corrected stepsize interval with discriminant $\beta^2 - 48 L\rho > 0$
(equivalently $L\rho < \beta^2 / 48$). -/
theorem pegNE_stepsize_pos {L ρ η β : ℝ}
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β)
    (hdisc : 0 < β ^ 2 - 48 * L * ρ)
    (hη_lo : (β - Real.sqrt (β ^ 2 - 48 * L * ρ)) / (6 * L) < η)
    (hη_hi : η < (β + Real.sqrt (β ^ 2 - 48 * L * ρ)) / (6 * L)) :
    0 < η ∧ 3 * L * η < β ∧ 0 < β * η - 3 * L * η ^ 2 - 4 * ρ := by
  set D := β ^ 2 - 48 * L * ρ
  have h6L : 0 < 6 * L := by positivity
  have hsqrt_le : Real.sqrt D ≤ β := by
    have hD_le : D ≤ β ^ 2 := by nlinarith
    exact (Real.sqrt_le_sqrt hD_le).trans_eq (Real.sqrt_sq hβ0.le)
  have hη_pos : 0 < η := by
    have hlo_nn : 0 ≤ (β - Real.sqrt D) / (6 * L) := div_nonneg (by linarith) h6L.le
    linarith
  have h3Lη : 3 * L * η < β := by
    have h1 : 6 * L * η < β + Real.sqrt D := by linarith [(lt_div_iff₀ h6L).mp hη_hi]
    linarith
  have hquad : 0 < β * η - 3 * L * η ^ 2 - 4 * ρ := by
    have h1 : β - Real.sqrt D < 6 * L * η := by linarith [(div_lt_iff₀ h6L).mp hη_lo]
    have h2 : 6 * L * η < β + Real.sqrt D := by linarith [(lt_div_iff₀ h6L).mp hη_hi]
    have hprod : 0 < (6 * L * η - (β - Real.sqrt D)) * ((β + Real.sqrt D) - 6 * L * η) :=
      mul_pos (by linarith) (by linarith)
    have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hdisc.le
    have hfactor :
        (6 * L * η - (β - Real.sqrt D)) * ((β + Real.sqrt D) - 6 * L * η) =
          12 * L * (β * η - 3 * L * η ^ 2 - 4 * ρ) := by
      have : Real.sqrt D ^ 2 - β ^ 2 = -48 * L * ρ := by rw [hsq]; simp only [D]; ring
      nlinarith
    rw [hfactor] at hprod
    exact pos_of_mul_pos_right hprod (by positivity)
  exact ⟨hη_pos, h3Lη, hquad⟩

/-- One-step Lyapunov inequality (eq. `\label{eq:EG4NE_proof_p2_4}`) for past-EG on nonlinear
equations under $\rho$-star co-hypomonotonicity and $L$-Lipschitz continuity. -/
theorem pegNE_one_step_descent {F : H → H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarCoHypomonotoneAt ρ F xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η) (hβ0 : 0 < β)
    (hdenom : 0 < β * η - 3 * L * η ^ 2 - 4 * ρ)
    (x₀ : H) (k : ℕ) :
    ‖pegNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 +
        2 * L * η * ‖pegNESeq F η β x₀ (k + 1) - pegNEYSeq F η β x₀ k‖ ^ 2 ≤
      ‖pegNESeq F η β x₀ k - xStar‖ ^ 2 +
        2 * L * η * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2
      - (1 - β) * ‖pegNESeq F η β x₀ (k + 1) - pegNESeq F η β x₀ k‖ ^ 2
      - η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) *
          ‖F (pegNESeq F η β x₀ k)‖ ^ 2
      - L * η / 2 * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2 := by
  set xk := pegNESeq F η β x₀ k
  set yprev := pegNEYPrevSeq F η β x₀ k
  set yk := pegNEYSeq F η β x₀ k
  set xk1 := pegNESeq F η β x₀ (k + 1)
  have hkey := egNE_key_estimate1 (F := F) (η := η) (β := β) (γ := L * η) hβ0.ne'
    (mul_pos hL hη) (x := xk) (y := yk) (xNext := xk1) (u := F yprev) (xHat := xStar) rfl rfl
  have hFy_diff : ‖F yk - F yprev‖ ^ 2 ≤
      3 * L ^ 2 * ‖xk - yk‖ ^ 2 + 3 * L ^ 2 / 2 * ‖xk - yprev‖ ^ 2 := by
    have htri : ‖F yk - F yprev‖ ^ 2 ≤
        (1 + (2 : ℝ)) * ‖F yk - F xk‖ ^ 2 + (1 + 1 / (2 : ℝ)) * ‖F xk - F yprev‖ ^ 2 := by
      have hrew : F yk - F yprev = (F yk - F xk) + (F xk - F yprev) := by abel
      rw [hrew]; exact norm_add_sq_le_young (by norm_num) (F yk - F xk) (F xk - F yprev)
    have hl1 := hF_lip.norm_sub_sq_le yk xk
    have hl2 := hF_lip.norm_sub_sq_le xk yprev
    rw [norm_sub_rev yk xk] at hl1
    linarith
  have hxstep : xk1 - xk = -(η • F yk) := by
    simp only [xk1, xk, yk, pegNESeq_succ]; abel
  have hFyk_eq : ‖F yk‖ ^ 2 = ‖xk1 - xk‖ ^ 2 / η ^ 2 := by
    rw [hxstep, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hη.ne']
  have hstar_bd : -2 * η * ⟪F yk, yk - xStar⟫_ℝ ≤
      4 * ρ / η * (‖xk1 - yk‖ ^ 2 + ‖yk - xk‖ ^ 2) := by
    have hstar := hF_star yk
    have hsplit : ‖xk1 - xk‖ ^ 2 ≤ 2 * ‖xk1 - yk‖ ^ 2 + 2 * ‖yk - xk‖ ^ 2 := by
      have hrew : xk1 - xk = (xk1 - yk) + (yk - xk) := by abel
      rw [hrew]
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, div_one] using
        norm_add_sq_le_young zero_lt_one (xk1 - yk) (yk - xk)
    have hstep1 : -2 * η * ⟪F yk, yk - xStar⟫_ℝ ≤ 2 * η * ρ * ‖F yk‖ ^ 2 := by nlinarith
    have hstep2 : 2 * η * ρ * (‖xk1 - xk‖ ^ 2 / η ^ 2) ≤
        4 * ρ / η * (‖xk1 - yk‖ ^ 2 + ‖yk - xk‖ ^ 2) := by
      have hmul := mul_le_mul_of_nonneg_left hsplit (show 0 ≤ 2 * ρ / η by positivity)
      have heq1 : 2 * η * ρ * (‖xk1 - xk‖ ^ 2 / η ^ 2) = 2 * ρ / η * ‖xk1 - xk‖ ^ 2 := by
        field_simp [hη.ne']
      have heq2 : 2 * ρ / η * (2 * ‖xk1 - yk‖ ^ 2 + 2 * ‖yk - xk‖ ^ 2) =
          4 * ρ / η * (‖xk1 - yk‖ ^ 2 + ‖yk - xk‖ ^ 2) := by ring
      linarith
    rw [hFyk_eq] at hstep1
    exact hstep1.trans hstep2
  have hFx_bd : ‖F xk‖ ^ 2 ≤
      (2 * L ^ 2 * η ^ 2 + 3) / η ^ 2 * (‖yk - xk‖ ^ 2 + ‖xk1 - yk‖ ^ 2) := by
    have hFyk_bd : ‖F yk‖ ^ 2 ≤ 3 / (2 * η ^ 2) * ‖yk - xk‖ ^ 2 + 3 / η ^ 2 * ‖xk1 - yk‖ ^ 2 := by
      have htri : ‖xk1 - xk‖ ^ 2 ≤
          (1 + (1 / 2 : ℝ)) * ‖yk - xk‖ ^ 2 + (1 + 1 / (1 / 2 : ℝ)) * ‖xk1 - yk‖ ^ 2 := by
        have hrew : xk1 - xk = (yk - xk) + (xk1 - yk) := by abel
        rw [hrew]; exact norm_add_sq_le_young (by norm_num) (yk - xk) (xk1 - yk)
      rw [hFyk_eq]
      have hdiv := div_le_div_of_nonneg_right htri (sq_nonneg η)
      have heq : ((1 + (1 / 2 : ℝ)) * ‖yk - xk‖ ^ 2 + (1 + 1 / (1 / 2 : ℝ)) * ‖xk1 - yk‖ ^ 2) /
          η ^ 2 = 3 / (2 * η ^ 2) * ‖yk - xk‖ ^ 2 + 3 / η ^ 2 * ‖xk1 - yk‖ ^ 2 := by
        field_simp [hη.ne']; ring
      linarith
    have ht_pos : 0 < 2 * L ^ 2 * η ^ 2 / 3 := by positivity
    have hFx_y : ‖F xk‖ ^ 2 ≤
        (1 + 2 * L ^ 2 * η ^ 2 / 3) * ‖F yk‖ ^ 2 +
          (1 + 1 / (2 * L ^ 2 * η ^ 2 / 3)) * ‖F xk - F yk‖ ^ 2 := by
      have h1 := norm_add_sq_le_young ht_pos (F yk) (F xk - F yk)
      simpa [add_sub_cancel] using h1
    have hlip := hF_lip.norm_sub_sq_le xk yk
    rw [norm_sub_rev xk yk] at hlip
    have hmul1 := mul_le_mul_of_nonneg_left hFyk_bd
      (show 0 ≤ 1 + 2 * L ^ 2 * η ^ 2 / 3 by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hlip
      (show 0 ≤ 1 + 1 / (2 * L ^ 2 * η ^ 2 / 3) by positivity)
    have halg :
        (1 + 2 * L ^ 2 * η ^ 2 / 3) *
            (3 / (2 * η ^ 2) * ‖yk - xk‖ ^ 2 + 3 / η ^ 2 * ‖xk1 - yk‖ ^ 2) +
          (1 + 1 / (2 * L ^ 2 * η ^ 2 / 3)) * (L ^ 2 * ‖yk - xk‖ ^ 2) =
        (2 * L ^ 2 * η ^ 2 + 3) / η ^ 2 * (‖yk - xk‖ ^ 2 + ‖xk1 - yk‖ ^ 2) := by
      field_simp [hL.ne', hη.ne']; ring
    linarith
  have hscale_lip : η ^ 2 / (L * η) * ‖F yk - F yprev‖ ^ 2 ≤
      3 * L * η * ‖yk - xk‖ ^ 2 + 3 * L * η / 2 * ‖xk - yprev‖ ^ 2 := by
    have hnn : 0 ≤ η ^ 2 / (L * η) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hFy_diff hnn
    rw [norm_sub_rev xk yk] at hmul
    have heq : η ^ 2 / (L * η) * (3 * L ^ 2 * ‖yk - xk‖ ^ 2 + 3 * L ^ 2 / 2 * ‖xk - yprev‖ ^ 2) =
        3 * L * η * ‖yk - xk‖ ^ 2 + 3 * L * η / 2 * ‖xk - yprev‖ ^ 2 := by
      field_simp [hL.ne', hη.ne']
    linarith
  have hstep_Fx :
      η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) * ‖F xk‖ ^ 2 ≤
        (β - 3 * L * η - 4 * ρ / η) * (‖xk1 - yk‖ ^ 2 + ‖yk - xk‖ ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hFx_bd
      (show 0 ≤ η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) by positivity)
    have hden_ne : (2 * L ^ 2 * η ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    have heq :
        η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) *
          ((2 * L ^ 2 * η ^ 2 + 3) / η ^ 2 * (‖yk - xk‖ ^ 2 + ‖xk1 - yk‖ ^ 2)) =
        (β - 3 * L * η - 4 * ρ / η) * (‖xk1 - yk‖ ^ 2 + ‖yk - xk‖ ^ 2) := by
      field_simp [hη.ne', hden_ne]; ring
    linarith
  have h4L : 0 ≤ 4 * L * η * ‖xk1 - yk‖ ^ 2 := by positivity
  linarith

/-- **Theorem 3.1(b)** (`\label{th:EG4NE_convergence}`, best-iterate rate
`\label{eq:EG4NE_convergence_est2a}`):
for the past-extragradient method (`\label{eq:EG4NE}`, Option 2) with $\beta \in (0, 1]$,
$L$-Lipschitz $F$, $\rho$-star co-hypomonotone at $x^\star$, and stepsize $\eta > 0$ satisfying
$\beta\eta - 3L\eta^2 - 4\rho > 0$ (which holds for $L\rho < \beta^2 / 48$ and $\eta$ in the
corrected interval from `pegNE_stepsize_pos`):
- average and best-iterate bound `\label{eq:EG4NE_convergence_est2a}` with
  $\kappa = (2L^2\eta^2 + 3) L / (2(\beta\eta - 3L\eta^2 - 4\rho))$ and
  $\hat{C}_\rho = (2L^2\eta^2 + 3) / ((\beta\eta - 3L\eta^2 - 4\rho)\eta)$;
- vanishing limits $\lim_{k\to\infty} \|x^k - y^k\| = \lim_{k\to\infty} \|x^{k+1} - y^k\| =
  \lim_{k\to\infty} \|F(x^k)\| = \lim_{k\to\infty} \|F(y^k)\| = 0$. -/
theorem pegNE_best_iterate {F : H → H} {L ρ η β : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarCoHypomonotoneAt ρ F xStar)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hη : 0 < η) (hdenom : 0 < β * η - 3 * L * η ^ 2 - 4 * ρ)
    (x₀ : H) :
    let κ := (2 * L ^ 2 * η ^ 2 + 3) * L / (2 * (β * η - 3 * L * η ^ 2 - 4 * ρ))
    let Cρ := (2 * L ^ 2 * η ^ 2 + 3) / ((β * η - 3 * L * η ^ 2 - 4 * ρ) * η)
    0 < κ ∧ 0 < Cρ ∧
    (∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (pegNESeq F η β x₀ l)‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1),
          (‖F (pegNESeq F η β x₀ j)‖ ^ 2 +
            κ * ‖pegNESeq F η β x₀ j - pegNEYPrevSeq F η β x₀ j‖ ^ 2)) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1),
          (‖F (pegNESeq F η β x₀ j)‖ ^ 2 +
            κ * ‖pegNESeq F η β x₀ j - pegNEYPrevSeq F η β x₀ j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1)) ∧
    Tendsto (fun k ↦ ‖pegNESeq F η β x₀ k - pegNEYSeq F η β x₀ k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖pegNESeq F η β x₀ (k + 1) - pegNEYSeq F η β x₀ k‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (pegNESeq F η β x₀ k)‖) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ‖F (pegNEYSeq F η β x₀ k)‖) atTop (𝓝 0) := by
  intro κ Cρ
  have hκ_pos : 0 < κ := by positivity
  have hCρ_pos : 0 < Cρ := by positivity
  let V : ℕ → ℝ := fun k ↦
    ‖pegNESeq F η β x₀ k - xStar‖ ^ 2 +
      2 * L * η * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2
  have hV0 : V 0 = ‖x₀ - xStar‖ ^ 2 := by simp [V]
  have hVnn : ∀ k, 0 ≤ V k := fun k ↦ by positivity
  have hstep : ∀ k, V (k + 1) ≤ V k -
      (1 / Cρ) * (‖F (pegNESeq F η β x₀ k)‖ ^ 2 +
        κ * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2) := by
    intro k
    have hd := pegNE_one_step_descent hF_lip hF_star hL hρ hη hβ0 hdenom x₀ k
    have hnn : 0 ≤ (1 - β) * ‖pegNESeq F η β x₀ (k + 1) - pegNESeq F η β x₀ k‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hden_ne : (2 * L ^ 2 * η ^ 2 + 3 : ℝ) ≠ 0 := by positivity
    have hinvC : 1 / Cρ = η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) := by
      simp only [Cρ]; field_simp [hdenom.ne', hη.ne', hden_ne]
    have hinvCκ : 1 / Cρ * κ = L * η / 2 := by
      set d := β * η - 3 * L * η ^ 2 - 4 * ρ
      have hd : d ≠ 0 := hdenom.ne'
      have hc1 : 1 / Cρ = η * d / (2 * L ^ 2 * η ^ 2 + 3) := hinvC
      have hc2 : κ = (2 * L ^ 2 * η ^ 2 + 3) * L / (2 * d) := rfl
      rw [hc1, hc2]
      field_simp [hd, hden_ne]
    have hVsucc : V (k + 1) = ‖pegNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 +
        2 * L * η * ‖pegNESeq F η β x₀ (k + 1) - pegNEYSeq F η β x₀ k‖ ^ 2 := rfl
    linarith [show 1 / Cρ * (‖F (pegNESeq F η β x₀ k)‖ ^ 2 +
        κ * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2) =
      η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) *
        ‖F (pegNESeq F η β x₀ k)‖ ^ 2 +
      L * η / 2 * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2 by
        rw [mul_add, ← mul_assoc, hinvCκ, hinvC]]
  have hsum_bound : ∀ n,
      ∑ l ∈ Finset.range n,
        (‖F (pegNESeq F η β x₀ l)‖ ^ 2 +
          κ * ‖pegNESeq F η β x₀ l - pegNEYPrevSeq F η β x₀ l‖ ^ 2) ≤
      Cρ * ‖x₀ - xStar‖ ^ 2 := by
    intro n
    have htel := sum_le_sub_of_step_le hstep n
    rw [← Finset.mul_sum, hV0] at htel
    have hle : 1 / Cρ * ∑ l ∈ Finset.range n,
        (‖F (pegNESeq F η β x₀ l)‖ ^ 2 +
          κ * ‖pegNESeq F η β x₀ l - pegNEYPrevSeq F η β x₀ l‖ ^ 2) ≤ ‖x₀ - xStar‖ ^ 2 := by
      linarith [hVnn n]
    have hmul := mul_le_mul_of_nonneg_left hle hCρ_pos.le
    rw [← mul_assoc, mul_one_div_cancel hCρ_pos.ne', one_mul] at hmul
    exact hmul
  have havg : ∀ k, ∃ l ∈ Finset.range (k + 1),
      ‖F (pegNESeq F η β x₀ l)‖ ^ 2 ≤
        (∑ j ∈ Finset.range (k + 1),
          (‖F (pegNESeq F η β x₀ j)‖ ^ 2 +
            κ * ‖pegNESeq F η β x₀ j - pegNEYPrevSeq F η β x₀ j‖ ^ 2)) / ((k : ℝ) + 1) ∧
      (∑ j ∈ Finset.range (k + 1),
          (‖F (pegNESeq F η β x₀ j)‖ ^ 2 +
            κ * ‖pegNESeq F η β x₀ j - pegNEYPrevSeq F η β x₀ j‖ ^ 2)) / ((k : ℝ) + 1) ≤
        Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨l, hl, hmin, hle⟩ := exists_le_avg_of_sum_le k (hsum_bound (k + 1))
    refine ⟨l, hl, ?_, hle⟩
    have hnn : 0 ≤ κ * ‖pegNESeq F η β x₀ l - pegNEYPrevSeq F η β x₀ l‖ ^ 2 :=
      mul_nonneg hκ_pos.le (sq_nonneg _)
    linarith
  have htend_comb : Tendsto (fun k ↦ ‖F (pegNESeq F η β x₀ k)‖ ^ 2 +
      κ * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2) atTop (𝓝 0) :=
    tendsto_zero_of_sum_range_le (fun _ ↦ by positivity) hsum_bound
  have htend_Fx_sq : Tendsto (fun k ↦ ‖F (pegNESeq F η β x₀ k)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) (fun k ↦ by
      have hnn : 0 ≤ κ * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2 :=
        mul_nonneg hκ_pos.le (sq_nonneg _)
      linarith) htend_comb
  have htend_Fx : Tendsto (fun k ↦ ‖F (pegNESeq F η β x₀ k)‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using htend_Fx_sq.sqrt
  have htend_xyp_sq :
      Tendsto (fun k ↦ ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ κ * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2)
        atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ mul_nonneg hκ_pos.le (sq_nonneg _))
        (fun k ↦ by linarith [sq_nonneg ‖F (pegNESeq F η β x₀ k)‖]) htend_comb
    simpa [inv_mul_cancel_left₀ hκ_pos.ne'] using h1.const_mul κ⁻¹
  have htend_xyp :
      Tendsto (fun k ↦ ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖) atTop (𝓝 0) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using htend_xyp_sq.sqrt
  have htend_x1y :
      Tendsto (fun k ↦ ‖pegNESeq F η β x₀ (k + 1) - pegNEYSeq F η β x₀ k‖) atTop (𝓝 0) :=
    htend_xyp.comp (tendsto_add_atTop_nat 1)
  have htend_Fyprev : Tendsto (fun k ↦ ‖F (pegNEYPrevSeq F η β x₀ k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      (by simpa using (htend_xyp.const_mul L).add htend_Fx)
    have htri : ‖F (pegNEYPrevSeq F η β x₀ k)‖ ≤
        ‖F (pegNEYPrevSeq F η β x₀ k) - F (pegNESeq F η β x₀ k)‖ +
          ‖F (pegNESeq F η β x₀ k)‖ := by
      simpa [sub_add_cancel] using
        norm_add_le (F (pegNEYPrevSeq F η β x₀ k) - F (pegNESeq F η β x₀ k))
          (F (pegNESeq F η β x₀ k))
    have hlip := hF_lip (pegNEYPrevSeq F η β x₀ k) (pegNESeq F η β x₀ k)
    rw [norm_sub_rev (pegNEYPrevSeq F η β x₀ k) (pegNESeq F η β x₀ k)] at hlip
    linarith
  have htend_Fy : Tendsto (fun k ↦ ‖F (pegNEYSeq F η β x₀ k)‖) atTop (𝓝 0) :=
    htend_Fyprev.comp (tendsto_add_atTop_nat 1)
  have htend_xy : Tendsto (fun k ↦ ‖pegNESeq F η β x₀ k - pegNEYSeq F η β x₀ k‖) atTop (𝓝 0) := by
    have hrew : (fun k ↦ ‖pegNESeq F η β x₀ k - pegNEYSeq F η β x₀ k‖) =
        fun k ↦ (η / β) * ‖F (pegNEYPrevSeq F η β x₀ k)‖ := by
      funext k
      rw [pegNEYSeq_def, sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hη hβ0)]
    rw [hrew]
    simpa using htend_Fyprev.const_mul (η / β)
  exact ⟨hκ_pos, hCρ_pos, havg, htend_xy, htend_x1y, htend_Fx, htend_Fy⟩

/-- **Theorem 3.1(b)** (`\label{th:EG4NE_convergence}`, last-iterate rate
`\label{eq:EG4NE_convergence_est2b}`):
for $\beta = 1$ and $\rho$-co-hypomonotone $L$-Lipschitz $F$ with $F(x^\star) = 0$ and stepsize
$\eta > 0$ satisfying $\eta - 3L\eta^2 - 4\rho > 0$ (which holds for $48 L\rho < 1$ and $\eta$ in
the corrected interval from `pegNE_stepsize_pos`):
- $\|F(x^{k+1})\|^2 + \hat{\kappa} \|F(x^{k+1}) - F(y^k)\|^2 \le
  \|F(x^k)\|^2 + \hat{\kappa} \|F(x^k) - F(y^{k-1})\|^2$;
- $\|F(x^k)\| \le \sqrt{M_\rho} \|x^0 - x^\star\| / \sqrt{k + 1}$. -/
theorem pegNE_last_iterate {F : H → H} {L ρ η : ℝ} {xStar : H}
    (hF_lip : IsLipschitzOp L F) (hF_chm : IsCoHypomonotone ρ F) (hxStar : F xStar = 0)
    (hL : 0 < L) (hρ : 0 ≤ ρ) (hη : 0 < η)
    (hdenom : 0 < η - 3 * L * η ^ 2 - 4 * ρ)
    (x₀ : H) :
    let κ := (2 * L ^ 2 * η ^ 2 + 3) * L / (2 * (η - 3 * L * η ^ 2 - 4 * ρ))
    let Cρ := (2 * L ^ 2 * η ^ 2 + 3) / ((η - 3 * L * η ^ 2 - 4 * ρ) * η)
    let κHat := 2 * (η + 4 * ρ) * L ^ 2 * η / (1 - 2 * L ^ 2 * η ^ 2)
    let Mρ := Cρ * max (L ^ 2 * κHat / κ) 1
    (∀ k,
      ‖F (pegNESeq F η 1 x₀ (k + 1))‖ ^ 2 +
        κHat * ‖F (pegNESeq F η 1 x₀ (k + 1)) - F (pegNEYSeq F η 1 x₀ k)‖ ^ 2 ≤
      ‖F (pegNESeq F η 1 x₀ k)‖ ^ 2 +
        κHat * ‖F (pegNESeq F η 1 x₀ k) - F (pegNEYPrevSeq F η 1 x₀ k)‖ ^ 2) ∧
    (∀ k, ‖F (pegNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt Mρ * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1)) := by
  intro κ Cρ κHat Mρ
  have h3Lη : 3 * L * η < 1 := by
    have h1 : η * (3 * L * η) < η * 1 := by nlinarith
    exact lt_of_mul_lt_mul_left h1 hη.le
  have h2L2 : 2 * L ^ 2 * η ^ 2 < 1 := by nlinarith [mul_nonneg hL.le hη.le]
  have h1m2 : 0 < 1 - 2 * L ^ 2 * η ^ 2 := by linarith
  have hκ_pos : 0 < κ := by positivity
  have hCρ_pos : 0 < Cρ := by positivity
  have hκHat_pos : 0 < κHat := by positivity
  set ω := (1 + 8 * L ^ 2 * ρ * η) / (1 - 2 * L ^ 2 * η ^ 2)
  have hω_pos : 0 < ω := by positivity
  have hω_sub : ω - 1 = κHat := by
    simp only [ω, κHat]
    rw [div_sub_one h1m2.ne']; congr 1; ring
  have hmono : ∀ k,
      ‖F (pegNESeq F η 1 x₀ (k + 1))‖ ^ 2 +
        κHat * ‖F (pegNESeq F η 1 x₀ (k + 1)) - F (pegNEYSeq F η 1 x₀ k)‖ ^ 2 ≤
      ‖F (pegNESeq F η 1 x₀ k)‖ ^ 2 +
        κHat * ‖F (pegNESeq F η 1 x₀ k) - F (pegNEYPrevSeq F η 1 x₀ k)‖ ^ 2 := by
    intro k
    set xk := pegNESeq F η 1 x₀ k
    set yprev := pegNEYPrevSeq F η 1 x₀ k
    set yk := pegNEYSeq F η 1 x₀ k
    set xk1 := pegNESeq F η 1 x₀ (k + 1)
    have hm := egNE_monotonicity hF_chm hF_lip hρ hη one_ne_zero zero_lt_one hω_pos
      (x := xk) (y := yk) (xNext := xk1) (u := F yprev) rfl rfl
    simp only [one_smul, one_pow, div_one] at hm
    have hsplit : ‖F yk - F yprev‖ ^ 2 ≤
        2 * ‖F yk - F xk‖ ^ 2 + 2 * ‖F xk - F yprev‖ ^ 2 := by
      have hrew : F yk - F yprev = (F yk - F xk) + (F xk - F yprev) := by abel
      rw [hrew]
      simpa [show (1 : ℝ) + 1 = 2 by norm_num, div_one] using
        norm_add_sq_le_young zero_lt_one (F yk - F xk) (F xk - F yprev)
    have hcoeff_eq : 2 * ((η * ω + 2 * (1 + 1) * ρ) * L ^ 2 * η) = κHat := by
      simp only [ω, κHat]
      rw [eq_div_iff h1m2.ne']
      have hmul : η * ((1 + 8 * L ^ 2 * ρ * η) / (1 - 2 * L ^ 2 * η ^ 2)) *
          (1 - 2 * L ^ 2 * η ^ 2) = η * (1 + 8 * L ^ 2 * ρ * η) := by
        rw [mul_assoc, div_mul_cancel₀ _ h1m2.ne']
      calc
        2 * ((η * ((1 + 8 * L ^ 2 * ρ * η) / (1 - 2 * L ^ 2 * η ^ 2)) + 2 * (1 + 1) * ρ) *
            L ^ 2 * η) * (1 - 2 * L ^ 2 * η ^ 2)
          = 2 * L ^ 2 * η * (η * ((1 + 8 * L ^ 2 * ρ * η) / (1 - 2 * L ^ 2 * η ^ 2)) *
              (1 - 2 * L ^ 2 * η ^ 2) + 4 * ρ * (1 - 2 * L ^ 2 * η ^ 2)) := by ring
        _ = 2 * L ^ 2 * η * (η * (1 + 8 * L ^ 2 * ρ * η) + 4 * ρ * (1 - 2 * L ^ 2 * η ^ 2)) := by
            rw [hmul]
        _ = 2 * (η + 4 * ρ) * L ^ 2 * η := by ring
    have hmid_nn : 0 ≤ (1 * η - 2 * (1 + 1) * ρ) / (1 * η) - κHat := by
      have hrew : (1 * η - 2 * (1 + 1) * ρ) / (1 * η) - κHat =
          ((η - 4 * ρ) - 4 * L ^ 2 * η ^ 3) / (η * (1 - 2 * L ^ 2 * η ^ 2)) := by
        simp only [κHat]
        rw [div_sub_div _ _ (by positivity) h1m2.ne']
        congr 1 <;> ring
      rw [hrew]
      apply div_nonneg _ (mul_nonneg hη.le h1m2.le)
      have h34 : 4 * L ^ 2 * η ^ 3 ≤ 3 * L * η ^ 2 := by
        have : 0 ≤ L * η ^ 2 * (3 - 4 * L * η) := mul_nonneg (by positivity) (by linarith)
        linarith
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsplit
      (show 0 ≤ (η * ω + 2 * (1 + 1) * ρ) * L ^ 2 * η by positivity)
    rw [hω_sub] at hm
    nlinarith [sq_nonneg ‖F yk - F xk‖]
  let Φ : ℕ → ℝ := fun k ↦
    ‖F (pegNESeq F η 1 x₀ k)‖ ^ 2 +
      κHat * ‖F (pegNESeq F η 1 x₀ k) - F (pegNEYPrevSeq F η 1 x₀ k)‖ ^ 2
  have hantitone : Antitone Φ := antitone_nat_of_succ_le fun k ↦ hmono k
  have hbest := pegNE_best_iterate hF_lip (hF_chm.isFunStarCoHypomonotoneAt hxStar)
    hL hρ zero_lt_one le_rfl hη (by simpa using hdenom) x₀
  have hlast : ∀ k, ‖F (pegNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt Mρ * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, _, havg_all, _, _, _, _⟩ := hbest
    obtain ⟨_, _, _, havg_le⟩ := havg_all k
    set C0 := max (L ^ 2 * κHat / κ) 1
    have hC0_ge1 : 1 ≤ C0 := le_max_right _ _
    have hC0_pos : 0 < C0 := by linarith
    have hΦ_le : ∀ j, Φ j ≤ C0 * (‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 +
        κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2) := by
      intro j
      have hlip := hF_lip.norm_sub_sq_le (pegNESeq F η 1 x₀ j) (pegNEYPrevSeq F η 1 x₀ j)
      have h1 : κHat * ‖F (pegNESeq F η 1 x₀ j) - F (pegNEYPrevSeq F η 1 x₀ j)‖ ^ 2 ≤
          C0 * (κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2) := by
        have hle_c : L ^ 2 * κHat ≤ C0 * κ := (div_le_iff₀ hκ_pos).mp (le_max_left _ _)
        calc
          κHat * ‖F (pegNESeq F η 1 x₀ j) - F (pegNEYPrevSeq F η 1 x₀ j)‖ ^ 2
            ≤ κHat * (L ^ 2 * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hlip hκHat_pos.le
          _ = (L ^ 2 * κHat) * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2 := by ring
          _ ≤ (C0 * κ) * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hle_c (sq_nonneg _)
          _ = C0 * (κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2) := by ring
      have h2 : ‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 ≤ C0 * ‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) hC0_ge1
      simp only [Φ]; linarith
    have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcard : ((Finset.range (k + 1)).card : ℝ) = (k : ℝ) + 1 := by
      simp [Finset.card_range]
    have hΦk_le : Φ k ≤ Mρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
      have h1 : ((k : ℝ) + 1) * Φ k ≤ ∑ j ∈ Finset.range (k + 1), Φ j := by
        calc
          ((k : ℝ) + 1) * Φ k = ∑ _j ∈ Finset.range (k + 1), Φ k := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ j ∈ Finset.range (k + 1), Φ j :=
            Finset.sum_le_sum fun j hj ↦ hantitone (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      have h2 : ∑ j ∈ Finset.range (k + 1), Φ j ≤
          C0 * ∑ j ∈ Finset.range (k + 1),
            (‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 +
              κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ hΦ_le j
      have havg' : (∑ j ∈ Finset.range (k + 1),
            (‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 +
              κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2)) / ((k : ℝ) + 1) ≤
          Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
        simpa [one_mul] using havg_le
      have h3 : Φ k ≤ (∑ j ∈ Finset.range (k + 1), Φ j) / ((k : ℝ) + 1) :=
        (le_div_iff₀ hkpos).mpr (by linarith)
      have h4 : (∑ j ∈ Finset.range (k + 1), Φ j) / ((k : ℝ) + 1) ≤
          C0 * (Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1)) := by
        calc
          (∑ j ∈ Finset.range (k + 1), Φ j) / ((k : ℝ) + 1)
            ≤ (C0 * ∑ j ∈ Finset.range (k + 1),
                (‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 +
                  κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2)) / ((k : ℝ) + 1) :=
              div_le_div_of_nonneg_right h2 hkpos.le
          _ = C0 * ((∑ j ∈ Finset.range (k + 1),
                (‖F (pegNESeq F η 1 x₀ j)‖ ^ 2 +
                  κ * ‖pegNESeq F η 1 x₀ j - pegNEYPrevSeq F η 1 x₀ j‖ ^ 2)) / ((k : ℝ) + 1)) := by
              ring
          _ ≤ C0 * (Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left havg' hC0_pos.le
      have hM_eq : C0 * (Cρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1)) =
          Mρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
        simp only [Mρ, C0]; ring
      exact h3.trans (h4.trans_eq hM_eq)
    have hsq : ‖F (pegNESeq F η 1 x₀ k)‖ ^ 2 ≤ Mρ * ‖x₀ - xStar‖ ^ 2 / ((k : ℝ) + 1) := by
      have hnn : 0 ≤ κHat * ‖F (pegNESeq F η 1 x₀ k) - F (pegNEYPrevSeq F η 1 x₀ k)‖ ^ 2 :=
        mul_nonneg hκHat_pos.le (sq_nonneg _)
      simp only [Φ] at hΦk_le
      linarith
    have hMρ_nn : 0 ≤ Mρ := mul_nonneg hCρ_pos.le hC0_pos.le
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (mul_nonneg hMρ_nn (sq_nonneg _)),
      Real.sqrt_mul hMρ_nn, Real.sqrt_sq (norm_nonneg _)] at hsqrt
    exact hsqrt
  exact ⟨hmono, hlast⟩

end PastExtragradientEquations

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `EuclideanSpace ℝ (Fin 2)` for
Section 3 (Option 2: past-extragradient method) using the non-monotone $1$-Lipschitz
$(200/10001)$-co-hypomonotone spiral operator `MonotoneOperator.planarSpiralOp (-200/10001)
(9999/10001)`, jointly witnessing `pegNE_one_step_descent`, `pegNE_best_iterate`, and
`pegNE_last_iterate` with $x^0 \ne 0$, $F(x^0) \ne 0$, and $\rho > 0$. -/
theorem pegNE_nonempty_witness :
    let ρ : ℝ := 200 / 10001
    let b : ℝ := 9999 / 10001
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      MonotoneOperator.planarSpiralOp (-ρ) b
    let L : ℝ := 1; let β : ℝ := 1; let η : ℝ := 1 / 6
    let xStar : EuclideanSpace ℝ (Fin 2) := 0
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let κ := (2 * L ^ 2 * η ^ 2 + 3) * L / (2 * (η - 3 * L * η ^ 2 - 4 * ρ))
    let Cρ := (2 * L ^ 2 * η ^ 2 + 3) / ((η - 3 * L * η ^ 2 - 4 * ρ) * η)
    let κHat := 2 * (η + 4 * ρ) * L ^ 2 * η / (1 - 2 * L ^ 2 * η ^ 2)
    let Mρ := Cρ * max (L ^ 2 * κHat / κ) 1
    x₀ ≠ 0 ∧ F x₀ ≠ 0 ∧ 0 < ρ ∧ 0 ≤ ρ ∧ ¬ IsMonotoneOperator F ∧
    IsLipschitzOp L F ∧ IsCoHypomonotone ρ F ∧ F xStar = 0 ∧
    IsFunStarCoHypomonotoneAt ρ F xStar ∧
    0 < L ∧ 0 < β ∧ β ≤ 1 ∧ 0 < η ∧
    0 < β ^ 2 - 48 * L * ρ ∧
    0 < β * η - 3 * L * η ^ 2 - 4 * ρ ∧
    0 < η - 3 * L * η ^ 2 - 4 * ρ ∧
    (∀ k, ‖pegNESeq F η β x₀ (k + 1) - xStar‖ ^ 2 +
        2 * L * η * ‖pegNESeq F η β x₀ (k + 1) - pegNEYSeq F η β x₀ k‖ ^ 2 ≤
      ‖pegNESeq F η β x₀ k - xStar‖ ^ 2 +
        2 * L * η * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2 -
      (1 - β) * ‖pegNESeq F η β x₀ (k + 1) - pegNESeq F η β x₀ k‖ ^ 2 -
      η * (β * η - 3 * L * η ^ 2 - 4 * ρ) / (2 * L ^ 2 * η ^ 2 + 3) *
        ‖F (pegNESeq F η β x₀ k)‖ ^ 2 -
      L * η / 2 * ‖pegNESeq F η β x₀ k - pegNEYPrevSeq F η β x₀ k‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖F (pegNESeq F η β x₀ k)‖) atTop (𝓝 0) ∧
    (∀ k, ‖F (pegNESeq F η 1 x₀ k)‖ ≤
      Real.sqrt Mρ * ‖x₀ - xStar‖ / Real.sqrt ((k : ℝ) + 1)) := by
  intro ρ b F L β η xStar x₀ κ Cρ κHat Mρ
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
  have hdenom : 0 < β * η - 3 * L * η ^ 2 - 4 * ρ := by norm_num [L, β, η, ρ]
  have hdenom1 : 0 < η - 3 * L * η ^ 2 - 4 * ρ := by norm_num [L, η, ρ]
  have hd := fun k ↦ pegNE_one_step_descent hF_lip hF_star zero_lt_one hρ_pos.le
    (by norm_num [η]) zero_lt_one hdenom x₀ k
  have hbest := pegNE_best_iterate hF_lip hF_star zero_lt_one hρ_pos.le zero_lt_one le_rfl
    (by norm_num [η]) hdenom x₀
  have hlast := pegNE_last_iterate hF_lip hF_chm hxStar zero_lt_one hρ_pos.le
    (by norm_num [η]) hdenom1 x₀
  exact ⟨hx₀_ne, hFx₀_ne, hρ_pos, hρ_pos.le, hnot_mono, hF_lip, hF_chm, hxStar, hF_star,
    zero_lt_one, zero_lt_one, le_rfl, by norm_num [η], by norm_num [L, β, ρ], hdenom, hdenom1,
    hd, hbest.2.2.2.2.2.1, hlast.2⟩

end Witnesses

end Papers.arxiv_2303_17192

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

public import Papers.arxiv_2303_17192.Defs

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Golden Ratio Splitting Methods (Section 6.2)

Formalization of Section 6.2 of Quoc Tran-Dinh's survey *Sublinear
Convergence Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`):

- Scheme `\label{eq:GR4NI}`: $y^k = \frac{\omega - 1}{\omega} x^k + \frac{1}{\omega} y^{k-1}$,
  $x^{k+1} \in J_{\eta T}(y^k - \eta F(x^k))$, reformulated via `\label{eq:GR4NI_reform}`.
- Lemma 6.3: one-step inequality `\label{eq:GR4NI_key_est1}` under
  $3$-cyclic monotonicity of $T$ (for all steps where consecutive resolvent inclusions hold).
- Theorem 6.2: $\mathcal{O}(1/\sqrt{k})$ best-iterate rates for
  both $1 < \omega \le (1 + \sqrt{5}) / 2$ (GR) and $(1 + \sqrt{5}) / 2 < \omega < 1 + \sqrt{3}$
  (GR+, with repaired constant $\hat{C}_0$ restoring the omitted $\omega^2$ factor in
  $\omega^2 \psi^2 - 2 L^2 \eta^2 (2 \omega^2 - \psi^2)$).

## Main declarations

- `Papers.arxiv_2303_17192.IsGR2Step`,
  `Papers.arxiv_2303_17192.isGR2Step_iff_setResolvent`
- `Papers.arxiv_2303_17192.grNI_key_est1` (Lemma 6.3)
- `Papers.arxiv_2303_17192.grNI_convergence`,
  `Papers.arxiv_2303_17192.grPlusNI_convergence`
  (Theorem 6.2)
- `Papers.arxiv_2303_17192.grNI_nonempty_witness`,
  `Papers.arxiv_2303_17192.grPlusNI_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 6.2:
  - `\label{eq:GR4NI}`, `\label{eq:GR4NI_reform}`: `IsGR2Step`, `isGR2Step_iff_setResolvent`
  - `\label{le:GR4NI_key_est1}`: `grNI_key_est1`
  - `\label{th:GR4NI_convergence}`: `grNI_convergence`, `grPlusNI_convergence`

## Formalization Notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Section 6.2:
- Lemma 6.3 and Theorem 6.2 rely on the previous resolvent inclusion at step $k$, which holds for
  all $k \ge 1$ and requires $0 \in F(x^0) + T(x^0)$ at $k = 0$ under the initialization
  $y^{-1} = x^0$.
- In Theorem 6.2, the middle inequalities include the scaling
  factor $M = C_0 / \omega$, the GR+ middle norm uses $\|x^l - x^{l-1}\|^2$ (rather than
  $\|x^l - y^{l-1}\|^2$), and the GR+ constant $\hat{C}_0$ includes the factor $\omega^2$ in
  $\omega^2 \psi^2 - 2 L^2 \eta^2 (2\omega^2 - \psi^2)$ so the numerator remains positive on
  the parameter range.
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section GoldenRatio

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the golden ratio (GR / GR+) method:
$y_k = \frac{\omega - 1}{\omega} x_k + \frac{1}{\omega} y_{k-1}$,
$\xi_{k+1} \in T(x_{k+1})$, and $x_{k+1} = y_k - \eta (F(x_k) + \xi_{k+1})$. -/
def IsGR2Step (F : H → H) (T : H → Set H) (ω η : ℝ)
    (yPrev x y xNext ξNext : H) : Prop :=
  ξNext ∈ T xNext ∧ y = ((ω - 1) / ω) • x + (1 / ω) • yPrev ∧
    xNext = y - η • (F x + ξNext)

/-- Definitional unfolding of `IsGR2Step`. -/
theorem isGR2Step_def (F : H → H) (T : H → Set H) (ω η : ℝ)
    (yPrev x y xNext ξNext : H) :
    IsGR2Step F T ω η yPrev x y xNext ξNext ↔
      ξNext ∈ T xNext ∧ y = ((ω - 1) / ω) • x + (1 / ω) • yPrev ∧
        xNext = y - η • (F x + ξNext) := Iff.rfl

/-- Equivalence with the resolvent formulation `\label{eq:GR4NI}`:
a step `IsGR2Step` holds if and only if
$y = \frac{\omega - 1}{\omega} x + \frac{1}{\omega} y_{\mathrm{prev}}$ and
$x^+ \in J_{\eta T}(y - \eta F(x))$. -/
theorem isGR2Step_iff_setResolvent {F : H → H} {T : H → Set H} {ω η : ℝ}
    {yPrev x y xNext : H} :
    (∃ ξNext, IsGR2Step F T ω η yPrev x y xNext ξNext) ↔
      y = ((ω - 1) / ω) • x + (1 / ω) • yPrev ∧
      xNext ∈ MonotoneOperator.setResolvent T η (y - η • F x) := by
  simp only [isGR2Step_def, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξNext, hξNext, hy, hxNext⟩
    exact ⟨hy, ⟨ξNext, hξNext, by rw [hxNext, smul_add]; abel⟩⟩
  · rintro ⟨hy, ⟨ξNext, hξNext, hxNext⟩⟩
    refine ⟨ξNext, hξNext, hy, ?_⟩
    have : xNext = y - η • F x - η • ξNext := eq_sub_of_add_eq hxNext
    rw [this, smul_add]; abel

/-- **Lemma 6.3** (`\label{le:GR4NI_key_est1}`, eq. `\label{eq:GR4NI_key_est1}`):
given two consecutive GR steps (so $x_k = y_{k-1} - \eta (F(x_{k-1}) + \xi_k)$ with
$\xi_k \in T(x_k)$, $y_k = \frac{\omega - 1}{\omega} x_k + \frac{1}{\omega} y_{k-1}$,
$x_{k+1} = y_k - \eta (F(x_k) + \xi_{k+1})$ with $\xi_{k+1} \in T(x_{k+1})$, and
$y_{k+1} = \frac{\omega - 1}{\omega} x_{k+1} + \frac{1}{\omega} y_k$), if $T$ is $3$-cyclically
monotone, $F$ is $L$-Lipschitz continuous, $\omega > 1$, $\eta > 0$, $\gamma > 0$, and
$x^\star \in \mathrm{zer}(F + T)$, then:
$$\omega \|y_{k+1} - x^\star\|^2 + (\omega - 1)(\omega - \gamma) \|x_{k+1} - x_k\|^2 \le
  \omega \|y_k - x^\star\|^2 + \frac{(\omega - 1) L^2 \eta^2}{\gamma} \|x_k - x_{k-1}\|^2
  - \omega (\omega - 1) \|x_k - y_k\|^2
  - \frac{(\omega - 1)(1 - \omega^2 + \omega)}{\omega} \|x_{k+1} - y_k\|^2
  - 2 \eta (\omega - 1) \langle F(x_k) - F(x^\star), x_k - x^\star \rangle.$$ -/
theorem grNI_key_est1 {F : H → H} {T : H → Set H} {L ω η γ : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hω : 1 < ω) (hη : 0 < η) (hγ : 0 < γ)
    {xPrev yPrev x y xNext yNext ξ ξNext : H}
    (hξ : ξ ∈ T x) (hx_prev : x = yPrev - η • (F xPrev + ξ))
    (hstep : IsGR2Step F T ω η yPrev x y xNext ξNext)
    (hyNext : yNext = ((ω - 1) / ω) • xNext + (1 / ω) • y) :
    ω * ‖yNext - xStar‖ ^ 2 + (ω - 1) * (ω - γ) * ‖xNext - x‖ ^ 2 ≤
      ω * ‖y - xStar‖ ^ 2 + (ω - 1) * L ^ 2 * η ^ 2 / γ * ‖x - xPrev‖ ^ 2
      - ω * (ω - 1) * ‖x - y‖ ^ 2
      - (ω - 1) * (1 - ω ^ 2 + ω) / ω * ‖xNext - y‖ ^ 2
      - 2 * η * (ω - 1) * ⟪F x - F xStar, x - xStar⟫_ℝ := by
  obtain ⟨hξNext, hy, hxNext⟩ := hstep
  have hω0 : 0 < ω := by linarith
  have hωm1 : 0 < ω - 1 := by linarith
  have hξStar : -F xStar ∈ T xStar := mem_zeroSet_compositeOp_iff.mp hxStar
  have hcyc := three_cyclic_ineq hT hξNext hξStar hξ
  have hηξNext : η • ξNext = (y - xNext) - η • F x := by rw [hxNext, smul_add]; abel
  have hηξ : η • ξ = (yPrev - x) - η • F xPrev := by rw [hx_prev, smul_add]; abel
  have hyPrev_diff : yPrev - x = ω • (y - x) := by
    have h1 : ω • y = (ω - 1) • x + yPrev := by
      rw [hy, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hω0.ne',
        mul_one_div_cancel hω0.ne', one_smul]
    rw [smul_sub, h1, sub_smul, one_smul]; abel
  have hcyc_η : 0 ≤ ⟪y - xNext, xNext - xStar⟫_ℝ + ω * ⟪x - y, xNext - x⟫_ℝ +
      η * ⟪F xPrev - F x, xNext - x⟫_ℝ - η * ⟪F x - F xStar, x - xStar⟫_ℝ := by
    have hmul := mul_nonneg hη.le hcyc
    have ht1 : η * ⟪ξNext, xNext - xStar⟫_ℝ =
        ⟪y - xNext, xNext - xStar⟫_ℝ - η * ⟪F x, xNext - xStar⟫_ℝ := by
      rw [← real_inner_smul_left, hηξNext, inner_sub_left, real_inner_smul_left]
    have ht2 : η * ⟪-F xStar, xStar - x⟫_ℝ = η * ⟪F xStar, x - xStar⟫_ℝ := by
      rw [inner_neg_left, show xStar - x = -(x - xStar) by abel, inner_neg_right, neg_neg]
    have ht3 : η * ⟪ξ, x - xNext⟫_ℝ =
        ω * ⟪x - y, xNext - x⟫_ℝ - η * ⟪F xPrev, x - xNext⟫_ℝ := by
      rw [← real_inner_smul_left, hηξ, hyPrev_diff, inner_sub_left, real_inner_smul_left,
        real_inner_smul_left]
      have hs : ⟪y - x, x - xNext⟫_ℝ = ⟪x - y, xNext - x⟫_ℝ := by
        rw [show y - x = -(x - y) by abel, show x - xNext = -(xNext - x) by abel,
          inner_neg_left, inner_neg_right, neg_neg]
      rw [hs]
    have hF_combine : -(η * ⟪F x, xNext - xStar⟫_ℝ) + η * ⟪F xStar, x - xStar⟫_ℝ -
        η * ⟪F xPrev, x - xNext⟫_ℝ =
        η * ⟪F xPrev - F x, xNext - x⟫_ℝ - η * ⟪F x - F xStar, x - xStar⟫_ℝ := by
      have ha : xNext - xStar = (xNext - x) + (x - xStar) := by abel
      have hb : ⟪F xPrev, x - xNext⟫_ℝ = -⟪F xPrev, xNext - x⟫_ℝ := by
        rw [show x - xNext = -(xNext - x) by abel, inner_neg_right]
      rw [ha, inner_add_right, hb, inner_sub_left, inner_sub_left]; ring
    linarith
  have hyoung : 2 * η * ⟪F xPrev - F x, xNext - x⟫_ℝ ≤
      L ^ 2 * η ^ 2 / γ * ‖x - xPrev‖ ^ 2 + γ * ‖xNext - x‖ ^ 2 := by
    have h1 := two_inner_le_young hγ (xNext - x) (η • (F xPrev - F x))
    rw [real_inner_comm, real_inner_smul_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have hl := hF_lip.norm_sub_sq_le xPrev x
    rw [norm_sub_rev xPrev x] at hl
    have hmul : η ^ 2 * ‖F xPrev - F x‖ ^ 2 / γ ≤ L ^ 2 * η ^ 2 / γ * ‖x - xPrev‖ ^ 2 := by
      have h2 := mul_le_mul_of_nonneg_left hl (show 0 ≤ η ^ 2 / γ by positivity)
      have heq1 : η ^ 2 / γ * ‖F xPrev - F x‖ ^ 2 = η ^ 2 * ‖F xPrev - F x‖ ^ 2 / γ := by ring
      have heq2 : η ^ 2 / γ * (L ^ 2 * ‖x - xPrev‖ ^ 2) = L ^ 2 * η ^ 2 / γ * ‖x - xPrev‖ ^ 2 := by
        ring
      linarith
    linarith
  have hpol1 : 2 * ⟪y - xNext, xNext - xStar⟫_ℝ =
      ‖y - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2 - ‖xNext - y‖ ^ 2 := by
    have h := two_inner_sub_sub_eq y xNext xStar
    have h1 : xStar - xNext = -(xNext - xStar) := by abel
    rw [h1, inner_neg_right, norm_neg] at h
    have hn1 : ‖xStar - y‖ = ‖y - xStar‖ := norm_sub_rev xStar y
    have hn3 : ‖y - xNext‖ = ‖xNext - y‖ := norm_sub_rev y xNext
    rw [hn1, hn3] at h
    linarith
  have hpol2 : 2 * ⟪x - y, xNext - x⟫_ℝ = ‖xNext - y‖ ^ 2 - ‖x - y‖ ^ 2 - ‖xNext - x‖ ^ 2 := by
    have h := two_inner_sub_sub_eq y x xNext
    have h1 : y - x = -(x - y) := by abel
    rw [h1, inner_neg_left, norm_neg] at h
    linarith
  have hstep1 : ‖xNext - xStar‖ ^ 2 ≤
      ‖y - xStar‖ ^ 2 + (ω - 1) * ‖xNext - y‖ ^ 2 - ω * ‖x - y‖ ^ 2
      - (ω - γ) * ‖xNext - x‖ ^ 2 + L ^ 2 * η ^ 2 / γ * ‖x - xPrev‖ ^ 2
      - 2 * η * ⟪F x - F xStar, x - xStar⟫_ℝ := by nlinarith
  have haff : (ω - 1) * ‖xNext - xStar‖ ^ 2 =
      ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 + (ω - 1) / ω * ‖xNext - y‖ ^ 2 := by
    have h1 : ω • yNext = (ω - 1) • xNext + y := by
      rw [hyNext, smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hω0.ne',
        mul_one_div_cancel hω0.ne', one_smul]
    have ha : (ω - 1) • (xNext - xStar) = ω • (yNext - xStar) - (y - xStar) := by
      rw [smul_sub, smul_sub, h1]; module
    have hb : ω • (yNext - y) = (ω - 1) • (xNext - y) := by
      rw [smul_sub, h1, smul_sub]; module
    have hsq1 : (ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2 =
        ω ^ 2 * ‖yNext - xStar‖ ^ 2 - 2 * ω * ⟪yNext - xStar, y - xStar⟫_ℝ + ‖y - xStar‖ ^ 2 := by
      have hL_eq : ‖(ω - 1) • (xNext - xStar)‖ ^ 2 = (ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hR_eq : ‖ω • (yNext - xStar) - (y - xStar)‖ ^ 2 =
          ω ^ 2 * ‖yNext - xStar‖ ^ 2 - 2 * ω * ⟪yNext - xStar, y - xStar⟫_ℝ + ‖y - xStar‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_left]
        ring
      rw [← hL_eq, ← hR_eq, ha]
    have hpol3 : 2 * ⟪yNext - xStar, y - xStar⟫_ℝ =
        ‖yNext - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2 - ‖yNext - y‖ ^ 2 := by
      have h := norm_sub_sq_real (yNext - xStar) (y - xStar)
      have hr : (yNext - xStar) - (y - xStar) = yNext - y := by abel
      rw [hr] at h; linarith
    have hny : ω ^ 2 * ‖yNext - y‖ ^ 2 = (ω - 1) ^ 2 * ‖xNext - y‖ ^ 2 := by
      have hn : ‖ω • (yNext - y)‖ ^ 2 = ‖(ω - 1) • (xNext - y)‖ ^ 2 := by rw [hb]
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
        sq_abs, sq_abs] at hn
      exact hn
    have h2 : (ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2 =
        ω * (ω - 1) * ‖yNext - xStar‖ ^ 2 - (ω - 1) * ‖y - xStar‖ ^ 2 + ω * ‖yNext - y‖ ^ 2 := by
      have hsub : ω ^ 2 * ‖yNext - xStar‖ ^ 2 -
          ω * (‖yNext - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2 - ‖yNext - y‖ ^ 2) + ‖y - xStar‖ ^ 2 =
          ω * (ω - 1) * ‖yNext - xStar‖ ^ 2 - (ω - 1) * ‖y - xStar‖ ^ 2 + ω * ‖yNext - y‖ ^ 2 := by
        ring
      calc
        (ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2
          = ω ^ 2 * ‖yNext - xStar‖ ^ 2 - ω * (2 * ⟪yNext - xStar, y - xStar⟫_ℝ) +
              ‖y - xStar‖ ^ 2 := by linarith
        _ = ω ^ 2 * ‖yNext - xStar‖ ^ 2 -
              ω * (‖yNext - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2 - ‖yNext - y‖ ^ 2) +
              ‖y - xStar‖ ^ 2 := by rw [hpol3]
        _ = ω * (ω - 1) * ‖yNext - xStar‖ ^ 2 - (ω - 1) * ‖y - xStar‖ ^ 2 +
              ω * ‖yNext - y‖ ^ 2 := hsub
    have h3 : ω * ((ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2) =
        (ω - 1) * (ω * (ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) +
          (ω - 1) * ‖xNext - y‖ ^ 2) := by
      calc
        ω * ((ω - 1) ^ 2 * ‖xNext - xStar‖ ^ 2)
          = ω * (ω * (ω - 1) * ‖yNext - xStar‖ ^ 2 - (ω - 1) * ‖y - xStar‖ ^ 2) +
              ω ^ 2 * ‖yNext - y‖ ^ 2 := by rw [h2]; ring
        _ = ω * (ω * (ω - 1) * ‖yNext - xStar‖ ^ 2 - (ω - 1) * ‖y - xStar‖ ^ 2) +
              (ω - 1) ^ 2 * ‖xNext - y‖ ^ 2 := by rw [hny]
        _ = (ω - 1) * (ω * (ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) +
              (ω - 1) * ‖xNext - y‖ ^ 2) := by ring
    have h4 : ω * (ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 + (ω - 1) / ω * ‖xNext - y‖ ^ 2) =
        ω * (ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2) + (ω - 1) * ‖xNext - y‖ ^ 2 := by
      field_simp [hω0.ne']
    have h5 : (ω - 1) * (ω * ((ω - 1) * ‖xNext - xStar‖ ^ 2)) =
        (ω - 1) * (ω * (ω * ‖yNext - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 +
          (ω - 1) / ω * ‖xNext - y‖ ^ 2)) := by
      rw [h4, ← h3]; ring
    exact mul_left_cancel₀ hω0.ne' (mul_left_cancel₀ hωm1.ne' h5)
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 hωm1.le
  have hcoeff : (ω - 1) * (ω - 1) - (ω - 1) / ω = -((ω - 1) * (1 - ω ^ 2 + ω) / ω) := by
    field_simp [hω0.ne']; ring
  have hcoeff_lip : (ω - 1) * (L ^ 2 * η ^ 2 / γ) = (ω - 1) * L ^ 2 * η ^ 2 / γ := by ring
  nlinarith

/-- **Theorem 6.2 (Part 1 — Golden Ratio)** (`\label{th:GR4NI_convergence}`, eq.
`\label{eq:GR4NI_convergence1}`, repaired to sum from $l = 1$ with initial potential
$\mathcal{V}_1$):
for $1 < \omega \le (1 + \sqrt{5}) / 2$ (equivalently $1 + \omega - \omega^2 \ge 0$),
$0 < \eta < \omega / (2L)$, $T$ $3$-cyclically monotone, and $F$ $L$-Lipschitz and star-monotone
at $x^\star \in \mathrm{zer}(F + T)$:
$$\frac{1}{k} \sum_{l=1}^k \|F(x^l) + \xi^l\|^2 \le
  \frac{(\omega^2 - 2 L^2 \eta^2) \omega}{(\omega^2 - 4 L^2 \eta^2) \eta^2 (\omega - 1)}
  \frac{\mathcal{V}_1}{k},$$
where $\mathcal{V}_1 = \omega \|y^1 - x^\star\|^2 + \frac{\omega (\omega - 1)}{2}
\|x^1 - x^0\|^2$. -/
theorem grNI_convergence {F : H → H} {T : H → Set H} {L ω η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hω1 : 1 < ω) (hω_gr : 0 ≤ 1 + ω - ω ^ 2)
    (hη : 0 < η) (h2Lη : 2 * L * η < ω)
    {x y ξ : ℕ → H}
    (hstep : ∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2)))
    (hstep0 : IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) (ξ 1)) :
    let φ := (ω ^ 2 - 4 * L ^ 2 * η ^ 2) / (2 * ω)
    let M := (ω ^ 2 - 2 * L ^ 2 * η ^ 2) * ω / ((ω ^ 2 - 4 * L ^ 2 * η ^ 2) * η ^ 2 * (ω - 1))
    let V₁ := ω * ‖y 1 - xStar‖ ^ 2 + ω * (ω - 1) / 2 * ‖x 1 - x 0‖ ^ 2
    0 < φ ∧ 0 < M ∧
    ∀ k : ℕ, 1 ≤ k →
      (∑ l ∈ Finset.Icc 1 k, ‖F (x l) + ξ l‖ ^ 2) / (k : ℝ) ≤
        M * ((∑ l ∈ Finset.Icc 1 k,
          (ω - 1) * (ω * ‖x l - y l‖ ^ 2 + φ * ‖x l - x (l - 1)‖ ^ 2)) / (k : ℝ)) ∧
      M * ((∑ l ∈ Finset.Icc 1 k,
          (ω - 1) * (ω * ‖x l - y l‖ ^ 2 + φ * ‖x l - x (l - 1)‖ ^ 2)) / (k : ℝ)) ≤
        M * V₁ / (k : ℝ) := by
  intro φ M V₁
  have hω0 : 0 < ω := by linarith
  have hωm1 : 0 < ω - 1 := by linarith
  have h2Lη_nn : 0 ≤ 2 * L * η := by positivity
  have hωsq : 0 < ω ^ 2 - 4 * L ^ 2 * η ^ 2 := by nlinarith
  have hωsq2 : 0 < ω ^ 2 - 2 * L ^ 2 * η ^ 2 := by nlinarith
  have hφ_pos : 0 < φ := by positivity
  have hM_pos : 0 < M := by positivity
  have hprev_eq : ∀ k, ξ (k + 1) ∈ T (x (k + 1)) ∧
      x (k + 1) = y k - η • (F (x k) + ξ (k + 1)) := by
    intro k; cases k with
    | zero => exact ⟨hstep0.1, hstep0.2.2⟩
    | succ m => exact ⟨(hstep m).1, (hstep m).2.2⟩
  let V : ℕ → ℝ := fun k ↦ ω * ‖y (k + 1) - xStar‖ ^ 2 + ω * (ω - 1) / 2 * ‖x (k + 1) - x k‖ ^ 2
  have hV_nn : ∀ k, 0 ≤ V k := fun _ ↦ by positivity
  have hV_step : ∀ k,
      V (k + 1) ≤ V k -
        (ω - 1) * (ω * ‖x (k + 1) - y (k + 1)‖ ^ 2 + φ * ‖x (k + 1) - x k‖ ^ 2) := by
    intro k
    have hkey := grNI_key_est1 hT hF_lip hxStar hω1 hη (show 0 < ω / 2 by positivity)
      (hprev_eq k).1 (hprev_eq k).2 (hstep k) (hstep (k + 1)).2.1
    have hstar := hF_star (x (k + 1))
    have hstar_nn : 0 ≤ 2 * η * (ω - 1) * ⟪F (x (k + 1)) - F xStar, x (k + 1) - xStar⟫_ℝ :=
      mul_nonneg (by positivity) hstar
    have hgr_nn : 0 ≤ (ω - 1) * (1 - ω ^ 2 + ω) / ω * ‖x (k + 2) - y (k + 1)‖ ^ 2 :=
      mul_nonneg (div_nonneg (mul_nonneg hωm1.le (by linarith)) hω0.le) (sq_nonneg _)
    have hcoef1 : (ω - 1) * (ω - ω / 2) = ω * (ω - 1) / 2 := by ring
    have hcoef2 : (ω - 1) * L ^ 2 * η ^ 2 / (ω / 2) = ω * (ω - 1) / 2 - (ω - 1) * φ := by
      simp only [φ]; field_simp [hω0.ne']; ring
    rw [hcoef1, hcoef2] at hkey
    simp only [V]
    linarith
  have hpoint_w : ∀ k,
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 ≤
        M * ((ω - 1) * (ω * ‖x (k + 1) - y (k + 1)‖ ^ 2 + φ * ‖x (k + 1) - x k‖ ^ 2)) := by
    intro k
    have hy_diff : y (k + 1) - x (k + 1) = (η / ω) • (F (x k) + ξ (k + 1)) := by
      have h1 : y (k + 1) = ((ω - 1) / ω) • x (k + 1) + (1 / ω) • y k := (hstep k).2.1
      have h2 : y k = x (k + 1) + η • (F (x k) + ξ (k + 1)) := by
        rw [(hprev_eq k).2]; abel
      rw [h1, h2, smul_add, smul_smul, one_div_mul_eq_div]
      have hc : (ω - 1) / ω + 1 / ω = 1 := by field_simp [hω0.ne']; ring
      calc
        ((ω - 1) / ω) • x (k + 1) + ((1 / ω) • x (k + 1) + (η / ω) • (F (x k) + ξ (k + 1))) -
            x (k + 1)
          = (((ω - 1) / ω + 1 / ω) • x (k + 1) - x (k + 1)) +
              (η / ω) • (F (x k) + ξ (k + 1)) := by rw [add_smul]; abel
        _ = (η / ω) • (F (x k) + ξ (k + 1)) := by rw [hc, one_smul, sub_self, zero_add]
    have hbreve : ‖F (x k) + ξ (k + 1)‖ ^ 2 = ω ^ 2 / η ^ 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
      have hn : ‖y (k + 1) - x (k + 1)‖ ^ 2 = η ^ 2 / ω ^ 2 * ‖F (x k) + ξ (k + 1)‖ ^ 2 := by
        rw [hy_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      rw [norm_sub_rev (y (k + 1)) (x (k + 1))] at hn
      rw [hn]; field_simp [hω0.ne', hη.ne']
    have ht_pos : 0 < φ * ω / (L ^ 2 * η ^ 2) := by positivity
    have hy1 := norm_add_sq_le_young ht_pos (F (x (k + 1)) - F (x k)) (F (x k) + ξ (k + 1))
    have hrew : (F (x (k + 1)) - F (x k)) + (F (x k) + ξ (k + 1)) = F (x (k + 1)) + ξ (k + 1) := by
      abel
    rw [hrew, hbreve] at hy1
    have hlip := hF_lip.norm_sub_sq_le (x (k + 1)) (x k)
    have hmul := mul_le_mul_of_nonneg_left hlip (show 0 ≤ 1 + φ * ω / (L ^ 2 * η ^ 2) by positivity)
    have hc1 : (1 + φ * ω / (L ^ 2 * η ^ 2)) * L ^ 2 = M * (ω - 1) * φ := by
      simp only [M, φ]; field_simp [hL.ne', hη.ne', hω0.ne', hωm1.ne', hωsq.ne']; ring
    have hc2 : (1 + 1 / (φ * ω / (L ^ 2 * η ^ 2))) * (ω ^ 2 / η ^ 2) = M * (ω - 1) * ω := by
      simp only [M, φ]; field_simp [hL.ne', hη.ne', hω0.ne', hωm1.ne', hωsq.ne']; ring
    calc
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2
        ≤ (1 + φ * ω / (L ^ 2 * η ^ 2)) * (L ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            (1 + 1 / (φ * ω / (L ^ 2 * η ^ 2))) * (ω ^ 2 / η ^ 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2) :=
          by linarith
      _ = M * (ω - 1) * φ * ‖x (k + 1) - x k‖ ^ 2 +
            M * (ω - 1) * ω * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
          rw [← mul_assoc, ← mul_assoc, hc1, hc2]
      _ = M * ((ω - 1) * (ω * ‖x (k + 1) - y (k + 1)‖ ^ 2 + φ * ‖x (k + 1) - x k‖ ^ 2)) := by ring
  refine ⟨hφ_pos, hM_pos, fun k hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∑ l ∈ Finset.Icc 1 k, ‖F (x l) + ξ l‖ ^ 2 ≤
      M * ∑ l ∈ Finset.Icc 1 k, (ω - 1) * (ω * ‖x l - y l‖ ^ 2 + φ * ‖x l - x (l - 1)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    simpa using hpoint_w m
  have h2 : ∑ l ∈ Finset.Icc 1 k, (ω - 1) * (ω * ‖x l - y l‖ ^ 2 + φ * ‖x l - x (l - 1)‖ ^ 2) ≤
      V₁ := by
    rw [sum_Icc_one_eq_sum_range
      (fun l ↦ (ω - 1) * (ω * ‖x l - y l‖ ^ 2 + φ * ‖x l - x (l - 1)‖ ^ 2)) k]
    simp only [Nat.add_sub_cancel]
    have htel := sum_le_sub_of_step_le hV_step k
    linarith [hV_nn k]
  constructor
  · have hdiv := div_le_div_of_nonneg_right h1 hkpos.le
    rwa [mul_div_assoc] at hdiv
  · have hmul := mul_le_mul_of_nonneg_left h2 hM_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hkpos.le
    rwa [mul_div_assoc] at hdiv

/-- **Theorem 6.2 (Part 2 — Extended Golden Ratio GR+)** (`\label{th:GR4NI_convergence}`, eq.
`\label{eq:GR4NI_convergence2}`, repaired):
for $(1 + \sqrt{5}) / 2 < \omega < 1 + \sqrt{3}$ (equivalently $\omega^2 - \omega - 1 > 0$ and
$\psi := (2\omega + 2 - \omega^2)/\omega > 0$) and $0 < \eta < \psi / (2L)$, setting
$\kappa = (\psi^2 - 4 L^2 \eta^2) / (2\psi)$ and
$\hat{M} = (\omega^2 \psi^2 - 2 L^2 \eta^2 (2\omega^2 - \psi^2)) /
  ((\omega - 1)(\psi^2 - 4 L^2 \eta^2) \eta^2 \psi)$:
$$\frac{1}{k} \sum_{l=1}^k \|F(x^l) + \xi^l\|^2 \le
  \hat{M} \cdot \frac{1}{k} \sum_{l=1}^k (\omega - 1)
    \left(\psi \|x^l - y^l\|^2 + \kappa \|x^l - x^{l-1}\|^2\right) \le
  \frac{\hat{M} \hat{\mathcal{V}}_1}{k},$$
where $\hat{\mathcal{V}}_1 = \omega \|y^1 - x^\star\|^2 + \frac{\psi (\omega - 1)}{2}
\|x^1 - x^0\|^2$. -/
theorem grPlusNI_convergence {F : H → H} {T : H → Set H} {L ω η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsKCyclicallyMonotone 3 T)
    (hF_lip : IsLipschitzOp L F) (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hω1 : 1 < ω) (hω_lo : 0 < ω ^ 2 - ω - 1) (hω_hi : 0 < 2 * ω + 2 - ω ^ 2)
    (hη : 0 < η) (h2Lη : 2 * L * η < (2 * ω + 2 - ω ^ 2) / ω)
    {x y ξ : ℕ → H}
    (hstep : ∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2)))
    (hstep0 : IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) (ξ 1)) :
    let ψ := (2 * ω + 2 - ω ^ 2) / ω
    let κ := (ψ ^ 2 - 4 * L ^ 2 * η ^ 2) / (2 * ψ)
    let M := (ω ^ 2 * ψ ^ 2 - 2 * L ^ 2 * η ^ 2 * (2 * ω ^ 2 - ψ ^ 2)) /
        ((ω - 1) * (ψ ^ 2 - 4 * L ^ 2 * η ^ 2) * η ^ 2 * ψ)
    let V₁ := ω * ‖y 1 - xStar‖ ^ 2 + ψ * (ω - 1) / 2 * ‖x 1 - x 0‖ ^ 2
    0 < ψ ∧ 0 < κ ∧ 0 < M ∧
    ∀ k : ℕ, 1 ≤ k →
      (∑ l ∈ Finset.Icc 1 k, ‖F (x l) + ξ l‖ ^ 2) / (k : ℝ) ≤
        M * ((∑ l ∈ Finset.Icc 1 k,
          (ω - 1) * (ψ * ‖x l - y l‖ ^ 2 + κ * ‖x l - x (l - 1)‖ ^ 2)) / (k : ℝ)) ∧
      M * ((∑ l ∈ Finset.Icc 1 k,
          (ω - 1) * (ψ * ‖x l - y l‖ ^ 2 + κ * ‖x l - x (l - 1)‖ ^ 2)) / (k : ℝ)) ≤
        M * V₁ / (k : ℝ) := by
  intro ψ κ M V₁
  have hω0 : 0 < ω := by linarith
  have hωm1 : 0 < ω - 1 := by linarith
  have hψ_pos : 0 < ψ := div_pos hω_hi hω0
  have h2Lη_nn : 0 ≤ 2 * L * η := by positivity
  have hψsq : 0 < ψ ^ 2 - 4 * L ^ 2 * η ^ 2 := by nlinarith
  have hκ_pos : 0 < κ := by positivity
  have hM_num_pos : 0 < ω ^ 2 * ψ ^ 2 - 2 * L ^ 2 * η ^ 2 * (2 * ω ^ 2 - ψ ^ 2) := by
    have h1 : ω ^ 2 * ψ ^ 2 - 2 * L ^ 2 * η ^ 2 * (2 * ω ^ 2 - ψ ^ 2) =
        ω ^ 2 * (ψ ^ 2 - 4 * L ^ 2 * η ^ 2) + 2 * L ^ 2 * η ^ 2 * ψ ^ 2 := by ring
    rw [h1]; positivity
  have hM_pos : 0 < M := by positivity
  have hprev_eq : ∀ k, ξ (k + 1) ∈ T (x (k + 1)) ∧
      x (k + 1) = y k - η • (F (x k) + ξ (k + 1)) := by
    intro k; cases k with
    | zero => exact ⟨hstep0.1, hstep0.2.2⟩
    | succ m => exact ⟨(hstep m).1, (hstep m).2.2⟩
  let V : ℕ → ℝ := fun k ↦ ω * ‖y (k + 1) - xStar‖ ^ 2 + ψ * (ω - 1) / 2 * ‖x (k + 1) - x k‖ ^ 2
  have hV_nn : ∀ k, 0 ≤ V k := fun _ ↦ by positivity
  have hV_step : ∀ k,
      V (k + 1) ≤ V k -
        (ω - 1) * (ψ * ‖x (k + 1) - y (k + 1)‖ ^ 2 + κ * ‖x (k + 1) - x k‖ ^ 2) := by
    intro k
    have hkey := grNI_key_est1 hT hF_lip hxStar hω1 hη (show 0 < ψ / 2 by positivity)
      (hprev_eq k).1 (hprev_eq k).2 (hstep k) (hstep (k + 1)).2.1
    have hstar := hF_star (x (k + 1))
    have hstar_nn : 0 ≤ 2 * η * (ω - 1) * ⟪F (x (k + 1)) - F xStar, x (k + 1) - xStar⟫_ℝ :=
      mul_nonneg (by positivity) hstar
    have htri : ‖x (k + 2) - y (k + 1)‖ ^ 2 ≤
        2 * ‖x (k + 2) - x (k + 1)‖ ^ 2 + 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
      have h := norm_add_sq_le_young zero_lt_one (x (k + 2) - x (k + 1)) (x (k + 1) - y (k + 1))
      have hr : (x (k + 2) - x (k + 1)) + (x (k + 1) - y (k + 1)) = x (k + 2) - y (k + 1) := by abel
      rw [hr] at h; norm_num at h; linarith
    have hpos_coeff : 0 ≤ (ω - 1) * (ω ^ 2 - ω - 1) / ω := by positivity
    have hneg_coeff : -((ω - 1) * (1 - ω ^ 2 + ω) / ω) = (ω - 1) * (ω ^ 2 - ω - 1) / ω := by
      ring
    have hbd_xy := mul_le_mul_of_nonneg_left htri hpos_coeff
    have hψ_id : ω - 2 * (ω ^ 2 - ω - 1) / ω = ψ := by
      simp only [ψ]; field_simp [hω0.ne']; ring
    have hcoef_x1 : (ω - 1) * (ω - ψ / 2) =
        ψ * (ω - 1) / 2 + 2 * ((ω - 1) * (ω ^ 2 - ω - 1) / ω) := by
      have : (ω - 1) * (ω - ψ / 2) - 2 * ((ω - 1) * (ω ^ 2 - ω - 1) / ω) =
          (ω - 1) * ((ω - 2 * (ω ^ 2 - ω - 1) / ω) - ψ / 2) := by ring
      rw [hψ_id] at this; linarith
    have hcoef_xy : ω * (ω - 1) =
        (ω - 1) * ψ + 2 * ((ω - 1) * (ω ^ 2 - ω - 1) / ω) := by
      have : ω * (ω - 1) - 2 * ((ω - 1) * (ω ^ 2 - ω - 1) / ω) =
          (ω - 1) * (ω - 2 * (ω ^ 2 - ω - 1) / ω) := by ring
      rw [hψ_id] at this; linarith
    have hcoef_prev : (ω - 1) * L ^ 2 * η ^ 2 / (ψ / 2) = ψ * (ω - 1) / 2 - (ω - 1) * κ := by
      simp only [κ]; field_simp [hψ_pos.ne']; ring
    rw [hcoef_x1, hcoef_xy, hcoef_prev] at hkey
    have hsub_term : -((ω - 1) * (1 - ω ^ 2 + ω) / ω * ‖x (k + 2) - y (k + 1)‖ ^ 2) =
        (ω - 1) * (ω ^ 2 - ω - 1) / ω * ‖x (k + 2) - y (k + 1)‖ ^ 2 := by
      rw [← neg_mul, hneg_coeff]
    simp only [V]
    linarith
  have hpoint_w : ∀ k,
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 ≤
        M * ((ω - 1) * (ψ * ‖x (k + 1) - y (k + 1)‖ ^ 2 + κ * ‖x (k + 1) - x k‖ ^ 2)) := by
    intro k
    have hy_diff : y (k + 1) - x (k + 1) = (η / ω) • (F (x k) + ξ (k + 1)) := by
      have h1 : y (k + 1) = ((ω - 1) / ω) • x (k + 1) + (1 / ω) • y k := (hstep k).2.1
      have h2 : y k = x (k + 1) + η • (F (x k) + ξ (k + 1)) := by
        rw [(hprev_eq k).2]; abel
      rw [h1, h2, smul_add, smul_smul, one_div_mul_eq_div]
      have hc : (ω - 1) / ω + 1 / ω = 1 := by field_simp [hω0.ne']; ring
      calc
        ((ω - 1) / ω) • x (k + 1) + ((1 / ω) • x (k + 1) + (η / ω) • (F (x k) + ξ (k + 1))) -
            x (k + 1)
          = (((ω - 1) / ω + 1 / ω) • x (k + 1) - x (k + 1)) +
              (η / ω) • (F (x k) + ξ (k + 1)) := by rw [add_smul]; abel
        _ = (η / ω) • (F (x k) + ξ (k + 1)) := by rw [hc, one_smul, sub_self, zero_add]
    have hbreve : ‖F (x k) + ξ (k + 1)‖ ^ 2 = ω ^ 2 / η ^ 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
      have hn : ‖y (k + 1) - x (k + 1)‖ ^ 2 = η ^ 2 / ω ^ 2 * ‖F (x k) + ξ (k + 1)‖ ^ 2 := by
        rw [hy_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]
      rw [norm_sub_rev (y (k + 1)) (x (k + 1))] at hn
      rw [hn]; field_simp [hω0.ne', hη.ne']
    have ht_pos : 0 < ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2) := by positivity
    have hy1 := norm_add_sq_le_young ht_pos (F (x (k + 1)) - F (x k)) (F (x k) + ξ (k + 1))
    have hrew : (F (x (k + 1)) - F (x k)) + (F (x k) + ξ (k + 1)) = F (x (k + 1)) + ξ (k + 1) := by
      abel
    rw [hrew, hbreve] at hy1
    have hlip := hF_lip.norm_sub_sq_le (x (k + 1)) (x k)
    have hmul := mul_le_mul_of_nonneg_left hlip
      (show 0 ≤ 1 + ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2) by positivity)
    have hc1 : (1 + ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2)) * L ^ 2 = M * (ω - 1) * κ := by
      simp only [M, κ]; field_simp [hL.ne', hη.ne', hω0.ne', hωm1.ne', hψ_pos.ne', hψsq.ne']; ring
    have hc2 : (1 + 1 / (ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2))) * (ω ^ 2 / η ^ 2) =
        M * (ω - 1) * ψ := by
      simp only [M, κ]; field_simp [hL.ne', hη.ne', hω0.ne', hωm1.ne', hψ_pos.ne', hψsq.ne']; ring
    calc
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2
        ≤ (1 + ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2)) * (L ^ 2 * ‖x (k + 1) - x k‖ ^ 2) +
            (1 + 1 / (ω ^ 2 * κ / (ψ * L ^ 2 * η ^ 2))) *
              (ω ^ 2 / η ^ 2 * ‖x (k + 1) - y (k + 1)‖ ^ 2) := by linarith
      _ = M * (ω - 1) * κ * ‖x (k + 1) - x k‖ ^ 2 +
            M * (ω - 1) * ψ * ‖x (k + 1) - y (k + 1)‖ ^ 2 := by
          rw [← mul_assoc, ← mul_assoc, hc1, hc2]
      _ = M * ((ω - 1) * (ψ * ‖x (k + 1) - y (k + 1)‖ ^ 2 + κ * ‖x (k + 1) - x k‖ ^ 2)) := by ring
  refine ⟨hψ_pos, hκ_pos, hM_pos, fun k hk ↦ ?_⟩
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : ∑ l ∈ Finset.Icc 1 k, ‖F (x l) + ξ l‖ ^ 2 ≤
      M * ∑ l ∈ Finset.Icc 1 k, (ω - 1) * (ψ * ‖x l - y l‖ ^ 2 + κ * ‖x l - x (l - 1)‖ ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    simpa using hpoint_w m
  have h2 : ∑ l ∈ Finset.Icc 1 k, (ω - 1) * (ψ * ‖x l - y l‖ ^ 2 + κ * ‖x l - x (l - 1)‖ ^ 2) ≤
      V₁ := by
    rw [sum_Icc_one_eq_sum_range
      (fun l ↦ (ω - 1) * (ψ * ‖x l - y l‖ ^ 2 + κ * ‖x l - x (l - 1)‖ ^ 2)) k]
    simp only [Nat.add_sub_cancel]
    have htel := sum_le_sub_of_step_le hV_step k
    linarith [hV_nn k]
  constructor
  · have hdiv := div_le_div_of_nonneg_right h1 hkpos.le
    rwa [mul_div_assoc] at hdiv
  · have hmul := mul_le_mul_of_nonneg_left h2 hM_pos.le
    have hdiv := div_le_div_of_nonneg_right hmul hkpos.le
    rwa [mul_div_assoc] at hdiv

end GoldenRatio

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for `grNI_key_est1` and
`grNI_convergence` with `F = id`, `T = MonotoneOperator.ofFun id`, `L = 1`, `ω = 3 / 2`,
`η = 1 / 2`, `xStar = 0`, and non-stationary initial iterate `x 0 = 1`. -/
theorem grNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1
    let ω : ℝ := 3 / 2
    let η : ℝ := 1 / 2
    let xStar : ℝ := 0
    let state : ℕ → ℝ × ℝ :=
      Nat.rec (1, 1) (fun _ p ↦
        let yCur := ((ω - 1) * p.2 + p.1) / ω
        (yCur, (yCur - η * p.2) / (1 + η)))
    let yPrev : ℕ → ℝ := fun k ↦ (state k).1
    let x : ℕ → ℝ := fun k ↦ (state k).2
    let y : ℕ → ℝ := fun k ↦ ((ω - 1) * x k + yPrev k) / ω
    let ξ : ℕ → ℝ := x
    x 0 = 1 ∧ yPrev 0 = 1 ∧ x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ x 1 ≠ x 0 ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp L F ∧
    IsFunStarMonotoneAt F xStar ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < L ∧ 1 < ω ∧ 0 ≤ 1 + ω - ω ^ 2 ∧ 0 < η ∧ 2 * L * η < ω ∧ 0 < ω / 2 ∧
    (∀ k, ξ (k + 1) ∈ T (x (k + 1))) ∧
    (∀ k, x (k + 1) = y k - η • (F (x k) + ξ (k + 1))) ∧
    (∀ k, y (k + 2) = ((ω - 1) / ω) • x (k + 2) + (1 / ω) • y (k + 1)) ∧
    (∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2))) ∧
    IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) (ξ 1) := by
  intro F T L ω η xStar state yPrev x y ξ
  have hyPrev_succ : ∀ k, yPrev (k + 1) = y k := fun _ ↦ rfl
  have hx_succ : ∀ k, x (k + 1) = (y k - η * x k) / (1 + η) := fun _ ↦ rfl
  have hy_succ : ∀ k, y (k + 1) = ((ω - 1) / ω) • x (k + 1) + (1 / ω) • y k := fun k ↦ by
    simp only [y, hyPrev_succ, smul_eq_mul]; ring
  have hx_step : ∀ k, x (k + 1) = y k - η • (F (x k) + ξ (k + 1)) := fun k ↦ by
    rw [hx_succ]
    simp only [F, id_eq, ξ, smul_eq_mul, η]
    field_simp; ring
  have hy0 : y 0 = ((ω - 1) / ω) • x 0 + (1 / ω) • x 0 := by norm_num [y, x, yPrev, state, ω]
  refine ⟨rfl, rfl, by norm_num [x, state], by norm_num [F, x, state],
    by norm_num [x, y, yPrev, state, ω, η],
    MonotoneOperator.isKCyclicallyMonotone_ofFun_id 3,
    fun u v ↦ by simp [F, L], fun u ↦ by simp [F, xStar, sq_nonneg u],
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar]),
    by norm_num [L], by norm_num [ω], by norm_num [ω], by norm_num [η],
    by norm_num [L, η, ω], by norm_num [ω], fun _ ↦ rfl, hx_step,
    fun k ↦ hy_succ (k + 1), fun k ↦ ⟨rfl, hy_succ k, hx_step (k + 1)⟩,
    ⟨rfl, hy0, hx_step 0⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for `grPlusNI_convergence` with
`F = id`, `T = MonotoneOperator.ofFun id`, `L = 1`, `ω = 2`, `η = 1 / 4`, `xStar = 0`, and
non-stationary initial iterate `x 0 = 1`. -/
theorem grPlusNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1
    let ω : ℝ := 2
    let η : ℝ := 1 / 4
    let xStar : ℝ := 0
    let state : ℕ → ℝ × ℝ :=
      Nat.rec (1, 1) (fun _ p ↦
        let yCur := ((ω - 1) * p.2 + p.1) / ω
        (yCur, (yCur - η * p.2) / (1 + η)))
    let yPrev : ℕ → ℝ := fun k ↦ (state k).1
    let x : ℕ → ℝ := fun k ↦ (state k).2
    let y : ℕ → ℝ := fun k ↦ ((ω - 1) * x k + yPrev k) / ω
    let ξ : ℕ → ℝ := x
    x 0 = 1 ∧ yPrev 0 = 1 ∧ x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ x 1 ≠ x 0 ∧
    MonotoneOperator.IsKCyclicallyMonotone 3 T ∧
    IsLipschitzOp L F ∧
    IsFunStarMonotoneAt F xStar ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 < L ∧ 1 < ω ∧ 0 < ω ^ 2 - ω - 1 ∧ 0 < 2 * ω + 2 - ω ^ 2 ∧
    0 < η ∧ 2 * L * η < (2 * ω + 2 - ω ^ 2) / ω ∧
    (∀ k, IsGR2Step F T ω η (y k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2))) ∧
    IsGR2Step F T ω η (x 0) (x 0) (y 0) (x 1) (ξ 1) := by
  intro F T L ω η xStar state yPrev x y ξ
  have hyPrev_succ : ∀ k, yPrev (k + 1) = y k := fun _ ↦ rfl
  have hx_succ : ∀ k, x (k + 1) = (y k - η * x k) / (1 + η) := fun _ ↦ rfl
  have hy_succ : ∀ k, y (k + 1) = ((ω - 1) / ω) • x (k + 1) + (1 / ω) • y k := fun k ↦ by
    simp only [y, hyPrev_succ, smul_eq_mul]; ring
  have hx_step : ∀ k, x (k + 1) = y k - η • (F (x k) + ξ (k + 1)) := fun k ↦ by
    rw [hx_succ]
    simp only [F, id_eq, ξ, smul_eq_mul, η]
    field_simp; ring
  have hy0 : y 0 = ((ω - 1) / ω) • x 0 + (1 / ω) • x 0 := by norm_num [y, x, yPrev, state, ω]
  refine ⟨rfl, rfl, by norm_num [x, state], by norm_num [F, x, state],
    by norm_num [x, y, yPrev, state, ω, η],
    MonotoneOperator.isKCyclicallyMonotone_ofFun_id 3,
    fun u v ↦ by simp [F, L], fun u ↦ by simp [F, xStar, sq_nonneg u],
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar]),
    by norm_num [L], by norm_num [ω], by norm_num [ω], by norm_num [ω],
    by norm_num [η], by norm_num [L, η, ω],
    fun k ↦ ⟨rfl, hy_succ k, hx_step (k + 1)⟩,
    ⟨rfl, hy0, hx_step 0⟩⟩

end Witnesses

end Papers.arxiv_2303_17192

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
# Reflected Forward–Backward Splitting Method (Section 6.1)

Formalization of Section 6.1 of Quoc Tran-Dinh's survey *Sublinear
Convergence Rates of Extragradient-Type Methods: A Survey on Classical and Recent Developments*
(`arXiv:2303.17192v1`):

- Scheme `\label{eq:RFBS4NI}`: $y^k = 2 x^k - x^{k-1}$,
  $x^{k+1} \in J_{\eta T}(x^k - \eta F(y^k))$, reformulated via `\label{eq:RFBS4NI_reform}`.
- Lemma 6.1: potential function `\label{eq:RFBS4NI_potential_func}`
  descent and coercivity `\label{eq:RFBS4NI_est1}` (valid for all steps where both consecutive
  resolvent inclusions hold, i.e., $k \ge 1$).
- Lemma 6.2: residual bound `\label{eq:RFBS4NI_est2}` and
  monotonicity `\label{eq:RFBS4NI_est3}` under monotonicity of $F + T$.
- Theorem 6.1: $\mathcal{O}(1/\sqrt{k})$ best-iterate and
  last-iterate convergence rates for RFBS (repaired to sum from $l = 1$ with initial potential
  $\mathcal{V}_1$ and corrected $\kappa = 2 L^2 \eta^2 / (1 - 2 L^2 \eta^2)$).

## Main declarations

- `Papers.arxiv_2303_17192.IsRFBS2Step`,
  `Papers.arxiv_2303_17192.isRFBS2Step_iff_setResolvent`,
  `Papers.arxiv_2303_17192.rfbsPotential`
- `Papers.arxiv_2303_17192.rfbsNI_key_est1_descent`,
  `Papers.arxiv_2303_17192.rfbsNI_key_est1_lower`
  (Lemma 6.1)
- `Papers.arxiv_2303_17192.rfbsNI_key_est2_residual`,
  `Papers.arxiv_2303_17192.rfbsNI_key_est2_monotone`
  (Lemma 6.2)
- `Papers.arxiv_2303_17192.rfbsNI_convergence`
  (Theorem 6.1)
- `Papers.arxiv_2303_17192.rfbsNI_nonempty_witness`

## Source correspondence

- `SurveyEG_March2023_V7.tex`, Section 6.1:
  - `\label{eq:RFBS4NI}`, `\label{eq:RFBS4NI_potential_func}`: `IsRFBS2Step`,
    `isRFBS2Step_iff_setResolvent`, `rfbsPotential`
  - `\label{le:RFBS4NI_key_est1}`: `rfbsNI_key_est1_descent`, `rfbsNI_key_est1_lower`
  - `\label{le:RFBS4NI_key_est2}`: `rfbsNI_key_est2_residual`, `rfbsNI_key_est2_monotone`
  - `\label{th:RFBS_convergence}`: `rfbsNI_convergence`

## Formalization Notes

See `Papers/arxiv_2303_17192/README.md` (`## Formalization Notes`) for Section 6.1:
- Lemmas 6.1–6.2 and Theorem 6.1 rely on the previous resolvent inclusion at step $k$, which
  holds for all $k \ge 1$ and requires $0 \in F(x^0) + T(x^0)$ at $k = 0$ under the
  initialization $x^{-1} = x^0$.
- In Theorem 6.1, the constant $\kappa$ is formalized as
  $\kappa = 2 L^2 \eta^2 / (1 - 2 L^2 \eta^2)$ matching Lemma 6.2 (rather than the printed
  denominator $1 - L^2 \eta^2$).
-/

@[expose] public section

namespace Papers.arxiv_2303_17192

open Filter Set Topology
open scoped InnerProductSpace

section RFBS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One step of the reflected forward–backward splitting (RFBS) method:
$y_k = 2 x_k - x_{k-1}$, $\xi_{k+1} \in T(x_{k+1})$, and
$x_{k+1} = x_k - \eta (F(y_k) + \xi_{k+1})$. -/
def IsRFBS2Step (F : H → H) (T : H → Set H) (η : ℝ)
    (xPrev x y xNext ξNext : H) : Prop :=
  ξNext ∈ T xNext ∧ y = (2 : ℝ) • x - xPrev ∧ xNext = x - η • (F y + ξNext)

/-- Definitional unfolding of `IsRFBS2Step`. -/
theorem isRFBS2Step_def (F : H → H) (T : H → Set H) (η : ℝ)
    (xPrev x y xNext ξNext : H) :
    IsRFBS2Step F T η xPrev x y xNext ξNext ↔
      ξNext ∈ T xNext ∧ y = (2 : ℝ) • x - xPrev ∧ xNext = x - η • (F y + ξNext) := Iff.rfl

/-- Equivalence with the resolvent formulation `\label{eq:RFBS4NI}`:
a step `IsRFBS2Step` holds if and only if $y = 2 x - x_{\mathrm{prev}}$ and
$x^+ \in J_{\eta T}(x - \eta F(y))$. -/
theorem isRFBS2Step_iff_setResolvent {F : H → H} {T : H → Set H} {η : ℝ}
    {xPrev x y xNext : H} :
    (∃ ξNext, IsRFBS2Step F T η xPrev x y xNext ξNext) ↔
      y = (2 : ℝ) • x - xPrev ∧
      xNext ∈ MonotoneOperator.setResolvent T η (x - η • F y) := by
  simp only [isRFBS2Step_def, MonotoneOperator.mem_setResolvent_iff]
  constructor
  · rintro ⟨ξNext, hξNext, hy, hxNext⟩
    exact ⟨hy, ⟨ξNext, hξNext, by rw [hxNext, smul_add]; abel⟩⟩
  · rintro ⟨hy, ⟨ξNext, hξNext, hxNext⟩⟩
    refine ⟨ξNext, hξNext, hy, ?_⟩
    have : xNext = x - η • F y - η • ξNext := eq_sub_of_add_eq hxNext
    rw [this, smul_add]; abel

/-- Potential function `\label{eq:RFBS4NI_potential_func}` for RFBS:
$$\mathcal{V}_k = \|x_k - x^\star\|^2 + 2 \|x_k - x_{k-1}\|^2
  + (1 - \sqrt{2} L \eta) \|x_k - y_{k-1}\|^2
  + 2 \eta \langle F(y_{k-1}) - F(x^\star), x_k - x_{k-1} \rangle.$$ -/
noncomputable def rfbsPotential (F : H → H) (L η : ℝ) (xStar xPrev yPrev x : H) : ℝ :=
  ‖x - xStar‖ ^ 2 + 2 * ‖x - xPrev‖ ^ 2 + (1 - Real.sqrt 2 * L * η) * ‖x - yPrev‖ ^ 2 +
    2 * η * ⟪F yPrev - F xStar, x - xPrev⟫_ℝ

/-- Definitional unfolding of `rfbsPotential`. -/
theorem rfbsPotential_def (F : H → H) (L η : ℝ) (xStar xPrev yPrev x : H) :
    rfbsPotential F L η xStar xPrev yPrev x =
      ‖x - xStar‖ ^ 2 + 2 * ‖x - xPrev‖ ^ 2 + (1 - Real.sqrt 2 * L * η) * ‖x - yPrev‖ ^ 2 +
        2 * η * ⟪F yPrev - F xStar, x - xPrev⟫_ℝ := rfl

/-- **Lemma 6.1 (Part 1)** (`\label{le:RFBS4NI_key_est1}`, first line of `\label{eq:RFBS4NI_est1}`):
given two consecutive RFBS steps (so both $x_k = x_{k-1} - \eta (F(y_{k-1}) + \xi_k)$ with
$\xi_k \in T(x_k)$ and $x_{k+1} = x_k - \eta (F(y_k) + \xi_{k+1})$ with $\xi_{k+1} \in T(x_{k+1})$
hold), if $T$ is monotone and $F$ is $L$-Lipschitz continuous and star-monotone at
$x^\star \in \mathrm{zer}(F + T)$, then
$$\mathcal{V}_{k+1} + (1 - (1 + \sqrt{2}) L \eta) (\|y_k - x_k\|^2 + \|x_k - y_{k-1}\|^2)
  \le \mathcal{V}_k.$$ -/
theorem rfbsNI_key_est1_descent {F : H → H} {T : H → Set H} {L η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsSetMonotone T) (hF_lip : IsLipschitzOp L F)
    (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 ≤ L) (hη : 0 < η)
    {xPrev yPrev x y xNext ξ ξNext : H}
    (hξ : ξ ∈ T x) (hx_prev : x = xPrev - η • (F yPrev + ξ))
    (hstep : IsRFBS2Step F T η xPrev x y xNext ξNext) :
    rfbsPotential F L η xStar x y xNext +
        (1 - (1 + Real.sqrt 2) * L * η) * (‖y - x‖ ^ 2 + ‖x - yPrev‖ ^ 2) ≤
      rfbsPotential F L η xStar xPrev yPrev x := by
  obtain ⟨hξNext, hy, hxNext⟩ := hstep
  have hξStar : -F xStar ∈ T xStar := mem_zeroSet_compositeOp_iff.mp hxStar
  have hdist := norm_sub_sq_step x xNext xStar
  have hdx : xNext - x = -(η • (F y + ξNext)) := by rw [hxNext]; abel
  have hdy : y - x = x - xPrev := by rw [hy, two_smul]; abel
  have hT_star : -⟪F xStar, xNext - xStar⟫_ℝ ≤ ⟪ξNext, xNext - xStar⟫_ℝ := by
    have hm := hT hξNext hξStar
    rw [real_inner_comm, sub_neg_eq_add, inner_add_left] at hm
    linarith
  have h1 : ⟪F y - F xStar, xNext - y⟫_ℝ + ⟪F y - F xStar, y - xStar⟫_ℝ ≤
      ⟪F y + ξNext, xNext - xStar⟫_ℝ := by
    have ha : xNext - xStar = (xNext - y) + (y - xStar) := by abel
    have hsum_x : ⟪F y - F xStar, xNext - y⟫_ℝ + ⟪F y - F xStar, y - xStar⟫_ℝ =
        ⟪F y, xNext - xStar⟫_ℝ - ⟪F xStar, xNext - xStar⟫_ℝ := by
      rw [← inner_add_right, ← ha, inner_sub_left]
    rw [hsum_x, inner_add_left]
    linarith
  have hsplit_Fy : ⟪F y - F xStar, y - xNext⟫_ℝ =
      ⟪F yPrev - F xStar, x - xPrev⟫_ℝ - ⟪F y - F xStar, xNext - x⟫_ℝ +
        ⟪F y - F yPrev, y - x⟫_ℝ := by
    rw [← hdy]
    have ha : y - xNext = (y - x) - (xNext - x) := by abel
    have hb : F y - F xStar = (F yPrev - F xStar) + (F y - F yPrev) := by abel
    rw [ha, inner_sub_right]
    have hsplit1 : ⟪F y - F xStar, y - x⟫_ℝ =
        ⟪F yPrev - F xStar, y - x⟫_ℝ + ⟪F y - F yPrev, y - x⟫_ℝ := by
      rw [hb, inner_add_left]
    linarith
  have hT_step : 2 * η * ⟪F y - F yPrev, xNext - x⟫_ℝ ≤
      ‖y - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖xNext - y‖ ^ 2 := by
    have hm := hT hξNext hξ
    have hηξ : η • (ξNext - ξ) = (y - xNext) - η • (F y - F yPrev) := by
      have h1 : η • ξNext = x - xNext - η • F y := by rw [hxNext, smul_add]; abel
      have h2 : η • ξ = xPrev - x - η • F yPrev := by rw [hx_prev, smul_add]; abel
      rw [smul_sub, h1, h2, hy, two_smul, smul_sub]; abel
    have hnn : 0 ≤ ⟪(y - xNext) - η • (F y - F yPrev), xNext - x⟫_ℝ := by
      rw [← hηξ, real_inner_smul_left, real_inner_comm]
      exact mul_nonneg hη.le hm
    rw [inner_sub_left, real_inner_smul_left] at hnn
    have hpol : 2 * ⟪y - xNext, xNext - x⟫_ℝ = ‖y - x‖ ^ 2 - ‖xNext - x‖ ^ 2 - ‖xNext - y‖ ^ 2 := by
      have h := two_inner_sub_sub_eq y xNext x
      have h1 : x - xNext = -(xNext - x) := by abel
      rw [h1, inner_neg_right, norm_neg] at h
      have hn1 : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
      have hn2 : ‖y - xNext‖ = ‖xNext - y‖ := norm_sub_rev y xNext
      rw [hn1, hn2] at h
      linarith
    linarith
  have hcs_young : 2 * η * ⟪F y - F yPrev, y - xNext⟫_ℝ ≤
      η * L * (Real.sqrt 2 + 1) * ‖y - x‖ ^ 2 + η * L * ‖x - yPrev‖ ^ 2 +
        Real.sqrt 2 * η * L * ‖xNext - y‖ ^ 2 := by
    have hcs : ⟪F y - F yPrev, y - xNext⟫_ℝ ≤ L * ‖y - yPrev‖ * ‖xNext - y‖ := by
      have h1 : ⟪F y - F yPrev, y - xNext⟫_ℝ ≤ ‖F y - F yPrev‖ * ‖y - xNext‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 := hF_lip y yPrev
      rw [norm_sub_rev y xNext] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hy1 : 2 * (‖y - yPrev‖ * ‖xNext - y‖) ≤
        1 / Real.sqrt 2 * ‖y - yPrev‖ ^ 2 + Real.sqrt 2 * ‖xNext - y‖ ^ 2 := by
      have hsq : 0 ≤ (‖y - yPrev‖ - Real.sqrt 2 * ‖xNext - y‖) ^ 2 := sq_nonneg _
      have hmul : 0 ≤ Real.sqrt 2 *
          (1 / Real.sqrt 2 * ‖y - yPrev‖ ^ 2 + Real.sqrt 2 * ‖xNext - y‖ ^ 2 -
            2 * (‖y - yPrev‖ * ‖xNext - y‖)) := by
        have heq : Real.sqrt 2 * (1 / Real.sqrt 2 * ‖y - yPrev‖ ^ 2 +
              Real.sqrt 2 * ‖xNext - y‖ ^ 2 - 2 * (‖y - yPrev‖ * ‖xNext - y‖)) =
            (‖y - yPrev‖ - Real.sqrt 2 * ‖xNext - y‖) ^ 2 := by
          have hs2_ne : Real.sqrt 2 ≠ 0 := hs2.ne'
          field_simp [hs2_ne]
          nlinarith [hsq2]
        rw [heq]; exact hsq
      have hdiv := nonneg_of_mul_nonneg_right hmul hs2
      linarith
    have hy2 : 1 / Real.sqrt 2 * ‖y - yPrev‖ ^ 2 ≤
        (Real.sqrt 2 + 1) * ‖y - x‖ ^ 2 + ‖x - yPrev‖ ^ 2 := by
      have ht_pos : 0 < 1 + Real.sqrt 2 := by positivity
      have htri := norm_add_sq_le_young ht_pos (y - x) (x - yPrev)
      have hrew : (y - x) + (x - yPrev) = y - yPrev := by abel
      rw [hrew] at htri
      have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ 1 / Real.sqrt 2 by positivity)
      have hc1 : 1 / Real.sqrt 2 * (1 + (1 + Real.sqrt 2)) = Real.sqrt 2 + 1 := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := hs2.ne'
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hs2_ne]
        nlinarith [hsq2]
      have hc2 : 1 / Real.sqrt 2 * (1 + 1 / (1 + Real.sqrt 2)) = 1 := by
        have hs2_ne : Real.sqrt 2 ≠ 0 := hs2.ne'
        have h1s_ne : 1 + Real.sqrt 2 ≠ 0 := ht_pos.ne'
        rw [one_div, inv_mul_eq_iff_eq_mul₀ hs2_ne, mul_one]
        field_simp [h1s_ne]
        nlinarith [hsq2]
      calc
        1 / Real.sqrt 2 * ‖y - yPrev‖ ^ 2
          ≤ 1 / Real.sqrt 2 * ((1 + (1 + Real.sqrt 2)) * ‖y - x‖ ^ 2 +
              (1 + 1 / (1 + Real.sqrt 2)) * ‖x - yPrev‖ ^ 2) := hmul
        _ = (1 / Real.sqrt 2 * (1 + (1 + Real.sqrt 2))) * ‖y - x‖ ^ 2 +
              (1 / Real.sqrt 2 * (1 + 1 / (1 + Real.sqrt 2))) * ‖x - yPrev‖ ^ 2 := by ring
        _ = (Real.sqrt 2 + 1) * ‖y - x‖ ^ 2 + ‖x - yPrev‖ ^ 2 := by rw [hc1, hc2, one_mul]
    have hηL : 0 ≤ η * L := mul_nonneg hη.le hL
    have h3 : 2 * η * ⟪F y - F yPrev, y - xNext⟫_ℝ ≤
        η * L * (2 * (‖y - yPrev‖ * ‖xNext - y‖)) := by nlinarith
    have h4 : η * L * (2 * (‖y - yPrev‖ * ‖xNext - y‖)) ≤
        η * L * ((Real.sqrt 2 + 1) * ‖y - x‖ ^ 2 + ‖x - yPrev‖ ^ 2 +
          Real.sqrt 2 * ‖xNext - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hηL
    linarith
  have hsum_Fy : 2 * η * ⟪F y - F yPrev, y - x⟫_ℝ ≤
      (1 + η * L * (Real.sqrt 2 + 1)) * ‖y - x‖ ^ 2 + η * L * ‖x - yPrev‖ ^ 2 -
        (1 - Real.sqrt 2 * L * η) * ‖xNext - y‖ ^ 2 - ‖xNext - x‖ ^ 2 := by
    have hadd : ⟪F y - F yPrev, y - x⟫_ℝ =
        ⟪F y - F yPrev, xNext - x⟫_ℝ + ⟪F y - F yPrev, y - xNext⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hmul_add : 2 * η * ⟪F y - F yPrev, y - x⟫_ℝ =
        2 * η * ⟪F y - F yPrev, xNext - x⟫_ℝ + 2 * η * ⟪F y - F yPrev, y - xNext⟫_ℝ := by
      rw [hadd]; ring
    have hcoeff1 : (1 + η * L * (Real.sqrt 2 + 1)) * ‖y - x‖ ^ 2 =
        ‖y - x‖ ^ 2 + η * L * (Real.sqrt 2 + 1) * ‖y - x‖ ^ 2 := by ring
    have hcoeff2 : (1 - Real.sqrt 2 * L * η) * ‖xNext - y‖ ^ 2 =
        ‖xNext - y‖ ^ 2 - Real.sqrt 2 * η * L * ‖xNext - y‖ ^ 2 := by ring
    linarith
  have hstar_y : 0 ≤ ⟪F y - F xStar, y - xStar⟫_ℝ := hF_star y
  have hinner_dx :
      2 * ⟪xNext - x, xNext - xStar⟫_ℝ = -(2 * η * ⟪F y + ξNext, xNext - xStar⟫_ℝ) := by
    rw [hdx, inner_neg_left, real_inner_smul_left]; ring
  have hneg_xy : ⟪F y - F xStar, xNext - y⟫_ℝ = -⟪F y - F xStar, y - xNext⟫_ℝ := by
    rw [show xNext - y = -(y - xNext) by abel, inner_neg_right]
  have hnorm_dy : ‖y - x‖ ^ 2 = ‖x - xPrev‖ ^ 2 := by rw [hdy]
  have hstar_scaled : 0 ≤ 2 * η * ⟪F y - F xStar, y - xStar⟫_ℝ :=
    mul_nonneg (by positivity) hstar_y
  have h1_scaled : 2 * η * ⟪F y - F xStar, xNext - y⟫_ℝ + 2 * η * ⟪F y - F xStar, y - xStar⟫_ℝ ≤
      2 * η * ⟪F y + ξNext, xNext - xStar⟫_ℝ := by
    have hm := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * η by positivity)
    linarith
  have hsplit_scaled : 2 * η * ⟪F y - F xStar, y - xNext⟫_ℝ =
      2 * η * ⟪F yPrev - F xStar, x - xPrev⟫_ℝ - 2 * η * ⟪F y - F xStar, xNext - x⟫_ℝ +
        2 * η * ⟪F y - F yPrev, y - x⟫_ℝ := by
    rw [hsplit_Fy]; ring
  have hneg_scaled : 2 * η * ⟪F y - F xStar, xNext - y⟫_ℝ =
      -(2 * η * ⟪F y - F xStar, y - xNext⟫_ℝ) := by
    rw [hneg_xy]; ring
  have halg : (1 - (1 + Real.sqrt 2) * L * η) * (‖y - x‖ ^ 2 + ‖x - yPrev‖ ^ 2) +
      (1 + η * L * (Real.sqrt 2 + 1)) * ‖y - x‖ ^ 2 + η * L * ‖x - yPrev‖ ^ 2 =
      2 * ‖y - x‖ ^ 2 + (1 - Real.sqrt 2 * L * η) * ‖x - yPrev‖ ^ 2 := by ring
  simp only [rfbsPotential_def]
  linarith

/-- **Lemma 6.1 (Part 2)** (`\label{le:RFBS4NI_key_est1}`, second line of
`\label{eq:RFBS4NI_est1}`):
lower bound on the RFBS potential function `\label{eq:RFBS4NI_potential_func}`:
$$\mathcal{V}_k \ge (1 - L\eta) \|x_k - x^\star\|^2
  + (1 - (1 + \sqrt{2}) L\eta) \|x_k - y_{k-1}\|^2
  + 2 (1 - L\eta) \|x_k - x_{k-1}\|^2.$$ -/
theorem rfbsNI_key_est1_lower {F : H → H} {L η : ℝ}
    (hF_lip : IsLipschitzOp L F) (hL : 0 ≤ L) (hη : 0 ≤ η)
    (xStar xPrev yPrev x : H) :
    (1 - L * η) * ‖x - xStar‖ ^ 2 + (1 - (1 + Real.sqrt 2) * L * η) * ‖x - yPrev‖ ^ 2 +
        2 * (1 - L * η) * ‖x - xPrev‖ ^ 2 ≤
      rfbsPotential F L η xStar xPrev yPrev x := by
  have hcs : -2 * η * ⟪F yPrev - F xStar, x - xPrev⟫_ℝ ≤
      2 * η * L * ‖yPrev - xStar‖ * ‖x - xPrev‖ := by
    have h1 : -⟪F yPrev - F xStar, x - xPrev⟫_ℝ ≤ ‖F yPrev - F xStar‖ * ‖x - xPrev‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h2 := hF_lip yPrev xStar
    have h3 : ‖F yPrev - F xStar‖ * ‖x - xPrev‖ ≤ L * ‖yPrev - xStar‖ * ‖x - xPrev‖ :=
      mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    nlinarith
  have hy1 : 2 * (‖yPrev - xStar‖ * ‖x - xPrev‖) ≤
      1 / 2 * ‖yPrev - xStar‖ ^ 2 + 2 * ‖x - xPrev‖ ^ 2 := by
    have hsq : 0 ≤ (‖yPrev - xStar‖ / 2 - ‖x - xPrev‖) ^ 2 := sq_nonneg _
    nlinarith
  have hy2 : ‖yPrev - xStar‖ ^ 2 ≤ 2 * ‖x - xStar‖ ^ 2 + 2 * ‖x - yPrev‖ ^ 2 := by
    have h := norm_add_sq_le_young zero_lt_one (x - xStar) (yPrev - x)
    have hrew : (x - xStar) + (yPrev - x) = yPrev - xStar := by abel
    rw [hrew, norm_sub_rev yPrev x] at h
    norm_num at h
    linarith
  have hηL : 0 ≤ L * η := mul_nonneg hL hη
  have hcomb : -2 * η * ⟪F yPrev - F xStar, x - xPrev⟫_ℝ ≤
      L * η * ‖x - xStar‖ ^ 2 + L * η * ‖x - yPrev‖ ^ 2 + 2 * L * η * ‖x - xPrev‖ ^ 2 := by
    have h1 : L * η * (2 * (‖yPrev - xStar‖ * ‖x - xPrev‖)) ≤
        L * η * (1 / 2 * (2 * ‖x - xStar‖ ^ 2 + 2 * ‖x - yPrev‖ ^ 2) + 2 * ‖x - xPrev‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hηL
    linarith
  simp only [rfbsPotential_def]
  linarith

/-- **Lemma 6.2 (Part 1)** (`\label{le:RFBS4NI_key_est2}`, eq. `\label{eq:RFBS4NI_est2}`):
if $x_k = x_{k-1} - \eta (F(y_{k-1}) + \xi_k)$ and $y_k = 2 x_k - x_{k-1}$ (so
$x_k - y_k = \eta (F(y_{k-1}) + \xi_k)$) and $F$ is $L$-Lipschitz continuous ($L > 0$, $\eta > 0$),
then
$$\|F(x_k) + \xi_k\|^2 \le \frac{5 L^2 \eta^2 + 3}{3 \eta^2} \|x_k - y_k\|^2
  + \frac{5 L^2 \eta^2 + 3}{5 \eta^2} \|x_k - y_{k-1}\|^2.$$ -/
theorem rfbsNI_key_est2_residual {F : H → H} {L η : ℝ}
    (hF_lip : IsLipschitzOp L F) (hL : 0 < L) (hη : 0 < η)
    {xPrev yPrev x y ξ : H}
    (hx_prev : x = xPrev - η • (F yPrev + ξ)) (hy : y = (2 : ℝ) • x - xPrev) :
    ‖F x + ξ‖ ^ 2 ≤
      (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) * ‖x - y‖ ^ 2 +
        (5 * L ^ 2 * η ^ 2 + 3) / (5 * η ^ 2) * ‖x - yPrev‖ ^ 2 := by
  have hxy : ‖F yPrev + ξ‖ ^ 2 = ‖x - y‖ ^ 2 / η ^ 2 := by
    have hd : x - y = η • (F yPrev + ξ) := by
      have h1 : x - y = xPrev - x := by rw [hy, two_smul]; abel
      rw [h1, hx_prev]; abel
    rw [hd, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hη.ne']
  have ht_pos : 0 < 5 * L ^ 2 * η ^ 2 / 3 := by positivity
  have hy1 := norm_add_sq_le_young ht_pos (F yPrev + ξ) (F x - F yPrev)
  have hrew : (F yPrev + ξ) + (F x - F yPrev) = F x + ξ := by abel
  rw [hrew, hxy] at hy1
  have hlip := hF_lip.norm_sub_sq_le x yPrev
  have hmul := mul_le_mul_of_nonneg_left hlip
    (show 0 ≤ 1 + 1 / (5 * L ^ 2 * η ^ 2 / 3) by positivity)
  have halg1 : (1 + 5 * L ^ 2 * η ^ 2 / 3) * (‖x - y‖ ^ 2 / η ^ 2) =
      (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) * ‖x - y‖ ^ 2 := by field_simp [hη.ne']; ring
  have halg2 : (1 + 1 / (5 * L ^ 2 * η ^ 2 / 3)) * (L ^ 2 * ‖x - yPrev‖ ^ 2) =
      (5 * L ^ 2 * η ^ 2 + 3) / (5 * η ^ 2) * ‖x - yPrev‖ ^ 2 := by
    field_simp [hL.ne', hη.ne']
  linarith

/-- **Lemma 6.2 (Part 2)** (`\label{le:RFBS4NI_key_est2}`, eq. `\label{eq:RFBS4NI_est3}`):
if $\Phi = F + T$ is monotone, $F$ is $L$-Lipschitz continuous, $\sqrt{2} L \eta < 1$, and
consecutive RFBS steps hold at $x_k, x_{k+1}$, then with
$\kappa = 2 L^2 \eta^2 / (1 - 2 L^2 \eta^2)$:
$$\|F(x_{k+1}) + \xi_{k+1}\|^2 + \kappa \|F(x_{k+1}) - F(y_k)\|^2 \le
  \|F(x_k) + \xi_k\|^2 + \kappa \|F(x_k) - F(y_{k-1})\|^2
  - \frac{1 - 4 L^2 \eta^2}{1 - 2 L^2 \eta^2} \|F(y_k) - F(x_k) + \xi_{k+1} - \xi_k\|^2.$$ -/
theorem rfbsNI_key_est2_monotone {F : H → H} {T : H → Set H} {L η : ℝ}
    (hΦ_mono : MonotoneOperator.IsSetMonotone (compositeOp F T))
    (hF_lip : IsLipschitzOp L F) (hη : 0 < η) (h2L : 2 * L ^ 2 * η ^ 2 < 1)
    {xPrev yPrev x y xNext ξ ξNext : H}
    (hξ : ξ ∈ T x) (hx_prev : x = xPrev - η • (F yPrev + ξ))
    (hstep : IsRFBS2Step F T η xPrev x y xNext ξNext) :
    let κ := 2 * L ^ 2 * η ^ 2 / (1 - 2 * L ^ 2 * η ^ 2)
    ‖F xNext + ξNext‖ ^ 2 + κ * ‖F xNext - F y‖ ^ 2 ≤
      ‖F x + ξ‖ ^ 2 + κ * ‖F x - F yPrev‖ ^ 2
      - (1 - 4 * L ^ 2 * η ^ 2) / (1 - 2 * L ^ 2 * η ^ 2) *
          ‖F y - F x + ξNext - ξ‖ ^ 2 := by
  intro κ
  obtain ⟨hξNext, hy, hxNext⟩ := hstep
  set w := F x + ξ
  set wNext := F xNext + ξNext
  set wHat := F yPrev + ξ
  set wHatNext := F y + ξNext
  have hw_mem : w ∈ compositeOp F T x := mem_compositeOp_iff.mpr ⟨ξ, hξ, rfl⟩
  have hwNext_mem : wNext ∈ compositeOp F T xNext := mem_compositeOp_iff.mpr ⟨ξNext, hξNext, rfl⟩
  have hm := hΦ_mono hwNext_mem hw_mem
  have hdx : xNext - x = -(η • wHatNext) := by rw [hxNext]; simp only [wHatNext]; abel
  rw [hdx, inner_neg_left, real_inner_smul_left] at hm
  have hdiv : 0 ≤ ⟪wHatNext, w - wNext⟫_ℝ := by
    have h1 : 0 ≤ η * (-(⟪wHatNext, wNext - w⟫_ℝ)) := by linarith
    have h2 := nonneg_of_mul_nonneg_right h1 hη
    rw [← inner_neg_right, neg_sub] at h2; exact h2
  have hpol : ‖wNext‖ ^ 2 ≤ ‖w‖ ^ 2 + ‖wNext - wHatNext‖ ^ 2 - ‖wHatNext - w‖ ^ 2 := by
    have h1 := norm_sub_sq_real wNext wHatNext
    have h2 := norm_sub_sq_real wHatNext w
    rw [inner_sub_right, real_inner_comm wNext wHatNext] at hdiv
    linarith
  have hxny : xNext - y = -(η • (wHatNext - wHat)) := by
    have h1 : x - y = η • wHat := by
      have ha : x - y = xPrev - x := by rw [hy, two_smul]; abel
      rw [ha, hx_prev]; simp only [wHat]; abel
    have h2 : xNext - y = (xNext - x) + (x - y) := by abel
    rw [h2, hdx, h1, smul_sub]; abel
  have hlip_bd : ‖wNext - wHatNext‖ ^ 2 ≤
      2 * L ^ 2 * η ^ 2 * ‖wHatNext - w‖ ^ 2 + 2 * L ^ 2 * η ^ 2 * ‖w - wHat‖ ^ 2 := by
    have hdiff_w : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
    have hl := hF_lip.norm_sub_sq_le xNext y
    rw [← hdiff_w, hxny, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hl
    have htri := norm_add_sq_le_young zero_lt_one (wHatNext - w) (w - wHat)
    have hrew : (wHatNext - w) + (w - wHat) = wHatNext - wHat := by abel
    rw [hrew] at htri; norm_num at htri
    have hmul := mul_le_mul_of_nonneg_left htri (show 0 ≤ L ^ 2 * η ^ 2 by positivity)
    linarith
  have h1m2 : 0 < 1 - 2 * L ^ 2 * η ^ 2 := by linarith
  set ω := 1 / (1 - 2 * L ^ 2 * η ^ 2)
  have hω_pos : 0 < ω := by positivity
  have hlip_ω := mul_le_mul_of_nonneg_left hlip_bd hω_pos.le
  have hωm1 : ω - 1 = κ := by simp only [ω, κ]; rw [div_sub_one h1m2.ne']; congr 1; ring
  have h2ω : ω * (2 * L ^ 2 * η ^ 2) = κ := by simp only [ω, κ]; ring
  have h1m2ω : 1 - 2 * ω * L ^ 2 * η ^ 2 = (1 - 4 * L ^ 2 * η ^ 2) / (1 - 2 * L ^ 2 * η ^ 2) := by
    simp only [ω]
    rw [eq_div_iff h1m2.ne']
    have hmul : 1 / (1 - 2 * L ^ 2 * η ^ 2) * (1 - 2 * L ^ 2 * η ^ 2) = 1 :=
      div_mul_cancel₀ _ h1m2.ne'
    calc
      (1 - 2 * (1 / (1 - 2 * L ^ 2 * η ^ 2)) * L ^ 2 * η ^ 2) * (1 - 2 * L ^ 2 * η ^ 2)
        = (1 - 2 * L ^ 2 * η ^ 2) -
            2 * L ^ 2 * η ^ 2 * (1 / (1 - 2 * L ^ 2 * η ^ 2) * (1 - 2 * L ^ 2 * η ^ 2)) := by ring
      _ = (1 - 2 * L ^ 2 * η ^ 2) - 2 * L ^ 2 * η ^ 2 * 1 := by rw [hmul]
      _ = 1 - 4 * L ^ 2 * η ^ 2 := by ring
  have hdw1 : wNext - wHatNext = F xNext - F y := by simp only [wNext, wHatNext]; abel
  have hdw2 : w - wHat = F x - F yPrev := by simp only [w, wHat]; abel
  have hdw3 : wHatNext - w = F y - F x + ξNext - ξ := by simp only [wHatNext, w]; abel
  rw [hdw1, hdw3] at hpol
  rw [hdw1, hdw2, hdw3] at hlip_ω
  have hcomb : ‖wNext‖ ^ 2 + (ω - 1) * ‖F xNext - F y‖ ^ 2 ≤
      ‖w‖ ^ 2 + (ω * (2 * L ^ 2 * η ^ 2)) * ‖F x - F yPrev‖ ^ 2 -
        (1 - 2 * ω * L ^ 2 * η ^ 2) * ‖F y - F x + ξNext - ξ‖ ^ 2 := by nlinarith
  rw [hωm1, h2ω, h1m2ω] at hcomb
  exact hcomb

/-- **Theorem 6.1** (`\label{th:RFBS_convergence}`, repaired):
for an RFBS sequence $(x^k, y^k, \xi^k)$ with $0 < \eta < (\sqrt{2} - 1) / L$, $T$ monotone,
$F$ $L$-Lipschitz and star-monotone at $x^\star \in \mathrm{zer}(F + T)$, summing over all
well-formed resolvent iterates $l \in \{1, \dots, k\}$ (with $\kappa = 2 L^2 \eta^2 /
(1 - 2 L^2 \eta^2)$ and $C_0 = (5 L^2 \eta^2 + 3) / (3 \eta^2 (1 - (1 + \sqrt{2}) L \eta))$):
- **Best-iterate rate**:
  $\frac{1}{k} \sum_{l=1}^k (\|F(x^l) + \xi^l\|^2 + \kappa \|F(x^l) - F(y^{l-1})\|^2) \le
  C_0 \mathcal{V}_1 / k$ for all $k \ge 1$;
- **Last-iterate rate**: if additionally $F + T$ is monotone,
  then $\|F(x^k) + \xi^k\|^2 + \kappa \|F(x^k) - F(y^{k-1})\|^2 \le C_0 \mathcal{V}_1 / k$
  for all $k \ge 1$.
(Here $\mathcal{V}_1 =
\mathrm{rfbsPotential}\ F\ L\ \eta\ x^\star\ (x\ 0)\ (y\ 0)\ (x\ 1) \ge 0$.) -/
theorem rfbsNI_convergence {F : H → H} {T : H → Set H} {L η : ℝ} {xStar : H}
    (hT : MonotoneOperator.IsSetMonotone T) (hF_lip : IsLipschitzOp L F)
    (hF_star : IsFunStarMonotoneAt F xStar)
    (hxStar : xStar ∈ MonotoneOperator.zeroSet (compositeOp F T))
    (hL : 0 < L) (hη : 0 < η) (hLη : L * η < Real.sqrt 2 - 1)
    {x y ξ : ℕ → H}
    (hstep : ∀ k, IsRFBS2Step F T η (x k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2)))
    (hstep0 : IsRFBS2Step F T η (x 0) (x 0) (y 0) (x 1) (ξ 1)) :
    let κ := 2 * L ^ 2 * η ^ 2 / (1 - 2 * L ^ 2 * η ^ 2)
    let C₀ := (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2 * (1 - (1 + Real.sqrt 2) * L * η))
    let V₁ := rfbsPotential F L η xStar (x 0) (y 0) (x 1)
    0 < κ ∧ 0 < C₀ ∧ 0 ≤ V₁ ∧
    (∀ k : ℕ, 1 ≤ k →
      (∑ l ∈ Finset.Icc 1 k, (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2)) /
          (k : ℝ) ≤ C₀ * V₁ / (k : ℝ)) ∧
    (MonotoneOperator.IsSetMonotone (compositeOp F T) →
      ∀ k : ℕ, 1 ≤ k →
        ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (y (k - 1))‖ ^ 2 ≤ C₀ * V₁ / (k : ℝ)) := by
  intro κ C₀ V₁
  have hs2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1m1s2 : 0 < 1 - (1 + Real.sqrt 2) * L * η := by
    have hprod : (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) = 1 := by nlinarith [hsq2]
    have hmul : (1 + Real.sqrt 2) * (L * η) < (1 + Real.sqrt 2) * (Real.sqrt 2 - 1) :=
      mul_lt_mul_of_pos_left hLη (by positivity)
    nlinarith
  have hLη_half : L * η < 1 / 2 := by
    have hs2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hLη_nn : 0 ≤ L * η := mul_nonneg hL.le hη.le
  have h1m2L : 0 < 1 - 2 * L ^ 2 * η ^ 2 := by nlinarith
  have h1m4L : 0 < 1 - 4 * L ^ 2 * η ^ 2 := by nlinarith
  have hκ_pos : 0 < κ := by positivity
  have hC₀_pos : 0 < C₀ := by positivity
  have hκ_lt : κ < 2 / 3 := by
    simp only [κ]
    rw [div_lt_div_iff₀ h1m2L (by norm_num)]
    nlinarith
  let V : ℕ → ℝ := fun k ↦ rfbsPotential F L η xStar (x k) (y k) (x (k + 1))
  have hV_nn : ∀ k, 0 ≤ V k := by
    intro k
    have hlb := rfbsNI_key_est1_lower hF_lip hL.le hη.le xStar (x k) (y k) (x (k + 1))
    have h1 : 0 ≤ (1 - L * η) * ‖x (k + 1) - xStar‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 0 ≤ (1 - (1 + Real.sqrt 2) * L * η) * ‖x (k + 1) - y k‖ ^ 2 :=
      mul_nonneg h1m1s2.le (sq_nonneg _)
    have h3 : 0 ≤ 2 * (1 - L * η) * ‖x (k + 1) - x k‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    simp only [V]; linarith
  have hV₁_nn : 0 ≤ V₁ := hV_nn 0
  have hprev_eq : ∀ k, ξ (k + 1) ∈ T (x (k + 1)) ∧
      x (k + 1) = x k - η • (F (y k) + ξ (k + 1)) := by
    intro k; cases k with
    | zero => exact ⟨hstep0.1, hstep0.2.2⟩
    | succ m => exact ⟨(hstep m).1, (hstep m).2.2⟩
  have hV_step : ∀ k,
      V (k + 1) ≤ V k -
        (1 - (1 + Real.sqrt 2) * L * η) * (‖y (k + 1) - x (k + 1)‖ ^ 2 +
          ‖x (k + 1) - y k‖ ^ 2) := by
    intro k
    have hd := rfbsNI_key_est1_descent hT hF_lip hF_star hxStar hL.le hη
      (hprev_eq k).1 (hprev_eq k).2 (hstep k)
    simp only [V]; linarith
  have hpoint_res : ∀ k,
      ‖F (x (k + 1)) + ξ (k + 1)‖ ^ 2 + κ * ‖F (x (k + 1)) - F (y k)‖ ^ 2 ≤
        (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) *
          (‖y (k + 1) - x (k + 1)‖ ^ 2 + ‖x (k + 1) - y k‖ ^ 2) := by
    intro k
    have hr := rfbsNI_key_est2_residual hF_lip hL hη (hprev_eq k).2 (hstep k).2.1
    rw [norm_sub_rev (x (k + 1)) (y (k + 1))] at hr
    have hlip := hF_lip.norm_sub_sq_le (x (k + 1)) (y k)
    have hκ_lip : κ * ‖F (x (k + 1)) - F (y k)‖ ^ 2 ≤ 2 / 3 * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by
      calc
        κ * ‖F (x (k + 1)) - F (y k)‖ ^ 2
          ≤ κ * (L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) := mul_le_mul_of_nonneg_left hlip hκ_pos.le
        _ ≤ 2 / 3 * (L ^ 2 * ‖x (k + 1) - y k‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hκ_lt.le (by positivity)
        _ = 2 / 3 * L ^ 2 * ‖x (k + 1) - y k‖ ^ 2 := by ring
    have hcoeff_le : (5 * L ^ 2 * η ^ 2 + 3) / (5 * η ^ 2) + 2 / 3 * L ^ 2 ≤
        (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) := by
      have hrew : (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) -
          ((5 * L ^ 2 * η ^ 2 + 3) / (5 * η ^ 2) + 2 / 3 * L ^ 2) = 2 / (5 * η ^ 2) := by
        field_simp [hη.ne']; ring
      have hpos : 0 ≤ 2 / (5 * η ^ 2) := by positivity
      linarith
    have hmul_c := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg ‖x (k + 1) - y k‖)
    linarith
  have hsum_bd : ∀ k : ℕ,
      ∑ l ∈ Finset.Icc 1 k, (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2) ≤
        C₀ * V₁ := by
    intro k
    rw [sum_Icc_one_eq_sum_range
      (fun l ↦ ‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2) k]
    simp only [Nat.add_sub_cancel]
    have htel := sum_le_sub_of_step_le hV_step k
    rw [← Finset.mul_sum] at htel
    have hpair_le : ∑ m ∈ Finset.range k, (‖y (m + 1) - x (m + 1)‖ ^ 2 + ‖x (m + 1) - y m‖ ^ 2) ≤
        V₁ / (1 - (1 + Real.sqrt 2) * L * η) := by
      have h1 : (1 - (1 + Real.sqrt 2) * L * η) *
          ∑ m ∈ Finset.range k, (‖y (m + 1) - x (m + 1)‖ ^ 2 + ‖x (m + 1) - y m‖ ^ 2) ≤ V₁ := by
        linarith [hV_nn k]
      exact (le_div_iff₀' h1m1s2).mpr h1
    calc
      ∑ m ∈ Finset.range k,
          (‖F (x (m + 1)) + ξ (m + 1)‖ ^ 2 + κ * ‖F (x (m + 1)) - F (y m)‖ ^ 2)
        ≤ ∑ m ∈ Finset.range k,
            (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) *
              (‖y (m + 1) - x (m + 1)‖ ^ 2 + ‖x (m + 1) - y m‖ ^ 2) :=
          Finset.sum_le_sum fun m _ ↦ hpoint_res m
      _ = (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) *
            ∑ m ∈ Finset.range k, (‖y (m + 1) - x (m + 1)‖ ^ 2 + ‖x (m + 1) - y m‖ ^ 2) := by
          rw [← Finset.mul_sum]
      _ ≤ (5 * L ^ 2 * η ^ 2 + 3) / (3 * η ^ 2) * (V₁ / (1 - (1 + Real.sqrt 2) * L * η)) :=
          mul_le_mul_of_nonneg_left hpair_le (by positivity)
      _ = C₀ * V₁ := by simp only [C₀]; field_simp [hη.ne', h1m1s2.ne']
  have hbest : ∀ k : ℕ, 1 ≤ k →
      (∑ l ∈ Finset.Icc 1 k, (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2)) / (k : ℝ) ≤
        C₀ * V₁ / (k : ℝ) := by
    intro k hk
    have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (hsum_bd k) hkpos.le
  have hlast : MonotoneOperator.IsSetMonotone (compositeOp F T) →
      ∀ k : ℕ, 1 ≤ k →
        ‖F (x k) + ξ k‖ ^ 2 + κ * ‖F (x k) - F (y (k - 1))‖ ^ 2 ≤ C₀ * V₁ / (k : ℝ) := by
    intro hΦ_mono k hk
    let Ψ : ℕ → ℝ := fun m ↦
      ‖F (x (m + 1)) + ξ (m + 1)‖ ^ 2 + κ * ‖F (x (m + 1)) - F (y m)‖ ^ 2
    have hΨ_anti : Antitone Ψ := antitone_nat_of_succ_le fun m ↦ by
      have hm := rfbsNI_key_est2_monotone hΦ_mono hF_lip hη (by linarith)
        (hprev_eq m).1 (hprev_eq m).2 (hstep m)
      have hnn : 0 ≤ (1 - 4 * L ^ 2 * η ^ 2) / (1 - 2 * L ^ 2 * η ^ 2) *
          ‖F (y (m + 1)) - F (x (m + 1)) + ξ (m + 2) - ξ (m + 1)‖ ^ 2 :=
        mul_nonneg (div_nonneg h1m4L.le h1m2L.le) (sq_nonneg _)
      simp only [Ψ]; linarith
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hmpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    have hcard : ((Finset.Icc 1 (m + 1)).card : ℝ) = ((m + 1 : ℕ) : ℝ) := by
      simp [Nat.card_Icc]
    have hle_sum : ((m + 1 : ℕ) : ℝ) * Ψ m ≤
        ∑ l ∈ Finset.Icc 1 (m + 1), (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2) := by
      calc
        ((m + 1 : ℕ) : ℝ) * Ψ m = ∑ _l ∈ Finset.Icc 1 (m + 1), Ψ m := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
        _ ≤ ∑ l ∈ Finset.Icc 1 (m + 1),
              (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2) := by
            refine Finset.sum_le_sum fun l hl ↦ ?_
            obtain ⟨hl1, hl2⟩ := Finset.mem_Icc.mp hl
            obtain ⟨j, rfl⟩ : ∃ j, l = j + 1 := ⟨l - 1, by omega⟩
            simpa [Ψ] using hΨ_anti (show j ≤ m by omega)
    have h1 : Ψ m ≤ (∑ l ∈ Finset.Icc 1 (m + 1),
        (‖F (x l) + ξ l‖ ^ 2 + κ * ‖F (x l) - F (y (l - 1))‖ ^ 2)) / ((m + 1 : ℕ) : ℝ) :=
      (le_div_iff₀ hmpos).mpr (by linarith)
    simpa [Ψ] using h1.trans (hbest (m + 1) (Nat.succ_pos m))
  exact ⟨hκ_pos, hC₀_pos, hV₁_nn, hbest, hlast⟩

end RFBS

section Witnesses

/-- Unconditional non-degenerate joint-hypothesis witness on `ℝ` for `ReflectedSplitting.lean`,
jointly inhabiting all hypotheses of `rfbsNI_key_est1_descent`, `rfbsNI_key_est1_lower`,
`rfbsNI_key_est2_residual`, `rfbsNI_key_est2_monotone`, and `rfbsNI_convergence` with `F = id`,
`T = MonotoneOperator.ofFun id`, `L = 1`, `η = 1 / 4`, `xStar = 0`, and non-stationary initial
iterate `x 0 = 1`. -/
theorem rfbsNI_nonempty_witness :
    let F : ℝ → ℝ := id
    let T : ℝ → Set ℝ := MonotoneOperator.ofFun id
    let L : ℝ := 1
    let η : ℝ := 1 / 4
    let xStar : ℝ := 0
    let state : ℕ → ℝ × ℝ :=
      Nat.rec (1, 1) (fun _ p ↦ (p.2, (p.2 - η * (2 * p.2 - p.1)) / (1 + η)))
    let xPrev : ℕ → ℝ := fun k ↦ (state k).1
    let x : ℕ → ℝ := fun k ↦ (state k).2
    let y : ℕ → ℝ := fun k ↦ 2 * x k - xPrev k
    let ξ : ℕ → ℝ := x
    x 0 = 1 ∧ xPrev 0 = 1 ∧ x 0 ≠ 0 ∧ F (x 0) ≠ 0 ∧ x 1 ≠ x 0 ∧
    MonotoneOperator.IsSetMonotone T ∧
    MonotoneOperator.IsSetMonotone (compositeOp F T) ∧
    IsLipschitzOp L F ∧
    IsFunStarMonotoneAt F xStar ∧
    xStar ∈ MonotoneOperator.zeroSet (compositeOp F T) ∧
    0 ≤ L ∧ 0 < L ∧ 0 < η ∧ 0 ≤ η ∧
    L * η < Real.sqrt 2 - 1 ∧
    2 * L ^ 2 * η ^ 2 < 1 ∧
    (∀ k, ξ (k + 1) ∈ T (x (k + 1))) ∧
    (∀ k, x (k + 1) = x k - η • (F (y k) + ξ (k + 1))) ∧
    (∀ k, y (k + 1) = (2 : ℝ) • x (k + 1) - x k) ∧
    (∀ k, IsRFBS2Step F T η (x k) (x (k + 1)) (y (k + 1)) (x (k + 2)) (ξ (k + 2))) ∧
    IsRFBS2Step F T η (x 0) (x 0) (y 0) (x 1) (ξ 1) := by
  intro F T L η xStar state xPrev x y ξ
  have hΦ : MonotoneOperator.IsSetMonotone (compositeOp F T) := by
    intro x₁ x₂ u₁ u₂ hu₁ hu₂
    rw [mem_compositeOp_iff] at hu₁ hu₂
    rcases hu₁ with ⟨ξ₁, hξ₁, rfl⟩
    rcases hu₂ with ⟨ξ₂, hξ₂, rfl⟩
    have e1 : ξ₁ = x₁ := MonotoneOperator.mem_ofFun_iff.mp hξ₁
    have e2 : ξ₂ = x₂ := MonotoneOperator.mem_ofFun_iff.mp hξ₂
    rw [e1, e2]
    simp only [F, id_eq, RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (x₁ - x₂)]
  have hLη : L * η < Real.sqrt 2 - 1 := by
    have hs2 : (5 / 4 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num [L, η]; linarith
  have hxPrev_succ : ∀ k, xPrev (k + 1) = x k := fun _ ↦ rfl
  have hx_succ : ∀ k, x (k + 1) = (x k - η * y k) / (1 + η) := fun _ ↦ rfl
  have hy_eq : ∀ k, y (k + 1) = (2 : ℝ) • x (k + 1) - x k := fun k ↦ by
    simp only [y, hxPrev_succ, smul_eq_mul]
  have hx_step : ∀ k, x (k + 1) = x k - η • (F (y k) + ξ (k + 1)) := fun k ↦ by
    rw [hx_succ]
    simp only [F, id_eq, ξ, smul_eq_mul, η]
    field_simp; ring
  refine ⟨rfl, rfl, by norm_num [x, state], by norm_num [F, x, state],
    by norm_num [x, state, η], MonotoneOperator.isMaximalMonotone_ofFun_id.isSetMonotone,
    hΦ, fun u v ↦ by simp [F, L], fun u ↦ by simp [F, xStar, sq_nonneg u],
    mem_zeroSet_compositeOp_iff.mpr (by simp [F, T, xStar]),
    by norm_num [L], by norm_num [L], by norm_num [η], by norm_num [η],
    hLη, by norm_num [L, η], fun _ ↦ rfl, hx_step, hy_eq,
    fun k ↦ ⟨rfl, hy_eq k, hx_step (k + 1)⟩,
    ⟨rfl, by change y 0 = (2 : ℝ) • x 0 - x 0; norm_num [y, x, xPrev, state], hx_step 0⟩⟩

end Witnesses

end Papers.arxiv_2303_17192

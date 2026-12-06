module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Geanina Zaharia, Diana-Rodica Munteanu, "A Method for Solving quadratic Equations in Real
Quaternion Algebra by using Scilab software", arXiv:2304.08930v2,
https://arxiv.org/abs/2304.08930. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Algebra.Quaternion.QuadraticEquation
public import Papers.arxiv_2304_08930.QuadraticFormulas

/-!
# Numerical Examples for Quaternionic Quadratic Equations (arXiv:2304.08930v2, Section 5)

Formalizes Section 5 numerical examples from Zaharia and Munteanu (`arXiv:2304.08930v2`,
`main.tex`, lines 649–929) on `x ^ 2 + b * x + c = 0` in
negative-parameter real division quaternion algebras `ℍ[ℝ,α,β]`: Newton–Raphson iteration for
Example 5.4a linked to `polyNewtonIter`, coordinate-system equivalence for Example 5.5a, exact
invariants and complete certified root enclosures for all 9 instances (5.4a–5.8b), and source
discrepancy witnesses.

## Main declarations

* Newton–Raphson (Ex. 5.4a): `Papers.arxiv_2304_08930.ex54aPoly`,
  `Papers.arxiv_2304_08930.ex54aPoly_def`, `Papers.arxiv_2304_08930.ex54aPoly_eq`,
  `Papers.arxiv_2304_08930.ex54aNewtonQ`, `Papers.arxiv_2304_08930.ex54aNewtonQ_zero`,
  `Papers.arxiv_2304_08930.ex54aNewtonQ_succ`, `Papers.arxiv_2304_08930.ex54aNewtonIter`,
  `Papers.arxiv_2304_08930.ex54aNewtonIter_zero`,
  `Papers.arxiv_2304_08930.ex54aNewtonIter_succ`,
  `Papers.arxiv_2304_08930.ex54aNewtonIter_eq_polyNewtonIter`,
  `Papers.arxiv_2304_08930.ex54aNewtonIter_eq_cast`,
  `Papers.arxiv_2304_08930.ex5_4a_newton_iterates`,
  `Papers.arxiv_2304_08930.ex5_4a_newton_z4_approx`
* Examples 5.4a–5.8b & discrepancy witnesses:
  `Papers.arxiv_2304_08930.ex5_4a_params`–`ex5_8b_params`,
  `Papers.arxiv_2304_08930.ex5_4a_roots`–`ex5_8b_roots`,
  `Papers.arxiv_2304_08930.ex5_5a_system_iff`,
  `Papers.arxiv_2304_08930.erratum_ex_5_6_c_unit_typo`,
  `Papers.arxiv_2304_08930.erratum_ex_5_7b_printed_params`,
  `Papers.arxiv_2304_08930.erratum_ex_5_4_to_5_8b_printed_residuals`

## Source correspondence

* `main.tex`, Section 5, Examples 5.4–5.8b (lines 649–929).

## Formalization Notes

* Example 5.6 (line 828): literal `-2.35 e_2 - 4.56 e_2` gives different `(B, C)` from
  the intended `-2.35 e_2 - 4.56 e_3`.
* Example 5.7b (lines 882–885): `b = e₁ + e₂ + e₃`, `c = -3e₁ - 4e₂ + 7e₃`, `α = -6`, `β = -9`
  gives `A = 69, C = 648` rather than printed `528, 2088` (which come from `b' = e₁ + 2e₂ + 3e₃`).
* Examples 5.4–5.8b (lines 694, 702, 814, 818, 837, 846, 879, 887, 928): printed `x₁` values have
  strictly positive reduced-norm residual `0.1 < normForm α 0 β (x₁^2 + b*x₁ + c)`.
-/

public section

namespace Papers.arxiv_2304_08930

open Polynomial QuaternionAlgebra
open scoped Quaternion

/-! ### 1. Reusable Case 4 interval certification -/

private noncomputable def case4CoordErrBound (cW cY c0 W_lo W_hi Y_lo Y_hi m_lo m_hi a : ℝ) : ℝ :=
  |cW * ((W_lo + W_hi) / 2) + cY * ((Y_lo + Y_hi) / 2) + c0 - a * ((m_lo + m_hi) / 2)| +
    |cW| * ((W_hi - W_lo) / 2) + |cY| * ((Y_hi - Y_lo) / 2) + |a| * ((m_hi - m_lo) / 2)

private noncomputable def case4Denom {α β : ℝ} (b : ℍ[ℝ,α,β]) (W : ℝ) : ℝ :=
  W ^ 2 - α * b.imI ^ 2 - β * b.imJ ^ 2 + α * β * b.imK ^ 2

private noncomputable def case4Root {α β : ℝ} (b c : ℍ[ℝ,α,β]) (W Y : ℝ) : ℍ[ℝ,α,β] :=
  let m := case4Denom b W
  ⟨(W - b.re) / 2,
   ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imI - W * c.imI +
     β * (b.imK * c.imJ - b.imJ * c.imK)) / m,
   ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imJ - W * c.imJ +
     α * (b.imI * c.imK - b.imK * c.imI)) / m,
   ((c.re - b.re ^ 2 / 4 + W * b.re / 2 - Y) * b.imK - W * c.imK +
     b.imI * c.imJ - b.imJ * c.imI) / m⟩

private noncomputable def case4ErrI {α β : ℝ} (b c : ℍ[ℝ,α,β])
    (W_lo W_hi Y_lo Y_hi m_lo m_hi a : ℝ) : ℝ :=
  case4CoordErrBound (b.re / 2 * b.imI - c.imI) (-b.imI)
    ((c.re - b.re ^ 2 / 4) * b.imI + β * (b.imK * c.imJ - b.imJ * c.imK))
    W_lo W_hi Y_lo Y_hi m_lo m_hi a

private noncomputable def case4ErrJ {α β : ℝ} (b c : ℍ[ℝ,α,β])
    (W_lo W_hi Y_lo Y_hi m_lo m_hi a : ℝ) : ℝ :=
  case4CoordErrBound (b.re / 2 * b.imJ - c.imJ) (-b.imJ)
    ((c.re - b.re ^ 2 / 4) * b.imJ + α * (b.imI * c.imK - b.imK * c.imI))
    W_lo W_hi Y_lo Y_hi m_lo m_hi a

private noncomputable def case4ErrK {α β : ℝ} (b c : ℍ[ℝ,α,β])
    (W_lo W_hi Y_lo Y_hi m_lo m_hi a : ℝ) : ℝ :=
  case4CoordErrBound (b.re / 2 * b.imK - c.imK) (-b.imK)
    ((c.re - b.re ^ 2 / 4) * b.imK + (b.imI * c.imJ - b.imJ * c.imI))
    W_lo W_hi Y_lo Y_hi m_lo m_hi a

private lemma abs_div_sub_lt_of_bounds {W W_lo W_hi Y Y_lo Y_hi m m_lo m_hi cW cY c0 a tol : ℝ}
    (hm_lo : 0 < m_lo) (hW : W_lo < W ∧ W < W_hi) (hY : Y_lo < Y ∧ Y < Y_hi)
    (hm : m_lo < m ∧ m < m_hi)
    (hbound : case4CoordErrBound cW cY c0 W_lo W_hi Y_lo Y_hi m_lo m_hi a < tol * m_lo) :
    |(cW * W + cY * Y + c0) / m - a| < tol := by
  dsimp only [case4CoordErrBound] at hbound
  have hm_pos : 0 < m := hm_lo.trans hm.1
  let W_mid := (W_lo + W_hi) / 2; let Y_mid := (Y_lo + Y_hi) / 2; let m_mid := (m_lo + m_hi) / 2
  have hWm : |W - W_mid| ≤ (W_hi - W_lo) / 2 := by
    dsimp [W_mid]; exact (abs_lt.mpr ⟨by linarith [hW.1], by linarith [hW.2]⟩).le
  have hYm : |Y - Y_mid| ≤ (Y_hi - Y_lo) / 2 := by
    dsimp [Y_mid]; exact (abs_lt.mpr ⟨by linarith [hY.1], by linarith [hY.2]⟩).le
  have hmm : |m - m_mid| ≤ (m_hi - m_lo) / 2 := by
    dsimp [m_mid]; exact (abs_lt.mpr ⟨by linarith [hm.1], by linarith [hm.2]⟩).le
  have h1 := abs_add_le (cW * W_mid + cY * Y_mid + c0 - a * m_mid)
    (cW * (W - W_mid) + (cY * (Y - Y_mid) - a * (m - m_mid)))
  have h2 := abs_add_le (cW * (W - W_mid)) (cY * (Y - Y_mid) - a * (m - m_mid))
  have h3 := abs_sub_le (cY * (Y - Y_mid)) 0 (a * (m - m_mid))
  rw [sub_zero, zero_sub, abs_neg] at h3; simp only [abs_mul] at h2 h3
  have hrew : cW * W + cY * Y + c0 - a * m = (cW * W_mid + cY * Y_mid + c0 - a * m_mid) +
      (cW * (W - W_mid) + (cY * (Y - Y_mid) - a * (m - m_mid))) := by ring
  have hnum_lt : |cW * W + cY * Y + c0 - a * m| < tol * m_lo := by
    rw [hrew]
    linarith [mul_le_mul_of_nonneg_left hWm (abs_nonneg cW),
      mul_le_mul_of_nonneg_left hYm (abs_nonneg cY), mul_le_mul_of_nonneg_left hmm (abs_nonneg a)]
  rw [show (cW * W + cY * Y + c0) / m - a = (cW * W + cY * Y + c0 - a * m) / m by
    field_simp [hm_pos.ne'], abs_div, abs_of_pos hm_pos]
  calc |cW * W + cY * Y + c0 - a * m| / m < (tol * m_lo) / m :=
        div_lt_div_of_pos_right hnum_lt hm_pos
    _ ≤ (tol * m_lo) / m_lo :=
        div_le_div_of_nonneg_left (le_trans (abs_nonneg _) hnum_lt.le) hm_lo hm.1.le
    _ = tol := by field_simp [hm_lo.ne']

private lemma huangSoSystem_case4_ne_zero_bounds {A B C W_lo W_hi : ℝ}
    (hB : 0 ≤ B) (hC : C ≠ 0) (hAB : A < 0 → A ^ 2 < 4 * B)
    (hWlo_pos : 0 < W_lo) (hW_lt : W_lo < W_hi)
    (heval_lo : (huangSoCubic A B C).eval (W_lo ^ 2) < 0)
    (heval_hi : 0 < (huangSoCubic A B C).eval (W_hi ^ 2)) :
    ∃ W Y₁ Y₂ : ℝ, 0 ≤ Y₁ ∧ IsHuangSoSystemSol A B C W Y₁ ∧
      0 ≤ Y₂ ∧ IsHuangSoSystemSol A B C (-W) Y₂ ∧
      (∀ W' Y' : ℝ, 0 ≤ Y' → IsHuangSoSystemSol A B C W' Y' →
        (W' = W ∧ Y' = Y₁) ∨ (W' = -W ∧ Y' = Y₂)) ∧
      W_lo < W ∧ W < W_hi ∧
      (W_lo ^ 2 + A + min (C / W_lo) (C / W_hi)) / 2 < Y₁ ∧
        Y₁ < (W_hi ^ 2 + A + max (C / W_lo) (C / W_hi)) / 2 ∧
      (W_lo ^ 2 + A - max (C / W_lo) (C / W_hi)) / 2 < Y₂ ∧
        Y₂ < (W_hi ^ 2 + A - min (C / W_lo) (C / W_hi)) / 2 := by
  set r := huangSoCubicPosRoot A B C
  have hWhi_pos : 0 < W_hi := hWlo_pos.trans hW_lt
  have hr_lo : W_lo ^ 2 < r := lt_huangSoCubicPosRoot_of_eval_neg hC hAB heval_lo
  have hr_hi : r < W_hi ^ 2 :=
    huangSoCubicPosRoot_lt_of_eval_pos hC hAB (sq_pos_of_pos hWhi_pos) heval_hi
  set W := Real.sqrt r; set Y₁ := (r + A + C / W) / 2; set Y₂ := (r + A - C / W) / 2
  have hWlo_lt : W_lo < W := by
    rw [← Real.sqrt_sq hWlo_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hr_lo
  have hWhi_gt : W < W_hi := by
    rw [← Real.sqrt_sq hWhi_pos.le]
    exact Real.sqrt_lt_sqrt (huangSoCubicPosRoot_pos hC hAB).le hr_hi
  have hinv_lo : W⁻¹ < W_lo⁻¹ := inv_strictAnti₀ hWlo_pos hWlo_lt
  have hinv_hi : W_hi⁻¹ < W⁻¹ := inv_strictAnti₀ (hWlo_pos.trans hWlo_lt) hWhi_gt
  have hCW : min (C / W_lo) (C / W_hi) ≤ C / W ∧ C / W ≤ max (C / W_lo) (C / W_hi) := by
    simp only [div_eq_mul_inv]
    rcases le_or_gt 0 C with hC0 | hC0
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hinv_hi.le hC0),
        le_trans (mul_le_mul_of_nonneg_left hinv_lo.le hC0) (le_max_left _ _)⟩
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonpos_left hinv_lo.le hC0.le),
        le_trans (mul_le_mul_of_nonpos_left hinv_hi.le hC0.le) (le_max_right _ _)⟩
  have hs₁ := (isHuangSoSystemSol_and_nonneg_iff hB hAB W Y₁).mpr
    (Or.inr (Or.inr ⟨hC, Or.inl ⟨rfl, rfl⟩⟩))
  have hs₂ := (isHuangSoSystemSol_and_nonneg_iff hB hAB (-W) Y₂).mpr
    (Or.inr (Or.inr ⟨hC, Or.inr ⟨rfl, rfl⟩⟩))
  have huniq : ∀ W' Y' : ℝ, 0 ≤ Y' → IsHuangSoSystemSol A B C W' Y' →
      (W' = W ∧ Y' = Y₁) ∨ (W' = -W ∧ Y' = Y₂) := fun W' Y' hY' hsol' ↦ by
    rcases (isHuangSoSystemSol_and_nonneg_iff hB hAB W' Y').mp ⟨hY', hsol'⟩ with
      ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨_, h⟩
    · exact absurd h0 hC
    · exact absurd h0 hC
    · exact h
  refine ⟨W, Y₁, Y₂, hs₁.1, hs₁.2, hs₂.1, hs₂.2, huniq, hWlo_lt, hWhi_gt, ?_, ?_, ?_, ?_⟩ <;>
    dsimp only [Y₁, Y₂] <;> linarith [hCW.1, hCW.2]

private lemma huangSoSystem_case4_zero_lt_bounds {A B B_lo B_hi W_lo W_hi : ℝ}
    (hB : 0 ≤ B) (hdisc : A ^ 2 < 4 * B) (hBlo_nn : 0 ≤ B_lo) (hBhi_pos : 0 < B_hi)
    (hB_lo : B_lo ^ 2 < B) (hB_hi : B < B_hi ^ 2) (hWlo_pos : 0 < W_lo) (hW_lt : W_lo < W_hi)
    (hW_lo : W_lo ^ 2 < 2 * B_lo - A) (hW_hi : 2 * B_hi - A < W_hi ^ 2) :
    ∃ W Y : ℝ, 0 ≤ Y ∧ IsHuangSoSystemSol A B 0 W Y ∧ IsHuangSoSystemSol A B 0 (-W) Y ∧
      (∀ W' Y' : ℝ, 0 ≤ Y' → IsHuangSoSystemSol A B 0 W' Y' →
        (W' = W ∧ Y' = Y) ∨ (W' = -W ∧ Y' = Y)) ∧
      W_lo < W ∧ W < W_hi ∧ B_lo < Y ∧ Y < B_hi := by
  set Y := Real.sqrt B; set W := Real.sqrt (2 * Y - A)
  have hY_lo : B_lo < Y := by
    rw [← Real.sqrt_sq hBlo_nn]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hB_lo
  have hY_hi : Y < B_hi := by
    rw [← Real.sqrt_sq hBhi_pos.le]; exact Real.sqrt_lt_sqrt hB hB_hi
  have hWlo_lt : W_lo < W := by
    rw [← Real.sqrt_sq hWlo_pos.le]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  have hWhi_gt : W < W_hi := by
    rw [← Real.sqrt_sq (hWlo_pos.trans hW_lt).le]
    exact Real.sqrt_lt_sqrt (by linarith [sq_nonneg W_lo]) (by linarith)
  have hs₁ := (isHuangSoSystemSol_and_nonneg_iff hB (fun _ ↦ hdisc) W Y).mpr
    (Or.inr (Or.inl ⟨rfl, hdisc, Or.inl rfl, rfl⟩))
  have hs₂ := (isHuangSoSystemSol_and_nonneg_iff hB (fun _ ↦ hdisc) (-W) Y).mpr
    (Or.inr (Or.inl ⟨rfl, hdisc, Or.inr rfl, rfl⟩))
  have huniq : ∀ W' Y' : ℝ, 0 ≤ Y' → IsHuangSoSystemSol A B 0 W' Y' →
      (W' = W ∧ Y' = Y) ∨ (W' = -W ∧ Y' = Y) := fun W' Y' hY' hsol' ↦ by
    rcases (isHuangSoSystemSol_and_nonneg_iff hB (fun _ ↦ hdisc) W' Y').mp ⟨hY', hsol'⟩ with
      ⟨_, hle, _⟩ | ⟨_, _, hW', hY'eq⟩ | ⟨h0, _⟩
    · exact absurd hdisc hle.not_gt
    · rcases hW' with rfl | rfl
      · exact Or.inl ⟨rfl, hY'eq⟩
      · exact Or.inr ⟨rfl, hY'eq⟩
    · exact absurd rfl h0
  exact ⟨W, Y, hs₁.1, hs₁.2, hs₂.2, huniq, hWlo_lt, hWhi_gt, hY_lo, hY_hi⟩

private lemma case4_single_root_enclosure {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) {W Y W_lo W_hi Y_lo Y_hi m_lo m_hi a₀ a₁ a₂ a₃ tol : ℝ}
    (hY0 : 0 ≤ Y) (hsol : IsHuangSoSystemSol (quadParamA b c) (quadParamB b c) (quadParamC b c) W Y)
    (hW : W_lo < W ∧ W < W_hi) (hY : Y_lo < Y ∧ Y < Y_hi)
    (hm_pos : 0 < m_lo) (hm : m_lo < case4Denom b W ∧ case4Denom b W < m_hi)
    (hre : |(W_lo - b.re) / 2 - a₀| < tol ∧ |(W_hi - b.re) / 2 - a₀| < tol)
    (hi : case4ErrI b c W_lo W_hi Y_lo Y_hi m_lo m_hi a₁ < tol * m_lo)
    (hj : case4ErrJ b c W_lo W_hi Y_lo Y_hi m_lo m_hi a₂ < tol * m_lo)
    (hk : case4ErrK b c W_lo W_hi Y_lo Y_hi m_lo m_hi a₃ < tol * m_lo) :
    let x := case4Root b c W Y
    x ^ 2 + b * x + c = 0 ∧ x.re = (W - b.re) / 2 ∧
      |x.re - a₀| < tol ∧ |x.imI - a₁| < tol ∧ |x.imJ - a₂| < tol ∧ |x.imK - a₃| < tol := by
  intro x
  have hxeq : x ^ 2 + b * x + c = 0 :=
    (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x).mpr
      ⟨W, Y, hY0, hsol, case4_denom_pos hα hβ hb W, rfl, rfl, rfl, rfl⟩
  have hxre : |x.re - a₀| < tol := by
    have h1 := abs_lt.mp hre.1; have h2 := abs_lt.mp hre.2
    exact abs_lt.mpr ⟨by dsimp [x, case4Root]; linarith [hW.1, hW.2],
      by dsimp [x, case4Root]; linarith [hW.1, hW.2]⟩
  have hxi : |x.imI - a₁| < tol := by
    rw [show x.imI = ((b.re / 2 * b.imI - c.imI) * W + (-b.imI) * Y + ((c.re - b.re ^ 2 / 4) *
      b.imI + β * (b.imK * c.imJ - b.imJ * c.imK))) / case4Denom b W by
      dsimp [x, case4Root]; congr 1; ring]
    exact abs_div_sub_lt_of_bounds hm_pos hW hY hm hi
  have hxj : |x.imJ - a₂| < tol := by
    rw [show x.imJ = ((b.re / 2 * b.imJ - c.imJ) * W + (-b.imJ) * Y + ((c.re - b.re ^ 2 / 4) *
      b.imJ + α * (b.imI * c.imK - b.imK * c.imI))) / case4Denom b W by
      dsimp [x, case4Root]; congr 1; ring]
    exact abs_div_sub_lt_of_bounds hm_pos hW hY hm hj
  have hxk : |x.imK - a₃| < tol := by
    rw [show x.imK = ((b.re / 2 * b.imK - c.imK) * W + (-b.imK) * Y + ((c.re - b.re ^ 2 / 4) *
      b.imK + (b.imI * c.imJ - b.imJ * c.imI))) / case4Denom b W by
      dsimp [x, case4Root]; congr 1; ring]
    exact abs_div_sub_lt_of_bounds hm_pos hW hY hm hk
  exact ⟨hxeq, rfl, hxre, hxi, hxj, hxk⟩

private lemma case4_denom_bounds {α β : ℝ} (hα : α < 0) (hβ : β < 0) {b : ℍ[ℝ,α,β]}
    (hb : b.im ≠ 0) {W W_lo W_hi : ℝ} (hWlo_pos : 0 < W_lo) (hW : W_lo < W ∧ W < W_hi) :
    0 < case4Denom b W_lo ∧
      (case4Denom b W_lo < case4Denom b W ∧ case4Denom b W < case4Denom b W_hi) ∧
      (case4Denom b W_lo < case4Denom b (-W) ∧ case4Denom b (-W) < case4Denom b W_hi) := by
  have hm₁ : case4Denom b W_lo < case4Denom b W ∧ case4Denom b W < case4Denom b W_hi :=
    ⟨by dsimp [case4Denom]; nlinarith [sq_lt_sq' (by linarith) hW.1],
     by dsimp [case4Denom]; nlinarith [sq_lt_sq' (by linarith) hW.2]⟩
  exact ⟨case4_denom_pos hα hβ hb W_lo, hm₁,
    by rwa [show case4Denom b (-W) = case4Denom b W by dsimp [case4Denom]; ring]⟩

private lemma case4_ne_zero_roots_cert {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) {A B C W_lo W_hi : ℝ}
    (hA : quadParamA b c = A) (hB : quadParamB b c = B) (hC : quadParamC b c = C)
    (hCne : C ≠ 0) (hWlo_pos : 0 < W_lo) (hW_lt : W_lo < W_hi)
    (heval_lo : (huangSoCubic A B C).eval (W_lo ^ 2) < 0)
    (heval_hi : 0 < (huangSoCubic A B C).eval (W_hi ^ 2))
    {a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ tol : ℝ}
    (hre₁ : |(W_lo - b.re) / 2 - a₁₀| < tol ∧ |(W_hi - b.re) / 2 - a₁₀| < tol)
    (hi₁ : case4ErrI b c W_lo W_hi ((W_lo ^ 2 + A + min (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A + max (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₁₁ < tol * case4Denom b W_lo)
    (hj₁ : case4ErrJ b c W_lo W_hi ((W_lo ^ 2 + A + min (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A + max (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₁₂ < tol * case4Denom b W_lo)
    (hk₁ : case4ErrK b c W_lo W_hi ((W_lo ^ 2 + A + min (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A + max (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₁₃ < tol * case4Denom b W_lo)
    (hre₂ : |(-W_hi - b.re) / 2 - a₂₀| < tol ∧ |(-W_lo - b.re) / 2 - a₂₀| < tol)
    (hi₂ : case4ErrI b c (-W_hi) (-W_lo) ((W_lo ^ 2 + A - max (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A - min (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₂₁ < tol * case4Denom b W_lo)
    (hj₂ : case4ErrJ b c (-W_hi) (-W_lo) ((W_lo ^ 2 + A - max (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A - min (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₂₂ < tol * case4Denom b W_lo)
    (hk₂ : case4ErrK b c (-W_hi) (-W_lo) ((W_lo ^ 2 + A - max (C / W_lo) (C / W_hi)) / 2)
      ((W_hi ^ 2 + A - min (C / W_lo) (C / W_hi)) / 2)
      (case4Denom b W_lo) (case4Denom b W_hi) a₂₃ < tol * case4Denom b W_lo) :
    ∃ x₁ x₂ : ℍ[ℝ,α,β], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - a₁₀| < tol ∧ |x₁.imI - a₁₁| < tol ∧ |x₁.imJ - a₁₂| < tol ∧ |x₁.imK - a₁₃| < tol ∧
      |x₂.re - a₂₀| < tol ∧ |x₂.imI - a₂₁| < tol ∧ |x₂.imJ - a₂₂| < tol ∧ |x₂.imK - a₂₃| < tol := by
  have hB0 : 0 ≤ B := hB ▸ quadParamB_nonneg hα hβ b c
  have hAB : A < 0 → A ^ 2 < 4 * B := by subst hA hB; exact quadParamA_neg_imp_sq_lt hα hβ hb c
  obtain ⟨W, Y₁, Y₂, hY₁0, hs₁, hY₂0, hs₂, huniq, hWlo, hWhi, hY₁lo, hY₁hi, hY₂lo, hY₂hi⟩ :=
    huangSoSystem_case4_ne_zero_bounds hB0 hCne hAB hWlo_pos hW_lt heval_lo heval_hi
  rw [← hA, ← hB, ← hC] at hs₁ hs₂
  obtain ⟨hm_pos, hm₁, hm₂⟩ := case4_denom_bounds hα hβ hb hWlo_pos ⟨hWlo, hWhi⟩
  obtain ⟨hx₁eq, hx₁re, hx₁⟩ := case4_single_root_enclosure hα hβ hb hY₁0 hs₁
    ⟨hWlo, hWhi⟩ ⟨hY₁lo, hY₁hi⟩ hm_pos hm₁ hre₁ hi₁ hj₁ hk₁
  obtain ⟨hx₂eq, hx₂re, hx₂⟩ := case4_single_root_enclosure hα hβ hb hY₂0 hs₂
    ⟨by linarith, by linarith⟩ ⟨hY₂lo, hY₂hi⟩ hm_pos hm₂ hre₂ hi₂ hj₂ hk₂
  refine ⟨case4Root b c W Y₁, case4Root b c (-W) Y₂,
    fun h ↦ by have hre := congrArg re h; rw [hx₁re, hx₂re] at hre; linarith,
    hx₁eq, hx₂eq, fun x hx ↦ ?_,
    hx₁.1, hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2, hx₂.1, hx₂.2.1, hx₂.2.2.1, hx₂.2.2.2⟩
  obtain ⟨W', Y', hY', hsol', _, hre, hi, hj, hk⟩ :=
    (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x).mp hx
  rw [hA, hB, hC] at hsol'
  rcases huniq W' Y' hY' hsol' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (QuaternionAlgebra.ext hre hi hj hk)
  · exact Or.inr (QuaternionAlgebra.ext hre hi hj hk)

private lemma case4_zero_lt_roots_cert {α β : ℝ} (hα : α < 0) (hβ : β < 0)
    {b c : ℍ[ℝ,α,β]} (hb : b.im ≠ 0) {A B B_lo B_hi W_lo W_hi : ℝ}
    (hA : quadParamA b c = A) (hB : quadParamB b c = B) (hC : quadParamC b c = 0)
    (hdisc : A ^ 2 < 4 * B) (hBlo_nn : 0 ≤ B_lo) (hBhi_pos : 0 < B_hi)
    (hB_lo : B_lo ^ 2 < B) (hB_hi : B < B_hi ^ 2) (hWlo_pos : 0 < W_lo) (hW_lt : W_lo < W_hi)
    (hW_lo : W_lo ^ 2 < 2 * B_lo - A) (hW_hi : 2 * B_hi - A < W_hi ^ 2)
    {a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ tol : ℝ}
    (hre₁ : |(W_lo - b.re) / 2 - a₁₀| < tol ∧ |(W_hi - b.re) / 2 - a₁₀| < tol)
    (hi₁ : case4ErrI b c W_lo W_hi B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₁₁ <
      tol * case4Denom b W_lo)
    (hj₁ : case4ErrJ b c W_lo W_hi B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₁₂ <
      tol * case4Denom b W_lo)
    (hk₁ : case4ErrK b c W_lo W_hi B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₁₃ <
      tol * case4Denom b W_lo)
    (hre₂ : |(-W_hi - b.re) / 2 - a₂₀| < tol ∧ |(-W_lo - b.re) / 2 - a₂₀| < tol)
    (hi₂ : case4ErrI b c (-W_hi) (-W_lo) B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₂₁ <
      tol * case4Denom b W_lo)
    (hj₂ : case4ErrJ b c (-W_hi) (-W_lo) B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₂₂ <
      tol * case4Denom b W_lo)
    (hk₂ : case4ErrK b c (-W_hi) (-W_lo) B_lo B_hi (case4Denom b W_lo) (case4Denom b W_hi) a₂₃ <
      tol * case4Denom b W_lo) :
    ∃ x₁ x₂ : ℍ[ℝ,α,β], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,α,β], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - a₁₀| < tol ∧ |x₁.imI - a₁₁| < tol ∧ |x₁.imJ - a₁₂| < tol ∧ |x₁.imK - a₁₃| < tol ∧
      |x₂.re - a₂₀| < tol ∧ |x₂.imI - a₂₁| < tol ∧ |x₂.imJ - a₂₂| < tol ∧ |x₂.imK - a₂₃| < tol := by
  have hB0 : 0 ≤ B := hB ▸ quadParamB_nonneg hα hβ b c
  obtain ⟨W, Y, hY0, hs₁, hs₂, huniq, hWlo, hWhi, hYlo, hYhi⟩ :=
    huangSoSystem_case4_zero_lt_bounds hB0 hdisc hBlo_nn hBhi_pos hB_lo hB_hi
      hWlo_pos hW_lt hW_lo hW_hi
  rw [← hA, ← hB, ← hC] at hs₁ hs₂
  obtain ⟨hm_pos, hm₁, hm₂⟩ := case4_denom_bounds hα hβ hb hWlo_pos ⟨hWlo, hWhi⟩
  obtain ⟨hx₁eq, hx₁re, hx₁⟩ := case4_single_root_enclosure hα hβ hb hY0 hs₁
    ⟨hWlo, hWhi⟩ ⟨hYlo, hYhi⟩ hm_pos hm₁ hre₁ hi₁ hj₁ hk₁
  obtain ⟨hx₂eq, hx₂re, hx₂⟩ := case4_single_root_enclosure hα hβ hb hY0 hs₂
    ⟨by linarith, by linarith⟩ ⟨hYlo, hYhi⟩ hm_pos hm₂ hre₂ hi₂ hj₂ hk₂
  refine ⟨case4Root b c W Y, case4Root b c (-W) Y,
    fun h ↦ by have hre := congrArg re h; rw [hx₁re, hx₂re] at hre; linarith,
    hx₁eq, hx₂eq, fun x hx ↦ ?_,
    hx₁.1, hx₁.2.1, hx₁.2.2.1, hx₁.2.2.2, hx₂.1, hx₂.2.1, hx₂.2.2.1, hx₂.2.2.2⟩
  obtain ⟨W', Y', hY', hsol', _, hre, hi, hj, hk⟩ :=
    (sq_add_mul_add_eq_zero_iff_case4_coords hα hβ hb c x).mp hx
  rw [hA, hB, hC] at hsol'
  rcases huniq W' Y' hY' hsol' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl (QuaternionAlgebra.ext hre hi hj hk)
  · exact Or.inr (QuaternionAlgebra.ext hre hi hj hk)

/-! ### 2. Newton–Raphson sequence for `A = 140.5`, `B = 569.3125`, `C = -573` -/

/-- Huang–So auxiliary cubic polynomial over `ℝ` for `(A, B, C) = (140.5, 569.3125, -573)`. -/
noncomputable def ex54aPoly : Polynomial ℝ :=
  huangSoCubic (281 / 2) (9109 / 16) (-573)

/-- Definitional unfolding of `Papers.arxiv_2304_08930.ex54aPoly`. -/
theorem ex54aPoly_def : ex54aPoly = huangSoCubic (281 / 2) (9109 / 16) (-573) := by rfl

/-- Explicit expanded normal form of `ex54aPoly` matching `-328329 + 17463 X + 281 X^2 + X^3`. -/
theorem ex54aPoly_eq :
    ex54aPoly =
      Polynomial.C (-328329) + Polynomial.C 17463 * X + Polynomial.C 281 * X ^ 2 + X ^ 3 := by
  rw [ex54aPoly, huangSoCubic_def, show (2 * (281 / 2 : ℝ)) = 281 by norm_num,
    show ((281 / 2 : ℝ) ^ 2 - 4 * (9109 / 16)) = 17463 by norm_num,
    show ((-573 : ℝ) ^ 2) = 328329 by norm_num, map_neg]
  ring

/-- Exact rational Newton–Raphson sequence `z_k` starting at `z_0 = 1` for
`X ^ 3 + 281 * X ^ 2 + 17463 * X - 328329`. -/
def ex54aNewtonQ : ℕ → ℚ
  | 0 => 1
  | k + 1 =>
    let q := ex54aNewtonQ k
    q - (q ^ 3 + 281 * q ^ 2 + 17463 * q - 328329) / (3 * q ^ 2 + 562 * q + 17463)

/-- Initial rational iterate `ex54aNewtonQ 0 = 1`. -/
@[simp] theorem ex54aNewtonQ_zero : ex54aNewtonQ 0 = 1 := by rfl

/-- Recurrence step for `ex54aNewtonQ (k + 1)`. -/
theorem ex54aNewtonQ_succ (k : ℕ) :
    ex54aNewtonQ (k + 1) =
      let q := ex54aNewtonQ k
      q - (q ^ 3 + 281 * q ^ 2 + 17463 * q - 328329) / (3 * q ^ 2 + 562 * q + 17463) := by rfl

/-- Real Newton–Raphson sequence `z_k` for `ex54aPoly` starting at `z_0 = 1`. -/
noncomputable def ex54aNewtonIter : ℕ → ℝ
  | 0 => 1
  | k + 1 =>
    let z := ex54aNewtonIter k
    z - ex54aPoly.eval z / (Polynomial.derivative ex54aPoly).eval z

/-- Initial real iterate `ex54aNewtonIter 0 = 1`. -/
@[simp] theorem ex54aNewtonIter_zero : ex54aNewtonIter 0 = 1 := by rfl

/-- Recurrence step for `ex54aNewtonIter (k + 1)`. -/
theorem ex54aNewtonIter_succ (k : ℕ) :
    ex54aNewtonIter (k + 1) =
      let z := ex54aNewtonIter k
      z - ex54aPoly.eval z / (Polynomial.derivative ex54aPoly).eval z := by rfl

/-- Identification of `ex54aNewtonIter` with the general polynomial Newton–Raphson sequence
`polyNewtonIter ex54aPoly 1`. -/
theorem ex54aNewtonIter_eq_polyNewtonIter (k : ℕ) :
    ex54aNewtonIter k = polyNewtonIter ex54aPoly 1 k := by
  induction k with
  | zero => rw [ex54aNewtonIter_zero, polyNewtonIter_zero]
  | succ k ih =>
    rw [ex54aNewtonIter_succ, polyNewtonIter_succ, polyNewtonStep_def, ih]

/-- The real Newton–Raphson iterate `ex54aNewtonIter k` equals `(ex54aNewtonQ k : ℝ)`. -/
theorem ex54aNewtonIter_eq_cast (k : ℕ) : ex54aNewtonIter k = (ex54aNewtonQ k : ℝ) := by
  induction k with
  | zero => simp [ex54aNewtonIter, ex54aNewtonQ]
  | succ k ih =>
    rw [ex54aNewtonIter, ih, ex54aNewtonQ]
    have hpe : ex54aPoly.eval (ex54aNewtonQ k : ℝ) = (ex54aNewtonQ k : ℝ) ^ 3 +
        281 * (ex54aNewtonQ k : ℝ) ^ 2 + 17463 * (ex54aNewtonQ k : ℝ) - 328329 := by
      rw [ex54aPoly, eval_huangSoCubic]; norm_num
    have hdpe : (Polynomial.derivative ex54aPoly).eval (ex54aNewtonQ k : ℝ) =
        3 * (ex54aNewtonQ k : ℝ) ^ 2 + 562 * (ex54aNewtonQ k : ℝ) + 17463 := by
      rw [ex54aPoly, derivative_huangSoCubic]; simp; norm_num
    rw [hpe, hdpe]; push_cast; rfl

/-- Exact rational values of the Newton–Raphson iterates `z₀, z₁, z₂, z₃` for `ex54aPoly`. -/
theorem ex5_4a_newton_iterates :
    ex54aNewtonIter 0 = 1 ∧ ex54aNewtonIter 1 = 82153 / 4507 ∧
      ex54aNewtonIter 2 = 4964408929447688 / 328482693863339 ∧
      ex54aNewtonIter 3 =
        14156707727559175920905327361331455326091574272491 /
          944281033203636168918192034224513346143505528421 := by
  simp only [ex54aNewtonIter_eq_cast]
  have hz1 : ex54aNewtonQ 1 = 82153 / 4507 := by rw [ex54aNewtonQ]; norm_num [ex54aNewtonQ]
  have hz2 : ex54aNewtonQ 2 = 4964408929447688 / 328482693863339 := by
    rw [ex54aNewtonQ, hz1]; norm_num
  have hz3 : ex54aNewtonQ 3 = 14156707727559175920905327361331455326091574272491 /
      944281033203636168918192034224513346143505528421 := by rw [ex54aNewtonQ, hz2]; norm_num
  refine ⟨by norm_num [ex54aNewtonQ], ?_, ?_, ?_⟩ <;> simp only [hz1, hz2, hz3] <;> norm_num

/-- The fourth Newton–Raphson iterate `z₄` satisfies `|√z₄ - 3.8719335| < 10⁻⁵`. -/
theorem ex5_4a_newton_z4_approx :
    |Real.sqrt (ex54aNewtonIter 4) - 3.8719335| < 10 ^ (-5 : ℤ) := by
  have hz3_val := ex5_4a_newton_iterates.2.2.2
  have hz3_lo : (14992049 / 1000000 : ℝ) < ex54aNewtonIter 3 := by rw [hz3_val]; norm_num
  have hz3_hi : ex54aNewtonIter 3 < (14992050 / 1000000 : ℝ) := by rw [hz3_val]; norm_num
  set z3 := ex54aNewtonIter 3
  have hz4_eq : ex54aNewtonIter 4 =
      (2 * z3 ^ 3 + 281 * z3 ^ 2 + 328329) / (3 * z3 ^ 2 + 562 * z3 + 17463) := by
    have hpe : ex54aPoly.eval z3 = z3 ^ 3 + 281 * z3 ^ 2 + 17463 * z3 - 328329 := by
      rw [ex54aPoly, eval_huangSoCubic]; norm_num
    have hdpe : (Polynomial.derivative ex54aPoly).eval z3 = 3 * z3 ^ 2 + 562 * z3 + 17463 := by
      rw [ex54aPoly, derivative_huangSoCubic]; simp; norm_num
    have hden : 3 * z3 ^ 2 + 562 * z3 + 17463 ≠ 0 := by nlinarith
    rw [ex54aNewtonIter, show ex54aNewtonIter 3 = z3 from rfl, hpe, hdpe]
    field_simp [hden]; ring
  have hz4_lo : (38719235 / 10000000 : ℝ) ^ 2 < ex54aNewtonIter 4 := by
    rw [hz4_eq, lt_div_iff₀ (by nlinarith)]
    have h1 : (38719235 / 10000000 : ℝ) ^ 2 *
        (3 * (14992050 / 1000000) ^ 2 + 562 * (14992050 / 1000000) + 17463) <
        2 * (14992049 / 1000000) ^ 3 + 281 * (14992049 / 1000000) ^ 2 + 328329 := by norm_num
    nlinarith
  have hz4_hi : ex54aNewtonIter 4 < (38719435 / 10000000 : ℝ) ^ 2 := by
    rw [hz4_eq, div_lt_iff₀ (by nlinarith)]
    have h1 : 2 * (14992050 / 1000000 : ℝ) ^ 3 + 281 * (14992050 / 1000000) ^ 2 + 328329 <
        (38719435 / 10000000) ^ 2 *
          (3 * (14992049 / 1000000) ^ 2 + 562 * (14992049 / 1000000) + 17463) := by norm_num
    nlinarith
  have hs_lo : (38719235 / 10000000 : ℝ) < Real.sqrt (ex54aNewtonIter 4) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 38719235 / 10000000)) ▸
      Real.sqrt_lt_sqrt (by norm_num) hz4_lo
  have hs_hi : Real.sqrt (ex54aNewtonIter 4) < (38719435 / 10000000 : ℝ) :=
    (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 38719435 / 10000000)) ▸
      Real.sqrt_lt_sqrt (by nlinarith [hz4_lo]) hz4_hi
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ### 3. Parameter instances and certified roots in `ℍ[ℝ,α,β]` -/

/-- Exact Huang–So invariants `(140.5, 569.3125, -573)` for `⟨5, 6, 7, 8⟩` and `⟨2, 3, 4, 5⟩` in
`ℍ[ℝ,-1,-1]`. -/
theorem ex5_4a_params :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨5, 6, 7, 8⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨2, 3, 4, 5⟩
    quadParamA b c = 140.5 ∧ quadParamB b c = 569.3125 ∧ quadParamC b c = -573 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨5, 6, 7, 8⟩ * x + ⟨2, 3, 4, 5⟩ = 0` in `ℍ[ℝ,-1,-1]`. -/
theorem ex5_4a_roots :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨5, 6, 7, 8⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨2, 3, 4, 5⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - (-0.564033)| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.008853| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - (-0.059406)| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - (-0.017904)| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-4.435967)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-5.972266)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-7.013768)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-7.945509)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_4a_params
  refine case4_ne_zero_roots_cert (W_lo := 3.87193) (W_hi := 3.87194) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(594.5, 2202.8125, -2295)` for `⟨5, 6, 7, 8⟩` and `⟨2, 3, 4, 5⟩`
in `ℍ[ℝ,-2,-3]`. -/
theorem ex5_4b_params :
    let b : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨5, 6, 7, 8⟩
    let c : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨2, 3, 4, 5⟩
    quadParamA b c = 594.5 ∧ quadParamB b c = 2202.8125 ∧ quadParamC b c = -2295 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨5, 6, 7, 8⟩ * x + ⟨2, 3, 4, 5⟩ = 0` in `ℍ[ℝ,-2,-3]`. -/
theorem ex5_4b_roots :
    let b : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨5, 6, 7, 8⟩
    let c : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)] := ⟨2, 3, 4, 5⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - (-0.593118)| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.012038| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - (-0.025479)| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - (-0.004699)| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-4.406882)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-5.982890)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-7.013385)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-7.985585)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_4b_params
  refine case4_ne_zero_roots_cert (W_lo := 3.81376) (W_hi := 3.81377) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Coordinate expansion of `x ^ 2 + ⟨2, 3, 4, 5⟩ * x + ⟨4, -5, -6, -7⟩ = 0` in `ℍ[ℝ]` into the
four real scalar equations for `x = ⟨a, b, c, d⟩`. -/
theorem ex5_5a_system_iff (a b c d : ℝ) :
    let x : ℍ[ℝ] := ⟨a, b, c, d⟩
    x ^ 2 + (⟨2, 3, 4, 5⟩ : ℍ[ℝ]) * x + ⟨4, -5, -6, -7⟩ = 0 ↔
      (a ^ 2 - b ^ 2 - c ^ 2 - d ^ 2 + 2 * a - 3 * b - 4 * c - 5 * d + 4 = 0 ∧
        2 * a * b + 3 * a + 2 * b - 5 * c + 4 * d - 5 = 0 ∧
        2 * a * c + 4 * a + 5 * b + 2 * c - 3 * d - 6 = 0 ∧
        2 * a * d + 5 * a - 4 * b + 3 * c + 2 * d - 7 = 0) := by
  intro x
  rw [QuaternionAlgebra.ext_iff]
  simp only [x, sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul,
    re_zero, imI_zero, imJ_zero, imK_zero]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- Exact Huang–So invariants `(56, 317, -248)` for `⟨2, 3, 4, 5⟩` and `⟨4, -5, -6, -7⟩` in
`ℍ[ℝ,-1,-1]`. -/
theorem ex5_5a_params :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨2, 3, 4, 5⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨4, -5, -6, -7⟩
    quadParamA b c = 56 ∧ quadParamB b c = 317 ∧ quadParamC b c = -248 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨2, 3, 4, 5⟩ * x + ⟨4, -5, -6, -7⟩ = 0` in `ℍ[ℝ,-1,-1]`. -/
theorem ex5_5a_roots :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨2, 3, 4, 5⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨4, -5, -6, -7⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 0.988335| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.435138| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - 0.438606| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - 0.624407| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-2.988335)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-3.374360)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-4.560161)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-5.563629)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_5a_params
  refine case4_ne_zero_roots_cert (W_lo := 3.97666) (W_hi := 3.97667) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(7502.15, 43999.4, -36312.8)` for `⟨2, 3, 4, 5⟩` and
`⟨4, -5, -6, -7⟩` in `ℍ[ℝ,-47/20,-100]`. -/
theorem ex5_5b_params :
    let b : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)] := ⟨2, 3, 4, 5⟩
    let c : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)] := ⟨4, -5, -6, -7⟩
    quadParamA b c = 7502.15 ∧ quadParamB b c = 43999.4 ∧ quadParamC b c = -36312.8 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨2, 3, 4, 5⟩ * x + ⟨4, -5, -6, -7⟩ = 0` in `ℍ[ℝ,-47/20,-100]`. -/
theorem ex5_5b_roots :
    let b : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)] := ⟨2, 3, 4, 5⟩
    let c : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)] := ⟨4, -5, -6, -7⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 1.416406| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.030602| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - 0.003660| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - 0.006083| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-3.416406)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-2.977407)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-4.006160)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-5.005551)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_5b_params
  refine case4_ne_zero_roots_cert (W_lo := 4.83281) (W_hi := 4.83282) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(-2.16905, 23.819053515625, 7.20855)` for decimal coefficients in
`ℍ[ℝ,-1,-1]`. -/
theorem ex5_6a_params :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩
    quadParamA b c = -2.16905 ∧ quadParamB b c = 23.819053515625 ∧ quadParamC b c = 7.20855 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨5/4, 1/5, -31/100, -69/100⟩ * x + ⟨-1, 14/25, -47/20, -114/25⟩ = 0` in `ℍ[ℝ,-1,-1]`. -/
theorem ex5_6a_roots :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 1.117608| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - (-0.251329)| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - 0.810320| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - 1.505501| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-2.367608)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - 0.018740| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-0.417931)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-0.861963)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_6a_params
  refine case4_ne_zero_roots_cert (W_lo := 3.48521) (W_hi := 3.48522) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(22.5567, 911.964612109375, 302.9888625)` for decimal coefficients
in `ℍ[ℝ,-6,-17/2]`. -/
theorem ex5_6b_params :
    let b : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)] := ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩
    let c : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)] := ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩
    quadParamA b c = 22.5567 ∧ quadParamB b c = 911.964612109375 ∧
      quadParamC b c = 302.9888625 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨5/4, 1/5, -31/100, -69/100⟩ * x + ⟨-1, 14/25, -47/20, -114/25⟩ = 0` in
`ℍ[ℝ,-6,-17/2]`. -/
theorem ex5_6b_roots :
    let b : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)] := ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩
    let c : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)] := ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 2.952866| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - (-0.219073)| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - 0.483526| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - 0.917961| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-4.202866)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-0.027102)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-0.091125)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - (-0.235706)| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_6b_params
  refine case4_ne_zero_roots_cert (W_lo := 7.15573) (W_hi := 7.15574) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(3, 74, 0)` for `⟨0, 1, 1, 1⟩` and `⟨0, -3, -4, 7⟩` in
`ℍ[ℝ,-1,-1]`. -/
theorem ex5_7a_params :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, -3, -4, 7⟩
    quadParamA b c = 3 ∧ quadParamB b c = 74 ∧ quadParamC b c = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨0, 1, 1, 1⟩ * x + ⟨0, -3, -4, 7⟩ = 0` in `ℍ[ℝ,-1,-1]`. -/
theorem ex5_7a_roots :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨0, -3, -4, 7⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 1.884453| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.796552| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - (-0.204985)| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - (-2.091566)| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-1.884453)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - (-0.517828)| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-1.957491)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - 0.975319| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_7a_params
  refine case4_zero_lt_roots_cert (B_lo := 8.60232) (B_hi := 8.60233)
    (W_lo := 3.76889) (W_hi := 3.76892) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(69, 2844, 648)` for `⟨0, 1, 1, 1⟩` and `⟨0, -3, -4, 7⟩` in
`ℍ[ℝ,-6,-9]`. -/
theorem ex5_7b_params :
    let b : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, -3, -4, 7⟩
    quadParamA b c = 69 ∧ quadParamB b c = 2844 ∧ quadParamC b c = 648 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨0, 1, 1, 1⟩ * x + ⟨0, -3, -4, 7⟩ = 0` in `ℍ[ℝ,-6,-9]`. -/
theorem ex5_7b_roots :
    let b : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, -3, -4, 7⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 4.020998| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - 0.119699| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - (-1.009603)| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - (-1.230005)| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-4.020998)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - 0.361520| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-0.888105)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - 0.215043| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_7b_params
  refine case4_ne_zero_roots_cert (W_lo := 8.04199) (W_hi := 8.04200) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-- Exact Huang–So invariants `(10200, 10100, 19800)` for `⟨0, 1, 1, 1⟩` and `⟨0, -1, 0, 1⟩` in
`ℍ[ℝ,-100,-100]`. -/
theorem ex5_8b_params :
    let b : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)] := ⟨0, -1, 0, 1⟩
    quadParamA b c = 10200 ∧ quadParamB b c = 10100 ∧ quadParamC b c = 19800 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Certified existence, completeness, and `10⁻⁴` coordinate enclosures for both roots of
`x ^ 2 + ⟨0, 1, 1, 1⟩ * x + ⟨0, -1, 0, 1⟩ = 0` in `ℍ[ℝ,-100,-100]`. -/
theorem ex5_8b_roots :
    let b : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)] := ⟨0, 1, 1, 1⟩
    let c : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)] := ⟨0, -1, 0, 1⟩
    ∃ x₁ x₂ : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)], x₁ ≠ x₂ ∧
      x₁ ^ 2 + b * x₁ + c = 0 ∧ x₂ ^ 2 + b * x₂ + c = 0 ∧
      (∀ x : ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)], x ^ 2 + b * x + c = 0 → x = x₁ ∨ x = x₂) ∧
      |x₁.re - 0.970418| < 10 ^ (-4 : ℤ) ∧ |x₁.imI - (-0.989912)| < 10 ^ (-4 : ℤ) ∧
      |x₁.imJ - (-1.019504)| < 10 ^ (-4 : ℤ) ∧ |x₁.imK - (-0.999995)| < 10 ^ (-4 : ℤ) ∧
      |x₂.re - (-0.970418)| < 10 ^ (-4 : ℤ) ∧ |x₂.imI - 0.009513| < 10 ^ (-4 : ℤ) ∧
      |x₂.imJ - (-0.019698)| < 10 ^ (-4 : ℤ) ∧ |x₂.imK - 0.000191| < 10 ^ (-4 : ℤ) := by
  obtain ⟨hA, hB, hC⟩ := ex5_8b_params
  refine case4_ne_zero_roots_cert (W_lo := 1.94083) (W_hi := 1.94084) (by norm_num) (by norm_num)
    (fun h ↦ by simpa using congrArg imI h) hA hB hC (by norm_num) (by norm_num) (by norm_num)
    (by rw [eval_huangSoCubic]; norm_num) (by rw [eval_huangSoCubic]; norm_num) (by norm_num)
    ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_ <;>
    (simp only [case4ErrI, case4ErrJ, case4ErrK, case4CoordErrBound, case4Denom]; norm_num)

/-! ### 4. Source discrepancy witnesses -/

/-- Discrepancy witness for `c_lit = ⟨-1, 14/25, -47/20 - 114/25, 0⟩` vs.
`⟨-1, 14/25, -47/20, -114/25⟩`: yields `B = 47.417053515625` and `C = 3.74295 ≠ 7.20855`. -/
theorem erratum_ex_5_6_c_unit_typo :
    let b : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩
    let c_lit : ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)] := ⟨-1, 14 / 25, -47 / 20 - 114 / 25, 0⟩
    quadParamA b c_lit = -2.16905 ∧ quadParamB b c_lit = 47.417053515625 ∧
      quadParamC b c_lit = 3.74295 ∧ quadParamC b c_lit ≠ 7.20855 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Parameter discrepancy witness for `b = ⟨0, 1, 1, 1⟩`, `c = ⟨0, -3, -4, 7⟩` in `ℍ[ℝ,-6,-9]`:
the true invariants are `A = 69 ≠ 528` and `C = 648 ≠ 2088`, whereas `b' = ⟨0, 1, 2, 3⟩` yields
`A = 528`, `B = 2844`, and `C = 2088`. -/
theorem erratum_ex_5_7b_printed_params :
    let b : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, 1, 1, 1⟩
    let b' : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, 1, 2, 3⟩
    let c : ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)] := ⟨0, -3, -4, 7⟩
    quadParamA b c = 69 ∧ quadParamC b c = 648 ∧
      quadParamA b c ≠ 528 ∧ quadParamC b c ≠ 2088 ∧
      quadParamA b' c = 528 ∧ quadParamB b' c = 2844 ∧ quadParamC b' c = 2088 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> norm_num

/-- Residual lower-bound witness: all nine numerical `x₁` approximations have strictly positive
reduced-norm residual `0.1 < normForm α 0 β (x₁ ^ 2 + b * x₁ + c)`, hence fail
`x₁ ^ 2 + b * x₁ + c = 0`. -/
theorem erratum_ex_5_4_to_5_8b_printed_residuals :
    0.1 < normForm (-1 : ℝ) 0 (-1 : ℝ) ((⟨-0.564033, 0.008853, 0.306465, -0.017904⟩ :
      ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ^ 2 +
      ⟨5, 6, 7, 8⟩ * ⟨-0.564033, 0.008853, 0.306465, -0.017904⟩ + ⟨2, 3, 4, 5⟩) ∧
    0.1 < normForm (-2 : ℝ) 0 (-3 : ℝ) ((⟨-0.593118, 0.012038, 0.168839, -0.004699⟩ :
      ℍ[ℝ,(-2 : ℝ),(-3 : ℝ)]) ^ 2 +
      ⟨5, 6, 7, 8⟩ * ⟨-0.593118, 0.012038, 0.168839, -0.004699⟩ + ⟨2, 3, 4, 5⟩) ∧
    0.1 < normForm (-1 : ℝ) 0 (-1 : ℝ) ((⟨0.988335, 0.435138, -0.199557, 0.624407⟩ :
      ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ^ 2 +
      ⟨2, 3, 4, 5⟩ * ⟨0.988335, 0.435138, -0.199557, 0.624407⟩ + ⟨4, -5, -6, -7⟩) ∧
    0.1 < normForm (-47 / 20 : ℝ) 0 (-100 : ℝ) ((⟨1.416406, 0.030602, -0.009466, 0.006083⟩ :
      ℍ[ℝ,(-47 / 20 : ℝ),(-100 : ℝ)]) ^ 2 +
      ⟨2, 3, 4, 5⟩ * ⟨1.416406, 0.030602, -0.009466, 0.006083⟩ + ⟨4, -5, -6, -7⟩) ∧
    0.1 < normForm (-1 : ℝ) 0 (-1 : ℝ) ((⟨1.117608, -0.251329, 0.667362, 1.505501⟩ :
      ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ^ 2 + ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩ *
      ⟨1.117608, -0.251329, 0.667362, 1.505501⟩ + ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩) ∧
    0.1 < normForm (-6 : ℝ) 0 (-17 / 2 : ℝ) ((⟨2.952866, -0.219073, 0.340546, 0.917961⟩ :
      ℍ[ℝ,(-6 : ℝ),(-17 / 2 : ℝ)]) ^ 2 + ⟨5 / 4, 1 / 5, -31 / 100, -69 / 100⟩ *
      ⟨2.952866, -0.219073, 0.340546, 0.917961⟩ + ⟨-1, 14 / 25, -47 / 20, -114 / 25⟩) ∧
    0.1 < normForm (-1 : ℝ) 0 (-1 : ℝ) ((⟨1.884453, 0.796552, 0.608748, -2.091566⟩ :
      ℍ[ℝ,(-1 : ℝ),(-1 : ℝ)]) ^ 2 +
      ⟨0, 1, 1, 1⟩ * ⟨1.884453, 0.796552, 0.608748, -2.091566⟩ + ⟨0, -3, -4, 7⟩) ∧
    0.1 < normForm (-6 : ℝ) 0 (-9 : ℝ) ((⟨1.959505, -0.537980, -1.973780, -3.017625⟩ :
      ℍ[ℝ,(-6 : ℝ),(-9 : ℝ)]) ^ 2 +
      ⟨0, 1, 1, 1⟩ * ⟨1.959505, -0.537980, -1.973780, -3.017625⟩ + ⟨0, -3, -4, 7⟩) ∧
    0.1 < normForm (-100 : ℝ) 0 (-100 : ℝ) ((⟨0.970418, -0.989912, -0.999903, -0.999995⟩ :
      ℍ[ℝ,(-100 : ℝ),(-100 : ℝ)]) ^ 2 +
      ⟨0, 1, 1, 1⟩ * ⟨0.970418, -0.989912, -0.999903, -0.999995⟩ + ⟨0, -1, 0, 1⟩) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [normForm_apply_coordinates]
     simp only [sq, re_add, imI_add, imJ_add, imK_add, re_mul, imI_mul, imJ_mul, imK_mul]
     norm_num)

end Papers.arxiv_2304_08930

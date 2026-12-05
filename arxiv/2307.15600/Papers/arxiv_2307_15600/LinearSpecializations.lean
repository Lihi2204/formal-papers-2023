module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.LinearMinimax

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Radical Specializations of Linear Minimax (`arXiv:2307.15600v1`)

Formalizes the closed-form radical formulas obtained by specializing `linearMinimaxC0`,
`linearMinimaxC1`, and `linearMinimaxEps` to optimal Fast Reciprocal Square Root (FRSR),
reciprocal approximation, and the second iteration of 2-iteration linear FRSR from Sections 7.2,
7.3, and 8.1 of Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*
(`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.linearMinimaxC0_frsr`,
  `Papers.arxiv_2307_15600.linearMinimaxC1_frsr`,
  `Papers.arxiv_2307_15600.linearMinimaxEps_frsr`: closed-form radical formulas for optimal
  linear FRSR ($b = 2$, $[3/4, 27/32]$).
- `Papers.arxiv_2307_15600.linearMinimaxC0_frcp`,
  `Papers.arxiv_2307_15600.linearMinimaxC1_frcp`,
  `Papers.arxiv_2307_15600.linearMinimaxEps_frcp`: closed-form rationalized $\sqrt{2}$ formulas
  for optimal linear reciprocal approximation ($b = 1$, $[\sqrt{2}/2, (3 + 2\sqrt{2})/8]$).
- `Papers.arxiv_2307_15600.linearMinimaxEps_two_iter_frsr`: closed-form second-iteration linear
  minimax relative error for 2-iteration FRSR on $[(1 - \epsilon_0)^2, (1 + \epsilon_0)^2]$.

## Source correspondence

- Section 7.2 (`linear_minimax.tex`, `\eqref{eq:c0-c1-eps-FRSR}`):
  `linearMinimaxC0_frsr`, `linearMinimaxC1_frsr`, `linearMinimaxEps_frsr`.
- Section 7.3 (`linear_minimax.tex`, lines 50–59): `linearMinimaxC0_frcp`,
  `linearMinimaxC1_frcp`, `linearMinimaxEps_frcp`.
- Section 8.1 (`multiple_iterations.tex`,
  lines 40–43): `linearMinimaxEps_two_iter_frsr`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Exact Radical Specializations: FRSR, Reciprocal, and 2-Iteration FRSR -/

private lemma rpow_half_eq_sqrt {x : ℝ} : x ^ (1 / (2 : ℝ)) = Real.sqrt x := by
  rw [Real.sqrt_eq_rpow]

private lemma rpow_one_add_half_eq_mul_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (1 + 1 / (2 : ℝ)) = x * Real.sqrt x := by
  rw [Real.rpow_add hx, Real.rpow_one, Real.sqrt_eq_rpow]

private lemma frsr_scaled_T_U_V :
    let k := 64 * (3 * Real.sqrt 2 - 4)
    0 < k ∧
      k * linearMinimaxT 2 (3 / 4) (27 / 32) = 6 * (27 * Real.sqrt 2 - 32) ∧
      k * linearMinimaxU 2 (3 / 4) (27 / 32) = Real.sqrt (10729 - 7242 * Real.sqrt 2) ∧
      k * linearMinimaxV 2 (3 / 4) (27 / 32) = 9 * Real.sqrt 6 := by
  intro k
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsqrt2_gt : 4 / 3 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsub_pos : 0 < 3 * Real.sqrt 2 - 4 := by linarith
  have hk_pos : 0 < k := by dsimp only [k]; positivity
  have hs1 : ((3 : ℝ) / 4) ^ (1 / (2 : ℝ)) = Real.sqrt 3 / 2 := by
    rw [rpow_half_eq_sqrt, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hs2 : ((27 : ℝ) / 32) ^ (1 / (2 : ℝ)) = 3 * Real.sqrt 2 * Real.sqrt 3 / 8 := by
    rw [rpow_half_eq_sqrt]
    refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)).mpr ?_
    calc (27 : ℝ) / 32
        = 9 * 2 * 3 / 64 := by norm_num
      _ = 9 * (Real.sqrt 2) ^ 2 * (Real.sqrt 3) ^ 2 / 64 := by rw [hsq2, hsq3]
      _ = (3 * Real.sqrt 2 * Real.sqrt 3 / 8) ^ 2 := by ring
  have hs_diff : ((27 : ℝ) / 32) ^ (1 / (2 : ℝ)) - ((3 : ℝ) / 4) ^ (1 / (2 : ℝ)) =
      Real.sqrt 3 / 8 * (3 * Real.sqrt 2 - 4) := by
    rw [hs1, hs2]; ring
  have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hT_val : linearMinimaxT 2 (3 / 4) (27 / 32) =
      3 * (27 * Real.sqrt 2 - 32) / (32 * (3 * Real.sqrt 2 - 4)) := by
    rw [linearMinimaxT_def]
    push_cast
    rw [rpow_one_add_half_eq_mul_sqrt (by norm_num), rpow_one_add_half_eq_mul_sqrt (by norm_num),
      ← rpow_half_eq_sqrt, ← rpow_half_eq_sqrt, hs_diff, hs1, hs2]
    field_simp [hsqrt3_pos.ne', hsub_pos.ne']
    ring
  have hkT : k * linearMinimaxT 2 (3 / 4) (27 / 32) = 6 * (27 * Real.sqrt 2 - 32) := by
    dsimp only [k]
    rw [hT_val]
    field_simp [hsub_pos.ne']
    ring
  have hT_div3 : linearMinimaxT 2 (3 / 4) (27 / 32) / ((2 : ℝ) + 1) =
      (17 + 6 * Real.sqrt 2) / 32 := by
    rw [hT_val]
    field_simp [hsub_pos.ne']
    nlinarith [hsq2]
  have hkU : k * linearMinimaxU 2 (3 / 4) (27 / 32) = Real.sqrt (10729 - 7242 * Real.sqrt 2) := by
    rw [linearMinimaxU_def]
    push_cast
    rw [hT_div3, rpow_one_add_half_eq_mul_sqrt (by positivity)]
    have hsqrt_m : Real.sqrt ((17 + 6 * Real.sqrt 2) / 32) =
        Real.sqrt (34 + 12 * Real.sqrt 2) / 8 := by
      have heq : (17 + 6 * Real.sqrt 2) / 32 = (34 + 12 * Real.sqrt 2) / 8 ^ 2 := by ring
      rw [heq, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
    rw [hsqrt_m]
    symm
    have hrhs_pos : 0 ≤ k * (2 * ((17 + 6 * Real.sqrt 2) / 32 *
        (Real.sqrt (34 + 12 * Real.sqrt 2) / 8))) := by positivity
    have hrad_nonneg : 0 ≤ 10729 - 7242 * Real.sqrt 2 := by
      have hlt : 7242 * Real.sqrt 2 < 10729 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10729),
          ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7242), ← Real.sqrt_mul (by norm_num)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      linarith
    refine (Real.sqrt_eq_iff_eq_sq hrad_nonneg hrhs_pos).mpr ?_
    have hsq34 : (Real.sqrt (34 + 12 * Real.sqrt 2)) ^ 2 = 34 + 12 * Real.sqrt 2 :=
      Real.sq_sqrt (by positivity)
    dsimp only [k]
    calc 10729 - 7242 * Real.sqrt 2
        = 10729 - 7242 * Real.sqrt 2 := rfl
      _ = (64 * (3 * Real.sqrt 2 - 4) *
            (2 * ((17 + 6 * Real.sqrt 2) / 32 * (Real.sqrt (34 + 12 * Real.sqrt 2) / 8)))) ^ 2 := by
          have hexp :
              (64 * (3 * Real.sqrt 2 - 4) *
                (2 * ((17 + 6 * Real.sqrt 2) / 32 *
                  (Real.sqrt (34 + 12 * Real.sqrt 2) / 8)))) ^ 2 =
                (3 * Real.sqrt 2 - 4) ^ 2 * (17 + 6 * Real.sqrt 2) ^ 2 *
                  (Real.sqrt (34 + 12 * Real.sqrt 2)) ^ 2 / 4 := by ring
          rw [hexp, hsq34]
          have hprod : (3 * Real.sqrt 2 - 4) * (17 + 6 * Real.sqrt 2) =
              27 * Real.sqrt 2 - 32 := by nlinarith [hsq2]
          have hprod_sq : (3 * Real.sqrt 2 - 4) ^ 2 * (17 + 6 * Real.sqrt 2) ^ 2 =
              (27 * Real.sqrt 2 - 32) ^ 2 := by rw [← mul_pow, hprod]
          rw [hprod_sq]
          have hstep1 : (27 * Real.sqrt 2 - 32) ^ 2 = 2482 - 1728 * Real.sqrt 2 := by
            nlinarith [hsq2]
          rw [hstep1]
          nlinarith [hsq2]
  have hkV : k * linearMinimaxV 2 (3 / 4) (27 / 32) = 9 * Real.sqrt 6 := by
    rw [linearMinimaxV_def]
    push_cast
    have hprod_s : ((3 : ℝ) / 4 * (27 / 32)) ^ (1 / (2 : ℝ)) = 9 * Real.sqrt 2 / 16 := by
      rw [Real.mul_rpow (by norm_num) (by norm_num), hs1, hs2]
      calc Real.sqrt 3 / 2 * (3 * Real.sqrt 2 * Real.sqrt 3 / 8)
          = 3 * (Real.sqrt 3) ^ 2 * Real.sqrt 2 / 16 := by ring
        _ = 9 * Real.sqrt 2 / 16 := by rw [hsq3]; ring
    have hsqrt6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.sqrt_mul (by norm_num)]
    dsimp only [k]
    rw [hprod_s, hs_diff, hsqrt6]
    field_simp [hsqrt3_pos.ne', hsub_pos.ne']
    nlinarith [hsq3]
  exact ⟨hk_pos, hkT, hkU, hkV⟩

/-- Exact closed-form constant coefficient $c_0$ for optimal FRSR ($b = 2$, $z_1 = 3/4$,
$z_2 = 27/32$). -/
theorem linearMinimaxC0_frsr :
    linearMinimaxC0 2 (3 / 4) (27 / 32) =
      12 * (27 * Real.sqrt 2 - 32) /
        (Real.sqrt (10729 - 7242 * Real.sqrt 2) + 9 * Real.sqrt 6) := by
  obtain ⟨hk, hkT, hkU, hkV⟩ := frsr_scaled_T_U_V
  rw [linearMinimaxC0_def, ← mul_div_mul_left _ _ hk.ne']
  rw [show 64 * (3 * Real.sqrt 2 - 4) * (2 * linearMinimaxT 2 (3 / 4) (27 / 32)) =
      2 * (64 * (3 * Real.sqrt 2 - 4) * linearMinimaxT 2 (3 / 4) (27 / 32)) by ring,
    mul_add, hkT, hkU, hkV]
  ring

/-- Exact closed-form linear coefficient $c_1$ for optimal FRSR ($b = 2$, $z_1 = 3/4$,
$z_2 = 27/32$). -/
theorem linearMinimaxC1_frsr :
    linearMinimaxC1 2 (3 / 4) (27 / 32) =
      128 * (4 - 3 * Real.sqrt 2) / (Real.sqrt (10729 - 7242 * Real.sqrt 2) + 9 * Real.sqrt 6) := by
  obtain ⟨hk, _, hkU, hkV⟩ := frsr_scaled_T_U_V
  rw [linearMinimaxC1_def, ← mul_div_mul_left _ _ hk.ne', mul_add, hkU, hkV]
  ring

/-- Exact closed-form minimax relative error $\epsilon$ for optimal FRSR ($b = 2$, $z_1 = 3/4$,
$z_2 = 27/32$). -/
theorem linearMinimaxEps_frsr :
    linearMinimaxEps 2 (3 / 4) (27 / 32) =
      (Real.sqrt (10729 - 7242 * Real.sqrt 2) - 9 * Real.sqrt 6) /
        (Real.sqrt (10729 - 7242 * Real.sqrt 2) + 9 * Real.sqrt 6) := by
  obtain ⟨hk, _, hkU, hkV⟩ := frsr_scaled_T_U_V
  rw [linearMinimaxEps_def, ← mul_div_mul_left _ _ hk.ne', mul_sub, mul_add, hkU, hkV]

private lemma frcp_T_U_V :
    let z₁ := Real.sqrt 2 / 2
    let z₂ := (3 + 2 * Real.sqrt 2) / 8
    linearMinimaxT 1 z₁ z₂ = (3 + 6 * Real.sqrt 2) / 8 ∧
      linearMinimaxU 1 z₁ z₂ = (81 + 36 * Real.sqrt 2) / 256 ∧
      linearMinimaxV 1 z₁ z₂ = (64 + 48 * Real.sqrt 2) / 256 := by
  intro z₁ z₂
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hz₁_pos : 0 < z₁ := by dsimp only [z₁]; positivity
  have hz₂_pos : 0 < z₂ := by dsimp only [z₂]; positivity
  have hz_diff_pos : 0 < z₂ - z₁ := by
    dsimp only [z₁, z₂]
    have hlt : 2 * Real.sqrt 2 < 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by nlinarith [hsq2]
      exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
    linarith
  have hT : linearMinimaxT 1 z₁ z₂ = (3 + 6 * Real.sqrt 2) / 8 := by
    rw [linearMinimaxT_def]
    norm_num
    have hsub : z₂ ^ 2 - z₁ ^ 2 = (z₂ - z₁) * (z₁ + z₂) := by ring
    rw [hsub, mul_div_cancel_left₀ _ hz_diff_pos.ne']
    dsimp only [z₁, z₂]; ring
  have hU : linearMinimaxU 1 z₁ z₂ = (81 + 36 * Real.sqrt 2) / 256 := by
    rw [linearMinimaxU_def, hT]
    norm_num
    nlinarith [hsq2]
  have hV : linearMinimaxV 1 z₁ z₂ = (64 + 48 * Real.sqrt 2) / 256 := by
    rw [linearMinimaxV_def]
    norm_num
    rw [mul_div_cancel_right₀ _ hz_diff_pos.ne']
    dsimp only [z₁, z₂]
    nlinarith [hsq2]
  exact ⟨hT, hU, hV⟩

/-- Exact closed-form constant coefficient $c_0$ for the reciprocal linear minimax approximation
($b = 1$, $z_1 = \sqrt{2} / 2$, $z_2 = (3 + 2\sqrt{2}) / 8$). -/
theorem linearMinimaxC0_frcp :
    linearMinimaxC0 1 (Real.sqrt 2 / 2) ((3 + 2 * Real.sqrt 2) / 8) =
      192 / 6913 * (206 * Real.sqrt 2 - 191) := by
  obtain ⟨hT, hU, hV⟩ := frcp_T_U_V
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < (81 + 36 * Real.sqrt 2) / 256 + (64 + 48 * Real.sqrt 2) / 256 := by
    positivity
  rw [linearMinimaxC0_def, hT, hU, hV, div_eq_iff hden_pos.ne']
  nlinarith [hsq2]

/-- Exact closed-form linear coefficient $c_1$ for the reciprocal linear minimax approximation
($b = 1$, $z_1 = \sqrt{2} / 2$, $z_2 = (3 + 2\sqrt{2}) / 8$). -/
theorem linearMinimaxC1_frcp :
    linearMinimaxC1 1 (Real.sqrt 2 / 2) ((3 + 2 * Real.sqrt 2) / 8) =
      512 / 6913 * (84 * Real.sqrt 2 - 145) := by
  obtain ⟨_, hU, hV⟩ := frcp_T_U_V
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < (81 + 36 * Real.sqrt 2) / 256 + (64 + 48 * Real.sqrt 2) / 256 := by
    positivity
  rw [linearMinimaxC1_def, hU, hV, div_eq_iff hden_pos.ne']
  nlinarith [hsq2]

/-- Exact closed-form minimax relative error $\epsilon$ for the reciprocal linear minimax
approximation ($b = 1$, $z_1 = \sqrt{2} / 2$, $z_2 = (3 + 2\sqrt{2}) / 8$). -/
theorem linearMinimaxEps_frcp :
    linearMinimaxEps 1 (Real.sqrt 2 / 2) ((3 + 2 * Real.sqrt 2) / 8) =
      1 / 6913 * (4481 - 3168 * Real.sqrt 2) := by
  obtain ⟨_, hU, hV⟩ := frcp_T_U_V
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hden_pos : (0 : ℝ) < (81 + 36 * Real.sqrt 2) / 256 + (64 + 48 * Real.sqrt 2) / 256 := by
    positivity
  rw [linearMinimaxEps_def, hU, hV, div_eq_iff hden_pos.ne']
  nlinarith [hsq2]

/-- Exact closed-form second-iteration linear minimax error for 2-iteration FRSR ($b = 2$) on
$[(1 - \epsilon_0)^2, (1 + \epsilon_0)^2]$ for $0 < \epsilon_0 < 1$. -/
theorem linearMinimaxEps_two_iter_frsr {ε₀ : ℝ} (hε₀ : ε₀ ∈ Set.Ioo 0 1) :
    linearMinimaxEps 2 ((1 - ε₀) ^ 2) ((1 + ε₀) ^ 2) =
      ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) - 1 + ε₀ ^ 2) /
        ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) + 1 - ε₀ ^ 2) := by
  obtain ⟨h0, h1⟩ := hε₀
  have hm_pos : 0 < 1 - ε₀ := by linarith
  have hp_pos : 0 < 1 + ε₀ := by linarith
  have hs1 : ((1 - ε₀) ^ 2) ^ (1 / (2 : ℝ)) = 1 - ε₀ := by
    rw [rpow_half_eq_sqrt, Real.sqrt_sq hm_pos.le]
  have hs2 : ((1 + ε₀) ^ 2) ^ (1 / (2 : ℝ)) = 1 + ε₀ := by
    rw [rpow_half_eq_sqrt, Real.sqrt_sq hp_pos.le]
  have hs1_3 : ((1 - ε₀) ^ 2) ^ (1 + 1 / (2 : ℝ)) = (1 - ε₀) ^ 3 := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, hs1]; ring
  have hs2_3 : ((1 + ε₀) ^ 2) ^ (1 + 1 / (2 : ℝ)) = (1 + ε₀) ^ 3 := by
    rw [Real.rpow_add (by positivity), Real.rpow_one, hs2]; ring
  have hT : linearMinimaxT 2 ((1 - ε₀) ^ 2) ((1 + ε₀) ^ 2) = 3 + ε₀ ^ 2 := by
    rw [linearMinimaxT_def]
    have h12 : (1 : ℝ) / (2 : ℕ) = 1 / 2 := by norm_num
    rw [h12, hs1, hs2, hs1_3, hs2_3]
    field_simp [h0.ne']
    ring
  have hU : linearMinimaxU 2 ((1 - ε₀) ^ 2) ((1 + ε₀) ^ 2) =
      2 * (1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) := by
    rw [linearMinimaxU_def, hT]
    push_cast
    have hdiv : (3 + ε₀ ^ 2) / (2 + 1) = 1 + ε₀ ^ 2 / 3 := by ring
    have hexp : (1 : ℝ) + 1 / 2 = (3 : ℝ) / 2 := by norm_num
    rw [hdiv, hexp]
  have hV : linearMinimaxV 2 ((1 - ε₀) ^ 2) ((1 + ε₀) ^ 2) = 2 * (1 - ε₀ ^ 2) := by
    rw [linearMinimaxV_def]
    norm_num [Real.mul_rpow (by positivity : (0 : ℝ) ≤ (1 - ε₀) ^ 2)
        (by positivity : (0 : ℝ) ≤ (1 + ε₀) ^ 2), hs1, hs2]
    field_simp [h0.ne']
    ring
  rw [linearMinimaxEps_def, hU, hV]
  have hnum : 2 * (1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) - 2 * (1 - ε₀ ^ 2) =
      2 * ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) - 1 + ε₀ ^ 2) := by ring
  have hden : 2 * (1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) + 2 * (1 - ε₀ ^ 2) =
      2 * ((1 + ε₀ ^ 2 / 3) ^ ((3 : ℝ) / 2) + 1 - ε₀ ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

end

end Papers.arxiv_2307_15600

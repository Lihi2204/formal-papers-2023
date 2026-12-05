module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.MollifierContour

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.DirichletPower
import Mathlib.Analysis.Convex.Jensen
import Papers.arxiv_2310_04544.PerronContour
import Papers.arxiv_2310_04544.ShortPerron

/-!
# Dirichlet Polynomial Powering and Halász Mean-Value Bound (`\eqref{eq:3.12}`–`\eqref{eq:3.16}`)

Formalizes the Dirichlet-polynomial powering and Halász mean-value steps in Section 3 of
János Pintz, *"A remark on density theorems for Riemann's zeta-function"* (`arXiv:2310.04544v1`):

- `exists_dyadic_power_exponent`: chooses an integer power `h ≥ 2` such that `W ≤ U^h` and
  `U^h ≤ max (U^2) (W^{3/2})` with `h ≤ log W / log U + 2`.
- `exists_dyadic_power_large_sum` (`\eqref{eq:3.12}`): raises the dyadic mollified sum on
  `(U, min Y₁ (2U)]` to the `h`-th power via `RiemannZeta.dirichletPow`, applies Jensen's
  inequality and dyadic subdivision on `(U^h, (2U)^h]` to find `M ∈ [U^h, (2U)^h]` with
  `K / (h * (4(L + 4))^h) ≤ ∑_{ρ ∈ S} ‖∑_{M < m ≤ 2M} b_h^*(m) m^{-ρ}‖`, and bounds
  `∑_{M < m ≤ 2M} ‖b_h^*(m)‖^2` via `RiemannZeta.sum_norm_sq_dirichletPow_le`.
- `halasz_cauchy_schwarz_pair_bound` (`\eqref{eq:3.13}`–`\eqref{eq:3.15}`): introduces unimodular
  phases `φ_j`, interchanges summation, and applies Cauchy–Schwarz to reduce the squared linear
  sum over `S` to the `L²`-norm of `b_h^*(m) m^{-1/2}` times the double sum over `(ρ, ν) ∈ S²`.
- `sum_inv_abs_im_sub_le`: harmonic bound
  `∑_{ν ∈ S \ {ρ}} 1 / |ρ.im - ν.im| ≤ 2 * (1 + log(2T + 1))`
  for `1`-separated ordinates in `[-T, T]`.
- `halasz_mean_value_separated` (`\eqref{eq:3.15}`–`\eqref{eq:3.16}`): separates diagonal
  (`ν = ρ`) and off-diagonal (`ν ≠ ρ`) contributions to bound `(V_tot)^2`.
-/

open scoped Real Topology
open Complex Filter Finset

namespace Papers.arxiv_2310_04544

/-! ### Section 1: Choice of Dirichlet Power Exponent `h` -/

/-- Choice of integer exponent `h ≥ 2` (`\eqref{eq:3.12}`): given `2 ≤ U` and `2 ≤ W`, there exists
`h : ℕ` with `2 ≤ h` such that `W ≤ U ^ h`, `U ^ h ≤ max (U ^ 2) (W ^ (3 / 2 : ℝ))`, and
`(h : ℝ) ≤ Real.log W / Real.log U + 2`. -/
public theorem exists_dyadic_power_exponent {U W : ℝ} (hU : 2 ≤ U) (hW : 2 ≤ W) :
    ∃ h : ℕ, 2 ≤ h ∧ W ≤ U ^ h ∧ U ^ h ≤ max (U ^ 2) (W ^ (3 / 2 : ℝ)) ∧
      (h : ℝ) ≤ Real.log W / Real.log U + 2 := by
  have hU_pos : 0 < U := by linarith
  have hW_pos : 0 < W := by linarith
  have hlogU_pos : 0 < Real.log U := Real.log_pos (by linarith)
  have hlogW_pos : 0 < Real.log W := Real.log_pos (by linarith)
  by_cases hW_le : W ≤ U ^ 2
  · refine ⟨2, le_rfl, hW_le, ?_, ?_⟩
    · norm_cast; exact le_max_left _ _
    · push_cast
      have : 0 ≤ Real.log W / Real.log U := div_nonneg hlogW_pos.le hlogU_pos.le
      linarith
  · push Not at hW_le
    set q : ℝ := Real.log W / Real.log U
    have hq_ge2 : 2 ≤ q := by
      rw [le_div_iff₀ hlogU_pos]
      have hlog_lt := Real.log_lt_log (by positivity) hW_le
      rw [Real.log_pow] at hlog_lt
      push_cast at hlog_lt
      linarith
    set h : ℕ := Nat.floor q + 1
    have hh_ge3 : 3 ≤ h := by
      have : 2 ≤ Nat.floor q := Nat.le_floor hq_ge2
      omega
    have hh_le_real : (h : ℝ) ≤ q + 2 := by
      have : (Nat.floor q : ℝ) ≤ q := Nat.floor_le (by linarith)
      dsimp only [h]; push_cast; linarith
    have hq_lt_h : q < (h : ℝ) := by
      dsimp only [h]; push_cast; exact Nat.lt_floor_add_one q
    have hW_le_Uh : W ≤ U ^ h := by
      have hlog_le : Real.log W ≤ (h : ℝ) * Real.log U := by
        rw [div_lt_iff₀ hlogU_pos] at hq_lt_h
        linarith
      calc W = Real.exp (Real.log W) := (Real.exp_log hW_pos).symm
        _ ≤ Real.exp ((h : ℝ) * Real.log U) := Real.exp_le_exp.mpr hlog_le
        _ = U ^ h := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hU_pos, mul_comm]
    have hUh1_le_W : U ^ (h - 1) ≤ W := by
      have hh1_le : ((h - 1 : ℕ) : ℝ) ≤ q := by
        have : h - 1 = Nat.floor q := by omega
        rw [this]
        exact Nat.floor_le (by linarith)
      have hlog_le : ((h - 1 : ℕ) : ℝ) * Real.log U ≤ Real.log W := by
        rwa [le_div_iff₀ hlogU_pos] at hh1_le
      calc U ^ (h - 1) = Real.exp (((h - 1 : ℕ) : ℝ) * Real.log U) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hU_pos, mul_comm]
        _ ≤ Real.exp (Real.log W) := Real.exp_le_exp.mpr hlog_le
        _ = W := Real.exp_log hW_pos
    have hU_le_W_half : U ≤ W ^ (1 / 2 : ℝ) := by
      have hsq : U ^ 2 ≤ (W ^ (1 / 2 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast (W ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hW_pos.le]
        norm_num
        exact hW_le.le
      nlinarith [Real.rpow_pos_of_pos hW_pos (1 / 2 : ℝ)]
    have hUh_le_W32 : U ^ h ≤ W ^ (3 / 2 : ℝ) := by
      have hh_split : h = (h - 1) + 1 := by omega
      calc U ^ h = U ^ (h - 1) * U := by
            conv_lhs => rw [hh_split, pow_succ]
        _ ≤ W * W ^ (1 / 2 : ℝ) :=
            mul_le_mul hUh1_le_W hU_le_W_half hU_pos.le hW_pos.le
        _ = W ^ (1 : ℝ) * W ^ (1 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = W ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add hW_pos]; congr 1; norm_num
    exact ⟨h, by omega, hW_le_Uh, hUh_le_W32.trans (le_max_right _ _), hh_le_real⟩

/-! ### Section 2: `h`-th Powering and Dyadic Reduction (`\eqref{eq:3.12}`) -/

/-- `h`-th powering of the dyadic mollified polynomial (`\eqref{eq:3.12}`): given `U` (`1 ≤ U`) and
a set `S` of points with `K / (4 * (L + 4)) ≤ ∑_{ρ ∈ S} ‖∑_{U < n ≤ min Y₁ (2U)} a_n f(n) n^{-ρ}‖`,
there exist `M ∈ [U^h, (2U)^h]` and coefficients `b_star = dirichletPow a_star h` such that:
1. `K / (h * (4 * (L + 4))^h) ≤ ∑_{ρ ∈ S} ‖∑_{M < m ≤ 2M} b_star m * m^{-ρ}‖`, and
2. `∑_{M < m ≤ 2M} ‖b_star m‖^2 ≤ (C_f * L * (1 + log L))^{2h} * 2M * (1 + log(2M))^{4h^2 - 1}`. -/
public theorem exists_dyadic_power_large_sum {X U Y₁_nat h : ℕ}
    (_hX : 1 ≤ X) (hU : 1 ≤ U) (hh : 1 ≤ h)
    {L lam C_f : ℝ} (hL : 2 ≤ L) (hCf_pos : 0 < C_f)
    (hf_bd : ∀ n : ℕ, 1 ≤ n →
      ‖gaussianPerronWeight L lam n‖ ≤ C_f * L * (1 + Real.log L))
    {S : Finset ℂ} (hS : S.Nonempty)
    (hdyad : (S.card : ℝ) / (4 * (L + 4)) ≤
      ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (min Y₁_nat (2 * U)),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖) :
    ∃ (M : ℕ) (b_star : ℕ → ℂ), U ^ h ≤ M ∧ M ≤ (2 * U) ^ h ∧
      (S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h) ≤
        ∑ ρ ∈ S, ‖∑ m ∈ Finset.Ioc M (2 * M), b_star m * (m : ℂ) ^ (-ρ)‖ ∧
      ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 ≤
        (C_f * L * (1 + Real.log L)) ^ (2 * h) * (2 * M : ℝ) *
          (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1) := by
  have hlogL_pos : 0 < Real.log L := Real.log_pos (by linarith)
  set F_max : ℝ := C_f * L * (1 + Real.log L)
  have hF_pos : 0 < F_max := by positivity
  have hF_ne : (F_max : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hF_pos.ne'
  let a_star : ℕ → ℂ := fun n ↦
    if n ∈ Finset.Ioc U (min Y₁_nat (2 * U)) then
      mollifierCoeff X n * gaussianPerronWeight L lam n
    else 0
  let a_normed : ℕ → ℂ := fun n ↦ a_star n / (F_max : ℂ)
  let b_star : ℕ → ℂ := fun m ↦ (F_max : ℂ) ^ h * RiemannZeta.dirichletPow a_normed h m
  have ha_supp : ∀ n : ℕ, n ∉ Finset.Ioc U (2 * U) → a_star n = 0 := by
    intro n hn
    dsimp only [a_star]
    by_cases hmem : n ∈ Finset.Ioc U (min Y₁_nat (2 * U))
    · exfalso
      rw [Finset.mem_Ioc] at hmem hn
      exact hn ⟨hmem.1, le_trans hmem.2 (min_le_right _ _)⟩
    · simp [hmem]
  have ha_norm : ∀ n : ℕ, ‖a_star n‖ ≤ F_max * (RiemannZeta.iterDivCount 2 n : ℝ) := by
    intro n
    dsimp only [a_star]
    split_ifs with hmem
    · rw [Finset.mem_Ioc] at hmem
      have hn1 : 1 ≤ n := by omega
      rw [norm_mul, mul_comm]
      exact mul_le_mul (hf_bd n hn1) (norm_mollifierCoeff_le_iterDivCount X n)
        (norm_nonneg _) hF_pos.le
    · rw [norm_zero]; positivity
  -- Rewrite the single-scale sum using `a_star` supported on `Ioc U (2 * U)`
  have hsum_astar : ∀ ρ : ℂ,
      (∑ n ∈ Finset.Ioc U (min Y₁_nat (2 * U)),
        mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n) =
      ∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ) := by
    intro ρ
    have hsub : Finset.Ioc U (min Y₁_nat (2 * U)) ⊆ Finset.Ioc U (2 * U) := by
      intro n hn
      rw [Finset.mem_Ioc] at hn ⊢
      exact ⟨hn.1, le_trans hn.2 (min_le_right _ _)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [a_star, hn, ↓reduceIte]
      ring
    · intro n _ hnot
      rw [mul_eq_zero]
      left
      simp only [a_star]
      split_ifs
      rfl
  -- Apply Jensen's inequality for `x ↦ x ^ h` on `[0, ∞)`
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hjensen : (S.card : ℝ) / (4 * (L + 4)) ^ h ≤
      ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ h := by
    have hconv := (convexOn_pow h).map_sum_le
      (t := S) (w := fun _ : ℂ ↦ (S.card : ℝ)⁻¹)
      (p := fun ρ : ℂ ↦ ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖)
      (fun _ _ ↦ by positivity)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne'])
      (fun _ _ ↦ Set.mem_Ici.mpr (norm_nonneg _))
    simp only [smul_eq_mul, ← Finset.mul_sum, mul_pow] at hconv
    have hpow_le : ((S.card : ℝ) / (4 * (L + 4))) ^ h ≤
        (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h := by
      refine pow_le_pow_left₀ (by positivity) ?_ h
      calc (S.card : ℝ) / (4 * (L + 4))
          ≤ ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (min Y₁_nat (2 * U)),
              mollifierCoeff X n * (n : ℂ) ^ (-ρ) * gaussianPerronWeight L lam n‖ :=
            hdyad
        _ = ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ :=
            Finset.sum_congr rfl fun ρ _ ↦ by rw [hsum_astar ρ]
    have hinv_pow : ((S.card : ℝ)⁻¹) ^ h * (S.card : ℝ) ^ h = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hcard_pos.ne', one_pow]
    have hmul_card : (S.card : ℝ) ^ h *
        (((S.card : ℝ)⁻¹) ^ h *
          (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h) ≤
        (S.card : ℝ) ^ h *
        ((S.card : ℝ)⁻¹ *
          ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ h) :=
      mul_le_mul_of_nonneg_left hconv (by positivity)
    have hleft_eq : (S.card : ℝ) ^ h *
        (((S.card : ℝ)⁻¹) ^ h *
          (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h) =
        (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h := by
      calc (S.card : ℝ) ^ h *
            (((S.card : ℝ)⁻¹) ^ h *
              (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h)
          = (((S.card : ℝ)⁻¹) ^ h * (S.card : ℝ) ^ h) *
              (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h := by ring
        _ = (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖) ^ h := by
            rw [hinv_pow, one_mul]
    have hright_eq : (S.card : ℝ) ^ h *
        ((S.card : ℝ)⁻¹ *
          ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ h) =
        (S.card : ℝ) ^ (h - 1) *
          ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ h := by
      have hh_split : h = (h - 1) + 1 := by omega
      conv_lhs => rw [hh_split, pow_succ]
      conv_rhs => rw [hh_split]
      calc ((S.card : ℝ) ^ (h - 1) * (S.card : ℝ)) *
            ((S.card : ℝ)⁻¹ *
              ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ (h - 1 + 1))
          = (S.card : ℝ) ^ (h - 1) * ((S.card : ℝ) * (S.card : ℝ)⁻¹) *
              ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ (h - 1 + 1) := by
              ring
        _ = (S.card : ℝ) ^ (h - 1) *
              ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ (h - 1 + 1) := by
            rw [mul_inv_cancel₀ hcard_pos.ne', mul_one]
    have hdiv_pow : ((S.card : ℝ) / (4 * (L + 4))) ^ h =
        (S.card : ℝ) ^ (h - 1) * ((S.card : ℝ) / (4 * (L + 4)) ^ h) := by
      have hh_split : h = (h - 1) + 1 := by omega
      have hcard_pow : (S.card : ℝ) ^ h = (S.card : ℝ) ^ (h - 1) * (S.card : ℝ) := by
        conv_lhs => rw [hh_split, pow_succ]
      calc ((S.card : ℝ) / (4 * (L + 4))) ^ h
          = (S.card : ℝ) ^ h / (4 * (L + 4)) ^ h := div_pow _ _ _
        _ = ((S.card : ℝ) ^ (h - 1) * (S.card : ℝ)) / (4 * (L + 4)) ^ h := by rw [hcard_pow]
        _ = (S.card : ℝ) ^ (h - 1) * ((S.card : ℝ) / (4 * (L + 4)) ^ h) := by ring
    have hfinal : (S.card : ℝ) ^ (h - 1) * ((S.card : ℝ) / (4 * (L + 4)) ^ h) ≤
        (S.card : ℝ) ^ (h - 1) *
          ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)‖ ^ h := by
      linarith
    exact le_of_mul_le_mul_left hfinal (by positivity)
  -- Rewrite `‖∑ a_star n n^{-ρ}‖ ^ h = ‖∑_{Ioc (U^h) ((2U)^h)} b_star m m^{-ρ}‖`
  have han_supp : ∀ n : ℕ, n ∉ Finset.Ioc U (2 * U) → a_normed n = 0 := by
    intro n hn
    dsimp only [a_normed]
    rw [ha_supp n hn, zero_div]
  have hpow_sum : (S.card : ℝ) / (4 * (L + 4)) ^ h ≤
      ∑ ρ ∈ S, ‖∑ m ∈ Finset.Ioc (U ^ h) ((2 * U) ^ h), b_star m * (m : ℂ) ^ (-ρ)‖ := by
    refine hjensen.trans (Finset.sum_le_sum fun ρ _ ↦ ?_)
    have hscale : ∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ) =
        (F_max : ℂ) * ∑ n ∈ Finset.Ioc U (2 * U), a_normed n * (n : ℂ) ^ (-ρ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [a_normed]
      field_simp [hF_ne]
    have hpow_eq : (∑ n ∈ Finset.Ioc U (2 * U), a_star n * (n : ℂ) ^ (-ρ)) ^ h =
        ∑ m ∈ Finset.Ioc (U ^ h) ((2 * U) ^ h), b_star m * (m : ℂ) ^ (-ρ) := by
      rw [hscale, mul_pow, RiemannZeta.dirichletPow_eval han_supp hh ρ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [b_star]
      ring
    rw [← norm_pow, hpow_eq]
  -- Split `Finset.Ioc (U ^ h) ((2 * U) ^ h)` into `h` dyadic intervals
  -- `Ioc (2^r * U^h) (2^(r+1) * U^h)`
  let Mr : ℕ → ℕ := fun r ↦ 2 ^ r * U ^ h
  let Jr : ℕ → Finset ℕ := fun r ↦ Finset.Ioc (Mr r) (2 * Mr r)
  have hdisj : ∀ r₁ r₂ : ℕ, r₁ ≠ r₂ → Disjoint (Jr r₁) (Jr r₂) := by
    intro r₁ r₂ hne
    rw [Finset.disjoint_left]
    intro m hm1 hm2
    rw [Finset.mem_Ioc] at hm1 hm2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 * Mr r₁ ≤ Mr r₂ := by
        dsimp only [Mr]
        have hpow : 2 ^ (r₁ + 1) ≤ 2 ^ r₂ := Nat.pow_le_pow_right (by omega) hlt
        calc 2 * (2 ^ r₁ * U ^ h) = 2 ^ (r₁ + 1) * U ^ h := by rw [pow_succ]; ring
          _ ≤ 2 ^ r₂ * U ^ h := Nat.mul_le_mul_right _ hpow
      omega
    · have : 2 * Mr r₂ ≤ Mr r₁ := by
        dsimp only [Mr]
        have hpow : 2 ^ (r₂ + 1) ≤ 2 ^ r₁ := Nat.pow_le_pow_right (by omega) hgt
        calc 2 * (2 ^ r₂ * U ^ h) = 2 ^ (r₂ + 1) * U ^ h := by rw [pow_succ]; ring
          _ ≤ 2 ^ r₁ * U ^ h := Nat.mul_le_mul_right _ hpow
      omega
  have hcover : Finset.Ioc (U ^ h) ((2 * U) ^ h) = (Finset.range h).biUnion Jr := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range, Jr]
    have hUh_pos : 0 < U ^ h := Nat.pow_pos hU
    have h2Uh_eq : (2 * U) ^ h = 2 ^ h * U ^ h := mul_pow 2 U h
    constructor
    · rintro ⟨hlo, hhi⟩
      rw [h2Uh_eq] at hhi
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hUh_rpos : (0 : ℝ) < (U ^ h : ℕ) := Nat.cast_pos.mpr hUh_pos
      have hm1_rpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiv_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) :=
        (one_le_div hUh_rpos).mpr (Nat.cast_le.mpr (by omega))
      set r : ℕ := Nat.floor (Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ)) / Real.log 2)
      have hr_le : (r : ℝ) ≤ Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ)) / Real.log 2 :=
        Nat.floor_le (div_nonneg (Real.log_nonneg hdiv_ge1) hlog2_pos.le)
      have hr_lt : Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ)) / Real.log 2 < (r : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hr_lt_h : r < h := by
        by_contra hge
        push Not at hge
        have h2h_le : (2 : ℝ) ^ h ≤ ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) := by
          have hh_le : (h : ℝ) ≤ Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ)) / Real.log 2 :=
            (Nat.cast_le.mpr hge).trans hr_le
          rw [le_div_iff₀ hlog2_pos] at hh_le
          calc (2 : ℝ) ^ h = Real.exp ((h : ℝ) * Real.log 2) := by
                rw [← Real.rpow_natCast (2 : ℝ) h, Real.rpow_def_of_pos zero_lt_two, mul_comm]
            _ ≤ Real.exp (Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ))) := Real.exp_le_exp.mpr hh_le
            _ = ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) := Real.exp_log (div_pos hm1_rpos hUh_rpos)
        rw [le_div_iff₀ hUh_rpos] at h2h_le
        have hnat : 2 ^ h * U ^ h ≤ m - 1 := by exact_mod_cast h2h_le
        omega
      have h2r_le : (2 : ℝ) ^ r ≤ ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) := by
        rw [le_div_iff₀ hlog2_pos] at hr_le
        calc (2 : ℝ) ^ r = Real.exp ((r : ℝ) * Real.log 2) := by
              rw [← Real.rpow_natCast (2 : ℝ) r, Real.rpow_def_of_pos zero_lt_two, mul_comm]
          _ ≤ Real.exp (Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ))) := Real.exp_le_exp.mpr hr_le
          _ = ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) := Real.exp_log (div_pos hm1_rpos hUh_rpos)
      have h2r1_gt : ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ) < (2 : ℝ) ^ (r + 1) := by
        rw [div_lt_iff₀ hlog2_pos] at hr_lt
        calc ((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ)
            = Real.exp (Real.log (((m - 1 : ℕ) : ℝ) / (U ^ h : ℕ))) :=
              (Real.exp_log (div_pos hm1_rpos hUh_rpos)).symm
          _ < Real.exp (((r : ℝ) + 1) * Real.log 2) := Real.exp_lt_exp.mpr hr_lt
          _ = (2 : ℝ) ^ (r + 1) := by
              rw [← Real.rpow_natCast (2 : ℝ) (r + 1), Real.rpow_def_of_pos zero_lt_two, mul_comm]
              push_cast; rfl
      refine ⟨r, hr_lt_h, ?_, ?_⟩
      · have hnat : Mr r ≤ m - 1 := by
          rw [le_div_iff₀ hUh_rpos] at h2r_le
          dsimp only [Mr]; exact_mod_cast h2r_le
        omega
      · have hnat : m - 1 < 2 * Mr r := by
          have h2r1_gt' : ((m - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (r + 1) * (U ^ h : ℝ) := by
            rw [div_lt_iff₀ hUh_rpos] at h2r1_gt
            simpa using h2r1_gt
          have : ((m - 1 : ℕ) : ℝ) < (2 * Mr r : ℕ) := by
            dsimp only [Mr]; push_cast
            linarith [show (2 : ℝ) ^ (r + 1) * (U ^ h : ℝ) = 2 * ((2 : ℝ) ^ r * (U ^ h : ℝ)) by
              rw [pow_succ]; ring]
          exact Nat.cast_lt.mp this
        omega
    · rintro ⟨r, hr_lt, hlo, hhi⟩
      have hMr_ge : U ^ h ≤ Mr r := by
        dsimp only [Mr]; exact Nat.le_mul_of_pos_left (U ^ h) (Nat.two_pow_pos r)
      have hMr_le : 2 * Mr r ≤ (2 * U) ^ h := by
        rw [h2Uh_eq]
        dsimp only [Mr]
        have hpow : 2 ^ (r + 1) ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 * (2 ^ r * U ^ h) = 2 ^ (r + 1) * U ^ h := by rw [pow_succ]; ring
          _ ≤ 2 ^ h * U ^ h := Nat.mul_le_mul_right _ hpow
      exact ⟨by omega, by omega⟩
  have hsum_blocks : (S.card : ℝ) / (4 * (L + 4)) ^ h ≤
      ∑ r ∈ Finset.range h, ∑ ρ ∈ S, ‖∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖ := by
    calc (S.card : ℝ) / (4 * (L + 4)) ^ h
        ≤ ∑ ρ ∈ S, ‖∑ m ∈ Finset.Ioc (U ^ h) ((2 * U) ^ h), b_star m * (m : ℂ) ^ (-ρ)‖ :=
          hpow_sum
      _ = ∑ ρ ∈ S, ‖∑ r ∈ Finset.range h, ∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖ := by
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [hcover, Finset.sum_biUnion (fun r₁ _ r₂ _ hne ↦ hdisj r₁ r₂ hne)]
      _ ≤ ∑ ρ ∈ S, ∑ r ∈ Finset.range h, ‖∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖ :=
          Finset.sum_le_sum fun ρ _ ↦ norm_sum_le _ _
      _ = ∑ r ∈ Finset.range h, ∑ ρ ∈ S, ‖∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖ :=
          Finset.sum_comm
  have hne_h : (Finset.range h).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨r_max, hr_max_mem, hr_max_ge⟩ := Finset.exists_max_image
    (Finset.range h) (fun r ↦ ∑ ρ ∈ S, ‖∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖) hne_h
  rw [Finset.mem_range] at hr_max_mem
  set M : ℕ := Mr r_max
  have hM_ge : U ^ h ≤ M := by
    dsimp only [M, Mr]; exact Nat.le_mul_of_pos_left (U ^ h) (Nat.two_pow_pos r_max)
  have hM_le : M ≤ (2 * U) ^ h := by
    rw [mul_pow 2 U h]
    dsimp only [M, Mr]
    have hpow : 2 ^ r_max ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.mul_le_mul_right _ hpow
  have hM_pos : 1 ≤ M := le_trans (Nat.one_le_pow h U hU) hM_ge
  have hM_lb : (S.card : ℝ) / ((h : ℝ) * (4 * (L + 4)) ^ h) ≤
      ∑ ρ ∈ S, ‖∑ m ∈ Finset.Ioc M (2 * M), b_star m * (m : ℂ) ^ (-ρ)‖ := by
    set B_max : ℝ := ∑ ρ ∈ S, ‖∑ m ∈ Jr r_max, b_star m * (m : ℂ) ^ (-ρ)‖
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr (by omega)
    have htot : (S.card : ℝ) / (4 * (L + 4)) ^ h ≤ (h : ℝ) * B_max := by
      calc (S.card : ℝ) / (4 * (L + 4)) ^ h
          ≤ ∑ r ∈ Finset.range h, ∑ ρ ∈ S, ‖∑ m ∈ Jr r, b_star m * (m : ℂ) ^ (-ρ)‖ := hsum_blocks
        _ ≤ ∑ _r ∈ Finset.range h, B_max :=
            Finset.sum_le_sum fun r hr ↦ hr_max_ge r hr
        _ = (h : ℝ) * B_max := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_le_iff₀ (by positivity)]
    have htot' : (S.card : ℝ) ≤ (h : ℝ) * B_max * (4 * (L + 4)) ^ h := by
      rwa [div_le_iff₀ (by positivity)] at htot
    dsimp only [B_max, Jr, M] at htot' ⊢
    linarith
  -- Bound `∑_{m ∈ Ioc M (2M)} ‖b_star m‖^2` via `RiemannZeta.sum_norm_sq_dirichletPow_le`
  have han_bd : ∀ n : ℕ, ‖a_normed n‖ ≤ (RiemannZeta.iterDivCount 2 n : ℝ) := by
    intro n
    dsimp only [a_normed]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF_pos, div_le_iff₀ hF_pos]
    simpa [mul_comm] using ha_norm n
  have hL2_bd : ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 ≤
      F_max ^ (2 * h) * (2 * M : ℝ) * (1 + Real.log (2 * M : ℝ)) ^ (4 * h ^ 2 - 1) := by
    have heq_sum : ∑ m ∈ Finset.Ioc M (2 * M), ‖b_star m‖ ^ 2 =
        F_max ^ (2 * h) *
          ∑ m ∈ Finset.Ioc M (2 * M), ‖RiemannZeta.dirichletPow a_normed h m‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [b_star]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hF_pos, mul_pow,
        ← pow_mul, mul_comm h 2]
    rw [heq_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (RiemannZeta.sum_norm_sq_dirichletPow_le han_bd hh hM_pos) (by positivity)
  exact ⟨M, b_star, hM_ge, hM_le, hM_lb, hL2_bd⟩

/-! ### Section 3: Halász Cauchy–Schwarz and Diagonal/Off-Diagonal Separation
(`\eqref{eq:3.13}`–`\eqref{eq:3.16}`) -/

/-- Halász Cauchy–Schwarz pair reduction (`\eqref{eq:3.13}`–`\eqref{eq:3.15}`): introducing
unimodular phases `φ_ρ` (`‖φ_ρ‖ = 1`) and applying Cauchy–Schwarz on `Ioc M (2 * M)` yields
`(∑_{ρ ∈ S} ‖∑_{M < n ≤ 2M} b_n n^{-ρ}‖)^2 ≤
  (∑_{M < n ≤ 2M} ‖b_n‖^2 / n) *
    ∑_{ρ, ν ∈ S} ‖∑_{M < n ≤ 2M} n^{-1 + (1 - ρ.re) + (1 - ν.re) + i(ν.im - ρ.im)}‖`. -/
public theorem halasz_cauchy_schwarz_pair_bound {M : ℕ} (_hM : 1 ≤ M)
    (b : ℕ → ℂ) (S : Finset ℂ) :
    (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)‖) ^ 2 ≤
      (∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 / (n : ℝ)) *
        ∑ ρ ∈ S, ∑ ν ∈ S,
          ‖∑ n ∈ Finset.Ioc M (2 * M),
            (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
              (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ := by
  let Z : ℂ → ℂ := fun ρ ↦ ∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)
  let φ : ℂ → ℂ := fun ρ ↦ if Z ρ = 0 then 1 else ((‖Z ρ‖ : ℝ) : ℂ) / Z ρ
  have hφ_norm : ∀ ρ : ℂ, ‖φ ρ‖ = 1 := by
    intro ρ
    dsimp only [φ]
    split_ifs with hZ
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hZ)]
  have hφ_mul : ∀ ρ : ℂ, φ ρ * Z ρ = ((‖Z ρ‖ : ℝ) : ℂ) := by
    intro ρ
    dsimp only [φ]
    split_ifs with hZ
    · simp [hZ]
    · exact div_mul_cancel₀ _ hZ
  have hsum_Z_eq : ‖∑ ρ ∈ S, φ ρ * Z ρ‖ = ∑ ρ ∈ S, ‖Z ρ‖ := by
    have heq : ∑ ρ ∈ S, φ ρ * Z ρ = ((∑ ρ ∈ S, ‖Z ρ‖ : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl fun ρ _ ↦ hφ_mul ρ
    rw [heq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
  -- Interchange summation over `ρ ∈ S` and `n ∈ Finset.Ioc M (2 * M)`
  let u : ℕ → ℂ := fun n ↦ b n * (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  let v : ℕ → ℂ := fun n ↦ ∑ ρ ∈ S, φ ρ * (n : ℂ) ^ (-ρ + (1 / 2 : ℂ))
  have hswap : ∑ ρ ∈ S, φ ρ * Z ρ = ∑ n ∈ Finset.Ioc M (2 * M), u n * v n := by
    dsimp only [Z, u, v]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hhalf_cpow : (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = (n : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [Complex.ofReal_cpow hn_pos.le, Complex.ofReal_natCast, Complex.ofReal_neg]
      norm_num
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [hhalf_cpow]
    calc φ ρ * (b n * (n : ℂ) ^ (-ρ))
        = φ ρ * (b n * ((n : ℂ) ^ (-(1 / 2 : ℂ) + (-ρ + (1 / 2 : ℂ))))) := by
            congr 3; ring
      _ = φ ρ * (b n * ((n : ℂ) ^ (-(1 / 2 : ℂ)) * (n : ℂ) ^ (-ρ + (1 / 2 : ℂ)))) := by
            rw [Complex.cpow_add _ _ hn_ne]
      _ = b n * (n : ℂ) ^ (-(1 / 2 : ℂ)) * (φ ρ * (n : ℂ) ^ (-ρ + (1 / 2 : ℂ))) := by ring
  -- Apply Cauchy–Schwarz on `Finset.Ioc M (2 * M)`
  have hcs : (∑ ρ ∈ S, ‖Z ρ‖) ^ 2 ≤
      (∑ n ∈ Finset.Ioc M (2 * M), ‖u n‖ ^ 2) * (∑ n ∈ Finset.Ioc M (2 * M), ‖v n‖ ^ 2) := by
    rw [← hsum_Z_eq, hswap]
    have htri : ‖∑ n ∈ Finset.Ioc M (2 * M), u n * v n‖ ≤
        ∑ n ∈ Finset.Ioc M (2 * M), ‖u n‖ * ‖v n‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
      rw [norm_mul]
    calc ‖∑ n ∈ Finset.Ioc M (2 * M), u n * v n‖ ^ 2
        ≤ (∑ n ∈ Finset.Ioc M (2 * M), ‖u n‖ * ‖v n‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (∑ n ∈ Finset.Ioc M (2 * M), ‖u n‖ ^ 2) * (∑ n ∈ Finset.Ioc M (2 * M), ‖v n‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- Simplify the first factor `∑ ‖u n‖ ^ 2 = ∑ ‖b n‖ ^ 2 / n`
  have hu_sum : ∑ n ∈ Finset.Ioc M (2 * M), ‖u n‖ ^ 2 =
      ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 / (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _), mul_pow,
      ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le]
    norm_num
    rw [Real.rpow_neg_one, div_eq_mul_inv]
  -- Expand and bound the second factor `∑ ‖v n‖ ^ 2`
  have hv_sum : ∑ n ∈ Finset.Ioc M (2 * M), ‖v n‖ ^ 2 ≤
      ∑ ρ ∈ S, ∑ ν ∈ S,
        ‖∑ n ∈ Finset.Ioc M (2 * M),
          (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
            (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ := by
    have hv_pt : ∀ n ∈ Finset.Ioc M (2 * M),
        ‖v n‖ ^ 2 =
          (∑ ρ ∈ S, ∑ ν ∈ S, (φ ρ * star (φ ν)) *
            (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
              (((ν.im - ρ.im : ℝ) : ℂ) * I))).re := by
      intro n hn
      rw [Finset.mem_Ioc] at hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hconj_cpow : ∀ z : ℂ, star ((n : ℂ) ^ z) = (n : ℂ) ^ (star z) := by
        intro z
        rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
        change starRingEnd ℂ (Complex.exp _) = Complex.exp _
        rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal]
        rfl
      have hre_normSq : ‖v n‖ ^ 2 = (v n * star (v n)).re := by
        have h1 : (v n * star (v n)).re = Complex.normSq (v n) := by
          simp [Complex.mul_conj, Complex.normSq_apply]
        rw [h1, Complex.normSq_eq_norm_sq]
      rw [hre_normSq]
      congr 1
      dsimp only [v]
      rw [star_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [star_mul, hconj_cpow]
      have hexp_eq : (-ρ + (1 / 2 : ℂ)) + star (-ν + (1 / 2 : ℂ)) =
          -(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
            (((ν.im - ρ.im : ℝ) : ℂ) * I) := by
        apply Complex.ext
        · simp; ring
        · simp; ring
      calc φ ρ * (n : ℂ) ^ (-ρ + (1 / 2 : ℂ)) *
            ((n : ℂ) ^ star (-ν + (1 / 2 : ℂ)) * star (φ ν))
          = φ ρ * star (φ ν) *
              ((n : ℂ) ^ (-ρ + (1 / 2 : ℂ)) * (n : ℂ) ^ star (-ν + (1 / 2 : ℂ))) := by ring
        _ = φ ρ * star (φ ν) *
              (n : ℂ) ^ ((-ρ + (1 / 2 : ℂ)) + star (-ν + (1 / 2 : ℂ))) := by
            rw [← Complex.cpow_add _ _ hn_ne]
        _ = φ ρ * star (φ ν) *
              (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                (((ν.im - ρ.im : ℝ) : ℂ) * I)) := by rw [hexp_eq]
    calc ∑ n ∈ Finset.Ioc M (2 * M), ‖v n‖ ^ 2
        = ∑ n ∈ Finset.Ioc M (2 * M),
            (∑ ρ ∈ S, ∑ ν ∈ S, (φ ρ * star (φ ν)) *
              (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                (((ν.im - ρ.im : ℝ) : ℂ) * I))).re :=
          Finset.sum_congr rfl hv_pt
      _ = (∑ ρ ∈ S, ∑ ν ∈ S, (φ ρ * star (φ ν)) *
            ∑ n ∈ Finset.Ioc M (2 * M),
              (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                (((ν.im - ρ.im : ℝ) : ℂ) * I))).re := by
          rw [← Complex.re_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [Finset.mul_sum]
      _ ≤ ‖∑ ρ ∈ S, ∑ ν ∈ S, (φ ρ * star (φ ν)) *
            ∑ n ∈ Finset.Ioc M (2 * M),
              (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ ρ ∈ S, ∑ ν ∈ S,
            ‖(φ ρ * star (φ ν)) *
              ∑ n ∈ Finset.Ioc M (2 * M),
                (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                  (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ ↦ norm_sum_le _ _)
      _ = ∑ ρ ∈ S, ∑ ν ∈ S,
            ‖∑ n ∈ Finset.Ioc M (2 * M),
              (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
                (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ := by
          refine Finset.sum_congr rfl fun ρ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
          rw [norm_mul, norm_mul, norm_star, hφ_norm ρ, hφ_norm ν, mul_one, one_mul]
  rw [hu_sum] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left hv_sum
    (Finset.sum_nonneg fun _ _ ↦ by positivity))

/-- Harmonic spacing sum (`\eqref{eq:3.15}`): for a finite set `S ⊂ ℂ` with `1`-separated
ordinates in `[-T, T]` (`2 ≤ T`), for every `ρ ∈ S`,
`∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im| ≤ 2 * (1 + Real.log (2 * T + 1))`. -/
public theorem sum_inv_abs_im_sub_le {T : ℝ} (hT : 2 ≤ T) {S : Finset ℂ}
    (him_bd : ∀ ρ ∈ S, |ρ.im| ≤ T)
    (hsep : ∀ ρ ∈ S, ∀ ν ∈ S, ρ ≠ ν → 1 ≤ |ρ.im - ν.im|)
    {ρ : ℂ} (hρ : ρ ∈ S) :
    ∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im| ≤ 2 * (1 + Real.log (2 * T + 1)) := by
  let S_up : Finset ℂ := (S.erase ρ).filter (fun ν ↦ ρ.im < ν.im)
  let S_dn : Finset ℂ := (S.erase ρ).filter (fun ν ↦ ν.im < ρ.im)
  have hpart : S.erase ρ = S_up ∪ S_dn := by
    ext ν
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, S_up, S_dn]
    constructor
    · rintro ⟨hne, hν⟩
      have h1 := hsep ρ hρ ν hν (Ne.symm hne)
      rcases lt_trichotomy ρ.im ν.im with hlt | heq | hgt
      · exact Or.inl ⟨⟨hne, hν⟩, hlt⟩
      · rw [heq, sub_self, abs_zero] at h1; linarith
      · exact Or.inr ⟨⟨hne, hν⟩, hgt⟩
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  have hdisj : Disjoint S_up S_dn := by
    rw [Finset.disjoint_left]
    intro ν h1 h2
    simp only [Finset.mem_filter, S_up, S_dn] at h1 h2
    linarith [h1.2, h2.2]
  set N_im : ℕ := Nat.floor (2 * T) + 1
  have hN_pos : 1 ≤ N_im := by omega
  have hside : ∀ (T_side : Finset ℂ) (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      (∀ ν ∈ T_side, ν ∈ S ∧ 1 ≤ sgn * (ν.im - ρ.im)) →
      ∑ ν ∈ T_side, 1 / |ρ.im - ν.im| ≤ 1 + Real.log (2 * T + 1) := by
    intro T_side sgn hsgn hT_side
    let buck : ℂ → ℕ := fun ν ↦ Nat.floor (sgn * (ν.im - ρ.im))
    have hmaps : ∀ ν ∈ T_side, buck ν ∈ Finset.Icc 1 N_im := by
      intro ν hν
      obtain ⟨hνS, hge1⟩ := hT_side ν hν
      rw [Finset.mem_Icc]
      refine ⟨Nat.le_floor (by exact_mod_cast hge1), ?_⟩
      have hle_2T : sgn * (ν.im - ρ.im) ≤ 2 * T := by
        have h1 := abs_le.mp (him_bd ν hνS)
        have h2 := abs_le.mp (him_bd ρ hρ)
        rcases hsgn with rfl | rfl <;> linarith
      have hfloor_le : Nat.floor (sgn * (ν.im - ρ.im)) ≤ Nat.floor (2 * T) :=
        Nat.floor_mono hle_2T
      change Nat.floor (sgn * (ν.im - ρ.im)) ≤ N_im
      omega
    have hinj : Set.InjOn buck (T_side : Set ℂ) := by
      intro ν₁ hν₁ ν₂ hν₂ heq
      by_contra hne
      obtain ⟨hν₁S, hge1⟩ := hT_side ν₁ hν₁
      obtain ⟨hν₂S, hge2⟩ := hT_side ν₂ hν₂
      have hk_le1 : (buck ν₁ : ℝ) ≤ sgn * (ν₁.im - ρ.im) :=
        Nat.floor_le (by linarith)
      have hk_lt1 : sgn * (ν₁.im - ρ.im) < (buck ν₁ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hk_le2 : (buck ν₂ : ℝ) ≤ sgn * (ν₂.im - ρ.im) :=
        Nat.floor_le (by linarith)
      have hk_lt2 : sgn * (ν₂.im - ρ.im) < (buck ν₂ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      rw [heq] at hk_le1 hk_lt1
      have hdiff_lt : |ν₁.im - ν₂.im| < 1 := by
        rw [abs_lt]
        rcases hsgn with rfl | rfl <;> constructor <;> linarith
      have hsep12 := hsep ν₁ hν₁S ν₂ hν₂S hne
      linarith
    calc ∑ ν ∈ T_side, 1 / |ρ.im - ν.im|
        ≤ ∑ ν ∈ T_side, (1 : ℝ) / (buck ν : ℝ) := by
          refine Finset.sum_le_sum fun ν hν ↦ ?_
          obtain ⟨_, hge1⟩ := hT_side ν hν
          have hk_pos : (0 : ℝ) < (buck ν : ℝ) :=
            Nat.cast_pos.mpr (Nat.le_floor (by exact_mod_cast hge1))
          have hk_le : (buck ν : ℝ) ≤ |ρ.im - ν.im| := by
            have h1 : (buck ν : ℝ) ≤ sgn * (ν.im - ρ.im) := Nat.floor_le (by linarith)
            rcases hsgn with rfl | rfl
            · have : |ρ.im - ν.im| = ν.im - ρ.im := by
                rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith
            · have : |ρ.im - ν.im| = ρ.im - ν.im := abs_of_nonneg (by linarith)
              linarith
          exact one_div_le_one_div_of_le hk_pos hk_le
      _ = ∑ k ∈ T_side.image buck, (1 : ℝ) / (k : ℝ) :=
          (Finset.sum_image (f := fun k : ℕ ↦ (1 : ℝ) / (k : ℝ))
            (fun x hx y hy h ↦ hinj hx hy h)).symm
      _ ≤ ∑ k ∈ Finset.Icc 1 N_im, (1 : ℝ) / (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ ↦ by positivity)
      _ ≤ 1 + Real.log (N_im : ℝ) := RiemannZeta.harmonic_sum_le_one_add_log N_im hN_pos
      _ ≤ 1 + Real.log (2 * T + 1) := by
          have hN_le : (N_im : ℝ) ≤ 2 * T + 1 := by
            have : (Nat.floor (2 * T) : ℝ) ≤ 2 * T := Nat.floor_le (by linarith)
            dsimp only [N_im]; push_cast; linarith
          gcongr
  rw [hpart, Finset.sum_union hdisj]
  have hup := hside S_up 1 (Or.inl rfl) fun ν hν ↦ by
    simp only [Finset.mem_filter, Finset.mem_erase, S_up] at hν
    have habs : |ρ.im - ν.im| = ν.im - ρ.im := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hν.2)]
    exact ⟨hν.1.2, by linarith [hsep ρ hρ ν hν.1.2 (Ne.symm hν.1.1)]⟩
  have hdn := hside S_dn (-1) (Or.inr rfl) fun ν hν ↦ by
    simp only [Finset.mem_filter, Finset.mem_erase, S_dn] at hν
    have habs : |ρ.im - ν.im| = ρ.im - ν.im := abs_of_pos (sub_pos.mpr hν.2)
    exact ⟨hν.1.2, by linarith [hsep ρ hρ ν hν.1.2 (Ne.symm hν.1.1)]⟩
  linarith only [hup, hdn]

/-- Diagonal term bound (`\eqref{eq:3.15}`): for `M ≥ 1`, `0 ≤ η ≤ 1/2`, and `1 - η ≤ ρ.re ≤ 1`,
`‖∑ n ∈ Finset.Ioc M (2 * M), (n : ℂ) ^ (-(1 : ℂ) + ((2 * (1 - ρ.re) : ℝ) : ℂ))‖ ≤
  (2 * M : ℝ) ^ (2 * η)`. -/
public theorem norm_diagonal_halasz_sum_le {M : ℕ} (hM : 1 ≤ M) {η : ℝ} (hη0 : 0 ≤ η)
    {ρ : ℂ} (hρ_lo : 1 - η ≤ ρ.re) (_hρ_hi : ρ.re ≤ 1) :
    ‖∑ n ∈ Finset.Ioc M (2 * M),
      (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ρ.re) : ℝ) : ℂ) +
        (((ρ.im - ρ.im : ℝ) : ℂ) * I))‖ ≤ (2 * M : ℝ) ^ (2 * η) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Ioc M (2 * M),
        ‖(n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ρ.re) : ℝ) : ℂ) +
          (((ρ.im - ρ.im : ℝ) : ℂ) * I))‖
      ≤ ∑ _n ∈ Finset.Ioc M (2 * M), (2 * M : ℝ) ^ (2 * η) / (M : ℝ) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        rw [Finset.mem_Ioc] at hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (by omega)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
        have hre : (-(1 : ℂ) + (((1 - ρ.re) + (1 - ρ.re) : ℝ) : ℂ) +
            (((ρ.im - ρ.im : ℝ) : ℂ) * I)).re = 2 * (1 - ρ.re) - 1 := by
          simp; ring
        rw [hre, sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_neg_one, ← div_eq_mul_inv]
        have hnum : (n : ℝ) ^ (2 * (1 - ρ.re)) ≤ (2 * M : ℝ) ^ (2 * η) := by
          calc (n : ℝ) ^ (2 * (1 - ρ.re))
              ≤ (n : ℝ) ^ (2 * η) :=
                Real.rpow_le_rpow_of_exponent_le hn_ge1 (by linarith)
            _ ≤ (2 * M : ℝ) ^ (2 * η) :=
                Real.rpow_le_rpow hn_pos.le (by exact_mod_cast hn.2) (by linarith)
        exact div_le_div₀ (by positivity) hnum hM_pos (Nat.cast_le.mpr hn.1.le)
    _ = (2 * M : ℝ) ^ (2 * η) := by
        rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
        have hcard : 2 * M - M = M := by omega
        rw [hcard, mul_div_cancel₀ _ hM_pos.ne']

/-- Off-diagonal pair bound (`\eqref{eq:3.15}`): for `ρ ≠ ν` with `1 ≤ |ρ.im - ν.im| ≤ 2 * T`,
`1 - η ≤ ρ.re, ν.re ≤ 1`, and `0 ≤ α < 1 - 2 * η`, combines `perron_contour_bound_short`
(`M ≤ 2 * T`) and `norm_sum_Ioc_cpow_neg_le_of_ge` (`2 * T < M`, Remark `\eqref{eq:3.6}`). -/
public theorem norm_off_diagonal_halasz_sum_le :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ {α η T μ_α ε₂ C_μ : ℝ},
      0 ≤ α → α < 1 - 2 * η → 0 ≤ η → η ≤ 1 / 2 → 2 ≤ T →
      0 ≤ μ_α → μ_α ≤ 1 / 2 → 0 < ε₂ → ε₂ ≤ 1 / 4 → 1 ≤ C_μ →
      (∀ τ : ℝ, 1 ≤ |τ| → ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * |τ| ^ (μ_α + ε₂)) →
      ∀ {ρ ν : ℂ}, 1 - η ≤ ρ.re → ρ.re ≤ 1 → 1 - η ≤ ν.re → ν.re ≤ 1 →
        1 ≤ |ρ.im - ν.im| → |ρ.im - ν.im| ≤ 2 * T →
        ‖∑ n ∈ Finset.Ioc M (2 * M),
          (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
            (((ν.im - ρ.im : ℝ) : ℂ) * I))‖ ≤
          C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
            ((2 * M : ℝ) ^ (2 * η) / |ρ.im - ν.im| +
              (M : ℝ) ^ (2 * η - (1 - α)) *
                C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
  obtain ⟨C_short, hC_short, hshort⟩ := perron_contour_bound_short
  refine ⟨C_short + 60, by positivity, ?_⟩
  intro M hM α η T μ_α ε₂ C_μ hα0 hα2η hη0 hη_half hT2 hμα0 hμα_half hε₂0 hε₂_qtr hC_μ hζ_bd
    ρ ν hρ_lo hρ_hi hν_lo hν_hi him_lo him_hi
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1a_pos : 0 < 1 - α := by linarith
  have h1a_le1 : 1 - α ≤ 1 := by linarith
  have h1_le_1a : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1a_pos).mpr h1a_le1
  have h12η_pos : 0 < 1 - 2 * η - α := by linarith
  have h12η_le1 : 1 - 2 * η - α ≤ 1 := by linarith
  have h1_le_12η : 1 ≤ (1 - 2 * η - α)⁻¹ := (one_le_inv₀ h12η_pos).mpr h12η_le1
  set δ : ℝ := (1 - ρ.re) + (1 - ν.re)
  have hδ0 : 0 ≤ δ := by dsimp only [δ]; linarith
  have hδ_le_2η : δ ≤ 2 * η := by dsimp only [δ]; linarith
  have hδ_le1 : δ ≤ 1 := by linarith
  set γ : ℝ := ρ.im - ν.im
  have hγ_pos : 0 < |γ| := by linarith
  set s₀ : ℂ := ((1 - δ : ℝ) : ℂ) + (γ : ℂ) * I
  have hs₀_re : s₀.re = 1 - δ := by simp [s₀]
  have hs₀_im : s₀.im = γ := by simp [s₀]
  have hsum_eq : ∑ n ∈ Finset.Ioc M (2 * M),
      (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
        (((ν.im - ρ.im : ℝ) : ℂ) * I)) =
      ∑ n ∈ Finset.Ioc M (2 * M), (n : ℂ) ^ (-s₀) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    congr 1
    apply Complex.ext
    · simp [s₀, δ]; ring
    · simp [s₀, γ]
  rw [hsum_eq]
  have h2M_ge2 : (2 : ℝ) ≤ (2 * M : ℝ) := by
    have : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM; linarith
  have hM_pow_2M : (M : ℝ) ^ δ ≤ (2 * M : ℝ) ^ (2 * η) := by
    calc (M : ℝ) ^ δ ≤ (2 * M : ℝ) ^ δ :=
          Real.rpow_le_rpow hM_pos.le (by linarith) hδ0
      _ ≤ (2 * M : ℝ) ^ (2 * η) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hδ_le_2η
  by_cases hMT : (M : ℝ) ≤ 2 * T
  · have hs₀_gt_α : α < s₀.re := by rw [hs₀_re]; linarith
    have hs₀_le1 : s₀.re ≤ 1 := by rw [hs₀_re]; linarith
    have hinv_anti : (s₀.re - α)⁻¹ ≤ (1 - 2 * η - α)⁻¹ :=
      inv_anti₀ h12η_pos (by rw [hs₀_re]; linarith)
    have hM_pow_neg : (M : ℝ) ^ (α - s₀.re) ≤ (M : ℝ) ^ (2 * η - (1 - α)) :=
      Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by rw [hs₀_re]; linarith)
    have h1_sub_s0 : 1 - s₀.re = δ := by rw [hs₀_re]; ring
    have hshort_app := hshort hM hα0 hs₀_gt_α hs₀_le1 hMT hT2 hμα0 hμα_half hε₂0 hε₂_qtr hC_μ
      hζ_bd (s := s₀) rfl (by rw [hs₀_im]; exact him_lo) (by rw [hs₀_im]; exact him_hi)
    rw [h1_sub_s0, hs₀_im] at hshort_app
    have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    refine hshort_app.trans ?_
    gcongr
    linarith
  · push Not at hMT
    have habel_app := norm_sum_Ioc_cpow_neg_le_of_ge hM le_rfl (by omega) le_rfl
      (by rw [hs₀_re]; linarith) (by rw [hs₀_re]; linarith)
      (by rw [hs₀_im]; exact him_lo) (by rw [hs₀_im]; exact him_hi) hMT.le
    have h1_sub_s0 : 1 - s₀.re = δ := by rw [hs₀_re]; ring
    rw [h1_sub_s0, hs₀_im] at habel_app
    have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
    have hterm2_nn : 0 ≤ (M : ℝ) ^ (2 * η - (1 - α)) * C_μ * (2 * T) ^ (μ_α + ε₂) *
        (1 + Real.log (2 * T)) := by positivity
    calc ‖∑ n ∈ Finset.Ioc M (2 * M), (n : ℂ) ^ (-s₀)‖
        ≤ 60 * (M : ℝ) ^ δ / |γ| := habel_app
      _ = 60 * ((M : ℝ) ^ δ / |γ|) := by ring
      _ ≤ (C_short + 60) * ((2 * M : ℝ) ^ (2 * η) / |γ|) := by
          gcongr
          linarith
      _ = (C_short + 60) * 1 * 1 * ((2 * M : ℝ) ^ (2 * η) / |γ| + 0) := by ring
      _ ≤ (C_short + 60) * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
            ((2 * M : ℝ) ^ (2 * η) / |γ| +
              (M : ℝ) ^ (2 * η - (1 - α)) * C_μ * (2 * T) ^ (μ_α + ε₂) *
                (1 + Real.log (2 * T))) := by
          gcongr

/-- Combined Halász mean-value inequality (`\eqref{eq:3.15}`–`\eqref{eq:3.16}`): for a finite set
`S` of `1`-separated points in `[1 - η, 1] × [-T, T]` (`0 ≤ η ≤ 1/2`, `2 ≤ T`) satisfying
`V_tot ≤ ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)‖`, bounds `V_tot ^ 2`
in terms of `∑_{M < n ≤ 2M} ‖b n‖ ^ 2 / M` and diagonal plus off-diagonal sums. -/
public theorem halasz_mean_value_separated :
    ∃ C_off : ℝ, 0 < C_off ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ {α η T μ_α ε₂ C_μ V_tot : ℝ},
      0 ≤ α → α < 1 - 2 * η → 0 ≤ η → η ≤ 1 / 2 → 2 ≤ T →
      0 ≤ μ_α → μ_α ≤ 1 / 2 → 0 < ε₂ → ε₂ ≤ 1 / 4 → 1 ≤ C_μ → 0 ≤ V_tot →
      (∀ τ : ℝ, 1 ≤ |τ| → ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * |τ| ^ (μ_α + ε₂)) →
      ∀ {b : ℕ → ℂ} {S : Finset ℂ},
        (∀ ρ ∈ S, 1 - η ≤ ρ.re ∧ ρ.re ≤ 1 ∧ |ρ.im| ≤ T) →
        (∀ ρ ∈ S, ∀ ν ∈ S, ρ ≠ ν → 1 ≤ |ρ.im - ν.im|) →
        V_tot ≤ ∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)‖ →
        V_tot ^ 2 ≤
          ((∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2) / (M : ℝ)) *
            ((S.card : ℝ) * (2 * M : ℝ) ^ (2 * η) +
              C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                ((S.card : ℝ) * (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                  (S.card : ℝ) ^ 2 * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)))) := by
  obtain ⟨C_off, hC_off, hoff⟩ := norm_off_diagonal_halasz_sum_le
  refine ⟨C_off, hC_off, ?_⟩
  intro M hM α η T μ_α ε₂ C_μ V_tot hα0 hα2η hη0 hη_half hT2 hμα0 hμα_half hε₂0 hε₂_qtr
    hC_μ hV0 hζ_bd b S hS_box hS_sep hV_le
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1a_pos : 0 < 1 - α := by linarith
  have h12η_pos : 0 < 1 - 2 * η - α := by linarith
  have hlogT1_nn : 0 ≤ Real.log (2 * T + 1) := Real.log_nonneg (by linarith)
  have hlog2T_nn : 0 ≤ Real.log (2 * T) := Real.log_nonneg (by linarith)
  have hcs := halasz_cauchy_schwarz_pair_bound hM b S
  have hV_sq : V_tot ^ 2 ≤
      (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)‖) ^ 2 :=
    pow_le_pow_left₀ hV0 hV_le 2
  have hl2_le : ∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 / (n : ℝ) ≤
      (∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2) / (M : ℝ) := by
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [Finset.mem_Ioc] at hn
    exact div_le_div_of_nonneg_left (sq_nonneg _) hM_pos (Nat.cast_le.mpr hn.1.le)
  let pairTerm : ℂ → ℂ → ℝ := fun ρ ν ↦
    ‖∑ n ∈ Finset.Ioc M (2 * M),
      (n : ℂ) ^ (-(1 : ℂ) + (((1 - ρ.re) + (1 - ν.re) : ℝ) : ℂ) +
        (((ν.im - ρ.im : ℝ) : ℂ) * I))‖
  have hpair_sum : ∑ ρ ∈ S, ∑ ν ∈ S, pairTerm ρ ν ≤
      (S.card : ℝ) * (2 * M : ℝ) ^ (2 * η) +
        C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
          ((S.card : ℝ) * (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
            (S.card : ℝ) ^ 2 * (M : ℝ) ^ (2 * η - (1 - α)) *
              C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
    have hsplit_inner : ∀ ρ ∈ S,
        ∑ ν ∈ S, pairTerm ρ ν =
          pairTerm ρ ρ + ∑ ν ∈ S.erase ρ, pairTerm ρ ν := by
      intro ρ hρ
      exact (Finset.add_sum_erase S (pairTerm ρ) hρ).symm
    have hinner_bd : ∀ ρ ∈ S,
        ∑ ν ∈ S, pairTerm ρ ν ≤
          (2 * M : ℝ) ^ (2 * η) +
            C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
              ((2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                  C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
      intro ρ hρ
      rw [hsplit_inner ρ hρ]
      obtain ⟨hρ_lo, hρ_hi, hρ_im⟩ := hS_box ρ hρ
      have hdiag := norm_diagonal_halasz_sum_le hM hη0 hρ_lo hρ_hi
      have hoff_sum : ∑ ν ∈ S.erase ρ, pairTerm ρ ν ≤
          C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
            ((2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
              (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
        calc ∑ ν ∈ S.erase ρ, pairTerm ρ ν
            ≤ ∑ ν ∈ S.erase ρ,
                C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                  ((2 * M : ℝ) ^ (2 * η) / |ρ.im - ν.im| +
                    (M : ℝ) ^ (2 * η - (1 - α)) *
                      C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
              refine Finset.sum_le_sum fun ν hν ↦ ?_
              rw [Finset.mem_erase] at hν
              obtain ⟨hν_lo, hν_hi, hν_im⟩ := hS_box ν hν.2
              have him_lo := hS_sep ρ hρ ν hν.2 (Ne.symm hν.1)
              have him_hi : |ρ.im - ν.im| ≤ 2 * T := by
                calc |ρ.im - ν.im| ≤ |ρ.im| + |ν.im| := abs_sub _ _
                  _ ≤ T + T := add_le_add hρ_im hν_im
                  _ = 2 * T := by ring
              exact hoff hM hα0 hα2η hη0 hη_half hT2 hμα0 hμα_half hε₂0 hε₂_qtr hC_μ hζ_bd
                hρ_lo hρ_hi hν_lo hν_hi him_lo him_hi
          _ = C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                ((2 * M : ℝ) ^ (2 * η) * (∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im|) +
                  ((S.erase ρ).card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
              rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
              have hdiv_eq : ∑ ν ∈ S.erase ρ, (2 * M : ℝ) ^ (2 * η) / |ρ.im - ν.im| =
                  (2 * M : ℝ) ^ (2 * η) * ∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im| := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun _ _ ↦ by rw [div_eq_mul_inv, one_div]
              rw [hdiv_eq]
              ring
          _ ≤ C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                ((2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                  (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
              have hharm := sum_inv_abs_im_sub_le hT2
                (fun z hz ↦ (hS_box z hz).2.2) hS_sep hρ
              have herase_le : ((S.erase ρ).card : ℝ) ≤ (S.card : ℝ) := by
                exact_mod_cast Finset.card_erase_le
              have hmul1 : (2 * M : ℝ) ^ (2 * η) * (∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im|) ≤
                  (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) := by
                calc (2 * M : ℝ) ^ (2 * η) * (∑ ν ∈ S.erase ρ, 1 / |ρ.im - ν.im|)
                    ≤ (2 * M : ℝ) ^ (2 * η) * (2 * (1 + Real.log (2 * T + 1))) := by gcongr
                  _ = (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) := by ring
              have hmul2 : ((S.erase ρ).card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                  C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)) ≤
                  (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)) := by gcongr
              gcongr
      exact add_le_add hdiag hoff_sum
    calc ∑ ρ ∈ S, ∑ ν ∈ S, pairTerm ρ ν
        ≤ ∑ _ρ ∈ S,
            ((2 * M : ℝ) ^ (2 * η) +
              C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                ((2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                  (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)))) :=
          Finset.sum_le_sum hinner_bd
      _ = (S.card : ℝ) *
            ((2 * M : ℝ) ^ (2 * η) +
              C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
                ((2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                  (S.card : ℝ) * (M : ℝ) ^ (2 * η - (1 - α)) *
                    C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (S.card : ℝ) * (2 * M : ℝ) ^ (2 * η) +
            C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
              ((S.card : ℝ) * (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                (S.card : ℝ) ^ 2 * (M : ℝ) ^ (2 * η - (1 - α)) *
                  C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by ring
  calc V_tot ^ 2
      ≤ (∑ ρ ∈ S, ‖∑ n ∈ Finset.Ioc M (2 * M), b n * (n : ℂ) ^ (-ρ)‖) ^ 2 := hV_sq
    _ ≤ (∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2 / (n : ℝ)) *
          ∑ ρ ∈ S, ∑ ν ∈ S, pairTerm ρ ν := hcs
    _ ≤ ((∑ n ∈ Finset.Ioc M (2 * M), ‖b n‖ ^ 2) / (M : ℝ)) *
          ((S.card : ℝ) * (2 * M : ℝ) ^ (2 * η) +
            C_off * (1 - α)⁻¹ * (1 - 2 * η - α)⁻¹ *
              ((S.card : ℝ) * (2 * (1 + Real.log (2 * T + 1))) * (2 * M : ℝ) ^ (2 * η) +
                (S.card : ℝ) ^ 2 * (M : ℝ) ^ (2 * η - (1 - α)) *
                  C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T)))) :=
        mul_le_mul hl2_le hpair_sum (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
          norm_nonneg _) (by positivity)

end Papers.arxiv_2310_04544

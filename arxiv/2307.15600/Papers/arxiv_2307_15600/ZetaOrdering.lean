module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2307_15600.AuxFunctions
public import Papers.arxiv_2307_15600.PhiBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ordering and Piecewise Extrema of $\eta$, $\widehat{\zeta}_{r,k}$, and $\zeta_{r,k}$

Formalizes the monotonicity and irrationality analysis of $\eta(\theta)$, the discrete ordering of
$\eta(r / k)$ around $\bar{r}(k)$, the switching identities at $t_0(k)$ and $t_1(k)$, and the
piecewise minimum and maximum characterizations of $\widehat{\zeta}_{r,k}$ and $\zeta_{r,k}$ from
Section 4.3 of Mike Day, *Generalising the Fast Reciprocal Square Root Algorithm*
(`arXiv:2307.15600v1`).

## Main declarations

- `Papers.arxiv_2307_15600.eta_zero`, `Papers.arxiv_2307_15600.eta_one`,
  `Papers.arxiv_2307_15600.hasDerivAt_eta`, `Papers.arxiv_2307_15600.strictMonoOn_eta`,
  `Papers.arxiv_2307_15600.strictAntiOn_eta`: derivative and unimodality of $\eta$.
- `Papers.arxiv_2307_15600.irrational_two_rpow_inv`,
  `Papers.arxiv_2307_15600.eta_div_ne_succ`, `Papers.arxiv_2307_15600.rBar_bounds`,
  `Papers.arxiv_2307_15600.t1_mem_Ioo`: irrationality of $2^{1/k}$ ($k \ge 2$) and bounds on
  $\bar{r}(k)$ and $t_1(k)$.
- `Papers.arxiv_2307_15600.zetaHat_rBar_eq_at_t1`,
  `Papers.arxiv_2307_15600.zetaHat_zero_eq_pred_at_t0`,
  `Papers.arxiv_2307_15600.eta_div_strictMono_le_rBar`,
  `Papers.arxiv_2307_15600.eta_div_strictAnti_ge_rBar`,
  `Papers.arxiv_2307_15600.zetaHat_strictMono_lt_rBar`,
  `Papers.arxiv_2307_15600.zetaHat_strictAnti_ge_rBar`: discrete ordering and crossing formulas.
- `Papers.arxiv_2307_15600.min_zetaHat_le`, `Papers.arxiv_2307_15600.zetaHat_le_max`,
  `Papers.arxiv_2307_15600.min_zeta_le`, `Papers.arxiv_2307_15600.zeta_le_max`: piecewise
  minimum and maximum formulas for $\widehat{\zeta}_{r,k}$ and $\zeta_{r,k}$.

## Source correspondence

- `finding_extrema.tex`: `\eqref{eq:eta-ineq0}`, `\eqref{eq:eta-ineq1}`,
  `\eqref{eq:zeta-hat-partition}`, `\eqref{eq:min-zeta-hat}`, `\eqref{eq:r_bar-bounds}`,
  `\eqref{eq:max-zeta-hat}`, `\eqref{eq:min-zeta}`, `\eqref{eq:max-zeta}`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Analysis of $\eta(\theta)$, $\widehat{\zeta}_{r,k}(t)$, $\bar{r}(k)$, and Extrema -/

private lemma two_rpow_eq_exp (y : ℝ) : (2 : ℝ) ^ y = Real.exp (y * Real.log 2) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]

private lemma two_rpow_inv_gt_one {k : ℝ} (hk : 0 < k) : 1 < (2 : ℝ) ^ (1 / k) := by
  rw [two_rpow_eq_exp]
  exact Real.one_lt_exp_iff.mpr (mul_pos (div_pos one_pos hk) (Real.log_pos (by norm_num)))

@[simp, grind =]
theorem eta_zero : eta 0 = 1 := by simp [eta_def]

@[simp, grind =]
theorem eta_one : eta 1 = 1 := by norm_num [eta_def, Real.rpow_neg_one]

/-- Derivative formula $\eta'(\theta) = 2^{-\theta} (1 - (1 + \theta) \ln 2)$. -/
theorem hasDerivAt_eta (θ : ℝ) :
    HasDerivAt eta ((2 : ℝ) ^ (-θ) * (1 - (1 + θ) * Real.log 2)) θ := by
  have h1 : HasDerivAt (fun x : ℝ ↦ (2 : ℝ) ^ (-x)) (Real.log 2 * (-1) * (2 : ℝ) ^ (-θ)) θ :=
    (hasDerivAt_neg θ).const_rpow (by norm_num : (0 : ℝ) < 2)
  have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 θ := by simpa using (hasDerivAt_id θ).const_add 1
  exact (h1.mul h2).congr_deriv (by ring)

/-- Strict monotonicity of $\eta$ on $[0, \lambda]$. -/
theorem strictMonoOn_eta : StrictMonoOn eta (Set.Icc 0 lambdaConst) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 lambdaConst)
    (fun θ _ ↦ (hasDerivAt_eta θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; rw [(hasDerivAt_eta θ).deriv]
  have hpos : 0 < (2 : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by norm_num) _
  have hlt : (1 + θ) * Real.log 2 < 1 := by
    have hθ2 := hθ.2
    rw [lambdaConst_def] at hθ2
    have : 1 + θ < 1 / Real.log 2 := by linarith
    exact (lt_div_iff₀ hlog2).mp this
  exact mul_pos hpos (by linarith)

/-- Strict antitonicity of $\eta$ on $[\lambda, 1]$. -/
theorem strictAntiOn_eta : StrictAntiOn eta (Set.Icc lambdaConst 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine strictAntiOn_of_deriv_neg (convex_Icc lambdaConst 1)
    (fun θ _ ↦ (hasDerivAt_eta θ).continuousAt.continuousWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ; rw [(hasDerivAt_eta θ).deriv]
  have hpos : 0 < (2 : ℝ) ^ (-θ) := Real.rpow_pos_of_pos (by norm_num) _
  have hgt : 1 < (1 + θ) * Real.log 2 := by
    have hθ1 := hθ.1
    rw [lambdaConst_def] at hθ1
    have : 1 / Real.log 2 < 1 + θ := by linarith
    exact (div_lt_iff₀ hlog2).mp this
  exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- Irrationality of $2^{1/k}$ for every integer $k \ge 2$. -/
theorem irrational_two_rpow_inv {k : ℕ} (hk : 2 ≤ k) : Irrational ((2 : ℝ) ^ (1 / (k : ℝ))) := by
  have hk_pos : 0 < k := by omega
  have hpow : ((2 : ℝ) ^ (1 / (k : ℝ))) ^ k = (2 : ℤ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    rw [one_div_mul_cancel hk_ne, Real.rpow_one]; norm_num
  refine irrational_nrt_of_notint_nrt k 2 hpow ?_ hk_pos
  rintro ⟨y, hy⟩
  rw [hy, ← Int.cast_pow, Int.cast_inj] at hpow
  have habs : y.natAbs ^ k = 2 := by simpa [Int.natAbs_pow] using congrArg Int.natAbs hpow
  have hge : 1 < y.natAbs := by
    by_contra hle; push Not at hle; interval_cases y.natAbs
    · rw [zero_pow hk_pos.ne'] at habs; omega
    · simp at habs
  have hpow_ge : 4 ≤ y.natAbs ^ k := calc
    4 = 2 ^ 2 := by norm_num
    _ ≤ y.natAbs ^ 2 := Nat.pow_le_pow_left hge 2
    _ ≤ y.natAbs ^ k := Nat.pow_le_pow_right (by omega) hk
  omega

/-- Consecutive grid values $\eta(r / k)$ and $\eta((r + 1) / k)$ are never equal for $k \ge 2$. -/
theorem eta_div_ne_succ {r k : ℕ} (hk : 2 ≤ k) :
    eta ((r : ℝ) / (k : ℝ)) ≠ eta (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  intro heq
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [eta_def, eta_def] at heq
  have hpow_eq : (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) =
      (2 : ℝ) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    field_simp [hk_ne]
    ring
  rw [hpow_eq, mul_assoc] at heq
  have hpos : (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hcancel : (2 : ℝ) ^ (1 / (k : ℝ)) * (1 + (r : ℝ) / (k : ℝ)) =
      1 + ((r + 1 : ℕ) : ℝ) / (k : ℝ) := by
    have hmul : (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) *
        ((2 : ℝ) ^ (1 / (k : ℝ)) * (1 + (r : ℝ) / (k : ℝ))) =
        (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) * (1 + ((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
      linarith
    exact mul_left_cancel₀ hpos hmul
  have hrk_pos : (0 : ℝ) < (r : ℝ) + (k : ℝ) := by positivity
  have h2rat : (2 : ℝ) ^ (1 / (k : ℝ)) = (((r + k + 1 : ℕ) : ℚ) / ((r + k : ℕ) : ℚ) : ℚ) := by
    push_cast
    have h1 : 1 + (r : ℝ) / (k : ℝ) = ((r : ℝ) + (k : ℝ)) / (k : ℝ) := by
      field_simp [hk_ne]; ring
    have h2 : 1 + ((r : ℝ) + 1) / (k : ℝ) = ((r : ℝ) + (k : ℝ) + 1) / (k : ℝ) := by
      field_simp [hk_ne]; ring
    push_cast at hcancel
    rw [h1, h2] at hcancel
    have hne : ((r : ℝ) + (k : ℝ)) / (k : ℝ) ≠ 0 := div_ne_zero hrk_pos.ne' hk_ne
    have h3 : (2 : ℝ) ^ (1 / (k : ℝ)) =
        (((r : ℝ) + (k : ℝ) + 1) / (k : ℝ)) / (((r : ℝ) + (k : ℝ)) / (k : ℝ)) :=
      eq_div_of_mul_eq hne hcancel
    rw [h3]
    field_simp [hk_ne, hrk_pos.ne']
  exact (irrational_two_rpow_inv hk).ne_rat (((r + k + 1 : ℕ) : ℚ) / ((r + k : ℕ) : ℚ)) h2rat

/-- Bounds $1 \le \bar{r}(k) \le k - 1$ for every integer $k \ge 2$. -/
theorem rBar_bounds {k : ℕ} (hk : 2 ≤ k) : 1 ≤ rBar k ∧ rBar k ≤ k - 1 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have ⟨hlo, hhi⟩ := phi_bounds_loose (by linarith : (1 : ℝ) ≤ (k : ℝ))
  have ⟨hl1, hl2⟩ := lambdaConst_bounds
  have hphi_gt1 : (1 : ℝ) < phi (k : ℝ) := by nlinarith
  have hphi_ltk : phi (k : ℝ) < (k : ℝ) := by nlinarith
  rw [rBar_def]
  constructor
  · exact Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have := Nat.lt_floor_add_one (phi (k : ℝ))
      rw [h0] at this
      simp at this
      linarith)
  · have hlt : ⌊phi (k : ℝ)⌋₊ < k := (Nat.floor_lt (by linarith)).mpr hphi_ltk
    omega

/-- Membership $t_1(k) \in (0, 1)$ for every integer $k \ge 2$. -/
theorem t1_mem_Ioo {k : ℕ} (hk : 2 ≤ k) : t1 k ∈ Set.Ioo 0 1 := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hphi_pos : 0 ≤ phi (k : ℝ) := by
    have ⟨hlo, _⟩ := phi_bounds_loose (by linarith : (1 : ℝ) ≤ (k : ℝ))
    have ⟨hl1, _⟩ := lambdaConst_bounds
    nlinarith
  have hge : (rBar k : ℝ) ≤ phi (k : ℝ) := by
    rw [rBar_def]
    exact Nat.floor_le hphi_pos
  have hlt : phi (k : ℝ) < (rBar k : ℝ) + 1 := by
    rw [rBar_def]
    exact Nat.lt_floor_add_one (phi (k : ℝ))
  have hne : phi (k : ℝ) ≠ (rBar k : ℝ) := by
    intro heq
    have hk_ne : (k : ℝ) ≠ 0 := by linarith
    rw [phi_of_ne_zero hk_ne] at heq
    have hgt1 : 1 < (2 : ℝ) ^ (1 / (k : ℝ)) := two_rpow_inv_gt_one (by linarith)
    have hsub_ne : (2 : ℝ) ^ (1 / (k : ℝ)) - 1 ≠ 0 := by linarith
    have hden_pos : (0 : ℝ) < (rBar k : ℝ) + (k : ℝ) - 1 := by
      have ⟨h1, _⟩ := rBar_bounds hk
      have : (1 : ℝ) ≤ (rBar k : ℝ) := by exact_mod_cast h1
      linarith
    have h2rat : (2 : ℝ) ^ (1 / (k : ℝ)) =
        (((rBar k + k : ℕ) : ℚ) / ((rBar k + k - 1 : ℕ) : ℚ) : ℚ) := by
      have hge1 : 1 ≤ rBar k + k := by omega
      push_cast [Nat.cast_sub hge1]
      have h1 : 1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) = (rBar k : ℝ) + (k : ℝ) - 1 := by linarith
      have h2 : (2 : ℝ) ^ (1 / (k : ℝ)) - 1 = 1 / ((rBar k : ℝ) + (k : ℝ) - 1) := by
        rw [eq_div_iff hden_pos.ne']
        have := (div_eq_iff hsub_ne).mp h1
        linarith
      have h3 : (2 : ℝ) ^ (1 / (k : ℝ)) = 1 + 1 / ((rBar k : ℝ) + (k : ℝ) - 1) := by linarith
      rw [h3]
      field_simp [hden_pos.ne']
      ring
    exact (irrational_two_rpow_inv hk).ne_rat
      (((rBar k + k : ℕ) : ℚ) / ((rBar k + k - 1 : ℕ) : ℚ)) h2rat
  rw [t1_def]
  exact ⟨lt_sub_iff_add_lt.mpr (by rw [zero_add]; exact lt_of_le_of_ne hge hne.symm),
    by linarith⟩

/-- Intersection identity $\widehat{\zeta}_{\bar{r}(k) - 1, k}(t_1(k)) =
\widehat{\zeta}_{\bar{r}(k), k}(t_1(k))$ for $k \ge 2$. -/
theorem zetaHat_rBar_eq_at_t1 {k : ℕ} (hk : 2 ≤ k) :
    zetaHat (rBar k - 1) k (t1 k) = zetaHat (rBar k) k (t1 k) := by
  have ⟨hr1, _⟩ := rBar_bounds hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  rw [zetaHat_def, zetaHat_def]
  have hpow : (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ))) =
      (2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) * (2 : ℝ) ^ (1 / (k : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    rw [Nat.cast_sub hr1]
    push_cast
    field_simp [hk_ne]
    ring
  rw [hpow, mul_assoc]
  congr 1
  have hsum : (rBar k : ℝ) + t1 k = phi (k : ℝ) := rBar_add_t1 k
  rw [phi_of_ne_zero hk_ne] at hsum
  have hgt1 : 1 < (2 : ℝ) ^ (1 / (k : ℝ)) := two_rpow_inv_gt_one hk_pos
  have hsub_ne : (2 : ℝ) ^ (1 / (k : ℝ)) - 1 ≠ 0 := by linarith
  rw [Nat.cast_sub hr1]
  push_cast
  have hrel : ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) * ((rBar k : ℝ) + t1 k + (k : ℝ) - 1) = 1 := by
    have h1 : (rBar k : ℝ) + t1 k + (k : ℝ) - 1 = 1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) := by linarith
    rw [h1]
    field_simp [hsub_ne]
  field_simp [hk_ne]
  nlinarith

/-- Intersection identity $\widehat{\zeta}_{0, k}(t_0(k)) = \widehat{\zeta}_{k - 1, k}(t_0(k))$
for $k \ge 2$. -/
theorem zetaHat_zero_eq_pred_at_t0 {k : ℕ} (hk : 2 ≤ k) :
    zetaHat 0 k (t0 k) = zetaHat (k - 1) k (t0 k) := by
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk_ne1 : (k : ℝ) ≠ 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  rw [zetaHat_def, zetaHat_def]
  simp only [Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul, zero_add]
  have hexp : -(((k - 1 : ℕ) : ℝ) / (k : ℝ)) = -(1 - 1 / (k : ℝ)) := by
    rw [Nat.cast_sub hk1]
    push_cast
    field_simp [hk_ne]
  rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2pos : 0 < (2 : ℝ) ^ (1 - 1 / (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have h2gt1 : 1 < (2 : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    rw [two_rpow_eq_exp]
    have hpos : 0 < 1 - 1 / (k : ℝ) := by
      have : 1 / (k : ℝ) < 1 := (div_lt_one hk_pos).mpr (by exact_mod_cast (by omega : 1 < k))
      linarith
    exact Real.one_lt_exp_iff.mpr (mul_pos hpos (Real.log_pos (by norm_num)))
  have hsub_ne : (2 : ℝ) ^ (1 - 1 / (k : ℝ)) - 1 ≠ 0 := by linarith
  have ht0 := t0_of_ne_zero_of_ne_one hk_ne hk_ne1
  have hrel : ((2 : ℝ) ^ (1 - 1 / (k : ℝ)) - 1) * (t0 k + (k : ℝ)) = (k : ℝ) - 1 := by
    have h1 : t0 k + (k : ℝ) = ((k : ℝ) - 1) / ((2 : ℝ) ^ (1 - 1 / (k : ℝ)) - 1) := by linarith
    rw [h1]
    exact mul_div_cancel₀ _ hsub_ne
  rw [Nat.cast_sub hk1]
  push_cast
  have hmul_lhs : (1 + t0 k / (k : ℝ)) * ((k : ℝ) * (2 : ℝ) ^ (1 - 1 / (k : ℝ))) =
      ((k : ℝ) + t0 k) * (2 : ℝ) ^ (1 - 1 / (k : ℝ)) := by
    field_simp [hk_ne]
  have hmul_rhs : ((2 : ℝ) ^ (1 - 1 / (k : ℝ)))⁻¹ * (1 + ((k : ℝ) - 1 + t0 k) / (k : ℝ)) *
      ((k : ℝ) * (2 : ℝ) ^ (1 - 1 / (k : ℝ))) = (k : ℝ) - 1 + t0 k + (k : ℝ) := by
    field_simp [hk_ne, h2pos.ne']
    ring
  have hden_pos : 0 < (k : ℝ) * (2 : ℝ) ^ (1 - 1 / (k : ℝ)) := mul_pos hk_pos h2pos
  rw [← mul_left_inj' hden_pos.ne', hmul_lhs, hmul_rhs]
  linarith

private lemma eta_div_lt_succ_iff {r k : ℕ} (hk : 2 ≤ k) :
    eta ((r : ℝ) / (k : ℝ)) < eta (((r + 1 : ℕ) : ℝ) / (k : ℝ)) ↔ (r : ℝ) < phi (k : ℝ) - 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hgt1 : 1 < (2 : ℝ) ^ (1 / (k : ℝ)) := two_rpow_inv_gt_one hk_pos
  have hsub_pos : 0 < (2 : ℝ) ^ (1 / (k : ℝ)) - 1 := by linarith
  have hpow_eq : (2 : ℝ) ^ (-((r : ℝ) / (k : ℝ))) =
      (2 : ℝ) ^ (1 / (k : ℝ)) * (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    push_cast
    field_simp [hk_ne]
    ring
  have hpos : 0 < (2 : ℝ) ^ (-(((r + 1 : ℕ) : ℝ) / (k : ℝ))) :=
    Real.rpow_pos_of_pos (by norm_num) _
  rw [eta_def, eta_def, hpow_eq, mul_assoc, mul_comm ((2 : ℝ) ^ (1 / (k : ℝ))),
    mul_assoc, mul_lt_mul_iff_right₀ hpos, phi_of_ne_zero hk_ne]
  push_cast
  constructor
  · intro h
    have h1 : ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) * ((k : ℝ) + (r : ℝ)) < 1 := by
      have hmul := (mul_lt_mul_iff_left₀ hk_pos).mpr h
      have hlhs : ((2 : ℝ) ^ (1 / (k : ℝ)) * (1 + (r : ℝ) / (k : ℝ))) * (k : ℝ) =
          (2 : ℝ) ^ (1 / (k : ℝ)) * ((k : ℝ) + (r : ℝ)) := by
        field_simp [hk_ne]
      have hrhs : (1 + ((r : ℝ) + 1) / (k : ℝ)) * (k : ℝ) = (k : ℝ) + (r : ℝ) + 1 := by
        field_simp [hk_ne]; ring
      linarith
    have h2 : (k : ℝ) + (r : ℝ) < 1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) := by
      rwa [lt_div_iff₀ hsub_pos, mul_comm]
    linarith
  · intro h
    have h2 : (k : ℝ) + (r : ℝ) < 1 / ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) := by linarith
    have h1 : ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) * ((k : ℝ) + (r : ℝ)) < 1 := by
      rw [lt_div_iff₀ hsub_pos, mul_comm] at h2
      exact h2
    refine (mul_lt_mul_iff_left₀ hk_pos).mp ?_
    have hlhs : ((2 : ℝ) ^ (1 / (k : ℝ)) * (1 + (r : ℝ) / (k : ℝ))) * (k : ℝ) =
        (2 : ℝ) ^ (1 / (k : ℝ)) * ((k : ℝ) + (r : ℝ)) := by
      field_simp [hk_ne]
    have hrhs : (1 + ((r : ℝ) + 1) / (k : ℝ)) * (k : ℝ) = (k : ℝ) + (r : ℝ) + 1 := by
      field_simp [hk_ne]; ring
    linarith

private lemma eta_div_lt_succ_of_lt_rBar {k r : ℕ} (hk : 2 ≤ k) (hr : r < rBar k) :
    eta ((r : ℝ) / (k : ℝ)) < eta (((r + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  rw [eta_div_lt_succ_iff hk]
  have ⟨ht1_pos, _⟩ := t1_mem_Ioo hk
  have hsum := rBar_add_t1 k
  have hr_le : (r : ℝ) + 1 ≤ (rBar k : ℝ) := by exact_mod_cast hr
  linarith

private lemma eta_div_succ_lt_of_ge_rBar {k r : ℕ} (hk : 2 ≤ k) (hr : rBar k ≤ r) :
    eta (((r + 1 : ℕ) : ℝ) / (k : ℝ)) < eta ((r : ℝ) / (k : ℝ)) := by
  have hne := eta_div_ne_succ (r := r) hk
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exfalso
    rw [eta_div_lt_succ_iff hk] at hlt
    have ⟨_, ht1_lt⟩ := t1_mem_Ioo hk
    have hsum := rBar_add_t1 k
    have hr_ge : (rBar k : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  · exact hgt

/-- Strict monotonicity of $r \mapsto \eta(r / k)$ on $\{0, \dots, \bar{r}(k)\}$ for $k \ge 2$. -/
theorem eta_div_strictMono_le_rBar {k r r' : ℕ} (hk : 2 ≤ k) (hrr' : r < r') (hr' : r' ≤ rBar k) :
    eta ((r : ℝ) / (k : ℝ)) < eta ((r' : ℝ) / (k : ℝ)) := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have hlt_step := eta_div_lt_succ_of_lt_rBar hk (by omega : m < rBar k)
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hrr') with rfl | hrm
    · exact hlt_step
    · exact lt_trans (ih hrm (by omega)) hlt_step

/-- Strict antitonicity of $r \mapsto \eta(r / k)$ for $\bar{r}(k) \le r < r'$ and $k \ge 2$. -/
theorem eta_div_strictAnti_ge_rBar {k r r' : ℕ} (hk : 2 ≤ k) (hr : rBar k ≤ r) (hrr' : r < r') :
    eta ((r' : ℝ) / (k : ℝ)) < eta ((r : ℝ) / (k : ℝ)) := by
  induction r' with
  | zero => omega
  | succ m ih =>
    have hlt_step := eta_div_succ_lt_of_ge_rBar hk (by omega : rBar k ≤ m)
    rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hrr') with rfl | hrm
    · exact hlt_step
    · exact lt_trans hlt_step (ih hrm)

/-- Strict monotonicity of $r \mapsto \widehat{\zeta}_{r,k}(t)$ for $r + 1 < \bar{r}(k)$ and
$t \in [0, 1]$. -/
theorem zetaHat_strictMono_lt_rBar {k r : ℕ} (hk : 2 ≤ k) (hr : r + 1 < rBar k) {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) : zetaHat r k t < zetaHat (r + 1) k t := by
  have hk_pos : 0 < k := by omega
  have h0 : zetaHat r k 0 < zetaHat (r + 1) k 0 := by
    rw [zetaHat_zero, zetaHat_zero]; exact eta_div_lt_succ_of_lt_rBar hk (by omega)
  have h1 : zetaHat r k 1 < zetaHat (r + 1) k 1 := by
    rw [zetaHat_one hk_pos, zetaHat_one hk_pos]
    exact mul_lt_mul_of_pos_left (eta_div_lt_succ_of_lt_rBar hk hr)
      (Real.rpow_pos_of_pos (by norm_num) _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using h0
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa using h1
    · rw [zetaHat_linear r k t, zetaHat_linear (r + 1) k t]
      have ha : (1 - t) * zetaHat r k 0 < (1 - t) * zetaHat (r + 1) k 0 :=
        mul_lt_mul_of_pos_left h0 (by linarith)
      have hb : t * zetaHat r k 1 < t * zetaHat (r + 1) k 1 := mul_lt_mul_of_pos_left h1 ht_pos
      linarith

/-- Strict antitonicity of $r \mapsto \widehat{\zeta}_{r,k}(t)$ for $\bar{r}(k) \le r$ and
$t \in [0, 1]$. -/
theorem zetaHat_strictAnti_ge_rBar {k r : ℕ} (hk : 2 ≤ k) (hr1 : rBar k ≤ r)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : zetaHat (r + 1) k t < zetaHat r k t := by
  have hk_pos : 0 < k := by omega
  have h0 : zetaHat (r + 1) k 0 < zetaHat r k 0 := by
    rw [zetaHat_zero, zetaHat_zero]; exact eta_div_succ_lt_of_ge_rBar hk hr1
  have h1 : zetaHat (r + 1) k 1 < zetaHat r k 1 := by
    rw [zetaHat_one hk_pos, zetaHat_one hk_pos]
    exact mul_lt_mul_of_pos_left (eta_div_succ_lt_of_ge_rBar hk (by omega))
      (Real.rpow_pos_of_pos (by norm_num) _)
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simpa using h0
  · rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simpa using h1
    · rw [zetaHat_linear (r + 1) k t, zetaHat_linear r k t]
      have ha : (1 - t) * zetaHat (r + 1) k 0 < (1 - t) * zetaHat r k 0 :=
        mul_lt_mul_of_pos_left h0 (by linarith)
      have hb : t * zetaHat (r + 1) k 1 < t * zetaHat r k 1 := mul_lt_mul_of_pos_left h1 ht_pos
      linarith

private lemma zetaHat_mono_le_lt_rBar {k r₁ r₂ : ℕ} (hk : 2 ≤ k) (h12 : r₁ ≤ r₂)
    (hr2 : r₂ < rBar k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    zetaHat r₁ k t ≤ zetaHat r₂ k t := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_trans (ih (Nat.lt_succ_iff.mp hlt) (by omega))
        (zetaHat_strictMono_lt_rBar hk hr2 ht).le

private lemma zetaHat_anti_le_ge_rBar {k r₁ r₂ : ℕ} (hk : 2 ≤ k) (hr1 : rBar k ≤ r₁)
    (h12 : r₁ ≤ r₂) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    zetaHat r₂ k t ≤ zetaHat r₁ k t := by
  induction r₂ with
  | zero =>
    have : r₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · exact le_rfl
    · exact le_trans (zetaHat_strictAnti_ge_rBar hk (by omega) ht).le
        (ih (Nat.lt_succ_iff.mp hlt))

private lemma zetaHat_zero_le_pred_iff {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    zetaHat 0 k t ≤ zetaHat (k - 1) k t ↔ t ≤ t0 k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hslope : (2 : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / (k : ℝ))) < 1 := by
    rw [two_rpow_eq_exp]
    have hpos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) / (k : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hk_pos
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact Real.exp_lt_one_iff.mpr (by nlinarith)
  have hdiff : zetaHat (k - 1) k t - zetaHat 0 k t =
      (zetaHat (k - 1) k (t0 k) - zetaHat 0 k (t0 k)) +
      ((2 : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / (k : ℝ))) - 1) / (k : ℝ) * (t - t0 k) := by
    simp only [zetaHat_def, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, one_mul, zero_add]
    ring
  rw [zetaHat_zero_eq_pred_at_t0 hk, sub_self, zero_add] at hdiff
  have hc_neg : ((2 : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / (k : ℝ))) - 1) / (k : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hk_pos
  constructor
  · intro hle; by_contra hgt; push Not at hgt
    have : ((2 : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / (k : ℝ))) - 1) / (k : ℝ) * (t - t0 k) < 0 :=
      mul_neg_of_neg_of_pos hc_neg (by linarith)
    linarith
  · intro hle
    have : 0 ≤ ((2 : ℝ) ^ (-(((k - 1 : ℕ) : ℝ) / (k : ℝ))) - 1) / (k : ℝ) * (t - t0 k) :=
      mul_nonneg_of_nonpos_of_nonpos hc_neg.le (by linarith)
    linarith

private lemma zetaHat_pred_rBar_le_rBar_iff {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    zetaHat (rBar k - 1) k t ≤ zetaHat (rBar k) k t ↔ t ≤ t1 k := by
  have ⟨hr1, _⟩ := rBar_bounds hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_pow : (2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) <
      (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ))) := by
    rw [two_rpow_eq_exp, two_rpow_eq_exp, Real.exp_lt_exp]
    refine mul_lt_mul_of_pos_right ?_ (Real.log_pos (by norm_num))
    rw [Nat.cast_sub hr1]; push_cast
    have h2 : ((rBar k : ℝ) - 1) / (k : ℝ) < (rBar k : ℝ) / (k : ℝ) :=
      div_lt_div_of_pos_right (by linarith) hk_pos
    linarith
  have hdiff : zetaHat (rBar k) k t - zetaHat (rBar k - 1) k t =
      (zetaHat (rBar k) k (t1 k) - zetaHat (rBar k - 1) k (t1 k)) +
      ((2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) -
        (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ)))) / (k : ℝ) * (t - t1 k) := by
    simp only [zetaHat_def]; ring
  rw [zetaHat_rBar_eq_at_t1 hk, sub_self, zero_add] at hdiff
  have hc_neg : ((2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) -
      (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ)))) / (k : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hk_pos
  constructor
  · intro hle; by_contra hgt; push Not at hgt
    have : ((2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) -
        (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ)))) / (k : ℝ) * (t - t1 k) < 0 :=
      mul_neg_of_neg_of_pos hc_neg (by linarith)
    linarith
  · intro hle
    have : 0 ≤ ((2 : ℝ) ^ (-((rBar k : ℝ) / (k : ℝ))) -
        (2 : ℝ) ^ (-(((rBar k - 1 : ℕ) : ℝ) / (k : ℝ)))) / (k : ℝ) * (t - t1 k) :=
      mul_nonneg_of_nonpos_of_nonpos hc_neg.le (by linarith)
    linarith

/-- Piecewise minimum formula for $\widehat{\zeta}_{r,k}(t)$ over $0 \le r < k$, $t \in [0, 1]$,
and $k \ge 1$. -/
theorem min_zetaHat_le {k r : ℕ} (hk : 1 ≤ k) (hr : r < k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    (if t < t0 k then zetaHat 0 k t else zetaHat (k - 1) k t) ≤ zetaHat r k t := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have : r = 0 := by omega
    subst this; split_ifs <;> exact le_rfl
  · have hk2' : 2 ≤ k := hk2
    have hsub : zetaHat 0 k t ≤ zetaHat r k t ∨ zetaHat (k - 1) k t ≤ zetaHat r k t := by
      by_cases hlt : r < rBar k
      · exact Or.inl (zetaHat_mono_le_lt_rBar hk2' (Nat.zero_le r) hlt ht)
      · push Not at hlt
        exact Or.inr (zetaHat_anti_le_ge_rBar hk2' hlt (by omega) ht)
    split_ifs with ht0
    · have h0_le := (zetaHat_zero_le_pred_iff hk2' t).mpr ht0.le
      exact hsub.elim id h0_le.trans
    · push Not at ht0
      have hpred_le : zetaHat (k - 1) k t ≤ zetaHat 0 k t := by
        by_contra hgt; push Not at hgt
        have hle := (zetaHat_zero_le_pred_iff hk2' t).mp hgt.le
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact (ne_of_lt hgt) (zetaHat_zero_eq_pred_at_t0 hk2')
        · linarith
      exact hsub.elim hpred_le.trans id

/-- Piecewise maximum formula for $\widehat{\zeta}_{r,k}(t)$ over $r \in \mathbb{N}$,
$t \in [0, 1]$, and $k \ge 2$. -/
theorem zetaHat_le_max {k : ℕ} (r : ℕ) (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    zetaHat r k t ≤ if t < t1 k then zetaHat (rBar k) k t else zetaHat (rBar k - 1) k t := by
  have ⟨hr1, _⟩ := rBar_bounds hk
  have hsub : zetaHat r k t ≤ zetaHat (rBar k - 1) k t ∨ zetaHat r k t ≤ zetaHat (rBar k) k t := by
    by_cases hlt : r < rBar k
    · exact Or.inl (zetaHat_mono_le_lt_rBar hk (by omega) (by omega) ht)
    · push Not at hlt
      exact Or.inr (zetaHat_anti_le_ge_rBar hk le_rfl hlt ht)
  split_ifs with ht1
  · have hpred_le := (zetaHat_pred_rBar_le_rBar_iff hk t).mpr ht1.le
    exact hsub.elim (fun h ↦ h.trans hpred_le) id
  · push Not at ht1
    have hrBar_le : zetaHat (rBar k) k t ≤ zetaHat (rBar k - 1) k t := by
      by_contra hgt; push Not at hgt
      have hle := (zetaHat_pred_rBar_le_rBar_iff hk t).mp hgt.le
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact (ne_of_lt hgt) (zetaHat_rBar_eq_at_t1 hk)
      · linarith
    exact hsub.elim id (fun h ↦ h.trans hrBar_le)

/-- Piecewise minimum formula for $\zeta_{r,k}(c)$ over $0 \le r < k$ and $k \ge 1$. -/
theorem min_zeta_le {k r : ℕ} (hk : 1 ≤ k) (hr : r < k) (c : ℝ) :
    (if Int.fract c < t0 k then zeta 0 k c else zeta (k - 1) k c) ≤ zeta r k c := by
  have hk_pos : 0 < k := by omega
  have ht : Int.fract c ∈ Set.Icc 0 1 := ⟨Int.fract_nonneg c, (Int.fract_lt_one c).le⟩
  have hmin := min_zetaHat_le hk hr ht
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (⌊c⌋ : ℤ) := by positivity
  split_ifs with hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hmin
    rw [zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c, zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zetaHat_pos hk_pos ht.1).le hmin k) h2pos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at hmin
    rw [zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c, zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zetaHat_pos hk_pos ht.1).le hmin k) h2pos

/-- Piecewise maximum formula for $\zeta_{r,k}(c)$ over $r \in \mathbb{N}$ and $k \ge 2$. -/
theorem zeta_le_max {k : ℕ} (r : ℕ) (hk : 2 ≤ k) (c : ℝ) :
    zeta r k c ≤ if Int.fract c < t1 k then zeta (rBar k) k c else zeta (rBar k - 1) k c := by
  have hk_pos : 0 < k := by omega
  have ht : Int.fract c ∈ Set.Icc 0 1 := ⟨Int.fract_nonneg c, (Int.fract_lt_one c).le⟩
  have hmax := zetaHat_le_max r hk ht
  have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ (⌊c⌋ : ℤ) := by positivity
  split_ifs with hlt
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hlt h)] at hmax
    rw [zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c, zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zetaHat_pos hk_pos ht.1).le hmax k) h2pos
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt)] at hmax
    rw [zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c, zeta_eq_two_zpow_mul_zetaHat_pow hk_pos c]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zetaHat_pos hk_pos ht.1).le hmax k) h2pos

end

end Papers.arxiv_2307_15600

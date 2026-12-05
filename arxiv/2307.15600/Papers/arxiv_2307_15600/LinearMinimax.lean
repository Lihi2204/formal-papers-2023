module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mike Day, "Generalising the Fast Reciprocal Square Root Algorithm", arXiv:2307.15600 (v1),
https://arxiv.org/abs/2307.15600v1. Original paper copyright (c) 2023 Mike Day, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2307_15600.SignedMonic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form General Linear Minimax Solution (`arXiv:2307.15600v1`)

Formalizes the closed-form analytic solution of the degree-$1$ relative-error minimax problem for
$z^{-1/b}$ on $[z_1, z_2]$ from Section 7.1 of Mike Day, *Generalising the Fast Reciprocal Square
Root Algorithm* (`arXiv:2307.15600v1`), proving three-point Chebyshev equioscillation, global
optimality, and uniqueness.

## Main declarations

- `Papers.arxiv_2307_15600.linearMinimaxT`, `Papers.arxiv_2307_15600.linearMinimaxU`,
  `Papers.arxiv_2307_15600.linearMinimaxV`, `Papers.arxiv_2307_15600.linearMinimaxC0`,
  `Papers.arxiv_2307_15600.linearMinimaxC1`, `Papers.arxiv_2307_15600.linearMinimaxEps`,
  `Papers.arxiv_2307_15600.linearMinimaxMid`, `Papers.arxiv_2307_15600.linearMinimaxPoly`:
  closed-form linear minimax quantities $T, U, V, c_0, c_1, \epsilon, z_{\mathrm{mid}}$ and
  polynomial $c_0 + c_1 z$.
- `Papers.arxiv_2307_15600.hasDerivAt_linearRelError`,
  `Papers.arxiv_2307_15600.deriv_linearRelError_eq_zero_iff`,
  `Papers.arxiv_2307_15600.linearMinimaxT_bounds`,
  `Papers.arxiv_2307_15600.linearMinimaxV_lt_linearMinimaxU`,
  `Papers.arxiv_2307_15600.linearMinimaxMid_mem_Ioo`,
  `Papers.arxiv_2307_15600.linearMinimaxEps_mem_Ioo`: derivative characterization and strict
  ordering bounds.
- `Papers.arxiv_2307_15600.linearMinimax_equioscillation_endpoints`,
  `Papers.arxiv_2307_15600.abs_linearMinimax_relError_le`,
  `Papers.arxiv_2307_15600.norm_linearMinimaxPoly_eq_eps`,
  `Papers.arxiv_2307_15600.isWeightedUniformEquioscillatingOn_linearMinimaxPoly`,
  `Papers.arxiv_2307_15600.weightedBestUniformError_one_eq_linearMinimaxEps`,
  `Papers.arxiv_2307_15600.weightedBestUniformApproximant_one_eq_linearMinimaxPoly`,
  `Papers.arxiv_2307_15600.eq_linearMinimaxPoly_of_norm_le`: three-point equioscillation, global
  optimality, and uniqueness of the closed-form linear minimax polynomial.

## Source correspondence

- Section 7.1 (`linear_minimax.tex`, `\eqref{eq:linear-equioscillation}`,
  `\eqref{eq:linear-minimax-solution}`): `hasDerivAt_linearRelError`,
  `deriv_linearRelError_eq_zero_iff`, `linearMinimaxT`, `linearMinimaxU`, `linearMinimaxV`,
  `linearMinimaxC0`, `linearMinimaxC1`, `linearMinimaxEps`, `linearMinimaxMid`,
  `linearMinimaxPoly`, `linearMinimaxMid_eq_div`, `linearMinimaxMid_mem_Ioo`,
  `linearMinimaxEps_mem_Ioo`, `hasDerivAt_linearMinimax_mid`,
  `linearMinimax_equioscillation_endpoints`, `abs_linearMinimax_relError_le`,
  `norm_linearMinimaxPoly_eq_eps`, `isWeightedUniformEquioscillatingOn_linearMinimaxPoly`,
  `weightedBestUniformError_one_eq_linearMinimaxEps`,
  `weightedBestUniformApproximant_one_eq_linearMinimaxPoly`, `eq_linearMinimaxPoly_of_norm_le`.

## Formalization Notes

None.
-/

open scoped Polynomial

namespace Papers.arxiv_2307_15600

@[expose] public section

/-! ### Closed-Form General Linear Minimax Solution for $z^{-1/b}$ -/

/-- Auxiliary quantity $T = (z_2^{1 + 1/b} - z_1^{1 + 1/b}) / (z_2^{1/b} - z_1^{1/b})$ in the
closed-form linear minimax approximation to $z^{-1/b}$. -/
noncomputable def linearMinimaxT (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (z₂ ^ (1 + 1 / (b : ℝ)) - z₁ ^ (1 + 1 / (b : ℝ))) /
    (z₂ ^ (1 / (b : ℝ)) - z₁ ^ (1 / (b : ℝ)))

/-- Auxiliary quantity $U = b (T / (b + 1))^{1 + 1/b}$ in the closed-form linear minimax
approximation to $z^{-1/b}$. -/
noncomputable def linearMinimaxU (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (b : ℝ) * (linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1)) ^ (1 + 1 / (b : ℝ))

/-- Auxiliary quantity $V = (z_1 z_2)^{1/b} (z_2 - z_1) / (z_2^{1/b} - z_1^{1/b})$ in the
closed-form linear minimax approximation to $z^{-1/b}$. -/
noncomputable def linearMinimaxV (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (z₁ * z₂) ^ (1 / (b : ℝ)) * (z₂ - z₁) / (z₂ ^ (1 / (b : ℝ)) - z₁ ^ (1 / (b : ℝ)))

/-- Constant coefficient $c_0 = 2 T / (U + V)$ of the linear minimax polynomial for $z^{-1/b}$. -/
noncomputable def linearMinimaxC0 (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  2 * linearMinimaxT b z₁ z₂ / (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂)

/-- Linear coefficient $c_1 = -2 / (U + V)$ of the linear minimax polynomial for $z^{-1/b}$. -/
noncomputable def linearMinimaxC1 (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  -2 / (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂)

/-- Relative minimax error $\epsilon = (U - V) / (U + V)$ of the linear minimax polynomial for
$z^{-1/b}$ on $[z_1, z_2]$. -/
noncomputable def linearMinimaxEps (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  (linearMinimaxU b z₁ z₂ - linearMinimaxV b z₁ z₂) /
    (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂)

/-- Interior stationary point $z_{\mathrm{mid}} = -c_0 / ((b + 1) c_1)$ of the linear relative-error
function on $(z_1, z_2)$. -/
noncomputable def linearMinimaxMid (b : ℕ) (z₁ z₂ : ℝ) : ℝ :=
  -linearMinimaxC0 b z₁ z₂ / (((b : ℝ) + 1) * linearMinimaxC1 b z₁ z₂)

/-- The closed-form degree-$1$ minimax polynomial $p(z) = c_0 + c_1 z$ approximating $z^{-1/b}$ on
$[z_1, z_2]$. -/
noncomputable def linearMinimaxPoly (b : ℕ) (z₁ z₂ : ℝ) : ℝ[X] :=
  Polynomial.C (linearMinimaxC0 b z₁ z₂) +
    Polynomial.C (linearMinimaxC1 b z₁ z₂) * Polynomial.X

/-- Definitional unfolding of `linearMinimaxT`. -/
theorem linearMinimaxT_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxT b z₁ z₂ =
      (z₂ ^ (1 + 1 / (b : ℝ)) - z₁ ^ (1 + 1 / (b : ℝ))) /
        (z₂ ^ (1 / (b : ℝ)) - z₁ ^ (1 / (b : ℝ))) :=
  rfl

/-- Definitional unfolding of `linearMinimaxU`. -/
theorem linearMinimaxU_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxU b z₁ z₂ =
      (b : ℝ) * (linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1)) ^ (1 + 1 / (b : ℝ)) :=
  rfl

/-- Definitional unfolding of `linearMinimaxV`. -/
theorem linearMinimaxV_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxV b z₁ z₂ =
      (z₁ * z₂) ^ (1 / (b : ℝ)) * (z₂ - z₁) / (z₂ ^ (1 / (b : ℝ)) - z₁ ^ (1 / (b : ℝ))) :=
  rfl

/-- Definitional unfolding of `linearMinimaxC0`. -/
theorem linearMinimaxC0_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxC0 b z₁ z₂ =
      2 * linearMinimaxT b z₁ z₂ / (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂) :=
  rfl

/-- Definitional unfolding of `linearMinimaxC1`. -/
theorem linearMinimaxC1_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxC1 b z₁ z₂ =
      -2 / (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂) :=
  rfl

/-- Definitional unfolding of `linearMinimaxEps`. -/
theorem linearMinimaxEps_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxEps b z₁ z₂ =
      (linearMinimaxU b z₁ z₂ - linearMinimaxV b z₁ z₂) /
        (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂) :=
  rfl

/-- Definitional unfolding of `linearMinimaxMid`. -/
theorem linearMinimaxMid_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxMid b z₁ z₂ =
      -linearMinimaxC0 b z₁ z₂ / (((b : ℝ) + 1) * linearMinimaxC1 b z₁ z₂) :=
  rfl

/-- Definitional unfolding of `linearMinimaxPoly`. -/
theorem linearMinimaxPoly_def (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxPoly b z₁ z₂ =
      Polynomial.C (linearMinimaxC0 b z₁ z₂) +
        Polynomial.C (linearMinimaxC1 b z₁ z₂) * Polynomial.X :=
  rfl

@[simp, grind =]
theorem eval_linearMinimaxPoly (b : ℕ) (z₁ z₂ z : ℝ) :
    (linearMinimaxPoly b z₁ z₂).eval z =
      linearMinimaxC0 b z₁ z₂ + linearMinimaxC1 b z₁ z₂ * z := by
  simp [linearMinimaxPoly_def]

/-- `linearMinimaxPoly b z₁ z₂` has degree at most $1$. -/
theorem linearMinimaxPoly_mem_degreeLE (b : ℕ) (z₁ z₂ : ℝ) :
    linearMinimaxPoly b z₁ z₂ ∈ Polynomial.degreeLE ℝ 1 := by
  rw [linearMinimaxPoly_def]
  refine add_mem (Polynomial.mem_degreeLE.mpr (Polynomial.degree_C_le.trans (by norm_num))) ?_
  rw [Polynomial.mem_degreeLE]
  exact Polynomial.degree_C_mul_X_le _

/-- Derivative of the linear relative-error function $e(z) = 1 - z^{1/b} (c_0 + c_1 z)$ at $z > 0$:
$e'(z) = -(1 / b) z^{1/b - 1} (c_0 + (b + 1) c_1 z)$. -/
theorem hasDerivAt_linearRelError {b : ℕ} (hb : 0 < b) (c₀ c₁ : ℝ) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun t : ℝ ↦ 1 - t ^ (1 / (b : ℝ)) * (c₀ + c₁ * t))
      (-(1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1) * (c₀ + ((b : ℝ) + 1) * c₁ * z)) z := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / (b : ℝ)))
      ((1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1)) z := by
    simpa using Real.hasDerivAt_rpow_const (p := 1 / (b : ℝ)) (Or.inl hz.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * t) c₁ z := by
    simpa using ((hasDerivAt_id z).const_mul c₁).const_add c₀
  have hd_sub := (hd1.mul hd2).const_sub 1
  have hz_split : z ^ (1 / (b : ℝ)) = z ^ (1 / (b : ℝ) - 1) * z := by
    have hexp : 1 / (b : ℝ) = (1 / (b : ℝ) - 1) + 1 := by ring
    conv_lhs => rw [hexp]
    rw [Real.rpow_add hz, Real.rpow_one]
  convert hd_sub using 1
  rw [hz_split]
  field_simp [hb_ne]
  ring

/-- For $b > 0$, $c_1 \ne 0$, and $z > 0$, the derivative of $1 - z^{1/b} (c_0 + c_1 z)$ vanishes
if and only if $z = -c_0 / ((b + 1) c_1)$. -/
theorem deriv_linearRelError_eq_zero_iff {b : ℕ} (hb : 0 < b) {c₀ c₁ z : ℝ} (hc₁ : c₁ ≠ 0)
    (hz : 0 < z) :
    -(1 / (b : ℝ)) * z ^ (1 / (b : ℝ) - 1) * (c₀ + ((b : ℝ) + 1) * c₁ * z) = 0 ↔
      z = -c₀ / (((b : ℝ) + 1) * c₁) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h1_ne : -(1 / (b : ℝ)) ≠ 0 := neg_ne_zero.mpr (one_div_pos.mpr hb_pos).ne'
  have h2_ne : z ^ (1 / (b : ℝ) - 1) ≠ 0 := (Real.rpow_pos_of_pos hz _).ne'
  have hb1_ne : ((b : ℝ) + 1) * c₁ ≠ 0 := mul_ne_zero (by positivity) hc₁
  rw [mul_eq_zero, mul_eq_zero, or_iff_right h1_ne, or_iff_right h2_ne]
  constructor
  · intro h
    rw [eq_div_iff hb1_ne]
    linarith
  · intro h
    have hmul : z * (((b : ℝ) + 1) * c₁) = -c₀ := (eq_div_iff hb1_ne).mp h
    linarith

private lemma rpow_inv_nat_pow {b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 ≤ z) :
    (z ^ (1 / (b : ℝ))) ^ b = z := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← Real.rpow_natCast, ← Real.rpow_mul hz, one_div_mul_cancel hb_ne, Real.rpow_one]

private lemma rpow_one_add_inv_eq {b : ℕ} (hb : 0 < b) {z : ℝ} (hz : 0 < z) :
    z ^ (1 + 1 / (b : ℝ)) = (z ^ (1 / (b : ℝ))) ^ (b + 1) := by
  rw [Real.rpow_add hz, Real.rpow_one, pow_succ', mul_comm, rpow_inv_nat_pow hb hz.le]

private lemma sub_pow_succ_eq_mul_sum (n : ℕ) (x y : ℝ) :
    x ^ (n + 1) - y ^ (n + 1) = (x - y) * ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsum : ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n + 1 - j) =
        y * ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j < n + 1 := Finset.mem_range.mp hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    rw [hsum, mul_add]
    have hmid : (x - y) * (y * ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)) =
        y * ((x - y) * ∑ j ∈ Finset.range (n + 1), x ^ j * y ^ (n - j)) := by ring
    rw [hmid, ← ih]
    ring

private lemma linearMinimaxT_eq_sum {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    linearMinimaxT b z₁ z₂ =
      ∑ j ∈ Finset.range (b + 1),
        (z₂ ^ (1 / (b : ℝ))) ^ j * (z₁ ^ (1 / (b : ℝ))) ^ (b - j) := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hz₂ : 0 < z₂ := hz₁.trans hz₁₂
  set s₁ := z₁ ^ (1 / (b : ℝ))
  set s₂ := z₂ ^ (1 / (b : ℝ))
  have hs₁₂ : s₁ < s₂ := Real.rpow_lt_rpow hz₁.le hz₁₂ (one_div_pos.mpr hb_pos)
  have hsub_ne : s₂ - s₁ ≠ 0 := (sub_pos.mpr hs₁₂).ne'
  rw [linearMinimaxT_def, rpow_one_add_inv_eq hb hz₁, rpow_one_add_inv_eq hb hz₂,
    sub_pow_succ_eq_mul_sum b s₂ s₁, mul_div_cancel_left₀ _ hsub_ne]

/-- For $b > 0$ and $0 < z_1 < z_2$, the auxiliary quantity $T$ satisfies
$(b + 1) z_1 < T < (b + 1) z_2$. -/
theorem linearMinimaxT_bounds {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    ((b : ℝ) + 1) * z₁ < linearMinimaxT b z₁ z₂ ∧
      linearMinimaxT b z₁ z₂ < ((b : ℝ) + 1) * z₂ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hz₂ : 0 < z₂ := hz₁.trans hz₁₂
  set s₁ := z₁ ^ (1 / (b : ℝ))
  set s₂ := z₂ ^ (1 / (b : ℝ))
  have hs₁_pos : 0 < s₁ := Real.rpow_pos_of_pos hz₁ _
  have hs₁₂ : s₁ < s₂ := Real.rpow_lt_rpow hz₁.le hz₁₂ (one_div_pos.mpr hb_pos)
  have hs₁_pow : s₁ ^ b = z₁ := rpow_inv_nat_pow hb hz₁.le
  have hs₂_pow : s₂ ^ b = z₂ := rpow_inv_nat_pow hb hz₂.le
  rw [linearMinimaxT_eq_sum hb hz₁ hz₁₂]
  constructor
  · have hlt : ∑ _j ∈ Finset.range (b + 1), s₁ ^ b <
        ∑ j ∈ Finset.range (b + 1), s₂ ^ j * s₁ ^ (b - j) := by
      refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨b, Finset.mem_range.mpr (Nat.lt_succ_self b), ?_⟩
      · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc s₁ ^ b = s₁ ^ j * s₁ ^ (b - j) := by rw [← pow_add, Nat.add_sub_of_le hjb]
          _ ≤ s₂ ^ j * s₁ ^ (b - j) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs₁_pos.le hs₁₂.le j) (by positivity)
      · rw [Nat.sub_self, pow_zero, mul_one]
        exact pow_lt_pow_left₀ hs₁₂ hs₁_pos.le hb.ne'
    have hconst : ∑ _j ∈ Finset.range (b + 1), s₁ ^ b = ((b : ℝ) + 1) * z₁ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs₁_pow]
      push_cast; ring
    rw [← hconst]
    exact hlt
  · have hlt : ∑ j ∈ Finset.range (b + 1), s₂ ^ j * s₁ ^ (b - j) <
        ∑ _j ∈ Finset.range (b + 1), s₂ ^ b := by
      refine Finset.sum_lt_sum (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (Nat.succ_pos b), ?_⟩
      · have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc s₂ ^ j * s₁ ^ (b - j)
            ≤ s₂ ^ j * s₂ ^ (b - j) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₁_pos.le hs₁₂.le _) (by positivity)
          _ = s₂ ^ b := by rw [← pow_add, Nat.add_sub_of_le hjb]
      · rw [pow_zero, one_mul, Nat.sub_zero]
        exact pow_lt_pow_left₀ hs₁₂ hs₁_pos.le hb.ne'
    have hconst : ∑ _j ∈ Finset.range (b + 1), s₂ ^ b = ((b : ℝ) + 1) * z₂ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hs₂_pow]
      push_cast; ring
    rw [← hconst]
    exact hlt

private lemma endpoint_g_eq_V {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    z₁ ^ (1 / (b : ℝ)) * (linearMinimaxT b z₁ z₂ - z₁) = linearMinimaxV b z₁ z₂ ∧
      z₂ ^ (1 / (b : ℝ)) * (linearMinimaxT b z₁ z₂ - z₂) = linearMinimaxV b z₁ z₂ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hz₂ : 0 < z₂ := hz₁.trans hz₁₂
  set s₁ := z₁ ^ (1 / (b : ℝ))
  set s₂ := z₂ ^ (1 / (b : ℝ))
  have hs₁₂ : s₁ < s₂ := Real.rpow_lt_rpow hz₁.le hz₁₂ (one_div_pos.mpr hb_pos)
  have hsub_ne : s₂ - s₁ ≠ 0 := (sub_pos.mpr hs₁₂).ne'
  have hz₁_pow : z₁ ^ (1 + 1 / (b : ℝ)) = z₁ * s₁ := by
    rw [Real.rpow_add hz₁, Real.rpow_one]
  have hz₂_pow : z₂ ^ (1 + 1 / (b : ℝ)) = z₂ * s₂ := by
    rw [Real.rpow_add hz₂, Real.rpow_one]
  have hmul : (z₁ * z₂) ^ (1 / (b : ℝ)) = s₁ * s₂ := Real.mul_rpow hz₁.le hz₂.le
  rw [linearMinimaxT_def, linearMinimaxV_def, hz₁_pow, hz₂_pow, hmul]
  change s₁ * ((z₂ * s₂ - z₁ * s₁) / (s₂ - s₁) - z₁) = s₁ * s₂ * (z₂ - z₁) / (s₂ - s₁) ∧
    s₂ * ((z₂ * s₂ - z₁ * s₁) / (s₂ - s₁) - z₂) = s₁ * s₂ * (z₂ - z₁) / (s₂ - s₁)
  constructor <;> { field_simp [hsub_ne]; ring }

private lemma mid_g_eq_U {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    (linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1)) ^ (1 / (b : ℝ)) *
        (linearMinimaxT b z₁ z₂ - linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1)) =
      linearMinimaxU b z₁ z₂ := by
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hT_pos : 0 < linearMinimaxT b z₁ z₂ :=
    (mul_pos hb1_pos hz₁).trans (linearMinimaxT_bounds hb hz₁ hz₁₂).1
  have hm_pos : 0 < linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) := div_pos hT_pos hb1_pos
  have hdiff : linearMinimaxT b z₁ z₂ - linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) =
      (b : ℝ) * (linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1)) := by
    field_simp [hb1_pos.ne']
    ring
  rw [hdiff, linearMinimaxU_def, Real.rpow_add hm_pos, Real.rpow_one]
  ring

private lemma strictMono_strictAnti_poly_aux {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    let T := linearMinimaxT b z₁ z₂
    let s₁ := z₁ ^ (1 / (b : ℝ))
    let s₂ := z₂ ^ (1 / (b : ℝ))
    let sm := (T / ((b : ℝ) + 1)) ^ (1 / (b : ℝ))
    StrictMonoOn (fun s : ℝ ↦ T * s - s ^ (b + 1)) (Set.Icc s₁ sm) ∧
      StrictAntiOn (fun s : ℝ ↦ T * s - s ^ (b + 1)) (Set.Icc sm s₂) := by
  intro T s₁ s₂ sm
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  obtain ⟨hT_lo, hT_hi⟩ := linearMinimaxT_bounds hb hz₁ hz₁₂
  have hm_lo : z₁ < T / ((b : ℝ) + 1) := (lt_div_iff₀ hb1_pos).mpr (by linarith)
  have hm_hi : T / ((b : ℝ) + 1) < z₂ := (div_lt_iff₀ hb1_pos).mpr (by linarith)
  have hm_pos : 0 < T / ((b : ℝ) + 1) := hz₁.trans hm_lo
  have hsm_pow : sm ^ b = T / ((b : ℝ) + 1) := rpow_inv_nat_pow hb hm_pos.le
  set h : ℝ → ℝ := fun s ↦ T * s - s ^ (b + 1)
  have hh_cont : Continuous h := by fun_prop
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (T - ((b + 1 : ℕ) : ℝ) * s ^ b) s := fun s ↦ by
    have hd1 : HasDerivAt (fun t : ℝ ↦ T * t) T s := by simpa using (hasDerivAt_id s).const_mul T
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ (b + 1)) (((b + 1 : ℕ) : ℝ) * s ^ b) s := by
      simpa using hasDerivAt_pow (b + 1) s
    exact hd1.sub hd2
  constructor
  · refine strictMonoOn_of_deriv_pos (convex_Icc s₁ sm) hh_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hh_deriv s).deriv]
    have hs_pos : 0 < s := (Real.rpow_pos_of_pos hz₁ _).trans hs.1
    have hpow_lt : s ^ b < T / ((b : ℝ) + 1) := by
      rw [← hsm_pow]
      exact pow_lt_pow_left₀ hs.2 hs_pos.le hb.ne'
    have hmul_lt : ((b : ℝ) + 1) * s ^ b < T := by
      have := (lt_div_iff₀ hb1_pos).mp hpow_lt
      linarith
    push_cast
    linarith
  · refine strictAntiOn_of_deriv_neg (convex_Icc sm s₂) hh_cont.continuousOn fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hh_deriv s).deriv]
    have hsm_pos : 0 < sm := Real.rpow_pos_of_pos hm_pos _
    have hpow_gt : T / ((b : ℝ) + 1) < s ^ b := by
      rw [← hsm_pow]
      exact pow_lt_pow_left₀ hs.1 hsm_pos.le hb.ne'
    have hmul_gt : T < ((b : ℝ) + 1) * s ^ b := by
      have := (div_lt_iff₀ hb1_pos).mp hpow_gt
      linarith
    push_cast
    linarith

/-- For $b > 0$ and $0 < z_1 < z_2$, the auxiliary quantity $V$ is strictly positive. -/
theorem linearMinimaxV_pos {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    0 < linearMinimaxV b z₁ z₂ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hz₂ : 0 < z₂ := hz₁.trans hz₁₂
  have hs₁₂ : z₁ ^ (1 / (b : ℝ)) < z₂ ^ (1 / (b : ℝ)) :=
    Real.rpow_lt_rpow hz₁.le hz₁₂ (one_div_pos.mpr hb_pos)
  rw [linearMinimaxV_def]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos (mul_pos hz₁ hz₂) _) (sub_pos.mpr hz₁₂))
    (sub_pos.mpr hs₁₂)

/-- For $b > 0$ and $0 < z_1 < z_2$, the auxiliary quantities satisfy $V < U$. -/
theorem linearMinimaxV_lt_linearMinimaxU {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    linearMinimaxV b z₁ z₂ < linearMinimaxU b z₁ z₂ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  obtain ⟨hT_lo, _⟩ := linearMinimaxT_bounds hb hz₁ hz₁₂
  have hm_lo : z₁ < linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) :=
    (lt_div_iff₀ hb1_pos).mpr (by linarith)
  have hm_pos : 0 < linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) := hz₁.trans hm_lo
  set T := linearMinimaxT b z₁ z₂
  set s₁ := z₁ ^ (1 / (b : ℝ))
  set sm := (T / ((b : ℝ) + 1)) ^ (1 / (b : ℝ))
  have hlt_s : s₁ < sm := Real.rpow_lt_rpow hz₁.le hm_lo (one_div_pos.mpr hb_pos)
  obtain ⟨hmono, _⟩ := strictMono_strictAnti_poly_aux hb hz₁ hz₁₂
  have hstep := hmono (Set.left_mem_Icc.mpr hlt_s.le) (Set.right_mem_Icc.mpr hlt_s.le) hlt_s
  have hs₁_val : T * s₁ - s₁ ^ (b + 1) = linearMinimaxV b z₁ z₂ := by
    rw [pow_succ', ← rpow_inv_nat_pow hb hz₁.le]
    have h1 := (endpoint_g_eq_V hb hz₁ hz₁₂).1
    dsimp only [s₁, T] at h1 ⊢
    rw [rpow_inv_nat_pow hb hz₁.le]
    linarith
  have hsm_val : T * sm - sm ^ (b + 1) = linearMinimaxU b z₁ z₂ := by
    rw [pow_succ, rpow_inv_nat_pow hb hm_pos.le]
    have h2 := mid_g_eq_U hb hz₁ hz₁₂
    dsimp only [sm, T] at h2 ⊢
    linarith
  linarith

private lemma g_bounds_on_Icc {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) {z : ℝ} (hz : z ∈ Set.Icc z₁ z₂) :
    linearMinimaxV b z₁ z₂ ≤ z ^ (1 / (b : ℝ)) * (linearMinimaxT b z₁ z₂ - z) ∧
      z ^ (1 / (b : ℝ)) * (linearMinimaxT b z₁ z₂ - z) ≤ linearMinimaxU b z₁ z₂ := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  have hz_pos : 0 < z := lt_of_lt_of_le hz₁ hz.1
  have hz₂_pos : 0 < z₂ := hz₁.trans hz₁₂
  obtain ⟨hT_lo, hT_hi⟩ := linearMinimaxT_bounds hb hz₁ hz₁₂
  have hm_lo : z₁ < linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) :=
    (lt_div_iff₀ hb1_pos).mpr (by linarith)
  have hm_pos : 0 < linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) := hz₁.trans hm_lo
  set T := linearMinimaxT b z₁ z₂
  set s₁ := z₁ ^ (1 / (b : ℝ))
  set s₂ := z₂ ^ (1 / (b : ℝ))
  set sm := (T / ((b : ℝ) + 1)) ^ (1 / (b : ℝ))
  set s := z ^ (1 / (b : ℝ))
  have hs₁_le : s₁ ≤ s := Real.rpow_le_rpow hz₁.le hz.1 (one_div_pos.mpr hb_pos).le
  have hs_le₂ : s ≤ s₂ := Real.rpow_le_rpow hz_pos.le hz.2 (one_div_pos.mpr hb_pos).le
  obtain ⟨hmono, hanti⟩ := strictMono_strictAnti_poly_aux hb hz₁ hz₁₂
  have hg_s : s * (T - z) = T * s - s ^ (b + 1) := by
    rw [pow_succ, rpow_inv_nat_pow hb hz_pos.le]; ring
  have hg_s₁ : T * s₁ - s₁ ^ (b + 1) = linearMinimaxV b z₁ z₂ := by
    rw [pow_succ, rpow_inv_nat_pow hb hz₁.le]
    linarith [(endpoint_g_eq_V hb hz₁ hz₁₂).1]
  have hg_s₂ : T * s₂ - s₂ ^ (b + 1) = linearMinimaxV b z₁ z₂ := by
    rw [pow_succ, rpow_inv_nat_pow hb hz₂_pos.le]
    linarith [(endpoint_g_eq_V hb hz₁ hz₁₂).2]
  have hg_sm : T * sm - sm ^ (b + 1) = linearMinimaxU b z₁ z₂ := by
    rw [pow_succ, rpow_inv_nat_pow hb hm_pos.le]
    linarith [mid_g_eq_U hb hz₁ hz₁₂]
  rw [hg_s]
  rcases le_total s sm with hle | hge
  · have hs₁_mem : s₁ ∈ Set.Icc s₁ sm := ⟨le_rfl, hs₁_le.trans hle⟩
    have hs_mem : s ∈ Set.Icc s₁ sm := ⟨hs₁_le, hle⟩
    have hsm_mem : sm ∈ Set.Icc s₁ sm := ⟨hs₁_le.trans hle, le_rfl⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hs₁_le with heq | hlt
      · rw [← heq, hg_s₁]
      · exact hg_s₁ ▸ (hmono hs₁_mem hs_mem hlt).le
    · rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, hg_sm]
      · exact hg_sm ▸ (hmono hs_mem hsm_mem hlt).le
  · have hsm_mem : sm ∈ Set.Icc sm s₂ := ⟨le_rfl, hge.trans hs_le₂⟩
    have hs_mem : s ∈ Set.Icc sm s₂ := ⟨hge, hs_le₂⟩
    have hs₂_mem : s₂ ∈ Set.Icc sm s₂ := ⟨hge.trans hs_le₂, le_rfl⟩
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hs_le₂ with heq | hlt
      · rw [heq, hg_s₂]
      · exact hg_s₂ ▸ (hanti hs_mem hs₂_mem hlt).le
    · rcases eq_or_lt_of_le hge with heq | hlt
      · rw [← heq, hg_sm]
      · exact hg_sm ▸ (hanti hsm_mem hs_mem hlt).le

/-- For $b > 0$ and $0 < z_1 < z_2$, the linear minimax slope $c_1$ is strictly negative. -/
theorem linearMinimaxC1_neg {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    linearMinimaxC1 b z₁ z₂ < 0 := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  rw [linearMinimaxC1_def]
  exact div_neg_of_neg_of_pos (by norm_num) (by linarith)

/-- For $b > 0$ and $0 < z_1 < z_2$, the interior stationary point simplifies to
$z_{\mathrm{mid}} = T / (b + 1)$. -/
theorem linearMinimaxMid_eq_div {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    linearMinimaxMid b z₁ z₂ = linearMinimaxT b z₁ z₂ / ((b : ℝ) + 1) := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  have hsum_ne : linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂ ≠ 0 := by linarith
  have hb1_ne : (b : ℝ) + 1 ≠ 0 := by positivity
  rw [linearMinimaxMid_def, linearMinimaxC0_def, linearMinimaxC1_def]
  field_simp [hsum_ne, hb1_ne]

/-- For $b > 0$ and $0 < z_1 < z_2$, $z_{\mathrm{mid}}$ lies strictly inside $(z_1, z_2)$. -/
theorem linearMinimaxMid_mem_Ioo {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    linearMinimaxMid b z₁ z₂ ∈ Set.Ioo z₁ z₂ := by
  have hb1_pos : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  obtain ⟨hlo, hhi⟩ := linearMinimaxT_bounds hb hz₁ hz₁₂
  rw [linearMinimaxMid_eq_div hb hz₁ hz₁₂]
  exact ⟨(lt_div_iff₀ hb1_pos).mpr (by linarith), (div_lt_iff₀ hb1_pos).mpr (by linarith)⟩

/-- For $b > 0$ and $0 < z_1 < z_2$, the linear minimax error satisfies $0 < \epsilon < 1$. -/
theorem linearMinimaxEps_mem_Ioo {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    linearMinimaxEps b z₁ z₂ ∈ Set.Ioo 0 1 := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  rw [linearMinimaxEps_def]
  exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- At the interior point $z_{\mathrm{mid}}$, the derivative of the linear minimax relative-error
function vanishes. -/
theorem hasDerivAt_linearMinimax_mid {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    HasDerivAt (fun z : ℝ ↦ 1 - z ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval z)
      0 (linearMinimaxMid b z₁ z₂) := by
  have hmid_pos : 0 < linearMinimaxMid b z₁ z₂ :=
    hz₁.trans (linearMinimaxMid_mem_Ioo hb hz₁ hz₁₂).1
  have hc₁_ne : linearMinimaxC1 b z₁ z₂ ≠ 0 := (linearMinimaxC1_neg hb hz₁ hz₁₂).ne
  have hd := hasDerivAt_linearRelError hb (linearMinimaxC0 b z₁ z₂) (linearMinimaxC1 b z₁ z₂)
    hmid_pos
  have hzero : -(1 / (b : ℝ)) * (linearMinimaxMid b z₁ z₂) ^ (1 / (b : ℝ) - 1) *
      (linearMinimaxC0 b z₁ z₂ +
        ((b : ℝ) + 1) * linearMinimaxC1 b z₁ z₂ * linearMinimaxMid b z₁ z₂) = 0 :=
    (deriv_linearRelError_eq_zero_iff hb hc₁_ne hmid_pos).mpr (linearMinimaxMid_def b z₁ z₂)
  rw [hzero] at hd
  simpa [eval_linearMinimaxPoly] using hd

private lemma linearMinimax_relError_eq_formula {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) (z : ℝ) :
    1 - z ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval z =
      (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂ -
        2 * (z ^ (1 / (b : ℝ)) * (linearMinimaxT b z₁ z₂ - z))) /
        (linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂) := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  have hsum_ne : linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂ ≠ 0 := by linarith
  rw [eval_linearMinimaxPoly, linearMinimaxC0_def, linearMinimaxC1_def]
  field_simp [hsum_ne]
  ring

/-- **Three-point equioscillation of the closed-form linear minimax polynomial**: the relative
error equals $+\epsilon$ at $z_1$, $-\epsilon$ at $z_{\mathrm{mid}}$, and $+\epsilon$ at $z_2$. -/
theorem linearMinimax_equioscillation_endpoints {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    1 - z₁ ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval z₁ =
        linearMinimaxEps b z₁ z₂ ∧
      1 - (linearMinimaxMid b z₁ z₂) ^ (1 / (b : ℝ)) *
          (linearMinimaxPoly b z₁ z₂).eval (linearMinimaxMid b z₁ z₂) =
        -linearMinimaxEps b z₁ z₂ ∧
      1 - z₂ ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval z₂ =
        linearMinimaxEps b z₁ z₂ := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  have hsum_ne : linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂ ≠ 0 := by linarith
  obtain ⟨hg₁, hg₂⟩ := endpoint_g_eq_V hb hz₁ hz₁₂
  have hg_mid : (linearMinimaxMid b z₁ z₂) ^ (1 / (b : ℝ)) *
      (linearMinimaxT b z₁ z₂ - linearMinimaxMid b z₁ z₂) = linearMinimaxU b z₁ z₂ := by
    rw [linearMinimaxMid_eq_div hb hz₁ hz₁₂]
    exact mid_g_eq_U hb hz₁ hz₁₂
  refine ⟨?_, ?_, ?_⟩
  · rw [linearMinimax_relError_eq_formula hb hz₁ hz₁₂ z₁, hg₁, linearMinimaxEps_def]
    ring
  · rw [linearMinimax_relError_eq_formula hb hz₁ hz₁₂, hg_mid, linearMinimaxEps_def]
    ring
  · rw [linearMinimax_relError_eq_formula hb hz₁ hz₁₂ z₂, hg₂, linearMinimaxEps_def]
    ring

/-- On the entire interval $[z_1, z_2]$, the relative error of `linearMinimaxPoly b z₁ z₂` has
magnitude at most `linearMinimaxEps b z₁ z₂`. -/
theorem abs_linearMinimax_relError_le {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) {z : ℝ} (hz : z ∈ Set.Icc z₁ z₂) :
    |1 - z ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval z| ≤
      linearMinimaxEps b z₁ z₂ := by
  have hV := linearMinimaxV_pos hb hz₁ hz₁₂
  have hVU := linearMinimaxV_lt_linearMinimaxU hb hz₁ hz₁₂
  have hsum_pos : 0 < linearMinimaxU b z₁ z₂ + linearMinimaxV b z₁ z₂ := by linarith
  obtain ⟨hlo, hhi⟩ := g_bounds_on_Icc hb hz₁ hz₁₂ hz
  rw [linearMinimax_relError_eq_formula hb hz₁ hz₁₂ z, linearMinimaxEps_def, abs_le]
  constructor
  · rw [← neg_div, div_le_div_iff_of_pos_right hsum_pos]
    linarith
  · rw [div_le_div_iff_of_pos_right hsum_pos]
    linarith

/-- The uniform weighted residual norm of `linearMinimaxPoly b z₁ z₂` on $[z_1, z_2]$ equals
`linearMinimaxEps b z₁ z₂`. -/
theorem norm_linearMinimaxPoly_eq_eps {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) :
    ‖posRootWeight b hz₁ *
        (invRootMap b hz₁ - (linearMinimaxPoly b z₁ z₂).toContinuousMapOn (Set.Icc z₁ z₂))‖ =
      linearMinimaxEps b z₁ z₂ := by
  have hε_pos : 0 < linearMinimaxEps b z₁ z₂ := (linearMinimaxEps_mem_Ioo hb hz₁ hz₁₂).1
  refine le_antisymm ?_ ?_
  · refine (ContinuousMap.norm_le _ hε_pos.le).mpr fun z ↦ ?_
    rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply]
    exact abs_linearMinimax_relError_le hb hz₁ hz₁₂ z.2
  · let t₁ : Set.Icc z₁ z₂ := ⟨z₁, Set.left_mem_Icc.mpr hz₁₂.le⟩
    have hle := ContinuousMap.norm_coe_le_norm
      (posRootWeight b hz₁ *
        (invRootMap b hz₁ - (linearMinimaxPoly b z₁ z₂).toContinuousMapOn (Set.Icc z₁ z₂))) t₁
    rw [Real.norm_eq_abs, posRootWeight_mul_sub_apply,
      (linearMinimax_equioscillation_endpoints hb hz₁ hz₁₂).1, abs_of_pos hε_pos] at hle
    exact hle

/-- `linearMinimaxPoly b z₁ z₂` satisfies degree-$1$ weighted Chebyshev equioscillation for
`invRootMap b hz₁` with weight `posRootWeight b hz₁` on $[z_1, z_2]$. -/
theorem isWeightedUniformEquioscillatingOn_linearMinimaxPoly {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    Polynomial.IsWeightedUniformEquioscillatingOn z₁ z₂ 1 (posRootWeight b hz₁)
      (invRootMap b hz₁) (linearMinimaxPoly b z₁ z₂) := by
  obtain ⟨hmid_lo, hmid_hi⟩ := linearMinimaxMid_mem_Ioo hb hz₁ hz₁₂
  obtain ⟨he₁, he_mid, he₂⟩ := linearMinimax_equioscillation_endpoints hb hz₁ hz₁₂
  let x : Fin 3 → ℝ := ![z₁, linearMinimaxMid b z₁ z₂, z₂]
  have hx : ∀ k : Fin 3, x k ∈ Set.Icc z₁ z₂ := fun k ↦ by
    fin_cases k
    · exact ⟨le_rfl, hz₁₂.le⟩
    · exact ⟨hmid_lo.le, hmid_hi.le⟩
    · exact ⟨hz₁₂.le, le_rfl⟩
  have hx_mono : StrictMono x := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp at hij
    · exact hmid_lo
    · exact hz₁₂
    · exact hmid_hi
  refine Polynomial.isWeightedUniformEquioscillatingOn_iff.mpr
    ⟨linearMinimaxPoly_mem_degreeLE b z₁ z₂, x, hx, 1, hx_mono, Or.inl rfl, fun k ↦ ?_⟩
  rw [norm_linearMinimaxPoly_eq_eps hb hz₁ hz₁₂]
  have hres : ∀ t : Set.Icc z₁ z₂,
      posRootWeight b hz₁ t * (invRootMap b hz₁ t - (linearMinimaxPoly b z₁ z₂).eval t.1) =
        1 - t.1 ^ (1 / (b : ℝ)) * (linearMinimaxPoly b z₁ z₂).eval t.1 :=
    fun t ↦ posRootWeight_mul_sub_apply b hz₁ (linearMinimaxPoly b z₁ z₂) t
  rw [hres ⟨x k, hx k⟩]
  fin_cases k
  · simpa [x] using he₁
  · simpa [x] using he_mid
  · simpa [x] using he₂

/-- The degree-$1$ best relative uniform error of $z^{-1/b}$ on $[z_1, z_2]$ equals
`linearMinimaxEps b z₁ z₂`. -/
theorem weightedBestUniformError_one_eq_linearMinimaxEps {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    Polynomial.weightedBestUniformError z₁ z₂ 1 (posRootWeight b hz₁) (invRootMap b hz₁) =
      linearMinimaxEps b z₁ z₂ := by
  have heq :=
    (Polynomial.weightedBestUniformError_eq_norm_iff_isWeightedUniformEquioscillatingOn hz₁₂ 1
      (posRootWeight_pos b hz₁) (invRootMap b hz₁) (linearMinimaxPoly_mem_degreeLE b z₁ z₂)).mpr
      (isWeightedUniformEquioscillatingOn_linearMinimaxPoly hb hz₁ hz₁₂)
  rw [← heq, norm_linearMinimaxPoly_eq_eps hb hz₁ hz₁₂]

/-- The degree-$1$ weighted best uniform approximant to $z^{-1/b}$ on $[z_1, z_2]$ with weight
$z^{1/b}$ is `linearMinimaxPoly b z₁ z₂`. -/
theorem weightedBestUniformApproximant_one_eq_linearMinimaxPoly {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ}
    (hz₁ : 0 < z₁) (hz₁₂ : z₁ < z₂) :
    Polynomial.weightedBestUniformApproximant z₁ z₂ 1 (posRootWeight b hz₁) (invRootMap b hz₁) =
      linearMinimaxPoly b z₁ z₂ :=
  Polynomial.weightedBestUniformApproximant_eq_of_norm_eq hz₁₂ (posRootWeight_pos b hz₁)
    (linearMinimaxPoly_mem_degreeLE b z₁ z₂)
    (by rw [norm_linearMinimaxPoly_eq_eps hb hz₁ hz₁₂,
      weightedBestUniformError_one_eq_linearMinimaxEps hb hz₁ hz₁₂])

/-- **Uniqueness of the linear minimax polynomial**: any polynomial $p$ of degree at most $1$
achieving relative uniform error at most `linearMinimaxEps b z₁ z₂` on $[z_1, z_2]$ equals
`linearMinimaxPoly b z₁ z₂`. -/
theorem eq_linearMinimaxPoly_of_norm_le {b : ℕ} (hb : 0 < b) {z₁ z₂ : ℝ} (hz₁ : 0 < z₁)
    (hz₁₂ : z₁ < z₂) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 1)
    (hle : ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ ≤
      linearMinimaxEps b z₁ z₂) :
    p = linearMinimaxPoly b z₁ z₂ := by
  have hnorm_eq :
      ‖posRootWeight b hz₁ * (invRootMap b hz₁ - p.toContinuousMapOn (Set.Icc z₁ z₂))‖ =
        Polynomial.weightedBestUniformError z₁ z₂ 1 (posRootWeight b hz₁) (invRootMap b hz₁) := by
    refine le_antisymm ?_ (Polynomial.weightedBestUniformError_le_of_mem_degreeLE _ _ hp)
    rwa [weightedBestUniformError_one_eq_linearMinimaxEps hb hz₁ hz₁₂]
  have hopt_poly :
      ‖posRootWeight b hz₁ *
          (invRootMap b hz₁ - (linearMinimaxPoly b z₁ z₂).toContinuousMapOn (Set.Icc z₁ z₂))‖ =
        Polynomial.weightedBestUniformError z₁ z₂ 1 (posRootWeight b hz₁) (invRootMap b hz₁) := by
    rw [norm_linearMinimaxPoly_eq_eps hb hz₁ hz₁₂,
      weightedBestUniformError_one_eq_linearMinimaxEps hb hz₁ hz₁₂]
  exact Polynomial.eq_of_norm_mul_sub_eq_weightedBestUniformError hz₁₂ (posRootWeight_pos b hz₁)
    hp (linearMinimaxPoly_mem_degreeLE b z₁ z₂) hnorm_eq hopt_poly

end

end Papers.arxiv_2307_15600

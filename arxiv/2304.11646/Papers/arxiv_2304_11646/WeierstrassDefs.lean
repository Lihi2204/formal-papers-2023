module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2304_11646.RoughPathDefs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Scalar and Vector Weierstrass Functions and Canonical Scalar Rough-Path Lifts

Formalization of scalar and vector-valued cosine and sine Weierstrass series, $(a, b)$ versus
$(b, \alpha)$ parameter equivalence, smoothness and derivatives of partial sums, uniform
convergence, $[1, 2]$ reflection symmetry, and the canonical scalar step-two rough-path lift
from Sections 1 and 3 of `arXiv:2304.11646` (`main.tex`).

## Main declarations

- **Scalar and vector Weierstrass series**: `weierstrassCosAB`, `weierstrassCosABTrunc`,
  `weierstrassCos`, `weierstrassCosTrunc`, `weierstrassSin`, `weierstrassSinTrunc`,
  `weierstrass_param_equiv`, `deriv_weierstrassCosTrunc`, `deriv_weierstrassSinTrunc`,
  `tendstoUniformly_weierstrassCosTrunc`, `weierstrassCos_two_sub`, `weierstrassVec`,
  `weierstrassVecTrunc`, `weierstrassVecAB`, `weierstrassVecABTrunc`, `weierstrassSinVec`,
  `weierstrassSinVecTrunc`, `weierstrassVec_param_equiv`.
- **Canonical scalar rough-path lift**: `scalarToEuclid`, `scalarIteratedIntegral`,
  `isRoughPathAbove_scalarIteratedIntegral`, `isGeometricStepTwo_scalarIteratedIntegral`,
  `mem_geometricHolderRoughPathSet_scalarIteratedIntegral`, `isRoughPathAbove_scalarToEuclid`.

## Source correspondence

- Sec. 1 (lines 60–61 & 81): `scalarIteratedIntegral`, `isRoughPathAbove_scalarIteratedIntegral`,
  `isGeometricStepTwo_scalarIteratedIntegral`.
- Thm. 1.1 & Sec. 3: `weierstrassCosAB`,
  `weierstrassCosABTrunc`, `weierstrassCos`, `weierstrassCosTrunc`, `weierstrass_param_equiv`,
  `weierstrassVec`, `weierstrassVecTrunc`, `weierstrassVecAB`, `weierstrassVecABTrunc`,
  `weierstrassVec_param_equiv`.
- Fig. 1 (`\label{fig:two-Weierstrass-functions}`, line 92): `weierstrassCosAB_two_sub`,
  `weierstrassCos_two_sub`, `weierstrassVec_two_sub`, `weierstrassVec_one_add_eq_one_sub`.
- Rem. 3.6: `weierstrassSin`, `weierstrassSinTrunc`,
  `weierstrassSinVec`, `weierstrassSinVecTrunc`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Scalar Weierstrass functions, parameter equivalence, calculus, and $[1, 2]$ symmetry -/

/-- Scalar $(a, b)$-parameterized cosine Weierstrass function
$W_{a, b}(t) = \sum_{n=0}^\infty a^n \cos(b^n \pi t)$. -/
noncomputable def weierstrassCosAB (a : ℝ) (b : ℕ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassCosAB_def (a : ℝ) (b : ℕ) (t : ℝ) :
    weierstrassCosAB a b t = ∑' n : ℕ, a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Partial sum $W_{a, b, N}(t) = \sum_{n=0}^N a^n \cos(b^n \pi t)$ of `weierstrassCosAB`. -/
noncomputable def weierstrassCosABTrunc (a : ℝ) (b : ℕ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassCosABTrunc_def (a : ℝ) (b : ℕ) (N : ℕ) (t : ℝ) :
    weierstrassCosABTrunc a b N t =
      ∑ n ∈ Finset.range (N + 1), a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Scalar $(b, \alpha)$-parameterized cosine Weierstrass function
$W_{b, \alpha}(t) = \sum_{n=0}^\infty b^{-n\alpha} \cos(b^n \pi t)$. -/
noncomputable def weierstrassCos (b : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (b : ℝ) ^ (-(n : ℝ) * α) * Real.cos ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassCos_def (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassCos b α t =
      ∑' n : ℕ, (b : ℝ) ^ (-(n : ℝ) * α) * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Partial sum $W_{b, \alpha, N}(t) = \sum_{n=0}^N b^{-n\alpha} \cos(b^n \pi t)$ of
`weierstrassCos`. -/
noncomputable def weierstrassCosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) * Real.cos ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassCosTrunc_def (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassCosTrunc b α N t =
      ∑ n ∈ Finset.range (N + 1),
        (b : ℝ) ^ (-(n : ℝ) * α) * Real.cos ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Scalar $(b, \alpha)$-parameterized sine Weierstrass function
$\sum_{n=0}^\infty b^{-n\alpha} \sin(b^n \pi t)$. -/
noncomputable def weierstrassSin (b : ℕ) (α : ℝ) (t : ℝ) : ℝ :=
  ∑' n : ℕ, (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassSin_def (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassSin b α t =
      ∑' n : ℕ, (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t) := rfl

/-- Partial sum $\sum_{n=0}^N b^{-n\alpha} \sin(b^n \pi t)$ of `weierstrassSin`. -/
noncomputable def weierstrassSinTrunc (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t)

theorem weierstrassSinTrunc_def (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassSinTrunc b α N t =
      ∑ n ∈ Finset.range (N + 1),
        (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t) := rfl

private lemma rpow_neg_natCast_mul (b : ℕ) (α : ℝ) (n : ℕ) :
    (b : ℝ) ^ (-(n : ℝ) * α) = ((b : ℝ) ^ (-α)) ^ n := by
  rw [show -(n : ℝ) * α = (-α) * (n : ℝ) by ring, Real.rpow_mul (Nat.cast_nonneg b),
    Real.rpow_natCast]

private lemma rpow_neg_lt_one {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    (b : ℝ) ^ (-α) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < b by omega)) (neg_lt_zero.mpr hα)

private lemma rpow_neg_pos {b : ℕ} (hb : 2 ≤ b) (α : ℝ) : 0 < (b : ℝ) ^ (-α) :=
  Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < b by omega)) (-α)

@[simp, grind =] theorem weierstrassCosABTrunc_zero (a : ℝ) (b : ℕ) (t : ℝ) :
    weierstrassCosABTrunc a b 0 t = Real.cos (Real.pi * t) := by simp [weierstrassCosABTrunc_def]

@[simp, grind =] theorem weierstrassCosTrunc_zero (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassCosTrunc b α 0 t = Real.cos (Real.pi * t) := by simp [weierstrassCosTrunc_def]

@[simp, grind =] theorem weierstrassSinTrunc_zero (b : ℕ) (α : ℝ) (t : ℝ) :
    weierstrassSinTrunc b α 0 t = Real.sin (Real.pi * t) := by simp [weierstrassSinTrunc_def]

@[simp, grind =] theorem weierstrassSin_zero (b : ℕ) (α : ℝ) :
    weierstrassSin b α 0 = 0 := by simp [weierstrassSin_def]

@[simp, grind =] theorem weierstrassSinTrunc_zero_right (b : ℕ) (α : ℝ) (N : ℕ) :
    weierstrassSinTrunc b α N 0 = 0 := by simp [weierstrassSinTrunc_def]

/-- Unconditional identity $W_{b, \alpha} = W_{b^{-\alpha}, b}$. -/
theorem weierstrassCos_eq_weierstrassCosAB_rpow (b : ℕ) (α : ℝ) :
    weierstrassCos b α = weierstrassCosAB ((b : ℝ) ^ (-α)) b := by
  ext t; simp only [weierstrassCos_def, weierstrassCosAB_def, rpow_neg_natCast_mul]

/-- Unconditional identity $W_{b, \alpha, N} = W_{b^{-\alpha}, b, N}$. -/
theorem weierstrassCosTrunc_eq_weierstrassCosABTrunc_rpow (b : ℕ) (α : ℝ) (N : ℕ) :
    weierstrassCosTrunc b α N = weierstrassCosABTrunc ((b : ℝ) ^ (-α)) b N := by
  ext t; simp only [weierstrassCosTrunc_def, weierstrassCosABTrunc_def, rpow_neg_natCast_mul]

private lemma summable_pow_mul_bounded {a : ℝ} (ha : |a| < 1) {g : ℕ → ℝ}
    (hg : ∀ n, |g n| ≤ 1) : Summable fun n : ℕ ↦ a ^ n * g n :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg a) ha) fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) n) (hg n)

private lemma abs_tsum_pow_tail_le {a : ℝ} (ha : |a| < 1) {g : ℕ → ℝ} (hg : ∀ k, |g k| ≤ 1)
    (N : ℕ) : |∑' k : ℕ, a ^ (N + 1 + k) * g k| ≤ (|a| / (1 - |a|)) * |a| ^ N := by
  have hmaj : Summable fun k : ℕ ↦ |a| ^ (N + 1) * |a| ^ k :=
    (summable_geometric_of_lt_one (abs_nonneg a) ha).mul_left (|a| ^ (N + 1))
  have hbound : ∀ k : ℕ, ‖a ^ (N + 1 + k) * g k‖ ≤ |a| ^ (N + 1) * |a| ^ k := fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg (abs_nonneg a) k) (hg k))
      (pow_nonneg (abs_nonneg a) (N + 1))
  have hs := hmaj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound
  calc
    |∑' k : ℕ, a ^ (N + 1 + k) * g k| ≤ ∑' k : ℕ, ‖a ^ (N + 1 + k) * g k‖ := by
      rw [← Real.norm_eq_abs]; exact norm_tsum_le_tsum_norm hs
    _ ≤ ∑' k : ℕ, |a| ^ (N + 1) * |a| ^ k := hs.tsum_le_tsum hbound hmaj
    _ = |a| ^ (N + 1) * (1 - |a|)⁻¹ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (abs_nonneg a) ha]
    _ = (|a| / (1 - |a|)) * |a| ^ N := by rw [pow_succ]; ring

/-- Summable `HasSum` representation of `weierstrassCosAB` whenever $|a| < 1$. -/
theorem hasSum_weierstrassCosAB {a : ℝ} (ha : |a| < 1) (b : ℕ) (t : ℝ) :
    HasSum (fun n : ℕ ↦ a ^ n * Real.cos ((b : ℝ) ^ n * Real.pi * t))
      (weierstrassCosAB a b t) :=
  (summable_pow_mul_bounded ha fun _ ↦ Real.abs_cos_le_one _).hasSum

/-- Summable `HasSum` representation of `weierstrassCos` for $b \ge 2$ and $\alpha > 0$. -/
theorem hasSum_weierstrassCos {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (b : ℝ) ^ (-(n : ℝ) * α) * Real.cos ((b : ℝ) ^ n * Real.pi * t))
      (weierstrassCos b α t) := by
  have ha : |(b : ℝ) ^ (-α)| < 1 := by
    rw [abs_of_pos (rpow_neg_pos hb α)]; exact rpow_neg_lt_one hb hα
  simpa only [rpow_neg_natCast_mul, weierstrassCos_eq_weierstrassCosAB_rpow] using
    hasSum_weierstrassCosAB ha b t

/-- Summable `HasSum` representation of `weierstrassSin` for $b \ge 2$ and $\alpha > 0$. -/
theorem hasSum_weierstrassSin {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    HasSum (fun n : ℕ ↦ (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t))
      (weierstrassSin b α t) := by
  have ha : |(b : ℝ) ^ (-α)| < 1 := by
    rw [abs_of_pos (rpow_neg_pos hb α)]; exact rpow_neg_lt_one hb hα
  have hs : Summable fun n : ℕ ↦
      (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t) := by
    simpa only [rpow_neg_natCast_mul] using
      summable_pow_mul_bounded ha fun _ ↦ Real.abs_sin_le_one _
  exact hs.hasSum

/-- Tail series representation of `weierstrassCosAB a b t - weierstrassCosABTrunc a b N t`. -/
theorem weierstrassCosAB_sub_weierstrassCosABTrunc {a : ℝ} (ha : |a| < 1) (b N : ℕ) (t : ℝ) :
    weierstrassCosAB a b t - weierstrassCosABTrunc a b N t =
      ∑' k : ℕ, a ^ (N + 1 + k) * Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * t) := by
  rw [weierstrassCosAB_def, weierstrassCosABTrunc_def,
    ← (hasSum_weierstrassCosAB ha b t).summable.sum_add_tsum_nat_add (N + 1)]
  simp only [add_sub_cancel_left, add_comm _ (N + 1)]

/-- Tail series representation of `weierstrassCos b α t - weierstrassCosTrunc b α N t`. -/
theorem weierstrassCos_sub_weierstrassCosTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (t : ℝ) : weierstrassCos b α t - weierstrassCosTrunc b α N t =
      ∑' k : ℕ, (b : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * α) *
        Real.cos ((b : ℝ) ^ (N + 1 + k) * Real.pi * t) := by
  rw [weierstrassCos_def, weierstrassCosTrunc_def,
    ← (hasSum_weierstrassCos hb hα t).summable.sum_add_tsum_nat_add (N + 1)]
  simp only [add_sub_cancel_left, add_comm _ (N + 1)]

/-- Tail series representation of `weierstrassSin b α t - weierstrassSinTrunc b α N t`. -/
theorem weierstrassSin_sub_weierstrassSinTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α)
    (N : ℕ) (t : ℝ) : weierstrassSin b α t - weierstrassSinTrunc b α N t =
      ∑' k : ℕ, (b : ℝ) ^ (-((N + 1 + k : ℕ) : ℝ) * α) *
        Real.sin ((b : ℝ) ^ (N + 1 + k) * Real.pi * t) := by
  rw [weierstrassSin_def, weierstrassSinTrunc_def,
    ← (hasSum_weierstrassSin hb hα t).summable.sum_add_tsum_nat_add (N + 1)]
  simp only [add_sub_cancel_left, add_comm _ (N + 1)]

private lemma rpow_neg_neg_log_div_log {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) ^ (-(-Real.log a / Real.log (b : ℝ))) = a := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  rw [neg_div, neg_neg, Real.rpow_def_of_pos (zero_lt_one.trans hb1),
    mul_div_cancel₀ _ (Real.log_pos hb1).ne', Real.exp_log ha]

/-- For $a > 0$ and $b \ge 2$, $\alpha = -\log a / \log b$ gives $W_{b, \alpha} = W_{a, b}$. -/
theorem weierstrassCos_neg_log_div_log {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 2 ≤ b) :
    weierstrassCos b (-Real.log a / Real.log (b : ℝ)) = weierstrassCosAB a b := by
  rw [weierstrassCos_eq_weierstrassCosAB_rpow, rpow_neg_neg_log_div_log ha hb]

/-- For $a > 0$ and $b \ge 2$, $\alpha = -\log a / \log b$ gives $W_{b, \alpha, N} =
W_{a, b, N}$. -/
theorem weierstrassCosTrunc_neg_log_div_log {a : ℝ} (ha : 0 < a) {b : ℕ} (hb : 2 ≤ b) (N : ℕ) :
    weierstrassCosTrunc b (-Real.log a / Real.log (b : ℝ)) N = weierstrassCosABTrunc a b N := by
  rw [weierstrassCosTrunc_eq_weierstrassCosABTrunc_rpow, rpow_neg_neg_log_div_log ha hb]

/-- Exact equivalence between $(a, b)$ and $(b, \alpha)$ Weierstrass parameterizations: for
$0 < a < 1$, $b \ge 2$, and $a b > 1$, $\alpha = -\log a / \log b$ satisfies $0 < \alpha < 1$,
$a = b^{-\alpha}$, $W_{b, \alpha} = W_{a, b}$, and $W_{b, \alpha, N} = W_{a, b, N}$. -/
theorem weierstrass_param_equiv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {b : ℕ} (hb : 2 ≤ b)
    (hab : 1 < a * (b : ℝ)) :
    let α := -Real.log a / Real.log (b : ℝ)
    (0 < α ∧ α < 1) ∧ a = (b : ℝ) ^ (-α) ∧ weierstrassCos b α = weierstrassCosAB a b ∧
      ∀ N : ℕ, weierstrassCosTrunc b α N = weierstrassCosABTrunc a b N := by
  intro α
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hlogab : 0 < Real.log a + Real.log (b : ℝ) := by
    rw [← Real.log_mul ha0.ne' (zero_lt_one.trans hb1).ne']; exact Real.log_pos hab
  exact ⟨⟨div_pos (neg_pos.mpr (Real.log_neg ha0 ha1)) hlogb, (div_lt_one hlogb).mpr (by linarith)⟩,
    (rpow_neg_neg_log_div_log ha0 hb).symm, weierstrassCos_neg_log_div_log ha0 hb,
    weierstrassCosTrunc_neg_log_div_log ha0 hb⟩

/-- Smoothness ($C^\infty$) of `weierstrassCosABTrunc`. -/
theorem contDiff_weierstrassCosABTrunc (a : ℝ) (b N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassCosABTrunc a b N) := by
  rw [funext (weierstrassCosABTrunc_def a b N)]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul
    (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Smoothness ($C^\infty$) of `weierstrassCosTrunc`. -/
theorem contDiff_weierstrassCosTrunc (b : ℕ) (α : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassCosTrunc b α N) := by
  rw [weierstrassCosTrunc_eq_weierstrassCosABTrunc_rpow]; exact contDiff_weierstrassCosABTrunc _ b N

/-- Smoothness ($C^\infty$) of `weierstrassSinTrunc`. -/
theorem contDiff_weierstrassSinTrunc (b : ℕ) (α : ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassSinTrunc b α N) := by
  rw [funext (weierstrassSinTrunc_def b α N)]
  exact ContDiff.sum fun n _ ↦ contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))

private lemma hasDerivAt_finset_sum {s : Finset ℕ} {f : ℕ → ℝ → ℝ} {f' : ℕ → ℝ} {r : ℝ}
    (h : ∀ n ∈ s, HasDerivAt (f n) (f' n) r) :
    HasDerivAt (fun x ↦ ∑ n ∈ s, f n x) (∑ n ∈ s, f' n) r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const r (0 : ℝ)
  | insert m s hms ih =>
    simp_rw [Finset.sum_insert hms]
    exact (h m (Finset.mem_insert_self m s)).add
      (ih fun n hn ↦ h n (Finset.mem_insert_of_mem hn))

private lemma hasDerivAt_weierstrassCosABTrunc (a : ℝ) (b N : ℕ) (r : ℝ) :
    HasDerivAt (weierstrassCosABTrunc a b N)
      (∑ n ∈ Finset.range (N + 1),
        a ^ n * (-(b : ℝ) ^ n * Real.pi * Real.sin ((b : ℝ) ^ n * Real.pi * r))) r := by
  rw [funext (weierstrassCosABTrunc_def a b N)]
  refine hasDerivAt_finset_sum fun n _ ↦ ?_
  have hlin := (hasDerivAt_id' r).const_mul ((b : ℝ) ^ n * Real.pi)
  exact (((Real.hasDerivAt_cos _).comp r hlin).const_mul (a ^ n)).congr_deriv (by ring)

/-- Explicit derivative formula for `weierstrassCosABTrunc`. -/
theorem deriv_weierstrassCosABTrunc (a : ℝ) (b N : ℕ) (r : ℝ) :
    deriv (weierstrassCosABTrunc a b N) r =
      ∑ n ∈ Finset.range (N + 1),
        a ^ n * (-(b : ℝ) ^ n * Real.pi * Real.sin ((b : ℝ) ^ n * Real.pi * r)) :=
  (hasDerivAt_weierstrassCosABTrunc a b N r).deriv

/-- Explicit derivative formula for `weierstrassCosTrunc`. -/
theorem deriv_weierstrassCosTrunc (b : ℕ) (α : ℝ) (N : ℕ) (r : ℝ) :
    deriv (weierstrassCosTrunc b α N) r =
      ∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) *
        (-(b : ℝ) ^ n * Real.pi * Real.sin ((b : ℝ) ^ n * Real.pi * r)) := by
  rw [weierstrassCosTrunc_eq_weierstrassCosABTrunc_rpow, deriv_weierstrassCosABTrunc]
  simp only [rpow_neg_natCast_mul]

/-- Explicit derivative formula for `weierstrassSinTrunc`. -/
theorem deriv_weierstrassSinTrunc (b : ℕ) (α : ℝ) (N : ℕ) (r : ℝ) :
    deriv (weierstrassSinTrunc b α N) r =
      ∑ n ∈ Finset.range (N + 1), (b : ℝ) ^ (-(n : ℝ) * α) *
        ((b : ℝ) ^ n * Real.pi * Real.cos ((b : ℝ) ^ n * Real.pi * r)) := by
  refine HasDerivAt.deriv ?_
  rw [funext (weierstrassSinTrunc_def b α N)]
  refine hasDerivAt_finset_sum fun n _ ↦ ?_
  have hlin := (hasDerivAt_id' r).const_mul ((b : ℝ) ^ n * Real.pi)
  exact (((Real.hasDerivAt_sin _).comp r hlin).const_mul
    ((b : ℝ) ^ (-(n : ℝ) * α))).congr_deriv (by ring)

private lemma tendstoUniformly_pow_mul_bounded {a : ℝ} (ha : |a| < 1) {φ : ℝ → ℝ}
    (hφ : ∀ x, |φ x| ≤ 1) (b : ℕ) :
    TendstoUniformly
      (fun N t ↦ ∑ n ∈ Finset.range (N + 1), a ^ n * φ ((b : ℝ) ^ n * Real.pi * t))
      (fun t ↦ ∑' n : ℕ, a ^ n * φ ((b : ℝ) ^ n * Real.pi * t)) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have htend0 : Filter.Tendsto (fun N : ℕ ↦ (|a| / (1 - |a|)) * |a| ^ N) Filter.atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg a) ha).const_mul (|a| / (1 - |a|))
  filter_upwards [htend0.eventually (gt_mem_nhds hε)] with N hN t
  have hs := summable_pow_mul_bounded ha fun n ↦ hφ ((b : ℝ) ^ n * Real.pi * t)
  rw [Real.dist_eq, ← hs.sum_add_tsum_nat_add (N + 1), add_sub_cancel_left]
  have hle : |∑' k : ℕ, a ^ (k + (N + 1)) * φ ((b : ℝ) ^ (k + (N + 1)) * Real.pi * t)| ≤
      (|a| / (1 - |a|)) * |a| ^ N := by
    simpa only [add_comm _ (N + 1)] using abs_tsum_pow_tail_le ha (fun _ ↦ hφ _) N
  exact hle.trans_lt hN

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassCosABTrunc` to `weierstrassCosAB`. -/
theorem tendstoUniformly_weierstrassCosABTrunc {a : ℝ} (ha : |a| < 1) (b : ℕ) :
    TendstoUniformly (weierstrassCosABTrunc a b) (weierstrassCosAB a b) Filter.atTop :=
  tendstoUniformly_pow_mul_bounded ha Real.abs_cos_le_one b

/-- Pointwise convergence of `weierstrassCosABTrunc` to `weierstrassCosAB`. -/
theorem tendsto_weierstrassCosABTrunc {a : ℝ} (ha : |a| < 1) (b : ℕ) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassCosABTrunc a b N t) Filter.atTop
      (𝓝 (weierstrassCosAB a b t)) :=
  (tendstoUniformly_weierstrassCosABTrunc ha b).tendsto_at t

/-- Continuity of `weierstrassCosAB` for $|a| < 1$. -/
theorem continuous_weierstrassCosAB {a : ℝ} (ha : |a| < 1) (b : ℕ) :
    Continuous (weierstrassCosAB a b) :=
  (tendstoUniformly_weierstrassCosABTrunc ha b).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassCosABTrunc a b N).continuous)

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassCosTrunc` to `weierstrassCos`. -/
theorem tendstoUniformly_weierstrassCosTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    TendstoUniformly (weierstrassCosTrunc b α) (weierstrassCos b α) Filter.atTop := by
  have ha : |(b : ℝ) ^ (-α)| < 1 := by
    rw [abs_of_pos (rpow_neg_pos hb α)]; exact rpow_neg_lt_one hb hα
  simpa only [← weierstrassCos_eq_weierstrassCosAB_rpow,
    ← funext (weierstrassCosTrunc_eq_weierstrassCosABTrunc_rpow b α)] using
    tendstoUniformly_weierstrassCosABTrunc ha b

/-- Pointwise convergence of `weierstrassCosTrunc` to `weierstrassCos`. -/
theorem tendsto_weierstrassCosTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassCosTrunc b α N t) Filter.atTop
      (𝓝 (weierstrassCos b α t)) :=
  (tendstoUniformly_weierstrassCosTrunc hb hα).tendsto_at t

/-- Continuity of `weierstrassCos` for $b \ge 2$ and $\alpha > 0$. -/
theorem continuous_weierstrassCos {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    Continuous (weierstrassCos b α) :=
  (tendstoUniformly_weierstrassCosTrunc hb hα).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassCosTrunc b α N).continuous)

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassSinTrunc` to `weierstrassSin`. -/
theorem tendstoUniformly_weierstrassSinTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    TendstoUniformly (weierstrassSinTrunc b α) (weierstrassSin b α) Filter.atTop := by
  have ha : |(b : ℝ) ^ (-α)| < 1 := by
    rw [abs_of_pos (rpow_neg_pos hb α)]; exact rpow_neg_lt_one hb hα
  change TendstoUniformly
    (fun N t ↦ ∑ n ∈ Finset.range (N + 1),
      (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t))
    (fun t ↦ ∑' n : ℕ,
      (b : ℝ) ^ (-(n : ℝ) * α) * Real.sin ((b : ℝ) ^ n * Real.pi * t)) Filter.atTop
  simpa only [rpow_neg_natCast_mul] using tendstoUniformly_pow_mul_bounded ha Real.abs_sin_le_one b

/-- Pointwise convergence of `weierstrassSinTrunc` to `weierstrassSin`. -/
theorem tendsto_weierstrassSinTrunc {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassSinTrunc b α N t) Filter.atTop
      (𝓝 (weierstrassSin b α t)) :=
  (tendstoUniformly_weierstrassSinTrunc hb hα).tendsto_at t

/-- Continuity of `weierstrassSin` for $b \ge 2$ and $\alpha > 0$. -/
theorem continuous_weierstrassSin {b : ℕ} (hb : 2 ≤ b) {α : ℝ} (hα : 0 < α) :
    Continuous (weierstrassSin b α) :=
  (tendstoUniformly_weierstrassSinTrunc hb hα).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassSinTrunc b α N).continuous)

private lemma cos_pow_mul_pi_two_sub (b n : ℕ) (t : ℝ) :
    Real.cos ((b : ℝ) ^ n * Real.pi * (2 - t)) = Real.cos ((b : ℝ) ^ n * Real.pi * t) := by
  have harg : (b : ℝ) ^ n * Real.pi * (2 - t) =
      -(b : ℝ) ^ n * Real.pi * t + ((b ^ n : ℕ) : ℤ) * (2 * Real.pi) := by push_cast; ring
  rw [harg, Real.cos_add_int_mul_two_pi, neg_mul, neg_mul, Real.cos_neg]

/-- Reflection symmetry $W_{a, b}(2 - t) = W_{a, b}(t)$ on $\mathbb{R}$. -/
theorem weierstrassCosAB_two_sub (a : ℝ) (b : ℕ) (t : ℝ) :
    weierstrassCosAB a b (2 - t) = weierstrassCosAB a b t := by
  simp only [weierstrassCosAB_def, cos_pow_mul_pi_two_sub]

/-- Reflection symmetry $W_{a, b, N}(2 - t) = W_{a, b, N}(t)$ on $\mathbb{R}$. -/
theorem weierstrassCosABTrunc_two_sub (a : ℝ) (b N : ℕ) (t : ℝ) :
    weierstrassCosABTrunc a b N (2 - t) = weierstrassCosABTrunc a b N t := by
  simp only [weierstrassCosABTrunc_def, cos_pow_mul_pi_two_sub]

/-- Reflection symmetry $W_{b, \alpha}(2 - t) = W_{b, \alpha}(t)$ on $\mathbb{R}$. -/
theorem weierstrassCos_two_sub (b : ℕ) (α t : ℝ) :
    weierstrassCos b α (2 - t) = weierstrassCos b α t := by
  simp only [weierstrassCos_def, cos_pow_mul_pi_two_sub]

/-- Reflection symmetry $W_{b, \alpha, N}(2 - t) = W_{b, \alpha, N}(t)$ on $\mathbb{R}$. -/
theorem weierstrassCosTrunc_two_sub (b : ℕ) (α : ℝ) (N : ℕ) (t : ℝ) :
    weierstrassCosTrunc b α N (2 - t) = weierstrassCosTrunc b α N t := by
  simp only [weierstrassCosTrunc_def, cos_pow_mul_pi_two_sub]

/-! ### 2. Vector-valued $d$-dimensional Weierstrass paths in $\mathbb{R}^d$ -/

/-- Vector-valued $d$-dimensional cosine Weierstrass path in $\mathbb{R}^d$. -/
noncomputable def weierstrassVec (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassCos (b i) (α i) t

theorem weierstrassVec_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) :
    weierstrassVec d b α t = WithLp.toLp 2 fun i ↦ weierstrassCos (b i) (α i) t := rfl

@[simp, grind =]
theorem weierstrassVec_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) (i : Fin d) :
    (weierstrassVec d b α t).ofLp i = weierstrassCos (b i) (α i) t := rfl

/-- Truncated $d$-dimensional cosine Weierstrass path in $\mathbb{R}^d$. -/
noncomputable def weierstrassVecTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassCosTrunc (b i) (α i) N t

theorem weierstrassVecTrunc_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    weierstrassVecTrunc d b α N t =
      WithLp.toLp 2 fun i ↦ weierstrassCosTrunc (b i) (α i) N t := rfl

@[simp, grind =] theorem weierstrassVecTrunc_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (N : ℕ) (t : ℝ) (i : Fin d) :
    (weierstrassVecTrunc d b α N t).ofLp i = weierstrassCosTrunc (b i) (α i) N t := rfl

/-- Vector-valued $d$-dimensional $(a, b)$-parameterized cosine Weierstrass path. -/
noncomputable def weierstrassVecAB (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassCosAB (a i) (b i) t

theorem weierstrassVecAB_def (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (t : ℝ) :
    weierstrassVecAB d a b t = WithLp.toLp 2 fun i ↦ weierstrassCosAB (a i) (b i) t := rfl

@[simp, grind =] theorem weierstrassVecAB_apply (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (t : ℝ)
    (i : Fin d) : (weierstrassVecAB d a b t).ofLp i = weierstrassCosAB (a i) (b i) t := rfl

/-- Truncated $d$-dimensional $(a, b)$-parameterized cosine Weierstrass path in $\mathbb{R}^d$. -/
noncomputable def weierstrassVecABTrunc (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (N : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassCosABTrunc (a i) (b i) N t

theorem weierstrassVecABTrunc_def (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (N : ℕ) (t : ℝ) :
    weierstrassVecABTrunc d a b N t =
      WithLp.toLp 2 fun i ↦ weierstrassCosABTrunc (a i) (b i) N t := rfl

@[simp, grind =] theorem weierstrassVecABTrunc_apply (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ)
    (N : ℕ) (t : ℝ) (i : Fin d) :
    (weierstrassVecABTrunc d a b N t).ofLp i = weierstrassCosABTrunc (a i) (b i) N t := rfl

/-- Vector-valued $d$-dimensional sine Weierstrass path in $\mathbb{R}^d$. -/
noncomputable def weierstrassSinVec (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassSin (b i) (α i) t

theorem weierstrassSinVec_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) :
    weierstrassSinVec d b α t = WithLp.toLp 2 fun i ↦ weierstrassSin (b i) (α i) t := rfl

@[simp, grind =] theorem weierstrassSinVec_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ)
    (i : Fin d) : (weierstrassSinVec d b α t).ofLp i = weierstrassSin (b i) (α i) t := rfl

/-- Truncated $d$-dimensional sine Weierstrass path in $\mathbb{R}^d$. -/
noncomputable def weierstrassSinVecTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun i ↦ weierstrassSinTrunc (b i) (α i) N t

theorem weierstrassSinVecTrunc_def (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) (t : ℝ) :
    weierstrassSinVecTrunc d b α N t =
      WithLp.toLp 2 fun i ↦ weierstrassSinTrunc (b i) (α i) N t := rfl

@[simp, grind =] theorem weierstrassSinVecTrunc_apply (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ)
    (N : ℕ) (t : ℝ) (i : Fin d) :
    (weierstrassSinVecTrunc d b α N t).ofLp i = weierstrassSinTrunc (b i) (α i) N t := rfl

private lemma euclid_norm_le_sum {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ≤ ∑ i : Fin d, |u.ofLp i| := by
  rw [PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _,
    (Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]).trans_le
      (Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg (u.ofLp i))⟩

private lemma contDiff_toLp_coord {d : ℕ} {f : Fin d → ℝ → ℝ}
    (hf : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t ↦ WithLp.toLp 2 (fun i ↦ f i t)) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d ↦ ℝ).symm.contDiff.comp (contDiff_pi.mpr hf)

private lemma tendstoUniformly_toLp_coord {d : ℕ} {f : ℕ → Fin d → ℝ → ℝ} {g : Fin d → ℝ → ℝ}
    (h : ∀ i, TendstoUniformly (fun N ↦ f N i) (g i) Filter.atTop) :
    TendstoUniformly (fun N t ↦ WithLp.toLp 2 (fun i ↦ f N i t))
      (fun t ↦ WithLp.toLp 2 (fun i ↦ g i t)) Filter.atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  by_cases hd : d = 0
  · subst hd; filter_upwards with N t
    rw [dist_eq_norm, Subsingleton.elim (WithLp.toLp 2 _ - WithLp.toLp 2 _) 0, norm_zero]; exact hε
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    have hcoord : ∀ᶠ N in Filter.atTop, ∀ i : Fin d, ∀ t : ℝ, |f N i t - g i t| < ε / (d : ℝ) := by
      rw [Filter.eventually_all]; intro i
      filter_upwards [Metric.tendstoUniformly_iff.mp (h i) (ε / (d : ℝ)) (div_pos hε hd_pos)]
        with N hN t
      simpa only [Real.dist_eq, abs_sub_comm] using hN t
    filter_upwards [hcoord] with N hN t
    rw [dist_eq_norm]
    refine (euclid_norm_le_sum _).trans_lt ((Finset.sum_lt_sum_of_nonempty
      (g := fun _ ↦ ε / (d : ℝ))
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩) fun i _ ↦ ?_).trans_eq ?_)
    · change |g i t - f N i t| < ε / (d : ℝ); rw [abs_sub_comm]; exact hN i t
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel₀ ε hd_pos.ne']

/-- Coordinatewise equivalence between `weierstrassVec` and `weierstrassVecAB`
under $\alpha_i = -\log a_i / \log b_i$. -/
theorem weierstrassVec_param_equiv {d : ℕ} {a : Fin d → ℝ} {b : Fin d → ℕ}
    (ha0 : ∀ i, 0 < a i) (ha1 : ∀ i, a i < 1) (hb : ∀ i, 2 ≤ b i)
    (hab : ∀ i, 1 < a i * (b i : ℝ)) :
    let α : Fin d → ℝ := fun i ↦ -Real.log (a i) / Real.log (b i : ℝ)
    (∀ i, 0 < α i ∧ α i < 1) ∧ (∀ i, a i = (b i : ℝ) ^ (-α i)) ∧
      weierstrassVec d b α = weierstrassVecAB d a b ∧
      ∀ N : ℕ, weierstrassVecTrunc d b α N = weierstrassVecABTrunc d a b N := by
  intro α
  have hcoord := fun i ↦ weierstrass_param_equiv (ha0 i) (ha1 i) (hb i) (hab i)
  refine ⟨fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2.1, ?_, fun N ↦ ?_⟩
  · ext t : 1; exact PiLp.ext fun i ↦ congrFun (hcoord i).2.2.1 t
  · ext t : 1; exact PiLp.ext fun i ↦ congrFun ((hcoord i).2.2.2 N) t

/-- Smoothness ($C^\infty$) of `weierstrassVecTrunc`. -/
theorem contDiff_weierstrassVecTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassVecTrunc d b α N) :=
  contDiff_toLp_coord fun i ↦ contDiff_weierstrassCosTrunc (b i) (α i) N

/-- Smoothness ($C^\infty$) of `weierstrassVecABTrunc`. -/
theorem contDiff_weierstrassVecABTrunc (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassVecABTrunc d a b N) :=
  contDiff_toLp_coord fun i ↦ contDiff_weierstrassCosABTrunc (a i) (b i) N

/-- Smoothness ($C^\infty$) of `weierstrassSinVecTrunc`. -/
theorem contDiff_weierstrassSinVecTrunc (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (weierstrassSinVecTrunc d b α N) :=
  contDiff_toLp_coord fun i ↦ contDiff_weierstrassSinTrunc (b i) (α i) N

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassVecTrunc` to `weierstrassVec`. -/
theorem tendstoUniformly_weierstrassVecTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) :
    TendstoUniformly (weierstrassVecTrunc d b α) (weierstrassVec d b α) Filter.atTop :=
  tendstoUniformly_toLp_coord fun i ↦ tendstoUniformly_weierstrassCosTrunc (hb i) (hα i)

/-- Pointwise convergence of `weierstrassVecTrunc` to `weierstrassVec`. -/
theorem tendsto_weierstrassVecTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassVecTrunc d b α N t) Filter.atTop
      (𝓝 (weierstrassVec d b α t)) :=
  (tendstoUniformly_weierstrassVecTrunc hb hα).tendsto_at t

/-- Continuity of `weierstrassVec`. -/
theorem continuous_weierstrassVec {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) : Continuous (weierstrassVec d b α) :=
  (tendstoUniformly_weierstrassVecTrunc hb hα).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassVecTrunc d b α N).continuous)

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassVecABTrunc` to `weierstrassVecAB`. -/
theorem tendstoUniformly_weierstrassVecABTrunc {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i, |a i| < 1) (b : Fin d → ℕ) :
    TendstoUniformly (weierstrassVecABTrunc d a b) (weierstrassVecAB d a b) Filter.atTop :=
  tendstoUniformly_toLp_coord fun i ↦ tendstoUniformly_weierstrassCosABTrunc (ha i) (b i)

/-- Pointwise convergence of `weierstrassVecABTrunc` to `weierstrassVecAB`. -/
theorem tendsto_weierstrassVecABTrunc {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i, |a i| < 1) (b : Fin d → ℕ) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassVecABTrunc d a b N t) Filter.atTop
      (𝓝 (weierstrassVecAB d a b t)) :=
  (tendstoUniformly_weierstrassVecABTrunc ha b).tendsto_at t

/-- Continuity of `weierstrassVecAB` when $|a_i| < 1$ for all $i$. -/
theorem continuous_weierstrassVecAB {d : ℕ} {a : Fin d → ℝ}
    (ha : ∀ i, |a i| < 1) (b : Fin d → ℕ) : Continuous (weierstrassVecAB d a b) :=
  (tendstoUniformly_weierstrassVecABTrunc ha b).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassVecABTrunc d a b N).continuous)

/-- Uniform convergence on $\mathbb{R}$ of `weierstrassSinVecTrunc` to `weierstrassSinVec`. -/
theorem tendstoUniformly_weierstrassSinVecTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) :
    TendstoUniformly (weierstrassSinVecTrunc d b α) (weierstrassSinVec d b α) Filter.atTop :=
  tendstoUniformly_toLp_coord fun i ↦ tendstoUniformly_weierstrassSinTrunc (hb i) (hα i)

/-- Pointwise convergence of `weierstrassSinVecTrunc` to `weierstrassSinVec`. -/
theorem tendsto_weierstrassSinVecTrunc {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) (t : ℝ) :
    Filter.Tendsto (fun N ↦ weierstrassSinVecTrunc d b α N t) Filter.atTop
      (𝓝 (weierstrassSinVec d b α t)) :=
  (tendstoUniformly_weierstrassSinVecTrunc hb hα).tendsto_at t

/-- Continuity of `weierstrassSinVec`. -/
theorem continuous_weierstrassSinVec {d : ℕ} {b : Fin d → ℕ} {α : Fin d → ℝ}
    (hb : ∀ i, 2 ≤ b i) (hα : ∀ i, 0 < α i) : Continuous (weierstrassSinVec d b α) :=
  (tendstoUniformly_weierstrassSinVecTrunc hb hα).continuous
    (Filter.Frequently.of_forall fun N ↦ (contDiff_weierstrassSinVecTrunc d b α N).continuous)

/-- Reflection symmetry $W(2 - t) = W(t)$ for `weierstrassVec`. -/
theorem weierstrassVec_two_sub (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (t : ℝ) :
    weierstrassVec d b α (2 - t) = weierstrassVec d b α t :=
  PiLp.ext fun i ↦ weierstrassCos_two_sub (b i) (α i) t

/-- Reflection symmetry $W(2 - t) = W(t)$ for `weierstrassVecAB`. -/
theorem weierstrassVecAB_two_sub (d : ℕ) (a : Fin d → ℝ) (b : Fin d → ℕ) (t : ℝ) :
    weierstrassVecAB d a b (2 - t) = weierstrassVecAB d a b t :=
  PiLp.ext fun i ↦ weierstrassCosAB_two_sub (a i) (b i) t

/-- On $[1, 2]$, $s \mapsto W(1 + s)$ ($s \in [0, 1]$) traces $W|_{[0, 1]}$ backwards. -/
theorem weierstrassVec_one_add_eq_one_sub (d : ℕ) (b : Fin d → ℕ) (α : Fin d → ℝ) (s : ℝ) :
    weierstrassVec d b α (1 + s) = weierstrassVec d b α (1 - s) := by
  rw [← weierstrassVec_two_sub d b α (1 - s), show 2 - (1 - s) = 1 + s by ring]

/-! ### 3. Canonical scalar step-two rough-path lift -/

/-- Isometric embedding of a scalar signal $x : \mathbb{R} \to \mathbb{R}$ into $\mathbb{R}^1$. -/
noncomputable def scalarToEuclid (x : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ x t

theorem scalarToEuclid_def (x : ℝ → ℝ) (t : ℝ) :
    scalarToEuclid x t = WithLp.toLp 2 fun _ ↦ x t := rfl

@[simp, grind =]
theorem scalarToEuclid_apply (x : ℝ → ℝ) (t : ℝ) (i : Fin 1) :
    (scalarToEuclid x t).ofLp i = x t := rfl

private lemma fin_one_euclid_norm_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u.ofLp 0| := by
  rw [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, Real.sqrt_sq_eq_abs, abs_abs]

/-- Equivalence of $\alpha$-Hölder continuity between $x : \mathbb{R} \to \mathbb{R}$ and its
$\mathbb{R}^1$-lift `scalarToEuclid x` on $[0, T]$. -/
theorem memHolder_scalarToEuclid_iff {α : ℝ≥0} {T : ℝ} {x : ℝ → ℝ} :
    MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict (scalarToEuclid x)) ↔
      MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict x) := by
  rw [memHolder_restrict_iff_memTwoParamHolder, memHolder_restrict_iff_memTwoParamHolder,
    memTwoParamHolder_iff, memTwoParamHolder_iff]
  refine exists_congr fun C ↦ ?_
  rw [twoParamHolderWith_iff, twoParamHolderWith_iff]
  exact forall₂_congr fun s t ↦ by
    rw [fin_one_euclid_norm_eq, PiLp.sub_apply, scalarToEuclid_apply, scalarToEuclid_apply,
      Real.norm_eq_abs]

/-- Canonical scalar step-two rough-path lift
$\mathbb{X}_{s, t} = \frac{1}{2}(X(t)_0 - X(s)_0)^2 \in M_1(\mathbb{R})$ above $X : \mathbb{R} \to
\mathbb{R}^1$. -/
noncomputable def scalarIteratedIntegral {T : ℝ} (X : ℝ → EuclideanSpace ℝ (Fin 1))
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) : Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (1 / 2 : ℝ) * ((X st.2).ofLp 0 - (X st.1).ofLp 0) ^ 2

theorem scalarIteratedIntegral_def {T : ℝ} (X : ℝ → EuclideanSpace ℝ (Fin 1))
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) :
    scalarIteratedIntegral X st =
      Matrix.of fun _ _ ↦ (1 / 2 : ℝ) * ((X st.2).ofLp 0 - (X st.1).ofLp 0) ^ 2 := rfl

@[simp, grind =]
theorem scalarIteratedIntegral_apply {T : ℝ} (X : ℝ → EuclideanSpace ℝ (Fin 1))
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) (i j : Fin 1) :
    scalarIteratedIntegral X st i j = (1 / 2 : ℝ) * ((X st.2).ofLp 0 - (X st.1).ofLp 0) ^ 2 := rfl

/-- `scalarIteratedIntegral` satisfies the geometric step-two shuffle identity
$\mathbb{X}_{s, t} + \mathbb{X}_{s, t}^{\mathsf{T}} = X_{s, t} \otimes X_{s, t}$. -/
theorem isGeometricStepTwo_scalarIteratedIntegral {T : ℝ} (X : ℝ → EuclideanSpace ℝ (Fin 1))
    (s t : Set.Icc (0 : ℝ) T) :
    IsGeometricStepTwo (euclidOuterProdCLM 1).toLinearMap₁₂ (euclidTransposeCLM 1).toLinearMap
      (X t - X s, scalarIteratedIntegral X (s, t)) := by
  rw [isGeometricStepTwo_iff]
  change scalarIteratedIntegral X (s, t) + euclidTransposeCLM 1 (scalarIteratedIntegral X (s, t)) =
    euclidOuterProdCLM 1 (X t - X s) (X t - X s)
  ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
  simp only [Matrix.add_apply, euclidTransposeCLM_apply, Matrix.transpose_apply,
    scalarIteratedIntegral_apply, euclidOuterProdCLM_apply, PiLp.sub_apply]; ring

/-- For any $\alpha$-Hölder $1$-dimensional signal $X : \mathbb{R} \to \mathbb{R}^1$ on $[0, T]$,
`scalarIteratedIntegral X` defines an $\alpha$-Hölder rough path above $X$. -/
theorem isRoughPathAbove_scalarIteratedIntegral {α : ℝ≥0} {T : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hX : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X)) :
    IsRoughPathAbove 1 α T X (scalarIteratedIntegral X) := by
  rw [isRoughPathAbove_iff]
  refine ⟨hX, fun s u t ↦ ?_, ?_⟩
  · ext i j; rw [Fin.eq_zero i, Fin.eq_zero j]
    simp only [Matrix.sub_apply, scalarIteratedIntegral_apply, euclidOuterProdCLM_apply,
      PiLp.sub_apply]; ring
  · obtain ⟨C, hC⟩ := memTwoParamHolder_iff.mp (memHolder_restrict_iff_memTwoParamHolder.mp hX)
    rw [twoParamHolderWith_iff] at hC
    refine ⟨(1 / 2 : ℝ≥0) * C ^ 2, twoParamHolderWith_iff.mpr fun s t ↦ ?_⟩
    have hnonneg : 0 ≤ (((1 / 2 : ℝ≥0) * C ^ 2 : ℝ≥0) : ℝ) * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
      positivity
    refine (pi_norm_le_iff_of_nonneg hnonneg).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg hnonneg).mpr fun j ↦ ?_
    rw [scalarIteratedIntegral_apply, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h0 : |(X t).ofLp 0 - (X s).ofLp 0| ≤ (C : ℝ) * dist s t ^ (α : ℝ) := by
      rw [← PiLp.sub_apply, ← fin_one_euclid_norm_eq]; exact hC s t
    have hsq : ((X t).ofLp 0 - (X s).ofLp 0) ^ 2 ≤
        (C : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
      calc
        ((X t).ofLp 0 - (X s).ofLp 0) ^ 2 = |(X t).ofLp 0 - (X s).ofLp 0| ^ 2 := (sq_abs _).symm
        _ ≤ ((C : ℝ) * dist s t ^ (α : ℝ)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h0 2
        _ = (C : ℝ) ^ 2 * dist s t ^ ((2 * α : ℝ≥0) : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (dist s t ^ (α : ℝ)) 2, Nat.cast_ofNat,
            ← Real.rpow_mul dist_nonneg, NNReal.coe_mul, NNReal.coe_ofNat, mul_comm (α : ℝ) 2]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by push_cast; ring)

/-- The bundled rough path of `isRoughPathAbove_scalarIteratedIntegral` lies in
`RoughPath.geometricHolderRoughPathSet`. -/
theorem mem_geometricHolderRoughPathSet_scalarIteratedIntegral {α : ℝ≥0} {T : ℝ}
    {X : ℝ → EuclideanSpace ℝ (Fin 1)}
    (hX : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X)) :
    (isRoughPathAbove_scalarIteratedIntegral hX).toRoughPathPair ∈
      geometricHolderRoughPathSet (euclidOuterProdCLM 1) (euclidTransposeCLM 1) α
        (Set.Icc (0 : ℝ) T) :=
  mem_geometricHolderRoughPathSet_iff.mpr
    ⟨mem_holderRoughPathSet_iff.mp
      (isRoughPathAbove_scalarIteratedIntegral hX).toRoughPathPair_mem_holderRoughPathSet,
      fun s t ↦ isGeometricStepTwo_scalarIteratedIntegral X s t⟩

/-- Scalar rough-path lift directly from a real-valued $\alpha$-Hölder signal $x : \mathbb{R} \to
\mathbb{R}$ on $[0, T]$. -/
theorem isRoughPathAbove_scalarToEuclid {α : ℝ≥0} {T : ℝ} {x : ℝ → ℝ}
    (hx : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict x)) :
    IsRoughPathAbove 1 α T (scalarToEuclid x) (scalarIteratedIntegral (scalarToEuclid x)) :=
  isRoughPathAbove_scalarIteratedIntegral (memHolder_scalarToEuclid_iff.mpr hx)

end Papers.arxiv_2304_11646

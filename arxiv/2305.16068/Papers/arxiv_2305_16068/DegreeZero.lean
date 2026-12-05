/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Centner, Raymond Cheng, Christopher
   Felder, "Optimal Polynomial Approximants in $H^p$", arXiv:2305.16068,
   https://arxiv.org/abs/2305.16068. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16068.CentnerBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Upper and Lower Bounds for the Degree-Zero Optimal Polynomial Approximant

This module formalizes Section 3 (`OPAs_ACT_I_FINAL.tex`, `\label{deg_0}`) of Raymond Centner,
Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

1. **Constant representation and infimal characterization of $q_{0,p}[f]$**:
   `opa_zero_eq_C`, `polyMulHardy_opa_zero`, `opa_zero_coeff_eq_zero_iff`, and
   `norm_opa_zero_sub_one_eq_iInf`.
2. **Orthogonality and lower Pythagorean decomposition**:
   `one_isBirkhoffOrthogonal_monomial`, `one_isBirkhoffOrthogonal_sub_eval_zero`,
   `smul_eval_zero_sub_one_isBirkhoffOrthogonal`, `opa_zero_sub_one_isBirkhoffOrthogonal`,
   `norm_smul_sub_one_rpow_ge`, `norm_opa_zero_sub_one_rpow_add_le_one`, and
   `norm_opa_zero_eval_sub_one_rpow_add_le_one`.
3. **Upper bounds on $|q_{0,p}[f]|$**:
   `norm_opa_zero_le` and the mean-value-theorem refinement `norm_opa_zero_rpow_sub_one_le`.
4. **Lower bounds on $|q_{0,p}[f]|$**:
   `norm_opa_zero_rpow_ge` for an arbitrary scalar $c \in \mathbb{C}$, together with the
   specialization `norm_opa_zero_rpow_ge_inv_eval_zero` at $c = f(0)^{-1}$.

## Source correspondence

In `OPAs_ACT_I_FINAL.tex`, Section 3 (`\label{deg_0}`):
- Constant OPA setup (L326–332): `opa_zero_eq_C`, `polyMulHardy_opa_zero`,
  `opa_zero_coeff_eq_zero_iff`, `norm_opa_zero_sub_one_eq_iInf`.
- First Proposition and proof equations `\label{pythag1a}`, `\label{pythag1ab}`,
  `\label{starthere}` (L344–384): `one_isBirkhoffOrthogonal_monomial`,
  `one_isBirkhoffOrthogonal_sub_eval_zero`, `norm_smul_sub_one_rpow_ge`,
  `norm_opa_zero_sub_one_rpow_add_le_one`, `norm_opa_zero_eval_sub_one_rpow_add_le_one`,
  `norm_opa_zero_le`.
- Second Proposition `\label{ublamb2}` (L388–410): `norm_opa_zero_rpow_sub_one_le`.
- Third Proposition and $c = f(0)^{-1}$ specialization (L414–448):
  `norm_opa_zero_rpow_ge`, `norm_opa_zero_rpow_ge_inv_eval_zero`.
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

section DegreeZeroOPA

variable {p : ℝ} [Fact (1 ≤ p)]

/-! ### Constant Representation and Infimal Characterization of $q_{0,p}[f]$ -/

/-- Multiplication of `f : DiskHardySpace p` by a constant polynomial `C c` is scalar
multiplication `c • f`. -/
@[simp]
theorem polyMulHardy_C (f : DiskHardySpace p) (c : ℂ) :
    polyMulHardy p f (Polynomial.C c) = c • f := by
  rw [← mul_one (Polynomial.C c), ← Polynomial.smul_eq_C_mul, polyMulHardy_smul_right,
    polyMulHardy_one_right]

/-- For $1 < p$, the degree-zero optimal polynomial approximant `opa p 0 f` equals the constant
polynomial of its zeroth coefficient. -/
theorem opa_zero_eq_C (hp : 1 < p) (f : DiskHardySpace p) :
    opa p 0 f = Polynomial.C ((opa p 0 f).coeff 0) :=
  Polynomial.eq_C_of_natDegree_le_zero (opa_natDegree_le hp 0 f)

/-- Multiplying `f` by the degree-zero optimal polynomial approximant `opa p 0 f` scales `f` by
`(opa p 0 f).coeff 0`. -/
theorem polyMulHardy_opa_zero (hp : 1 < p) (f : DiskHardySpace p) :
    polyMulHardy p f (opa p 0 f) = ((opa p 0 f).coeff 0) • f := by
  have h := polyMulHardy_C f ((opa p 0 f).coeff 0)
  rwa [← opa_zero_eq_C hp f] at h

/-- The constant coefficient of `opa p 0 f` vanishes if and only if `f 0 = 0`. -/
theorem opa_zero_coeff_eq_zero_iff (hp : 1 < p) (f : DiskHardySpace p) :
    (opa p 0 f).coeff 0 = 0 ↔ f 0 = 0 := by
  rw [← opa_zero_iff_eval_zero hp f]
  constructor
  · intro hc
    rw [opa_zero_eq_C hp f, hc, map_zero]
  · intro h0
    rw [h0, coeff_zero]

/-- When `f 0 ≠ 0` and $1 < p$, the constant optimal polynomial approximant coefficient
`(opa p 0 f).coeff 0` is nonzero. -/
theorem opa_zero_coeff_ne_zero (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) :
    (opa p 0 f).coeff 0 ≠ 0 :=
  mt (opa_zero_coeff_eq_zero_iff hp f).mp hf0

/-- For any scalar `c : ℂ` and $1 < p$, `((opa p 0 f).coeff 0) • f` minimizes the distance to the
constant function `1` (`monomial p 0`) among scalar multiples `c • f`. -/
theorem norm_opa_zero_sub_one_le (hp : 1 < p) (f : DiskHardySpace p) (c : ℂ) :
    ‖((opa p 0 f).coeff 0) • f - monomial p 0‖ ≤ ‖c • f - monomial p 0‖ := by
  have hmin := norm_one_sub_opa_le hp 0 f (R := Polynomial.C c)
    (Polynomial.natDegree_C c ▸ Nat.zero_le 0)
  rw [polyMulHardy_opa_zero hp f, polyMulHardy_C] at hmin
  rwa [norm_sub_rev, norm_sub_rev (c • f)]

/-- Infimal norm characterization of the constant optimal polynomial approximant:
`‖λ • f - 1‖ = ⨅ c : ℂ, ‖c • f - 1‖` for `λ = (opa p 0 f).coeff 0`. -/
theorem norm_opa_zero_sub_one_eq_iInf (hp : 1 < p) (f : DiskHardySpace p) :
    ‖((opa p 0 f).coeff 0) • f - monomial p 0‖ = ⨅ c : ℂ, ‖c • f - monomial p 0‖ := by
  refine le_antisymm (le_ciInf (norm_opa_zero_sub_one_le hp f)) ?_
  exact ciInf_le ⟨0, by rintro _ ⟨c, rfl⟩; exact norm_nonneg _⟩ ((opa p 0 f).coeff 0)

/-- For $1 < p$, the optimal polynomial approximant of any degree `n` to the constant function `1`
(`monomial p 0`) is `1`. -/
theorem opa_monomial_zero (hp : 1 < p) (n : ℕ) : opa p n (monomial p 0) = 1 := by
  symm
  rw [eq_opa_iff hp n (monomial_zero_ne_zero p)]
  refine ⟨by simp, fun R _ ↦ ?_⟩
  rw [polyMulHardy_one_right, sub_self, norm_zero]
  exact norm_nonneg _

/-- For $1 < p$, the constant optimal polynomial approximant to `1` (`monomial p 0`) has constant
coefficient `1`, witnessing sharpness of the degree-zero bounds at `p = 2`. -/
theorem opa_zero_coeff_monomial_zero (hp : 1 < p) :
    (opa p 0 (monomial p 0)).coeff 0 = 1 := by
  rw [opa_monomial_zero hp 0]
  simp

/-! ### Orthogonality Relations and Pythagorean Decompositions -/

/-- For $1 < p$ and every $k \ge 1$, the constant function `1` (`monomial p 0`) is
Birkhoff--James orthogonal to `z ^ k` (`monomial p k`) in `DiskHardySpace p`. -/
theorem one_isBirkhoffOrthogonal_monomial (hp : 1 < p) {k : ℕ} (hk : 1 ≤ k) :
    IsBirkhoffOrthogonal ℂ (monomial p 0) (monomial p k) := by
  rw [one_isBirkhoffOrthogonal_iff hp]
  rw [monomial_apply_of_mem k (mem_ball_self zero_lt_one)]
  exact zero_pow (Nat.one_le_iff_ne_zero.mp hk)

/-- For $1 < p$ and any `f : DiskHardySpace p`, the constant function `1` (`monomial p 0`) is
Birkhoff--James orthogonal to `f - f 0 • monomial p 0`. -/
theorem one_isBirkhoffOrthogonal_sub_eval_zero (hp : 1 < p) (f : DiskHardySpace p) :
    IsBirkhoffOrthogonal ℂ (monomial p 0) (f - f 0 • monomial p 0) := by
  rw [one_isBirkhoffOrthogonal_iff hp]
  rw [DiskHardySpace.sub_apply, DiskHardySpace.smul_apply,
    monomial_apply_of_mem 0 (mem_ball_self zero_lt_one), pow_zero, mul_one, sub_self]

/-- For $1 < p$, `f : DiskHardySpace p`, and `c : ℂ`, the constant function `(c * f 0 - 1) • 1` is
Birkhoff--James orthogonal to `c • (f - f 0 • 1)`. -/
theorem smul_eval_zero_sub_one_isBirkhoffOrthogonal (hp : 1 < p) (f : DiskHardySpace p)
    (c : ℂ) :
    IsBirkhoffOrthogonal ℂ ((c * f 0 - 1) • monomial p 0)
      (c • (f - f 0 • monomial p 0)) :=
  (one_isBirkhoffOrthogonal_sub_eval_zero hp f).smul (c * f 0 - 1) c

/-- Birkhoff--James optimality for the degree-zero optimal polynomial approximant:
`(λ • f - 1) ⊥_p (λ • f)` where `λ = (opa p 0 f).coeff 0`. -/
theorem opa_zero_sub_one_isBirkhoffOrthogonal (hp : 1 < p) (f : DiskHardySpace p) :
    IsBirkhoffOrthogonal ℂ (((opa p 0 f).coeff 0) • f - monomial p 0)
      (((opa p 0 f).coeff 0) • f) := by
  have h := opa_sub_one_isBirkhoffOrthogonal hp 0 f (opa_natDegree_le hp 0 f)
  rwa [polyMulHardy_opa_zero hp f] at h

private lemma add_eval_zero_decomp (f : DiskHardySpace p) (c : ℂ) :
    (c * f 0 - 1) • monomial p 0 + c • (f - f 0 • monomial p 0) =
      c • f - monomial p 0 := by
  rw [sub_smul, one_smul, smul_sub, mul_smul]
  abel

/-- Lower Pythagorean decomposition of `c • f - 1` into constant and zero-at-origin parts:
`‖c * f 0 - 1‖ ^ r + K₁ * ‖c • (f - f 0 • 1)‖ ^ r ≤ ‖c • f - 1‖ ^ r`. -/
theorem norm_smul_sub_one_rpow_ge (hp : 1 < p) (f : DiskHardySpace p) (c : ℂ) :
    ‖c * f 0 - 1‖ ^ lowerPythagExp p +
        lowerPythagConst p * ‖c • (f - f 0 • monomial p 0)‖ ^ lowerPythagExp p ≤
      ‖c • f - monomial p 0‖ ^ lowerPythagExp p := by
  have h := norm_add_rpow_ge_lowerPythag hp
    (smul_eval_zero_sub_one_isBirkhoffOrthogonal hp f c)
  rwa [add_eval_zero_decomp, norm_smul, norm_monomial, mul_one] at h

/-- Lower Pythagorean optimality bound for `λ = (opa p 0 f).coeff 0`:
`‖λ • f - 1‖ ^ r + K₁ * ‖λ • f‖ ^ r ≤ 1`. -/
theorem norm_opa_zero_sub_one_rpow_add_le_one (hp : 1 < p) (f : DiskHardySpace p) :
    ‖((opa p 0 f).coeff 0) • f - monomial p 0‖ ^ lowerPythagExp p +
        lowerPythagConst p * ‖((opa p 0 f).coeff 0) • f‖ ^ lowerPythagExp p ≤ 1 := by
  let lam := (opa p 0 f).coeff 0
  have hortho : IsBirkhoffOrthogonal ℂ (lam • f - monomial p 0) (-(lam • f)) := by
    simpa using (opa_zero_sub_one_isBirkhoffOrthogonal hp f).smul_right (-1 : ℂ)
  have h := norm_add_rpow_ge_lowerPythag hp hortho
  have hsum : (lam • f - monomial p 0) + -(lam • f) = -monomial p 0 := by abel
  rw [hsum, norm_neg, norm_neg, norm_monomial, Real.one_rpow] at h
  exact h

/-- Combined three-term lower Pythagorean inequality for `λ = (opa p 0 f).coeff 0`:
`‖λ * f 0 - 1‖ ^ r + K₁ * ‖λ • (f - f 0 • 1)‖ ^ r + K₁ * ‖λ • f‖ ^ r ≤ 1`. -/
theorem norm_opa_zero_eval_sub_one_rpow_add_le_one (hp : 1 < p) (f : DiskHardySpace p) :
    ‖(opa p 0 f).coeff 0 * f 0 - 1‖ ^ lowerPythagExp p +
        lowerPythagConst p *
          ‖((opa p 0 f).coeff 0) • (f - f 0 • monomial p 0)‖ ^ lowerPythagExp p +
        lowerPythagConst p * ‖((opa p 0 f).coeff 0) • f‖ ^ lowerPythagExp p ≤ 1 := by
  have h1 := norm_smul_sub_one_rpow_ge hp f ((opa p 0 f).coeff 0)
  have h2 := norm_opa_zero_sub_one_rpow_add_le_one hp f
  linarith

/-! ### Upper Bounds on $|q_{0,p}[f]|$ -/

private lemma norm_sub_eval_zero_rpow_add_norm_rpow_pos {f : DiskHardySpace p} (hf0 : f 0 ≠ 0)
    (q : ℝ) :
    0 < ‖f - f 0 • monomial p 0‖ ^ q + ‖f‖ ^ q := by
  have hf : f ≠ 0 := fun h ↦ hf0 (by rw [h, DiskHardySpace.zero_apply])
  have hf_pos : 0 < ‖f‖ := norm_pos_iff.mpr hf
  exact add_pos_of_nonneg_of_pos (Real.rpow_nonneg (norm_nonneg _) q)
    (Real.rpow_pos_of_pos hf_pos q)

/-- **Upper bound on $|q_{0,p}[f]|$**: for $1 < p < \infty$ and `f : DiskHardySpace p` with
`f 0 ≠ 0`, the constant optimal polynomial approximant `λ = (opa p 0 f).coeff 0` satisfies
`‖λ‖ ≤ (K₁ ^ (1 / r) * (‖f - f 0 • 1‖ ^ r + ‖f‖ ^ r) ^ (1 / r))⁻¹`, where `r` and `K₁` are the
lower Pythagorean parameters. -/
theorem norm_opa_zero_le (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) :
    ‖(opa p 0 f).coeff 0‖ ≤
      (lowerPythagConst p ^ (1 / lowerPythagExp p) *
        (‖f - f 0 • monomial p 0‖ ^ lowerPythagExp p + ‖f‖ ^ lowerPythagExp p) ^
          (1 / lowerPythagExp p))⁻¹ := by
  let lam := (opa p 0 f).coeff 0
  let r := lowerPythagExp p
  let K₁ := lowerPythagConst p
  have hr : 0 < r := lowerPythagExp_pos p
  have hK₁ : 0 < K₁ := lowerPythagConst_pos hp
  have hsum_pos : 0 < ‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r :=
    norm_sub_eval_zero_rpow_add_norm_rpow_pos hf0 r
  have hA_pos : 0 < K₁ * (‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r) := mul_pos hK₁ hsum_pos
  have h3 := norm_opa_zero_eval_sub_one_rpow_add_le_one hp f
  have h1_nn : 0 ≤ ‖lam * f 0 - 1‖ ^ r := Real.rpow_nonneg (norm_nonneg _) r
  have hdrop : K₁ * ‖lam • (f - f 0 • monomial p 0)‖ ^ r + K₁ * ‖lam • f‖ ^ r ≤ 1 := by
    linarith
  rw [norm_smul, Real.mul_rpow (norm_nonneg lam) (norm_nonneg _),
    norm_smul, Real.mul_rpow (norm_nonneg lam) (norm_nonneg _)] at hdrop
  have hmul_le : ‖lam‖ ^ r * (K₁ * (‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r)) ≤ 1 := by
    linarith
  have hrpow_le : ‖lam‖ ^ r ≤ (K₁ * (‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r))⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hA_pos]
    exact hmul_le
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg lam) r) hrpow_le
    (one_div_nonneg.mpr hr.le)
  rw [← Real.rpow_mul (norm_nonneg lam), mul_one_div_cancel hr.ne', Real.rpow_one,
    Real.inv_rpow hA_pos.le, Real.mul_rpow hK₁.le hsum_pos.le] at hroot
  exact hroot

/-- Mean-value-theorem inequality $1 - a^r \le r(1 - a)$ for $0 \le a \le 1$ and $1 < r$. -/
private lemma one_sub_rpow_le_mul_one_sub {a r : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hr : 1 < r) :
    1 - a ^ r ≤ r * (1 - a) := by
  rcases eq_or_lt_of_le ha1 with rfl | hlt
  · simp
  · have hr0 : 0 < r := zero_lt_one.trans hr
    have hcont : ContinuousOn (fun t : ℝ ↦ t ^ r) (Set.Icc a 1) :=
      (Real.continuous_rpow_const hr0.le).continuousOn
    have hdiff : ∀ t ∈ Set.Ioo a 1,
        HasDerivAt (fun t : ℝ ↦ t ^ r) (r * t ^ (r - 1)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_le_of_lt ha0 ht.1
      simpa using Real.hasDerivAt_rpow_const (p := r) (Or.inl ht_pos.ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ r)
      (fun t : ℝ ↦ r * t ^ (r - 1)) hlt hcont hdiff
    have hc_pos : 0 < c := lt_of_le_of_lt ha0 hc.1
    have hc_pow : c ^ (r - 1) ≤ 1 :=
      Real.rpow_le_one hc_pos.le hc.2.le (sub_pos.mpr hr).le
    have hsub_pos : 0 < 1 - a := sub_pos.mpr hlt
    rw [Real.one_rpow, eq_div_iff hsub_pos.ne'] at hslope
    calc 1 - a ^ r
        = r * c ^ (r - 1) * (1 - a) := hslope.symm
      _ ≤ r * 1 * (1 - a) := by
          refine mul_le_mul_of_nonneg_right ?_ hsub_pos.le
          exact mul_le_mul_of_nonneg_left hc_pow hr0.le
      _ = r * (1 - a) := by ring

/-- **Refined upper bound on $|q_{0,p}[f]|$**: for $1 < p < \infty$ and `f : DiskHardySpace p`
with `f 0 ≠ 0`, the constant optimal polynomial approximant `λ = (opa p 0 f).coeff 0` satisfies
`‖λ‖ ^ (r - 1) ≤ (r * ‖f 0‖) / (K₁ * ‖f - f 0 • 1‖ ^ r + K₁ * ‖f‖ ^ r)`, where `r` and `K₁` are
the lower Pythagorean parameters. -/
theorem norm_opa_zero_rpow_sub_one_le (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) :
    ‖(opa p 0 f).coeff 0‖ ^ (lowerPythagExp p - 1) ≤
      (lowerPythagExp p * ‖f 0‖) /
        (lowerPythagConst p * ‖f - f 0 • monomial p 0‖ ^ lowerPythagExp p +
          lowerPythagConst p * ‖f‖ ^ lowerPythagExp p) := by
  let lam := (opa p 0 f).coeff 0
  let r := lowerPythagExp p
  let K₁ := lowerPythagConst p
  have hr1 : 1 < r := lowerPythagExp_gt_one p
  have hr0 : 0 < r := lowerPythagExp_pos p
  have hK₁ : 0 < K₁ := lowerPythagConst_pos hp
  have hlam_ne : lam ≠ 0 := opa_zero_coeff_ne_zero hp hf0
  have hlam_pos : 0 < ‖lam‖ := norm_pos_iff.mpr hlam_ne
  have hsum_pos : 0 < ‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r :=
    norm_sub_eval_zero_rpow_add_norm_rpow_pos hf0 r
  have hden_pos : 0 < K₁ * ‖f - f 0 • monomial p 0‖ ^ r + K₁ * ‖f‖ ^ r := by
    have : K₁ * ‖f - f 0 • monomial p 0‖ ^ r + K₁ * ‖f‖ ^ r =
        K₁ * (‖f - f 0 • monomial p 0‖ ^ r + ‖f‖ ^ r) := by ring
    rw [this]
    exact mul_pos hK₁ hsum_pos
  have h3 := norm_opa_zero_eval_sub_one_rpow_add_le_one hp f
  have h_rhs_nn : 0 ≤ K₁ * ‖lam • (f - f 0 • monomial p 0)‖ ^ r + K₁ * ‖lam • f‖ ^ r :=
    add_nonneg (mul_nonneg hK₁.le (Real.rpow_nonneg (norm_nonneg _) r))
      (mul_nonneg hK₁.le (Real.rpow_nonneg (norm_nonneg _) r))
  have ha_rpow_le : ‖lam * f 0 - 1‖ ^ r ≤ 1 := by linarith
  have ha_le_one : ‖lam * f 0 - 1‖ ≤ 1 := by
    have hroot := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) r) ha_rpow_le
      (one_div_nonneg.mpr hr0.le)
    rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hr0.ne', Real.rpow_one,
      Real.one_rpow] at hroot
  have hmvt : 1 - ‖lam * f 0 - 1‖ ^ r ≤ r * (1 - ‖lam * f 0 - 1‖) :=
    one_sub_rpow_le_mul_one_sub (norm_nonneg _) ha_le_one hr1
  have htri : 1 - ‖lam * f 0 - 1‖ ≤ ‖lam * f 0‖ := by
    have h1 : (1 : ℝ) = ‖(1 - lam * f 0) + lam * f 0‖ := by simp
    have h2 : ‖(1 - lam * f 0) + lam * f 0‖ ≤ ‖1 - lam * f 0‖ + ‖lam * f 0‖ := norm_add_le _ _
    rw [norm_sub_rev] at h2
    linarith
  have hub : K₁ * ‖lam • (f - f 0 • monomial p 0)‖ ^ r + K₁ * ‖lam • f‖ ^ r ≤
      r * ‖lam * f 0‖ := by
    have hrmul : r * (1 - ‖lam * f 0 - 1‖) ≤ r * ‖lam * f 0‖ :=
      mul_le_mul_of_nonneg_left htri hr0.le
    linarith
  rw [norm_smul, Real.mul_rpow hlam_pos.le (norm_nonneg _),
    norm_smul, Real.mul_rpow hlam_pos.le (norm_nonneg _), norm_mul] at hub
  have hpow_split : ‖lam‖ ^ r = ‖lam‖ * ‖lam‖ ^ (r - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hlam_pos.ne' (r - 1), sub_add_cancel]
  rw [hpow_split] at hub
  have hcancel : ‖lam‖ ^ (r - 1) * (K₁ * ‖f - f 0 • monomial p 0‖ ^ r + K₁ * ‖f‖ ^ r) ≤
      r * ‖f 0‖ := by
    refine le_of_mul_le_mul_left ?_ hlam_pos
    linarith
  exact (le_div_iff₀ hden_pos).mpr hcancel

/-! ### Lower Bounds on $|q_{0,p}[f]|$ -/

/-- Upper Pythagorean decomposition of `c • f - 1` into constant and zero-at-origin parts:
`‖c • f - 1‖ ^ s ≤ ‖c * f 0 - 1‖ ^ s + K₂ * ‖c • (f - f 0 • 1)‖ ^ s`. -/
theorem norm_smul_sub_one_rpow_le (hp : 1 < p) (f : DiskHardySpace p) (c : ℂ) :
    ‖c • f - monomial p 0‖ ^ upperPythagExp p ≤
      ‖c * f 0 - 1‖ ^ upperPythagExp p +
        upperPythagConst p * ‖c • (f - f 0 • monomial p 0)‖ ^ upperPythagExp p := by
  have h := norm_add_rpow_le_upperPythag hp
    (smul_eval_zero_sub_one_isBirkhoffOrthogonal hp f c)
  rwa [add_eval_zero_decomp, norm_smul, norm_monomial, mul_one] at h

/-- Upper Pythagorean optimality bound for `λ = (opa p 0 f).coeff 0`:
`1 ≤ ‖λ • f - 1‖ ^ s + K₂ * ‖λ • f‖ ^ s`. -/
theorem one_le_norm_opa_zero_sub_one_rpow_add (hp : 1 < p) (f : DiskHardySpace p) :
    1 ≤ ‖((opa p 0 f).coeff 0) • f - monomial p 0‖ ^ upperPythagExp p +
        upperPythagConst p * ‖((opa p 0 f).coeff 0) • f‖ ^ upperPythagExp p := by
  let lam := (opa p 0 f).coeff 0
  have hortho : IsBirkhoffOrthogonal ℂ (lam • f - monomial p 0) (-(lam • f)) := by
    simpa using (opa_zero_sub_one_isBirkhoffOrthogonal hp f).smul_right (-1 : ℂ)
  have h := norm_add_rpow_le_upperPythag hp hortho
  have hsum : (lam • f - monomial p 0) + -(lam • f) = -monomial p 0 := by abel
  rw [hsum, norm_neg, norm_monomial, Real.one_rpow, norm_neg] at h
  exact h

/-- **Lower bound on $|q_{0,p}[f]|$**: for $1 < p < \infty$, `f : DiskHardySpace p` with `f 0 ≠ 0`,
and any scalar `c : ℂ`, the constant optimal polynomial approximant `λ = (opa p 0 f).coeff 0`
satisfies `(1 - ‖c • f - 1‖ ^ s) / (K₂ * (‖f - f 0 • 1‖ ^ s + ‖f‖ ^ s)) ≤ ‖λ‖ ^ s`, where `s` and
`K₂` are the upper Pythagorean parameters. -/
theorem norm_opa_zero_rpow_ge (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) (c : ℂ) :
    (1 - ‖c • f - monomial p 0‖ ^ upperPythagExp p) /
        (upperPythagConst p *
          (‖f - f 0 • monomial p 0‖ ^ upperPythagExp p + ‖f‖ ^ upperPythagExp p)) ≤
      ‖(opa p 0 f).coeff 0‖ ^ upperPythagExp p := by
  let lam := (opa p 0 f).coeff 0
  let s := upperPythagExp p
  let K₂ := upperPythagConst p
  have hs : 0 < s := upperPythagExp_pos hp
  have hK₂ : 0 < K₂ := upperPythagConst_pos hp
  have hsum_pos : 0 < ‖f - f 0 • monomial p 0‖ ^ s + ‖f‖ ^ s :=
    norm_sub_eval_zero_rpow_add_norm_rpow_pos hf0 s
  have hden_pos : 0 < K₂ * (‖f - f 0 • monomial p 0‖ ^ s + ‖f‖ ^ s) := mul_pos hK₂ hsum_pos
  have hu1 := norm_smul_sub_one_rpow_le hp f lam
  have hu2 := one_le_norm_opa_zero_sub_one_rpow_add hp f
  have hcomb1 : 1 ≤ ‖lam * f 0 - 1‖ ^ s + K₂ * ‖lam • (f - f 0 • monomial p 0)‖ ^ s +
      K₂ * ‖lam • f‖ ^ s := by linarith
  have heval_le_opa : ‖lam * f 0 - 1‖ ^ s ≤ ‖lam • f - monomial p 0‖ ^ s := by
    have hortho := smul_eval_zero_sub_one_isBirkhoffOrthogonal hp f lam
    have h1 := (isBirkhoffOrthogonal_def (𝕜 := ℂ) (x := _) (y := _)).mp hortho 1
    rw [one_smul, add_eval_zero_decomp, norm_smul, norm_monomial, mul_one] at h1
    exact Real.rpow_le_rpow (norm_nonneg _) h1 hs.le
  have hcomb2 : 1 ≤ ‖lam • f - monomial p 0‖ ^ s + K₂ * ‖lam • (f - f 0 • monomial p 0)‖ ^ s +
      K₂ * ‖lam • f‖ ^ s := by linarith
  have hopa_le_c : ‖lam • f - monomial p 0‖ ^ s ≤ ‖c • f - monomial p 0‖ ^ s :=
    Real.rpow_le_rpow (norm_nonneg _) (norm_opa_zero_sub_one_le hp f c) hs.le
  have hcomb3 : 1 ≤ ‖c • f - monomial p 0‖ ^ s + K₂ * ‖lam • (f - f 0 • monomial p 0)‖ ^ s +
      K₂ * ‖lam • f‖ ^ s := by linarith
  rw [norm_smul, Real.mul_rpow (norm_nonneg lam) (norm_nonneg _),
    norm_smul, Real.mul_rpow (norm_nonneg lam) (norm_nonneg _)] at hcomb3
  refine (div_le_iff₀ hden_pos).mpr ?_
  linarith

/-- Specialization of `norm_opa_zero_rpow_ge` to `c = (f 0)⁻¹`: for $1 < p < \infty$ and
`f : DiskHardySpace p` with `f 0 ≠ 0`,
`(1 - ‖(f 0)⁻¹ • (f - f 0 • 1)‖ ^ s) / (K₂ * (‖f - f 0 • 1‖ ^ s + ‖f‖ ^ s)) ≤ ‖λ‖ ^ s`. -/
theorem norm_opa_zero_rpow_ge_inv_eval_zero (hp : 1 < p) {f : DiskHardySpace p}
    (hf0 : f 0 ≠ 0) :
    (1 - ‖(f 0)⁻¹ • (f - f 0 • monomial p 0)‖ ^ upperPythagExp p) /
        (upperPythagConst p *
          (‖f - f 0 • monomial p 0‖ ^ upperPythagExp p + ‖f‖ ^ upperPythagExp p)) ≤
      ‖(opa p 0 f).coeff 0‖ ^ upperPythagExp p := by
  have h := norm_opa_zero_rpow_ge hp hf0 (f 0)⁻¹
  have heq : (f 0)⁻¹ • (f - f 0 • monomial p 0) = (f 0)⁻¹ • f - monomial p 0 := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hf0, one_smul]
  rwa [heq]

end DegreeZeroOPA

end Papers.arxiv_2305_16068

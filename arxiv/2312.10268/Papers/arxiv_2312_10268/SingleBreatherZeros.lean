/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinbing Chen, Dmitry E. Pelinovsky, "Bright
   and dark breathers of the Benjamin-Ono equation on the traveling periodic background",
   arXiv:2312.10268 (v1), https://arxiv.org/abs/2312.10268v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_10268.SingleBreatherPDE
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Figure 1 Breather Witnesses and Single-Breather Zero-Locus Analysis

This module formalizes the Figure 1 concrete bright and dark breather witnesses
(`fig1_brightBreather`, `fig1_darkBreather`), the frozen-`η` zero-locus characterization
(lines 298–308), the repaired 1D complex-`z` zero-locus formula, the uniform upper-half-plane zero
separation bound, and a genuine-carrier counterexample to the literal line 306 formula omitting
`z.im` from Jinbing Chen and Dmitry E. Pelinovsky, *Bright and dark breathers of the Benjamin–Ono
equation on the traveling periodic background* (`arXiv:2312.10268v1`), under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2312_10268.fig1_brightBreather` and
  `Papers.arxiv_2312_10268.fig1_darkBreather`: concrete Figure 1 witnesses verifying speed
  membership and `IsBOSolution`.
- `Papers.arxiv_2312_10268.singleBreather_frozen_eta_zero_locus_iff`: frozen-`η` two-variable
  zero-locus equivalence (lines 298–308).
- `Papers.arxiv_2312_10268.singleBreatherFC_im_ge_of_eq_zero`: uniform lower bound
  `min (1 / c) (φ / k) ≤ z.im` on every complex zero `z` of `singleBreatherFC`.
- `Papers.arxiv_2312_10268.singleBreatherFC_zero_locus_repaired`: exact 1D complex-`z` zero
  locus with the `c * z.im` shift retained.
- `Papers.arxiv_2312_10268.singleBreatherFC_zero_locus_line306_counterexample`: genuine-carrier
  counterexample to the literal line 306 formula omitting `z.im`.

## Source correspondence

- `BObreathersRev.tex`, lines 143–152 (Figure 1) and
  lines 296–309 (zero-locus analysis).

## Formalization Notes

- `BObreathersRev.tex`, lines 298–308 (`arXiv:2312.10268v1`): when
  checking that zeros of the leading-$O(\psi)$ breather function
  $f = \beta(1 - e^{i k \xi + \phi}) - (1 + i c \eta)(1 + e^{i k \xi + \phi})$ lie in the
  upper half-plane of $z = x + i y$, the source treats $\eta$ as real while solving for complex
  $\xi$, obtaining
  $\mathrm{Im}(\xi) = k^{-1}(\phi + \frac{1}{2}\log \frac{(\beta + 1)^2 + c^2 \eta^2}
  {(\beta - 1)^2 + c^2 \eta^2})$ (line 306). Along a 1D complex variable $z = x + i y$ where
  $\xi(z, t) = z - c_0 t - \xi_0$ and $\eta(z, t) = z - c t - \eta_0$ share the same imaginary
  part $y$, $1 + i c \eta = (1 - c y) + i c \eta_r$, so the exact zero locus satisfies
  $e^{i k \xi_r + \phi - k y} = \frac{\beta - 1 + c y - i c \eta_r}{\beta + 1 - c y + i c \eta_r}$
  with corrected $q(y, \eta_r) = \frac{1}{2}\log \frac{(\beta + 1 - c y)^2 + c^2 \eta_r^2}
  {(\beta - 1 + c y)^2 + c^2 \eta_r^2}$, and the literal line 306 formula fails at an explicit
  zero (`singleBreatherFC_zero_locus_line306_counterexample`). The upper-half-plane conclusion
  remains valid and holds uniformly with $\min(1/c, \phi/k) \le \mathrm{Im}(z)$
  (`singleBreatherFC_im_ge_of_eq_zero`).
-/

public section

namespace Papers.arxiv_2312_10268

open Filter Set Topology Complex Real

/-- Figure 1 left concrete bright breather witness (`k = 1`, `φ = 3`, `c = c₀ + 3 / 2`):
both speed membership and the classical Benjamin–Ono PDE hold. -/
theorem fig1_brightBreather (ξ₀ η₀ : ℝ) :
    let c : ℝ := c0 1 3 + 3 / 2
    IsBrightBreatherSpeed 1 3 c ∧ IsBOSolution (singleBreather 1 3 ξ₀ c η₀) := by
  have hbb : IsBrightBreatherSpeed 1 3 (c0 1 3 + 3 / 2) :=
    (isBrightBreatherSpeed_iff _ _ _).mpr ⟨by norm_num, by norm_num, by norm_num⟩
  exact ⟨hbb, hbb.isBOSolution ξ₀ η₀⟩

/-- Figure 1 right concrete dark breather witness (`k = 1`, `φ = 1 / 2`, `c = c₀ - 3 / 2`):
`c₀(1, 1/2) = coth(1/2) = (e + 1)/(e - 1) > 2`, so `c > 1/2 > 0`, and both speed membership and
the classical Benjamin–Ono PDE hold. -/
theorem fig1_darkBreather (ξ₀ η₀ : ℝ) :
    let c : ℝ := c0 1 (1 / 2) - 3 / 2
    IsDarkBreatherSpeed 1 (1 / 2) c ∧ IsBOSolution (singleBreather 1 (1 / 2) ξ₀ c η₀) := by
  have hexp_gt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero)]
  have hexp_lt3 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
  have hc0_gt2 : (2 : ℝ) < c0 1 (1 / 2) := by
    rw [c0_def, one_mul, Real.cosh_eq, Real.sinh_eq]
    have he2 : Real.exp (-(1 / 2 : ℝ)) = (Real.exp (1 / 2 : ℝ))⁻¹ := Real.exp_neg _
    have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
      rw [sq, ← Real.exp_add]; ring_nf
    have hep_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hsh_pos : 0 < (Real.exp (1 / 2 : ℝ) - Real.exp (-(1 / 2 : ℝ))) / 2 := by
      have : (1 / 2 : ℝ) > 0 := by norm_num
      linarith [Real.sinh_eq (1 / 2 : ℝ), Real.sinh_pos_iff.mpr this]
    rw [lt_div_iff₀ hsh_pos, he2]
    have h_inv_mul : Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ hep_pos.ne'
    have h_eq : ((Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2 -
        2 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2)) *
        Real.exp (1 / 2 : ℝ) = (3 - Real.exp 1) / 2 := by
      linear_combination -(1 / 2 : ℝ) * hsq + (3 / 2 : ℝ) * h_inv_mul
    have hpos : 0 < ((3 - Real.exp 1) / 2) * (Real.exp (1 / 2 : ℝ))⁻¹ := by
      exact mul_pos (by linarith) (inv_pos.mpr hep_pos)
    have hcalc : (Real.exp (1 / 2 : ℝ) + (Real.exp (1 / 2 : ℝ))⁻¹) / 2 -
        2 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2) =
        ((3 - Real.exp 1) / 2) * (Real.exp (1 / 2 : ℝ))⁻¹ := by
      rw [← h_eq, mul_assoc, h_inv_mul, mul_one]
    linarith
  have hdb : IsDarkBreatherSpeed 1 (1 / 2) (c0 1 (1 / 2) - 3 / 2) :=
    (isDarkBreatherSpeed_iff _ _ _).mpr ⟨by norm_num, by norm_num, by linarith, by norm_num⟩
  exact ⟨hdb, hdb.isBOSolution ξ₀ η₀⟩

/-- Frozen-`η` two-variable zero locus of the leading-$O(\psi)$ breather Hirota function:
if `η ∈ ℝ` and `(β - 1)^2 + c^2 * η^2 ≠ 0`, then
`β * (1 - exp(i k ξ + φ)) - (1 + i c η) * (1 + exp(i k ξ + φ)) = 0` holds iff
`exp(i k ξ + φ) = (β - 1 - i c η) / (β + 1 + i c η)`, and this implies the exact imaginary-part
formula `ξ.im = k⁻¹ * (φ + (1/2) * log(((β + 1)^2 + c^2 * η^2) / ((β - 1)^2 + c^2 * η^2)))`
with `q > 0` whenever `k, β, φ > 0`. -/
theorem singleBreather_frozen_eta_zero_locus_iff {β c k φ η : ℝ} (ξ : ℂ)
    (hβ_pos : 0 < β) (hne : (β - 1) ^ 2 + c ^ 2 * η ^ 2 ≠ 0) :
    ((β : ℂ) * (1 - Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ))) -
        (1 + I * (c : ℂ) * (η : ℂ)) * (1 + Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ))) = 0 ↔
      Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ)) =
        ((β : ℂ) - 1 - I * (c : ℂ) * (η : ℂ)) / ((β : ℂ) + 1 + I * (c : ℂ) * (η : ℂ))) ∧
    (((β : ℂ) * (1 - Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ))) -
        (1 + I * (c : ℂ) * (η : ℂ)) * (1 + Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ))) = 0) →
      k ≠ 0 →
      let q : ℝ := (1 / 2 : ℝ) *
        Real.log (((β + 1) ^ 2 + c ^ 2 * η ^ 2) / ((β - 1) ^ 2 + c ^ 2 * η ^ 2))
      0 < q ∧ ξ.im = k⁻¹ * (φ + q)) := by
  let numC : ℂ := (β : ℂ) - 1 - I * (c : ℂ) * (η : ℂ)
  let denC : ℂ := (β : ℂ) + 1 + I * (c : ℂ) * (η : ℂ)
  let W : ℂ := Complex.exp (I * (k : ℂ) * ξ + (φ : ℂ))
  have hden_ne : denC ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [denC] at hre
    linarith
  have hnum_ne : numC ≠ 0 := by
    intro h0
    apply hne
    have hnsq := congrArg Complex.normSq h0
    rw [Complex.normSq_apply, Complex.normSq_zero] at hnsq
    simp only [numC, sub_re, sub_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      one_re, one_im, I_re, I_im, zero_mul, sub_zero, one_mul, zero_sub] at hnsq
    linarith
  have h_iff : ((β : ℂ) * (1 - W) - (1 + I * (c : ℂ) * (η : ℂ)) * (1 + W) = 0) ↔
      W = numC / denC := by
    have hlin : (β : ℂ) * (1 - W) - (1 + I * (c : ℂ) * (η : ℂ)) * (1 + W) =
        numC - denC * W := by
      dsimp only [numC, denC]; ring
    rw [hlin, sub_eq_zero, eq_comm, eq_div_iff hden_ne, mul_comm W denC]
  refine ⟨h_iff, fun hz hk_ne ↦ ?_⟩
  intro q
  have hW : W = numC / denC := h_iff.mp hz
  have hnormSq_num : Complex.normSq numC = (β - 1) ^ 2 + c ^ 2 * η ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [numC, sub_re, sub_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      one_re, one_im, I_re, I_im, zero_mul, sub_zero, one_mul, zero_sub]
    ring
  have hnormSq_den : Complex.normSq denC = (β + 1) ^ 2 + c ^ 2 * η ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [denC, add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      one_re, one_im, I_re, I_im, zero_mul, sub_zero, one_mul, zero_add]
    ring
  have hratio_gt1 : 1 < ((β + 1) ^ 2 + c ^ 2 * η ^ 2) / ((β - 1) ^ 2 + c ^ 2 * η ^ 2) := by
    have hnum_pos : 0 < (β - 1) ^ 2 + c ^ 2 * η ^ 2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · exfalso; have : 0 ≤ (β - 1) ^ 2 + c ^ 2 * η ^ 2 := by positivity
        linarith
      · exact h
    rw [one_lt_div hnum_pos]
    nlinarith
  have hq_pos : 0 < q := mul_pos (by norm_num) (Real.log_pos hratio_gt1)
  have hnsq_W : Complex.normSq W = Real.exp (2 * (φ - k * ξ.im)) := by
    dsimp only [W]
    rw [← Complex.sq_norm, Complex.norm_exp, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, add_re, mul_re, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_zero, one_mul, mul_im, zero_add]
    ring_nf
  have hnsq_quot : Complex.normSq W =
      ((β - 1) ^ 2 + c ^ 2 * η ^ 2) / ((β + 1) ^ 2 + c ^ 2 * η ^ 2) := by
    rw [hW, Complex.normSq_div, hnormSq_num, hnormSq_den]
  have hlog := congrArg Real.log hnsq_W
  rw [hnsq_quot, Real.log_exp] at hlog
  have h_inv_log : Real.log (((β - 1) ^ 2 + c ^ 2 * η ^ 2) / ((β + 1) ^ 2 + c ^ 2 * η ^ 2)) =
      -(2 * q) := by
    dsimp only [q]
    have hden_pos : 0 < (β + 1) ^ 2 + c ^ 2 * η ^ 2 := by positivity
    have hnum_pos : 0 < (β - 1) ^ 2 + c ^ 2 * η ^ 2 := by positivity
    rw [Real.log_div hnum_pos.ne' hden_pos.ne', Real.log_div hden_pos.ne' hnum_pos.ne']
    ring
  rw [h_inv_log] at hlog
  refine ⟨hq_pos, ?_⟩
  have h_im : k * ξ.im = φ + q := by linarith
  rw [← h_im]
  field_simp [hk_ne]

/-- Every zero `z` of the complexified 1D single-breather Hirota function `singleBreatherFC`
lies strictly in the upper half-plane, uniformly bounded away from the real axis:
`min (1 / c) (φ / k) ≤ z.im`. -/
theorem singleBreatherFC_im_ge_of_eq_zero {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (_hφ : 0 < φ) (hc : 0 < c) (hreg : k < |c - c0 k φ|)
    {z : ℂ} {t : ℝ} (hz : singleBreatherFC k φ ξ₀ c η₀ z t = 0) :
    min (1 / c) (φ / k) ≤ z.im := by
  let β : ℝ := breatherBeta (c0 k φ) c k
  have hβ : 0 < β := breatherBeta_pos hc hk hreg
  let η_r : ℝ := twCoord c η₀ z.re t
  let B : ℂ := ((β + 1 - c * z.im : ℝ) : ℂ) + I * (c : ℂ) * (η_r : ℂ)
  let A : ℂ := ((β - 1 + c * z.im : ℝ) : ℂ) - I * (c : ℂ) * (η_r : ℂ)
  let W : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))
  have hfc_eq : singleBreatherFC k φ ξ₀ c η₀ z t = A - B * W := by
    rw [singleBreatherFC_def]
    dsimp only [A, B, W, β, η_r]
    simp only [twCoord_def, twCoordC_def]
    apply Complex.ext
    · simp [mul_re, mul_im]; ring
    · simp [mul_re, mul_im]; ring
  have hAB : A = B * W := sub_eq_zero.mp (hfc_eq ▸ hz)
  have hnsq_eq : Complex.normSq A = Complex.normSq B * Complex.normSq W := by rw [hAB, map_mul]
  have hnsq_B_sub_A : Complex.normSq B - Complex.normSq A = 4 * β * (1 - c * z.im) := by
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [B, A, add_re, add_im, sub_re, sub_im, mul_re, mul_im, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, zero_mul, sub_zero, one_mul, zero_add]
    ring
  have hnsq_W : Complex.normSq W = Real.exp (2 * (φ - k * z.im)) := by
    dsimp only [W]
    rw [← Complex.sq_norm, Complex.norm_exp, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, twCoordC_def, add_re, mul_re, sub_re, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, one_mul, mul_im,
      sub_im, zero_add]
    ring_nf
  by_contra hlt
  rw [not_le, lt_min_iff] at hlt
  have h1 : c * z.im < 1 := by
    calc c * z.im < c * (1 / c) := mul_lt_mul_of_pos_left hlt.1 hc
      _ = 1 := mul_div_cancel₀ _ hc.ne'
  have h2 : k * z.im < φ := by
    calc k * z.im < k * (φ / k) := mul_lt_mul_of_pos_left hlt.2 hk
      _ = φ := mul_div_cancel₀ _ hk.ne'
  have hW_gt : 1 < Complex.normSq W := by rw [hnsq_W, Real.one_lt_exp_iff]; linarith
  have hB_gt_A : Complex.normSq A < Complex.normSq B := by
    have hpos : 0 < 4 * β * (1 - c * z.im) := mul_pos (mul_pos (by norm_num) hβ) (by linarith)
    linarith
  have hB_pos : 0 < Complex.normSq B := lt_of_le_of_lt (Complex.normSq_nonneg A) hB_gt_A
  have hAB_gt : Complex.normSq B < Complex.normSq B * Complex.normSq W :=
    lt_mul_of_one_lt_right hB_pos hW_gt
  linarith

/-- Repaired 1D complex-`z` zero-locus formula for `singleBreatherFC k φ ξ₀ c η₀ z t = 0`:
since `twCoordC c η₀ z t` carries the same imaginary part `z.im`, the real part of `1 + i c η`
shifts to `1 - c * z.im`, giving the exact imaginary part formula with `z.im`-dependent
numerator and denominator whenever `(β - 1 + c * z.im)^2 + c^2 * (twCoord c η₀ z.re t)^2 ≠ 0`. -/
theorem singleBreatherFC_zero_locus_repaired {k φ ξ₀ c η₀ : ℝ}
    (hk : 0 < k) (_hφ : 0 < φ) (hc : 0 < c) (_hreg : k < |c - c0 k φ|)
    {z : ℂ} {t : ℝ} (hz : singleBreatherFC k φ ξ₀ c η₀ z t = 0)
    (hne : (breatherBeta (c0 k φ) c k - 1 + c * z.im) ^ 2 +
      c ^ 2 * (twCoord c η₀ z.re t) ^ 2 ≠ 0) :
    (twCoordC (c0 k φ) ξ₀ z t).im =
      k⁻¹ * (φ + (1 / 2 : ℝ) *
        Real.log (((breatherBeta (c0 k φ) c k + 1 - c * z.im) ^ 2 +
            c ^ 2 * (twCoord c η₀ z.re t) ^ 2) /
          ((breatherBeta (c0 k φ) c k - 1 + c * z.im) ^ 2 +
            c ^ 2 * (twCoord c η₀ z.re t) ^ 2))) := by
  let β : ℝ := breatherBeta (c0 k φ) c k
  let η_r : ℝ := twCoord c η₀ z.re t
  let B : ℂ := ((β + 1 - c * z.im : ℝ) : ℂ) + I * (c : ℂ) * (η_r : ℂ)
  let A : ℂ := ((β - 1 + c * z.im : ℝ) : ℂ) - I * (c : ℂ) * (η_r : ℂ)
  let W : ℂ := Complex.exp (I * (k : ℂ) * twCoordC (c0 k φ) ξ₀ z t + (φ : ℂ))
  have hfc_eq : singleBreatherFC k φ ξ₀ c η₀ z t = A - B * W := by
    rw [singleBreatherFC_def]
    dsimp only [A, B, W, β, η_r]
    simp only [twCoord_def, twCoordC_def]
    apply Complex.ext
    · simp [mul_re, mul_im]; ring
    · simp [mul_re, mul_im]; ring
  have hAB : A = B * W := sub_eq_zero.mp (hfc_eq ▸ hz)
  have hnsq_A : Complex.normSq A = (β - 1 + c * z.im) ^ 2 + c ^ 2 * η_r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [A, sub_re, sub_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, zero_mul, sub_zero, one_mul, zero_sub]
    ring
  have hnsq_B : Complex.normSq B = (β + 1 - c * z.im) ^ 2 + c ^ 2 * η_r ^ 2 := by
    rw [Complex.normSq_apply]
    simp only [B, add_re, add_im, mul_re, mul_im, Complex.ofReal_re, Complex.ofReal_im,
      I_re, I_im, zero_mul, sub_zero, one_mul, zero_add]
    ring
  have hA_pos : 0 < Complex.normSq A := by
    rw [hnsq_A]
    exact lt_of_le_of_ne (by positivity) (Ne.symm hne)
  have hB_pos : 0 < Complex.normSq B := by
    by_contra hB0
    rw [not_lt] at hB0
    have hnsq_eq : Complex.normSq A = Complex.normSq B * Complex.normSq W := by rw [hAB, map_mul]
    have hW_nn : 0 ≤ Complex.normSq W := Complex.normSq_nonneg W
    nlinarith
  have hW_eq : Complex.normSq W = Complex.normSq A / Complex.normSq B := by
    rw [hAB, map_mul]; field_simp [hB_pos.ne']
  have hW_exp : Complex.normSq W = Real.exp (2 * (φ - k * z.im)) := by
    dsimp only [W]
    rw [← Complex.sq_norm, Complex.norm_exp, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat, twCoordC_def, add_re, mul_re, sub_re, Complex.ofReal_re,
      Complex.ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero, one_mul, mul_im,
      sub_im, zero_add]
    ring_nf
  have hlog := congrArg Real.log hW_exp
  rw [hW_eq, hnsq_A, hnsq_B, Real.log_exp] at hlog
  have hA_pos' : 0 < (β - 1 + c * z.im) ^ 2 + c ^ 2 * η_r ^ 2 := by rwa [← hnsq_A]
  have hB_pos' : 0 < (β + 1 - c * z.im) ^ 2 + c ^ 2 * η_r ^ 2 := by rwa [← hnsq_B]
  have hlog_inv : Real.log (((β - 1 + c * z.im) ^ 2 + c ^ 2 * η_r ^ 2) /
      ((β + 1 - c * z.im) ^ 2 + c ^ 2 * η_r ^ 2)) =
      -Real.log (((β + 1 - c * z.im) ^ 2 + c ^ 2 * η_r ^ 2) /
        ((β - 1 + c * z.im) ^ 2 + c ^ 2 * η_r ^ 2)) := by
    rw [Real.log_div hA_pos'.ne' hB_pos'.ne', Real.log_div hB_pos'.ne' hA_pos'.ne']; ring
  rw [hlog_inv] at hlog
  have him : (twCoordC (c0 k φ) ξ₀ z t).im = z.im := twCoordC_im _ _ _ _
  rw [him]
  have h_eq : k * z.im = φ + (1 / 2 : ℝ) *
      Real.log (((β + 1 - c * z.im) ^ 2 + c ^ 2 * η_r ^ 2) /
        ((β - 1 + c * z.im) ^ 2 + c ^ 2 * η_r ^ 2)) := by
    linarith
  rw [← h_eq]; field_simp [hk.ne']

/-- Genuine-carrier counterexample to the literal 1D zero-locus formula omitting `z.im`:
for the admissible bright breather parameters `k = 1`, `φ = 1`, `c = c0 1 1 + 2`, `ξ₀ = 0`,
`η₀ = 0`, `t = 0`, there exists `y₀ > 0` such that `z₀ = I * y₀` is an exact zero of
`singleBreatherFC`, yet `Im(ξ(z₀, 0))` disagrees with the expression omitting `z₀.im`. -/
theorem singleBreatherFC_zero_locus_line306_counterexample :
    let c : ℝ := c0 1 1 + 2
    let β : ℝ := breatherBeta (c0 1 1) c 1
    IsBrightBreatherSpeed 1 1 c ∧
    ∃ y₀ : ℝ, 0 < y₀ ∧
      let z₀ : ℂ := I * (y₀ : ℂ)
      singleBreatherFC 1 1 0 c 0 z₀ 0 = 0 ∧
      (twCoordC (c0 1 1) 0 z₀ 0).im ≠
        1⁻¹ * (1 + (1 / 2 : ℝ) *
          Real.log (((β + 1) ^ 2 + c ^ 2 * twCoord c 0 z₀.re 0 ^ 2) /
            ((β - 1) ^ 2 + c ^ 2 * twCoord c 0 z₀.re 0 ^ 2))) := by
  intro c β
  have hbb : IsBrightBreatherSpeed 1 1 c :=
    (isBrightBreatherSpeed_iff 1 1 c).mpr ⟨zero_lt_one, zero_lt_one, by dsimp [c]; linarith⟩
  have hc_pos : 0 < c := hbb.c_pos
  have hc_gt : 2 < c := by dsimp [c]; linarith [c0_pos zero_lt_one zero_lt_one]
  have hβ_eq : β = 2 * c / 3 := by dsimp [β, c]; rw [breatherBeta_def]; ring
  have hβ_gt : 4 / 3 < β := by rw [hβ_eq]; linarith
  let g : ℝ → ℝ := fun y ↦ (β + 1 - c * y) * Real.exp (1 - y) - (β - 1 + c * y)
  have hg_cont : Continuous g := by fun_prop
  have hg0 : 0 < g 0 := by
    dsimp only [g]
    have he : 1 < Real.exp (1 - 0) := by rw [sub_zero, Real.one_lt_exp_iff]; exact zero_lt_one
    nlinarith
  let y_hi : ℝ := (β + 1) / c
  have hy_hi_pos : 0 < y_hi := div_pos (by linarith) hc_pos
  have hg_hi : g y_hi < 0 := by
    dsimp only [g, y_hi]
    rw [mul_div_cancel₀ _ hc_pos.ne']
    linarith
  obtain ⟨y₀, hy₀_mem, hy₀_root⟩ :=
    intermediate_value_Icc' hy_hi_pos.le hg_cont.continuousOn ⟨hg_hi.le, hg0.le⟩
  have hy₀_pos : 0 < y₀ := by
    rcases eq_or_lt_of_le hy₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  refine ⟨hbb, y₀, hy₀_pos, ?_, ?_⟩
  · let z₀ : ℂ := I * (y₀ : ℂ)
    have hW : Complex.exp (I * (1 : ℂ) * twCoordC (c0 1 1) 0 z₀ 0 + (1 : ℂ)) =
        (Real.exp (1 - y₀) : ℂ) := by
      have harg : I * (1 : ℂ) * twCoordC (c0 1 1) 0 z₀ 0 + (1 : ℂ) = ((1 - y₀ : ℝ) : ℂ) := by
        simp only [z₀, twCoordC_def, Complex.ofReal_zero, mul_zero, sub_zero, mul_one,
          Complex.ofReal_sub, Complex.ofReal_one]
        linear_combination (y₀ : ℂ) * I_sq
      rw [harg, Complex.ofReal_exp]
    have hη : (1 : ℂ) + I * (c : ℂ) * twCoordC c 0 z₀ 0 = ((1 - c * y₀ : ℝ) : ℂ) := by
      simp only [z₀, twCoordC_def, Complex.ofReal_zero, mul_zero, sub_zero, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_mul]
      linear_combination (c : ℂ) * (y₀ : ℂ) * I_sq
    rw [singleBreatherFC_def]
    change (β : ℂ) * (1 - Complex.exp (I * (1 : ℂ) * twCoordC (c0 1 1) 0 z₀ 0 + (1 : ℂ))) -
        (1 + I * (c : ℂ) * twCoordC c 0 z₀ 0) *
          (1 + Complex.exp (I * (1 : ℂ) * twCoordC (c0 1 1) 0 z₀ 0 + (1 : ℂ))) = 0
    rw [hW, hη]
    have hreal : (β : ℂ) * (1 - (Real.exp (1 - y₀) : ℂ)) -
        ((1 - c * y₀ : ℝ) : ℂ) * (1 + (Real.exp (1 - y₀) : ℂ)) = ((-g y₀ : ℝ) : ℂ) := by
      dsimp only [g, β]; push_cast; ring
    rw [hreal, hy₀_root, neg_zero, Complex.ofReal_zero]
  · let z₀ : ℂ := I * (y₀ : ℂ)
    have him_eq : (twCoordC (c0 1 1) 0 z₀ 0).im = y₀ := by simp [z₀, twCoordC_def]
    have htw_re : twCoord c 0 z₀.re 0 = 0 := by simp [z₀, twCoord_def]
    rw [him_eq, htw_re]
    have hβ_gt1 : 0 < β - 1 := by linarith
    have hratio_gt1 : 1 < (β + 1) ^ 2 / (β - 1) ^ 2 := by
      rw [one_lt_div (sq_pos_of_pos hβ_gt1)]; nlinarith
    have hlog_pos : 0 < Real.log ((β + 1) ^ 2 / (β - 1) ^ 2) := Real.log_pos hratio_gt1
    have hlt_yhi : y₀ < y_hi :=
      lt_of_le_of_ne hy₀_mem.2 (fun h ↦ by rw [h] at hy₀_root; linarith)
    have hc_y0_lt : c * y₀ < β + 1 := by
      calc c * y₀ < c * y_hi := mul_lt_mul_of_pos_left hlt_yhi hc_pos
        _ = β + 1 := mul_div_cancel₀ _ hc_pos.ne'
    have hy0_lt_one : y₀ < 1 := by
      by_contra h1
      rw [not_lt] at h1
      have h_cy : c ≤ c * y₀ := by nlinarith
      have hc_gt3 : 3 < c := by
        have hc0_gt1 : 1 < c0 1 1 := by
          have := c0_gt (k := 1) (φ := 1) zero_lt_one zero_lt_one; linarith
        dsimp [c]; linarith
      rw [hβ_eq] at hc_y0_lt
      linarith
    have h0 : ((β + 1) ^ 2 + c ^ 2 * (0 : ℝ) ^ 2) / ((β - 1) ^ 2 + c ^ 2 * (0 : ℝ) ^ 2) =
        (β + 1) ^ 2 / (β - 1) ^ 2 := by ring
    rw [h0, inv_one, one_mul]
    linarith

end Papers.arxiv_2312_10268

end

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

public import Papers.arxiv_2305_16068.DegreeOne

/-!
# Boundary Integral Formulas for Linear OPAs

This module formalizes Section 4.4 (`OPAs_ACT_I_FINAL.tex:603-653`, `\label{formulasforw}`) of
Raymond Centner, Raymond Cheng, and Christopher Felder, *Optimal Polynomial Approximants in $H^p$*
(`arXiv:2305.16068`), under standard Lean axioms:

1. **Boundary integrals $A, B, C, D$**: `opaOneIntA`, `opaOneIntB`, `opaOneIntC`, `opaOneIntD`,
   `IntegrableOpaOneInt`, `opaOneIntC_im_eq_zero`, `opaOneIntC_re_nonneg`, and
   `norm_opaOneIntD_le_re_opaOneIntC`.
2. **Integrability criteria (`OPAs_ACT_I_FINAL.tex:623`)**: `integrable_opaOneInt_of_two_le`,
   `integrable_opaOneInt_of_memLp_two_of_norm_lt_one`,
   `integrable_opaOneInt_of_ae_norm_le_of_norm_lt_one`, and
   `integrable_opaOneInt_of_linear_norm_lt_one`.
3. **Orthogonality linear system and formulas (1)–(5) (`\label{formulasforw}`)**:
   `opaOneInt_system`, `opa_one_root_eq_one`, `opa_one_root_eq_two`, `opa_one_root_eq_three`,
   `opa_one_leading_eq_four_repaired`, `opa_one_leading_eq_five`, and `not_formulasforw_four_tex`.

## Formalization notes

- **Theorem 4.5, equation (4) (`OPAs_ACT_I_FINAL.tex:618`)**: Solving the
  $2 \times 2$ system gives $a = (B - w A) / (C - w D - w\bar{D} + w^2 C)$
  (`opa_one_leading_eq_four_repaired`) rather than $(B - w A) / (2 C - w\bar{D} - \bar{w}D)$
  (`not_formulasforw_four_tex`).
-/

public section

noncomputable section

open Complex Complex.DiskHardySpace Filter MeasureTheory Metric NormedSpace PolydiscHardyCore
  Polynomial Set Submodule Topology
open scoped BigOperators ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2305_16068

/-! ### Section 4.4: Boundary Integral Formulas for $w$ and $a$ -/

/-- Boundary integral $A = \int_{\mathbb{T}} |Q f - 1|^{p-2} \overline{f}\,dm$
(`OPAs_ACT_I_FINAL.tex:606`). -/
def opaOneIntA (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (Q : ℂ[X]) : ℂ :=
  ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
    star ((boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Boundary integral $B = \int_{\mathbb{T}} |Q f - 1|^{p-2} \overline{z f}\,dm$
(`OPAs_ACT_I_FINAL.tex:607`). -/
def opaOneIntB (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (Q : ℂ[X]) : ℂ :=
  ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
    star (circleChar θ * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Boundary integral $C = \int_{\mathbb{T}} |Q f - 1|^{p-2} |f|^2\,dm$
(`OPAs_ACT_I_FINAL.tex:608`). -/
def opaOneIntC (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (Q : ℂ[X]) : ℂ :=
  ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
    (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Boundary integral $D = \int_{\mathbb{T}} |Q f - 1|^{p-2} \bar{z} |f|^2\,dm$
(`OPAs_ACT_I_FINAL.tex:609`). -/
def opaOneIntD (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (Q : ℂ[X]) : ℂ :=
  ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
    star (circleChar θ) *
    (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
    ∂PolydiscHardyCore.unitCircleMeasure

/-- Integrability of the four boundary integrands defining $A, B, C, D$. -/
def IntegrableOpaOneInt (p : ℝ) [Fact (1 ≤ p)] (f : DiskHardySpace p) (Q : ℂ[X]) : Prop :=
  Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      star ((boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)) PolydiscHardyCore.unitCircleMeasure ∧
  Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      star (circleChar θ * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ))
      PolydiscHardyCore.unitCircleMeasure ∧
  Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      PolydiscHardyCore.unitCircleMeasure ∧
  Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      PolydiscHardyCore.unitCircleMeasure

section DegreeOneFormulasSection

variable {p : ℝ} [Fact (1 ≤ p)]

/-- Definitional formula for `opaOneIntA`. -/
theorem opaOneIntA_def (f : DiskHardySpace p) (Q : ℂ[X]) :
    opaOneIntA p f Q = ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q -
      DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      star ((boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)
      ∂PolydiscHardyCore.unitCircleMeasure := by
  unfold opaOneIntA; rfl

/-- Definitional formula for `opaOneIntB`. -/
theorem opaOneIntB_def (f : DiskHardySpace p) (Q : ℂ[X]) :
    opaOneIntB p f Q = ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q -
      DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      star (circleChar θ * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)
      ∂PolydiscHardyCore.unitCircleMeasure := by
  unfold opaOneIntB; rfl

/-- Definitional formula for `opaOneIntC`. -/
theorem opaOneIntC_def (f : DiskHardySpace p) (Q : ℂ[X]) :
    opaOneIntC p f Q = ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q -
      DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
      ∂PolydiscHardyCore.unitCircleMeasure := by
  unfold opaOneIntC; rfl

/-- Definitional formula for `opaOneIntD`. -/
theorem opaOneIntD_def (f : DiskHardySpace p) (Q : ℂ[X]) :
    opaOneIntD p f Q = ∫ θ, ((‖(boundaryLp p (polyMulHardy p f Q -
      DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      star (circleChar θ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
      ∂PolydiscHardyCore.unitCircleMeasure := by
  unfold opaOneIntD; rfl

/-- Definitional characterization of `IntegrableOpaOneInt`. -/
theorem integrableOpaOneInt_def (f : DiskHardySpace p) (Q : ℂ[X]) :
    IntegrableOpaOneInt p f Q ↔
      Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        star ((boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ)) PolydiscHardyCore.unitCircleMeasure ∧
      Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        star (circleChar θ * (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ))
        PolydiscHardyCore.unitCircleMeasure ∧
      Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
        PolydiscHardyCore.unitCircleMeasure ∧
      Integrable (fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q -
        DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
        star (circleChar θ) *
        (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
        PolydiscHardyCore.unitCircleMeasure := by
  unfold IntegrableOpaOneInt; exact Iff.rfl

private lemma mul_circleChar_mem_ball_f {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (θ : AddCircle (1 : ℝ)) : (r : ℂ) * circleChar θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
    norm_circleChar, mul_one]; exact hr1

theorem opaOneIntC_im_eq_zero (f : DiskHardySpace p) (Q : ℂ[X]) :
    (opaOneIntC p f Q).im = 0 := by
  dsimp [opaOneIntC]
  have heq : (fun θ : AddCircle (1 : ℝ) ↦
      ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) =
      fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ) :=
    funext fun _ ↦ (Complex.ofReal_mul _ _).symm
  rw [heq, integral_complex_ofReal, Complex.ofReal_im]

theorem opaOneIntC_re_nonneg (f : DiskHardySpace p) (Q : ℂ[X]) :
    0 ≤ (opaOneIntC p f Q).re := by
  dsimp [opaOneIntC]
  have heq : (fun θ : AddCircle (1 : ℝ) ↦
      ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) =
      fun θ ↦ ((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ) :=
    funext fun _ ↦ (Complex.ofReal_mul _ _).symm
  rw [heq, integral_complex_ofReal, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (sq_nonneg _)

/-- `‖D‖ ≤ (Re C)` (`OPAs_ACT_I_FINAL.tex:608-609`). -/
theorem norm_opaOneIntD_le_re_opaOneIntC (f : DiskHardySpace p) (Q : ℂ[X])
    (hint : IntegrableOpaOneInt p f Q) :
    ‖opaOneIntD p f Q‖ ≤ (opaOneIntC p f Q).re := by
  dsimp [opaOneIntD, opaOneIntC]
  rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint.2.2.1]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hint.2.2.2.norm
    (Complex.reCLM.integrable_comp hint.2.2.1) fun θ ↦ ?_)
  have h1 : ‖((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))‖ =
      ‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) := by
    rw [norm_mul, norm_mul, Complex.norm_real, norm_star, norm_circleChar, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      Real.norm_of_nonneg (sq_nonneg _)]
  have h2 : Complex.reCLM (((‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) : ℝ) : ℂ) *
      (((‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) =
      ‖(boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0) :
        AddCircle (1 : ℝ) → ℂ) θ‖ ^ (p - 2) *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ) := by
    rw [← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re]
  simp only [← Complex.star_def] at *; rw [h1, h2]

private lemma rpow_sub_two_mul_pow_le {x y q : ℝ} {k : ℕ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 2 ≤ q) (hk : k ≤ 2) : x ^ (q - 2) * y ^ k ≤ x ^ q + y ^ q + 1 := by
  have hm_nn : 0 ≤ max x y := le_max_of_le_left hx
  have h1 : x ^ (q - 2) * y ^ k ≤ max x y ^ (q - 2 + (k : ℝ)) := by
    have hm1 := Real.rpow_le_rpow hx (le_max_left x y) (sub_nonneg.mpr hq)
    have hm2 : y ^ k ≤ max x y ^ (k : ℝ) := by
      rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow hy (le_max_right x y) (Nat.cast_nonneg k)
    rcases eq_or_ne (max x y) 0 with hm0 | hm0
    · have hx0 : x = 0 := le_antisymm (hm0 ▸ le_max_left x y) hx
      have hy0 : y = 0 := le_antisymm (hm0 ▸ le_max_right x y) hy
      subst hx0; subst hy0
      rcases eq_or_ne k 0 with rfl | hk0
      · rcases eq_or_ne (q - 2) 0 with hq20 | hq20 <;> simp [hq20, Real.zero_rpow]
      · simp [zero_pow hk0, Real.rpow_nonneg le_rfl]
    · have hm_pos : 0 < max x y := lt_of_le_of_ne hm_nn (Ne.symm hm0)
      calc x ^ (q - 2) * y ^ k ≤ max x y ^ (q - 2) * max x y ^ (k : ℝ) :=
            mul_le_mul hm1 hm2 (pow_nonneg hy k) (Real.rpow_nonneg hm_pos.le _)
        _ = max x y ^ (q - 2 + (k : ℝ)) := (Real.rpow_add hm_pos _ _).symm
  have h2 : max x y ^ (q - 2 + (k : ℝ)) ≤ max x y ^ q + 1 := by
    have hexp_nn : 0 ≤ q - 2 + (k : ℝ) := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have hexp_le : q - 2 + (k : ℝ) ≤ q := by have : (k : ℝ) ≤ 2 := Nat.cast_le.mpr hk; linarith
    rcases le_or_gt (max x y) 1 with hm1 | hm1
    · linarith [Real.rpow_le_one hm_nn hm1 hexp_nn, Real.rpow_nonneg hm_nn q]
    · linarith [Real.rpow_le_rpow_of_exponent_le hm1.le hexp_le]
  have h3 : max x y ^ q ≤ x ^ q + y ^ q := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]; linarith [Real.rpow_nonneg hx q]
    · rw [max_eq_left hyx]; linarith [Real.rpow_nonneg hy q]
  linarith

private lemma integrable_opaOneInt_aux {q : ℝ} {u v : AddCircle (1 : ℝ) → ℂ}
    (h1 : Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (v θ))
      PolydiscHardyCore.unitCircleMeasure)
    (h3 : Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      PolydiscHardyCore.unitCircleMeasure) :
    Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (v θ))
      PolydiscHardyCore.unitCircleMeasure ∧
    Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (circleChar θ * v θ))
      PolydiscHardyCore.unitCircleMeasure ∧
    Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      PolydiscHardyCore.unitCircleMeasure ∧
    Integrable (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (circleChar θ) *
        (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) PolydiscHardyCore.unitCircleMeasure := by
  refine ⟨h1, ?_, h3, ?_⟩
  · rw [show (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (circleChar θ * v θ)) =
        fun θ ↦ star (circleChar θ) * (((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (v θ)) from
        funext fun θ ↦ by rw [star_mul]; ring]
    exact h1.bdd_mul continuous_circleChar.star.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by rw [norm_star, norm_circleChar])
  · rw [show (fun θ ↦ ((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * star (circleChar θ) *
        (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) = fun θ ↦ star (circleChar θ) *
        (((‖u θ‖ ^ (q - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) from funext fun θ ↦ by ring]
    exact h3.bdd_mul continuous_circleChar.star.aestronglyMeasurable
      (Eventually.of_forall fun θ ↦ by rw [norm_star, norm_circleChar])

/-- For $2 \le p < \infty$, all four boundary integrands in Theorem `\label{formulasforw}` are
unconditionally integrable (`OPAs_ACT_I_FINAL.tex:623`). -/
theorem integrable_opaOneInt_of_two_le (hp2 : 2 ≤ p) (f : DiskHardySpace p) (Q : ℂ[X]) :
    IntegrableOpaOneInt p f Q := by
  have hp_pos : 0 < p := zero_lt_two.trans_le hp2
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  have hu_mem := Lp.memLp (boundaryLp p (polyMulHardy p f Q - DiskHardySpace.monomial p 0))
  have hv_mem := Lp.memLp (boundaryLp p f)
  have hdom := ((hu_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).add
    (hv_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top)).add (integrable_const 1)
  have hu_rpow_m := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (hu_mem.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
  refine integrable_opaOneInt_aux ?_ ?_
  · refine hdom.mono' (hu_rpow_m.mul hv_mem.aestronglyMeasurable.star)
      (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
      norm_star]
    simpa [ENNReal.toReal_ofReal hp_pos.le, pow_one] using
      rpow_sub_two_mul_pow_le (norm_nonneg _) (norm_nonneg _) hp2 (by norm_num : 1 ≤ 2)
  · refine hdom.mono' (hu_rpow_m.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (hv_mem.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable))
      (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (sq_nonneg _)]
    simpa [ENNReal.toReal_ofReal hp_pos.le] using
      rpow_sub_two_mul_pow_le (norm_nonneg _) (norm_nonneg _) hp2 (le_refl 2)

private lemma ae_norm_boundaryLp_le_of_forall_apply_le (hp : 1 < p) (g : DiskHardySpace p)
    {r : ℝ} (h_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖g z‖ ≤ r) :
    ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ r := by
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hp_ne : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp_pos
  let excess : AddCircle (1 : ℝ) → ℝ :=
    fun θ ↦ (max 0 (‖(boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ‖ - r)) ^ p
  have hex_meas : AEStronglyMeasurable excess PolydiscHardyCore.unitCircleMeasure :=
    (((continuous_const.max (continuous_id.sub continuous_const)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable _).norm).aemeasurable.pow_const p).aestronglyMeasurable
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (h_le 0 (mem_ball_self zero_lt_one))
  have hex_int : Integrable excess PolydiscHardyCore.unitCircleMeasure :=
    ((Lp.memLp (boundaryLp p g)).integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top).mono'
      hex_meas (Eventually.of_forall fun θ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_max_left _ _) p),
          ENNReal.toReal_ofReal hp_pos.le]
        exact Real.rpow_le_rpow (le_max_left _ _) (max_le (norm_nonneg _) (by linarith)) hp_pos.le)
  have hlim0 : Tendsto (fun s : ℝ ↦ ‖(if hs : s ∈ Set.Ico (0 : ℝ) 1 then
        radialSliceLp p s hs.1 hs.2 g else 0) - boundaryLp p g‖ ^ p) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have htp := ((Real.continuous_rpow_const hp_pos.le).tendsto 0).comp
      (tendsto_iff_norm_sub_tendsto_zero.mp (tendsto_radialSliceLp_boundaryLp p g))
    rwa [Function.comp_def, Real.zero_rpow hp_pos.ne'] at htp
  have hint_zero : ∫ θ, excess θ ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds hlim0 ?_)
      (integral_nonneg fun θ ↦ Real.rpow_nonneg (le_max_left _ _) p)
    filter_upwards [Ico_mem_nhdsLT (zero_lt_one (α := ℝ))] with s hs
    rw [dite_eq_left hs]
    set d := radialSliceLp p s hs.1 hs.2 g - boundaryLp p g
    have hdiff_mem := Lp.memLp d
    have hnorm_eq : ‖d‖ ^ p = ∫ θ, ‖(d : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p
        ∂PolydiscHardyCore.unitCircleMeasure := by
      rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne ENNReal.ofReal_ne_top
          (Lp.aestronglyMeasurable _), ENNReal.toReal_ofReal hp_pos.le, ← ENNReal.toReal_rpow,
        ← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp_pos.ne', Real.rpow_one,
        integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) p)
          (hdiff_mem.aestronglyMeasurable.norm.aemeasurable.pow_const p).aestronglyMeasurable]
      congr 1; refine lintegral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
      change ‖(d : AddCircle (1 : ℝ) → ℂ) θ‖ₑ ^ p =
        ENNReal.ofReal (‖(d : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p)
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    rw [hnorm_eq]
    have hint_diff : Integrable (fun θ ↦ ‖(d : AddCircle (1 : ℝ) → ℂ) θ‖ ^ p)
        PolydiscHardyCore.unitCircleMeasure := by
      have h0 := hdiff_mem.integrable_norm_rpow hp_ne ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp_pos.le] at h0
    refine integral_mono_ae hex_int hint_diff ?_
    filter_upwards [Lp.coeFn_sub (radialSliceLp p s hs.1 hs.2 g) (boundaryLp p g),
      radialSliceLp_ae_eq s hs.1 hs.2 g] with θ hsub hrad
    dsimp only [excess, d]
    refine Real.rpow_le_rpow (le_max_left _ _) (max_le (norm_nonneg _) ?_) hp_pos.le
    rw [hsub, Pi.sub_apply, hrad]
    have hs_le : ‖g ((s : ℂ) * circleChar θ)‖ ≤ r :=
      h_le _ (mul_circleChar_mem_ball_f hs.1 hs.2 θ)
    have htri := norm_sub_norm_le ((boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ)
      (g ((s : ℂ) * circleChar θ))
    rw [norm_sub_rev] at htri; linarith
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun θ ↦ Real.rpow_nonneg (le_max_left _ _) p) hex_int).mp hint_zero
  refine hae0.mono fun θ hθ ↦ ?_
  dsimp [excess] at hθ
  have hm0 : max 0 (‖(boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ‖ - r) = 0 := by
    by_contra hne
    exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)) p).ne' hθ
  linarith [le_max_right (0 : ℝ) (‖(boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ‖ - r)]

/-- For $1 < p < \infty$, if `boundaryLp p f` is in $L^2(\mathbb{T})$ and
$\|Q f\|_\infty \le r < 1$, then all four boundary integrands in Theorem `\label{formulasforw}`
are integrable (`OPAs_ACT_I_FINAL.tex:623`). -/
theorem integrable_opaOneInt_of_memLp_two_of_norm_lt_one (hp : 1 < p) (f : DiskHardySpace p)
    (Q : ℂ[X]) (hf2 : MemLp (boundaryLp p f : AddCircle (1 : ℝ) → ℂ) 2
      PolydiscHardyCore.unitCircleMeasure)
    {r : ℝ} (hr1 : r < 1)
    (hQf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖polyMulHardy p f Q z‖ ≤ r) :
    IntegrableOpaOneInt p f Q := by
  rcases le_or_gt 2 p with hp2 | hp2
  · exact integrable_opaOneInt_of_two_le hp2 f Q
  · let g := polyMulHardy p f Q
    have hu_mem := Lp.memLp (boundaryLp p (g - DiskHardySpace.monomial p 0))
    have hv_mem := Lp.memLp (boundaryLp p f)
    have hg_ae := ae_norm_boundaryLp_le_of_forall_apply_le hp g hQf_le
    have hu_low : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
        1 - r ≤ ‖(boundaryLp p (g - DiskHardySpace.monomial p 0) : AddCircle (1 : ℝ) → ℂ) θ‖ := by
      filter_upwards [Lp.coeFn_sub (boundaryLp p g) (boundaryLp p (DiskHardySpace.monomial p 0)),
        hg_ae, boundaryLp_monomial_zero_ae_eq (p := p)] with θ hsub hgθ h1θ
      rw [map_sub, hsub, Pi.sub_apply, h1θ]
      have htri := norm_sub_norm_le (1 : ℂ) ((boundaryLp p g : AddCircle (1 : ℝ) → ℂ) θ)
      rw [norm_one, norm_sub_rev] at htri; linarith
    let M : ℝ := (1 - r) ^ (p - 2)
    have hu_rpow_le := hu_low.mono fun θ hθ ↦
      Real.rpow_le_rpow_of_nonpos (sub_pos.mpr hr1) hθ (sub_nonpos.mpr hp2.le)
    have hu_rpow_m := Complex.continuous_ofReal.comp_aestronglyMeasurable
      (hu_mem.aestronglyMeasurable.norm.aemeasurable.pow_const (p - 2)).aestronglyMeasurable
    refine integrable_opaOneInt_aux ?_ ?_
    · refine ((hv_mem.integrable (ENNReal.one_le_ofReal.mpr Fact.out)).norm.const_mul M).mono'
        (hu_rpow_m.mul hv_mem.aestronglyMeasurable.star) (hu_rpow_le.mono fun θ hθ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        norm_star]; exact mul_le_mul_of_nonneg_right hθ (norm_nonneg _)
    · have hv2_int : Integrable (fun θ ↦ ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ^ (2 : ℕ))
          PolydiscHardyCore.unitCircleMeasure := by
        simpa using hf2.integrable_norm_rpow (by norm_num) ENNReal.ofNat_ne_top
      refine (hv2_int.const_mul M).mono'
        (hu_rpow_m.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hv_mem.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).aestronglyMeasurable))
        (hu_rpow_le.mono fun θ hθ ↦ ?_)
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hθ (sq_nonneg _)

/-- For $1 < p < \infty$, if `boundaryLp p f` is a.e. bounded on $\mathbb{T}$ and
$\|Q f\|_\infty \le r < 1$, then all four boundary integrands in Theorem `\label{formulasforw}`
are integrable (`OPAs_ACT_I_FINAL.tex:623`). -/
theorem integrable_opaOneInt_of_ae_norm_le_of_norm_lt_one (hp : 1 < p) (f : DiskHardySpace p)
    (Q : ℂ[X]) {M : ℝ}
    (hf_bd : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ M)
    {r : ℝ} (hr1 : r < 1)
    (hQf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖polyMulHardy p f Q z‖ ≤ r) :
    IntegrableOpaOneInt p f Q :=
  integrable_opaOneInt_of_memLp_two_of_norm_lt_one hp f Q
    (MemLp.of_bound (Lp.aestronglyMeasurable _) M hf_bd) hr1 hQf_le

/-- For $1 < p < \infty$, if $Q(z) = a(z - w)$ with $a \neq 0$, $|w| \neq 1$, and
$\|Q f\|_\infty \le r < 1$, then `boundaryLp p f` is a.e. bounded on $\mathbb{T}$ and all
four boundary integrands in Theorem `\label{formulasforw}` are integrable
(`OPAs_ACT_I_FINAL.tex:623`). -/
theorem integrable_opaOneInt_of_linear_norm_lt_one (hp : 1 < p) (f : DiskHardySpace p)
    {a w : ℂ} (ha : a ≠ 0) (hw : ‖w‖ ≠ 1) {r : ℝ} (hr1 : r < 1)
    (hQf_le : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖polyMulHardy p f (C a * (X - C w)) z‖ ≤ r) :
    IntegrableOpaOneInt p f (C a * (X - C w)) := by
  set Q : ℂ[X] := C a * (X - C w)
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hden_pos : 0 < ‖a‖ * |1 - ‖w‖| := mul_pos ha_pos (abs_pos.mpr (sub_ne_zero.mpr hw.symm))
  have hg_ae := ae_norm_boundaryLp_le_of_forall_apply_le hp (polyMulHardy p f Q) hQf_le
  have hf_bd : ∀ᵐ θ ∂PolydiscHardyCore.unitCircleMeasure,
      ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ r / (‖a‖ * |1 - ‖w‖|) := by
    filter_upwards [hg_ae, boundaryLp_polyMulHardy_ae_eq f Q] with θ hθ hmul
    rw [hmul, norm_mul] at hθ
    have hQ_ge : ‖a‖ * |1 - ‖w‖| ≤ ‖Q.eval (circleChar θ)‖ := by
      simp only [Q, eval_mul, eval_C, eval_sub, eval_X, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ ha_pos.le
      simpa [norm_circleChar] using abs_norm_sub_norm_le (circleChar θ) w
    have hmul_le : (‖a‖ * |1 - ‖w‖|) *
        ‖(boundaryLp p f : AddCircle (1 : ℝ) → ℂ) θ‖ ≤ r :=
      (mul_le_mul_of_nonneg_right hQ_ge (norm_nonneg _)).trans hθ
    exact (le_div_iff₀' hden_pos).mpr hmul_le
  exact integrable_opaOneInt_of_ae_norm_le_of_norm_lt_one hp f Q hf_bd hr1 hQf_le

/-- **Theorem (`\label{formulasforw}`, $2 \times 2$ orthogonality linear system,
`OPAs_ACT_I_FINAL.tex:635-648`)**: `-a * w * C + a * star D = A` and `-a * w * D + a * C = B`. -/
theorem opaOneInt_system (hp : 1 < p) (f : DiskHardySpace p) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f)) :
    -a * w * opaOneIntC p f (opa p 1 f) + a * star (opaOneIntD p f (opa p 1 f)) =
      opaOneIntA p f (opa p 1 f) ∧
    -a * w * opaOneIntD p f (opa p 1 f) + a * opaOneIntC p f (opa p 1 f) =
      opaOneIntB p f (opa p 1 f) := by
  let u : AddCircle (1 : ℝ) → ℂ :=
    (boundaryLp p (polyMulHardy p f (opa p 1 f) - DiskHardySpace.monomial p 0) :
      AddCircle (1 : ℝ) → ℂ)
  let v : AddCircle (1 : ℝ) → ℂ := (boundaryLp p f : AddCircle (1 : ℝ) → ℂ)
  have hortho0 : ∫ θ, signedRpow (u θ) (p - 1) * v θ ∂PolydiscHardyCore.unitCircleMeasure = 0 :=
    (isBirkhoffOrthogonal_iff_integral_boundaryLp hp _ _).mp
      (by simpa [polyMulHardy_one_right] using
        opa_sub_one_isBirkhoffOrthogonal hp 1 f (R := 1) (by simp))
  have hortho1 : ∫ θ, signedRpow (u θ) (p - 1) * (circleChar θ * v θ)
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    refine (integral_congr_ae ?_).trans ((isBirkhoffOrthogonal_iff_integral_boundaryLp hp _ _).mp
      (opa_sub_one_isBirkhoffOrthogonal hp 1 f (R := X) (by simp)))
    filter_upwards [boundaryLp_polyMulHardy_ae_eq f X] with θ hθ; rw [hθ, eval_X]
  have hu_ae : u =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ a * (circleChar θ - w) * v θ - 1 := by
    filter_upwards [Lp.coeFn_sub (boundaryLp p (polyMulHardy p f (opa p 1 f)))
        (boundaryLp p (DiskHardySpace.monomial p 0)),
      boundaryLp_polyMulHardy_ae_eq f (opa p 1 f), boundaryLp_monomial_zero_ae_eq (p := p)]
      with θ hsub hQθ h1θ
    dsimp only [u, v]; rw [map_sub, hsub, Pi.sub_apply, hQθ, h1θ]; simp [hQ]
  have hstar_C : star (opaOneIntC p f (opa p 1 f)) = opaOneIntC p f (opa p 1 f) :=
    Complex.conj_eq_iff_im.mpr (opaOneIntC_im_eq_zero f (opa p 1 f))
  have hsr_eq : ∀ α : ℂ, signedRpow α (p - 1) = ((‖α‖ ^ (p - 2) : ℝ) : ℂ) * star α := fun α ↦ by
    rw [signedRpow_def, sub_sub]; norm_num
  have hconj_int : ∀ {φ : AddCircle (1 : ℝ) → ℂ},
      Integrable φ PolydiscHardyCore.unitCircleMeasure →
      Integrable (fun θ ↦ star (φ θ)) PolydiscHardyCore.unitCircleMeasure := fun hφ ↦
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hφ
  have hA_i : Integrable (fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (v θ))
      PolydiscHardyCore.unitCircleMeasure := hint.1
  have hB_i : Integrable (fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ * v θ))
      PolydiscHardyCore.unitCircleMeasure := hint.2.1
  have hC_i : Integrable (fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)))
      PolydiscHardyCore.unitCircleMeasure := hint.2.2.1
  have hD_i : Integrable (fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
      (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) PolydiscHardyCore.unitCircleMeasure := hint.2.2.2
  constructor
  · have h_id_ae : (fun θ : AddCircle (1 : ℝ) ↦ signedRpow (u θ) (p - 1) * v θ) =ᵐ[
        PolydiscHardyCore.unitCircleMeasure]
        fun θ ↦ star a * (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
            (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) -
          (star a * star w) * (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) -
          star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (v θ)) := by
      filter_upwards [hu_ae] with θ huθ
      rw [hsr_eq]
      have hv2 : starRingEnd ℂ (v θ) * v θ = (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      have hsu : starRingEnd ℂ (u θ) =
          starRingEnd ℂ a * (starRingEnd ℂ (circleChar θ) - starRingEnd ℂ w) *
            starRingEnd ℂ (v θ) - 1 := by rw [huθ]; simp [map_sub, map_mul]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [hsu]
      linear_combination ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) *
        (starRingEnd ℂ a * (starRingEnd ℂ (circleChar θ) - starRingEnd ℂ w)) * hv2
    have h_int := (integral_congr_ae h_id_ae).symm.trans hortho0
    rw [integral_sub _ (hconj_int hA_i), integral_sub _ _, integral_const_mul,
      integral_const_mul] at h_int
    · have hst : ∫ θ, star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (v θ))
          ∂PolydiscHardyCore.unitCircleMeasure = star (opaOneIntA p f (opa p 1 f)) := by
        simpa [Complex.star_def, opaOneIntA, u, v] using
          (integral_conj (f := fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (v θ))
            (μ := PolydiscHardyCore.unitCircleMeasure))
      have hC_int : ∫ θ, ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
          ∂PolydiscHardyCore.unitCircleMeasure = opaOneIntC p f (opa p 1 f) := rfl
      have hD_int : ∫ θ, ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
          (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
          ∂PolydiscHardyCore.unitCircleMeasure = opaOneIntD p f (opa p 1 f) := rfl
      rw [hst, hC_int, hD_int] at h_int
      have hconj := congrArg star h_int
      simp only [star_zero, star_sub, star_mul, star_star, hstar_C] at hconj
      linear_combination hconj
    · exact hD_i.const_mul (star a)
    · exact hC_i.const_mul (star a * star w)
    · exact (hD_i.const_mul (star a)).sub (hC_i.const_mul (star a * star w))
  · have h_id_ae : (fun θ : AddCircle (1 : ℝ) ↦
        signedRpow (u θ) (p - 1) * (circleChar θ * v θ)) =ᵐ[
        PolydiscHardyCore.unitCircleMeasure]
        fun θ ↦ star a * (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) -
          (star a * star w) * star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
            (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) -
          star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ * v θ)) := by
      filter_upwards [hu_ae] with θ huθ
      rw [hsr_eq]
      have hv2 : starRingEnd ℂ (v θ) * v θ = (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) := by
        rw [Complex.conj_mul', ← Complex.ofReal_pow]
      have hc2 : starRingEnd ℂ (circleChar θ) * circleChar θ = 1 := by
        rw [← Complex.star_def, ← circleChar_inv, inv_mul_cancel₀ (circleChar_ne_zero θ)]
      have hsu : starRingEnd ℂ (u θ) =
          starRingEnd ℂ a * (starRingEnd ℂ (circleChar θ) - starRingEnd ℂ w) *
            starRingEnd ℂ (v θ) - 1 := by rw [huθ]; simp [map_sub, map_mul]
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
      rw [hsu]
      linear_combination
        ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ a *
          (starRingEnd ℂ (circleChar θ) - starRingEnd ℂ w) * circleChar θ * hv2 +
        ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * starRingEnd ℂ a * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ)) * hc2
    have h_int := (integral_congr_ae h_id_ae).symm.trans hortho1
    rw [integral_sub _ (hconj_int hB_i), integral_sub _ _, integral_const_mul,
      integral_const_mul] at h_int
    · have hstD : ∫ θ, star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
          (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) ∂PolydiscHardyCore.unitCircleMeasure =
          star (opaOneIntD p f (opa p 1 f)) := by
        simpa [Complex.star_def, opaOneIntD, u, v] using
          (integral_conj (f := fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ) *
            (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))) (μ := PolydiscHardyCore.unitCircleMeasure))
      have hstB : ∫ θ, star (((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ * v θ))
          ∂PolydiscHardyCore.unitCircleMeasure = star (opaOneIntB p f (opa p 1 f)) := by
        simpa [Complex.star_def, opaOneIntB, u, v] using
          (integral_conj (f := fun θ ↦ ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * star (circleChar θ * v θ))
            (μ := PolydiscHardyCore.unitCircleMeasure))
      have hC_int : ∫ θ, ((‖u θ‖ ^ (p - 2) : ℝ) : ℂ) * (((‖v θ‖ ^ (2 : ℕ) : ℝ) : ℂ))
          ∂PolydiscHardyCore.unitCircleMeasure = opaOneIntC p f (opa p 1 f) := rfl
      rw [hstD, hstB, hC_int] at h_int
      have hconj := congrArg star h_int
      simp only [star_zero, star_sub, star_mul, star_star, hstar_C] at hconj
      linear_combination hconj
    · exact hC_i.const_mul (star a)
    · exact (hconj_int hD_i).const_mul (star a * star w)
    · exact (hC_i.const_mul (star a)).sub ((hconj_int hD_i).const_mul (star a * star w))

/-- **Theorem (`\label{formulasforw}`, equation (1) `\label{dubform}`,
`OPAs_ACT_I_FINAL.tex:615`)**: `w = (B * star D - A * C) / (B * C - A * D)`. -/
theorem opa_one_root_eq_one (hp : 1 < p) (f : DiskHardySpace p) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f))
    (hden : opaOneIntB p f (opa p 1 f) * opaOneIntC p f (opa p 1 f) -
      opaOneIntA p f (opa p 1 f) * opaOneIntD p f (opa p 1 f) ≠ 0) :
    let Q := opa p 1 f
    w = (opaOneIntB p f Q * star (opaOneIntD p f Q) - opaOneIntA p f Q * opaOneIntC p f Q) /
      (opaOneIntB p f Q * opaOneIntC p f Q - opaOneIntA p f Q * opaOneIntD p f Q) := by
  obtain ⟨h1, h2⟩ := opaOneInt_system hp f hQ hint
  dsimp only; symm; rw [div_eq_iff hden]
  set A := opaOneIntA p f (opa p 1 f); set B := opaOneIntB p f (opa p 1 f)
  set C := opaOneIntC p f (opa p 1 f); set D := opaOneIntD p f (opa p 1 f)
  rw [← h1, ← h2]; ring

/-- **Theorem (`\label{formulasforw}`, equation (2) `\label{dubform2}`,
`OPAs_ACT_I_FINAL.tex:616`)**: `w = (a * star D - A) / (a * C)`. -/
theorem opa_one_root_eq_two (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f))
    (hC : opaOneIntC p f (opa p 1 f) ≠ 0) :
    let Q := opa p 1 f
    w = (a * star (opaOneIntD p f Q) - opaOneIntA p f Q) / (a * opaOneIntC p f Q) := by
  obtain ⟨h1, -⟩ := opaOneInt_system hp f hQ hint
  dsimp only; symm; rw [div_eq_iff (mul_ne_zero (leading_ne_zero_of_opa_one_eq hp hf0 hQ) hC)]
  linear_combination h1

/-- **Theorem (`\label{formulasforw}`, equation (3) `\label{dubform3}`,
`OPAs_ACT_I_FINAL.tex:617`)**: `w = (a * C - B) / (a * D)`. -/
theorem opa_one_root_eq_three (hp : 1 < p) {f : DiskHardySpace p} (hf0 : f 0 ≠ 0) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f))
    (hD : opaOneIntD p f (opa p 1 f) ≠ 0) :
    let Q := opa p 1 f
    w = (a * opaOneIntC p f Q - opaOneIntB p f Q) / (a * opaOneIntD p f Q) := by
  obtain ⟨-, h2⟩ := opaOneInt_system hp f hQ hint
  dsimp only; symm; rw [div_eq_iff (mul_ne_zero (leading_ne_zero_of_opa_one_eq hp hf0 hQ) hD)]
  linear_combination h2

/-- **Repaired Theorem (`\label{formulasforw}`, equation (4), `OPAs_ACT_I_FINAL.tex:618`)**:
eliminating $a w$ between the two orthogonality equations yields
`a = (B - w * A) / (C - w * D - w * star D + w ^ 2 * C)`. -/
theorem opa_one_leading_eq_four_repaired (hp : 1 < p) (f : DiskHardySpace p) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f))
    (hden : opaOneIntC p f (opa p 1 f) - w * opaOneIntD p f (opa p 1 f) -
      w * star (opaOneIntD p f (opa p 1 f)) + w ^ 2 * opaOneIntC p f (opa p 1 f) ≠ 0) :
    let Q := opa p 1 f
    a = (opaOneIntB p f Q - w * opaOneIntA p f Q) /
      (opaOneIntC p f Q - w * opaOneIntD p f Q - w * star (opaOneIntD p f (opa p 1 f)) +
        w ^ 2 * opaOneIntC p f (opa p 1 f)) := by
  obtain ⟨h1, h2⟩ := opaOneInt_system hp f hQ hint
  dsimp only; symm; rw [div_eq_iff hden]
  linear_combination -h2 + w * h1

/-- **Theorem (`\label{formulasforw}`, equation (5), `OPAs_ACT_I_FINAL.tex:619`)**:
`a = (A * D - B * C) / (|D|^2 - C^2)`. -/
theorem opa_one_leading_eq_five (hp : 1 < p) (f : DiskHardySpace p) {a w : ℂ}
    (hQ : opa p 1 f = C a * (X - C w))
    (hint : IntegrableOpaOneInt p f (opa p 1 f))
    (hden : ((‖opaOneIntD p f (opa p 1 f)‖ ^ 2 : ℝ) : ℂ) -
      opaOneIntC p f (opa p 1 f) ^ 2 ≠ 0) :
    let Q := opa p 1 f
    a = (opaOneIntA p f Q * opaOneIntD p f Q - opaOneIntB p f Q * opaOneIntC p f Q) /
      (((‖opaOneIntD p f Q‖ ^ 2 : ℝ) : ℂ) - opaOneIntC p f Q ^ 2) := by
  obtain ⟨h1, h2⟩ := opaOneInt_system hp f hQ hint
  dsimp only
  have hDsq : ((‖opaOneIntD p f (opa p 1 f)‖ ^ 2 : ℝ) : ℂ) =
      opaOneIntD p f (opa p 1 f) * star (opaOneIntD p f (opa p 1 f)) := by
    rw [Complex.star_def, mul_comm, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [hDsq] at hden ⊢; symm; rw [div_eq_iff hden]
  linear_combination -opaOneIntD p f (opa p 1 f) * h1 + opaOneIntC p f (opa p 1 f) * h2

private lemma integral_poly_mul_star_circleChar_pow (P : ℂ[X]) (k : ℕ) :
    ∫ θ, P.eval (circleChar θ) * star (circleChar θ) ^ k ∂PolydiscHardyCore.unitCircleMeasure =
      P.coeff k := by
  have hortho_mon : ∀ j : ℕ,
      ∫ θ, circleChar θ ^ j * star (circleChar θ) ^ k ∂PolydiscHardyCore.unitCircleMeasure =
        if j = k then 1 else 0 := fun j ↦ by
    have hfc := integral_boundaryLp_mul_star_fourier 2 k (DiskHardySpace.monomial 2 j)
    rw [taylorCoeffCLM_monomial] at hfc
    have hmon_eq : polyToHardy 2 (X ^ j) = DiskHardySpace.monomial 2 j := by
      ext z hz; simp [polyToHardy_apply_of_mem, monomial_apply_of_mem, hz]
    have hae := boundaryLp_polyToHardy_ae_eq (p := 2) (X ^ j)
    rw [hmon_eq] at hae
    have hint : ∫ θ, (boundaryLp 2 (DiskHardySpace.monomial 2 j) : AddCircle (1 : ℝ) → ℂ) θ *
        star ((fourier (T := 1) (k : ℤ) θ : ℂ)) ∂PolydiscHardyCore.unitCircleMeasure =
        ∫ θ, circleChar θ ^ j * star (circleChar θ) ^ k ∂PolydiscHardyCore.unitCircleMeasure := by
      refine integral_congr_ae (hae.mono fun θ hθ ↦ ?_)
      change (boundaryLp 2 (DiskHardySpace.monomial 2 j) : AddCircle (1 : ℝ) → ℂ) θ *
          star ((fourier (T := 1) (k : ℤ) θ : ℂ)) = circleChar θ ^ j * star (circleChar θ) ^ k
      rw [hθ]; dsimp only; rw [eval_pow, eval_X, ← circleChar_pow, star_pow]
    rw [← hint, hfc]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  have heq : (fun θ : AddCircle (1 : ℝ) ↦ P.eval (circleChar θ) * star (circleChar θ) ^ k) =
      fun θ ↦ ∑ j ∈ Finset.range (P.natDegree + 1),
        P.coeff j * (circleChar θ ^ j * star (circleChar θ) ^ k) := by
    funext θ; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq, integral_finsetSum (Finset.range (P.natDegree + 1))
    (f := fun j θ ↦ P.coeff j * (circleChar θ ^ j * star (circleChar θ) ^ k))
    fun j _ ↦ ((continuous_circleChar.pow j).mul
      (continuous_circleChar.star.pow k)).const_mul _ |>.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)]
  simp only [integral_const_mul, hortho_mon, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hk
  · rfl
  · exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (by have hnk : ¬ k < P.natDegree + 1 := Finset.mem_range.not.mp hk; omega)).symm

private lemma coeff_sq_eq_sum_range_f (P : ℂ[X]) (n : ℕ) :
    (P ^ 2).coeff n = ∑ i ∈ Finset.range (n + 1), P.coeff i * P.coeff (n - i) := by
  rw [sq, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

local instance instFactOneLeFour_f : Fact (1 ≤ (4 : ℝ)) := ⟨by norm_num⟩

/-- **Counterexample (`OPAs_ACT_I_FINAL.tex:618`)**: the denominator
`2 * C - w * star D - star w * D` in equation (4) of Theorem `\label{formulasforw}` fails at
$p = 4$ for the normalized polynomial $f(z) = (2 + z) / \|2 + z\|_4$, which genuinely has a
degree-one linear OPA `opa 4 1 f = C a * (X - C w)` with `a ≠ 0`. -/
theorem not_formulasforw_four_tex :
    let f₀ : DiskHardySpace 4 := polyToHardy 4 (C 2 + X)
    let f : DiskHardySpace 4 := (‖f₀‖⁻¹ : ℂ) • f₀
    ‖f‖ = 1 ∧ f 0 ≠ 0 ∧
      (∃ a w : ℂ, a ≠ 0 ∧ opa 4 1 f = C a * (X - C w)) ∧
      ∀ a w : ℂ, opa 4 1 f = C a * (X - C w) →
        let Q := opa 4 1 f
        a ≠ (opaOneIntB 4 f Q - w * opaOneIntA 4 f Q) /
          (2 * opaOneIntC 4 f Q - w * star (opaOneIntD 4 f Q) -
            star w * opaOneIntD 4 f Q) := by
  intro f₀ f
  have hf₀4 : ‖f₀‖ ^ (4 : ℝ) = 33 := by
    dsimp [f₀]
    have hdeg0 : (C (2 : ℂ) + X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
    rw [norm_polyToHardy_four_rpow_four_of_natDegree_le _ hdeg0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_sq_eq_sum_range_f, coeff_add,
      coeff_C, coeff_X, Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hf₀_ne : f₀ ≠ 0 := fun h ↦ by
    have : ‖f₀‖ ^ (4 : ℝ) = 0 := by rw [h, norm_zero]; norm_num
    linarith
  have hf₀_pos : 0 < ‖f₀‖ := norm_pos_iff.mpr hf₀_ne
  have hfnorm : ‖f‖ = 1 := by
    dsimp [f]; rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hf₀_pos.le,
      inv_mul_cancel₀ hf₀_pos.ne']
  have hf0_val : f 0 ≠ 0 := by
    dsimp [f, f₀]; rw [DiskHardySpace.smul_apply,
      polyToHardy_apply_of_mem _ (mem_ball_self zero_lt_one), eval_add, eval_C, eval_X, add_zero]
    exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hf₀_pos.ne')) (by norm_num)
  have hp4 : (1 : ℝ) < 4 := by norm_num
  have hf_conj : conjInvolution 4 f = f := by
    ext z hz; rw [conjInvolution_apply]; dsimp [f, f₀]
    rw [DiskHardySpace.smul_apply, DiskHardySpace.smul_apply,
      polyToHardy_apply_of_mem _ (by simpa using hz), polyToHardy_apply_of_mem _ hz,
      eval_add, eval_C, eval_X, eval_add, eval_C, eval_X, map_mul, map_inv₀, map_add,
      Complex.conj_ofReal, starRingEnd_self_apply]
    congr 2; simp [Complex.ext_iff]
  have hQ_conj : conjInvolution 4 (polyToHardy 4 (opa 4 1 f)) = polyToHardy 4 (opa 4 1 f) := by
    have h1_eq : conjInvolution 4 (polyToHardy 4 (opa 4 1 f)) =
        polyToHardy 4 (Polynomial.map (starRingEnd ℂ) (opa 4 1 f)) := by
      ext z hz; rw [conjInvolution_apply, polyToHardy_apply_of_mem _ (by simpa using hz),
        polyToHardy_apply_of_mem _ hz, Complex.star_def, ← Polynomial.eval_map_apply,
        starRingEnd_self_apply]
    have hf_ne : f ≠ 0 := fun h ↦ by rw [h, norm_zero] at hfnorm; norm_num at hfnorm
    rw [h1_eq]; congr 1; rw [eq_opa_iff hp4 1 hf_ne]
    refine ⟨(Polynomial.natDegree_map_le).trans (opa_natDegree_le hp4 1 f), fun R hR ↦ ?_⟩
    have h_iso : ∀ S : ℂ[X],
        ‖DiskHardySpace.monomial 4 0 - polyMulHardy 4 f (Polynomial.map (starRingEnd ℂ) S)‖ =
        ‖DiskHardySpace.monomial 4 0 - polyMulHardy 4 f S‖ := fun S ↦ by
      rw [← (conjInvolution 4).norm_map]; congr 1; ext z hz
      have hfz : star (f (star z)) = f z := by
        have := congrArg (fun g : DiskHardySpace 4 ↦ g z) hf_conj
        rwa [conjInvolution_apply] at this
      rw [conjInvolution_apply, DiskHardySpace.sub_apply, DiskHardySpace.sub_apply,
        monomial_apply_of_mem 0 (by simpa using hz), monomial_apply_of_mem 0 hz, pow_zero,
        pow_zero, polyMulHardy_apply_of_mem _ _ (by simpa using hz),
        polyMulHardy_apply_of_mem _ _ hz, star_sub, star_one, star_mul, hfz,
        Complex.star_def, Polynomial.eval_map_apply, starRingEnd_self_apply, mul_comm (f z)]
    rw [h_iso, ← h_iso R]
    exact norm_one_sub_opa_le hp4 1 f ((Polynomial.natDegree_map_le).trans hR)
  let c : ℝ := ‖f₀‖⁻¹
  have hv_ae : (boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ (c : ℂ) * (2 + circleChar θ) := by
    have heq_f : polyToHardy 4 (C (c : ℂ) * (C 2 + X)) = f := by
      ext z hz; dsimp [f, f₀, c]
      rw [polyToHardy_apply_of_mem _ hz, DiskHardySpace.smul_apply, polyToHardy_apply_of_mem _ hz]
      simp
    have h := boundaryLp_polyToHardy_ae_eq (p := 4) (C (c : ℂ) * (C 2 + X))
    rw [heq_f] at h; exact h.mono fun θ hθ ↦ by simpa using hθ
  have hortho1 : ∫ θ, signedRpow ((boundaryLp 4 (polyMulHardy 4 f (opa 4 1 f) -
      DiskHardySpace.monomial 4 0) : AddCircle (1 : ℝ) → ℂ) θ) (4 - 1) *
      (circleChar θ * (boundaryLp 4 f : AddCircle (1 : ℝ) → ℂ) θ)
      ∂PolydiscHardyCore.unitCircleMeasure = 0 := by
    refine (integral_congr_ae ?_).trans ((isBirkhoffOrthogonal_iff_integral_boundaryLp hp4 _ _).mp
      (opa_sub_one_isBirkhoffOrthogonal hp4 1 f (R := X) (by simp)))
    filter_upwards [boundaryLp_polyMulHardy_ae_eq f X] with θ hθ; rw [hθ, eval_X]
  have hex_lin : ∃ a w : ℂ, a ≠ 0 ∧ opa 4 1 f = C a * (X - C w) := by
    set Q := opa 4 1 f
    have hdegQ : Q.natDegree ≤ 1 := opa_natDegree_le hp4 1 f
    by_cases h1 : Q.coeff 1 = 0
    · exfalso
      have hQ_const : Q = C (Q.coeff 0) := by
        ext n
        rcases n with _ | _ | n
        · simp
        · simp [h1]
        · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n + 2)]
      have hb_ne : Q.coeff 0 ≠ 0 := fun hb0 ↦ by
        have hQ0 : opa 4 1 f = 0 := by rw [show opa 4 1 f = Q from rfl, hQ_const, hb0, map_zero]
        exact hf0_val ((opa_eq_zero_iff_eval_zero hp4 1 f).mp hQ0)
      have hb_real : star (Q.coeff 0) = Q.coeff 0 := by
        have hev0 := congrArg (fun g : DiskHardySpace 4 ↦ g 0) hQ_conj
        have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
        rw [conjInvolution_apply, polyToHardy_apply_of_mem _ (by simp),
          polyToHardy_apply_of_mem _ hb0] at hev0
        rw [star_zero, hQ_const, eval_C] at hev0; exact hev0
      obtain ⟨b₀, hb₀_eq⟩ := Complex.conj_eq_iff_real.mp hb_real
      let t : ℝ := b₀ * c
      have ht_ne : t ≠ 0 := mul_ne_zero (fun h ↦ hb_ne (by rw [hb₀_eq, h, Complex.ofReal_zero]))
        (inv_ne_zero hf₀_pos.ne')
      have hu_ae : (boundaryLp 4 (polyMulHardy 4 f (opa 4 1 f) - DiskHardySpace.monomial 4 0) :
          AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
          fun θ ↦ (t : ℂ) * (2 + circleChar θ) - 1 := by
        filter_upwards [Lp.coeFn_sub (boundaryLp 4 (polyMulHardy 4 f (opa 4 1 f)))
            (boundaryLp 4 (DiskHardySpace.monomial 4 0)),
          boundaryLp_polyMulHardy_ae_eq f (opa 4 1 f), hv_ae,
          boundaryLp_monomial_zero_ae_eq (p := 4)] with θ hsub hQθ hvθ h1θ
        rw [map_sub, hsub, Pi.sub_apply, hQθ, hvθ, h1θ,
          show opa 4 1 f = C (Q.coeff 0) from hQ_const, hb₀_eq]
        simp only [eval_C, t, Complex.ofReal_mul]; ring
      let R₀ : ℂ[X] := (C (t : ℂ) * (C 2 + X) - 1) * (C (t : ℂ) * (C 2 * X + 1) - X) ^ 2 *
        (C 2 + X)
      have hint_c : (c : ℂ) * (R₀ * X).coeff 2 = 0 := by
        rw [← integral_poly_mul_star_circleChar_pow (R₀ * X) 2, ← integral_const_mul]
        refine (integral_congr_ae ?_).trans hortho1
        filter_upwards [hu_ae, hv_ae] with θ huθ hvθ
        rw [huθ, hvθ, signedRpow_def, show (4 : ℝ) - 1 - 1 = (2 : ℕ) by norm_num,
          Real.rpow_natCast, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
        have hc2 : circleChar θ * starRingEnd ℂ (circleChar θ) = 1 := by
          rw [← Complex.star_def, ← circleChar_inv, mul_inv_cancel₀ (circleChar_ne_zero θ)]
        simp only [R₀, eval_mul, eval_pow, eval_add, eval_sub, eval_one, eval_C, eval_X,
          Complex.star_def, map_sub, map_mul, map_add, map_one, Complex.conj_ofReal,
          Complex.conj_ofNat]
        have hfac : ((t : ℂ) * (2 * circleChar θ + 1) - circleChar θ) *
            starRingEnd ℂ (circleChar θ) = (t : ℂ) * (2 + starRingEnd ℂ (circleChar θ)) - 1 := by
          linear_combination (2 * (t : ℂ) - 1) * hc2
        rw [← hfac]; ring
      have hc1 : R₀.coeff 1 = 0 := by
        rw [← Polynomial.coeff_mul_X R₀ 1]
        exact (mul_eq_zero.mp hint_c).resolve_left
          (Complex.ofReal_ne_zero.mpr (inv_ne_zero hf₀_pos.ne'))
      let T : ℂ := (t : ℂ)
      let R₀' : ℂ[X] := C (4 * T ^ 3 - 2 * T ^ 2) + C (20 * T ^ 3 - 17 * T ^ 2 + 4 * T) * X +
        C (33 * T ^ 3 - 36 * T ^ 2 + 14 * T - 2) * X ^ 2 +
        C (20 * T ^ 3 - 22 * T ^ 2 + 8 * T - 1) * X ^ 3 +
        C (4 * T ^ 3 - 4 * T ^ 2 + T) * X ^ 4
      have hR₀ : R₀ = R₀' := by
        dsimp only [R₀, R₀', T]
        simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, C_1]; ring
      rw [hR₀] at hc1
      simp only [R₀', coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
      norm_num [T] at hc1
      have hc1' : 20 * t ^ 3 - 17 * t ^ 2 + 4 * t = 0 := by exact_mod_cast hc1
      rcases mul_eq_zero.mp (show t * (20 * t ^ 2 - 17 * t + 4) = 0 by linarith) with h | h
      · exact ht_ne h
      · linarith [sq_nonneg (40 * t - 17)]
    · refine ⟨Q.coeff 1, -(Q.coeff 0 / Q.coeff 1), h1, ?_⟩
      ext n
      rcases n with _ | _ | n
      · simp [mul_div_cancel₀ _ h1]
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < n + 2),
          Polynomial.coeff_X]
  refine ⟨hfnorm, hf0_val, hex_lin, fun a w hQ heq ↦ ?_⟩
  have ha : a ≠ 0 := leading_ne_zero_of_opa_one_eq hp4 hf0_val hQ
  have hint := integrable_opaOneInt_of_two_le (by norm_num : (2 : ℝ) ≤ 4) f (opa 4 1 f)
  obtain ⟨h1, h2⟩ := opaOneInt_system hp4 f hQ hint
  have hden_ne : 2 * opaOneIntC 4 f (opa 4 1 f) - w * star (opaOneIntD 4 f (opa 4 1 f)) -
      star w * opaOneIntD 4 f (opa 4 1 f) ≠ 0 := fun h0 ↦ by rw [h0, div_zero] at heq; exact ha heq
  rw [eq_div_iff hden_ne] at heq
  have hcancel : (w ^ 2 - 1) * opaOneIntC 4 f (opa 4 1 f) =
      (w - star w) * opaOneIntD 4 f (opa 4 1 f) := by
    have hsub := mul_left_cancel₀ ha (show a * (opaOneIntC 4 f (opa 4 1 f) -
      w * opaOneIntD 4 f (opa 4 1 f) - w * star (opaOneIntD 4 f (opa 4 1 f)) +
      w ^ 2 * opaOneIntC 4 f (opa 4 1 f)) = a * (2 * opaOneIntC 4 f (opa 4 1 f) -
      w * star (opaOneIntD 4 f (opa 4 1 f)) - star w * opaOneIntD 4 f (opa 4 1 f)) by
      linear_combination h2 - w * h1 - heq)
    linear_combination hsub
  have hreal_aw : star a = a ∧ star w = w := by
    have hev0 := congrArg (fun g : DiskHardySpace 4 ↦ g 0) hQ_conj
    have hev1 := congrArg (fun g : DiskHardySpace 4 ↦ g (1 / 2 : ℂ)) hQ_conj
    have hb0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    have hb1 : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    rw [conjInvolution_apply, polyToHardy_apply_of_mem _ (by simp),
      polyToHardy_apply_of_mem _ hb0] at hev0
    rw [conjInvolution_apply, polyToHardy_apply_of_mem _ (by simpa using hb1),
      polyToHardy_apply_of_mem _ hb1] at hev1
    simp only [hQ, star_zero, eval_mul, eval_C, eval_sub, eval_X, zero_sub, mul_neg,
      star_neg, star_mul, star_sub, star_star] at hev0 hev1
    have ha_real : star a = a := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (star a - a) * (1 / 2 : ℂ) = 0 by linear_combination hev1 - hev0)).resolve_right
      (by norm_num))
    rw [ha_real] at hev0
    exact ⟨ha_real, mul_left_cancel₀ ha (by linear_combination -hev0)⟩
  have hC_ne : opaOneIntC 4 f (opa 4 1 f) ≠ 0 := fun hC0 ↦ by
    have hD0 : opaOneIntD 4 f (opa 4 1 f) = 0 := norm_le_zero_iff.mp
      ((norm_opaOneIntD_le_re_opaOneIntC f _ hint).trans (by rw [hC0, Complex.zero_re]))
    exact hden_ne (by rw [hC0, hD0]; simp)
  have hw_sq : w ^ 2 = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    rw [hreal_aw.2, sub_self, zero_mul] at hcancel; exact hcancel)).resolve_right hC_ne)
  obtain ⟨a₀, ha₀_eq⟩ := Complex.conj_eq_iff_real.mp hreal_aw.1
  subst ha₀_eq
  let t : ℝ := a₀ * c
  have ht_ne : t ≠ 0 := mul_ne_zero (fun h ↦ ha (by simp [h])) (inv_ne_zero hf₀_pos.ne')
  have hu_ae : (boundaryLp 4 (polyMulHardy 4 f (opa 4 1 f) - DiskHardySpace.monomial 4 0) :
      AddCircle (1 : ℝ) → ℂ) =ᵐ[PolydiscHardyCore.unitCircleMeasure]
      fun θ ↦ (t : ℂ) * (circleChar θ - w) * (2 + circleChar θ) - 1 := by
    filter_upwards [Lp.coeFn_sub (boundaryLp 4 (polyMulHardy 4 f (opa 4 1 f)))
        (boundaryLp 4 (DiskHardySpace.monomial 4 0)),
      boundaryLp_polyMulHardy_ae_eq f (opa 4 1 f), hv_ae, boundaryLp_monomial_zero_ae_eq (p := 4)]
      with θ hsub hQθ hvθ h1θ
    rw [map_sub, hsub, Pi.sub_apply, hQθ, hvθ, h1θ]
    simp only [hQ, t, eval_mul, eval_C, eval_sub, eval_X, Complex.ofReal_mul]; ring
  have h_coeff3 : ∀ s : ℂ, star s = s → w = s →
      ((C (t : ℂ) * (X - C s) * (C 2 + X) - 1) *
        (C (t : ℂ) * (1 - C s * X) * (C 2 * X + 1) - X ^ 2) ^ 2 * (C 2 + X)).coeff 3 = 0 := by
    intro s hs_real hws
    let R : ℂ[X] := (C (t : ℂ) * (X - C s) * (C 2 + X) - 1) *
      (C (t : ℂ) * (1 - C s * X) * (C 2 * X + 1) - X ^ 2) ^ 2 * (C 2 + X)
    let P : ℂ[X] := R * X
    rw [← Polynomial.coeff_mul_X R 3]
    have hint_c : (c : ℂ) * P.coeff 4 = 0 := by
      rw [← integral_poly_mul_star_circleChar_pow P 4, ← integral_const_mul]
      refine (integral_congr_ae ?_).trans hortho1
      filter_upwards [hu_ae, hv_ae] with θ huθ hvθ
      rw [huθ, hvθ, hws, signedRpow_def, show (4 : ℝ) - 1 - 1 = (2 : ℕ) by norm_num,
        Real.rpow_natCast, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]
      have hc2 : circleChar θ * starRingEnd ℂ (circleChar θ) = 1 := by
        rw [← Complex.star_def, ← circleChar_inv, mul_inv_cancel₀ (circleChar_ne_zero θ)]
      have hsr : starRingEnd ℂ s = s := hs_real
      simp only [P, R, eval_mul, eval_pow, eval_add, eval_sub, eval_one, eval_C, eval_X,
        Complex.star_def, map_sub, map_mul, map_add, map_one, Complex.conj_ofReal,
        Complex.conj_ofNat, hsr]
      have hcz : (t : ℂ) * (1 - s * circleChar θ) * (2 * circleChar θ + 1) *
          starRingEnd ℂ (circleChar θ) ^ 2 =
          (t : ℂ) * (starRingEnd ℂ (circleChar θ) - s * (circleChar θ *
            starRingEnd ℂ (circleChar θ))) *
            (2 * (circleChar θ * starRingEnd ℂ (circleChar θ)) +
              starRingEnd ℂ (circleChar θ)) := by
        ring
      have hfactor : ((t : ℂ) * (1 - s * circleChar θ) * (2 * circleChar θ + 1) -
          circleChar θ ^ 2) * starRingEnd ℂ (circleChar θ) ^ 2 =
          (t : ℂ) * (starRingEnd ℂ (circleChar θ) - s) *
            (2 + starRingEnd ℂ (circleChar θ)) - 1 := by
        rw [sub_mul, hcz, hc2, mul_one, mul_one, ← mul_pow, hc2, one_pow]
      rw [← hfactor]; ring
    exact (mul_eq_zero.mp hint_c).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero hf₀_pos.ne'))
  let T : ℂ := (t : ℂ)
  rcases sq_eq_one_iff.mp hw_sq with hw1 | hwm1
  · have hc3 := h_coeff3 1 (by norm_num) hw1
    let R₁ : ℂ[X] := C (-4 * T ^ 3 - 2 * T ^ 2) + C (-8 * T ^ 3 - 5 * T ^ 2) * X +
      C (15 * T ^ 3 + 12 * T ^ 2 + 4 * T) * X ^ 2 +
      C (23 * T ^ 3 + 19 * T ^ 2 + 6 * T) * X ^ 3 +
      C (-23 * T ^ 3 - 26 * T ^ 2 - 10 * T - 2) * X ^ 4 +
      C (-15 * T ^ 3 - 12 * T ^ 2 - 4 * T - 1) * X ^ 5 +
      C (8 * T ^ 3 + 10 * T ^ 2 + 3 * T) * X ^ 6 +
      C (4 * T ^ 3 + 4 * T ^ 2 + T) * X ^ 7
    have hR₁ : (C T * (X - C 1) * (C 2 + X) - 1) *
        (C T * (1 - C 1 * X) * (C 2 * X + 1) - X ^ 2) ^ 2 * (C 2 + X) = R₁ := by
      dsimp only [R₁]
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, C_1]
      ring
    rw [hR₁] at hc3
    simp only [R₁, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc3
    norm_num [T] at hc3
    have hc3' : 23 * t ^ 3 + 19 * t ^ 2 + 6 * t = 0 := by exact_mod_cast hc3
    have hquad : t * (23 * t ^ 2 + 19 * t + 6) = 0 := by linarith
    rcases mul_eq_zero.mp hquad with h | h
    · exact ht_ne h
    · linarith [sq_nonneg (46 * t + 19)]
  · have hc3 := h_coeff3 (-1) (by norm_num) hwm1
    let R₂ : ℂ[X] := C (4 * T ^ 3 - 2 * T ^ 2) + C (32 * T ^ 3 - 13 * T ^ 2) * X +
      C (105 * T ^ 3 - 40 * T ^ 2 + 4 * T) * X ^ 2 +
      C (183 * T ^ 3 - 77 * T ^ 2 + 14 * T) * X ^ 3 +
      C (183 * T ^ 3 - 94 * T ^ 2 + 18 * T - 2) * X ^ 4 +
      C (105 * T ^ 3 - 68 * T ^ 2 + 12 * T - 1) * X ^ 5 +
      C (32 * T ^ 3 - 26 * T ^ 2 + 5 * T) * X ^ 6 +
      C (4 * T ^ 3 - 4 * T ^ 2 + T) * X ^ 7
    have hR₂ : (C T * (X - C (-1)) * (C 2 + X) - 1) *
        (C T * (1 - C (-1) * X) * (C 2 * X + 1) - X ^ 2) ^ 2 * (C 2 + X) = R₂ := by
      dsimp only [R₂]
      simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, C_1]
      ring
    rw [hR₂] at hc3
    simp only [R₂, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc3
    norm_num [T] at hc3
    have hc3' : 183 * t ^ 3 - 77 * t ^ 2 + 14 * t = 0 := by exact_mod_cast hc3
    have hquad : t * (183 * t ^ 2 - 77 * t + 14) = 0 := by linarith
    rcases mul_eq_zero.mp hquad with h | h
    · exact ht_ne h
    · linarith [sq_nonneg (366 * t - 77)]

end DegreeOneFormulasSection

end Papers.arxiv_2305_16068

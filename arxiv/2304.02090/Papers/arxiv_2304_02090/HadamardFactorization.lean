module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Kuznetsova, "Uniform stability of
   recovering the Sturm-Liouville operators with frozen argument", arXiv:2304.02090,
   https://arxiv.org/abs/2304.02090v1, DOI: https://doi.org/10.1007/s00025-023-01945-z. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02090.Defs
public import Papers.arxiv_2304_02090.CharFunDefs
public import Papers.arxiv_2304_02090.CanonicalProduct
public import Papers.arxiv_2304_02090.CharacteristicRep
public import Papers.arxiv_2304_02090.OperatorMultiplicity

import PaperLib.Analysis.SpecialFunctions.ComplexSinc
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FinCases

/-!
# Hadamard Factorization of the Characteristic Function

Canonical Hadamard infinite-product representation of `charFunFromW` and `charFun` from their
zeros counted with multiplicity in Lean with standard Lean axioms for Maria Kuznetsova,
*Uniform stability of recovering the Sturm-Liouville operators with frozen argument*
(`arXiv:2304.02090v1`, `main.tex`).

## Main declarations

* **Contour radii and strip-circle estimates**:
  `Papers.arxiv_2304_02090.contourRadius`,
  `Papers.arxiv_2304_02090.norm_trigMode_contourRadius_ge`,
  `Papers.arxiv_2304_02090.exists_charFunFromW_div_unperturbed_contour_bound`.
* **Hadamard factorization and zero-potential spectrum**:
  `Papers.arxiv_2304_02090.charFunFromW_eq_canonicalSpecProd`,
  `Papers.arxiv_2304_02090.IsSpectralRootSeq.memℓp_sq_sub`,
  `Papers.arxiv_2304_02090.charFun_eq_canonicalSpecProd_of_isSpectralRootSeq`,
  `Papers.arxiv_2304_02090.charFun_eq_canonicalSpecProd_of_isSpectrumSeq`,
  `Papers.arxiv_2304_02090.isSpectralRootSeq_zero_potential`,
  `Papers.arxiv_2304_02090.isSpectrumSeq_zero_potential`.

## Source correspondence

* `main.tex` (`arXiv:2304.02090v1`):
  - Section 2, unique recovery of $\Delta(\lambda)$ from the spectrum
    $\{\lambda_n\}_{n \in \mathbb{N}}$ (`lines 149–151`): `charFunFromW_eq_canonicalSpecProd`,
    `charFun_eq_canonicalSpecProd_of_isSpectralRootSeq`,
    `charFun_eq_canonicalSpecProd_of_isSpectrumSeq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_02090

open Filter MeasureTheory Metric Set
open scoped ENNReal Interval Topology lp

/-! ### 1. Contour radii and trigonometric lower bounds on circles `‖ρ‖ = R_N` -/

/-- Separating contour radius $R_N = N + \frac{1}{2}$ when $\alpha = \beta$ and $R_N = N$ when
$\alpha \ne \beta$. -/
noncomputable def contourRadius (α β : Fin 2) (N : ℕ+) : ℝ :=
  ((N : ℕ) : ℝ) + if α = β then 1 / 2 else 0

theorem contourRadius_def (α β : Fin 2) (N : ℕ+) :
    contourRadius α β N = ((N : ℕ) : ℝ) + if α = β then 1 / 2 else 0 := by rfl

/-- For every `N : ℕ+`, `1 ≤ contourRadius α β N`. -/
theorem one_le_contourRadius (α β : Fin 2) (N : ℕ+) : 1 ≤ contourRadius α β N := by
  rw [contourRadius_def]
  have hN : (1 : ℝ) ≤ ((N : ℕ) : ℝ) := by exact_mod_cast N.pos
  split_ifs <;> linarith

/-- Exact complex norm-squared identity `‖Complex.sin z‖ ^ 2 = sin(re z)^2 + sinh(im z)^2`. -/
private lemma norm_sin_sq_eq (z : ℂ) :
    ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.sin_eq, Complex.normSq_apply]
  have hre : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).re =
      Real.sin z.re * Real.cosh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have him : (Complex.sin (z.re : ℂ) * Complex.cosh (z.im : ℂ) +
      Complex.cos (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).im =
      Real.cos z.re * Real.sinh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hre, him]
  have htrig := Real.sin_sq_add_cos_sq z.re
  have hhyp := Real.cosh_sq_sub_sinh_sq z.im
  nlinarith

/-- Exact complex norm-squared identity `‖Complex.cos z‖ ^ 2 = cos(re z)^2 + sinh(im z)^2`. -/
private lemma norm_cos_sq_eq (z : ℂ) :
    ‖Complex.cos z‖ ^ 2 = Real.cos z.re ^ 2 + Real.sinh z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.cos_eq, Complex.normSq_apply]
  have hre : (Complex.cos (z.re : ℂ) * Complex.cosh (z.im : ℂ) -
      Complex.sin (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).re =
      Real.cos z.re * Real.cosh z.im := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  have him : (Complex.cos (z.re : ℂ) * Complex.cosh (z.im : ℂ) -
      Complex.sin (z.re : ℂ) * Complex.sinh (z.im : ℂ) * Complex.I).im =
      -(Real.sin z.re * Real.sinh z.im) := by
    simp [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sinh]
  rw [hre, him]
  have htrig := Real.sin_sq_add_cos_sq z.re
  have hhyp := Real.cosh_sq_sub_sinh_sq z.im
  nlinarith

private lemma half_cosh_le_abs_sinh {u : ℝ} (hu : 1 ≤ |u|) :
    Real.cosh u / 2 ≤ |Real.sinh u| := by
  have habs_sinh : |Real.sinh u| = Real.sinh |u| := by
    rcases le_or_gt 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0, abs_of_nonneg (Real.sinh_nonneg_iff.mpr hu0)]
    · rw [abs_of_neg hu0, Real.sinh_neg]
      exact abs_of_neg (Real.sinh_neg_iff.mpr hu0)
  rw [← Real.cosh_abs u, habs_sinh, Real.cosh_eq, Real.sinh_eq]
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_lb : (4 : ℝ) ≤ Real.exp (2 * |u|) := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp 1 * Real.exp 1 := mul_le_mul he1 he1 (by positivity) (by positivity)
      _ = Real.exp 2 := (Real.exp_add 1 1).symm.trans (by norm_num)
      _ ≤ Real.exp (2 * |u|) := Real.exp_le_exp.mpr (by linarith)
  have hprod : Real.exp |u| * Real.exp (-|u|) = 1 := by rw [← Real.exp_add]; simp
  have hsq : Real.exp (2 * |u|) = Real.exp |u| * Real.exp |u| := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_pos : 0 < Real.exp (-|u|) := Real.exp_pos _
  nlinarith

private lemma cosh_le_cosh_of_abs_le' {x y : ℝ} (h : |x| ≤ y) : Real.cosh x ≤ Real.cosh y := by
  rw [← Real.cosh_abs x, Real.cosh_eq, Real.cosh_eq]
  have ha1 : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg x)
  have hab : Real.exp |x| ≤ Real.exp y := Real.exp_le_exp.mpr h
  have ha_pos : 0 < Real.exp |x| := Real.exp_pos |x|
  have hb_pos : 0 < Real.exp y := Real.exp_pos y
  rw [Real.exp_neg |x|, Real.exp_neg y]
  have hdiff : (Real.exp y + (Real.exp y)⁻¹) / 2 - (Real.exp |x| + (Real.exp |x|)⁻¹) / 2 =
      (Real.exp y - Real.exp |x|) * (Real.exp |x| * Real.exp y - 1) /
        (2 * Real.exp |x| * Real.exp y) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  have hnn : 0 ≤ (Real.exp y - Real.exp |x|) * (Real.exp |x| * Real.exp y - 1) /
      (2 * Real.exp |x| * Real.exp y) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

/-- Uniform strip-circle lower bound on `‖trigMode (modeDiff α β) (π * ρ)‖` for every `ρ` on the
circle `‖ρ‖ = contourRadius α β N`. -/
theorem norm_trigMode_contourRadius_ge (α β : Fin 2) (N : ℕ+) {ρ : ℂ}
    (hρ : ‖ρ‖ = contourRadius α β N) :
    Real.cosh (Real.pi * ρ.im) / (2 * Real.cosh (Real.pi / 2)) ≤
      ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := by
  have hR1 := one_le_contourRadius α β N
  have hc_ge1 : 1 ≤ Real.cosh (Real.pi / 2) := Real.one_le_cosh _
  have hc_pos : 0 < Real.cosh (Real.pi / 2) := Real.cosh_pos _
  have hre : ((Real.pi : ℂ) * ρ).re = Real.pi * ρ.re := by simp
  have him : ((Real.pi : ℂ) * ρ).im = Real.pi * ρ.im := by simp
  by_cases hy : (1 / 2 : ℝ) ≤ |ρ.im|
  · have hπy : 1 ≤ |Real.pi * ρ.im| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.two_le_pi]
    have hsinh_ge := half_cosh_le_abs_sinh hπy
    have hnorm_ge : |Real.sinh (Real.pi * ρ.im)| ≤
        ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [sq_abs]
      rcases Fin.exists_fin_two.mp ⟨modeDiff α β, rfl⟩ with hm | hm <;> rw [hm]
      · rw [trigMode_zero, norm_sin_sq_eq, him]
        linarith [sq_nonneg (Real.sin ((Real.pi : ℂ) * ρ).re)]
      · rw [trigMode_one, norm_cos_sq_eq, him]
        linarith [sq_nonneg (Real.cos ((Real.pi : ℂ) * ρ).re)]
    calc Real.cosh (Real.pi * ρ.im) / (2 * Real.cosh (Real.pi / 2))
        ≤ Real.cosh (Real.pi * ρ.im) / (2 * 1) := by gcongr
      _ = Real.cosh (Real.pi * ρ.im) / 2 := by ring
      _ ≤ ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := hsinh_ge.trans hnorm_ge
  · push Not at hy
    have hsq_xy : ρ.re ^ 2 + ρ.im ^ 2 = contourRadius α β N ^ 2 := by
      rw [← hρ, Complex.sq_norm, Complex.normSq_apply]; ring
    have hx_lb : contourRadius α β N - 1 / 4 ≤ |ρ.re| := by
      have hy_sq : ρ.im ^ 2 ≤ 1 / 4 := by
        have h1 : |ρ.im| ≤ 1 / 2 := hy.le
        nlinarith [sq_abs ρ.im, abs_nonneg ρ.im]
      have hx_sq : (contourRadius α β N - 1 / 4) ^ 2 ≤ |ρ.re| ^ 2 := by
        rw [sq_abs]; nlinarith
      exact le_of_sq_le_sq hx_sq (abs_nonneg _)
    have hx_ub : |ρ.re| ≤ contourRadius α β N := by
      rw [← hρ]; exact Complex.abs_re_le_norm ρ
    have hcosh_ub : Real.cosh (Real.pi * ρ.im) ≤ Real.cosh (Real.pi / 2) := by
      refine cosh_le_cosh_of_abs_le' ?_
      rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith [Real.pi_pos]
    have hhalf_le : (1 / 2 : ℝ) ≤ ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := by
      by_cases hαβ : α = β
      · have hm : modeDiff α β = 0 := by simp [modeDiff_def, hαβ]
        rw [hm, trigMode_zero]
        simp only [contourRadius_def, hαβ, ↓reduceIte] at hx_lb hx_ub
        let θ : ℝ := Real.pi * (|ρ.re| - ((N : ℕ) : ℝ))
        have hθ_lb : Real.pi / 4 ≤ θ := by dsimp [θ]; nlinarith [Real.pi_pos]
        have hθ_ub : θ ≤ Real.pi / 2 := by dsimp [θ]; nlinarith [Real.pi_pos]
        have hsin_θ : (1 / 2 : ℝ) ≤ Real.sin θ := by
          have h1 : Real.sin (Real.pi / 4) ≤ Real.sin θ :=
            Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hθ_ub hθ_lb
          rw [Real.sin_pi_div_four] at h1
          have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have habs_sin : |Real.sin (Real.pi * ρ.re)| = Real.sin θ := by
          have h1 : |Real.sin (Real.pi * ρ.re)| = |Real.sin (Real.pi * |ρ.re|)| := by
            rcases le_or_gt 0 ρ.re with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0, mul_neg, Real.sin_neg, abs_neg]
          have h2 : Real.pi * |ρ.re| = θ + (N : ℕ) * Real.pi := by dsimp [θ]; ring
          rw [h1, h2, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
            one_mul, abs_of_nonneg (by linarith)]
        refine hsin_θ.trans (habs_sin ▸ ?_)
        rw [← hre]; exact PaperLib.Complex.abs_sin_re_le_norm_sin _
      · have hm : modeDiff α β = 1 := by simp [modeDiff_def, hαβ]
        rw [hm, trigMode_one]
        simp only [contourRadius_def, hαβ, ↓reduceIte] at hx_lb hx_ub
        let θ : ℝ := Real.pi * (((N : ℕ) : ℝ) - |ρ.re|)
        have hθ0 : 0 ≤ θ := by dsimp [θ]; nlinarith [Real.pi_pos]
        have hθ_ub : θ ≤ Real.pi / 4 := by dsimp [θ]; nlinarith [Real.pi_pos]
        have hcos_θ : (1 / 2 : ℝ) ≤ Real.cos θ := by
          have h1 : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
            Real.cos_le_cos_of_nonneg_of_le_pi hθ0 (by linarith [Real.pi_pos]) hθ_ub
          rw [Real.cos_pi_div_four] at h1
          have hsqrt : (1 : ℝ) ≤ Real.sqrt 2 := by
            rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          linarith
        have habs_cos : |Real.cos (Real.pi * ρ.re)| = Real.cos θ := by
          have h1 : |Real.cos (Real.pi * ρ.re)| = |Real.cos (Real.pi * |ρ.re|)| := by
            rcases le_or_gt 0 ρ.re with h0 | h0
            · rw [abs_of_nonneg h0]
            · rw [abs_of_neg h0, mul_neg, Real.cos_neg]
          have h2 : Real.pi * |ρ.re| = (-θ) + (N : ℕ) * Real.pi := by dsimp [θ]; ring
          rw [h1, h2, Real.cos_add_nat_mul_pi, Real.cos_neg, abs_mul, abs_pow, abs_neg, abs_one,
            one_pow, one_mul, abs_of_nonneg (by linarith)]
        refine le_of_sq_le_sq ?_ (norm_nonneg _)
        rw [norm_cos_sq_eq, hre]
        have hsq_cos : (1 / 2 : ℝ) ^ 2 ≤ Real.cos (Real.pi * ρ.re) ^ 2 := by
          rw [← sq_abs (Real.cos (Real.pi * ρ.re)), habs_cos]; nlinarith
        linarith [sq_nonneg (Real.sinh ((Real.pi : ℂ) * ρ).im)]
    calc Real.cosh (Real.pi * ρ.im) / (2 * Real.cosh (Real.pi / 2))
        ≤ Real.cosh (Real.pi / 2) / (2 * Real.cosh (Real.pi / 2)) := by gcongr
      _ = 1 / 2 := by field_simp [hc_pos.ne']
      _ ≤ ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ := hhalf_le

private lemma exists_sq_eq_of_mem_sphere {R : ℝ} (hR : 0 ≤ R) {μ : ℂ}
    (hμ : μ ∈ Metric.sphere (0 : ℂ) (R ^ 2)) :
    ∃ ρ : ℂ, ρ ^ 2 = μ ∧ ‖ρ‖ = R := by
  have hnorm : ‖μ‖ = R ^ 2 := by simpa [Metric.mem_sphere] using hμ
  by_cases h0 : μ = 0
  · subst h0; simp only [norm_zero] at hnorm
    exact ⟨0, by simp, by simp [sq_eq_zero_iff.mp hnorm.symm]⟩
  · let ρ : ℂ := Complex.exp (Complex.log μ / 2)
    have hsq : ρ ^ 2 = μ := by
      dsimp [ρ]
      rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (Complex.log μ / 2) = Complex.log μ by ring,
        Complex.exp_log h0]
    have hn_sq : ‖ρ‖ ^ 2 = R ^ 2 := by rw [← norm_pow, hsq, hnorm]
    exact ⟨ρ, hsq, by nlinarith [norm_nonneg ρ]⟩

private lemma integral_norm_potentialL2_le' (W : PotentialL2) :
    (∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖) ≤ Real.sqrt Real.pi * ‖W‖ := by
  by_cases hW : ‖W‖ = 0
  · have hW0 : W = 0 := norm_eq_zero.mp hW
    subst hW0
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hpi := right_mem_Icc.mpr Real.pi_pos.le
    have hcongr : (∫ t in (0 : ℝ)..Real.pi, ‖((0 : PotentialL2) : ℝ → ℂ) t‖) =
        ∫ _ in (0 : ℝ)..Real.pi, (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_uIoc_of_ae_Ioo (Lp.coeFn_zero ℂ 2 _) h0 hpi] with t ht hm
      rw [ht hm, Pi.zero_apply, norm_zero]
    rw [hcongr, intervalIntegral.integral_zero, norm_zero, mul_zero]
  · have hW_pos : 0 < ‖W‖ := lt_of_le_of_ne (norm_nonneg W) (Ne.symm hW)
    have hsqrt_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    let s : ℝ := ‖W‖ / Real.sqrt Real.pi
    have hs_pos : 0 < s := div_pos hW_pos hsqrt_pos
    have h1 : IntervalIntegrable (fun t : ℝ ↦ ‖(W : ℝ → ℂ) t‖) volume 0 Real.pi :=
      (intervalIntegrable_potentialL2_pi W).norm
    have h2 : IntervalIntegrable (fun t : ℝ ↦ ‖(W : ℝ → ℂ) t‖ ^ 2) volume 0 Real.pi :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le).mpr
        ((memLp_Ioc_potentialL2 W).integrable_norm_pow' (p := 2))
    have hmono : (∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖) ≤
        ∫ t in (0 : ℝ)..Real.pi, (‖(W : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2) := by
      refine intervalIntegral.integral_mono_on Real.pi_pos.le h1
        ((h2.div_const (2 * s)).add intervalIntegrable_const) fun t _ ↦ ?_
      have hmul : 2 * s * ‖(W : ℝ → ℂ) t‖ ≤ ‖(W : ℝ → ℂ) t‖ ^ 2 + s ^ 2 := by
        nlinarith [sq_nonneg (‖(W : ℝ → ℂ) t‖ - s)]
      calc ‖(W : ℝ → ℂ) t‖ ≤ (‖(W : ℝ → ℂ) t‖ ^ 2 + s ^ 2) / (2 * s) :=
            (le_div_iff₀' (by positivity)).mpr hmul
        _ = ‖(W : ℝ → ℂ) t‖ ^ 2 / (2 * s) + s / 2 := by field_simp [hs_pos.ne']
    rw [intervalIntegral.integral_add (h2.div_const (2 * s)) intervalIntegrable_const,
      intervalIntegral.integral_div, ← norm_sq_potentialL2_eq_intervalIntegral W,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    refine hmono.trans_eq ?_
    have hr2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
    dsimp [s]
    calc ‖W‖ ^ 2 / (2 * (‖W‖ / Real.sqrt Real.pi)) +
            Real.pi * (‖W‖ / Real.sqrt Real.pi / 2)
        = ‖W‖ ^ 2 / (2 * (‖W‖ / Real.sqrt Real.pi)) +
            Real.sqrt Real.pi ^ 2 * (‖W‖ / Real.sqrt Real.pi / 2) := by rw [hr2]
      _ = Real.sqrt Real.pi * ‖W‖ := by field_simp [hW_pos.ne', hsqrt_pos.ne']; ring

/-- Uniform $O(1 / R_N)$ decay of `charFunFromW α β W μ / unperturbedCharFun α β μ - 1` on the
contour circles `‖μ‖ = (contourRadius α β N) ^ 2`. -/
theorem exists_charFunFromW_div_unperturbed_contour_bound (α β : Fin 2) :
    ∃ C > (0 : ℝ), ∀ (W : PotentialL2),
      (α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) →
      ∀ (N : ℕ+) (μ : ℂ), μ ∈ Metric.sphere (0 : ℂ) (contourRadius α β N ^ 2) →
        unperturbedCharFun α β μ ≠ 0 ∧
        ‖charFunFromW α β W μ / unperturbedCharFun α β μ - 1‖ ≤
          C * ‖W‖ / contourRadius α β N := by
  let C : ℝ := 2 * Real.cosh (Real.pi / 2) * Real.sqrt Real.pi
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun W hW0 N μ hμ ↦ ?_⟩
  have hR_pos : 0 < contourRadius α β N := lt_of_lt_of_le zero_lt_one (one_le_contourRadius α β N)
  obtain ⟨ρ, rfl, hρ_norm⟩ := exists_sq_eq_of_mem_sphere hR_pos.le hμ
  have hρ_ne : ρ ≠ 0 := fun h0 ↦ by simp [h0] at hρ_norm; linarith
  have htrig_lb := norm_trigMode_contourRadius_ge α β N hρ_norm
  have hcosh_pos : 0 < Real.cosh (Real.pi * ρ.im) := Real.cosh_pos _
  have htrig_pos : 0 < ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ :=
    lt_of_lt_of_le (by positivity) htrig_lb
  have hunp_norm : ‖unperturbedCharFun α β (ρ ^ 2)‖ =
      ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ /
        ‖ρ‖ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ)) := by
    rw [unperturbedCharFun_sq_of_ne_zero α β hρ_ne, norm_div, norm_mul, norm_pow, norm_neg,
      norm_one, one_pow, one_mul, norm_zpow]
  have hunp_ne : unperturbedCharFun α β (ρ ^ 2) ≠ 0 := by
    rw [← norm_ne_zero_iff, hunp_norm]
    exact (div_pos htrig_pos (zpow_pos (by linarith) _)).ne'
  refine ⟨hunp_ne, ?_⟩
  have hdiv_sub : charFunFromW α β W (ρ ^ 2) / unperturbedCharFun α β (ρ ^ 2) - 1 =
      (charFunFromW α β W (ρ ^ 2) - unperturbedCharFun α β (ρ ^ 2)) /
        unperturbedCharFun α β (ρ ^ 2) := by field_simp [hunp_ne]
  rw [hdiv_sub, norm_div, hunp_norm, charFunFromW_sq_of_ne_zero α β W hW0 hρ_ne,
    add_sub_cancel_left, norm_mul, norm_zpow]
  have hint_le : ‖∫ t in (0 : ℝ)..Real.pi,
      (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖ ≤
      Real.cosh (Real.pi * ρ.im) * Real.sqrt Real.pi * ‖W‖ := by
    have h0 := left_mem_Icc.mpr Real.pi_pos.le
    have hpi := right_mem_Icc.mpr Real.pi_pos.le
    have hWg := (intervalIntegrable_potentialL2_mul_continuousOn W h0 hpi
      ((by fun_prop : Continuous fun t : ℝ ↦
        trigMode (modeComplDiff α β) ((t : ℂ) * ρ)).continuousOn)).norm
    have hWn := (intervalIntegrable_potentialL2_pi W).norm
    calc ‖∫ t in (0 : ℝ)..Real.pi,
            (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖
        ≤ ∫ t in (0 : ℝ)..Real.pi,
            ‖(W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.pi_pos.le
      _ ≤ ∫ t in (0 : ℝ)..Real.pi, Real.cosh (Real.pi * ρ.im) * ‖(W : ℝ → ℂ) t‖ := by
          refine intervalIntegral.integral_mono_on Real.pi_pos.le hWg
            (hWn.const_mul _) fun t ht ↦ ?_
          rw [norm_mul, mul_comm]
          refine mul_le_mul_of_nonneg_right ((norm_trigMode_le_cosh_im _ _).trans ?_)
            (norm_nonneg _)
          rw [← Real.cosh_abs (Real.pi * ρ.im)]
          refine cosh_le_cosh_of_abs_le' ?_
          simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
          rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_pos Real.pi_pos]
          exact mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = Real.cosh (Real.pi * ρ.im) * ∫ t in (0 : ℝ)..Real.pi, ‖(W : ℝ → ℂ) t‖ :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ Real.cosh (Real.pi * ρ.im) * (Real.sqrt Real.pi * ‖W‖) :=
          mul_le_mul_of_nonneg_left (integral_norm_potentialL2_le' W) hcosh_pos.le
      _ = Real.cosh (Real.pi * ρ.im) * Real.sqrt Real.pi * ‖W‖ := by ring
  have hzpow_cancel : ∀ I : ℝ,
      ‖ρ‖ ^ (((α : ℕ) : ℤ) + ((β : ℕ) : ℤ) - 2) * I /
        (‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ /
          ‖ρ‖ ^ ((1 : ℤ) - ((α : ℕ) : ℤ) - ((β : ℕ) : ℤ))) =
      I / (‖ρ‖ * ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖) := fun I ↦ by
    have hR0 : ‖ρ‖ ≠ 0 := by linarith
    have ht0 : ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖ ≠ 0 := htrig_pos.ne'
    rcases Fin.exists_fin_two.mp ⟨α, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨β, rfl⟩ with rfl | rfl <;>
      simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;>
      norm_num <;> field_simp [hR0, ht0]
  rw [hzpow_cancel, hρ_norm]
  calc (‖∫ t in (0 : ℝ)..Real.pi,
          (W : ℝ → ℂ) t * trigMode (modeComplDiff α β) ((t : ℂ) * ρ)‖) /
        (contourRadius α β N * ‖trigMode (modeDiff α β) ((Real.pi : ℂ) * ρ)‖)
      ≤ (Real.cosh (Real.pi * ρ.im) * Real.sqrt Real.pi * ‖W‖) /
          (contourRadius α β N * (Real.cosh (Real.pi * ρ.im) /
            (2 * Real.cosh (Real.pi / 2)))) :=
        div_le_div₀ (by positivity) hint_le (by positivity)
          (mul_le_mul_of_nonneg_left htrig_lb hR_pos.le)
    _ = C * ‖W‖ / contourRadius α β N := by
        dsimp [C]; field_simp [hR_pos.ne', hcosh_pos.ne', (Real.cosh_pos (Real.pi / 2)).ne']

/-! ### 2. Canonical-product contour ratio bound and Hadamard factorization -/

private def contourShiftIdx (α β : Fin 2) (N n : ℕ+) : ℤ :=
  if α = 1 ∧ β = 1 then ((n : ℕ) : ℤ) - 1 - ((N : ℕ) : ℤ)
  else ((n : ℕ) : ℤ) - ((N : ℕ) : ℤ)

private lemma asympNode_sub_contourRadius (α β : Fin 2) (N n : ℕ+) :
    asympNode α β n - contourRadius α β N =
      (contourShiftIdx α β N n : ℝ) - 1 / 2 := by
  fin_cases α <;> fin_cases β <;>
    simp [contourShiftIdx, contourRadius_def] <;> ring

private lemma contourShiftIdx_injective (α β : Fin 2) (N : ℕ+) :
    Function.Injective (contourShiftIdx α β N) := by
  intro a b hab
  dsimp only [contourShiftIdx] at hab
  split_ifs at hab <;> exact PNat.eq (by omega)

private lemma summable_inv_halfInt_sq :
    Summable (fun k : ℤ ↦ (((k : ℝ) - 1 / 2) ^ 2)⁻¹) := by
  have hbase : Summable (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) := by
    have h1 : Summable (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
      simp only [← one_div]; exact Real.summable_one_div_nat_pow.mpr (by norm_num)
    exact h1.comp_injective Nat.succ_injective
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (hbase.mul_left 16).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    push_cast
    rcases eq_or_ne m 0 with rfl | hm0
    · norm_num
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
      have hlb : ((m : ℝ) + 1) / 4 ≤ (m : ℝ) - 1 / 2 := by linarith
      have hsq : (((m : ℝ) + 1) / 4) ^ 2 ≤ ((m : ℝ) - 1 / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hlb 2
      have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
      calc (((m : ℝ) - 1 / 2) ^ 2)⁻¹ ≤ ((((m : ℝ) + 1) / 4) ^ 2)⁻¹ :=
            inv_anti₀ (by positivity) hsq
        _ = 16 * (((m : ℝ) + 1) ^ 2)⁻¹ := by field_simp [hne]; ring
  · refine (hbase.mul_left 4).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    push_cast
    have hlb : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) + 1 / 2 := by linarith
    have hsq : (((m : ℝ) + 1) / 2) ^ 2 ≤ (-(m : ℝ) - 1 / 2) ^ 2 := by
      calc (((m : ℝ) + 1) / 2) ^ 2 ≤ ((m : ℝ) + 1 / 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hlb 2
        _ = (-(m : ℝ) - 1 / 2) ^ 2 := by ring
    have hne : ((m : ℝ) + 1) ≠ 0 := by positivity
    calc ((-(m : ℝ) - 1 / 2) ^ 2)⁻¹ ≤ ((((m : ℝ) + 1) / 2) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hsq
      _ = 4 * (((m : ℝ) + 1) ^ 2)⁻¹ := by field_simp [hne]; ring

private lemma half_le_abs_asympNode_sub_contourRadius (α β : Fin 2) (N n : ℕ+) :
    (1 / 2 : ℝ) ≤ |asympNode α β n - contourRadius α β N| := by
  rw [asympNode_sub_contourRadius]
  set k : ℤ := contourShiftIdx α β N n
  rcases le_or_gt k 0 with hk | hk
  · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith)]; linarith
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith)]; linarith

private lemma exists_canonicalSpecProd_div_unperturbed_contour_bound {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2) :
    ∃ B > (0 : ℝ), ∀ (N : ℕ+), 3 * B ≤ contourRadius α β N →
      ∀ μ ∈ Metric.sphere (0 : ℂ) (contourRadius α β N ^ 2),
        ‖canonicalSpecProd α β Λ μ / unperturbedCharFun α β μ - 1‖ ≤
          3 * B / contourRadius α β N := by
  let δ : ℕ+ → ℂ := fun n ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2
  let Shalf : ℝ := ∑' k : ℤ, (((k : ℝ) - 1 / 2) ^ 2)⁻¹
  have hShalf_nn : 0 ≤ Shalf := tsum_nonneg fun _ ↦ by positivity
  let B : ℝ := (ell2SeqNorm δ ^ 2 + Shalf) / 2 + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B, hB_pos, fun N hNB μ hμ ↦ ?_⟩
  let R : ℝ := contourRadius α β N
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (one_le_contourRadius α β N)
  have hμ_norm : ‖μ‖ = R ^ 2 := by simpa [Metric.mem_sphere, R] using hμ
  let a : ℕ+ → ℂ := fun n ↦ δ n / (((asympNode α β n : ℝ) : ℂ) ^ 2 - μ)
  have hden_lb : ∀ n : ℕ+, |asympNode α β n - R| * R ≤
      ‖((asympNode α β n : ℝ) : ℂ) ^ 2 - μ‖ := fun n ↦ by
    have hz_nn := asympNode_nonneg α β n
    have hz_norm : ‖((asympNode α β n : ℝ) : ℂ) ^ 2‖ = asympNode α β n ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hz_nn]
    calc |asympNode α β n - R| * R
        ≤ |asympNode α β n - R| * (asympNode α β n + R) :=
          mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ = |asympNode α β n ^ 2 - R ^ 2| := by
          rw [← abs_of_nonneg (add_nonneg hz_nn hR_pos.le), ← abs_mul]; congr 1; ring
      _ = |‖((asympNode α β n : ℝ) : ℂ) ^ 2‖ - ‖μ‖| := by rw [hz_norm, hμ_norm]
      _ ≤ ‖((asympNode α β n : ℝ) : ℂ) ^ 2 - μ‖ := abs_norm_sub_norm_le _ _
  have hden_ne : ∀ n : ℕ+, ((asympNode α β n : ℝ) : ℂ) ^ 2 - μ ≠ 0 := fun n h0 ↦ by
    have h1 := hden_lb n
    rw [h0, norm_zero] at h1
    have h2 := mul_pos (lt_of_lt_of_le (by norm_num)
      (half_le_abs_asympNode_sub_contourRadius α β N n)) hR_pos
    linarith
  have ha_maj : ∀ n : ℕ+, ‖a n‖ ≤
      (‖δ n‖ ^ 2 + ((asympNode α β n - R) ^ 2)⁻¹) / (2 * R) := fun n ↦ by
    let d : ℝ := |asympNode α β n - R|
    have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num)
      (half_le_abs_asympNode_sub_contourRadius α β N n)
    have hd_sq : d ^ 2 = (asympNode α β n - R) ^ 2 := sq_abs _
    have ham : ‖δ n‖ / d ≤ (‖δ n‖ ^ 2 + (d ^ 2)⁻¹) / 2 := by
      have hsq : 0 ≤ (‖δ n‖ - d⁻¹) ^ 2 := sq_nonneg _
      have hinv2 : (d⁻¹) ^ 2 = (d ^ 2)⁻¹ := inv_pow d 2
      have hmul : ‖δ n‖ * d⁻¹ * 2 ≤ ‖δ n‖ ^ 2 + (d ^ 2)⁻¹ := by nlinarith
      rw [div_eq_mul_inv]; linarith
    calc ‖a n‖ = ‖δ n‖ / ‖((asympNode α β n : ℝ) : ℂ) ^ 2 - μ‖ := norm_div _ _
      _ ≤ ‖δ n‖ / (d * R) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hd_pos hR_pos) (hden_lb n)
      _ = (‖δ n‖ / d) / R := div_mul_eq_div_div _ _ _
      _ ≤ ((‖δ n‖ ^ 2 + (d ^ 2)⁻¹) / 2) / R := div_le_div_of_nonneg_right ham hR_pos.le
      _ = (‖δ n‖ ^ 2 + ((asympNode α β n - R) ^ 2)⁻¹) / (2 * R) := by
          rw [hd_sq, div_div]
  have hsum_δ : Summable (fun n : ℕ+ ↦ ‖δ n‖ ^ 2) := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    simpa using hΛ.summable hp
  have hsum_inv : Summable (fun n : ℕ+ ↦ ((asympNode α β n - R) ^ 2)⁻¹) := by
    have heq : (fun n : ℕ+ ↦ ((asympNode α β n - R) ^ 2)⁻¹) =
        (fun k : ℤ ↦ (((k : ℝ) - 1 / 2) ^ 2)⁻¹) ∘ contourShiftIdx α β N := by
      ext n; simp [Function.comp_apply, asympNode_sub_contourRadius, R]
    rw [heq]
    exact summable_inv_halfInt_sq.comp_injective (contourShiftIdx_injective α β N)
  have hsum_maj : Summable (fun n : ℕ+ ↦
      (‖δ n‖ ^ 2 + ((asympNode α β n - R) ^ 2)⁻¹) / (2 * R)) :=
    (hsum_δ.add hsum_inv).div_const (2 * R)
  have ha_sum : Summable (fun n : ℕ+ ↦ ‖a n‖) :=
    hsum_maj.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ha_maj
  have htsum_a : (∑' n : ℕ+, ‖a n‖) ≤ B / R := by
    have htsum_inv : (∑' n : ℕ+, ((asympNode α β n - R) ^ 2)⁻¹) ≤ Shalf := by
      have heq : (fun n : ℕ+ ↦ ((asympNode α β n - R) ^ 2)⁻¹) =
          (fun k : ℤ ↦ (((k : ℝ) - 1 / 2) ^ 2)⁻¹) ∘ contourShiftIdx α β N := by
        ext n; simp [Function.comp_apply, asympNode_sub_contourRadius, R]
      rw [heq]
      exact (summable_inv_halfInt_sq.comp_injective (contourShiftIdx_injective α β N)
        ).tsum_le_tsum_of_inj (contourShiftIdx α β N)
        (contourShiftIdx_injective α β N) (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
        summable_inv_halfInt_sq
    calc (∑' n : ℕ+, ‖a n‖)
        ≤ ∑' n : ℕ+, (‖δ n‖ ^ 2 + ((asympNode α β n - R) ^ 2)⁻¹) / (2 * R) :=
          ha_sum.tsum_le_tsum ha_maj hsum_maj
      _ = ((∑' n : ℕ+, ‖δ n‖ ^ 2) + ∑' n : ℕ+, ((asympNode α β n - R) ^ 2)⁻¹) / (2 * R) := by
          rw [tsum_div_const, hsum_δ.tsum_add hsum_inv]
      _ ≤ (ell2SeqNorm δ ^ 2 + Shalf) / (2 * R) := by
          rw [← ell2SeqNorm_sq_eq_tsum hΛ]
          exact div_le_div_of_nonneg_right (add_le_add_right htsum_inv _) (by positivity)
      _ = ((ell2SeqNorm δ ^ 2 + Shalf) / 2) / R := (div_div _ 2 R).symm
      _ ≤ B / R := div_le_div_of_nonneg_right (by dsimp [B]; linarith) hR_pos.le
  have hBR_le : B / R ≤ 1 / 3 := (div_le_iff₀ hR_pos).mpr (by linarith)
  have ha_half : ∀ n : ℕ+, ‖a n‖ ≤ 1 / 2 := fun n ↦
    (ha_sum.le_tsum n fun _ _ ↦ norm_nonneg _).trans (htsum_a.trans (by linarith))
  have h1a_ne : ∀ n : ℕ+, 1 + a n ≠ 0 := fun n h0 ↦ by
    have h1 : a n = -1 := eq_neg_of_add_eq_zero_right h0
    have h2 := ha_half n; rw [h1, norm_neg, norm_one] at h2; linarith
  have hlog_bd : ∀ n : ℕ+, ‖Complex.log (1 + a n)‖ ≤ (3 / 2) * ‖a n‖ := fun n ↦
    Complex.norm_log_one_add_half_le_self (ha_half n)
  have hlog_sum : Summable (fun n : ℕ+ ↦ Complex.log (1 + a n)) :=
    Summable.of_norm ((ha_sum.mul_left (3 / 2)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hlog_bd)
  have hprod_eq : canonicalSpecProd α β Λ μ =
      unperturbedCharFun α β μ * ∏' n : ℕ+, (1 + a n) := by
    have h0_mem : Memℓp (fun n : ℕ+ ↦
        ((asympNode α β n : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
      simp only [sub_self]; exact zero_memℓp
    have hm0 := multipliable_canonicalSpecFactor h0_mem μ
    have hma : Multipliable (fun n : ℕ+ ↦ 1 + a n) := multipliable_one_add_of_summable ha_sum
    have hfac : ∀ n : ℕ+, canonicalSpecFactor α β Λ n μ =
        canonicalSpecFactor α β (fun m ↦ ((asympNode α β m : ℝ) : ℂ) ^ 2) n μ * (1 + a n) :=
      fun n ↦ by
        have hd0 := hden_ne n
        by_cases hn1 : α = 1 ∧ β = 1 ∧ n = 1
        · rcases hn1 with ⟨rfl, rfl, rfl⟩
          rw [canonicalSpecFactor_one_one_one, canonicalSpecFactor_one_one_one]
          have hz1 : asympNode 1 1 1 = 0 := by simp
          dsimp [a, δ]
          rw [hz1, Complex.ofReal_zero] at hd0 ⊢
          field_simp [hd0]; ring
        · rw [canonicalSpecFactor_of_ne _ hn1, canonicalSpecFactor_of_ne _ hn1]
          have hz0 : ((asympNode α β n : ℝ) : ℂ) ^ 2 ≠ 0 :=
            pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (asympNode_pos_iff.mpr hn1).ne')
          dsimp [a, δ]; field_simp [hz0, hd0]; ring
    rw [← canonicalSpecProd_asympNodes α β μ, canonicalSpecProd_apply, canonicalSpecProd_apply,
      mul_assoc]
    congr 1
    simp_rw [hfac]
    exact hm0.tprod_mul hma
  obtain ⟨_, _, h_unp⟩ := exists_charFunFromW_div_unperturbed_contour_bound α β
  have hunp_ne : unperturbedCharFun α β μ ≠ 0 :=
    (h_unp 0 (fun _ _ ↦ by
      have h0 := left_mem_Icc.mpr Real.pi_pos.le
      have hpi := right_mem_Icc.mpr Real.pi_pos.le
      simpa using integral_potentialL2_zero_mul h0 hpi (fun _ ↦ 1)) N μ hμ).1
  rw [hprod_eq, mul_div_cancel_left₀ _ hunp_ne, ← Complex.cexp_tsum_eq_tprod h1a_ne hlog_sum]
  have htsum_log_norm : ‖∑' n : ℕ+, Complex.log (1 + a n)‖ ≤ (3 / 2) * (B / R) := by
    calc ‖∑' n : ℕ+, Complex.log (1 + a n)‖
        ≤ ∑' n : ℕ+, ‖Complex.log (1 + a n)‖ := norm_tsum_le_tsum_norm hlog_sum.norm
      _ ≤ ∑' n : ℕ+, (3 / 2) * ‖a n‖ :=
          hlog_sum.norm.tsum_le_tsum hlog_bd (ha_sum.mul_left (3 / 2))
      _ = (3 / 2) * ∑' n : ℕ+, ‖a n‖ := tsum_mul_left
      _ ≤ (3 / 2) * (B / R) := mul_le_mul_of_nonneg_left htsum_a (by norm_num)
  calc ‖Complex.exp (∑' n : ℕ+, Complex.log (1 + a n)) - 1‖
      ≤ 2 * ‖∑' n : ℕ+, Complex.log (1 + a n)‖ :=
        Complex.norm_exp_sub_one_le (htsum_log_norm.trans (by linarith))
    _ ≤ 2 * ((3 / 2) * (B / R)) := mul_le_mul_of_nonneg_left htsum_log_norm (by norm_num)
    _ = 3 * B / R := by ring

private lemma exists_entire_quotient_of_analyticOrderNatAt_eq {F P : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hP : Differentiable ℂ P) (hF0 : F ≠ 0) (hP0 : P ≠ 0)
    (hord : ∀ μ : ℂ, analyticOrderNatAt F μ = analyticOrderNatAt P μ) :
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧ ∀ μ : ℂ, F μ = Q μ * P μ := by
  let Q : ℂ → ℂ := fun μ ↦ limUnder (𝓝[≠] μ) (fun z ↦ F z / P z)
  have hlocal : ∀ μ₀ : ℂ, DifferentiableAt ℂ Q μ₀ ∧ F μ₀ = Q μ₀ * P μ₀ := fun μ₀ ↦ by
    let k : ℕ := analyticOrderNatAt P μ₀
    have hP_top : analyticOrderAt P μ₀ ≠ ⊤ := fun ht ↦
      hP0 ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ₀
        (fun z ↦ hP.analyticAt z)).mp ht)
    have hF_top : analyticOrderAt F μ₀ ≠ ⊤ := fun ht ↦
      hF0 ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero μ₀
        (fun z ↦ hF.analyticAt z)).mp ht)
    obtain ⟨gP, hgP_ana, hgP0, hP_ev⟩ := (hP.analyticAt μ₀).analyticOrderAt_ne_top.mp hP_top
    obtain ⟨gF, hgF_ana, _, hF_ev⟩ :=
      ((hF.analyticAt μ₀).analyticOrderNatAt_eq_iff hF_top).mp (hord μ₀)
    have hcomb := hP_ev.and (hF_ev.and ((hgP_ana.continuousAt.eventually_ne hgP0).and
      (hgF_ana.eventually_analyticAt.and hgP_ana.eventually_analyticAt)))
    obtain ⟨U, hU_sub, hU_open, hμ₀_U⟩ := _root_.eventually_nhds_iff.mp hcomb
    have hQ_eq : ∀ w ∈ U, Q w = gF w / gP w := fun w hw ↦ by
      obtain ⟨_, _, hgwP0, hgwF_ana, hgwP_ana⟩ := hU_sub w hw
      have hdiv_cont : ContinuousAt (fun z ↦ gF z / gP z) w :=
        (hgwF_ana.div hgwP_ana hgwP0).continuousAt
      have hev_ne : ∀ᶠ z in 𝓝[≠] w, F z / P z = gF z / gP z := by
        have hU_mem : U ∈ 𝓝[≠] w := nhdsWithin_le_nhds (hU_open.mem_nhds hw)
        have hne_μ₀ : {μ₀}ᶜ ∈ 𝓝[≠] w := by
          by_cases hw0 : w = μ₀
          · subst hw0; exact self_mem_nhdsWithin
          · exact nhdsWithin_le_nhds (isOpen_compl_singleton.mem_nhds hw0)
        filter_upwards [hU_mem, hne_μ₀] with z hzU hzμ₀
        obtain ⟨hPz, hFz, hgzP0, _, _⟩ := hU_sub z hzU
        dsimp only at hPz hFz
        have hpow_ne : (z - μ₀) ^ k ≠ 0 := pow_ne_zero k (sub_ne_zero.mpr hzμ₀)
        rw [hFz, hPz, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hpow_ne]
      exact ((hdiv_cont.mono_left nhdsWithin_le_nhds).congr'
        (Filter.EventuallyEq.symm hev_ne)).limUnder_eq
    have hQ_ev : Q =ᶠ[𝓝 μ₀] fun w ↦ gF w / gP w :=
      eventually_of_mem (hU_open.mem_nhds hμ₀_U) hQ_eq
    refine ⟨((hgF_ana.div hgP_ana hgP0).differentiableAt).congr_of_eventuallyEq hQ_ev, ?_⟩
    obtain ⟨hP0_eq, hF0_eq, _, _, _⟩ := hU_sub μ₀ hμ₀_U
    dsimp only at hP0_eq hF0_eq
    rw [hQ_eq μ₀ hμ₀_U, hF0_eq, hP0_eq, smul_eq_mul, smul_eq_mul,
      mul_comm ((μ₀ - μ₀) ^ analyticOrderNatAt P μ₀) (gP μ₀), ← mul_assoc,
      div_mul_cancel₀ _ hgP0, mul_comm]
  exact ⟨Q, fun μ ↦ (hlocal μ).1, fun μ ↦ (hlocal μ).2⟩

/-- Hadamard infinite-product factorization of `charFunFromW α β W`: if `Λ n - z_n^2 ∈ ℓ_2` and
`charFunFromW α β W` has vanishing order `{n : ℕ+ | Λ n = μ}.ncard` at every `μ : ℂ`, then
`charFunFromW α β W` coincides identically with `canonicalSpecProd α β Λ`. -/
theorem charFunFromW_eq_canonicalSpecProd (α β : Fin 2) (W : PotentialL2)
    (hW0 : α = 0 → β = 0 → ∫ t in (0 : ℝ)..Real.pi, (W : ℝ → ℂ) t = 0) {Λ : ℕ+ → ℂ}
    (hΛ : Memℓp (fun n : ℕ+ ↦ Λ n - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2)
    (hord : ∀ μ : ℂ, analyticOrderNatAt (charFunFromW α β W) μ = {n : ℕ+ | Λ n = μ}.ncard)
    (μ₀ : ℂ) :
    charFunFromW α β W μ₀ = canonicalSpecProd α β Λ μ₀ := by
  obtain ⟨CW, hCW_pos, hW_bd⟩ := exists_charFunFromW_div_unperturbed_contour_bound α β
  obtain ⟨B, hB_pos, hP_bd⟩ := exists_canonicalSpecProd_div_unperturbed_contour_bound hΛ
  have hF_ne : charFunFromW α β W ≠ 0 := by
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * CW * ‖W‖ + 1)
    let N₀ : ℕ+ := ⟨n₀ + 1, Nat.succ_pos n₀⟩
    have hRN : 2 * CW * ‖W‖ < contourRadius α β N₀ := by
      rw [contourRadius_def]
      have hcast : ((N₀ : ℕ) : ℝ) = (n₀ : ℝ) + 1 := by exact_mod_cast rfl
      rw [hcast]; split_ifs <;> linarith
    have hRN_pos : 0 < contourRadius α β N₀ :=
      lt_of_lt_of_le zero_lt_one (one_le_contourRadius α β N₀)
    let μ₁ : ℂ := ((contourRadius α β N₀ ^ 2 : ℝ) : ℂ)
    have hμ₁ : μ₁ ∈ Metric.sphere (0 : ℂ) (contourRadius α β N₀ ^ 2) := by simp [μ₁]
    obtain ⟨hunp_ne, hbd⟩ := hW_bd W hW0 N₀ μ₁ hμ₁
    have hlt1 : CW * ‖W‖ / contourRadius α β N₀ < 1 := (div_lt_iff₀ hRN_pos).mpr (by linarith)
    intro h0
    rw [h0, Pi.zero_apply, zero_div, zero_sub, norm_neg, norm_one] at hbd
    linarith
  obtain ⟨Q, hQ_diff, hQ_mul⟩ := exists_entire_quotient_of_analyticOrderNatAt_eq
    (differentiable_charFunFromW α β W) (differentiable_canonicalSpecProd hΛ) hF_ne
    (canonicalSpecProd_ne_zero_fun hΛ)
    (fun μ ↦ (hord μ).trans (analyticOrderNatAt_canonicalSpecProd hΛ μ).symm)
  suffices hQ1 : Q μ₀ = 1 by rw [hQ_mul μ₀, hQ1, one_mul]
  suffices hnorm0 : ‖Q μ₀ - 1‖ = 0 from sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [ zero_add ]
  let T : ℝ := max (max (‖μ₀‖ + 1) (6 * B)) ((4 * (CW * ‖W‖ + 3 * B)) / ε)
  obtain ⟨m, hm⟩ := exists_nat_gt T
  let N : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
  let R : ℝ := contourRadius α β N
  have hR1 : 1 ≤ R := one_le_contourRadius α β N
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  have hTR : T < R := by
    dsimp [R]; rw [contourRadius_def]
    have hcast : ((N : ℕ) : ℝ) = (m : ℝ) + 1 := by exact_mod_cast rfl
    rw [hcast]; split_ifs <;> linarith
  have hμ₀_le : ‖μ₀‖ ≤ R ^ 2 := by
    have h1 : ‖μ₀‖ + 1 ≤ R :=
      ((le_max_left _ _).trans (le_max_left _ _)).trans hTR.le
    nlinarith
  have h3B_le : 3 * B ≤ R := by
    have h1 : 6 * B ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hTR.le
    linarith
  have hsum_eps : 2 * (CW * ‖W‖ / R + 3 * B / R) ≤ ε := by
    have h1 : 4 * (CW * ‖W‖ + 3 * B) / ε ≤ R := (le_max_right _ _).trans hTR.le
    have h2 : 4 * (CW * ‖W‖ + 3 * B) ≤ ε * R := by
      have hm1 := (div_le_iff₀ hε).mp h1; linarith
    rw [← add_div, ← mul_div_assoc]
    exact (div_le_iff₀ hR_pos).mpr (by nlinarith [norm_nonneg W])
  have h3BR_half : 3 * B / R ≤ 1 / 2 := by
    have h1 : 6 * B ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hTR.le
    exact (div_le_iff₀ hR_pos).mpr (by linarith)
  have hdiff_sub : Differentiable ℂ (fun z ↦ Q z - 1) := hQ_diff.sub_const 1
  have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) (R ^ 2)), ‖Q w - 1‖ ≤ ε := fun w hw ↦ by
    have hws : w ∈ Metric.sphere (0 : ℂ) (R ^ 2) := frontier_ball_subset_sphere hw
    obtain ⟨hunp_ne, hwF⟩ := hW_bd W hW0 N w hws
    have hwP := hP_bd N h3B_le w hws
    set uF : ℂ := charFunFromW α β W w / unperturbedCharFun α β w
    set uP : ℂ := canonicalSpecProd α β Λ w / unperturbedCharFun α β w
    change ‖uF - 1‖ ≤ CW * ‖W‖ / R at hwF
    change ‖uP - 1‖ ≤ 3 * B / R at hwP
    have huP_lb : 1 / 2 ≤ ‖uP‖ := by
      have h := norm_le_norm_sub_add (1 : ℂ) uP
      rw [norm_one, norm_sub_rev] at h
      linarith
    have huP_ne : uP ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hP_ne : canonicalSpecProd α β Λ w ≠ 0 := fun h0 ↦
      huP_ne (by dsimp [uP]; rw [h0, zero_div])
    have hQ_id : Q w - 1 = ((uF - 1) - (uP - 1)) / uP := by
      have hmul := hQ_mul w
      dsimp [uF, uP]
      rw [hmul, mul_div_assoc]
      field_simp [hunp_ne, hP_ne]; ring
    rw [hQ_id, norm_div]
    calc ‖(uF - 1) - (uP - 1)‖ / ‖uP‖
        ≤ (CW * ‖W‖ / R + 3 * B / R) / (1 / 2) :=
          div_le_div₀ (by positivity) ((norm_sub_le _ _).trans (add_le_add hwF hwP))
            (by norm_num) huP_lb
      _ = 2 * (CW * ‖W‖ / R + 3 * B / R) := by ring
      _ ≤ ε := hsum_eps
  have hmem_cl : μ₀ ∈ closure (Metric.ball (0 : ℂ) (R ^ 2)) := by
    rw [closure_ball 0 (sq_pos_of_pos hR_pos).ne']
    simpa [Metric.mem_closedBall] using hμ₀_le
  exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ⟨hdiff_sub.differentiableOn, hdiff_sub.continuous.continuousOn⟩ hfront hmem_cl

/-! ### 3. Squared-root $\ell_2$ bounds, `charFun` Hadamard representation, and $q = 0$ witness -/

/-- If $\{n(\rho_n - z_n)\} \in \ell_2$, then $\{\rho_n^2 - z_n^2\} \in \ell_2$ with explicit
quadratic $\ell_2$-norm bound. -/
theorem memℓp_sq_sub_of_memℓp_nat_mul_sub {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hd : Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))) 2) :
    Memℓp (fun n : ℕ+ ↦ (ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 ∧
    ell2SeqNorm (fun n : ℕ+ ↦ (ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) ≤
      (2 + ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ)))) *
        ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))) := by
  let d : ℕ+ → ℂ := fun n ↦ ((n : ℕ) : ℂ) * (ρ n - (asympNode α β n : ℂ))
  let S : ℝ := ell2SeqNorm d
  have hS_nn : 0 ≤ S := ell2SeqNorm_nonneg d
  have hpt : ∀ n : ℕ+, ‖(ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2‖ ≤
      ‖((2 + S : ℝ) : ℂ) * d n‖ := fun n ↦ by
    have hn_pos : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
    have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
    have hid : (ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2 =
        (2 * ((asympNode α β n : ℝ) : ℂ) / ((n : ℕ) : ℂ) +
          d n / ((n : ℕ) : ℂ) ^ 2) * d n := by
      dsimp [d]; field_simp [hn_ne]; ring
    have h1 : ‖2 * ((asympNode α β n : ℝ) : ℂ) / ((n : ℕ) : ℂ)‖ ≤ 2 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_natCast,
        Real.norm_of_nonneg (asympNode_nonneg α β n)]
      exact (div_le_iff₀ (by positivity)).mpr (by linarith [asympNode_le_nat α β n])
    have h2 : ‖d n / ((n : ℕ) : ℂ) ^ 2‖ ≤ S := by
      rw [norm_div, norm_pow, Complex.norm_natCast]
      exact (div_le_self (norm_nonneg _) (by nlinarith)).trans (norm_apply_le_ell2SeqNorm hd n)
    rw [hid, norm_mul, norm_mul ((2 + S : ℝ) : ℂ) (d n), Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans (add_le_add h1 h2)) (norm_nonneg _)
  have hmaj : Memℓp (fun n : ℕ+ ↦ ((2 + S : ℝ) : ℂ) * d n) 2 := hd.const_mul _
  refine ⟨memℓp_of_forall_norm_le hmaj hpt, ?_⟩
  calc ell2SeqNorm (fun n : ℕ+ ↦ (ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2)
      ≤ ell2SeqNorm (fun n : ℕ+ ↦ ((2 + S : ℝ) : ℂ) * d n) :=
        ell2SeqNorm_le_of_forall_norm_le hmaj hpt
    _ = (2 + S) * S := by
        rw [ell2SeqNorm_const_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Difference bound $\|\{\rho_{1,n}^2 - \rho_{2,n}^2\}\|_{\ell_2} \le
(2 + 2r)\,\|\{n(\rho_{1,n} - \rho_{2,n})\}\|_{\ell_2}$ whenever both $\{n(\rho_{j,n} - z_n)\}$
have $\ell_2$ norm at most $r$. -/
theorem ell2SeqNorm_sq_diff_le_of_memℓp_nat_mul_sub {α β : Fin 2} {ρ₁ ρ₂ : ℕ+ → ℂ} {r : ℝ}
    (hr : 0 ≤ r)
    (hd₁ : Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) 2)
    (hd₂ : Memℓp (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) 2)
    (hb₁ : ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) ≤ r)
    (hb₂ : ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) ≤ r) :
    ell2SeqNorm (fun n : ℕ+ ↦ (ρ₁ n) ^ 2 - (ρ₂ n) ^ 2) ≤
      (2 + 2 * r) * ell2SeqNorm (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)) := by
  let diff_d : ℕ+ → ℂ := fun n ↦ ((n : ℕ) : ℂ) * (ρ₁ n - ρ₂ n)
  have hdiff_mem : Memℓp diff_d 2 := by
    have heq : diff_d = (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₁ n - (asympNode α β n : ℂ))) -
        (fun n : ℕ+ ↦ ((n : ℕ) : ℂ) * (ρ₂ n - (asympNode α β n : ℂ))) := by
      ext n; dsimp [diff_d]; ring
    rw [heq]; exact hd₁.sub hd₂
  have hmaj : Memℓp (fun n : ℕ+ ↦ ((2 + 2 * r : ℝ) : ℂ) * diff_d n) 2 := hdiff_mem.const_mul _
  have hpt : ∀ n : ℕ+, ‖(ρ₁ n) ^ 2 - (ρ₂ n) ^ 2‖ ≤ ‖((2 + 2 * r : ℝ) : ℂ) * diff_d n‖ :=
    fun n ↦ by
      have hn_pos : (1 : ℝ) ≤ ((n : ℕ) : ℝ) := by exact_mod_cast n.pos
      have hn_ne : ((n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.ne_zero
      have hid : (ρ₁ n) ^ 2 - (ρ₂ n) ^ 2 =
          ((2 * ((asympNode α β n : ℝ) : ℂ) + (ρ₁ n - (asympNode α β n : ℂ)) +
            (ρ₂ n - (asympNode α β n : ℂ))) / ((n : ℕ) : ℂ)) * diff_d n := by
        dsimp [diff_d]; field_simp [hn_ne]; ring
      have hr₁ : ‖ρ₁ n - (asympNode α β n : ℂ)‖ ≤ r := by
        have h := (norm_apply_le_ell2SeqNorm hd₁ n).trans hb₁
        rw [norm_mul, Complex.norm_natCast] at h
        nlinarith [norm_nonneg (ρ₁ n - (asympNode α β n : ℂ))]
      have hr₂ : ‖ρ₂ n - (asympNode α β n : ℂ)‖ ≤ r := by
        have h := (norm_apply_le_ell2SeqNorm hd₂ n).trans hb₂
        rw [norm_mul, Complex.norm_natCast] at h
        nlinarith [norm_nonneg (ρ₂ n - (asympNode α β n : ℂ))]
      have hfac : ‖(2 * ((asympNode α β n : ℝ) : ℂ) + (ρ₁ n - (asympNode α β n : ℂ)) +
          (ρ₂ n - (asympNode α β n : ℂ))) / ((n : ℕ) : ℂ)‖ ≤ 2 + 2 * r := by
        rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity)]
        have hz : ‖2 * ((asympNode α β n : ℝ) : ℂ)‖ = 2 * asympNode α β n := by
          rw [norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_of_nonneg (asympNode_nonneg α β n)]
        have htri1 := norm_add_le
          (2 * ((asympNode α β n : ℝ) : ℂ) + (ρ₁ n - (asympNode α β n : ℂ)))
          (ρ₂ n - (asympNode α β n : ℂ))
        have htri2 := norm_add_le (2 * ((asympNode α β n : ℝ) : ℂ))
          (ρ₁ n - (asympNode α β n : ℂ))
        rw [hz] at htri2
        nlinarith [asympNode_le_nat α β n]
      rw [hid, norm_mul, norm_mul ((2 + 2 * r : ℝ) : ℂ) (diff_d n), Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hfac (norm_nonneg _)
  calc ell2SeqNorm (fun n : ℕ+ ↦ (ρ₁ n) ^ 2 - (ρ₂ n) ^ 2)
      ≤ ell2SeqNorm (fun n : ℕ+ ↦ ((2 + 2 * r : ℝ) : ℂ) * diff_d n) :=
        ell2SeqNorm_le_of_forall_norm_le hmaj hpt
    _ = (2 + 2 * r) * ell2SeqNorm diff_d := by
        rw [ell2SeqNorm_const_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Every `IsSpectralRootSeq q a α β ρ` satisfies $\{\rho_n^2 - z_n^2\}_{n \in \mathbb{N}_+} \in
\ell_2$. -/
theorem IsSpectralRootSeq.memℓp_sq_sub {q : PotentialL2} {a : ℝ} {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) :
    Memℓp (fun n : ℕ+ ↦ (ρ n) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 :=
  (memℓp_sq_sub_of_memℓp_nat_mul_sub hρ.memℓp_nat_mul_sub).1

/-- Hadamard factorization of `charFun q a α β` for any `IsSpectralRootSeq q a α β ρ`. -/
theorem charFun_eq_canonicalSpecProd_of_isSpectralRootSeq {q : PotentialL2} {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) {α β : Fin 2} {ρ : ℕ+ → ℂ}
    (hρ : IsSpectralRootSeq q a α β ρ) (μ : ℂ) :
    charFun q a α β μ = canonicalSpecProd α β (fun n ↦ (ρ n) ^ 2) μ := by
  obtain ⟨hmult, _⟩ := isSpectralRootSeq_iff.mp hρ
  rw [charFun_eq_charFunFromW q ha α β μ]
  refine charFunFromW_eq_canonicalSpecProd α β (kernelW q a α β)
    (fun hα hβ ↦ by subst hα hβ; exact integral_kernelW_eq_zero ha q) hρ.memℓp_sq_sub
    (fun z ↦ ?_) μ
  have hfun : charFunFromW α β (kernelW q a α β) = charFun q a α β :=
    funext fun w ↦ (charFun_eq_charFunFromW q ha α β w).symm
  rw [hfun, ← algebraicMultiplicity_eq_analyticOrderNatAt q ha α β z, (hmult z).2]

/-- Hadamard factorization of `charFun q a α β` for any `IsSpectrumSeq q a α β Λ`. -/
theorem charFun_eq_canonicalSpecProd_of_isSpectrumSeq {q : PotentialL2} {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) Real.pi) {α β : Fin 2} {Λ : ℕ+ → ℂ}
    (hΛ : IsSpectrumSeq q a α β Λ) (μ : ℂ) :
    charFun q a α β μ = canonicalSpecProd α β Λ μ := by
  obtain ⟨ρ, hρ, hEq⟩ := isSpectrumSeq_iff.mp hΛ
  rw [show Λ = fun n ↦ (ρ n) ^ 2 from funext hEq]
  exact charFun_eq_canonicalSpecProd_of_isSpectralRootSeq ha hρ μ

/-- Explicit spectral root sequence for the unperturbed zero potential $q = 0$. -/
theorem isSpectralRootSeq_zero_potential {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    IsSpectralRootSeq 0 a α β (fun n ↦ (asympNode α β n : ℂ)) := by
  refine isSpectralRootSeq_iff.mpr ⟨fun μ ↦ ?_, 0, zero_memℓp, fun n ↦ by simp⟩
  have h0_mem : Memℓp (fun n : ℕ+ ↦
      ((asympNode α β n : ℝ) : ℂ) ^ 2 - ((asympNode α β n : ℝ) : ℂ) ^ 2) 2 := by
    simp only [sub_self]; exact zero_memℓp
  refine ⟨finite_setOf_eq_of_memℓp h0_mem μ, ?_⟩
  rw [algebraicMultiplicity_eq_analyticOrderNatAt 0 ha α β μ,
    show charFun 0 a α β = canonicalSpecProd α β (fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2) from
      funext fun z ↦ (charFun_zero_potential ha α β z).trans
        (canonicalSpecProd_asympNodes α β z).symm,
    analyticOrderNatAt_canonicalSpecProd h0_mem μ]

/-- Explicit spectrum sequence $\{z_n^2\}_{n \in \mathbb{N}_+}$ for the zero potential $q = 0$. -/
theorem isSpectrumSeq_zero_potential {a : ℝ} (ha : a ∈ Icc (0 : ℝ) Real.pi) (α β : Fin 2) :
    IsSpectrumSeq 0 a α β (fun n ↦ ((asympNode α β n : ℝ) : ℂ) ^ 2) :=
  isSpectrumSeq_iff.mpr
    ⟨fun n ↦ (asympNode α β n : ℂ), isSpectralRootSeq_zero_potential ha α β, fun _ ↦ rfl⟩

end Papers.arxiv_2304_02090
end

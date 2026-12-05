module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. M. Schütz, "Mesoscale mode coupling
   theory for the weakly asymmetric simple exclusion process", arXiv:2306.14825 (v1),
   https://arxiv.org/abs/2306.14825v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14825.MesoscaleMemoryLimits
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gaussian Non-Vacuity Witnesses and Refutation of Printed Proposition 2

This module constructs concrete Gaussian scaling functions verifying joint non-vacuity of
Propositions 1 and 2, and gives an explicit counterexample refuting the literal printed 9-branch
formula (`mTildeDiamondPrinted`) in Proposition 2 (`\label{Prop:2}` / `\label{mbull}`) of Schütz
(`arXiv:2306.14825v1`):

- `gaussianDSF u v = exp (-(u ^ 2 + v ^ 2))` jointly satisfies every hypothesis of `prop_1` and
  `prop_2_repaired` across all valid scaling parameters (`prop_1_gaussian`,
  `prop_2_repaired_gaussian`).
- Exact evaluation `mTildeZero (3/2) 2 gaussianDSF 0 1 = 1 / (2 * √2)` and upper bound
  `mTildeZero (3/2) 2 gaussianDSF 64 0 ≤ (3 + exp (-1)) / (32 * √(2 * π)) < 1 / (2 * √2)`.
- `not_prop_2_printed`: concrete refutation of the literal printed 9-branch claim under all
  hypotheses of Proposition 2 (`z₁ = 3/2, z₂ = 2, χ₁ = 7/4, χ₂ = 2, χ = 1/2, x = 64, y = 1`),
  where `χ₁ < χ₂` yet `(χ₁ - χ) / z₁ = 5/6 > 3/4 = (χ₂ - χ) / z₂`.
- `ewGaussianDSF u v = exp (-v ^ 2)`: exact solution of the Edwards-Wilkinson linear MCT integral
  equation `\label{MCTintEW}` (`sTildeStar_ewGaussian_zero_left`, `sCheckStar_ewGaussian_zero_left`,
  `mTildeStar_ewGaussian_zero_left`, `mCheckStar_ewGaussian_zero_left`).

## Main declarations

- `Papers.arxiv_2306_14825.gaussianDSF`, `Papers.arxiv_2306_14825.prop_1_gaussian`,
  `Papers.arxiv_2306_14825.prop_2_repaired_gaussian`
- `Papers.arxiv_2306_14825.mTildeZero_gaussian_zero_one`,
  `Papers.arxiv_2306_14825.mTildeZero_gaussian_64_zero_le`,
  `Papers.arxiv_2306_14825.not_prop_2_printed`
- `Papers.arxiv_2306_14825.ewGaussianDSF`,
  `Papers.arxiv_2306_14825.sTildeStar_ewGaussian_zero_left`,
  `Papers.arxiv_2306_14825.sCheckStar_ewGaussian_zero_left`,
  `Papers.arxiv_2306_14825.mTildeStar_ewGaussian_zero_left`,
  `Papers.arxiv_2306_14825.mCheckStar_ewGaussian_zero_left`

## Source correspondence

Corresponds to `PSPDEX_Schuetz_arxiv.tex` (`arXiv:2306.14825v1`):
- `\label{Prop:1}`, `\label{mbull}`: non-vacuity and counterexample
- `\label{MCTintEW}`: `ewGaussianDSF`

## Formalization Notes

- Refutes the subcritical branch selection ($\chi < \mathring{\chi}$) in `\label{Prop:2}` /
  `\label{mbull}` (`not_prop_2_printed`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_14825

open MeasureTheory Real Filter
open scoped Topology

/-! ### Two-variable Gaussian test function and non-vacuity of Propositions 1 and 2 -/

section GaussianPropWitness

/-- Gaussian test scaling function $s(u, v) = \exp(-(u^2 + v^2))$. -/
def gaussianDSF (u v : ℝ) : ℝ := Real.exp (-(u ^ 2 + v ^ 2))

/-- Definitional expansion of `gaussianDSF`. -/
theorem gaussianDSF_def (u v : ℝ) : gaussianDSF u v = Real.exp (-(u ^ 2 + v ^ 2)) := by rfl

/-- Normalization $s(0, 0) = 1$ for `gaussianDSF`. -/
@[simp]
theorem gaussianDSF_zero_zero : gaussianDSF 0 0 = 1 := by
  simp [gaussianDSF_def]

/-- Nonnegativity of `gaussianDSF`. -/
theorem gaussianDSF_nonneg (u v : ℝ) : 0 ≤ gaussianDSF u v := by
  rw [gaussianDSF_def]
  exact (Real.exp_pos _).le

/-- Uniform bound $|s(u, v)| \le 1$ for `gaussianDSF`. -/
theorem gaussianDSF_abs_le_one (u v : ℝ) : |gaussianDSF u v| ≤ 1 := by
  rw [gaussianDSF_def, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg (sq_nonneg u) (sq_nonneg v)))

/-- Reflection symmetry $s(-u, -v) = s(u, v)$ for `gaussianDSF`. -/
theorem gaussianDSF_even (u v : ℝ) : gaussianDSF (-u) (-v) = gaussianDSF u v := by
  simp [gaussianDSF_def]

/-- Continuity of `Function.uncurry gaussianDSF`. -/
theorem continuous_gaussianDSF : Continuous (Function.uncurry gaussianDSF) := by
  have h : Function.uncurry gaussianDSF = fun p : ℝ × ℝ ↦ Real.exp (-(p.1 ^ 2 + p.2 ^ 2)) := by
    ext p
    rfl
  rw [h]
  fun_prop

/-- First-coordinate Gaussian decay envelope $|s(u, v)| \le \exp(-|u|^2)$. -/
theorem gaussianDSF_le_exp_neg_sq_left (u v : ℝ) :
    |gaussianDSF u v| ≤ Real.exp (-|u| ^ 2) := by
  rw [gaussianDSF_def, abs_of_pos (Real.exp_pos _), sq_abs]
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg v])

/-- Second-coordinate Gaussian decay envelope $|s(u, v)| \le \exp(-|v|^2)$. -/
theorem gaussianDSF_le_exp_neg_sq_right (u v : ℝ) :
    |gaussianDSF u v| ≤ Real.exp (-|v| ^ 2) := by
  rw [gaussianDSF_def, abs_of_pos (Real.exp_pos _), sq_abs]
  exact Real.exp_le_exp.mpr (by linarith [sq_nonneg u])

private lemma integrableOn_exp_neg_sq_Ioi :
    IntegrableOn (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ioi 0) := by
  simpa using (integrable_exp_neg_mul_sq one_pos).integrableOn

private lemma antitoneOn_exp_neg_sq_Ici :
    AntitoneOn (fun w : ℝ ↦ Real.exp (-w ^ 2)) (Set.Ici 0) := by
  intro a ha b hb hab
  rw [Set.mem_Ici] at ha hb
  exact Real.exp_le_exp.mpr (neg_le_neg (sq_le_sq' (by linarith) hab))

/-- Integrability of $\tau \mapsto \exp(-((x \tau)^{1/z})^2)$ on $(0, \infty)$ for $x > 0$ and
$z > 0$. -/
theorem integrableOn_exp_neg_rpow_sq {x z : ℝ} (hx : 0 < x) (hz : 0 < z) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-((x * τ) ^ (1 / z)) ^ 2)) (Set.Ioi 0) := by
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (0 : ℝ)) (p := 2 / z)
    (b := x ^ (2 / z)) (by norm_num) (div_pos two_pos hz) (Real.rpow_pos_of_pos hx _)
  refine hint.congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  have hpow : ((x * τ) ^ (1 / z)) ^ 2 = x ^ (2 / z) * τ ^ (2 / z) := by
    rw [← Real.rpow_natCast ((x * τ) ^ (1 / z)) 2,
      ← Real.rpow_mul (mul_nonneg hx.le hτpos.le), Nat.cast_ofNat, one_div_mul_eq_div,
      Real.mul_rpow hx.le hτpos.le]
  dsimp only
  rw [Real.rpow_zero, one_mul, hpow, neg_mul]

/-- Integrability of $\tau \mapsto \exp(-((x \tau)^{1/z} / 2)^2) / (x \tau)^{1/z}$ on $(0, \infty)$
for $x > 0$ and $z > 1$. -/
theorem integrableOn_exp_neg_rpow_div {x z : ℝ} (hx : 0 < x) (hz : 1 < z) :
    IntegrableOn (fun τ : ℝ ↦ Real.exp (-((x * τ) ^ (1 / z) / 2) ^ 2) / (x * τ) ^ (1 / z))
      (Set.Ioi 0) := by
  have hz_pos : 0 < z := zero_lt_one.trans hz
  have hs : (-1 : ℝ) < -(1 / z) := by
    rw [neg_lt_neg_iff, div_lt_one hz_pos]
    exact hz
  have hb : 0 < (x ^ (1 / z) / 2) ^ 2 := by positivity
  have hint := integrableOn_rpow_mul_exp_neg_mul_rpow hs (div_pos two_pos hz_pos) hb
  have hint_c := hint.const_mul (x ^ (-(1 / z)))
  refine IntegrableOn.congr_fun hint_c (fun τ hτ ↦ ?_) measurableSet_Ioi
  have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
  have hsq : ((x * τ) ^ (1 / z) / 2) ^ 2 = (x ^ (1 / z) / 2) ^ 2 * τ ^ (2 / z) := by
    rw [Real.mul_rpow hx.le hτpos.le, mul_div_right_comm, mul_pow,
      ← Real.rpow_natCast (τ ^ (1 / z)) 2, ← Real.rpow_mul hτpos.le, Nat.cast_ofNat,
      one_div_mul_eq_div]
  rw [hsq, Real.mul_rpow hx.le hτpos.le, Real.rpow_neg hx.le, Real.rpow_neg hτpos.le, neg_mul]
  field_simp

/-- Joint non-vacuity of Proposition 1 (`prop_1_const`) on `gaussianDSF`. -/
theorem prop_1_gaussian {χ χ₁ χ₂ z₁ z₂ x y : ℝ}
    (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hx : 0 < x) (hy : 0 < y) :
    Tendsto
      (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ) *
        sTildeEps ε χ χ₁ χ₂ z₁ z₂ (fun _ ↦ gaussianDSF) x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (sTildeDiamond χ χ₁ χ₂ z₁ z₂ gaussianDSF x y)) :=
  prop_1_const hz₁ hz₂ hx.le hy.le gaussianDSF_zero_zero continuous_gaussianDSF
    gaussianDSF_abs_le_one
    (b₁ := fun w ↦ Real.exp (-w ^ 2)) (b₂ := fun w ↦ Real.exp (-w ^ 2)) (M := 1)
    gaussianDSF_le_exp_neg_sq_left gaussianDSF_le_exp_neg_sq_right
    (fun _ _ ↦ integrableOn_exp_neg_rpow_sq hx hz₁)
    (fun _ _ ↦ integrableOn_exp_neg_rpow_sq hy hz₂)

/-- Joint non-vacuity of repaired Proposition 2 (`prop_2_repaired_const`) on `gaussianDSF`. -/
theorem prop_2_repaired_gaussian {χ χ₁ χ₂ z₁ z₂ l₁ l₂ x y : ℝ}
    (hz₁ : 1 < z₁) (hz₂ : 1 < z₂) (hl₁ : 0 < l₁) (hl₂ : 0 < l₂) (hx : 0 < x) (hy : 0 < y)
    (hphi : min ((χ₁ - χ) / z₁) ((χ₂ - χ) / z₂) < 1) :
    Tendsto
      (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ + phiRing χ χ₁ χ₂ z₁ z₂) *
        mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ (fun _ ↦ gaussianDSF) x y)
      (𝓝[>] (0 : ℝ)) (𝓝 (mTildeDiamond χ χ₁ χ₂ z₁ z₂ gaussianDSF x y)) :=
  prop_2_repaired_const hz₁ hz₂ hl₁ hl₂ hx hy hphi continuous_gaussianDSF
    gaussianDSF_abs_le_one gaussianDSF_le_exp_neg_sq_left gaussianDSF_le_exp_neg_sq_right
    integrableOn_exp_neg_sq_Ioi integrableOn_exp_neg_sq_Ioi
    (fun _ _ ↦ antitoneOn_exp_neg_sq_Ici) (fun _ _ ↦ antitoneOn_exp_neg_sq_Ici)
    (fun _ _ ↦ integrableOn_exp_neg_rpow_div hx hz₁)
    (fun _ _ ↦ integrableOn_exp_neg_rpow_div hy hz₂)

end GaussianPropWitness

/-! ### Explicit evaluation and refutation of printed Proposition 2 -/

section RefutationPropTwo

/-- Exact evaluation $\tilde{m}_0(0, 1) = \frac{1}{2\sqrt{2}}$ for `gaussianDSF` with
$z_1 = 3/2, z_2 = 2$. -/
theorem mTildeZero_gaussian_zero_one :
    mTildeZero (3 / 2) 2 gaussianDSF 0 1 = 1 / (2 * Real.sqrt 2) := by
  rw [mTildeZero_def]
  have htau :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
        ∫ q : ℝ,
          gaussianDSF (q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (1 * τ) ^ (1 / (2 : ℝ))) *
          gaussianDSF (-q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (1 * τ) ^ (1 / (2 : ℝ)))) =
      Real.sqrt (Real.pi / 2) * Real.sqrt Real.pi := by
    have hcongr :
        (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ,
            gaussianDSF (q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (1 * τ) ^ (1 / (2 : ℝ))) *
            gaussianDSF (-q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (1 * τ) ^ (1 / (2 : ℝ)))) =
        Real.sqrt (Real.pi / 2) *
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ ((1 / 2 : ℝ) - 1) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have h0 : ((0 : ℝ) * τ) ^ (1 / (3 / 2 : ℝ)) = 0 := by
        rw [zero_mul, Real.zero_rpow (by norm_num)]
      have h1 : ((1 : ℝ) * τ) ^ (1 / (2 : ℝ)) = Real.sqrt τ := by
        rw [one_mul, ← Real.sqrt_eq_rpow]
      have hq :
          (∫ q : ℝ,
            gaussianDSF (q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (1 * τ) ^ (1 / (2 : ℝ))) *
            gaussianDSF (-q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (1 * τ) ^ (1 / (2 : ℝ)))) =
          Real.sqrt (Real.pi / (2 * τ)) := by
        have hfun :
            (fun q : ℝ ↦
              gaussianDSF (q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (1 * τ) ^ (1 / (2 : ℝ))) *
              gaussianDSF (-q * (0 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (1 * τ) ^ (1 / (2 : ℝ)))) =
            fun q : ℝ ↦ Real.exp (-(2 * τ) * q ^ 2) := by
          ext q
          rw [h0, h1, gaussianDSF_def, gaussianDSF_def, ← Real.exp_add]
          congr 1
          have hsq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτpos.le
          calc -((q * 0) ^ 2 + (q * Real.sqrt τ) ^ 2) +
                -((-q * 0) ^ 2 + (-q * Real.sqrt τ) ^ 2)
              = -(2 * (Real.sqrt τ ^ 2) * q ^ 2) := by ring
            _ = -(2 * τ) * q ^ 2 := by rw [hsq]; ring
        rw [hfun, integral_gaussian]
      rw [hq]
      have hsqrt_div : Real.sqrt (Real.pi / (2 * τ)) =
          Real.sqrt (Real.pi / 2) * τ ^ ((1 / 2 : ℝ) - 1) := by
        have hdiv : Real.pi / (2 * τ) = (Real.pi / 2) / τ := by ring
        have hpow : τ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt τ)⁻¹ := by
          rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hτpos.le,
            ← Real.sqrt_eq_rpow]
        rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le two_pos.le) τ, hpow, div_eq_mul_inv]
      rw [hsqrt_div]
      ring
    rw [hcongr, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2), Real.Gamma_one_half_eq]
  rw [htau, Real.sqrt_div Real.pi_pos.le 2]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  calc (1 / (2 * Real.pi)) * ((Real.sqrt Real.pi / Real.sqrt 2) * Real.sqrt Real.pi)
      = (1 / (2 * Real.pi)) * ((Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.sqrt 2) := by ring
    _ = (1 / (2 * Real.pi)) * (Real.pi / Real.sqrt 2) := by rw [hpi_sq]
    _ = 1 / (2 * Real.sqrt 2) := by field_simp [hpi_ne]

/-- Upper bound $\tilde{m}_0(64, 0) \le \frac{3 + \mathrm{e}^{-1}}{32 \sqrt{2\pi}}$ for
`gaussianDSF` with $z_1 = 3/2, z_2 = 2$. -/
theorem mTildeZero_gaussian_64_zero_le :
    mTildeZero (3 / 2) 2 gaussianDSF 64 0 ≤
      (3 + Real.exp (-1)) / (32 * Real.sqrt (2 * Real.pi)) := by
  rw [mTildeZero_def]
  have hc_pos : 0 < 1 / (32 * Real.sqrt (2 * Real.pi)) := by positivity
  have h64 : (64 : ℝ) ^ (1 / (3 / 2 : ℝ)) = 16 := by
    rw [show (1 / (3 / 2 : ℝ)) = (2 / 3 : ℝ) by norm_num,
      show (64 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast (4 : ℝ) 3,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hrewrite :
      (1 / (2 * Real.pi)) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ,
            gaussianDSF (q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (0 * τ) ^ (1 / (2 : ℝ))) *
            gaussianDSF (-q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (0 * τ) ^ (1 / (2 : ℝ))) =
      (1 / (32 * Real.sqrt (2 * Real.pi))) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ)) := by
    have hcongr :
        (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ,
            gaussianDSF (q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (0 * τ) ^ (1 / (2 : ℝ))) *
            gaussianDSF (-q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (0 * τ) ^ (1 / (2 : ℝ)))) =
        (Real.sqrt (Real.pi / 2) / 16) *
          ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
      have h0 : ((0 : ℝ) * τ) ^ (1 / (2 : ℝ)) = 0 := by
        rw [zero_mul, Real.zero_rpow (by norm_num)]
      have h64τ : (64 * τ) ^ (1 / (3 / 2 : ℝ)) = 16 * τ ^ (2 / 3 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) hτpos.le, h64]
        norm_num
      let r := 16 * τ ^ (2 / 3 : ℝ)
      have hr_pos : 0 < r := by dsimp [r]; positivity
      have hq :
          (∫ q : ℝ,
            gaussianDSF (q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (0 * τ) ^ (1 / (2 : ℝ))) *
            gaussianDSF (-q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (0 * τ) ^ (1 / (2 : ℝ)))) =
          Real.sqrt (Real.pi / 2) / r := by
        have hfun :
            (fun q : ℝ ↦
              gaussianDSF (q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (q * (0 * τ) ^ (1 / (2 : ℝ))) *
              gaussianDSF (-q * (64 * τ) ^ (1 / (3 / 2 : ℝ))) (-q * (0 * τ) ^ (1 / (2 : ℝ)))) =
            fun q : ℝ ↦ Real.exp (-(2 * r ^ 2) * q ^ 2) := by
          ext q
          rw [h0, h64τ, gaussianDSF_def, gaussianDSF_def, ← Real.exp_add]
          congr 1
          dsimp [r]
          ring
        rw [hfun, integral_gaussian]
        have hdiv : Real.pi / (2 * r ^ 2) = (Real.pi / 2) / r ^ 2 := by ring
        rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le two_pos.le), Real.sqrt_sq hr_pos.le]
      rw [hq]
      have hrpow_inv : (τ ^ (2 / 3 : ℝ))⁻¹ = τ ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_neg hτpos.le]
      dsimp [r]
      rw [div_eq_mul_inv, mul_inv, hrpow_inv]
      ring
    rw [hcongr, ← mul_assoc]
    congr 1
    have hsqrt_pi : Real.sqrt (Real.pi / 2) = Real.sqrt Real.pi / Real.sqrt 2 :=
      Real.sqrt_div Real.pi_pos.le 2
    have hsqrt_2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul two_pos.le Real.pi
    have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
    have hsp_ne : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [hsqrt_pi, hsqrt_2pi]
    calc (1 / (2 * Real.pi)) * ((Real.sqrt Real.pi / Real.sqrt 2) / 16)
        = (1 / (2 * (Real.sqrt Real.pi * Real.sqrt Real.pi))) *
            ((Real.sqrt Real.pi / Real.sqrt 2) / 16) := by rw [hpi_sq]
      _ = 1 / (32 * (Real.sqrt 2 * Real.sqrt Real.pi)) := by
          field_simp [hs2_ne, hsp_ne]; ring
  rw [hrewrite]
  have hint_full : IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) (Set.Ioi 0) := by
    have hg := Real.GammaIntegral_convergent (s := (1 / 3 : ℝ)) (by norm_num)
    exact hg.congr_fun (fun τ _ ↦ by norm_num) measurableSet_Ioi
  have hint_Ioc :
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) (Set.Ioc 0 1) :=
    hint_full.mono_set Set.Ioc_subset_Ioi_self
  have hint_Ioi1 :
      IntegrableOn (fun τ : ℝ ↦ Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) (Set.Ioi 1) :=
    hint_full.mono_set (Set.Ioi_subset_Ioi zero_le_one)
  have hsplit :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) =
        (∫ τ in Set.Ioc (0 : ℝ) 1, Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) +
          ∫ τ in Set.Ioi (1 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ)) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (a := (0 : ℝ)) (b := 1) zero_le_one]
    exact MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_Ioc hint_Ioi1
  have hIoc_le :
      (∫ τ in Set.Ioc (0 : ℝ) 1, Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) ≤ 3 := by
    have hint_rpow : IntegrableOn (fun τ : ℝ ↦ τ ^ (-(2 / 3 : ℝ))) (Set.Ioc 0 1) :=
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one |>.mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    have hmono :
        (∫ τ in Set.Ioc (0 : ℝ) 1, Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) ≤
          ∫ τ in Set.Ioc (0 : ℝ) 1, τ ^ (-(2 / 3 : ℝ)) := by
      refine MeasureTheory.setIntegral_mono_on hint_Ioc hint_rpow measurableSet_Ioc fun τ hτ ↦ ?_
      have hτpos : 0 < τ := hτ.1
      calc Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))
          ≤ 1 * τ ^ (-(2 / 3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hτpos.le))
              (Real.rpow_nonneg hτpos.le _)
        _ = τ ^ (-(2 / 3 : ℝ)) := one_mul _
    have hval : (∫ τ in Set.Ioc (0 : ℝ) 1, τ ^ (-(2 / 3 : ℝ))) = 3 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        _root_.integral_rpow (Or.inl (by norm_num))]
      norm_num
    exact hmono.trans_eq hval
  have hIoi1_le :
      (∫ τ in Set.Ioi (1 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) ≤ Real.exp (-1) := by
    have hmono :
        (∫ τ in Set.Ioi (1 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) ≤
          ∫ τ in Set.Ioi (1 : ℝ), Real.exp (-τ) := by
      refine MeasureTheory.setIntegral_mono_on hint_Ioi1 (integrableOn_exp_neg_Ioi 1)
        measurableSet_Ioi fun τ hτ ↦ ?_
      have hτ_ge : 1 ≤ τ := (Set.mem_Ioi.mp hτ).le
      calc Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))
          ≤ Real.exp (-τ) * 1 :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos hτ_ge (by norm_num))
              (Real.exp_pos _).le
        _ = Real.exp (-τ) := mul_one _
    exact hmono.trans_eq (integral_exp_neg_Ioi 1)
  have htau_le :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))) ≤ 3 + Real.exp (-1) := by
    rw [hsplit]
    exact add_le_add hIoc_le hIoi1_le
  calc (1 / (32 * Real.sqrt (2 * Real.pi))) *
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) * τ ^ (-(2 / 3 : ℝ))
      ≤ (1 / (32 * Real.sqrt (2 * Real.pi))) * (3 + Real.exp (-1)) :=
        mul_le_mul_of_nonneg_left htau_le hc_pos.le
    _ = (3 + Real.exp (-1)) / (32 * Real.sqrt (2 * Real.pi)) := by ring

/-- Strict separation showing $\tilde{m}_0(64, 0) < \tilde{m}_0(0, 1)$ for `gaussianDSF` with
$z_1 = 3/2, z_2 = 2$. -/
theorem mTildeZero_gaussian_64_zero_lt :
    mTildeZero (3 / 2) 2 gaussianDSF 64 0 < mTildeZero (3 / 2) 2 gaussianDSF 0 1 := by
  rw [mTildeZero_gaussian_zero_one]
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hpi_gt : 1 < Real.pi := by linarith [Real.two_le_pi]
  have hsqrt_lt : Real.sqrt 2 < Real.sqrt (2 * Real.pi) :=
    Real.sqrt_lt_sqrt two_pos.le (by linarith)
  have hdenom_pos : 0 < 32 * Real.sqrt (2 * Real.pi) := by positivity
  calc mTildeZero (3 / 2) 2 gaussianDSF 64 0
      ≤ (3 + Real.exp (-1)) / (32 * Real.sqrt (2 * Real.pi)) := mTildeZero_gaussian_64_zero_le
    _ < 4 / (32 * Real.sqrt (2 * Real.pi)) := by gcongr; linarith
    _ = 1 / (8 * Real.sqrt (2 * Real.pi)) := by ring
    _ < 1 / (2 * Real.sqrt 2) := by
        refine one_div_lt_one_div_of_lt (by positivity) ?_
        linarith

/-- **Refutation of printed Proposition 2** (`\label{Prop:2}` / `\label{mbull}`): the literal
printed 9-branch formula `mTildeDiamondPrinted` fails in the subcritical regime
$\chi < \mathring{\chi}$ when $z_1 \neq z_2$, even under every standing and local hypothesis of
Proposition 2 (`z₁ < z₂`, `1 < z₁`, `0 < χ`, `s(0, 0) = 1`, `s ≥ 0`, evenness, and Gaussian
decay). Explicitly, at $(z_1, z_2, \chi_1, \chi_2, \chi, l_1, l_2, x, y) =
(3/2, 2, 7/4, 2, 1/2, 1, 1, 64, 1)$ with `s = gaussianDSF`, one has $\chi_1 < \chi_2$ while
$(\chi_1 - \chi)/z_1 = 5/6 > 3/4 = (\chi_2 - \chi)/z_2$. -/
theorem not_prop_2_printed :
    ¬ ∀ {χ χ₁ χ₂ z₁ z₂ l₁ l₂ x y : ℝ} {s : ℝ → ℝ → ℝ} {sε : ℝ → ℝ → ℝ → ℝ}
        {b₁ b₂ : ℝ → ℝ} {M : ℝ},
        0 < χ → 1 < z₁ → z₁ < z₂ → 0 < l₁ → 0 < l₂ → 0 < x → 0 < y →
        min ((χ₁ - χ) / z₁) ((χ₂ - χ) / z₂) < 1 →
        s 0 0 = 1 → (∀ u v, 0 ≤ s u v) → (∀ u v, s (-u) (-v) = s u v) →
        (∀ ε > 0, Continuous (Function.uncurry (sε ε))) →
        (∀ u v, Tendsto (fun p : ℝ × ℝ × ℝ ↦ sε p.1 p.2.1 p.2.2)
          (𝓝[>] (0 : ℝ) ×ˢ 𝓝 (u, v)) (𝓝 (s u v))) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ M) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₁ |u|) →
        (∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ u v, |sε ε u v| ≤ b₂ |v|) →
        IntegrableOn b₁ (Set.Ioi 0) →
        IntegrableOn b₂ (Set.Ioi 0) →
        (chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ → AntitoneOn b₁ (Set.Ici 0)) →
        (chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ → AntitoneOn b₂ (Set.Ici 0)) →
        (chiRing χ₁ χ₂ < χ → χ₁ ≤ χ₂ →
          IntegrableOn (fun τ ↦ b₁ ((x * τ) ^ (1 / z₁) / 2) / (x * τ) ^ (1 / z₁)) (Set.Ioi 0)) →
        (chiRing χ₁ χ₂ < χ → χ₂ ≤ χ₁ →
          IntegrableOn (fun τ ↦ b₂ ((y * τ) ^ (1 / z₂) / 2) / (y * τ) ^ (1 / z₂)) (Set.Ioi 0)) →
        Tendsto
          (fun ε ↦ ε ^ (thetaRing χ χ₁ χ₂ - χ + phiRing χ χ₁ χ₂ z₁ z₂) *
            mTildeEps ε χ χ₁ χ₂ z₁ z₂ l₁ l₂ sε x y)
          (𝓝[>] (0 : ℝ)) (𝓝 (mTildeDiamondPrinted χ χ₁ χ₂ z₁ z₂ s x y)) := by
  intro h
  have hrep :
      Tendsto
        (fun ε ↦ ε ^ (thetaRing (1 / 2) (7 / 4) 2 - (1 / 2) +
            phiRing (1 / 2) (7 / 4) 2 (3 / 2) 2) *
          mTildeEps ε (1 / 2) (7 / 4) 2 (3 / 2) 2 1 1 (fun _ ↦ gaussianDSF) 64 1)
        (𝓝[>] (0 : ℝ)) (𝓝 (mTildeDiamond (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1)) :=
    prop_2_repaired_gaussian (χ := 1 / 2) (χ₁ := 7 / 4) (χ₂ := 2) (z₁ := 3 / 2) (z₂ := 2)
      (l₁ := 1) (l₂ := 1) (x := 64) (y := 1)
      (by norm_num) (by norm_num) one_pos one_pos (by norm_num) one_pos (by norm_num)
  have hprt :
      Tendsto
        (fun ε ↦ ε ^ (thetaRing (1 / 2) (7 / 4) 2 - (1 / 2) +
            phiRing (1 / 2) (7 / 4) 2 (3 / 2) 2) *
          mTildeEps ε (1 / 2) (7 / 4) 2 (3 / 2) 2 1 1 (fun _ ↦ gaussianDSF) 64 1)
        (𝓝[>] (0 : ℝ))
        (𝓝 (mTildeDiamondPrinted (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1)) := by
    refine h (χ := 1 / 2) (χ₁ := 7 / 4) (χ₂ := 2) (z₁ := 3 / 2) (z₂ := 2)
      (l₁ := 1) (l₂ := 1) (x := 64) (y := 1)
      (s := gaussianDSF) (sε := fun _ ↦ gaussianDSF)
      (b₁ := fun w ↦ Real.exp (-w ^ 2)) (b₂ := fun w ↦ Real.exp (-w ^ 2)) (M := 1)
      (by norm_num) (by norm_num) (by norm_num) one_pos one_pos (by norm_num) one_pos
      (by norm_num) gaussianDSF_zero_zero gaussianDSF_nonneg gaussianDSF_even
      (fun _ _ ↦ continuous_gaussianDSF) ?_
      (Eventually.of_forall fun _ ↦ gaussianDSF_abs_le_one)
      (Eventually.of_forall fun _ ↦ gaussianDSF_le_exp_neg_sq_left)
      (Eventually.of_forall fun _ ↦ gaussianDSF_le_exp_neg_sq_right)
      integrableOn_exp_neg_sq_Ioi integrableOn_exp_neg_sq_Ioi
      (fun _ _ ↦ antitoneOn_exp_neg_sq_Ici) (fun _ _ ↦ antitoneOn_exp_neg_sq_Ici)
      (fun _ _ ↦ integrableOn_exp_neg_rpow_div (by norm_num) (by norm_num))
      (fun _ _ ↦ integrableOn_exp_neg_rpow_div one_pos (by norm_num))
    intro u v
    exact (continuous_gaussianDSF.continuousAt.tendsto (x := (u, v))).comp tendsto_snd
  have heq :
      mTildeDiamond (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1 =
        mTildeDiamondPrinted (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1 :=
    tendsto_nhds_unique hrep hprt
  have hchi : (1 / 2 : ℝ) < chiRing (7 / 4) 2 := by rw [chiRing_def]; norm_num
  have hrep_val :
      mTildeDiamond (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1 =
        mTildeZero (3 / 2) 2 gaussianDSF 0 1 :=
    mTildeDiamond_lt_gt hchi (by norm_num)
  have hprt_val :
      mTildeDiamondPrinted (1 / 2) (7 / 4) 2 (3 / 2) 2 gaussianDSF 64 1 =
        mTildeZero (3 / 2) 2 gaussianDSF 64 0 := by
    rw [mTildeDiamondPrinted_def]
    split_ifs <;> first | rfl | linarith [hchi]
  rw [hrep_val, hprt_val] at heq
  exact mTildeZero_gaussian_64_zero_lt.ne heq.symm

end RefutationPropTwo

/-! ### Edwards-Wilkinson Gaussian scaling function -/

section EWGaussianWitness

/-- Edwards-Wilkinson Gaussian scaling function $s_{\mathrm{EW}}(u, v) = \exp(-v^2)$. -/
def ewGaussianDSF (_u v : ℝ) : ℝ := Real.exp (-v ^ 2)

/-- Definitional expansion of `ewGaussianDSF`. -/
theorem ewGaussianDSF_def (u v : ℝ) : ewGaussianDSF u v = Real.exp (-v ^ 2) := by rfl

/-- Normalization $s_{\mathrm{EW}}(0, 0) = 1$. -/
@[simp]
theorem ewGaussianDSF_zero_zero : ewGaussianDSF 0 0 = 1 := by
  simp [ewGaussianDSF_def]

/-- Nonnegativity of `ewGaussianDSF`. -/
theorem ewGaussianDSF_nonneg (u v : ℝ) : 0 ≤ ewGaussianDSF u v := by
  rw [ewGaussianDSF_def]
  exact (Real.exp_pos _).le

/-- Uniform bound $|s_{\mathrm{EW}}(u, v)| \le 1$. -/
theorem ewGaussianDSF_abs_le_one (u v : ℝ) : |ewGaussianDSF u v| ≤ 1 := by
  rw [ewGaussianDSF_def, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg v))

/-- Reflection symmetry $s_{\mathrm{EW}}(-u, -v) = s_{\mathrm{EW}}(u, v)$. -/
theorem ewGaussianDSF_even (u v : ℝ) : ewGaussianDSF (-u) (-v) = ewGaussianDSF u v := by
  simp [ewGaussianDSF_def]

/-- Continuity of `Function.uncurry ewGaussianDSF`. -/
theorem continuous_ewGaussianDSF : Continuous (Function.uncurry ewGaussianDSF) := by
  have h : Function.uncurry ewGaussianDSF = fun p : ℝ × ℝ ↦ Real.exp (-p.2 ^ 2) := by
    ext p; rfl
  rw [h]
  fun_prop

/-- Exact solution of the Edwards-Wilkinson equation `\label{MCTintEW}`:
$\tilde{s}^\ast(0, y) = (1 + y)^{-1}$ for `ewGaussianDSF` with $z_2 = 2$ and $y \ge 0$. -/
theorem sTildeStar_ewGaussian_zero_left {z₁ y : ℝ} (hy : 0 ≤ y) :
    sTildeStar z₁ 2 ewGaussianDSF 0 y = (1 + y)⁻¹ := by
  rw [sTildeStar_def]
  have hcongr :
      (∫ τ in Set.Ioi (0 : ℝ),
        Real.exp (-τ) * ewGaussianDSF ((0 * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / (2 : ℝ)))) =
      ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-(1 + y) * τ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hsq : ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 = y * τ := by
      rw [← Real.rpow_natCast ((y * τ) ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul (mul_nonneg hy hτpos.le)]
      norm_num
    rw [ewGaussianDSF_def, hsq, ← Real.exp_add]
    congr 1
    ring
  rw [hcongr, integral_exp_mul_Ioi (a := -(1 + y)) (by linarith) 0]
  field_simp [show (1 + y) ≠ 0 by linarith]
  simp

/-- Exact time-integral value $\check{s}^\ast(0, y) = y^{-1}$ for `ewGaussianDSF` with
$z_2 = 2$ and $y > 0$. -/
theorem sCheckStar_ewGaussian_zero_left {z₁ y : ℝ} (hy : 0 < y) :
    sCheckStar z₁ 2 ewGaussianDSF 0 y = y⁻¹ := by
  rw [sCheckStar_def]
  have hcongr :
      (∫ τ in Set.Ioi (0 : ℝ), ewGaussianDSF ((0 * τ) ^ (1 / z₁)) ((y * τ) ^ (1 / (2 : ℝ)))) =
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-y * τ) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    have hτpos : 0 < τ := Set.mem_Ioi.mp hτ
    have hsq : ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 = y * τ := by
      rw [← Real.rpow_natCast ((y * τ) ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul (mul_nonneg hy.le hτpos.le)]
      norm_num
    rw [ewGaussianDSF_def, hsq, neg_mul]
  rw [hcongr, integral_exp_mul_Ioi (a := -y) (neg_lt_zero.mpr hy) 0]
  rw [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Exact evaluation of $\tilde{m}^\ast(0, y)$ for `ewGaussianDSF` with $z_2 = 2$ and $y > 0$. -/
theorem mTildeStar_ewGaussian_zero_left {z₁ y : ℝ} (hy : 0 < y) :
    mTildeStar z₁ 2 ewGaussianDSF 0 y = 1 / (2 * Real.sqrt (y * (y + 2))) := by
  rw [mTildeStar_def]
  have hinner : ∀ {τ : ℝ}, 0 < τ →
      (∫ q : ℝ,
        ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
        ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
      Real.exp (-(y / 2) * τ) * Real.sqrt (Real.pi / (2 * y)) * τ ^ ((1 / 2 : ℝ) - 1) := by
    intro τ hτpos
    have hsq : ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 = y * τ := by
      rw [← Real.rpow_natCast ((y * τ) ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul (mul_nonneg hy.le hτpos.le)]
      norm_num
    have hq_eq :
        (fun q : ℝ ↦
          ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
          ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
        fun q : ℝ ↦ Real.exp (-(y / 2) * τ) * Real.exp (-(2 * y * τ) * (q - 1 / 2) ^ 2) := by
      ext q
      rw [ewGaussianDSF_def, ewGaussianDSF_def, ← Real.exp_add, ← Real.exp_add]
      congr 1
      calc -((q * (y * τ) ^ (1 / (2 : ℝ))) ^ 2) + -(((1 - q) * (y * τ) ^ (1 / (2 : ℝ))) ^ 2)
          = -(q ^ 2 + (1 - q) ^ 2) * ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 := by ring
        _ = -(q ^ 2 + (1 - q) ^ 2) * (y * τ) := by rw [hsq]
        _ = -(y / 2) * τ + -(2 * y * τ) * (q - 1 / 2) ^ 2 := by ring
    rw [hq_eq, MeasureTheory.integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun q ↦ Real.exp (-(2 * y * τ) * q ^ 2)) (1 / 2),
      integral_gaussian]
    have hdiv : Real.pi / (2 * y * τ) = (Real.pi / (2 * y)) / τ := by ring
    have hpow : τ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt τ)⁻¹ := by
      rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hτpos.le,
        ← Real.sqrt_eq_rpow]
    rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le (by linarith)) τ, hpow, div_eq_mul_inv]
    ring
  have houter :
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
        ∫ q : ℝ,
          ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
          ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁))
            ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
      Real.sqrt (Real.pi / (2 * y)) *
        ((1 / (1 + y / 2)) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by
    have hcongr :
        (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-τ) *
          ∫ q : ℝ,
            ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
            ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁))
              ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
        Real.sqrt (Real.pi / (2 * y)) *
          ∫ τ in Set.Ioi (0 : ℝ), τ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + y / 2) * τ)) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
      rw [hinner (Set.mem_Ioi.mp hτ)]
      have hexp : Real.exp (-τ) * Real.exp (-(y / 2) * τ) = Real.exp (-((1 + y / 2) * τ)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      calc Real.exp (-τ) *
            (Real.exp (-(y / 2) * τ) * Real.sqrt (Real.pi / (2 * y)) * τ ^ ((1 / 2 : ℝ) - 1))
          = Real.sqrt (Real.pi / (2 * y)) *
              (τ ^ ((1 / 2 : ℝ) - 1) * (Real.exp (-τ) * Real.exp (-(y / 2) * τ))) := by ring
        _ = Real.sqrt (Real.pi / (2 * y)) *
              (τ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-((1 + y / 2) * τ))) := by rw [hexp]
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1 + y / 2)
        (by norm_num) (by linarith), Real.Gamma_one_half_eq]
  rw [houter]
  have hsqrt_1 : (1 / (1 + y / 2)) ^ (1 / 2 : ℝ) = Real.sqrt 2 / Real.sqrt (y + 2) := by
    rw [← Real.sqrt_eq_rpow, show (1 / (1 + y / 2) : ℝ) = 2 / (y + 2) by field_simp; ring,
      Real.sqrt_div two_pos.le]
  have hsqrt_2 : Real.sqrt (Real.pi / (2 * y)) =
      Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt y) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
  have hsqrt_prod : Real.sqrt y * Real.sqrt (y + 2) = Real.sqrt (y * (y + 2)) :=
    (Real.sqrt_mul hy.le (y + 2)).symm
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [hsqrt_1, hsqrt_2]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsy : Real.sqrt y ≠ 0 := Real.sqrt_ne_zero'.mpr hy
  have hsy2 : Real.sqrt (y + 2) ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (1 / (2 * Real.pi)) *
        (Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt y) *
          (Real.sqrt 2 / Real.sqrt (y + 2) * Real.sqrt Real.pi))
      = (1 / (2 * Real.pi)) *
          ((Real.sqrt Real.pi * Real.sqrt Real.pi) / (Real.sqrt y * Real.sqrt (y + 2))) := by
          field_simp [hs2, hsy, hsy2]
    _ = (1 / (2 * Real.pi)) * (Real.pi / Real.sqrt (y * (y + 2))) := by
          rw [hpi_sq, hsqrt_prod]
    _ = 1 / (2 * Real.sqrt (y * (y + 2))) := by field_simp [hpi_ne]

/-- Exact evaluation $\check{m}^\ast(0, y) = \frac{1}{2y}$ for `ewGaussianDSF` with $z_2 = 2$ and
$y > 0$. -/
theorem mCheckStar_ewGaussian_zero_left {z₁ y : ℝ} (hy : 0 < y) :
    mCheckStar z₁ 2 ewGaussianDSF 0 y = 1 / (2 * y) := by
  rw [mCheckStar_def]
  have hinner : ∀ {τ : ℝ}, 0 < τ →
      (∫ q : ℝ,
        ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
        ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
      Real.sqrt (Real.pi / (2 * y)) * (τ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(y / 2 * τ))) := by
    intro τ hτpos
    have hsq : ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 = y * τ := by
      rw [← Real.rpow_natCast ((y * τ) ^ (1 / (2 : ℝ))) 2,
        ← Real.rpow_mul (mul_nonneg hy.le hτpos.le)]
      norm_num
    have hq_eq :
        (fun q : ℝ ↦
          ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
          ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁)) ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
        fun q : ℝ ↦ Real.exp (-(y / 2 * τ)) * Real.exp (-(2 * y * τ) * (q - 1 / 2) ^ 2) := by
      ext q
      rw [ewGaussianDSF_def, ewGaussianDSF_def, ← Real.exp_add, ← Real.exp_add]
      congr 1
      calc -((q * (y * τ) ^ (1 / (2 : ℝ))) ^ 2) + -(((1 - q) * (y * τ) ^ (1 / (2 : ℝ))) ^ 2)
          = -(q ^ 2 + (1 - q) ^ 2) * ((y * τ) ^ (1 / (2 : ℝ))) ^ 2 := by ring
        _ = -(q ^ 2 + (1 - q) ^ 2) * (y * τ) := by rw [hsq]
        _ = -(y / 2 * τ) + -(2 * y * τ) * (q - 1 / 2) ^ 2 := by ring
    rw [hq_eq, MeasureTheory.integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun q ↦ Real.exp (-(2 * y * τ) * q ^ 2)) (1 / 2),
      integral_gaussian]
    have hdiv : Real.pi / (2 * y * τ) = (Real.pi / (2 * y)) / τ := by ring
    have hpow : τ ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt τ)⁻¹ := by
      rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hτpos.le,
        ← Real.sqrt_eq_rpow]
    rw [hdiv, Real.sqrt_div (div_nonneg Real.pi_pos.le (by linarith)) τ, hpow, div_eq_mul_inv]
    ring
  have houter :
      (∫ τ in Set.Ioi (0 : ℝ),
        ∫ q : ℝ,
          ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
          ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁))
            ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
      Real.sqrt (Real.pi / (2 * y)) * ((1 / (y / 2)) ^ (1 / 2 : ℝ) * Real.sqrt Real.pi) := by
    have hcongr :
        (∫ τ in Set.Ioi (0 : ℝ),
          ∫ q : ℝ,
            ewGaussianDSF (q * (0 * τ) ^ (1 / z₁)) (q * (y * τ) ^ (1 / (2 : ℝ))) *
            ewGaussianDSF ((1 - q) * (0 * τ) ^ (1 / z₁))
              ((1 - q) * (y * τ) ^ (1 / (2 : ℝ)))) =
        Real.sqrt (Real.pi / (2 * y)) *
          ∫ τ in Set.Ioi (0 : ℝ), τ ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(y / 2 * τ)) := by
      rw [← MeasureTheory.integral_const_mul]
      exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦
        hinner (Set.mem_Ioi.mp hτ)
    rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := y / 2)
        (by norm_num) (by linarith), Real.Gamma_one_half_eq]
  rw [houter]
  have hsqrt_1 : (1 / (y / 2)) ^ (1 / 2 : ℝ) = Real.sqrt 2 / Real.sqrt y := by
    rw [← Real.sqrt_eq_rpow, show (1 / (y / 2) : ℝ) = 2 / y by field_simp,
      Real.sqrt_div two_pos.le]
  have hsqrt_2 : Real.sqrt (Real.pi / (2 * y)) =
      Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt y) := by
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul two_pos.le]
  have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  have hy_sq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  rw [hsqrt_1, hsqrt_2]
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hsy : Real.sqrt y ≠ 0 := Real.sqrt_ne_zero'.mpr hy
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc (1 / (2 * Real.pi)) *
        (Real.sqrt Real.pi / (Real.sqrt 2 * Real.sqrt y) *
          (Real.sqrt 2 / Real.sqrt y * Real.sqrt Real.pi))
      = (1 / (2 * Real.pi)) *
          ((Real.sqrt Real.pi * Real.sqrt Real.pi) / (Real.sqrt y * Real.sqrt y)) := by
          field_simp [hs2, hsy]
    _ = (1 / (2 * Real.pi)) * (Real.pi / y) := by rw [hpi_sq, hy_sq]
    _ = 1 / (2 * y) := by field_simp [hpi_ne]

end EWGaussianWitness

end Papers.arxiv_2306_14825

end

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.BinaryCascadeOperators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Symmetry, `tanh` Lower Bound, and Asymptotic Bounds for `r = 1` (`d = 1`) Binary Overlap

Under standard Lean axioms, this module establishes the exact symmetry, monotonicity, `tanh`
lower bound, strict positivity, and small/large-exponent asymptotic bounds for the `r = 1`
(`d = 1`) single-coordinate binary operator `phiOpBin` and overlap `ovlpPFormula` in Stojnic
(*Studying Hopfield models via fully lifted random duality theory*, `arXiv:2312.00071v1`):

- `zetaBinSeq_r1_neg` and `phiOpBin_r1_neg`: parity symmetry of `zetaBinSeq 1` and oddness of
  `phiOpBin 1 ... h barXOpt` under `h ↦ -h`;
- `phiOpBin_r1_nonneg` and `phiOpBin_r1_ge_tanh`: nonnegativity and pointwise `tanh(c₂ h)` lower
  bound for `h ≥ 0` via Gaussian sign-pairing;
- `zero_lt_ovlpPFormula_r2`: strict positivity `0 < ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0`
  for `0 < q₂ < 1` and `0 < c₂`;
- `one_sub_ovlpPFormula_r2_le`: `O(1 / (c₂ √q₂))` upper bound on `1 - ovlpPFormula` via
  `1 - tanh²(A z) = 4 e^{2 A z} / (e^{2 A z} + 1)²`;
- `one_sub_ovlpPFormula_r2_ge`: strict upper bound `ovlpPFormula < 1` and quantitative lower bound
  `min 1 (√(1 - q₂) / √q₂) / 1000 ≤ 1 - ovlpPFormula` when `c₂ √(1 - q₂) ≤ 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Explicit `r = 1` (`d = 1`) formulas, Gaussian pairing, and `h ↦ -h` parity -/

private lemma sflCk_r1_zero (q₂ : ℝ) : sflCk ![1, q₂, 0] (0 : Fin 2) = √(1 - q₂) := by
  rw [show sflCk ![1, q₂, 0] (0 : Fin 2) =
      √((![1, q₂, 0] : Fin 3 → ℝ) (0 : Fin 2).castSucc -
        (![1, q₂, 0] : Fin 3 → ℝ) (0 : Fin 2).succ) from
    ProbabilityTheory.sflRdtC_def _ _]
  simp

private lemma sflCk_r1_one (q₂ : ℝ) : sflCk ![1, q₂, 0] (1 : Fin 2) = √q₂ := by
  rw [show sflCk ![1, q₂, 0] (1 : Fin 2) =
      √((![1, q₂, 0] : Fin 3 → ℝ) (1 : Fin 2).castSucc -
        (![1, q₂, 0] : Fin 3 → ℝ) (1 : Fin 2).succ) from
    ProbabilityTheory.sflRdtC_def _ _]
  simp

private lemma barXOpt_neg (u : ℝ) : barXOpt (-u) = -barXOpt u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · simp [barXOpt_def, sign_neg hu, sign_pos (neg_pos.mpr hu)]
  · simp [barXOpt_def]
  · simp [barXOpt_def, sign_pos hu, sign_neg (neg_neg_of_pos hu)]

private lemma barXOpt_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ barXOpt u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [barXOpt_def]
  · simp [barXOpt_def, sign_pos hpos]

private lemma zetaBinSeq_r1_eq (q₂ c₂ h : ℝ) :
    zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h =
      ∫ z : ℝ, Real.exp (c₂ * |h + √(1 - q₂) * z|) ∂(gaussianReal 0 1) := by
  rw [zetaBinSeq_succ]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [zetaBinSeq_zero]
  have hck : sflCk ![1, q₂, 0] (Fin.last 0).castSucc = √(1 - q₂) := sflCk_r1_zero q₂
  have hc0 : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.castSucc 0) = 1 := rfl
  have hc1 : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.last 0).succ.castSucc = c₂ := rfl
  have hc0' : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.last 0).castSucc.castSucc = 1 := rfl
  rw [hck, hc0, hc1, hc0', one_mul, div_one, ← Real.exp_mul, mul_comm]

private lemma integrable_exp_mul_abs_affine (c₂ h a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|)) (gaussianReal 0 1) := by
  refine ((integrable_exp_mul_abs_gaussianReal (|c₂| * |a|)).const_mul
    (Real.exp (|c₂| * |h|))).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : c₂ * |h + a * z| ≤ |c₂| * |h + a * z| :=
    mul_le_mul_of_nonneg_right (le_abs_self c₂) (abs_nonneg _)
  have h2 : |h + a * z| ≤ |h| + |a| * |z| :=
    (abs_add_le h (a * z)).trans_eq (by rw [abs_mul])
  nlinarith [abs_nonneg c₂]

private lemma zetaBinSeq_r1_pos (q₂ c₂ h : ℝ) :
    0 < zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h := by
  rw [zetaBinSeq_r1_eq]
  have hint := integrable_exp_mul_abs_affine c₂ h (√(1 - q₂))
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hint,
    show Function.support (fun z : ℝ ↦ Real.exp (c₂ * |h + √(1 - q₂) * z|)) = Set.univ from by
      ext z; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

private lemma phiOpBin_r1_eq (q₂ c₂ h : ℝ) :
    phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt =
      (∫ z : ℝ, Real.exp (c₂ * |h + √(1 - q₂) * z|) *
          barXOpt (h + √(1 - q₂) * z) ∂(gaussianReal 0 1)) /
        zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h := by
  rw [phiOpBin_succ, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [phiOpBin_zero, zetaBinSeq_zero]
  have hck : sflCk ![1, q₂, 0] (Fin.last 0).castSucc = √(1 - q₂) := sflCk_r1_zero q₂
  have hc0 : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.castSucc 0) = 1 := rfl
  have hc1 : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.last 0).succ.castSucc = c₂ := rfl
  have hc0' : (![1, c₂, 0] : Fin 3 → ℝ) (Fin.last 0).castSucc.castSucc = 1 := rfl
  rw [hck, hc0, hc1, hc0', one_mul, div_one, ← Real.exp_mul,
    mul_comm |h + √(1 - q₂) * z| c₂, div_mul_eq_mul_div]

private lemma integrable_exp_mul_abs_mul_barXOpt (c₂ h a : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z))
      (gaussianReal 0 1) := by
  have haesm : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z)) (gaussianReal 0 1) :=
    ((Real.continuous_exp.measurable.comp (by fun_prop)).mul
      (measurable_barXOpt.comp (by fun_prop))).aestronglyMeasurable
  refine (integrable_exp_mul_abs_affine c₂ h a).mono' haesm (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_barXOpt_le_one _) (Real.exp_pos _).le

private lemma integrable_neg_gaussianReal {F : ℝ → ℝ} (hF : Integrable F (gaussianReal 0 1)) :
    Integrable (fun z : ℝ ↦ F (-z)) (gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hF_map : Integrable F ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rwa [hmap]
  exact (integrable_map_measure hF_map.aestronglyMeasurable (by fun_prop)).mp hF_map

private lemma gaussianReal_pair_integral {F : ℝ → ℝ} (hF : Integrable F (gaussianReal 0 1)) :
    ∫ z : ℝ, F z ∂(gaussianReal 0 1) =
      (1 / 2 : ℝ) * ∫ z : ℝ, (F z + F (-z)) ∂(gaussianReal 0 1) := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  have hF_neg_int := integrable_neg_gaussianReal hF
  have hF_map : Integrable F ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rwa [hmap]
  have hF_neg_eq : ∫ z : ℝ, F (-z) ∂(gaussianReal 0 1) = ∫ z : ℝ, F z ∂(gaussianReal 0 1) := by
    calc ∫ z : ℝ, F (-z) ∂(gaussianReal 0 1)
        = ∫ z : ℝ, F z ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) :=
          (integral_map (by fun_prop) hF_map.aestronglyMeasurable).symm
      _ = ∫ z : ℝ, F z ∂(gaussianReal 0 1) := by rw [hmap]
  rw [integral_add hF hF_neg_int, hF_neg_eq]
  ring

/-- Even parity of the `r = 1` binary partition function `zetaBinSeq 1 ... h` under `h ↦ -h`. -/
theorem zetaBinSeq_r1_neg (q₂ c₂ h : ℝ) :
    zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] (-h) = zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  rw [zetaBinSeq_r1_eq, zetaBinSeq_r1_eq]
  calc ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * z|) ∂(gaussianReal 0 1)
      = ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * z|)
          ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rw [hmap]
    _ = ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * (-z)|) ∂(gaussianReal 0 1) :=
        integral_map (by fun_prop) (by fun_prop)
    _ = ∫ z : ℝ, Real.exp (c₂ * |h + √(1 - q₂) * z|) ∂(gaussianReal 0 1) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [show -h + √(1 - q₂) * (-z) = -(h + √(1 - q₂) * z) from by ring, abs_neg]

/-- Odd parity of `phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt` under `h ↦ -h`. -/
theorem phiOpBin_r1_neg (q₂ c₂ h : ℝ) :
    phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (-h) barXOpt =
      -phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt := by
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
    simpa using ProbabilityTheory.gaussianReal_map_neg (μ := 0) (v := 1)
  rw [phiOpBin_r1_eq, phiOpBin_r1_eq, zetaBinSeq_r1_neg, ← neg_div]
  congr 1
  have haesm : AEStronglyMeasurable
      (fun z : ℝ ↦ Real.exp (c₂ * |-h + √(1 - q₂) * z|) * barXOpt (-h + √(1 - q₂) * z))
      ((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) :=
    ((Real.continuous_exp.measurable.comp (by fun_prop)).mul
      (measurable_barXOpt.comp (by fun_prop))).aestronglyMeasurable
  calc ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * z|) * barXOpt (-h + √(1 - q₂) * z)
          ∂(gaussianReal 0 1)
      = ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * z|) * barXOpt (-h + √(1 - q₂) * z)
          ∂((gaussianReal 0 1).map (fun x : ℝ ↦ -x)) := by rw [hmap]
    _ = ∫ z : ℝ, Real.exp (c₂ * |-h + √(1 - q₂) * (-z)|) *
          barXOpt (-h + √(1 - q₂) * (-z)) ∂(gaussianReal 0 1) :=
        integral_map (by fun_prop) haesm
    _ = ∫ z : ℝ, -(Real.exp (c₂ * |h + √(1 - q₂) * z|) * barXOpt (h + √(1 - q₂) * z))
          ∂(gaussianReal 0 1) := by
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [show -h + √(1 - q₂) * (-z) = -(h + √(1 - q₂) * z) from by ring, abs_neg,
          barXOpt_neg, mul_neg]
    _ = -(∫ z : ℝ, Real.exp (c₂ * |h + √(1 - q₂) * z|) *
          barXOpt (h + √(1 - q₂) * z) ∂(gaussianReal 0 1)) := integral_neg _

/-! ### 2. Nonnegativity and `tanh` lower bound (`phiOpBin_r1_nonneg`, `phiOpBin_r1_ge_tanh`) -/

private lemma paired_exp_barXOpt_nonneg {c₂ u₁ u₂ : ℝ} (hc₂ : 0 ≤ c₂) (hu : 0 ≤ u₁ + u₂) :
    0 ≤ Real.exp (c₂ * |u₁|) * barXOpt u₁ + Real.exp (c₂ * |u₂|) * barXOpt u₂ := by
  rcases lt_or_ge u₁ 0 with hu1 | hu1 <;> rcases lt_or_ge u₂ 0 with hu2 | hu2
  · linarith
  · have hu2_pos : 0 < u₂ := by linarith
    have habs : |u₁| ≤ |u₂| := by rw [abs_of_neg hu1, abs_of_pos hu2_pos]; linarith
    have hexp : Real.exp (c₂ * |u₁|) ≤ Real.exp (c₂ * |u₂|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hc₂)
    simp only [barXOpt_def, sign_neg hu1, sign_pos hu2_pos, SignType.coe_neg, SignType.coe_one]
    linarith
  · have hu1_pos : 0 < u₁ := by linarith
    have habs : |u₂| ≤ |u₁| := by rw [abs_of_neg hu2, abs_of_pos hu1_pos]; linarith
    have hexp : Real.exp (c₂ * |u₂|) ≤ Real.exp (c₂ * |u₁|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hc₂)
    simp only [barXOpt_def, sign_pos hu1_pos, sign_neg hu2, SignType.coe_one, SignType.coe_neg]
    linarith
  · exact add_nonneg (mul_nonneg (Real.exp_pos _).le (barXOpt_nonneg hu1))
      (mul_nonneg (Real.exp_pos _).le (barXOpt_nonneg hu2))

/-- Nonnegativity of `phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt` for `0 ≤ c₂` and `0 ≤ h`. -/
theorem phiOpBin_r1_nonneg {q₂ c₂ h : ℝ} (hc₂ : 0 ≤ c₂) (hh : 0 ≤ h) :
    0 ≤ phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt := by
  rw [phiOpBin_r1_eq]
  refine div_nonneg ?_ (zetaBinSeq_r1_pos q₂ c₂ h).le
  rw [gaussianReal_pair_integral (integrable_exp_mul_abs_mul_barXOpt c₂ h (√(1 - q₂)))]
  refine mul_nonneg (by norm_num) (integral_nonneg fun z ↦ ?_)
  have hsum : 0 ≤ (h + √(1 - q₂) * z) + (h + √(1 - q₂) * (-z)) := by linarith
  exact paired_exp_barXOpt_nonneg hc₂ hsum

private lemma paired_exp_tanh_ineq {c₂ h u₁ u₂ : ℝ} (hh : 0 ≤ h) (hsum : u₁ + u₂ = 2 * h) :
    Real.exp (2 * c₂ * h) *
        (Real.exp (c₂ * |u₁|) * (1 - barXOpt u₁) + Real.exp (c₂ * |u₂|) * (1 - barXOpt u₂)) ≤
      Real.exp (c₂ * |u₁|) * (1 + barXOpt u₁) + Real.exp (c₂ * |u₂|) * (1 + barXOpt u₂) := by
  rcases lt_trichotomy u₁ 0 with hu1 | rfl | hu1 <;>
    rcases lt_trichotomy u₂ 0 with hu2 | rfl | hu2
  · linarith
  · linarith
  · simp only [barXOpt_def, sign_neg hu1, sign_pos hu2, SignType.coe_neg, SignType.coe_one]
    have hpow : Real.exp (2 * c₂ * h) * Real.exp (c₂ * |u₁|) = Real.exp (c₂ * |u₂|) := by
      rw [← Real.exp_add, abs_of_neg hu1, abs_of_pos hu2]
      congr 1
      calc 2 * c₂ * h + c₂ * (-u₁) = c₂ * (2 * h - u₁) := by ring
        _ = c₂ * u₂ := by rw [← hsum]; ring
    exact le_of_eq (calc Real.exp (2 * c₂ * h) *
          (Real.exp (c₂ * |u₁|) * (1 - -1) + Real.exp (c₂ * |u₂|) * (1 - 1))
        = 2 * (Real.exp (2 * c₂ * h) * Real.exp (c₂ * |u₁|)) := by ring
      _ = 2 * Real.exp (c₂ * |u₂|) := by rw [hpow]
      _ = Real.exp (c₂ * |u₁|) * (1 + -1) + Real.exp (c₂ * |u₂|) * (1 + 1) := by ring)
  · linarith
  · have hh0 : h = 0 := by linarith
    subst hh0
    simp [barXOpt_def]
  · simp only [barXOpt_def, sign_zero, sign_pos hu2, SignType.coe_zero, SignType.coe_one,
      abs_zero, mul_zero, Real.exp_zero, sub_zero, mul_one, sub_self, add_zero]
    have hu2_eq : u₂ = 2 * h := by linarith
    rw [abs_of_pos hu2, hu2_eq, show c₂ * (2 * h) = 2 * c₂ * h by ring]
    linarith [Real.exp_pos (2 * c₂ * h)]
  · simp only [barXOpt_def, sign_pos hu1, sign_neg hu2, SignType.coe_one, SignType.coe_neg]
    have hpow : Real.exp (2 * c₂ * h) * Real.exp (c₂ * |u₂|) = Real.exp (c₂ * |u₁|) := by
      rw [← Real.exp_add, abs_of_pos hu1, abs_of_neg hu2]
      congr 1
      calc 2 * c₂ * h + c₂ * (-u₂) = c₂ * (2 * h - u₂) := by ring
        _ = c₂ * u₁ := by rw [← hsum]; ring
    exact le_of_eq (calc Real.exp (2 * c₂ * h) *
          (Real.exp (c₂ * |u₁|) * (1 - 1) + Real.exp (c₂ * |u₂|) * (1 - -1))
        = 2 * (Real.exp (2 * c₂ * h) * Real.exp (c₂ * |u₂|)) := by ring
      _ = 2 * Real.exp (c₂ * |u₁|) := by rw [hpow]
      _ = Real.exp (c₂ * |u₁|) * (1 + 1) + Real.exp (c₂ * |u₂|) * (1 + -1) := by ring)
  · simp only [barXOpt_def, sign_pos hu1, sign_zero, SignType.coe_one, SignType.coe_zero,
      abs_zero, mul_zero, Real.exp_zero, sub_self, mul_zero, zero_add, sub_zero, mul_one,
      add_zero]
    have hu1_eq : u₁ = 2 * h := by linarith
    rw [abs_of_pos hu1, hu1_eq, show c₂ * (2 * h) = 2 * c₂ * h by ring]
    linarith [Real.exp_pos (2 * c₂ * h)]
  · simp only [barXOpt_def, sign_pos hu1, sign_pos hu2, SignType.coe_one, sub_self, mul_zero,
      add_zero]
    positivity

/-- Lower bound `tanh(c₂ h) ≤ phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt` for `0 ≤ h`. -/
theorem phiOpBin_r1_ge_tanh {q₂ c₂ h : ℝ} (hh : 0 ≤ h) :
    (Real.exp (2 * c₂ * h) - 1) / (Real.exp (2 * c₂ * h) + 1) ≤
      phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt := by
  rw [phiOpBin_r1_eq, div_le_div_iff₀ (by positivity) (zetaBinSeq_r1_pos q₂ c₂ h)]
  set a : ℝ := √(1 - q₂)
  set Z : ℝ := zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h
  set N : ℝ :=
    ∫ z : ℝ, Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z) ∂(gaussianReal 0 1)
  have hintZ : Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_affine c₂ h a
  have hintN : Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z))
      (gaussianReal 0 1) := integrable_exp_mul_abs_mul_barXOpt c₂ h a
  let FL : ℝ → ℝ := fun z ↦
    Real.exp (2 * c₂ * h) * (Real.exp (c₂ * |h + a * z|) * (1 - barXOpt (h + a * z)))
  let FR : ℝ → ℝ := fun z ↦ Real.exp (c₂ * |h + a * z|) * (1 + barXOpt (h + a * z))
  have hintL : Integrable FL (gaussianReal 0 1) := by
    have heq : FL = fun z ↦ Real.exp (2 * c₂ * h) * (Real.exp (c₂ * |h + a * z|) -
        Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z)) := by
      ext z; dsimp only [FL]; ring
    rw [heq]
    exact (hintZ.sub hintN).const_mul _
  have hintR : Integrable FR (gaussianReal 0 1) := by
    have heq : FR = fun z ↦ Real.exp (c₂ * |h + a * z|) +
        Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z) := by
      ext z; dsimp only [FR]; ring
    rw [heq]
    exact hintZ.add hintN
  have hZL : Real.exp (2 * c₂ * h) * (Z - N) = ∫ z : ℝ, FL z ∂(gaussianReal 0 1) := by
    dsimp only [Z, N, FL]
    rw [zetaBinSeq_r1_eq, ← integral_sub hintZ hintN, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring
  have hZR : Z + N = ∫ z : ℝ, FR z ∂(gaussianReal 0 1) := by
    dsimp only [Z, N, FR]
    rw [zetaBinSeq_r1_eq, ← integral_add hintZ hintN]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    ring
  have hmain : Real.exp (2 * c₂ * h) * (Z - N) ≤ Z + N := by
    rw [hZL, hZR, gaussianReal_pair_integral hintL, gaussianReal_pair_integral hintR]
    refine mul_le_mul_of_nonneg_left (integral_mono
      (hintL.add (integrable_neg_gaussianReal hintL))
      (hintR.add (integrable_neg_gaussianReal hintR)) fun z ↦ ?_) (by norm_num)
    dsimp only [FL, FR]
    rw [← mul_add]
    exact paired_exp_tanh_ineq hh (by ring)
  linarith

/-! ### 3. Overlap positivity and upper/lower asymptotic bounds (`zero_lt`, `le`, `ge`) -/

private lemma ovlpPFormula_r2_eq (q₂ c₂ : ℝ) :
    ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 =
      ∫ z : ℝ, (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt) ^ 2
        ∂(gaussianReal 0 1) := by
  rw [ovlpPFormula_def]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have h0 : (0 : Fin 1) = Fin.last 0 := rfl
  rw [h0, ovlpPKernel_last, show sflCk ![1, q₂, 0] (Fin.last 1) = √q₂ from sflCk_r1_one q₂]

private lemma phiOpBin_r1_meas_abs_le {q₂ c₂ : ℝ} (hc₂ : 0 < c₂) :
    Measurable (fun h ↦ phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt) ∧
      ∀ h, |phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt| ≤ 1 := by
  have hmb := phiOpBin_meas_bounds 1 ![1, q₂, 0] ![1, c₂, 0] zero_lt_one
    (fun k ↦ by fin_cases k; exact hc₂) measurable_barXOpt
    (fun x ↦ abs_le.mp (abs_barXOpt_le_one x))
  exact ⟨hmb.1, fun h ↦ abs_le.mpr (hmb.2 h)⟩

private lemma integrable_one_sub_phiOpBin_sq {q₂ c₂ : ℝ} (hc₂ : 0 < c₂) :
    Integrable (fun z : ℝ ↦ 1 - (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt) ^ 2)
      (gaussianReal 0 1) := by
  obtain ⟨hm, hbd⟩ := phiOpBin_r1_meas_abs_le (q₂ := q₂) hc₂
  refine (integrable_const (1 : ℝ)).mono'
    ((measurable_const.sub ((hm.comp (by fun_prop)).pow_const 2)).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ ?_)
  have hsq : (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt) ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [hbd (√q₂ * z), abs_nonneg (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt)]
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hsq)]
  linarith [sq_nonneg (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt)]

/-- Strict positivity of the `r = 2` overlap `ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0` for
`0 < q₂` and `0 < c₂`. -/
theorem zero_lt_ovlpPFormula_r2 {q₂ c₂ : ℝ} (hq0 : 0 < q₂) (hc₂ : 0 < c₂) :
    0 < ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 := by
  rw [ovlpPFormula_r2_eq]
  obtain ⟨hm, hbd⟩ := phiOpBin_r1_meas_abs_le (q₂ := q₂) hc₂
  let f : ℝ → ℝ := fun z ↦ (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt) ^ 2
  have hint : Integrable f (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono'
      (((hm.comp (by fun_prop)).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hbd (√q₂ * z), abs_nonneg (phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt)]
  have hpos_of_pos {z : ℝ} (hz : 0 < z) :
      0 < phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt := by
    have hbz : 0 < √q₂ * z := mul_pos (Real.sqrt_pos.mpr hq0) hz
    have hge := phiOpBin_r1_ge_tanh (q₂ := q₂) (c₂ := c₂) hbz.le
    have hexp_gt : 1 < Real.exp (2 * c₂ * (√q₂ * z)) := Real.one_lt_exp_iff.mpr (by positivity)
    exact lt_of_lt_of_le (div_pos (sub_pos.mpr hexp_gt) (by positivity)) hge
  have hsupp : Function.support f = {(0 : ℝ)}ᶜ := by
    ext z
    simp only [Function.mem_support, ne_eq, Set.mem_compl_iff, Set.mem_singleton_iff, f]
    constructor
    · intro hne hz0
      subst hz0
      have h0 := phiOpBin_r1_neg q₂ c₂ 0
      rw [neg_zero] at h0
      have hzero : phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] 0 barXOpt = 0 := by linarith
      apply hne
      rw [mul_zero, hzero]
      norm_num
    · intro hzne
      rcases lt_or_gt_of_ne hzne with hz_neg | hz_pos
      · have hneg : phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * z) barXOpt =
            -phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] (√q₂ * (-z)) barXOpt := by
          rw [← phiOpBin_r1_neg]; congr 1; ring
        rw [hneg, neg_sq]
        exact (sq_pos_of_pos (hpos_of_pos (neg_pos.mpr hz_neg))).ne'
      · exact (sq_pos_of_pos (hpos_of_pos hz_pos)).ne'
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ sq_nonneg _) hint, hsupp]
  have hsing : gaussianReal (0 : ℝ) 1 {(0 : ℝ)} = 0 := by
    have : NullSingletonClass (gaussianReal (0 : ℝ) 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal one_ne_zero
    exact measure_singleton 0
  rw [measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), measure_univ, hsing,
    tsub_zero]
  exact zero_lt_one

/-- Upper bound `1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 ≤ 2 / (√(2 * π) * c₂ * √q₂)`
and `≤ 4 / (5 * c₂ * √q₂)` for `0 < q₂` and `0 < c₂`. -/
theorem one_sub_ovlpPFormula_r2_le {q₂ c₂ : ℝ} (hq0 : 0 < q₂) (hc₂ : 0 < c₂) :
    1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 ≤ 2 / (√(2 * π) * c₂ * √q₂) ∧
      1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 ≤ 4 / (5 * c₂ * √q₂) := by
  obtain ⟨hm, hbd⟩ := phiOpBin_r1_meas_abs_le (q₂ := q₂) hc₂
  let g : ℝ → ℝ := fun h ↦ phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt
  have hov_int : Integrable (fun z : ℝ ↦ (g (√q₂ * z)) ^ 2) (gaussianReal 0 1) := by
    refine (integrable_const (1 : ℝ)).mono'
      (((hm.comp (by fun_prop)).pow_const 2).aestronglyMeasurable) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [hbd (√q₂ * z), abs_nonneg (g (√q₂ * z))]
  let F : ℝ → ℝ := fun z ↦ gaussianPDFReal 0 1 z * (1 - (g (√q₂ * z)) ^ 2)
  have hdiff_eq : 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 =
      2 * ∫ z in Ioi (0 : ℝ), F z := by
    calc 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0
        = (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) -
            ∫ z : ℝ, (g (√q₂ * z)) ^ 2 ∂(gaussianReal 0 1) := by
          rw [integral_const, probReal_univ, one_smul, ovlpPFormula_r2_eq]
      _ = ∫ z : ℝ, (1 - (g (√q₂ * z)) ^ 2) ∂(gaussianReal 0 1) :=
          (integral_sub (integrable_const 1) hov_int).symm
      _ = ∫ z : ℝ, F z := by
          rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
          rfl
      _ = ∫ z : ℝ, F |z| := by
          refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
          dsimp only
          rcases le_total 0 z with hz | hz
          · rw [abs_of_nonneg hz]
          · rw [abs_of_nonpos hz]
            dsimp only [F]
            have hpdf : gaussianPDFReal 0 1 (-z) = gaussianPDFReal 0 1 z := by
              rw [ProbabilityTheory.gaussianPDFReal_def]
              simp
            have hgneg : g (√q₂ * (-z)) = -g (√q₂ * z) := by
              dsimp only [g]
              rw [← phiOpBin_r1_neg]
              congr 1
              ring
            rw [hpdf, hgneg, neg_sq]
      _ = 2 * ∫ z in Ioi (0 : ℝ), F z := integral_comp_abs (f := F)
  set A : ℝ := c₂ * √q₂
  have hA : 0 < A := mul_pos hc₂ (Real.sqrt_pos.mpr hq0)
  let G : ℝ → ℝ := fun z ↦ -(2 : ℝ) / (A * (Real.exp (2 * A * z) + 1))
  let G' : ℝ → ℝ := fun z ↦ 4 * Real.exp (2 * A * z) / (Real.exp (2 * A * z) + 1) ^ 2
  have hG_deriv : ∀ z ∈ Ici (0 : ℝ), HasDerivAt G (G' z) z := by
    intro z _
    have h1 : HasDerivAt (fun x ↦ 2 * A * x) (2 * A) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * A)
    have hexp : HasDerivAt (fun x ↦ Real.exp (2 * A * x) + 1)
        (Real.exp (2 * A * z) * (2 * A)) z := by
      simpa using h1.exp.add_const (1 : ℝ)
    have hden : HasDerivAt (fun x ↦ A * (Real.exp (2 * A * x) + 1))
        (A * (Real.exp (2 * A * z) * (2 * A))) z := hexp.const_mul A
    have hinv :=
      (hden.inv (by positivity : A * (Real.exp (2 * A * z) + 1) ≠ 0)).const_mul (-2 : ℝ)
    have hGe : (fun y ↦ (-2 : ℝ) * (fun x ↦ A * (Real.exp (2 * A * x) + 1))⁻¹ y) = G := by
      ext x; simp [G, div_eq_mul_inv]
    have hG'e : (-2 : ℝ) * (-(A * (Real.exp (2 * A * z) * (2 * A))) /
        (A * (Real.exp (2 * A * z) + 1)) ^ 2) = G' z := by
      dsimp only [G']
      field_simp [hA.ne']
      ring
    rw [hGe] at hinv
    exact hinv.congr_deriv hG'e
  have hG'_nn : ∀ z ∈ Ioi (0 : ℝ), 0 ≤ G' z := fun z _ ↦ by dsimp only [G']; positivity
  have hG_lim : Tendsto G atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    exact ((Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by positivity) tendsto_id)).atTop_add
      tendsto_const_nhds).const_mul_atTop hA
  have hG'_int : IntegrableOn G' (Ioi 0) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' hG_deriv hG'_nn hG_lim
  have hG'_val : ∫ z in Ioi (0 : ℝ), G' z = A⁻¹ := by
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hG_deriv hG'_nn hG_lim]
    dsimp only [G]
    rw [mul_zero, Real.exp_zero]
    field_simp [hA.ne']
    ring
  have hF_int : IntegrableOn F (Ioi 0) := by
    refine ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).mono' ?_
      (ae_of_all _ fun z ↦ ?_)).integrableOn
    · have hmeas : Measurable F :=
        (ProbabilityTheory.measurable_gaussianPDFReal 0 1).mul
          (measurable_const.sub ((hm.comp (by fun_prop)).pow_const 2))
      exact hmeas.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z)]
      have hsq : (g (√q₂ * z)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hbd (√q₂ * z), abs_nonneg (g (√q₂ * z))]
      have hnonneg : 0 ≤ 1 - (g (√q₂ * z)) ^ 2 := sub_nonneg.mpr hsq
      rw [abs_of_nonneg hnonneg]
      nlinarith [ProbabilityTheory.gaussianPDFReal_nonneg 0 1 z, sq_nonneg (g (√q₂ * z))]
  have hF_le : ∀ z ∈ Ioi (0 : ℝ), F z ≤ (√(2 * π))⁻¹ * G' z := by
    intro z hz
    have hz_pos : 0 < z := mem_Ioi.mp hz
    have hpdf_le : gaussianPDFReal 0 1 z ≤ (√(2 * π))⁻¹ := by
      rw [ProbabilityTheory.gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
      have hexp_le : Real.exp (-(z ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hexp_le (by positivity)
    have hbz : 0 ≤ √q₂ * z := mul_nonneg (Real.sqrt_nonneg q₂) hz_pos.le
    have htanh := phiOpBin_r1_ge_tanh (q₂ := q₂) (c₂ := c₂) hbz
    have hAeq : 2 * c₂ * (√q₂ * z) = 2 * A * z := by dsimp only [A]; ring
    rw [hAeq] at htanh
    have ht_nn : 0 ≤ (Real.exp (2 * A * z) - 1) / (Real.exp (2 * A * z) + 1) :=
      div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) (by positivity)
    have hsq_le : ((Real.exp (2 * A * z) - 1) / (Real.exp (2 * A * z) + 1)) ^ 2 ≤
        (g (√q₂ * z)) ^ 2 := pow_le_pow_left₀ ht_nn htanh 2
    have hsub_le : 1 - (g (√q₂ * z)) ^ 2 ≤ G' z := by
      have hid : 1 - ((Real.exp (2 * A * z) - 1) / (Real.exp (2 * A * z) + 1)) ^ 2 = G' z := by
        dsimp only [G']
        have hden : Real.exp (2 * A * z) + 1 ≠ 0 := by positivity
        field_simp [hden]
        ring
      linarith
    have hsub_nn : 0 ≤ 1 - (g (√q₂ * z)) ^ 2 := by
      have hsq : (g (√q₂ * z)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hbd (√q₂ * z), abs_nonneg (g (√q₂ * z))]
      linarith
    exact mul_le_mul hpdf_le hsub_le hsub_nn (by positivity)
  have h_le1 : 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 ≤ 2 / (√(2 * π) * c₂ * √q₂) := by
    have hint_mono := MeasureTheory.setIntegral_mono_on hF_int (hG'_int.const_mul (√(2 * π))⁻¹)
      measurableSet_Ioi hF_le
    rw [integral_const_mul, hG'_val] at hint_mono
    have hbound : 2 * ∫ z in Ioi (0 : ℝ), F z ≤ 2 * ((√(2 * π))⁻¹ * A⁻¹) :=
      mul_le_mul_of_nonneg_left hint_mono (by norm_num)
    have halg : 2 * ((√(2 * π))⁻¹ * A⁻¹) = 2 / (√(2 * π) * c₂ * √q₂) := by
      dsimp only [A]
      field_simp [Real.sqrt_ne_zero'.mpr (by positivity : 0 < 2 * π), hc₂.ne',
        (Real.sqrt_pos.mpr hq0).ne']
    linarith [hdiff_eq, hbound, halg]
  have hsqrt_gt : (5 / 2 : ℝ) < √(2 * π) :=
    Real.lt_sqrt_of_sq_lt (by linarith [Real.pi_gt_d2])
  have h_le2 : 2 / (√(2 * π) * c₂ * √q₂) ≤ 4 / (5 * c₂ * √q₂) := by
    rw [div_le_div_iff₀ (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hc₂)
        (Real.sqrt_pos.mpr hq0)) (by positivity)]
    have hsqrt_q : 0 < √q₂ := Real.sqrt_pos.mpr hq0
    nlinarith [mul_pos hc₂ hsqrt_q]
  exact ⟨h_le1, h_le1.trans h_le2⟩

private lemma sqrt_two_pi_lt_three : √(2 * π) < 3 := by
  rw [Real.sqrt_lt' (by norm_num)]
  linarith [Real.pi_lt_d4]

private lemma exp_neg_two_gt : (1 / 9 : ℝ) < Real.exp (-2) := by
  have hexp2 : Real.exp 2 < 9 := by
    have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    nlinarith [Real.exp_pos 1]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos 2)]
  linarith

private lemma exp_neg_half_gt : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (1 / 2 : ℝ) = 1 by norm_num]
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos (1 / 2 : ℝ))]
  linarith

private lemma exp_three_halves_lt_five : Real.exp (3 / 2 : ℝ) < 5 := by
  have hsq : (Real.exp (3 / 2 : ℝ)) ^ 2 < 5 ^ 2 := by
    rw [← Real.exp_nat_mul, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) * 1 by norm_num,
      Real.exp_nat_mul]
    have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have h2 : (Real.exp 1) ^ 2 < 2.72 ^ 2 := by nlinarith
    have h3 : (Real.exp 1) ^ 3 < 2.72 ^ 3 := by nlinarith [pow_pos h1_pos 2]
    linarith [show (2.72 : ℝ) ^ 3 < 5 ^ 2 by norm_num]
  nlinarith [Real.exp_pos (3 / 2 : ℝ)]

private lemma one_sub_phiOpBin_r1_ge {q₂ c₂ h : ℝ} (hq1 : q₂ < 1) (hc₂ : 0 < c₂)
    (hh0 : 0 ≤ h) (hha : h ≤ √(1 - q₂)) :
    (2 / 27 : ℝ) / (2 * Real.exp (c₂ * √(1 - q₂) + (c₂ * √(1 - q₂)) ^ 2 / 2)) ≤
      1 - phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt := by
  set a : ℝ := √(1 - q₂)
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  set Z : ℝ := zetaBinSeq 1 ![1, q₂, 0] ![1, c₂, 0] h
  set N : ℝ :=
    ∫ z : ℝ, Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z) ∂(gaussianReal 0 1)
  have hZ_pos : 0 < Z := zetaBinSeq_r1_pos q₂ c₂ h
  have hintZ : Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_affine c₂ h a
  have hintN : Integrable (fun z : ℝ ↦ Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z))
      (gaussianReal 0 1) := integrable_exp_mul_abs_mul_barXOpt c₂ h a
  let H : ℝ → ℝ := fun z ↦ Real.exp (c₂ * |h + a * z|) * (1 - barXOpt (h + a * z))
  have hintH : Integrable H (gaussianReal 0 1) := by
    have heq : H = fun z ↦ Real.exp (c₂ * |h + a * z|) -
        Real.exp (c₂ * |h + a * z|) * barXOpt (h + a * z) := by
      ext z; dsimp only [H]; ring
    rw [heq]
    exact hintZ.sub hintN
  have hZN_lo : (2 / 27 : ℝ) ≤ Z - N := by
    have hZN_eq : Z - N = ∫ z : ℝ, H z ∂(gaussianReal 0 1) := by
      dsimp only [Z, N, H]
      rw [zetaBinSeq_r1_eq, ← integral_sub hintZ hintN]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      ring
    have hind_le : ∀ z : ℝ, (Ioo (-2 : ℝ) (-1 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) z ≤ H z := by
      intro z
      by_cases hz : z ∈ Ioo (-2 : ℝ) (-1 : ℝ)
      · rw [Set.indicator_of_mem hz]
        have hu_neg : h + a * z < 0 := by nlinarith [hz.2]
        have hbar : barXOpt (h + a * z) = -1 := by simp [barXOpt_def, sign_neg hu_neg]
        dsimp only [H]
        rw [hbar]
        have hexp : 1 ≤ Real.exp (c₂ * |h + a * z|) := Real.one_le_exp (by positivity)
        linarith
      · rw [Set.indicator_of_notMem hz]
        dsimp only [H]
        have h1 : barXOpt (h + a * z) ≤ 1 := (abs_le.mp (abs_barXOpt_le_one _)).2
        exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h1)
    have hstep1 : ∫ z : ℝ, (Ioo (-2 : ℝ) (-1 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) z
          ∂(gaussianReal 0 1) ≤ Z - N := by
      rw [hZN_eq]
      exact integral_mono ((integrable_const (2 : ℝ)).indicator measurableSet_Ioo) hintH hind_le
    have hstep2 : ∫ z : ℝ, (Ioo (-2 : ℝ) (-1 : ℝ)).indicator (fun _ ↦ (2 : ℝ)) z
          ∂(gaussianReal 0 1) =
        ∫ z in Ioo (-2 : ℝ) (-1 : ℝ), 2 * gaussianPDFReal 0 1 z := by
      rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ Ioo (-2 : ℝ) (-1 : ℝ) <;> simp [hz, mul_comm]
    have hstep3 : (2 / 27 : ℝ) ≤ ∫ z in Ioo (-2 : ℝ) (-1 : ℝ), 2 * gaussianPDFReal 0 1 z := by
      have hconst_int : IntegrableOn (fun _ : ℝ ↦ (2 / 27 : ℝ)) (Ioo (-2 : ℝ) (-1 : ℝ)) :=
        MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      have hpdf_int : IntegrableOn (fun z : ℝ ↦ 2 * gaussianPDFReal 0 1 z)
          (Ioo (-2 : ℝ) (-1 : ℝ)) :=
        ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul 2).integrableOn
      have hpt : ∀ z ∈ Ioo (-2 : ℝ) (-1 : ℝ), (2 / 27 : ℝ) ≤ 2 * gaussianPDFReal 0 1 z := by
        intro z hz
        rw [ProbabilityTheory.gaussianPDFReal_def]
        simp only [sub_zero, NNReal.coe_one, mul_one]
        have hsqrt_inv : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
          rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
          linarith [sqrt_two_pi_lt_three]
        have hsq : z ^ 2 < 4 := by nlinarith [hz.1, hz.2]
        have hexp_ge : (1 / 9 : ℝ) ≤ Real.exp (-(z ^ 2) / 2) :=
          exp_neg_two_gt.le.trans (Real.exp_le_exp.mpr (by linarith))
        nlinarith [mul_le_mul hsqrt_inv hexp_ge (by norm_num) (by positivity)]
      have hmono := MeasureTheory.setIntegral_mono_on hconst_int hpdf_int measurableSet_Ioo hpt
      rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo] at hmono
      norm_num at hmono
      exact hmono
    linarith
  set t : ℝ := c₂ * a
  have hZ_hi : Z ≤ 2 * Real.exp (t + t ^ 2 / 2) := by
    have hpt : ∀ z : ℝ, Real.exp (c₂ * |h + a * z|) ≤
        Real.exp t * (Real.exp (t * z) + Real.exp ((-t) * z)) := by
      intro z
      have htri : |h + a * z| ≤ a + a * |z| := by
        have h1 : |h + a * z| ≤ |h| + |a * z| := abs_add_le _ _
        rw [abs_of_nonneg hh0, abs_mul, abs_of_pos ha] at h1
        linarith
      have hle : c₂ * |h + a * z| ≤ t + t * |z| := by
        dsimp only [t]; nlinarith [mul_le_mul_of_nonneg_left htri hc₂.le]
      have habs : Real.exp (t * |z|) ≤ Real.exp (t * z) + Real.exp ((-t) * z) := by
        rcases le_total 0 z with hz | hz
        · rw [abs_of_nonneg hz]; linarith [Real.exp_pos ((-t) * z)]
        · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (t * z)]
      calc Real.exp (c₂ * |h + a * z|)
          ≤ Real.exp (t + t * |z|) := Real.exp_le_exp.mpr hle
        _ = Real.exp t * Real.exp (t * |z|) := Real.exp_add _ _
        _ ≤ Real.exp t * (Real.exp (t * z) + Real.exp ((-t) * z)) :=
            mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le
    have hint_rhs : Integrable (fun z : ℝ ↦ Real.exp t * (Real.exp (t * z) + Real.exp ((-t) * z)))
        (gaussianReal 0 1) :=
      ((integrable_exp_mul_gaussianReal t).add (integrable_exp_mul_gaussianReal (-t))).const_mul _
    have hmgf (u : ℝ) : ∫ z : ℝ, Real.exp (u * z) ∂(gaussianReal 0 1) = Real.exp (u ^ 2 / 2) := by
      change mgf (fun x : ℝ ↦ x) (gaussianReal 0 1) u = _
      rw [ProbabilityTheory.mgf_fun_id_gaussianReal]
      simp
    calc Z = ∫ z : ℝ, Real.exp (c₂ * |h + a * z|) ∂(gaussianReal 0 1) := zetaBinSeq_r1_eq q₂ c₂ h
      _ ≤ ∫ z : ℝ, Real.exp t * (Real.exp (t * z) + Real.exp ((-t) * z)) ∂(gaussianReal 0 1) :=
          integral_mono hintZ hint_rhs hpt
      _ = Real.exp t * (Real.exp (t ^ 2 / 2) + Real.exp ((-t) ^ 2 / 2)) := by
          rw [integral_const_mul, integral_add (integrable_exp_mul_gaussianReal t)
            (integrable_exp_mul_gaussianReal (-t)), hmgf t, hmgf (-t)]
      _ = 2 * Real.exp (t + t ^ 2 / 2) := by
          rw [neg_sq, Real.exp_add]; ring
  have h1_sub : 1 - phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt = (Z - N) / Z := by
    rw [phiOpBin_r1_eq]
    change 1 - N / Z = (Z - N) / Z
    rw [one_sub_div hZ_pos.ne']
  rw [h1_sub]
  calc (2 / 27 : ℝ) / (2 * Real.exp (t + t ^ 2 / 2))
      ≤ (2 / 27 : ℝ) / Z := div_le_div_of_nonneg_left (by norm_num) hZ_pos hZ_hi
    _ ≤ (Z - N) / Z := div_le_div_of_nonneg_right hZN_lo hZ_pos.le

private lemma lower_bound_one_sub_ovlpPFormula_r2_of_pos {q₂ c₂ c₀ : ℝ}
    (hq0 : 0 < q₂) (hq1 : q₂ < 1) (hc₂ : 0 < c₂) (hc₀ : 0 ≤ c₀)
    (hle : ∀ h, 0 ≤ h → h ≤ √(1 - q₂) →
      c₀ ≤ 1 - phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt) :
    min 1 (√(1 - q₂) / √q₂) * c₀ / 6 ≤ 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 := by
  set a : ℝ := √(1 - q₂)
  set b : ℝ := √q₂
  have ha : 0 < a := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  have hb : 0 < b := Real.sqrt_pos.mpr hq0
  set z₁ : ℝ := min 1 (a / b)
  have hz₁_pos : 0 < z₁ := lt_min zero_lt_one (div_pos ha hb)
  have hz₁_le1 : z₁ ≤ 1 := min_le_left 1 (a / b)
  have hz₁_le_ab : z₁ ≤ a / b := min_le_right 1 (a / b)
  let g : ℝ → ℝ := fun h ↦ phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt
  obtain ⟨_, hbd⟩ := phiOpBin_r1_meas_abs_le (q₂ := q₂) hc₂
  have hint_sub := integrable_one_sub_phiOpBin_sq (q₂ := q₂) hc₂
  have hov_int : Integrable (fun z : ℝ ↦ (g (b * z)) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun z : ℝ ↦ (g (b * z)) ^ 2) = fun z ↦ 1 - (1 - (g (b * z)) ^ 2) := by
      ext z; ring
    rw [heq]
    exact (integrable_const 1).sub hint_sub
  have hdiff_eq : 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 =
      ∫ z : ℝ, (1 - (g (b * z)) ^ 2) ∂(gaussianReal 0 1) := by
    calc 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0
        = (∫ _ : ℝ, (1 : ℝ) ∂(gaussianReal 0 1)) -
            ∫ z : ℝ, (g (b * z)) ^ 2 ∂(gaussianReal 0 1) := by
          rw [integral_const, probReal_univ, one_smul, ovlpPFormula_r2_eq]
      _ = ∫ z : ℝ, (1 - (g (b * z)) ^ 2) ∂(gaussianReal 0 1) :=
          (integral_sub (integrable_const 1) hov_int).symm
  have hind_le : ∀ z : ℝ, (Ioo 0 z₁).indicator (fun _ ↦ c₀) z ≤ 1 - (g (b * z)) ^ 2 := by
    intro z
    by_cases hz : z ∈ Ioo 0 z₁
    · rw [Set.indicator_of_mem hz]
      have hbz0 : 0 ≤ b * z := mul_nonneg hb.le hz.1.le
      have hbza : b * z ≤ a := by
        calc b * z ≤ b * z₁ := mul_le_mul_of_nonneg_left hz.2.le hb.le
          _ ≤ b * (a / b) := mul_le_mul_of_nonneg_left hz₁_le_ab hb.le
          _ = a := mul_div_cancel₀ a hb.ne'
      have hg_nn : 0 ≤ g (b * z) := phiOpBin_r1_nonneg hc₂.le hbz0
      have hg_le1 : g (b * z) ≤ 1 := (abs_le.mp (hbd (b * z))).2
      have h1_sub : c₀ ≤ 1 - g (b * z) := hle (b * z) hbz0 hbza
      have hprod : 1 - g (b * z) ≤ (1 - g (b * z)) * (1 + g (b * z)) :=
        le_mul_of_one_le_right (sub_nonneg.mpr hg_le1) (by linarith)
      linarith [show (1 - g (b * z)) * (1 + g (b * z)) = 1 - (g (b * z)) ^ 2 by ring]
    · rw [Set.indicator_of_notMem hz]
      have hsq : (g (b * z)) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        nlinarith [hbd (b * z), abs_nonneg (g (b * z))]
      exact sub_nonneg.mpr hsq
  have hstep1 : ∫ z : ℝ, (Ioo 0 z₁).indicator (fun _ ↦ c₀) z ∂(gaussianReal 0 1) ≤
      1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 := by
    rw [hdiff_eq]
    exact integral_mono ((integrable_const c₀).indicator measurableSet_Ioo) hint_sub hind_le
  have hstep2 : ∫ z : ℝ, (Ioo 0 z₁).indicator (fun _ ↦ c₀) z ∂(gaussianReal 0 1) =
      ∫ z in Ioo 0 z₁, c₀ * gaussianPDFReal 0 1 z := by
    rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← MeasureTheory.integral_indicator measurableSet_Ioo]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ Ioo 0 z₁ <;> simp [hz, mul_comm]
  have hconst_int : IntegrableOn (fun _ : ℝ ↦ c₀ / 6) (Ioo 0 z₁) :=
    MeasureTheory.integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
  have hpdf_int : IntegrableOn (fun z : ℝ ↦ c₀ * gaussianPDFReal 0 1 z) (Ioo 0 z₁) :=
    ((ProbabilityTheory.integrable_gaussianPDFReal 0 1).const_mul c₀).integrableOn
  have hpt : ∀ z ∈ Ioo 0 z₁, c₀ / 6 ≤ c₀ * gaussianPDFReal 0 1 z := by
    intro z hz
    rw [ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hsqrt_inv : (1 / 3 : ℝ) ≤ (√(2 * π))⁻¹ := by
      rw [← one_div, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith [sqrt_two_pi_lt_three]
    have hsq : z ^ 2 < 1 := by
      have hz1 : z < 1 := lt_of_lt_of_le hz.2 hz₁_le1
      nlinarith [hz.1]
    have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(z ^ 2) / 2) :=
      exp_neg_half_gt.le.trans (Real.exp_le_exp.mpr (by linarith))
    have hpdf_ge : (1 / 6 : ℝ) ≤ (√(2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2) := by
      nlinarith [mul_le_mul hsqrt_inv hexp_ge (by norm_num) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hpdf_ge hc₀]
  have hstep3 := MeasureTheory.setIntegral_mono_on hconst_int hpdf_int measurableSet_Ioo hpt
  rw [MeasureTheory.setIntegral_const, Real.volume_real_Ioo, smul_eq_mul, sub_zero,
    max_eq_left hz₁_pos.le] at hstep3
  linarith [hstep1, hstep2, hstep3]

/-- Strict upper bound `ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 < 1` and small-exponent lower
bound `min 1 (√(1 - q₂) / √q₂) / 1000 ≤ 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0` when
`c₂ * √(1 - q₂) ≤ 1`. -/
theorem one_sub_ovlpPFormula_r2_ge {q₂ c₂ : ℝ} (hq0 : 0 < q₂) (hq1 : q₂ < 1) (hc₂ : 0 < c₂) :
    ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0 < 1 ∧
      (c₂ * √(1 - q₂) ≤ 1 →
        min 1 (√(1 - q₂) / √q₂) / 1000 ≤ 1 - ovlpPFormula 1 ![1, q₂, 0] ![1, c₂, 0] 0) := by
  have ha : 0 < √(1 - q₂) := Real.sqrt_pos.mpr (sub_pos.mpr hq1)
  have hb : 0 < √q₂ := Real.sqrt_pos.mpr hq0
  have hz₁_pos : 0 < min 1 (√(1 - q₂) / √q₂) := lt_min zero_lt_one (div_pos ha hb)
  refine ⟨?_, ?_⟩
  · let c₀ : ℝ := (2 / 27 : ℝ) / (2 * Real.exp (c₂ * √(1 - q₂) + (c₂ * √(1 - q₂)) ^ 2 / 2))
    have hc₀_pos : 0 < c₀ := by positivity
    have hlow := lower_bound_one_sub_ovlpPFormula_r2_of_pos hq0 hq1 hc₂ hc₀_pos.le
      fun h hh0 hha ↦ one_sub_phiOpBin_r1_ge hq1 hc₂ hh0 hha
    have hpos : 0 < min 1 (√(1 - q₂) / √q₂) * c₀ / 6 := by positivity
    linarith
  · intro ht_le1
    have hbound : ∀ h, 0 ≤ h → h ≤ √(1 - q₂) →
        (1 / 135 : ℝ) ≤ 1 - phiOpBin 1 ![1, q₂, 0] ![1, c₂, 0] h barXOpt := by
      intro h hh0 hha
      have hge := one_sub_phiOpBin_r1_ge hq1 hc₂ hh0 hha
      set t : ℝ := c₂ * √(1 - q₂)
      have ht_nn : 0 ≤ t := mul_nonneg hc₂.le ha.le
      have hexp_le : 2 * Real.exp (t + t ^ 2 / 2) ≤ 10 := by
        have harg : t + t ^ 2 / 2 ≤ 3 / 2 := by nlinarith
        have h1 : Real.exp (t + t ^ 2 / 2) ≤ Real.exp (3 / 2 : ℝ) := Real.exp_le_exp.mpr harg
        linarith [exp_three_halves_lt_five]
      have hden : (1 / 135 : ℝ) ≤ (2 / 27 : ℝ) / (2 * Real.exp (t + t ^ 2 / 2)) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      exact hden.trans hge
    have hlow := lower_bound_one_sub_ovlpPFormula_r2_of_pos hq0 hq1 hc₂ (by norm_num) hbound
    linarith [show min 1 (√(1 - q₂) / √q₂) / 1000 ≤ min 1 (√(1 - q₂) / √q₂) * (1 / 135) / 6 by
      linarith]

end Papers.arxiv_2312_00071

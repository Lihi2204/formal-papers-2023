module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexandre Magueresse and Santiago Badia, "Adaptive quadratures for nonlinear approximation of
low-dimensional PDEs using smooth neural networks", arXiv:2303.11617,
https://arxiv.org/abs/2303.11617. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2303_11617.GlobalTangentBounds

import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Global Lemma 2 for `reluSmoothSqrt` (`arXiv:2303.11617`, §4.3–§4.4)

Proof of global Lemma 2 for `reluSmoothSqrt ε` (`HasTangentBounds` on
`compatiblePartition_reluSmoothSqrt hε`) across all subintervals of `ℝ` and all `p ∈ (1, ∞]`.

## Main declarations

- `exists_hasTangentBounds_reluSmoothSqrt`: Global Lemma 2 for `reluSmoothSqrt ε` (`ε > 0`) for
  every `p > 1`.

## Source correspondence

- `src/4.cpwlisation.tex`: lines 55–70,
  line 97 (`reluSmoothSqrt ∈ \mathcal{A}^1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2303_11617

open Filter MeasureTheory Set
open scoped ENNReal Topology

section ReluSmoothSqrtGlobalLemmaTwo

private lemma eLpNorm_le_of_upper_lower {f g : ℝ → ℝ} {p r : ℝ≥0∞} {μ : Measure ℝ}
    {U L K : ℝ} (hU : 0 ≤ U) (hL : 0 < L) (hK : U / L ≤ K)
    (hf : eLpNorm f p μ ≤ ENNReal.ofReal U) (hg : ENNReal.ofReal L ≤ eLpNorm g r μ) :
    eLpNorm f p μ ≤ ENNReal.ofReal K * eLpNorm g r μ :=
  hf.trans ((ENNReal.ofReal_le_ofReal ((div_le_iff₀ hL).mp hK)).trans_eq
    (ENNReal.ofReal_mul ((div_nonneg hU hL.le).trans hK)) |>.trans
    (mul_le_mul_of_nonneg_left hg bot_le))

private lemma ofReal_mul_le {a A : ℝ} {N : ℝ≥0∞} (h : a ≤ A) :
    ENNReal.ofReal a * N ≤ ENNReal.ofReal A * N :=
  mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h) bot_le

private lemma reluSmoothSqrt_slant_params {ε : ℝ} (hε : 0 < ε) :
    slantSlopeNeg (reluSmoothSqrt ε) = 0 ∧ slantInterceptNeg (reluSmoothSqrt ε) = 0 ∧
      slantSlopePos (reluSmoothSqrt ε) = 1 ∧ slantInterceptPos (reluSmoothSqrt ε) = 0 := by
  have hn0 := slantAsymptoteNeg_reluSmoothSqrt hε 0
  have hn1 := slantAsymptoteNeg_reluSmoothSqrt hε 1
  have hp0 := slantAsymptotePos_reluSmoothSqrt hε 0
  have hp1 := slantAsymptotePos_reluSmoothSqrt hε 1
  rw [slantAsymptoteNeg_apply] at hn0 hn1; rw [slantAsymptotePos_apply] at hp0 hp1
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma reluSmoothSqrt_sub_id_pos {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 < t) :
    0 < reluSmoothSqrt ε t - t ∧ reluSmoothSqrt ε t - t ≤ ε ^ 2 / t := by
  have hlt := relu_lt_reluSmoothSqrt hε t; rw [NeuralNetwork.relu_eq_self_of_nonneg ht.le] at hlt
  have hdenom : 0 < √(t ^ 2 + 4 * ε ^ 2) + t := by positivity
  have hconj : reluSmoothSqrt ε t - t = 2 * ε ^ 2 / (√(t ^ 2 + 4 * ε ^ 2) + t) := by
    rw [reluSmoothSqrt_eq_of_pos hε t]
    have := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 * ε ^ 2 by positivity)
    field_simp [hdenom.ne']; nlinarith
  have hst : t ≤ √(t ^ 2 + 4 * ε ^ 2) :=
    (Real.sqrt_sq ht.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
  refine ⟨sub_pos.mpr hlt, hconj ▸ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (by linarith) : _ ≤ 2 * ε ^ 2 / (2 * t)).trans_eq (by ring)⟩

private lemma deriv_reluSmoothSqrt_mem_Ioo {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 < deriv (reluSmoothSqrt ε) t ∧ deriv (reluSmoothSqrt ε) t < 1 := by
  rw [deriv_reluSmoothSqrt hε]; have hs : 0 < √(t ^ 2 + 4 * ε ^ 2) := by positivity
  have habs : |t| < √(t ^ 2 + 4 * ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg t) (by nlinarith)
  obtain ⟨h1, h2⟩ := abs_lt.mp habs
  exact ⟨by linarith [(lt_div_iff₀ hs).mpr (by linarith : -1 * _ < t)],
    by linarith [(div_lt_one hs).mpr h2]⟩

private lemma one_sub_deriv_reluSmoothSqrt_pos {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 < t) :
    0 < 1 - deriv (reluSmoothSqrt ε) t ∧ 1 - deriv (reluSmoothSqrt ε) t ≤ ε ^ 2 / t ^ 2 := by
  refine ⟨sub_pos.mpr (deriv_reluSmoothSqrt_mem_Ioo hε t).2, ?_⟩
  rw [deriv_reluSmoothSqrt hε]; set s := √(t ^ 2 + 4 * ε ^ 2)
  have hs : 0 < s := by positivity
  have hsq : s ^ 2 = t ^ 2 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
  have hst : t ≤ s :=
    (Real.sqrt_sq ht.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
  have hsp : 0 < s + t := by positivity
  rw [show 1 - (1 + t / s) / 2 = 2 * ε ^ 2 / (s * (s + t)) by
    field_simp [hs.ne', hsp.ne']; nlinarith]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (by nlinarith : 2 * t ^ 2 ≤ s * (s + t))).trans_eq (by ring)

private lemma deriv_reluSmoothSqrt_neg {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    deriv (reluSmoothSqrt ε) (-t) = 1 - deriv (reluSmoothSqrt ε) t := by
  have h1 : deriv (fun s ↦ reluSmoothSqrt ε (-s)) t = -deriv (reluSmoothSqrt ε) (-t) := by
    simpa [Function.comp_def] using
      (((inAsymptoticClass_reluSmoothSqrt hε).diff_one (-t)).hasDerivAt.comp t
        (hasDerivAt_neg t)).deriv
  have h2 : deriv (fun s ↦ reluSmoothSqrt ε (-s)) t = deriv (reluSmoothSqrt ε) t - 1 := by
    rw [show (fun s ↦ reluSmoothSqrt ε (-s)) = fun s ↦ reluSmoothSqrt ε s - s from
      funext fun s ↦ by linarith [reluSmoothSqrt_sub_neg ε s]]
    exact ((hasDerivAt_reluSmoothSqrt hε t).fun_sub (hasDerivAt_id' t)).deriv.trans
      (by rw [deriv_reluSmoothSqrt hε])
  linarith

private lemma extTangent_reluSmoothSqrt_nonneg {ε : ℝ} (hε : 0 < ε) {x : EReal}
    {s : ℝ} (hs : x < (s : EReal)) : 0 ≤ extTangent (reluSmoothSqrt ε) x s := by
  cases x using EReal.rec with
  | bot => rw [extTangent_bot, slantAsymptoteNeg_reluSmoothSqrt hε]
  | top => exact absurd hs (not_lt_of_ge le_top)
  | coe x₀ =>
    rw [EReal.coe_lt_coe_iff] at hs; rw [extTangent_coe]
    nlinarith [(NeuralNetwork.relu_nonneg x₀).trans (relu_le_reluSmoothSqrt hε x₀),
      (deriv_reluSmoothSqrt_mem_Ioo hε x₀).1.le]

private lemma extTangent_reluSmoothSqrt_ge_self {ε : ℝ} (hε : 0 < ε) {y : EReal}
    {s : ℝ} (hs : (s : EReal) < y) : s ≤ extTangent (reluSmoothSqrt ε) y s := by
  cases y using EReal.rec with
  | bot => exact absurd hs (not_lt_of_ge bot_le)
  | top => rw [extTangent_top, slantAsymptotePos_reluSmoothSqrt hε]
  | coe y₀ =>
    rw [EReal.coe_lt_coe_iff] at hs; rw [extTangent_coe]
    have hry := (by rw [NeuralNetwork.relu_def]; exact le_max_left y₀ 0 :
      y₀ ≤ NeuralNetwork.relu y₀).trans (relu_le_reluSmoothSqrt hε y₀)
    nlinarith [(deriv_reluSmoothSqrt_mem_Ioo hε y₀).2.le]

private lemma relu_le_twoTangentApprox_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε)
    {x y : EReal} (hxy : x < y) {t : ℝ} (ht : t ∈ erealIoo x y) :
    NeuralNetwork.relu t ≤ twoTangentApprox (reluSmoothSqrt ε) x y t := by
  rw [twoTangentApprox_eq_max_of_pos zero_lt_one (inAsymptoticClass_reluSmoothSqrt hε)
    (fun t _ ↦ secondDeriv_reluSmoothSqrt_pos hε t) bot_le hxy le_top, NeuralNetwork.relu_def]
  exact max_le ((extTangent_reluSmoothSqrt_ge_self hε ht.2).trans (le_max_right _ _))
    ((extTangent_reluSmoothSqrt_nonneg hε ht.1).trans (le_max_left _ _))

private lemma tangentCross_reluSmoothSqrt_le_add_sqrt {ε : ℝ} (hε : 0 < ε) (x₀ : ℝ) {y : EReal}
    (hxy : (x₀ : EReal) < y) :
    tangentCross (reluSmoothSqrt ε) (x₀ : EReal) y ≤ x₀ + √(x₀ ^ 2 + 4 * ε ^ 2) := by
  let ρ := reluSmoothSqrt ε; have hrho := inAsymptoticClass_reluSmoothSqrt hε
  have hpos : ∀ t ∈ erealIoo (⊥ : EReal) ⊤, 0 < deriv (deriv ρ) t :=
    fun t _ ↦ secondDeriv_reluSmoothSqrt_pos hε t
  have hc_mem := tangentCross_mem_erealIoo_of_pos zero_lt_one hrho hpos bot_le hxy le_top
  let c := tangentCross ρ (x₀ : EReal) y
  have hsl := extSlope_lt_extSlope_of_pos zero_lt_one hrho hpos bot_le hxy le_top
  have hce : c ≤ extTangent ρ (x₀ : EReal) c := by
    rw [extTangent_tangentCross_eq hsl.ne]; exact extTangent_reluSmoothSqrt_ge_self hε hc_mem.2
  dsimp only [ρ] at hce
  rw [extTangent_coe, reluSmoothSqrt_eq_of_pos hε x₀, deriv_reluSmoothSqrt hε x₀] at hce
  set s := √(x₀ ^ 2 + 4 * ε ^ 2); have hs_pos : 0 < s := by positivity
  have hs_gt : x₀ < s := by
    rcases le_or_gt 0 x₀ with hx0 | hx0
    · exact (Real.sqrt_sq hx0).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith))
    · exact hx0.trans hs_pos
  have h3 : (s - x₀) * ((c - x₀) / (2 * s)) ≤ (s - x₀) * (1 / 2) := by
    have h1 : 1 - (1 + x₀ / s) / 2 = (s - x₀) / (2 * s) := by field_simp [hs_pos.ne']; ring
    have h2 : (x₀ + s) / 2 - x₀ = (s - x₀) / 2 := by ring
    have : (1 - (1 + x₀ / s) / 2) * (c - x₀) ≤ (x₀ + s) / 2 - x₀ := by linarith
    rw [h1, h2] at this; convert this using 1 <;> ring
  have hmul := mul_le_mul_of_nonneg_left (le_of_mul_le_mul_left h3 (sub_pos.mpr hs_gt))
    (by positivity : 0 ≤ 2 * s)
  rw [mul_div_cancel₀ _ (by positivity)] at hmul; linarith

private lemma tangentCross_reluSmoothSqrt_neg_two_eps_lt {ε : ℝ} (hε : 0 < ε) {x y : EReal}
    (hx : x < (ε : EReal)) (hy : ((2 * ε : ℝ) : EReal) < y) :
    -(2 * ε) < tangentCross (reluSmoothSqrt ε) x y := by
  let ρ := reluSmoothSqrt ε; have hrho := inAsymptoticClass_reluSmoothSqrt hε
  have hpos : ∀ t ∈ erealIoo (⊥ : EReal) ⊤, 0 < deriv (deriv ρ) t :=
    fun t _ ↦ secondDeriv_reluSmoothSqrt_pos hε t
  have hxy : x < y := hx.trans ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans hy)
  have hc_mem := tangentCross_mem_erealIoo_of_pos zero_lt_one hrho hpos bot_le hxy le_top
  let c := tangentCross ρ x y
  have hx_nn : 0 ≤ extTangent ρ x c := extTangent_reluSmoothSqrt_nonneg hε hc_mem.1
  have hsl := extSlope_lt_extSlope_of_pos zero_lt_one hrho hpos bot_le hxy le_top
  rw [extTangent_tangentCross_eq hsl.ne] at hx_nn
  have h0_lt_y : ((0 : ℝ) : EReal) < y := (EReal.coe_lt_coe_iff.mpr (by linarith)).trans hy
  have hy0 : extTangent ρ y 0 < ε := by
    cases y using EReal.rec with
    | bot => exact absurd h0_lt_y (not_lt_of_ge bot_le)
    | top => rw [extTangent_top, slantAsymptotePos_reluSmoothSqrt hε]; exact hε
    | coe y₀ =>
      rw [EReal.coe_lt_coe_iff] at h0_lt_y; dsimp only [ρ]
      rw [extTangent_coe, reluSmoothSqrt_eq_of_pos hε y₀, deriv_reluSmoothSqrt hε y₀]
      set s := √(y₀ ^ 2 + 4 * ε ^ 2); have hs_pos : 0 < s := by positivity
      have hsq : s ^ 2 = y₀ ^ 2 + 4 * ε ^ 2 := Real.sq_sqrt (by positivity)
      have h2ε : 2 * ε < s := (Real.sqrt_sq (by positivity : 0 ≤ 2 * ε)).symm.trans_lt
        (Real.sqrt_lt_sqrt (by positivity) (by nlinarith [h0_lt_y]))
      rw [show (y₀ + s) / 2 + (1 + y₀ / s) / 2 * (0 - y₀) = 2 * ε ^ 2 / s by
        field_simp [hs_pos.ne']; nlinarith, div_lt_iff₀ hs_pos]
      nlinarith
  have hslope_y : 1 / 2 < extSlope ρ y := by
    have hd0 : deriv ρ 0 = 1 / 2 := by rw [deriv_reluSmoothSqrt hε 0]; norm_num
    rw [← hd0]
    cases y using EReal.rec with
    | bot => exact absurd h0_lt_y (not_lt_of_ge bot_le)
    | top => rw [extSlope_top, (reluSmoothSqrt_slant_params hε).2.2.1, hd0]; norm_num
    | coe y₀ => rw [extSlope_coe]; exact (strictMono_of_deriv_pos
        (secondDeriv_reluSmoothSqrt_pos hε)) (EReal.coe_lt_coe_iff.mp h0_lt_y)
  have hext_c : extTangent ρ y c = extTangent ρ y 0 + extSlope ρ y * c := by
    simp only [extTangent_def]; ring
  dsimp only [c] at hx_nn hext_c; nlinarith

private lemma eLpNorm_reluSmoothSqrt_sub_relu {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      eLpNorm (fun t ↦ reluSmoothSqrt ε t - NeuralNetwork.relu t) p volume ≤ ENNReal.ofReal K₁ ∧
      (p ≠ ⊤ →
        eLpNorm (fun t ↦ if |t| ≤ 4 * ε then (1 : ℝ) else ε ^ 2 / t ^ 2) p volume ≤
          ENNReal.ofReal K₂) := by
  let ρ := reluSmoothSqrt ε
  have hm_val : AEStronglyMeasurable (fun t ↦ ρ t - NeuralNetwork.relu t) volume :=
    ((inAsymptoticClass_reluSmoothSqrt hε).continuous.measurable.sub
      NeuralNetwork.continuous_relu.measurable).aestronglyMeasurable
  let g2 : ℝ → ℝ := fun t ↦ if |t| ≤ 4 * ε then 1 else ε ^ 2 / t ^ 2
  have hm_g2 : AEStronglyMeasurable g2 volume :=
    (Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const (measurable_const.div (measurable_id.pow_const 2))).aestronglyMeasurable
  by_cases hptop : p = ⊤
  · subst hptop; refine ⟨ε, 0, hε.le, le_rfl, ?_, fun h ↦ absurd rfl h⟩
    have hm_rev : AEStronglyMeasurable (fun t ↦ NeuralNetwork.relu t - ρ t) volume :=
      (NeuralNetwork.continuous_relu.sub
        (contDiff_reluSmoothSqrt hε).continuous).aestronglyMeasurable
    rw [eLpNorm_congr_norm_ae hm_val hm_rev (Eventually.of_forall fun t ↦ by
        simp only [Real.norm_eq_abs, abs_sub_comm]), eLpNorm_relu_sub_reluSmoothSqrt hε]
  · have h1p : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp
    have hp_pos : 0 < p.toReal := by linarith
    have hK1 := eLpNorm_even_rpow_tail_le (R := ε) (β := 1) (D := ε ^ 2) (q := p.toReal)
      hε (by positivity) hp_pos (by linarith) hm_val
      (fun t _ ↦ by
        rw [Real.rpow_one, sq, mul_div_cancel_right₀ _ hε.ne', abs_sub_comm]
        exact abs_relu_sub_reluSmoothSqrt_le hε t)
      (fun t ht ↦ by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, abs_sub_comm,
          abs_of_neg (sub_neg.mpr (relu_lt_reluSmoothSqrt hε t)), neg_sub]
        rcases le_total 0 t with ht0 | ht0
        · rw [NeuralNetwork.relu_eq_self_of_nonneg ht0, abs_of_nonneg ht0]
          exact (reluSmoothSqrt_sub_id_pos hε (hε.trans (by rwa [abs_of_nonneg ht0] at ht))).2
        · rw [NeuralNetwork.relu_eq_zero_of_nonpos ht0, sub_zero, abs_of_nonpos ht0]
          have hsub := reluSmoothSqrt_sub_neg ε (-t); rw [neg_neg] at hsub
          linarith [(reluSmoothSqrt_sub_id_pos hε
            (hε.trans (by rwa [abs_of_nonpos ht0] at ht))).2])
    have hK2 := eLpNorm_even_rpow_tail_le (R := 4 * ε) (β := 2) (D := 16 * ε ^ 2) (q := p.toReal)
      (by positivity) (by positivity) hp_pos (by linarith) hm_g2
      (fun t ht ↦ by
        simp only [g2, abs_le.mpr ht, ↓reduceIte, abs_one]
        rw [show (4 * ε) ^ (2 : ℝ) = 16 * ε ^ 2 by rw [Real.rpow_two]; ring,
          div_self (by positivity)])
      (fun t ht ↦ by
        simp only [g2, not_le.mpr ht, ↓reduceIte, abs_div, abs_pow, sq_abs]
        rw [Real.rpow_neg (abs_nonneg t), Real.rpow_two, div_eq_mul_inv, ← sq_abs t]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ε])
          (inv_nonneg.mpr (sq_nonneg |t|)))
    rw [ENNReal.ofReal_toReal hptop] at hK1 hK2
    exact ⟨_, _, Real.rpow_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg hε.le _) (by linarith))))) _,
      Real.rpow_nonneg (add_nonneg (by positivity) (mul_nonneg (by norm_num)
        (mul_nonneg (by positivity) (div_nonneg (Real.rpow_nonneg (by positivity) _)
          (by linarith))))) _, hK1, fun _ ↦ hK2⟩

private lemma secondDeriv_reluSmoothSqrt_bounds_27 {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : ε ≤ t) :
    (2 / 27 : ℝ) * ε ^ 2 * t ^ (-3 : ℝ) ≤ |deriv (deriv (reluSmoothSqrt ε)) t| ∧
      |deriv (deriv (reluSmoothSqrt ε)) t| ≤ 2 * ε ^ 2 * t ^ (-3 : ℝ) := by
  have ht_pos : 0 < t := hε.trans_le ht
  rw [abs_of_pos (secondDeriv_reluSmoothSqrt_pos hε t), secondDeriv_reluSmoothSqrt hε t]
  have hp1 := Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos ht_pos)
    (by linarith [sq_nonneg ε] : t ^ 2 ≤ t ^ 2 + 4 * ε ^ 2) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have hp2 := Real.rpow_le_rpow_of_nonpos (by positivity)
    (by nlinarith [ht] : t ^ 2 + 4 * ε ^ 2 ≤ (3 * t) ^ 2) (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have ht3 : ∀ c : ℝ, 0 < c → ((c * t) ^ 2) ^ (-(3 / 2 : ℝ)) = c ^ (-3 : ℝ) * t ^ (-3 : ℝ) :=
    fun c hc ↦ by
      rw [← Real.rpow_natCast (c * t) 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Real.mul_rpow hc.le ht_pos.le]
  rw [show t ^ 2 = (1 * t) ^ 2 by ring, ht3 1 one_pos, Real.one_rpow, one_mul] at hp1
  rw [ht3 3 (by norm_num), show (3 : ℝ) ^ (-3 : ℝ) = 1 / 27 by norm_num] at hp2
  exact ⟨(mul_le_mul_of_nonneg_left hp2 (by positivity)).trans_eq' (by ring),
    (mul_le_mul_of_nonneg_left hp1 (by positivity)).trans_eq (by ring)⟩

private lemma reluSmoothSqrt_lem_bound_of_ge_eps {ε : ℝ} (hε : 0 < ε) {x₀ : ℝ} (hx₀ : ε ≤ x₀)
    {y : EReal} (hy : ((2 * x₀ : ℝ) : EReal) ≤ y) {p : ℝ≥0∞} (hp : 1 < p) :
    let q := p.toReal
    eLpNorm (fun t ↦ reluSmoothSqrt ε t - twoTangentApprox (reluSmoothSqrt ε) (x₀ : EReal) y t) p
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
      ENNReal.ofReal (if p = ⊤ then 108 else 108 * (q - 1) ^ (-1 / q)) *
        eLpNorm (deriv (deriv (reluSmoothSqrt ε))) (tangentValExp p)
          (volume.restrict (erealIoo (x₀ : EReal) y)) ∧
    eLpNorm (fun t ↦ deriv (reluSmoothSqrt ε) t -
        deriv (twoTangentApprox (reluSmoothSqrt ε) (x₀ : EReal) y) t) p
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
      ENNReal.ofReal (if p = ⊤ then 1 else 1728 * (2 * q - 1) ^ (-1 / q)) *
        eLpNorm (deriv (deriv (reluSmoothSqrt ε))) (tangentDerivExp p)
          (volume.restrict (erealIoo (x₀ : EReal) y)) := by
  let ρ := reluSmoothSqrt ε; have hrho := inAsymptoticClass_reluSmoothSqrt hε
  have hx₀_pos : 0 < x₀ := hε.trans_le hx₀
  have hxy : (x₀ : EReal) < y := (EReal.coe_lt_coe_iff.mpr (by linarith)).trans_le hy
  have hsub_double : Set.Ioo x₀ (2 * x₀) ⊆ erealIoo (x₀ : EReal) y := fun _ ht ↦
    ⟨EReal.coe_lt_coe_iff.mpr ht.1, (EReal.coe_lt_coe_iff.mpr ht.2).trans_le hy⟩
  have hlow_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal ((1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (r⁻¹ - 3)) ≤
      eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal r)
        (volume.restrict (erealIoo (x₀ : EReal) y)) := fun r hr ↦ by
    have hlow := eLpNorm_ge_of_const_Ioo (measurable_secondDeriv hrho).aestronglyMeasurable
      (a := x₀) (b := 2 * x₀) (m := (1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (-3 : ℝ)) (r := r) (by linarith)
      (by positivity) hr (fun t ht ↦ by
        have hpow := Real.rpow_le_rpow_of_nonpos (hx₀_pos.trans ht.1) ht.2.le
          (by norm_num : (-3 : ℝ) ≤ 0)
        have h23 : (2 * x₀) ^ (-3 : ℝ) = (1 / 8 : ℝ) * x₀ ^ (-3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hx₀_pos.le]; norm_num
        calc (1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (-3 : ℝ) =
              (2 / 27 : ℝ) * ε ^ 2 * ((1 / 8 : ℝ) * x₀ ^ (-3 : ℝ)) := by ring
          _ ≤ (2 / 27 : ℝ) * ε ^ 2 * t ^ (-3 : ℝ) := by gcongr; rwa [← h23]
          _ ≤ |deriv (deriv ρ) t| :=
              (secondDeriv_reluSmoothSqrt_bounds_27 hε (hx₀.trans ht.1.le)).1) hsub_double
    rwa [show 2 * x₀ - x₀ = x₀ by ring, mul_assoc, ← Real.rpow_add hx₀_pos,
      show -3 + r⁻¹ = r⁻¹ - 3 by ring] at hlow
  have hval_pt : ∀ t ∈ erealIoo (x₀ : EReal) y,
      |ρ t - twoTangentApprox ρ (x₀ : EReal) y t| ≤ ε ^ 2 * t ^ (-1 : ℝ) := fun t ht ↦ by
    have ht_pos := hx₀_pos.trans (EReal.coe_lt_coe_iff.mp ht.1)
    have hlt := twoTangentApprox_lt_self_of_pos zero_lt_one hrho
      (fun s _ ↦ secondDeriv_reluSmoothSqrt_pos hε s) bot_le le_top ht
    have hge := relu_le_twoTangentApprox_reluSmoothSqrt hε hxy ht
    rw [NeuralNetwork.relu_eq_self_of_nonneg ht_pos.le] at hge
    rw [abs_of_pos (sub_pos.mpr hlt), Real.rpow_neg_one, ← div_eq_mul_inv]
    exact (sub_le_sub_left hge _).trans (reluSmoothSqrt_sub_id_pos hε ht_pos).2
  have hm_val : AEStronglyMeasurable (fun t ↦ ρ t - twoTangentApprox ρ (x₀ : EReal) y t)
      (volume.restrict (erealIoo (x₀ : EReal) y)) :=
    (hrho.continuous.measurable.sub (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable
  by_cases hptop : p = ⊤
  · subst hptop; simp only [↓reduceIte]
    have htop_ub : eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ (x₀ : EReal) y t) ⊤
        (volume.restrict (erealIoo (x₀ : EReal) y)) ≤ ENNReal.ofReal (ε ^ 2 * x₀ ^ (-1 : ℝ)) := by
      rw [eLpNorm_exponent_top hm_val]
      refine eLpNormEssSup_le_of_ae_bound
        ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono fun t ht ↦ ?_)
      rw [Real.norm_eq_abs]; exact (hval_pt t ht).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx₀_pos (EReal.coe_lt_coe_iff.mp ht.1).le (by norm_num))
        (sq_nonneg ε))
    have hlo_top := hlow_r (1 / 2) (by norm_num)
    rw [← tangentValExp_top, show (1 / 2 : ℝ)⁻¹ - 3 = -1 by norm_num] at hlo_top
    have hL : 0 < (1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (-1 : ℝ) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hx₀_pos _)
    refine ⟨eLpNorm_le_of_upper_lower (by positivity) hL (by
      rw [div_le_iff₀ hL]; ring_nf; rfl) htop_ub hlo_top,
      eLpNorm_top_deriv_le_of_one_le zero_lt_one hrho _ _ le_rfl⟩
  · simp only [hptop, ↓reduceIte]
    have h1p : 1 < p.toReal := by simpa using ENNReal.toReal_strict_mono hptop hp
    have hq_pos : 0 < p.toReal := by linarith
    have hsub_ioi : erealIoo (x₀ : EReal) y ⊆ Set.Ioi x₀ :=
      fun _ ht ↦ EReal.coe_lt_coe_iff.mp ht.1
    have h_rpow_lp : ∀ (β C : ℝ), 0 ≤ C → 1 < β * p.toReal →
        eLpNorm (fun t : ℝ ↦ C * t ^ (-β)) p (volume.restrict (erealIoo (x₀ : EReal) y)) ≤
          ENNReal.ofReal (C * (β * p.toReal - 1) ^ (-1 / p.toReal) *
            x₀ ^ (1 / p.toReal - β)) := fun β C hC hβp ↦ by
      rw [← ENNReal.ofReal_toReal hptop]
      refine (eLpNorm_mono_measure (fun t : ℝ ↦ C * t ^ (-β))
        (p := ENNReal.ofReal p.toReal) (Measure.restrict_mono hsub_ioi le_rfl)).trans_eq ?_
      change eLpNorm (C • fun t : ℝ ↦ t ^ (-β)) _ _ = _
      rw [eLpNorm_const_smul, eLpNorm_rpow_neg_Ioi hq_pos hβp hx₀_pos,
        Real.eNorm_eq_ofReal hC, ← ENNReal.ofReal_mul hC, ENNReal.toReal_ofReal hq_pos.le]
      congr 1; ring
    have hval_ub := (eLpNorm_mono_ae_real hm_val
      ((ae_restrict_mem (isOpen_erealIoo _ _).measurableSet).mono fun t ht ↦
        (Real.norm_eq_abs _).trans_le (hval_pt t ht))).trans
      (by simpa [one_div] using h_rpow_lp 1 (ε ^ 2) (sq_nonneg ε) (by linarith))
    have hlo₂ := hlow_r (p.toReal / (2 * p.toReal + 1)) (by positivity)
    rw [← tangentValExp_of_ne_top hptop, show (p.toReal / (2 * p.toReal + 1))⁻¹ - 3 =
      1 / p.toReal - 1 by field_simp [hq_pos.ne']; ring] at hlo₂
    have hL2 : 0 < (1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (1 / p.toReal - 1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hx₀_pos _)
    have hp1_nn : 0 ≤ p.toReal - 1 := by linarith
    refine ⟨eLpNorm_le_of_upper_lower (mul_nonneg (mul_nonneg (sq_nonneg _)
      (Real.rpow_nonneg hp1_nn _)) (Real.rpow_nonneg hx₀_pos.le _)) hL2 (by
        simp only [one_div] at hL2 ⊢; rw [div_le_iff₀ hL2]; ring_nf; rfl) hval_ub hlo₂, ?_⟩
    have hc_le : tangentCross ρ (x₀ : EReal) y ≤ 4 * x₀ := by
      have : √(x₀ ^ 2 + 4 * ε ^ 2) ≤ 3 * x₀ :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hx₀]⟩
      linarith [tangentCross_reluSmoothSqrt_le_add_sqrt hε x₀ hxy]
    have hm_der : AEStronglyMeasurable
        (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ (x₀ : EReal) y) t)
        (volume.restrict (erealIoo (x₀ : EReal) y)) :=
      hrho.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox _ _ _ _)
    have hae_d : ∀ᵐ t ∂(volume.restrict (erealIoo (x₀ : EReal) y)),
        ‖deriv ρ t - deriv (twoTangentApprox ρ (x₀ : EReal) y) t‖ ≤
          (16 * ε ^ 2) * t ^ (-2 : ℝ) := by
      filter_upwards [ae_restrict_mem (isOpen_erealIoo _ _).measurableSet,
        compl_mem_ae_iff.mpr (measure_singleton (tangentCross ρ (x₀ : EReal) y))] with t ht htc
      have ht_x := EReal.coe_lt_coe_iff.mp ht.1; have ht_pos := hx₀_pos.trans ht_x
      rw [Real.norm_eq_abs]
      rcases lt_or_gt_of_ne htc with hlt | hgt
      · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv, extSlope_coe]
        have hd_lt := (strictMono_of_deriv_pos (secondDeriv_reluSmoothSqrt_pos hε)) ht_x
        have h_est : |deriv ρ t - deriv ρ x₀| ≤ ε ^ 2 / x₀ ^ 2 := by
          rw [abs_of_pos (sub_pos.mpr hd_lt)]
          linarith [(one_sub_deriv_reluSmoothSqrt_pos hε hx₀_pos).2,
            (deriv_reluSmoothSqrt_mem_Ioo hε t).2]
        have ht4 := pow_le_pow_left₀ ht_pos.le (hlt.le.trans hc_le) 2
        calc |deriv ρ t - deriv ρ x₀| ≤ (16 * ε ^ 2) * (1 / (4 * x₀) ^ 2) :=
              h_est.trans_eq (by field_simp [hx₀_pos.ne']; norm_num)
          _ ≤ (16 * ε ^ 2) * (1 / t ^ 2) := by gcongr
          _ = (16 * ε ^ 2) * t ^ (-2 : ℝ) := by rw [Real.rpow_neg ht_pos.le, Real.rpow_two, one_div]
      · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv]
        have h_lo_hi : deriv ρ t < extSlope ρ y ∧ extSlope ρ y ≤ 1 := by
          cases y using EReal.rec with
          | bot => exact absurd ht.2 (not_lt_of_ge bot_le)
          | top => rw [extSlope_top, (reluSmoothSqrt_slant_params hε).2.2.1]; exact
              ⟨(deriv_reluSmoothSqrt_mem_Ioo hε t).2, le_rfl⟩
          | coe y₀ => rw [extSlope_coe]; exact ⟨strictMono_of_deriv_pos
              (secondDeriv_reluSmoothSqrt_pos hε) (EReal.coe_lt_coe_iff.mp ht.2),
              (deriv_reluSmoothSqrt_mem_Ioo hε y₀).2.le⟩
        have h_est : |deriv ρ t - extSlope ρ y| ≤ 1 - deriv ρ t := by
          rw [abs_sub_comm, abs_of_pos (sub_pos.mpr h_lo_hi.1)]; linarith [h_lo_hi.2]
        calc |deriv ρ t - extSlope ρ y| ≤ ε ^ 2 / t ^ 2 :=
              h_est.trans (one_sub_deriv_reluSmoothSqrt_pos hε ht_pos).2
          _ ≤ (16 * ε ^ 2) / t ^ 2 := by gcongr; nlinarith [sq_nonneg ε]
          _ = (16 * ε ^ 2) * t ^ (-2 : ℝ) := by
              rw [Real.rpow_neg ht_pos.le, Real.rpow_two, div_eq_mul_inv]
    have hder := (eLpNorm_mono_ae_real hm_der hae_d).trans
      (by simpa [one_div] using h_rpow_lp 2 (16 * ε ^ 2) (by positivity) (by linarith))
    have hlo₁ := hlow_r (p.toReal / (p.toReal + 1)) (by positivity)
    rw [← tangentDerivExp_of_ne_top hptop, show (p.toReal / (p.toReal + 1))⁻¹ - 3 =
      1 / p.toReal - 2 by field_simp [hq_pos.ne']; ring] at hlo₁
    have hL1 : 0 < (1 / 108 : ℝ) * ε ^ 2 * x₀ ^ (1 / p.toReal - 2) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hx₀_pos _)
    have hp2_nn : 0 ≤ 2 * p.toReal - 1 := by linarith
    refine eLpNorm_le_of_upper_lower (mul_nonneg (mul_nonneg (by positivity)
      (Real.rpow_nonneg hp2_nn _)) (Real.rpow_nonneg hx₀_pos.le _)) hL1 ?_ hder hlo₁
    simp only [one_div] at hL1 ⊢; rw [div_le_iff₀ hL1]; ring_nf; rfl

private lemma reluSmoothSqrt_lem_bound_straddle {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 < p)
    {K₁ K₂ m₀ : ℝ} (hK1 : 0 ≤ K₁) (hK2 : 0 ≤ K₂) (hm₀ : 0 < m₀)
    (hK1_le : eLpNorm (fun t ↦ reluSmoothSqrt ε t - NeuralNetwork.relu t) p volume ≤
      ENNReal.ofReal K₁)
    (hK2_le : p ≠ ⊤ →
      eLpNorm (fun t ↦ if |t| ≤ 4 * ε then (1 : ℝ) else ε ^ 2 / t ^ 2) p volume ≤
        ENNReal.ofReal K₂)
    (hpinch : ∀ t ∈ Set.Ioo ε (2 * ε), m₀ ≤ |deriv (deriv (reluSmoothSqrt ε)) t|)
    {x y : EReal} (hx_lt : x < (ε : EReal)) (hy_gt : ((2 * ε : ℝ) : EReal) < y) :
    eLpNorm (fun t ↦ reluSmoothSqrt ε t - twoTangentApprox (reluSmoothSqrt ε) x y t) p
        (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal (K₁ / (m₀ * ε ^ (tangentValExp p).toReal⁻¹)) *
        eLpNorm (deriv (deriv (reluSmoothSqrt ε))) (tangentValExp p)
          (volume.restrict (erealIoo x y)) ∧
    eLpNorm (fun t ↦ deriv (reluSmoothSqrt ε) t -
        deriv (twoTangentApprox (reluSmoothSqrt ε) x y) t) p
        (volume.restrict (erealIoo x y)) ≤
      ENNReal.ofReal (if p = ⊤ then 1 else K₂ / (m₀ * ε ^ (tangentDerivExp p).toReal⁻¹)) *
        eLpNorm (deriv (deriv (reluSmoothSqrt ε))) (tangentDerivExp p)
          (volume.restrict (erealIoo x y)) := by
  let ρ := reluSmoothSqrt ε; have hrho := inAsymptoticClass_reluSmoothSqrt hε
  have hxy : x < y := hx_lt.trans ((EReal.coe_lt_coe_iff.mpr (by linarith)).trans hy_gt)
  have hsub_eps : Set.Ioo ε (2 * ε) ⊆ erealIoo x y := fun t ht ↦
    ⟨hx_lt.trans (EReal.coe_lt_coe_iff.mpr ht.1), (EReal.coe_lt_coe_iff.mpr ht.2).trans hy_gt⟩
  have hlow_r : ∀ r : ℝ, 0 < r → ENNReal.ofReal (m₀ * ε ^ r⁻¹) ≤
      eLpNorm (deriv (deriv ρ)) (ENNReal.ofReal r) (volume.restrict (erealIoo x y)) :=
    fun r hr ↦ by
      simpa [show 2 * ε - ε = ε by ring] using
        eLpNorm_ge_of_const_Ioo (measurable_secondDeriv hrho).aestronglyMeasurable
          (a := ε) (b := 2 * ε) (m := m₀) (r := r) (by linarith) hm₀.le hr hpinch hsub_eps
  have hm1 : AEStronglyMeasurable (fun t ↦ ρ t - twoTangentApprox ρ x y t)
      (volume.restrict (erealIoo x y)) :=
    (hrho.continuous.measurable.sub (measurable_twoTangentApprox _ _ _)).aestronglyMeasurable
  have hval_ub : eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ x y t) p
      (volume.restrict (erealIoo x y)) ≤ ENNReal.ofReal K₁ := by
    have hae : ∀ᵐ t ∂(volume.restrict (erealIoo x y)),
        ‖ρ t - twoTangentApprox ρ x y t‖ ≤ ρ t - NeuralNetwork.relu t := by
      filter_upwards [ae_restrict_mem (isOpen_erealIoo _ _).measurableSet] with t ht
      have hlt := twoTangentApprox_lt_self_of_pos zero_lt_one hrho
        (fun s _ ↦ secondDeriv_reluSmoothSqrt_pos hε s) bot_le le_top ht
      have hge := relu_le_twoTangentApprox_reluSmoothSqrt hε hxy ht
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hlt)]; linarith
    exact (eLpNorm_mono_ae_real hm1 hae).trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans hK1_le)
  have hlo := hlow_r (tangentValExp p).toReal (tangentValExp_toReal_pos (zero_lt_one.trans hp))
  rw [ENNReal.ofReal_toReal (tangentValExp_ne_top p)] at hlo
  refine ⟨eLpNorm_le_of_upper_lower hK1 (mul_pos hm₀ (Real.rpow_pos_of_pos hε _))
    le_rfl hval_ub hlo, ?_⟩
  by_cases hptop : p = ⊤
  · subst hptop; simpa using eLpNorm_top_deriv_le_of_one_le zero_lt_one hrho x y le_rfl
  · simp only [hptop, ↓reduceIte]
    have hc_lo := tangentCross_reluSmoothSqrt_neg_two_eps_lt hε hx_lt hy_gt
    have hc_hi : tangentCross ρ x y ≤ 4 * ε := by
      cases x using EReal.rec with
      | bot =>
        have hsl := extSlope_lt_extSlope_of_pos zero_lt_one hrho
          (fun s _ ↦ secondDeriv_reluSmoothSqrt_pos hε s) le_rfl hxy le_top
        have hsl_pos : 0 < extSlope ρ y := by
          change extSlope ρ ⊥ < extSlope ρ y at hsl
          rwa [extSlope_bot, (reluSmoothSqrt_slant_params hε).1] at hsl
        have hge_y := extTangent_reluSmoothSqrt_ge_self hε hy_gt
        have heq_y : extTangent ρ y (tangentCross ρ ⊥ y) = 0 := by
          rw [← extTangent_tangentCross_eq hsl.ne, extTangent_bot,
            slantAsymptoteNeg_reluSmoothSqrt hε]
        have hdiff : extTangent ρ y (2 * ε) - extTangent ρ y (tangentCross ρ ⊥ y) =
            extSlope ρ y * (2 * ε - tangentCross ρ ⊥ y) := by simp only [extTangent_def]; ring
        nlinarith
      | top => exact absurd hx_lt (not_lt_of_ge le_top)
      | coe x₀ =>
        have hx₀_lt := EReal.coe_lt_coe_iff.mp hx_lt
        refine (tangentCross_reluSmoothSqrt_le_add_sqrt hε x₀ hxy).trans ?_
        rcases le_or_gt 0 x₀ with hx0 | hx0
        · have hsq : √(x₀ ^ 2 + 4 * ε ^ 2) ≤ 3 * ε :=
            Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [hx₀_lt]⟩
          linarith
        · have hsq : √(x₀ ^ 2 + 4 * ε ^ 2) ≤ -x₀ + 2 * ε :=
            Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
          linarith
    let g2 : ℝ → ℝ := fun t ↦ if |t| ≤ 4 * ε then 1 else ε ^ 2 / t ^ 2
    have hm_der : AEStronglyMeasurable (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t)
        (volume.restrict (erealIoo x y)) :=
      hrho.continuous_deriv.aestronglyMeasurable.sub
        (aestronglyMeasurable_deriv_twoTangentApprox _ _ _ _)
    have hae_d : ∀ᵐ t ∂(volume.restrict (erealIoo x y)),
        ‖deriv ρ t - deriv (twoTangentApprox ρ x y) t‖ ≤ g2 t := by
      filter_upwards [ae_restrict_mem (isOpen_erealIoo _ _).measurableSet,
        compl_mem_ae_iff.mpr (measure_singleton (tangentCross ρ x y))] with t ht htc
      rw [Real.norm_eq_abs]; have h01_t := deriv_reluSmoothSqrt_mem_Ioo hε t
      have h_slope_x : 0 ≤ extSlope ρ x ∧ extSlope ρ x < deriv ρ t := by
        have hlt_x := extSlope_lt_extSlope_of_pos zero_lt_one hrho
          (fun s _ ↦ secondDeriv_reluSmoothSqrt_pos hε s) bot_le ht.1 le_top
        rw [extSlope_coe] at hlt_x; refine ⟨?_, hlt_x⟩
        cases x using EReal.rec with
        | bot => rw [extSlope_bot, (reluSmoothSqrt_slant_params hε).1]
        | top => exact absurd hx_lt (not_lt_of_ge le_top)
        | coe x₀ => rw [extSlope_coe]; exact (deriv_reluSmoothSqrt_mem_Ioo hε x₀).1.le
      have h_slope_y : deriv ρ t < extSlope ρ y ∧ extSlope ρ y ≤ 1 := by
        have hlt_y := extSlope_lt_extSlope_of_pos zero_lt_one hrho
          (fun s _ ↦ secondDeriv_reluSmoothSqrt_pos hε s) bot_le ht.2 le_top
        rw [extSlope_coe] at hlt_y; refine ⟨hlt_y, ?_⟩
        cases y using EReal.rec with
        | bot => exact absurd hy_gt (not_lt_of_ge bot_le)
        | top => rw [extSlope_top, (reluSmoothSqrt_slant_params hε).2.2.1]
        | coe y₀ => rw [extSlope_coe]; exact (deriv_reluSmoothSqrt_mem_Ioo hε y₀).2.le
      by_cases h4 : |t| ≤ 4 * ε
      · simp only [g2, h4, ↓reduceIte]
        rcases lt_or_gt_of_ne htc with hlt | hgt
        · rw [(hasDerivAt_twoTangentApprox_of_lt hlt).deriv, abs_le]; constructor <;> linarith
        · rw [(hasDerivAt_twoTangentApprox_of_gt hgt).deriv, abs_le]; constructor <;> linarith
      · simp only [g2, h4, ↓reduceIte]; have h4gt : 4 * ε < |t| := not_le.mp h4
        have ht0 : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at h4gt; linarith
        rcases lt_or_gt_of_ne ht0 with h_neg | h_pos
        · rw [abs_of_neg h_neg] at h4gt
          rw [(hasDerivAt_twoTangentApprox_of_lt (by linarith)).deriv,
            abs_of_pos (sub_pos.mpr h_slope_x.2)]
          have h1 := (one_sub_deriv_reluSmoothSqrt_pos hε (by linarith : 0 < -t)).2
          rw [← deriv_reluSmoothSqrt_neg hε (-t), neg_neg] at h1
          exact (by linarith [h_slope_x.1] : deriv ρ t - extSlope ρ x ≤ deriv ρ t).trans
            (h1.trans_eq (by rw [neg_sq]))
        · rw [abs_of_pos h_pos] at h4gt
          rw [(hasDerivAt_twoTangentApprox_of_gt (by linarith)).deriv, abs_sub_comm,
            abs_of_pos (sub_pos.mpr h_slope_y.1)]
          exact (sub_le_sub_right h_slope_y.2 _).trans
            (one_sub_deriv_reluSmoothSqrt_pos hε h_pos).2
    have hder_ub := (eLpNorm_mono_ae_real hm_der hae_d).trans
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hK2_le hptop))
    have hlo_d := hlow_r (tangentDerivExp p).toReal
      (tangentDerivExp_toReal_pos (zero_lt_one.trans hp))
    rw [ENNReal.ofReal_toReal (tangentDerivExp_ne_top p)] at hlo_d
    exact eLpNorm_le_of_upper_lower hK2 (mul_pos hm₀ (Real.rpow_pos_of_pos hε _))
      le_rfl hder_ub hlo_d

/-- Global Lemma 2 for `reluSmoothSqrt ε` (`ε > 0`) on `ℝ` for every
`p ∈ (1, ∞]`. -/
theorem exists_hasTangentBounds_reluSmoothSqrt {ε : ℝ} (hε : 0 < ε) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ A B : ℝ,
      HasTangentBounds (reluSmoothSqrt ε) (compatiblePartition_reluSmoothSqrt hε) p A B := by
  let ρ := reluSmoothSqrt ε; have hrho := inAsymptoticClass_reluSmoothSqrt hε
  obtain ⟨K₁, K₂, hK1, hK2, hK1_le, hK2_le⟩ := eLpNorm_reluSmoothSqrt_sub_relu hε hp
  let m₀ : ℝ := 2 / (27 * ε); let M₀ : ℝ := 1 / (4 * ε)
  have hm₀_pos : 0 < m₀ := by positivity
  have hmM₀ : m₀ ≤ M₀ := by
    dsimp [m₀, M₀]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have hMm₀_le : M₀ / m₀ ≤ 216 := by
    rw [div_le_iff₀ hm₀_pos]; dsimp [m₀, M₀]; field_simp [hε.ne']; norm_num
  have hpinch_0 : ∀ t ∈ Set.Ioo (-(2 * ε)) (2 * ε),
      m₀ ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ M₀ := fun t ht ↦ by
    rw [abs_of_pos (secondDeriv_reluSmoothSqrt_pos hε t), secondDeriv_reluSmoothSqrt hε t]
    have htabs : |t| ≤ 2 * ε := (abs_lt.mpr ht).le
    have hsq : t ^ 2 ≤ 4 * ε ^ 2 := (sq_abs t).symm ▸ by nlinarith [abs_nonneg t]
    have hlo : (1 / 27 : ℝ) * ε ^ (-3 : ℝ) ≤ (t ^ 2 + 4 * ε ^ 2) ^ (-(3 / 2 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (show t ^ 2 + 4 * ε ^ 2 ≤ (3 * ε) ^ 2 by nlinarith [hsq])
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      have h2 : ((3 * ε) ^ 2) ^ (-(3 / 2 : ℝ)) = (1 / 27 : ℝ) * ε ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast (3 * ε) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Real.mul_rpow (by norm_num) hε.le]
        norm_num
      exact h2 ▸ h1
    have hhi : (t ^ 2 + 4 * ε ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (1 / 8 : ℝ) * ε ^ (-3 : ℝ) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith [sq_nonneg t] : (2 * ε) ^ 2 ≤ t ^ 2 + 4 * ε ^ 2)
        (by norm_num : -(3 / 2 : ℝ) ≤ 0)
      have h2 : ((2 * ε) ^ 2) ^ (-(3 / 2 : ℝ)) = (1 / 8 : ℝ) * ε ^ (-3 : ℝ) := by
        rw [← Real.rpow_natCast (2 * ε) 2, ← Real.rpow_mul (by positivity),
          show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num, Real.mul_rpow (by norm_num) hε.le]
        norm_num
      exact h1.trans_eq h2
    have hε3 : ε ^ 2 * ε ^ (-3 : ℝ) = ε⁻¹ := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_add hε, show (2 : ℕ) + (-3 : ℝ) = -1 by norm_num,
        Real.rpow_neg_one]
    exact ⟨(mul_le_mul_of_nonneg_left hlo (by positivity)).trans_eq' (by
        dsimp [m₀]
        calc 2 * ε ^ 2 * ((1 / 27 : ℝ) * ε ^ (-3 : ℝ))
            = (2 / 27 : ℝ) * (ε ^ 2 * ε ^ (-3 : ℝ)) := by ring
          _ = 2 / (27 * ε) := by rw [hε3]; ring),
      (mul_le_mul_of_nonneg_left hhi (by positivity)).trans_eq (by
        dsimp [M₀]
        calc 2 * ε ^ 2 * ((1 / 8 : ℝ) * ε ^ (-3 : ℝ))
            = (1 / 4 : ℝ) * (ε ^ 2 * ε ^ (-3 : ℝ)) := by ring
          _ = 1 / (4 * ε) := by rw [hε3]; ring)⟩
  let q := p.toReal
  let A₁ : ℝ := if p = ⊤ then (216 / 2) * 4 else (216 / 2) * (2 : ℝ) ^ ((2 : ℝ) + q⁻¹)
  let B₁ : ℝ := if p = ⊤ then 1 else 216 * (2 : ℝ) ^ ((1 : ℝ) + q⁻¹)
  let A₂ : ℝ := if p = ⊤ then 108 else 108 * (q - 1) ^ (-1 / q)
  let B₂ : ℝ := if p = ⊤ then 1 else 1728 * (2 * q - 1) ^ (-1 / q)
  let A₃ : ℝ := K₁ / (m₀ * ε ^ (tangentValExp p).toReal⁻¹)
  let B₃ : ℝ := if p = ⊤ then 1 else K₂ / (m₀ * ε ^ (tangentDerivExp p).toReal⁻¹)
  let A := max A₁ (max A₂ A₃); let B := max B₁ (max B₂ B₃)
  have hA1 : A₁ ≤ A := le_max_left _ _
  have hA2 : A₂ ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hA3 : A₃ ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hB1 : B₁ ≤ B := le_max_left _ _
  have hB2 : B₂ ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB3 : B₃ ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have h_pos_side : ∀ {x y : EReal}, x < y →
      (((-(2 * ε) : ℝ) : EReal) ≤ x ∧ y ≤ ((2 * ε : ℝ) : EReal) ∨ (ε : EReal) ≤ x ∨
        x < (ε : EReal) ∧ ((2 * ε : ℝ) : EReal) < y) →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ x y t) p (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal A * eLpNorm (deriv (deriv ρ)) (tangentValExp p)
          (volume.restrict (erealIoo x y)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) p
          (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal B * eLpNorm (deriv (deriv ρ)) (tangentDerivExp p)
          (volume.restrict (erealIoo x y)) := by
    intro x y hxy hcase
    rcases hcase with ⟨hx2, hy2⟩ | hx_ge | ⟨hx_lt, hy_gt⟩
    · obtain ⟨x₀, y₀, rfl, rfl, hx₀, hxy₀, hy₀⟩ := ereal_coe_of_le_lt hx2 hxy hy2
      obtain ⟨hv, hd⟩ := pinched_tangent_bounds zero_lt_one hrho hm₀_pos hmM₀ hMm₀_le hpinch_0
        hx₀ hxy₀ hy₀ hp0
      exact ⟨hv.trans (ofReal_mul_le (by simpa [A₁, q] using hA1)),
        hd.trans (ofReal_mul_le (by simpa [B₁, q] using hB1))⟩
    · obtain ⟨x₀, rfl, hx₀⟩ := ereal_coe_of_le_lt_left hx_ge hxy
      by_cases hy2x : y ≤ ((2 * x₀ : ℝ) : EReal)
      · obtain ⟨x', y₀, hx', hy', -, hxy₀, hy₀⟩ := ereal_coe_of_le_lt hx_ge hxy hy2x
        obtain rfl := EReal.coe_injective hx'; subst hy'; have hx₀_pos := hε.trans_le hx₀
        let m := (2 / 27 : ℝ) * ε ^ 2 * (2 * x₀) ^ (-3 : ℝ)
        let M := 2 * ε ^ 2 * x₀ ^ (-3 : ℝ)
        have h23 : (2 * x₀) ^ (-3 : ℝ) = (1 / 8 : ℝ) * x₀ ^ (-3 : ℝ) := by
          rw [Real.mul_rpow (by norm_num) hx₀_pos.le]; norm_num
        have hmM : m ≤ M := by
          dsimp [m, M]; rw [h23]; nlinarith [sq_nonneg ε, Real.rpow_pos_of_pos hx₀_pos (-3 : ℝ)]
        have hratio : M / m ≤ 216 := by
          dsimp [m, M]; rw [h23, div_le_iff₀ (by positivity)]
          nlinarith [sq_nonneg ε, Real.rpow_pos_of_pos hx₀_pos (-3 : ℝ)]
        have hpinch : ∀ t ∈ Set.Ioo x₀ (2 * x₀),
            m ≤ |deriv (deriv ρ) t| ∧ |deriv (deriv ρ) t| ≤ M := fun t ht ↦ by
          have hb := secondDeriv_reluSmoothSqrt_bounds_27 hε (hx₀.trans ht.1.le)
          exact ⟨le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
              (hx₀_pos.trans ht.1) ht.2.le (by norm_num)) (by positivity)) hb.1,
            hb.2.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx₀_pos
              ht.1.le (by norm_num)) (by positivity))⟩
        obtain ⟨hv, hd⟩ := pinched_tangent_bounds zero_lt_one hrho (by positivity) hmM hratio
          hpinch le_rfl hxy₀ hy₀ hp0
        exact ⟨hv.trans (ofReal_mul_le (by simpa [A₁, q] using hA1)),
          hd.trans (ofReal_mul_le (by simpa [B₁, q] using hB1))⟩
      · obtain ⟨hv, hd⟩ := reluSmoothSqrt_lem_bound_of_ge_eps hε hx₀ (not_le.mp hy2x).le hp
        exact ⟨hv.trans (ofReal_mul_le (by simpa [A₂, q] using hA2)),
          hd.trans (ofReal_mul_le (by simpa [B₂, q] using hB2))⟩
    · obtain ⟨hv, hd⟩ := reluSmoothSqrt_lem_bound_straddle hε hp hK1 hK2 hm₀_pos hK1_le hK2_le
        (fun t ht ↦ (hpinch_0 t ⟨by linarith [ht.1], ht.2⟩).1) hx_lt hy_gt
      exact ⟨hv.trans (ofReal_mul_le hA3), hd.trans (ofReal_mul_le (by simpa [B₃] using hB3))⟩
  have hsym := eLpNorm_comp_neg_affine zero_lt_one hrho (σ := 1) (c := -1) (by norm_num)
    (fun u ↦ by linarith [reluSmoothSqrt_sub_neg ε u])
  have h_all : ∀ {x y : EReal}, x < y →
      eLpNorm (fun t ↦ ρ t - twoTangentApprox ρ x y t) p (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal A * eLpNorm (deriv (deriv ρ)) (tangentValExp p)
          (volume.restrict (erealIoo x y)) ∧
      eLpNorm (fun t ↦ deriv ρ t - deriv (twoTangentApprox ρ x y) t) p
          (volume.restrict (erealIoo x y)) ≤
        ENNReal.ofReal B * eLpNorm (deriv (deriv ρ)) (tangentDerivExp p)
          (volume.restrict (erealIoo x y)) := fun {x y} hxy ↦ by
    rcases le_or_gt (ε : EReal) x with hx_ge | hx_lt
    · exact h_pos_side hxy (Or.inr (Or.inl hx_ge))
    · rcases le_or_gt y ((-ε : ℝ) : EReal) with hy_le | hy_gt
      · rw [(hsym x y p).1, (hsym x y p).2.1, (hsym x y (tangentValExp p)).2.2,
          (hsym x y (tangentDerivExp p)).2.2]
        exact h_pos_side (EReal.neg_lt_neg_iff.mpr hxy)
          (Or.inr (Or.inl (by simpa using EReal.neg_le_neg_iff.mpr hy_le)))
      · by_cases h_in : ((-(2 * ε) : ℝ) : EReal) ≤ x ∧ y ≤ ((2 * ε : ℝ) : EReal)
        · exact h_pos_side hxy (Or.inl h_in)
        · by_cases hy2 : ((2 * ε : ℝ) : EReal) < y
          · exact h_pos_side hxy (Or.inr (Or.inr ⟨hx_lt, hy2⟩))
          · have hx2 : x < (-(2 * ε) : ℝ) := by
              by_contra hge; exact h_in ⟨not_lt.mp hge, not_lt.mp hy2⟩
            rw [(hsym x y p).1, (hsym x y p).2.1, (hsym x y (tangentValExp p)).2.2,
              (hsym x y (tangentDerivExp p)).2.2]
            exact h_pos_side (EReal.neg_lt_neg_iff.mpr hxy) (Or.inr (Or.inr
              ⟨by simpa using EReal.neg_lt_neg_iff.mpr hy_gt,
                by simpa using EReal.neg_lt_neg_iff.mpr hx2⟩))
  exact ⟨A, B, le_trans (by dsimp [A₁]; split_ifs <;> positivity) hA1,
    le_trans (by dsimp [B₁]; split_ifs <;> positivity) hB1,
    fun _ _ _ _ hxy _ ↦ (h_all hxy).1, fun _ _ _ _ hxy _ ↦ (h_all hxy).2⟩

end ReluSmoothSqrtGlobalLemmaTwo

end Papers.arxiv_2303_11617

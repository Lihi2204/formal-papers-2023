module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.DeformedODE
public import Papers.arxiv_2311_04065.ExactSolutions
public import Papers.arxiv_2311_04065.Residue
public import Papers.arxiv_2311_04065.Transcendental
public import Papers.arxiv_2311_04065.EnvelopesMajorantIterates
public import Papers.arxiv_2311_04065.EnvelopesMajorantBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Partial Boundary-Layer Majorant Uniform Parameter Estimates

Proves `nineteen_twentieths_lt_cTwoPlus_mul_epsPlus` and `partialPlus_param_bounds_half`, giving
uniform lower/upper bounds on `qTwoPlus B t`, `cTwoPlus B t * epsPlus B t`, and the right-endpoint
residue `residueFunc t⁻¹ (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) < -5` for all `1 ≤ B` and
`t ∈ (0, 1 / 2)`.

## Source correspondence

* `heat-arxiv.tex`, Section 5.2.

## Formalization Notes

None in these parameter estimates (see `README.md#formalization-notes` for the `1 ≤ B`
requirement in Section 5.2).
-/

public section

namespace Papers.arxiv_2311_04065

open Set

private lemma residueFunc_expr (y q C ε : ℝ) :
    residueFunc y q C ε =
      (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * y ^ 4
        + 7 * (1 - ε) * C * y ^ ((5 : ℝ) / 2)
        - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * y
        - ε * (1 - ε) * C ^ 3 * y ^ (-(1 : ℝ) / 2)
        - ε ^ 2 * C ^ 4 * y ^ (-2 : ℝ)
        + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := rfl

private lemma exp_two_mul_tanh (x : ℝ) :
    Real.exp (2 * x) = (1 + Real.tanh x) / (1 - Real.tanh x) := by
  rw [Real.one_add_tanh, Real.one_sub_tanh,
    div_div_div_cancel_right₀ (Real.cosh_pos x).ne', ← Real.exp_sub]
  congr 1; ring

/-- Uniform lower bound `19 / 20 < cTwoPlus B t * epsPlus B t` for `1 ≤ B` and
`t ∈ (0, 1 / 2)`. -/
theorem nineteen_twentieths_lt_cTwoPlus_mul_epsPlus {B t : ℝ} (hB : 1 ≤ B)
    (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    19 / 20 < cTwoPlus B t * epsPlus B t := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4_pos : 0 < t ^ 4 := by positivity
  obtain ⟨hc0_lo, hc0_hi, _, hq1_hi, hc_bds, _, _⟩ := partialPlus_firstIterate_bounds hB ht
  obtain ⟨hq2_ge_half, hq2_lt_q1, _, _⟩ := qTwoPlus_bounds hB ht
  have hq1_le_77 := qOnePlus_le_77 hB ht
  have hq0_lo : 37 / 40 < qZeroPlus t := by rw [qZeroPlus_def]; linarith only [ht3_lt]
  have hq0_le_q2 : qZeroPlus t ≤ qTwoPlus B t := by linarith only [hq2_ge_half, ht4_pos]
  have hq2_le_q1 : qTwoPlus B t ≤ 1 + (9 / 10) * t ^ 3 := hq2_lt_q1.le.trans hq1_hi
  have hq2_pos : 0 < qTwoPlus B t := by linarith only [hq0_lo, hq0_le_q2]
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have hep_pos : 0 < epsPlus B t := by linarith only [hep_gt1]
  set q2 := qTwoPlus B t
  set ep := epsPlus B t
  set Λ := (3 / 2) * Real.sqrt 2 * (B / q2) / ep
  set ζ := genTransZetaUpper 1 (t⁻¹ ^ ((3 : ℝ) / 2)) ep 1
  set u := transSolUpper ζ Λ
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by positivity)]; norm_num
  have hq2_89 : q2 < 89 / 80 := by linarith only [hq2_le_q1, ht3_lt]
  have hep_173 : ep < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hΛ_74 : 7 / 4 < Λ := by
    rw [show Λ = (3 / 2) * Real.sqrt 2 * B / (q2 * ep) by dsimp [Λ]; ring, lt_div_iff₀ (by
      positivity)]
    have hqe : q2 * ep < (89 / 80) * (173 / 160) :=
      mul_lt_mul' hq2_89.le hep_173 hep_pos.le (by positivity)
    nlinarith only [hqe, hsqrt2, hB]
  have hΛ1 : 1 < Λ := by linarith only [hΛ_74]
  have hZ1 : 1 < t⁻¹ ^ ((3 : ℝ) / 2) := Real.one_lt_rpow (by linarith only [hT]) (by norm_num)
  have hζ_gt : 1 < ζ :=
    (genTransUpper_bounds_of_one_lt_alpha (L := (3 / 2) * Real.sqrt 2 * (B / q2)) hZ1 hep_gt1
      hΛ1).1
  have hu_mem := transSolUpper_mem_Ioo hΛ1 hζ_gt
  have hu_pos : 0 < u := lt_trans (tanhFixedPt_mem_Ioo hΛ1).1 hu_mem.1
  have hu1 : u < 1 := hu_mem.2
  have hC_eq : cTwoPlus B t = 2 * u / (1 + ep - (1 - ep) * u) := by
    rw [cTwoPlus_def, genTransUpper_def, genTransC_def]
    have hL : 1 / ep * ((3 / 2) * Real.sqrt 2 * (B / q2)) = Λ := by dsimp [Λ]; ring
    rw [hL]; dsimp [u, ζ, ep]; ring
  have hden_pos : 0 < 1 + ep - (1 - ep) * u := by nlinarith only [hep_gt1, hu_pos, hu1]
  have hden_le : 1 + ep - (1 - ep) * u ≤ 2 * ep := by nlinarith only [hep_gt1, hu1]
  have hu_le_Cep : u ≤ cTwoPlus B t * ep := by
    have hdiv : u / ep ≤ cTwoPlus B t := by
      rw [hC_eq, div_le_div_iff₀ hep_pos hden_pos]; nlinarith only [hden_le, hu_pos]
    exact (div_le_iff₀ hep_pos).mp hdiv
  have hexp1 : (163 / 60 : ℝ) ≤ Real.exp 1 := by
    have h := Real.sum_le_exp_of_nonneg (zero_le_one' ℝ) 6
    norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
  have hexp3 : (163 / 60 : ℝ) ^ 3 ≤ Real.exp 3 := by
    have h := pow_le_pow_left₀ (by positivity) hexp1 3
    rwa [← Real.exp_nat_mul, show (3 : ℕ) * (1 : ℝ) = 3 by norm_num] at h
  suffices h19 : 19 / 20 < u from h19.trans_le hu_le_Cep
  rcases le_or_gt t (7 / 20) with ht_le | ht_gt
  · have ht3_le : t ^ 3 ≤ (7 / 20) ^ 3 := pow_le_pow_left₀ ht0.le ht_le 3
    have hq2_ub : q2 < 826411 / 800000 := by
      have h1 : qOnePlus B t ≤ 826411 / 800000 := by linarith only [hq1_le_77, ht3_le]
      exact lt_of_lt_of_le hq2_lt_q1 h1
    have hep_ub' : ep < 164459 / 160000 := by linarith only [hep_ub, ht3_le]
    have hqe_lt : q2 * ep < 1062 / 1000 := by
      have hm := mul_lt_mul' hq2_ub.le hep_ub' hep_pos.le (by positivity)
      linarith only [hm]
    have hΛ_lo : 199 / 100 < Λ := by
      rw [show Λ = (3 / 2) * Real.sqrt 2 * B / (q2 * ep) by dsimp [Λ]; ring,
        lt_div_iff₀ (mul_pos hq2_pos hep_pos)]
      nlinarith only [hqe_lt, hsqrt2, hB]
    have h_fp : 19 / 20 < tanhFixedPt Λ := by
      rw [lt_tanhFixedPt_iff hΛ1 (by norm_num)]
      have hexp_rem : (1 + (781 / 1000 : ℝ) + (781 / 1000) ^ 2 / 2 + (781 / 1000) ^ 3 / 6 +
          (781 / 1000) ^ 4 / 24) ≤ Real.exp (781 / 1000) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 781 / 1000) 5
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
      have harg : (3 : ℝ) + 781 / 1000 < 2 * (Λ * (19 / 20)) := by nlinarith only [hΛ_lo]
      have hsplit : Real.exp (3 + 781 / 1000) = Real.exp 3 * Real.exp (781 / 1000) :=
        Real.exp_add 3 (781 / 1000)
      have hgt39 : (39 : ℝ) < Real.exp (2 * (Λ * (19 / 20))) := by
        have hm := mul_le_mul hexp3 hexp_rem (by positivity) (by positivity)
        have hnum : (39 : ℝ) < (163 / 60) ^ 3 * (1 + 781 / 1000 + (781 / 1000) ^ 2 / 2 +
            (781 / 1000) ^ 3 / 6 + (781 / 1000) ^ 4 / 24) := by norm_num
        have hexp_lt := Real.exp_lt_exp.mpr harg
        rw [hsplit] at hexp_lt
        linarith only [hnum, hm, hexp_lt]
      rw [exp_two_mul_tanh, show (39 : ℝ) = (1 + 19 / 20) / (1 - 19 / 20) by norm_num,
        div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 19 / 20) (sub_pos.mpr (Real.tanh_lt_one _))]
          at hgt39
      linarith only [hgt39]
    exact lt_trans h_fp hu_mem.1
  · have hq2_ub : q2 < 877 / 800 := by
      have h1 : qOnePlus B t ≤ 877 / 800 := by linarith only [hq1_le_77, ht3_lt]
      exact lt_of_lt_of_le hq2_lt_q1 h1
    have hqe_lt : q2 * ep < (877 / 800) * (173 / 160) :=
      mul_lt_mul' hq2_ub.le hep_173 hep_pos.le (by positivity)
    have hΛ_lo : 89 / 50 < Λ := by
      rw [show Λ = (3 / 2) * Real.sqrt 2 * B / (q2 * ep) by dsimp [Λ]; ring,
        lt_div_iff₀ (mul_pos hq2_pos hep_pos)]
      nlinarith only [hqe_lt, hsqrt2, hB]
    have ha0_gt : 116 / 125 < tanhFixedPt Λ := by
      rw [lt_tanhFixedPt_iff hΛ1 (by norm_num)]
      have hexp_rem : (1 + (949 / 3125 : ℝ) + (949 / 3125) ^ 2 / 2 + (949 / 3125) ^ 3 / 6) ≤
          Real.exp (949 / 3125) := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 949 / 3125) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
      have harg : (3 : ℝ) + 949 / 3125 < 2 * (Λ * (116 / 125)) := by nlinarith only [hΛ_lo]
      have hsplit : Real.exp (3 + 949 / 3125) = Real.exp 3 * Real.exp (949 / 3125) :=
        Real.exp_add 3 (949 / 3125)
      have hgt : (241 / 9 : ℝ) < Real.exp (2 * (Λ * (116 / 125))) := by
        have hm := mul_le_mul hexp3 hexp_rem (by positivity) (by positivity)
        have hnum : (241 / 9 : ℝ) < (163 / 60) ^ 3 * (1 + 949 / 3125 + (949 / 3125) ^ 2 / 2 +
            (949 / 3125) ^ 3 / 6) := by norm_num
        have hexp_lt := Real.exp_lt_exp.mpr harg
        rw [hsplit] at hexp_lt
        linarith only [hnum, hm, hexp_lt]
      rw [exp_two_mul_tanh, show (241 / 9 : ℝ) = (1 + 116 / 125) / (1 - 116 / 125) by norm_num,
        div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 116 / 125) (sub_pos.mpr (Real.tanh_lt_one _))]
          at hgt
      linarith only [hgt]
    have hT_ub : t⁻¹ < 20 / 7 := by rw [inv_lt_comm₀ ht0 (by norm_num)]; norm_num; exact ht_gt
    have hsqrt_T : Real.sqrt t⁻¹ < 17 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]; linarith only [hT_ub]
    have hZ_ub : t⁻¹ ^ ((3 : ℝ) / 2) < 34 / 7 := by
      have heq : t⁻¹ ^ ((3 : ℝ) / 2) = t⁻¹ * Real.sqrt t⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (inv_nonneg.mpr ht0.le) (by norm_num)]
        norm_num
      rw [heq]
      have hm := mul_lt_mul'' hT_ub hsqrt_T (by positivity) (Real.sqrt_nonneg _)
      linarith only [hm]
    have hζ_lt : ζ < 51 / 10 := by
      dsimp [ζ]; rw [genTransZetaUpper_def]
      have hden_eq : 1 + (1 - ep) * 1 / (2 * ep) = (ep + 1) / (2 * ep) := by
        field_simp [hep_pos.ne']; ring
      have hden_pos' : 0 < (ep + 1) / (2 * ep) := by positivity
      rw [hden_eq, div_lt_iff₀ hden_pos']
      have h2e : (2 * ep) * t⁻¹ ^ ((3 : ℝ) / 2) < (2 * ep) * (34 / 7) :=
        mul_lt_mul_of_pos_left hZ_ub (by positivity)
      have h1 : t⁻¹ ^ ((3 : ℝ) / 2) + (1 - ep) * 1 / (2 * ep) <
          (51 / 10) * ((ep + 1) / (2 * ep)) := by
        have hlin : (2 * ep) * t⁻¹ ^ ((3 : ℝ) / 2) + (1 - ep) < (51 / 10) * (ep + 1) := by
          linarith only [h2e, hep_173]
        have hL : (t⁻¹ ^ ((3 : ℝ) / 2) + (1 - ep) * 1 / (2 * ep)) * (2 * ep) =
            (2 * ep) * t⁻¹ ^ ((3 : ℝ) / 2) + (1 - ep) := by field_simp [hep_pos.ne']
        have hR : (51 / 10) * ((ep + 1) / (2 * ep)) * (2 * ep) = (51 / 10) * (ep + 1) := by
          field_simp [hep_pos.ne']
        exact (mul_lt_mul_iff_of_pos_right (by positivity : 0 < 2 * ep)).mp
          (by linarith only [hlin, hL, hR])
      exact h1
    have hart_ge : 39 / 200 <
        Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
      have hζ0 : 0 < ζ := zero_lt_one.trans hζ_gt
      have hζinv_nn : 0 ≤ ζ⁻¹ := inv_nonneg.mpr hζ0.le
      have hζinv_lt1 : ζ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hζ_gt
      have hself : ζ⁻¹ ≤ Real.artanh ζ⁻¹ := Real.self_le_artanh hζinv_nn hζinv_lt1
      have h39 : 39 / 200 < ζ⁻¹ := by
        have h1 : (51 / 10 : ℝ)⁻¹ < ζ⁻¹ := inv_strictAnti₀ hζ0 hζ_lt
        norm_num at h1
        linarith only [h1]
      have hδ_lt1 : 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 < 1 := by
        have hpos : 0 < Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 := by positivity
        linarith only [hpos]
      have hδ_pos : 0 < 1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2 :=
        sub_pos.mpr (div_cosh_sq_tanhFixedPt_lt_one hΛ1)
      have hart_pos : 0 < Real.artanh ζ⁻¹ := lt_of_lt_of_le (by linarith only [h39]) hself
      have hdiv_ge : Real.artanh ζ⁻¹ ≤
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) :=
        le_div_self hart_pos.le hδ_pos hδ_lt1.le
      exact lt_of_lt_of_le (h39.trans_le hself) hdiv_ge
    have harg_gt : 1846 / 1000 <
        Λ * tanhFixedPt Λ + Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2) := by
      have hm : (89 / 50 : ℝ) * (116 / 125) < Λ * tanhFixedPt Λ :=
        mul_lt_mul'' hΛ_lo ha0_gt (by norm_num) (by norm_num)
      linarith only [hm, hart_ge]
    have hexp_rem : (1 + (692 / 1000 : ℝ) + (692 / 1000) ^ 2 / 2 + (692 / 1000) ^ 3 / 6 +
        (692 / 1000) ^ 4 / 24) ≤ Real.exp (692 / 1000) := by
      have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 692 / 1000) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at h; linarith only [h]
    have harg2 : (3 : ℝ) + 692 / 1000 <
        2 * (Λ * tanhFixedPt Λ +
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2)) := by
      linarith only [harg_gt]
    have hsplit : Real.exp (3 + 692 / 1000) = Real.exp 3 * Real.exp (692 / 1000) :=
      Real.exp_add 3 (692 / 1000)
    have hgt39 : (39 : ℝ) <
        Real.exp (2 * (Λ * tanhFixedPt Λ +
          Real.artanh ζ⁻¹ / (1 - Λ / Real.cosh (Λ * tanhFixedPt Λ) ^ 2))) := by
      have hm := mul_le_mul hexp3 hexp_rem (by positivity) (by positivity)
      have hnum : (39 : ℝ) < (163 / 60) ^ 3 * (1 + 692 / 1000 + (692 / 1000) ^ 2 / 2 +
          (692 / 1000) ^ 3 / 6 + (692 / 1000) ^ 4 / 24) := by norm_num
      have hexp_lt := Real.exp_lt_exp.mpr harg2
      rw [hsplit] at hexp_lt
      linarith only [hnum, hm, hexp_lt]
    dsimp [u]; rw [transSolUpper_def]
    rw [exp_two_mul_tanh, show (39 : ℝ) = (1 + 19 / 20) / (1 - 19 / 20) by norm_num,
      div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 - 19 / 20) (sub_pos.mpr (Real.tanh_lt_one _))]
        at hgt39
    linarith only [hgt39]

/-- Uniform parameter, scale-factor, and right-endpoint residue estimates for `yPartialPlus B t`
across `1 ≤ B` and `t ∈ (0, 1 / 2)`. -/
theorem partialPlus_param_bounds_half {B t : ℝ} (hB : 1 ≤ B) (ht : t ∈ Ioo (0 : ℝ) (1 / 2)) :
    qZeroPlus t + (1 / 2) * t ^ 4 ≤ qTwoPlus B t ∧
      qTwoPlus B t < qOnePlus B t ∧
      qOnePlus B t ≤ 1 + (77 / 100) * t ^ 3 ∧
      (t ∈ Ico (1 / 4 : ℝ) (7 / 20) → qZeroPlus t + (43 / 50) * t ^ 4 ≤ qTwoPlus B t) ∧
      (t ∈ Ico (7 / 20 : ℝ) (1 / 2) →
        qZeroPlus t + (197 / 200) * t ^ 4 ≤ qTwoPlus B t ∧ 49 / 50 ≤ qTwoPlus B t) ∧
      19 / 20 < cTwoPlus B t * epsPlus B t ∧
      736 / 865 < cTwoPlus B t ∧
      cTwoPlus B t < (epsPlus B t)⁻¹ ∧
      residueFunc t⁻¹ (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) < -5 := by
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 / 2 := ht.2
  have hT : 2 < t⁻¹ := by rw [← one_div, lt_div_iff₀ ht0]; linarith only [ht1]
  have ht3_pos : 0 < t ^ 3 := by positivity
  have ht3_lt : t ^ 3 < 1 / 8 := by nlinarith only [ht0, ht1, sq_nonneg t]
  have ht4_pos : 0 < t ^ 4 := by positivity
  obtain ⟨hc0_lo, hc0_hi, hq1_lo, hq1_hi, hc_bds, _, _⟩ := partialPlus_firstIterate_bounds hB ht
  have hc0_967 : 967 / 1000 < cZeroPlus B := tanhFixedPt_gt_of_967 hB
  have hq1_77 := qOnePlus_le_77 hB ht
  obtain ⟨hq2_ge_half, hq2_lt_q1, hq2_mid, hq2_hi⟩ := qTwoPlus_bounds hB ht
  have hq0_le_q2 : qZeroPlus t ≤ qTwoPlus B t := by linarith only [hq2_ge_half, ht4_pos]
  obtain ⟨hc2_736, _, hc2_hi, hc0_sub_c2⟩ :=
    hc_bds (qTwoPlus B t) hq0_le_q2 (hq2_lt_q1.le.trans hq1_hi)
  rw [← cTwoPlus_def] at hc2_736 hc2_hi hc0_sub_c2
  have h19 : 19 / 20 < cTwoPlus B t * epsPlus B t :=
    nineteen_twentieths_lt_cTwoPlus_mul_epsPlus hB ht
  have ht_23 : t ∈ Ioo (0 : ℝ) (2 / 3) := ⟨ht0, by linarith only [ht1]⟩
  have hep_mem := epsPartialPlus_mem_Ioo ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
  have hep_gt1 : 1 < epsPlus B t := by rw [epsPlus_def]; linarith only [hep_mem.1, ht3_pos]
  have hep_ub : epsPlus B t < 1 + (13 / 20) * t ^ 3 := by
    rw [epsPlus_def]; linarith only [hep_mem.2]
  have hep_173 : epsPlus B t < 173 / 160 := by linarith only [hep_ub, ht3_lt]
  have hep_pos : 0 < epsPlus B t := by linarith only [hep_gt1]
  have hc2_pos : 0 < cTwoPlus B t := lt_trans (by norm_num) hc2_736
  have hc2_lt1 : cTwoPlus B t < 1 := lt_trans hc2_hi ((inv_lt_one₀ hep_pos).mpr hep_gt1)
  have hR2_lt : residueFunc t⁻¹ (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t) < -5 := by
    set R2 := residueFunc t⁻¹ (qTwoPlus B t) (cTwoPlus B t) (epsPlus B t)
    set R20 := residueFunc t⁻¹ (qZeroPlus t) (cTwoPlus B t) (epsPlus B t)
    have hR0 : residueFunc t⁻¹ (qZeroPlus t) (cZeroPlus B) (epsPlus B t) = 0 := by
      simpa [qZeroPlus_def, epsPlus_def] using
        residueFunc_epsPartialPlus ht_23 ⟨hc0_lo.le, hc0_hi.le⟩
    have hR20_eq : R20 =
        7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) * (t⁻¹) ^ ((5 : ℝ) / 2) +
          -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
            (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ +
          -epsPlus B t * (1 - epsPlus B t) *
            (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) +
          -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) := by
      rw [← sub_zero R20, ← hR0]; dsimp [R20]; repeat rw [residueFunc_expr]
      ring
    have hquad_pos : 0 < 4 * epsPlus B t - 1 - epsPlus B t ^ 2 := by
      nlinarith only [hep_gt1, hep_173]
    have hquad_lt : 4 * epsPlus B t - 1 - epsPlus B t ^ 2 < 11 / 5 := by
      nlinarith only [hep_gt1, hep_173]
    have hp52_pos : 0 < (t⁻¹) ^ ((5 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
    have hpm12 : (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hT]) (by norm_num)
    have hpm12_nn : 0 ≤ (t⁻¹) ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    have hpm2_eq : (t⁻¹) ^ (-2 : ℝ) = t ^ 2 := by
      rw [show (-2 : ℝ) = -(2 : ℝ) by ring, Real.rpow_neg (by positivity),
        Real.rpow_ofNat, inv_pow, inv_inv]
    have ht2_pos : 0 < t ^ 2 := by positivity
    have h3 : -epsPlus B t * (1 - epsPlus B t) *
        (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) * (t⁻¹) ^ (-(1 : ℝ) / 2) ≤
        (173 / 160) * ((13 / 20) * t ^ 3) * (1 - (967 / 1000) ^ 3) * Real.sqrt t := by
      have he_nn : 0 ≤ epsPlus B t * (epsPlus B t - 1) := by nlinarith only [hep_gt1]
      have he_ub : epsPlus B t * (epsPlus B t - 1) ≤ (173 / 160) * ((13 / 20) * t ^ 3) := by
        nlinarith only [hep_gt1, hep_ub, hep_173]
      have hdiff : cTwoPlus B t ^ 3 - cZeroPlus B ^ 3 ≤ 1 - (967 / 1000) ^ 3 := by
        have hc2_3 : cTwoPlus B t ^ 3 ≤ 1 := pow_le_one₀ hc2_pos.le hc2_lt1.le
        have hc0_3 : (967 / 1000 : ℝ) ^ 3 ≤ cZeroPlus B ^ 3 :=
          pow_le_pow_left₀ (by norm_num) hc0_967.le 3
        linarith only [hc2_3, hc0_3]
      have hprod : -epsPlus B t * (1 - epsPlus B t) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) ≤
          (173 / 160) * ((13 / 20) * t ^ 3) * (1 - (967 / 1000) ^ 3) := by
        have heq : -epsPlus B t * (1 - epsPlus B t) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) =
            epsPlus B t * (epsPlus B t - 1) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) := by ring
        rw [heq]
        rcases le_or_gt (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) 0 with hnp | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos he_nn hnp).trans (by positivity)
        · exact mul_le_mul he_ub hdiff hpos.le (by positivity)
      have hsqrt_t : (t⁻¹) ^ (-(1 : ℝ) / 2) = Real.sqrt t := by
        rw [Real.sqrt_eq_rpow, Real.inv_rpow ht0.le, ← Real.rpow_neg ht0.le]; norm_num
      rw [hsqrt_t]
      exact mul_le_mul_of_nonneg_right hprod (Real.sqrt_nonneg t)
    have h4 : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) ≤
        (173 / 160) ^ 2 * (12 / 25) * t ^ 2 := by
      have hdiff : cZeroPlus B ^ 4 - cTwoPlus B t ^ 4 ≤ 12 / 25 := by
        have hc0_4 : cZeroPlus B ^ 4 ≤ 1 := pow_le_one₀ (by linarith only [hc0_lo]) hc0_hi.le
        have hc2_lb : (13 / 25 : ℝ) ≤ cTwoPlus B t ^ 4 := by
          have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 736 / 865) hc2_736.le 4
          linarith only [hpow]
        linarith only [hc0_4, hc2_lb]
      have hep_sq : epsPlus B t ^ 2 ≤ (173 / 160) ^ 2 := by nlinarith only [hep_gt1, hep_173]
      have hprod : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) ≤
          (173 / 160) ^ 2 * (12 / 25) := by
        have heq : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) =
            epsPlus B t ^ 2 * (cZeroPlus B ^ 4 - cTwoPlus B t ^ 4) := by ring
        rw [heq]
        rcases le_or_gt (cZeroPlus B ^ 4 - cTwoPlus B t ^ 4) 0 with hnp | hpos
        · exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hnp).trans (by norm_num)
        · exact mul_le_mul hep_sq hdiff hpos.le (by positivity)
      rw [hpm2_eq]
      exact mul_le_mul_of_nonneg_right hprod ht2_pos.le
    have hprod_t52 : t ^ 3 * (t⁻¹) ^ ((5 : ℝ) / 2) = Real.sqrt t := by
      set w := Real.sqrt t
      have hw_pos : 0 < w := Real.sqrt_pos.mpr ht0
      have ht_eq : t = w ^ 2 := (Real.sq_sqrt ht0.le).symm
      have ht52 : (t⁻¹) ^ ((5 : ℝ) / 2) = (w⁻¹) ^ 5 := by
        rw [Real.inv_rpow ht0.le, ht_eq, ← Real.rpow_natCast w 2, ← Real.rpow_mul hw_pos.le,
          show ((2 : ℕ) : ℝ) * (5 / 2) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, inv_pow]
      rw [ht52, ht_eq]
      field_simp [hw_pos.ne']
    have hd_q2 : R2 - R20 = -(5 / 4) * (1 + epsPlus B t) ^ 2 * ((t⁻¹) ^ 4 - 1) *
        (qTwoPlus B t - qZeroPlus t) * (qTwoPlus B t + qZeroPlus t) := by
      dsimp [R2, R20]; rw [residueFunc_expr, residueFunc_expr]; ring
    have hT4_pos : 0 < (t⁻¹) ^ 4 - 1 := by
      have : 1 < (t⁻¹) ^ 4 := one_lt_pow₀ (by linarith only [hT]) (by norm_num)
      linarith only [this]
    rcases le_or_gt t (1 / 4) with ht_14 | ht_14
    · have ht2_le : t ^ 2 ≤ 1 / 16 := by nlinarith only [ht0, ht_14]
      have ht3_le : t ^ 3 ≤ 1 / 64 := by nlinarith only [ht0, ht_14, ht2_le]
      have ht4_le : t ^ 4 ≤ 1 / 256 := by nlinarith only [ht0, ht_14, ht3_le]
      have hsqrt_le : Real.sqrt t ≤ 1 / 2 := by
        rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [ht_14]
      have h1 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
          (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 28 / 100 := by
        rcases le_or_gt (cTwoPlus B t) (cZeroPlus B) with hle | hlt
        · have hsub_nn : 0 ≤ cZeroPlus B - cTwoPlus B t := sub_nonneg.mpr hle
          have hprod : 7 * (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) *
              (t⁻¹) ^ ((5 : ℝ) / 2) ≤
              7 * ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) * (t⁻¹) ^ ((5 : ℝ) / 2) := by
            have h12 : (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) ≤
                ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) :=
              mul_le_mul (by linarith only [hep_ub]) hc0_sub_c2 hsub_nn (by positivity)
            nlinarith only [mul_le_mul_of_nonneg_right h12 hp52_pos.le]
          have hsimp : 7 * ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) * (t⁻¹) ^ ((5 : ℝ) / 2) =
              (273 / 40) * t ^ 3 * (t ^ 3 * (t⁻¹) ^ ((5 : ℝ) / 2)) := by ring
          rw [hsimp, hprod_t52] at hprod
          have h64 : (273 / 40) * t ^ 3 * Real.sqrt t ≤ (273 / 40) * (1 / 64) * (1 / 2) := by
            have hm := mul_le_mul ht3_le hsqrt_le (Real.sqrt_nonneg t) (by norm_num)
            linarith only [hm]
          linarith only [hprod, h64]
        · have hle0 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
              (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
              (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hep_gt1]))
              (by linarith only [hlt])) hp52_pos.le
          linarith only [hle0]
      have h2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
          (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 9 / 10 := by
        rcases le_or_gt (cZeroPlus B) (cTwoPlus B t) with hle | hlt
        · have hsq : 0 ≤ cTwoPlus B t ^ 2 - cZeroPlus B ^ 2 := by
            nlinarith only [hle, hc0_lo, hc2_pos]
          have hpos : 0 ≤ 2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
              (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hquad_pos.le) hsq)
              (inv_nonneg.mpr ht0.le)
          linarith only [hpos]
        · have ht3_t : t ^ 3 * t⁻¹ = t ^ 2 := by field_simp [ht0.ne']
          have hc_le : (cZeroPlus B - cTwoPlus B t) * t⁻¹ ≤ (3 / 2) * t ^ 2 := by
            have hm := mul_le_mul_of_nonneg_right hc0_sub_c2 (inv_nonneg.mpr ht0.le)
            nlinarith only [hm, ht3_t]
          have hsq_le : -(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 3 * t ^ 2 := by
            have hid : -(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
                ((cZeroPlus B - cTwoPlus B t) * t⁻¹) * (cZeroPlus B + cTwoPlus B t) := by ring
            nlinarith only [hid, hc_le, hc2_pos, hc2_lt1, hc0_lo, hc0_hi, ht2_pos]
          have heq2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
              (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
              2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                (-(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹) := by ring
          rw [heq2]; nlinarith only [hsq_le, hquad_pos, hquad_lt, ht2_le]
      have h3' : -epsPlus B t * (1 - epsPlus B t) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) *
          (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 / 100 := by
        have hm := mul_le_mul ht3_le hsqrt_le (Real.sqrt_nonneg t) (by norm_num)
        nlinarith only [h3, hm]
      have h4' : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) ≤
          4 / 100 := by nlinarith only [h4, ht2_le]
      have hR20_ub : R20 ≤ 123 / 100 := by rw [hR20_eq]; linarith only [h1, h2, h3', h4']
      have hq_sum : 317 / 160 ≤ qTwoPlus B t + qZeroPlus t := by
        rw [qZeroPlus_def] at hq0_le_q2 ⊢; linarith only [hq0_le_q2, ht3_le]
      have hfac : 79 / 8 < (5 / 4) * (1 + epsPlus B t) ^ 2 * (qTwoPlus B t + qZeroPlus t) := by
        nlinarith only [hep_gt1, hq_sum]
      have hdiff_q : 17 / 25 * t ^ 4 ≤ qTwoPlus B t - qZeroPlus t := by
        obtain ⟨_, h_hull⟩ := qTwoPlus_ge_hull hB ht
        obtain ⟨_, _, hq1_lo, _, _, _, hR10_lo⟩ := partialPlus_firstIterate_bounds hB ht
        have h1 : -(7 / 2 : ℝ) / 20 * t ^ 4 ≤
            residueFunc t⁻¹ (qZeroPlus t) (cOnePlus B t) (epsPlus B t) / 20 * t ^ 4 := by
          nlinarith only [hR10_lo, ht4_pos]
        linarith only [h_hull, h1, hq1_lo]
      have hdrop : 67 / 100 ≤ ((t⁻¹) ^ 4 - 1) * (qTwoPlus B t - qZeroPlus t) := by
        have hm := mul_le_mul_of_nonneg_left hdiff_q hT4_pos.le
        have heq : ((t⁻¹) ^ 4 - 1) * ((17 / 25) * t ^ 4) = (17 / 25) * (1 - t ^ 4) := by
          field_simp [ht0.ne']
        rw [heq] at hm; linarith only [hm, ht4_le]
      nlinarith only [hd_q2, hR20_ub, hfac, hdrop]
    · rcases lt_or_ge t (7 / 20) with ht_35 | ht_35
      · have ht2_le : t ^ 2 ≤ 49 / 400 := by nlinarith only [ht0, ht_35]
        have ht3_le : t ^ 3 ≤ 343 / 8000 := by nlinarith only [ht0, ht_35, ht2_le]
        have ht4_le : t ^ 4 ≤ 2401 / 160000 := by nlinarith only [ht0, ht_35, ht3_le]
        have hsqrt_le : Real.sqrt t ≤ 3 / 5 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [ht_35]
        have h1 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
            (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 18 / 100 := by
          rcases le_or_gt (cTwoPlus B t) (cZeroPlus B) with hle | hlt
          · have hsub_nn : 0 ≤ cZeroPlus B - cTwoPlus B t := sub_nonneg.mpr hle
            have hprod : 7 * (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) *
                (t⁻¹) ^ ((5 : ℝ) / 2) ≤
                7 * ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) * (t⁻¹) ^ ((5 : ℝ) / 2) := by
              have h12 : (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) ≤
                  ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) :=
                mul_le_mul (by linarith only [hep_ub]) hc0_sub_c2 hsub_nn (by positivity)
              nlinarith only [mul_le_mul_of_nonneg_right h12 hp52_pos.le]
            have hsimp : 7 * ((13 / 20) * t ^ 3) * ((3 / 2) * t ^ 3) * (t⁻¹) ^ ((5 : ℝ) / 2) =
                (273 / 40) * t ^ 3 * (t ^ 3 * (t⁻¹) ^ ((5 : ℝ) / 2)) := by ring
            rw [hsimp, hprod_t52] at hprod
            have hm := mul_le_mul ht3_le hsqrt_le (Real.sqrt_nonneg t) (by norm_num)
            linarith only [hprod, hm]
          · have hle0 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
                (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hep_gt1]))
                (by linarith only [hlt])) hp52_pos.le
            linarith only [hle0]
        have h2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
            (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 165 / 100 := by
          rcases le_or_gt (cZeroPlus B) (cTwoPlus B t) with hle | hlt
          · have hsq : 0 ≤ cTwoPlus B t ^ 2 - cZeroPlus B ^ 2 := by
              nlinarith only [hle, hc0_lo, hc2_pos]
            have hpos : 0 ≤ 2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hquad_pos.le) hsq)
                (inv_nonneg.mpr ht0.le)
            linarith only [hpos]
          · have ht3_t : t ^ 3 * t⁻¹ = t ^ 2 := by field_simp [ht0.ne']
            have hc_le : (cZeroPlus B - cTwoPlus B t) * t⁻¹ ≤ (3 / 2) * t ^ 2 := by
              have hm := mul_le_mul_of_nonneg_right hc0_sub_c2 (inv_nonneg.mpr ht0.le)
              nlinarith only [hm, ht3_t]
            have hsq_le : -(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 3 * t ^ 2 := by
              have hid : -(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
                  ((cZeroPlus B - cTwoPlus B t) * t⁻¹) * (cZeroPlus B + cTwoPlus B t) := by ring
              nlinarith only [hid, hc_le, hc2_pos, hc2_lt1, hc0_lo, hc0_hi, ht2_pos]
            have heq2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
                2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                  (-(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹) := by ring
            rw [heq2]; nlinarith only [hsq_le, hquad_pos, hquad_lt, ht2_le]
        have h3' : -epsPlus B t * (1 - epsPlus B t) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) *
            (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 / 100 := by
          have hm := mul_le_mul ht3_le hsqrt_le (Real.sqrt_nonneg t) (by norm_num)
          nlinarith only [h3, hm]
        have h4' : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) ≤
            7 / 100 := by nlinarith only [h4, ht2_le]
        have hR20_ub : R20 ≤ 191 / 100 := by rw [hR20_eq]; linarith only [h1, h2, h3', h4']
        have hq_sum : 97 / 50 ≤ qTwoPlus B t + qZeroPlus t := by
          rw [qZeroPlus_def] at hq0_le_q2 ⊢; linarith only [hq0_le_q2, ht3_le]
        have hfac : 97 / 10 < (5 / 4) * (1 + epsPlus B t) ^ 2 * (qTwoPlus B t + qZeroPlus t) := by
          nlinarith only [hep_gt1, hq_sum]
        have hdiff_q := hq2_mid ⟨ht_14.le, ht_35⟩
        have hdiff_sub : (43 / 50) * t ^ 4 ≤ qTwoPlus B t - qZeroPlus t := by
          linarith only [hdiff_q]
        have hdrop : 84 / 100 ≤ ((t⁻¹) ^ 4 - 1) * (qTwoPlus B t - qZeroPlus t) := by
          have hm := mul_le_mul_of_nonneg_left hdiff_sub hT4_pos.le
          have heq : ((t⁻¹) ^ 4 - 1) * ((43 / 50) * t ^ 4) = (43 / 50) * (1 - t ^ 4) := by
            field_simp [ht0.ne']
          rw [heq] at hm; linarith only [hm, ht4_le]
        nlinarith only [hd_q2, hR20_ub, hfac, hdrop]
      · have hc2_152 : 152 / 173 < cTwoPlus B t := by
          rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 173)]
          nlinarith only [h19, hep_173, hc2_pos]
        have hc0_sub_c2' : cZeroPlus B - cTwoPlus B t < 21 / 173 := by
          linarith only [hc0_hi, hc2_152]
        have hT_le : t⁻¹ ≤ 20 / 7 := by
          rw [inv_le_comm₀ ht0 (by norm_num)]; norm_num; exact ht_35
        have hsqrt_le : Real.sqrt t ≤ 5 / 7 := by
          rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [ht1]
        have h1 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
            (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 4 / 10 := by
          rcases le_or_gt (cTwoPlus B t) (cZeroPlus B) with hle | hlt
          · have hsub_nn : 0 ≤ cZeroPlus B - cTwoPlus B t := sub_nonneg.mpr hle
            have hprod : 7 * (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) *
                (t⁻¹) ^ ((5 : ℝ) / 2) ≤
                7 * ((13 / 20) * t ^ 3) * (21 / 173) * (t⁻¹) ^ ((5 : ℝ) / 2) := by
              have h12 : (epsPlus B t - 1) * (cZeroPlus B - cTwoPlus B t) ≤
                  ((13 / 20) * t ^ 3) * (21 / 173) :=
                mul_le_mul (by linarith only [hep_ub]) hc0_sub_c2'.le hsub_nn (by positivity)
              nlinarith only [mul_le_mul_of_nonneg_right h12 hp52_pos.le]
            have hsimp : 7 * ((13 / 20) * t ^ 3) * (21 / 173) * (t⁻¹) ^ ((5 : ℝ) / 2) =
                (1911 / 3460) * (t ^ 3 * (t⁻¹) ^ ((5 : ℝ) / 2)) := by ring
            rw [hsimp, hprod_t52] at hprod
            nlinarith only [hprod, hsqrt_le]
          · have hle0 : 7 * (1 - epsPlus B t) * (cTwoPlus B t - cZeroPlus B) *
                (t⁻¹) ^ ((5 : ℝ) / 2) ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
                (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (by linarith only [hep_gt1]))
                (by linarith only [hlt])) hp52_pos.le
            linarith only [hle0]
        have h2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
            (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤ 306 / 100 := by
          rcases le_or_gt (cZeroPlus B) (cTwoPlus B t) with hle | hlt
          · have hsq : 0 ≤ cTwoPlus B t ^ 2 - cZeroPlus B ^ 2 := by
              nlinarith only [hle, hc0_lo, hc2_pos]
            have hpos : 0 ≤ 2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ :=
              mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hquad_pos.le) hsq)
                (inv_nonneg.mpr ht0.le)
            linarith only [hpos]
          · have hsq_le : -(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ ≤
                2 * (21 / 173) * (20 / 7) := by
              have hdiff : cZeroPlus B ^ 2 - cTwoPlus B t ^ 2 ≤ 2 * (21 / 173) := by
                have hid : cZeroPlus B ^ 2 - cTwoPlus B t ^ 2 =
                    (cZeroPlus B - cTwoPlus B t) * (cZeroPlus B + cTwoPlus B t) := by ring
                nlinarith only [hid, hc0_sub_c2', hc2_pos, hc2_lt1, hc0_lo, hc0_hi, hlt]
              have hnn : 0 ≤ cZeroPlus B ^ 2 - cTwoPlus B t ^ 2 := by
                nlinarith only [hlt, hc2_pos]
              have hm := mul_le_mul hdiff hT_le (inv_nonneg.mpr ht0.le) (by norm_num)
              linarith only [hm]
            have heq2 : -2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                (cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹ =
                2 * (4 * epsPlus B t - 1 - epsPlus B t ^ 2) *
                  (-(cTwoPlus B t ^ 2 - cZeroPlus B ^ 2) * t⁻¹) := by ring
            rw [heq2]; nlinarith only [hsq_le, hquad_pos, hquad_lt]
        have h3' : -epsPlus B t * (1 - epsPlus B t) * (cTwoPlus B t ^ 3 - cZeroPlus B ^ 3) *
            (t⁻¹) ^ (-(1 : ℝ) / 2) ≤ 1 / 100 := by
          have hm := mul_le_mul ht3_lt.le hsqrt_le (Real.sqrt_nonneg t) (by norm_num)
          nlinarith only [h3, hm]
        have h4' : -epsPlus B t ^ 2 * (cTwoPlus B t ^ 4 - cZeroPlus B ^ 4) * (t⁻¹) ^ (-2 : ℝ) ≤
            15 / 100 := by
          have ht2_lt : t ^ 2 ≤ 1 / 4 := by nlinarith only [ht0, ht1]
          nlinarith only [h4, ht2_lt]
        have hR20_ub : R20 ≤ 362 / 100 := by rw [hR20_eq]; linarith only [h1, h2, h3', h4']
        have hq2_49 : 49 / 50 ≤ qTwoPlus B t := (hq2_hi ⟨ht_35, ht1⟩).2
        have hq_sum : 381 / 200 ≤ qTwoPlus B t + qZeroPlus t := by
          rw [qZeroPlus_def]; linarith only [hq2_49, ht3_lt]
        have hfac : 19 / 2 < (5 / 4) * (1 + epsPlus B t) ^ 2 * (qTwoPlus B t + qZeroPlus t) := by
          nlinarith only [hep_gt1, hq_sum]
        have hdiff_q := (hq2_hi ⟨ht_35, ht1⟩).1
        have hdiff_sub : (197 / 200) * t ^ 4 ≤ qTwoPlus B t - qZeroPlus t := by
          linarith only [hdiff_q]
        have hdrop : 92 / 100 ≤ ((t⁻¹) ^ 4 - 1) * (qTwoPlus B t - qZeroPlus t) := by
          have hm := mul_le_mul_of_nonneg_left hdiff_sub hT4_pos.le
          have heq : ((t⁻¹) ^ 4 - 1) * ((197 / 200) * t ^ 4) = (197 / 200) * (1 - t ^ 4) := by
            field_simp [ht0.ne']
          have ht4_le : t ^ 4 ≤ 1 / 16 := by nlinarith only [ht0, ht1, ht3_lt]
          rw [heq] at hm; linarith only [hm, ht4_le]
        nlinarith only [hd_q2, hR20_ub, hfac, hdrop]
  exact ⟨hq2_ge_half, hq2_lt_q1, hq1_77, hq2_mid, hq2_hi, h19, hc2_736, hc2_hi, hR2_lt⟩

end Papers.arxiv_2311_04065

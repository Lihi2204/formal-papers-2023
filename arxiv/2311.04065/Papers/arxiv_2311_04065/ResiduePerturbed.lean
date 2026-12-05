module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mihai Halic, "A study of the One-Dimensional Heat-Conduction Equation with Radiation",
arXiv:2311.04065, https://arxiv.org/abs/2311.04065. Original paper copyright (c) 2023 Mihai Halic,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2311_04065.Residue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Perturbed Residue Bounds and Root Existence

Formalizes the parameter-perturbation content of Lemma 4.1 in Halic
(`arXiv:2311.04065`), establishing uniform sign separation and intermediate root existence for
`R(s⁻¹, q, C, ε) = r` across `s ∈ (0, 1]`, `|q - 1| ≤ s⁴ / 200`, `|1 - C| ≤ s³ / 10`, and
`|r| ≤ 1 / 2`.

## Main declarations

* `Papers.arxiv_2311_04065.lemma_es_perturbed_lower`: uniform lower bound
  `1 / 2 < R(s⁻¹, q, C, epsTildeMinus s)`.
* `Papers.arxiv_2311_04065.lemma_es_perturbed_upper`: uniform upper bound
  `R(s⁻¹, q, C, epsTildePlus s) < -(1 / 2)`.
* `Papers.arxiv_2311_04065.exists_root_residueFunc_perturbed_mem_Ioo`: root existence
  `∃ ε ∈ (epsTildeMinus s, epsTildePlus s), residueFunc s⁻¹ q C ε = r`.

## Source correspondence

* `heat-arxiv.tex`, Section 4.2, Lemma 4.1 (`\label{lm:es}`, lines
  1073–1090).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_04065

open Set

private lemma epsTildeMinus_expr (s : ℝ) :
    epsTildeMinus s = 1 - (4 / 5) * s ^ 3 + 3 / 5 * s ^ 4 := rfl

private lemma epsTildePlus_expr (s : ℝ) :
    epsTildePlus s = 1 - (4 / 5) * s ^ 3 + (8 - 3 * s) / 5 * s ^ 4 := rfl

private lemma resPlusPoly_expr (u : ℝ) :
    resPlusPoly u =
      -3 + 28 / 5 * u + 3 * u ^ 2 - (56 / 5) * u ^ 3 + 7 / 5 * u ^ 4 + 21 / 5 * u ^ 5
        - (36 / 5) * u ^ 6 - (4 / 5) * u ^ 7 + 6 * u ^ 8 + 8 / 5 * u ^ 9 + 57 / 25 * u ^ 10
        - (3 / 5) * u ^ 11 - (797 / 100) * u ^ 12 + 16 / 25 * u ^ 13 + 126 / 25 * u ^ 14
        - (64 / 25) * u ^ 15 - (2 / 25) * u ^ 16 + 88 / 25 * u ^ 17 + 22 / 25 * u ^ 18
        - (48 / 25) * u ^ 19 - (307 / 100) * u ^ 20 + 9 / 25 * u ^ 21 + 48 / 25 * u ^ 22
        - (9 / 25) * u ^ 24 := rfl

private lemma epsTildeMinus_bounds_Ioc {s : ℝ} (hs : s ∈ Ioc 0 1) :
    4 / 5 ≤ epsTildeMinus s ∧ epsTildeMinus s ≤ 1 := by
  have hs0 : 0 ≤ s := hs.1.le
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  refine ⟨?_, ?_⟩
  · have hdiff : epsTildeMinus s - 4 / 5 =
        (1 / 5) * (1 - s) ^ 2 * (1 + 2 * s + 3 * s ^ 2) := by
      rw [epsTildeMinus_expr]; ring
    linarith only [hdiff, show (0 : ℝ) ≤ 1 / 5 * (1 - s) ^ 2 * (1 + 2 * s + 3 * s ^ 2) by
      positivity]
  · have hdiff : 1 - epsTildeMinus s = s ^ 3 * (4 - 3 * s) / 5 := by
      rw [epsTildeMinus_expr]; ring
    have h43 : 0 ≤ 4 - 3 * s := by linarith only [hs.2]
    linarith only [hdiff, show (0 : ℝ) ≤ s ^ 3 * (4 - 3 * s) / 5 by positivity]

private lemma epsTildePlus_bounds_Ioc {s : ℝ} (hs : s ∈ Ioc 0 1) :
    4 / 5 ≤ epsTildePlus s ∧ epsTildePlus s ≤ 6 / 5 := by
  have hs0 : 0 ≤ s := hs.1.le
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
  have hm := epsTildeMinus_bounds_Ioc hs
  refine ⟨?_, ?_⟩
  · have hdiff : epsTildePlus s - epsTildeMinus s = (5 - 3 * s) / 5 * s ^ 4 := by
      rw [epsTildePlus_expr, epsTildeMinus_expr]; ring
    have h53 : 0 ≤ 5 - 3 * s := by linarith only [hs.2]
    linarith only [hm.1, hdiff, show (0 : ℝ) ≤ (5 - 3 * s) / 5 * s ^ 4 by positivity]
  · have hdiff : 6 / 5 - epsTildePlus s =
        (1 - s) * (1 + s + s ^ 2 + s ^ 3 * (5 - 3 * s)) / 5 := by
      rw [epsTildePlus_expr]; ring
    have h53 : 0 ≤ 5 - 3 * s := by linarith only [hs.2]
    linarith only [hdiff, show (0 : ℝ) ≤
      (1 - s) * (1 + s + s ^ 2 + s ^ 3 * (5 - 3 * s)) / 5 by positivity]

private lemma residueFunc_inv_q_sub_one (s q C ε : ℝ) :
    residueFunc s⁻¹ q C ε - residueFunc s⁻¹ 1 C ε =
      (5 / 4) * (1 + ε) ^ 2 * ((s⁻¹) ^ 4 - 1) * (1 - q ^ 2) := by
  rw [residueFunc_def, residueFunc_def]; ring

private lemma residueFunc_q_pert_abs_le {s q C ε : ℝ} (hs : s ∈ Ioc 0 1)
    (hq : |q - 1| ≤ s ^ 4 / 200) (hε_lo : 4 / 5 ≤ ε) (hε_hi : ε ≤ 6 / 5) :
    |residueFunc s⁻¹ q C ε - residueFunc s⁻¹ 1 C ε| ≤ 61 / 1000 := by
  have hs0 : 0 < s := hs.1
  have hs4_le1 : s ^ 4 ≤ 1 := pow_le_one₀ hs0.le hs.2
  have hsinv_ge1 : 1 ≤ s⁻¹ := (one_le_inv₀ hs0).mpr hs.2
  have hsinv4_ge1 : 1 ≤ (s⁻¹) ^ 4 := one_le_pow₀ hsinv_ge1
  have hT4_nn : 0 ≤ (s⁻¹) ^ 4 - 1 := sub_nonneg.mpr hsinv4_ge1
  have hT4_le : (s⁻¹) ^ 4 - 1 ≤ (s⁻¹) ^ 4 := by linarith only
  have hq_sub : |1 - q| ≤ s ^ 4 / 200 := by simpa only [abs_sub_comm] using hq
  have hq_add : |1 + q| ≤ 401 / 200 := by
    have h1 := abs_add_le (2 : ℝ) (q - 1)
    have h2 : |2 + (q - 1)| = |1 + q| := by ring_nf
    rw [h2, show |(2 : ℝ)| = 2 by norm_num] at h1
    linarith only [h1, hq, hs4_le1]
  have hq2 : |1 - q ^ 2| ≤ (s ^ 4 / 200) * (401 / 200) := by
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring, abs_mul]
    exact mul_le_mul hq_sub hq_add (abs_nonneg _) (by positivity)
  have hprod : ((s⁻¹) ^ 4 - 1) * |1 - q ^ 2| ≤ 401 / 40000 := by
    calc ((s⁻¹) ^ 4 - 1) * |1 - q ^ 2|
        ≤ (s⁻¹) ^ 4 * ((s ^ 4 / 200) * (401 / 200)) :=
          mul_le_mul hT4_le hq2 (abs_nonneg _) (by positivity)
      _ = ((s⁻¹) ^ 4 * s ^ 4) * (401 / 40000) := by ring
      _ = 401 / 40000 := by
          rw [show (s⁻¹) ^ 4 * s ^ 4 = (s⁻¹ * s) ^ 4 by ring, inv_mul_cancel₀ hs0.ne', one_pow,
            one_mul]
  have h1ep2 : (1 + ε) ^ 2 ≤ 121 / 25 := by nlinarith only [hε_lo, hε_hi]
  rw [residueFunc_inv_q_sub_one, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (5 / 4 : ℝ) * (1 + ε) ^ 2), abs_of_nonneg hT4_nn]
  have hstep : (5 / 4) * (1 + ε) ^ 2 * (((s⁻¹) ^ 4 - 1) * |1 - q ^ 2|) ≤
      (5 / 4) * (121 / 25) * (401 / 40000) := by
    refine mul_le_mul (mul_le_mul_of_nonneg_left h1ep2 (by norm_num)) hprod
      (mul_nonneg hT4_nn (abs_nonneg _)) (by positivity)
  linarith only [hstep]

private lemma residueFunc_sq_diff_C (u C₁ C₂ ε : ℝ) (hu : 0 < u) :
    residueFunc ((u⁻¹) ^ 2) 1 C₁ ε - residueFunc ((u⁻¹) ^ 2) 1 C₂ ε =
      (C₂ - C₁) *
        (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
          + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
          + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
          - 7 * (1 - ε) * u⁻¹ ^ 5) := by
  have hu_inv : 0 < u⁻¹ := inv_pos.mpr hu
  have hu4 : ((u⁻¹) ^ 4)⁻¹ = u ^ 4 := by rw [← inv_pow, inv_inv]
  rw [residueFunc_sq hu_inv, residueFunc_sq hu_inv]
  simp only [div_eq_mul_inv, inv_inv, hu4]
  ring

private lemma residueFunc_anti_C_epsTildeMinus {s C₁ C₂ : ℝ} (hs : s ∈ Ioc 0 1)
    (hC₁ : C₁ ∈ Icc (9 / 10) (11 / 10)) (hC₂ : C₂ ∈ Icc (9 / 10) (11 / 10)) (hC : C₁ ≤ C₂) :
    residueFunc s⁻¹ 1 C₂ (epsTildeMinus s) ≤ residueFunc s⁻¹ 1 C₁ (epsTildeMinus s) := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs.1
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs.2
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  set ε := epsTildeMinus s
  obtain ⟨hε_lo, hε_hi⟩ := epsTildeMinus_bounds_Ioc hs
  have hquad : 39 / 25 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_lo, hε_hi]
  have h1mε_eq : 1 - ε = u ^ 6 * (4 - 3 * u ^ 2) / 5 := by
    dsimp [ε]; rw [epsTildeMinus_expr, hs_eq]; ring
  have h1mε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε_hi
  have huinv1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu_le1
  have huinv2 : 1 ≤ u⁻¹ ^ 2 := one_le_pow₀ huinv1
  have hdom1 : 702 / 125 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2 := by
    have hCsum : 9 / 5 ≤ C₁ + C₂ := by linarith only [hC₁.1, hC₂.1]
    have hmain : 702 / 125 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) := by
      nlinarith only [hquad, hCsum]
    nlinarith only [hmain, huinv2]
  have hdom2 : 7 * (1 - ε) * u⁻¹ ^ 5 ≤ 28 / 5 := by
    have heq : 7 * (1 - ε) * u⁻¹ ^ 5 = (7 / 5) * (4 - 3 * u ^ 2) * u := by
      rw [h1mε_eq]; field_simp [hu.ne']
    rw [heq]
    have h43 : 4 - 3 * u ^ 2 ≤ 4 := by nlinarith only [sq_nonneg u]
    have h43_nn : 0 ≤ 4 - 3 * u ^ 2 := by nlinarith only [hu.le, hu_le1]
    nlinarith only [h43, h43_nn, hu.le, hu_le1]
  have hpos1 : 0 ≤ ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4 := by
    have hC1 : 0 ≤ C₁ := by linarith only [hC₁.1]
    have hC2 : 0 ≤ C₂ := by linarith only [hC₂.1]
    positivity
  have hpos2 : 0 ≤ ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u := by
    have hε0 : 0 ≤ ε := by linarith only [hε_lo]
    have hC1 : 0 ≤ C₁ := by linarith only [hC₁.1]
    have hC2 : 0 ≤ C₂ := by linarith only [hC₂.1]
    positivity
  have hdiff_eq := residueFunc_sq_diff_C u C₁ C₂ ε hu
  conv_lhs at hdiff_eq => rw [← hsinv]
  have hbr : 0 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
      + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
      + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
      - 7 * (1 - ε) * u⁻¹ ^ 5 := by
    linarith only [hdom1, hdom2, hpos1, hpos2]
  have hmul : 0 ≤ (C₂ - C₁) *
      (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
        + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
        + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
        - 7 * (1 - ε) * u⁻¹ ^ 5) :=
    mul_nonneg (sub_nonneg.mpr hC) hbr
  linarith only [hdiff_eq, hmul]

private lemma residueFunc_anti_C_epsTildePlus {s C₁ C₂ : ℝ} (hs : s ∈ Ioc 0 1)
    (hC₁ : C₁ ∈ Icc (9 / 10) (11 / 10)) (hC₂ : C₂ ∈ Icc (9 / 10) (11 / 10)) (hC : C₁ ≤ C₂) :
    residueFunc s⁻¹ 1 C₂ (epsTildePlus s) ≤ residueFunc s⁻¹ 1 C₁ (epsTildePlus s) := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs.1
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs.2
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  set ε := epsTildePlus s
  obtain ⟨hε_lo, hε_hi⟩ := epsTildePlus_bounds_Ioc hs
  have huinv1 : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu_le1
  have huinv2 : 1 ≤ u⁻¹ ^ 2 := one_le_pow₀ huinv1
  have hC1_nn : 0 ≤ C₁ := by linarith only [hC₁.1]
  have hC2_nn : 0 ≤ C₂ := by linarith only [hC₂.1]
  have hpos1 : 0 ≤ ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4 := by positivity
  have h1mε_eq : 1 - ε = u ^ 6 * ((2 - u ^ 2) * (2 - 3 * u ^ 2)) / 5 := by
    dsimp [ε]; rw [epsTildePlus_expr, hs_eq]; ring
  have hbr : 0 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
      + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
      + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
      - 7 * (1 - ε) * u⁻¹ ^ 5 := by
    rcases le_or_gt s (2 / 3) with hs23 | hs23
    · have hu2_23 : u ^ 2 ≤ 2 / 3 := by linarith only [hs_eq, hs23]
      have h1mε_nn : 0 ≤ 1 - ε := by
        rw [h1mε_eq]
        have h2a : 0 ≤ 2 - u ^ 2 := by linarith only [hu2_23]
        have h2b : 0 ≤ 2 - 3 * u ^ 2 := by linarith only [hu2_23]
        positivity
      have hquad : 39 / 25 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_lo, hε_hi]
      have hdom1 : 702 / 125 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2 := by
        have hCsum : 9 / 5 ≤ C₁ + C₂ := by linarith only [hC₁.1, hC₂.1]
        have hmain : 702 / 125 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) := by
          nlinarith only [hquad, hCsum]
        nlinarith only [hmain, huinv2]
      have hdom2 : 7 * (1 - ε) * u⁻¹ ^ 5 ≤ 28 / 5 := by
        have heq : 7 * (1 - ε) * u⁻¹ ^ 5 =
            (7 / 5) * ((2 - u ^ 2) * (2 - 3 * u ^ 2)) * u := by
          rw [h1mε_eq]; field_simp [hu.ne']
        rw [heq]
        have hfac : (2 - u ^ 2) * (2 - 3 * u ^ 2) ≤ 4 := by
          nlinarith only [sq_nonneg u, hu2_23]
        have hfac_nn : 0 ≤ (2 - u ^ 2) * (2 - 3 * u ^ 2) := by
          exact mul_nonneg (by linarith only [hu2_23]) (by linarith only [hu2_23])
        nlinarith only [hfac, hfac_nn, hu.le, hu_le1]
      have hpos2 : 0 ≤ ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u := by
        have hε0 : 0 ≤ ε := by linarith only [hε_lo]
        positivity
      linarith only [hdom1, hdom2, hpos1, hpos2]
    · have hu2_23 : 2 / 3 < u ^ 2 := by linarith only [hs_eq, hs23]
      have hu2_1 : u ^ 2 ≤ 1 := by nlinarith only [hu.le, hu_le1]
      have h1mε_np : 1 - ε ≤ 0 := by
        rw [h1mε_eq]
        have h2a : 0 ≤ 2 - u ^ 2 := by linarith only [hu2_1]
        have h2b : 2 - 3 * u ^ 2 ≤ 0 := by linarith only [hu2_23]
        have hprod : (2 - u ^ 2) * (2 - 3 * u ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2a h2b
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hu.le 6) hprod) (by norm_num)
      have hε1 : 1 ≤ ε := by linarith only [h1mε_np]
      have hquad : 2 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε1, hε_hi]
      have hdom1 : 36 / 5 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2 := by
        have hCsum : 9 / 5 ≤ C₁ + C₂ := by linarith only [hC₁.1, hC₂.1]
        have hmain : 36 / 5 ≤ 2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) := by
          nlinarith only [hquad, hCsum]
        nlinarith only [hmain, huinv2]
      have hterm7 : 0 ≤ -7 * (1 - ε) * u⁻¹ ^ 5 := by
        have : -7 * (1 - ε) * u⁻¹ ^ 5 = 7 * (ε - 1) * u⁻¹ ^ 5 := by ring
        rw [this]; positivity
      have hS2 : C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2 ≤ 363 / 100 := by
        nlinarith only [hC₁.1, hC₁.2, hC₂.1, hC₂.2]
      have hS2_nn : 0 ≤ C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2 := by positivity
      have hneg : -(6 / 5) * (1 / 5) * (363 / 100) ≤
          ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u := by
        have hε_sub : ε - 1 ≤ 1 / 5 := by linarith only [hε_hi]
        have h1 : ε * (ε - 1) ≤ (6 / 5) * (1 / 5) := by nlinarith only [hε1, hε_hi, hε_sub]
        have h2 : ε * (ε - 1) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u ≤
            (6 / 5) * (1 / 5) * (363 / 100) := by
          have hε_nn : 0 ≤ ε * (ε - 1) := by nlinarith only [hε1]
          have h3 : ε * (ε - 1) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) ≤
              (6 / 5) * (1 / 5) * (363 / 100) :=
            mul_le_mul h1 hS2 hS2_nn (by positivity)
          nlinarith only [h3, hu.le, hu_le1, hε_nn, hS2_nn]
        linarith only [h2]
      linarith only [hdom1, hpos1, hterm7, hneg]
  have hdiff_eq := residueFunc_sq_diff_C u C₁ C₂ ε hu
  conv_lhs at hdiff_eq => rw [← hsinv]
  have hmul : 0 ≤ (C₂ - C₁) *
      (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
        + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
        + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
        - 7 * (1 - ε) * u⁻¹ ^ 5) :=
    mul_nonneg (sub_nonneg.mpr hC) hbr
  linarith only [hdiff_eq, hmul]

/-- Uniform lower bound `1 / 2 < R(s⁻¹, q, C, epsTildeMinus s)` for all `s ∈ (0, 1]`,
`|q - 1| ≤ s⁴ / 200`, and `|1 - C| ≤ s³ / 10`. -/
theorem lemma_es_perturbed_lower {s q C : ℝ} (hs : s ∈ Ioc 0 1)
    (hq : |q - 1| ≤ s ^ 4 / 200) (hC : |1 - C| ≤ s ^ 3 / 10) :
    1 / 2 < residueFunc s⁻¹ q C (epsTildeMinus s) := by
  have hs0 : 0 < s := hs.1
  have hs3_le1 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs.2
  have hC_bds := abs_le.mp hC
  have hC_lo : 9 / 10 ≤ C := by linarith only [hC_bds.2, hs3_le1]
  have hC_ub : C ≤ 1 + s ^ 3 / 10 := by linarith only [hC_bds.1]
  have hC_hi : 1 + s ^ 3 / 10 ≤ 11 / 10 := by linarith only [hs3_le1]
  have hC1 : (1 : ℝ) ∈ Icc (9 / 10) (11 / 10) := by norm_num
  have hC_mem : C ∈ Icc (9 / 10) (11 / 10) := ⟨hC_lo, hC_ub.trans hC_hi⟩
  have hChi_mem : 1 + s ^ 3 / 10 ∈ Icc (9 / 10) (11 / 10) :=
    ⟨by linarith only [show (0 : ℝ) ≤ s ^ 3 by positivity], hC_hi⟩
  have hanti := residueFunc_anti_C_epsTildeMinus hs hC_mem hChi_mem hC_ub
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs0
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs.2
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs0.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  set ε := epsTildeMinus s
  obtain ⟨hε_lo, hε_hi⟩ := epsTildeMinus_bounds_Ioc hs
  set C₁ := (1 : ℝ); set C₂ := 1 + s ^ 3 / 10
  have hdiff_eq := residueFunc_sq_diff_C u C₁ C₂ ε hu
  conv_lhs at hdiff_eq => rw [← hsinv]
  have hC2_sub : C₂ - C₁ = u ^ 6 / 10 := by dsimp [C₁, C₂]; rw [hs_eq]; ring
  have hu_nn : 0 ≤ u := hu.le
  have hC2_le : C₂ ≤ 11 / 10 := hC_hi
  have hC2_nn : 0 ≤ C₂ := by dsimp [C₂]; positivity [hs0.le]
  have ht1 : (C₂ - C₁) * (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2) ≤ 21 / 25 := by
    have hq_le : 4 * ε - 1 - ε ^ 2 ≤ 2 := by nlinarith only [hε_lo, hε_hi]
    have hq_nn : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_lo, hε_hi]
    have hu4 : u ^ 6 * u⁻¹ ^ 2 = u ^ 4 := by field_simp [hu.ne']
    have heq : (C₂ - C₁) * (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2) =
        (1 / 5) * ((4 * ε - 1 - ε ^ 2) * (1 + C₂) * u ^ 4) := by
      rw [hC2_sub]; dsimp [C₁]
      linear_combination (1 / 5) * (4 * ε - 1 - ε ^ 2) * (1 + C₂) * hu4
    rw [heq]
    have hu4_le : u ^ 4 ≤ 1 := pow_le_one₀ hu_nn hu_le1
    have h1C2 : 1 + C₂ ≤ 21 / 10 := by linarith only [hC2_le]
    have h1 : (4 * ε - 1 - ε ^ 2) * (1 + C₂) ≤ 21 / 5 := by
      nlinarith only [hq_le, hq_nn, h1C2, hC2_nn]
    have hm := mul_le_mul h1 hu4_le (pow_nonneg hu_nn 4) (by norm_num)
    linarith only [hm]
  have ht2 : (C₂ - C₁) * (ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4) ≤ 4641 / 10000 := by
    have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε_lo, hε_hi]
    have hsum1 : C₁ + C₂ ≤ 21 / 10 := by dsimp [C₁]; linarith only [hC2_le]
    have hsum2 : C₁ ^ 2 + C₂ ^ 2 ≤ 221 / 100 := by
      dsimp [C₁]; nlinarith only [hC2_nn, hC2_le]
    have hu10 : u ^ 6 * u ^ 4 ≤ 1 := by
      rw [show (u ^ 6 * u ^ 4 : ℝ) = u ^ 10 by ring]; exact pow_le_one₀ hu_nn hu_le1
    rw [hC2_sub]
    have hsum1_nn : 0 ≤ C₁ + C₂ := by dsimp [C₁]; linarith only [hC2_nn]
    have hprod1 : ε ^ 2 * (C₁ + C₂) ≤ 21 / 10 := by
      nlinarith only [he2, hsum1, sq_nonneg ε, hsum1_nn]
    have hprod2 : (ε ^ 2 * (C₁ + C₂)) * (C₁ ^ 2 + C₂ ^ 2) ≤ 4641 / 1000 := by
      have hm := mul_le_mul hprod1 hsum2 (by positivity) (by norm_num)
      linarith only [hm]
    have hprod3 : (ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2)) * (u ^ 6 * u ^ 4) ≤ 4641 / 1000 := by
      have hm := mul_le_mul hprod2 hu10 (by positivity) (by norm_num)
      linarith only [hm]
    nlinarith only [hprod3]
  have ht3 : (C₂ - C₁) * (ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u) ≤ 331 / 5000 := by
    have h1mε_le : 1 - ε ≤ 1 / 5 := by linarith only [hε_lo]
    have h1mε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε_hi
    have hε1 : ε ≤ 1 := hε_hi
    have hε0 : 0 ≤ ε := by linarith only [hε_lo]
    have hS2 : C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2 ≤ 331 / 100 := by
      dsimp [C₁]; nlinarith only [hC2_nn, hC2_le]
    have hu7 : u ^ 6 * u ≤ 1 := by
      rw [show u ^ 6 * u = u ^ 7 by ring]; exact pow_le_one₀ hu_nn hu_le1
    rw [hC2_sub]
    have hprod1 : ε * (1 - ε) ≤ 1 / 5 := by nlinarith only [h1mε_le, h1mε_nn, hε1, hε0]
    have hprod2 : ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) ≤ 331 / 500 := by
      have hm := mul_le_mul hprod1 hS2 (by positivity) (by norm_num)
      linarith only [hm]
    have hprod3 : ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * (u ^ 6 * u) ≤ 331 / 500 := by
      have hm := mul_le_mul hprod2 hu7 (by positivity) (by norm_num)
      linarith only [hm]
    nlinarith only [hprod3]
  have ht4 : 0 ≤ (C₂ - C₁) * (7 * (1 - ε) * u⁻¹ ^ 5) := by
    have h1mε_nn : 0 ≤ 1 - ε := sub_nonneg.mpr hε_hi
    rw [hC2_sub]; positivity
  have hdrop : residueFunc s⁻¹ 1 C₁ ε - residueFunc s⁻¹ 1 C₂ ε ≤ 13703 / 10000 := by
    rw [hdiff_eq]
    have hexp : (C₂ - C₁) *
        (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2
          + ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4
          + ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u
          - 7 * (1 - ε) * u⁻¹ ^ 5) =
        (C₂ - C₁) * (2 * (4 * ε - 1 - ε ^ 2) * (C₁ + C₂) * u⁻¹ ^ 2)
          + (C₂ - C₁) * (ε ^ 2 * (C₁ + C₂) * (C₁ ^ 2 + C₂ ^ 2) * u ^ 4)
          + (C₂ - C₁) * (ε * (1 - ε) * (C₁ ^ 2 + C₁ * C₂ + C₂ ^ 2) * u)
          - (C₂ - C₁) * (7 * (1 - ε) * u⁻¹ ^ 5) := by ring
    rw [hexp]; linarith only [ht1, ht2, ht3, ht4]
  have h1 := lemma_es_lower hs
  have hq_err :=
    (abs_le.mp (residueFunc_q_pert_abs_le (C := C) hs hq hε_lo (hε_hi.trans (by norm_num)))).1
  linarith only [h1, hdrop, hanti, hq_err]

private lemma resPlusPoly_le_quad_half_one {u : ℝ} (hu : u ∈ Icc (1 / 2) 1) :
    resPlusPoly u ≤ -(2 / 3) - 8 * (u - 14 / 25) ^ 2 := by
  have ha0 : 0 ≤ u - 1 / 2 := sub_nonneg.mpr hu.1
  have hv0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hnonneg : 0 ≤ (1 - 1 / 2 : ℝ) ^ 24 * (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 - resPlusPoly u) :=
    calc (0 : ℝ) ≤
        869869711 / 31457280000 * (1 - u) ^ 24
          + 708190811 / 1310720000 * (u - (1 / 2)) * (1 - u) ^ 23
          + 3586767207 / 655360000 * (u - (1 / 2)) ^ 2 * (1 - u) ^ 22
          + 158873688733 / 3932160000 * (u - (1 / 2)) ^ 3 * (1 - u) ^ 21
          + 646668785503 / 2621440000 * (u - (1 / 2)) ^ 4 * (1 - u) ^ 20
          + 415402146889 / 327680000 * (u - (1 / 2)) ^ 5 * (1 - u) ^ 19
          + 5285950156583 / 983040000 * (u - (1 / 2)) ^ 6 * (1 - u) ^ 18
          + 760580240933 / 40960000 * (u - (1 / 2)) ^ 7 * (1 - u) ^ 17
          + 8540982927143 / 163840000 * (u - (1 / 2)) ^ 8 * (1 - u) ^ 16
          + 1836865196653 / 15360000 * (u - (1 / 2)) ^ 9 * (1 - u) ^ 15
          + 1155630470289 / 5120000 * (u - (1 / 2)) ^ 10 * (1 - u) ^ 14
          + 451371259259 / 1280000 * (u - (1 / 2)) ^ 11 * (1 - u) ^ 13
          + 14070520981609 / 30720000 * (u - (1 / 2)) ^ 12 * (1 - u) ^ 12
          + 317213800867 / 640000 * (u - (1 / 2)) ^ 13 * (1 - u) ^ 11
          + 571820073991 / 1280000 * (u - (1 / 2)) ^ 14 * (1 - u) ^ 10
          + 160498642979 / 480000 * (u - (1 / 2)) ^ 15 * (1 - u) ^ 9
          + 132205851453 / 640000 * (u - (1 / 2)) ^ 16 * (1 - u) ^ 8
          + 1042945823 / 10000 * (u - (1 / 2)) ^ 17 * (1 - u) ^ 7
          + 5087236849 / 120000 * (u - (1 / 2)) ^ 18 * (1 - u) ^ 6
          + 135701973 / 10000 * (u - (1 / 2)) ^ 19 * (1 - u) ^ 5
          + 66192399 / 20000 * (u - (1 / 2)) ^ 20 * (1 - u) ^ 4
          + 8762857 / 15000 * (u - (1 / 2)) ^ 21 * (1 - u) ^ 3
          + 85539 / 1250 * (u - (1 / 2)) ^ 22 * (1 - u) ^ 2
          + 5611 / 1250 * (u - (1 / 2)) ^ 23 * (1 - u)
          + 196 / 1875 * (u - (1 / 2)) ^ 24 := by positivity
      _ = (1 - 1 / 2 : ℝ) ^ 24 * (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 - resPlusPoly u) := by
          rw [resPlusPoly_expr]; ring
  linarith only [(mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 - 1 / 2) ^ 24)).mp hnonneg]

private lemma resPlusPoly_le_linear_four_fifths_one {u : ℝ} (hu : u ∈ Icc (4 / 5) 1) :
    resPlusPoly u ≤ -(13 / 10) - 5 * (u - 4 / 5) := by
  have ha0 : 0 ≤ u - 4 / 5 := sub_nonneg.mpr hu.1
  have hv0 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hnonneg : 0 ≤ (1 - 4 / 5 : ℝ) ^ 24 * (-(13 / 10) - 5 * (u - 4 / 5) - resPlusPoly u) :=
    calc (0 : ℝ) ≤
        180576840944372533 / 2980232238769531250 * (1 - u) ^ 24
          + 433322545739282819 / 298023223876953125 * (u - (4 / 5)) * (1 - u) ^ 23
          + 1009638040784481796 / 59604644775390625 * (u - (4 / 5)) ^ 2 * (1 - u) ^ 22
          + 1516812242562726149 / 11920928955078125 * (u - (4 / 5)) ^ 3 * (1 - u) ^ 21
          + 329131010668042298 / 476837158203125 * (u - (4 / 5)) ^ 4 * (1 - u) ^ 20
          + 1368859048944030636 / 476837158203125 * (u - (4 / 5)) ^ 5 * (1 - u) ^ 19
          + 904886064256904479 / 95367431640625 * (u - (4 / 5)) ^ 6 * (1 - u) ^ 18
          + 486535123764506332 / 19073486328125 * (u - (4 / 5)) ^ 7 * (1 - u) ^ 17
          + 432217805270554687 / 7629394531250 * (u - (4 / 5)) ^ 8 * (1 - u) ^ 16
          + 80139128256813146 / 762939453125 * (u - (4 / 5)) ^ 9 * (1 - u) ^ 15
          + 24983482991579607 / 152587890625 * (u - (4 / 5)) ^ 10 * (1 - u) ^ 14
          + 6575354803024299 / 30517578125 * (u - (4 / 5)) ^ 11 * (1 - u) ^ 13
          + 5854799643182013 / 24414062500 * (u - (4 / 5)) ^ 12 * (1 - u) ^ 12
          + 275504674523189 / 1220703125 * (u - (4 / 5)) ^ 13 * (1 - u) ^ 11
          + 87482943036167 / 488281250 * (u - (4 / 5)) ^ 14 * (1 - u) ^ 10
          + 5830047007502 / 48828125 * (u - (4 / 5)) ^ 15 * (1 - u) ^ 9
          + 2589751936881 / 39062500 * (u - (4 / 5)) ^ 16 * (1 - u) ^ 8
          + 59251936381 / 1953125 * (u - (4 / 5)) ^ 17 * (1 - u) ^ 7
          + 4399413238 / 390625 * (u - (4 / 5)) ^ 18 * (1 - u) ^ 6
          + 51832758 / 15625 * (u - (4 / 5)) ^ 19 * (1 - u) ^ 5
          + 23445107 / 31250 * (u - (4 / 5)) ^ 20 * (1 - u) ^ 4
          + 387099 / 3125 * (u - (4 / 5)) ^ 21 * (1 - u) ^ 3
          + 8574 / 625 * (u - (4 / 5)) ^ 22 * (1 - u) ^ 2
          + 108 / 125 * (u - (4 / 5)) ^ 23 * (1 - u)
          + 1 / 50 * (u - (4 / 5)) ^ 24 := by positivity
      _ = (1 - 4 / 5 : ℝ) ^ 24 * (-(13 / 10) - 5 * (u - 4 / 5) - resPlusPoly u) := by
          rw [resPlusPoly_expr]; ring
  linarith only [(mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 - 4 / 5) ^ 24)).mp hnonneg]

private lemma residueFunc_epsTildePlus_pert_diff_le_two_thirds {s : ℝ} (hs : s ∈ Ioc 0 (2 / 3)) :
    residueFunc s⁻¹ 1 (1 - s ^ 3 / 10) (epsTildePlus s) -
        residueFunc s⁻¹ 1 1 (epsTildePlus s) ≤
      (4 / 5) * s ^ 2 + (2 / 5) * s ^ 5 + (6 / 25) * s ^ 6 := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr hs.1
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [hs.2])
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  set ε := epsTildePlus s
  have h1mε_eq : 1 - ε = s ^ 3 * (2 - s) * (2 - 3 * s) / 5 := by
    dsimp [ε]; rw [epsTildePlus_expr]; ring
  have h1mε_nn : 0 ≤ 1 - ε := by
    rw [h1mε_eq]
    have h2a : 0 ≤ 2 - s := by linarith only [hs.2]
    have h2b : 0 ≤ 2 - 3 * s := by linarith only [hs.2]
    have hs0 : 0 ≤ s := hs.1.le
    positivity
  have h1mε_le : 1 - ε ≤ (4 / 5) * s ^ 3 := by
    rw [h1mε_eq]
    have hs0 : 0 ≤ s := hs.1.le
    have hfac : (2 - s) * (2 - 3 * s) ≤ 4 := by nlinarith only [hs0, hs.2]
    nlinarith only [hfac, pow_nonneg hs0 3]
  have hs1 : s ≤ 1 := by linarith only [hs.2]
  obtain ⟨hε_lo, _⟩ := epsTildePlus_bounds_Ioc ⟨hs.1, hs1⟩
  have hε_le1 : ε ≤ 1 := by linarith only [h1mε_nn]
  have hε0 : 0 ≤ ε := by linarith only [hε_lo]
  set C₀ := 1 - s ^ 3 / 10
  have hs3_le1 : s ^ 3 ≤ 1 := pow_le_one₀ hs.1.le hs1
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith only [hs3_le1]
  have hC₀_le1 : C₀ ≤ 1 := by dsimp [C₀]; linarith only [pow_nonneg hs.1.le 3]
  have hdiff_eq := residueFunc_sq_diff_C u C₀ 1 ε hu
  conv_lhs at hdiff_eq => rw [← hsinv]
  have hsub_eq : 1 - C₀ = s ^ 3 / 10 := by dsimp [C₀]; ring
  have hu2_eq : u⁻¹ ^ 2 = s⁻¹ := by rw [hs_eq, inv_pow]
  have ht1 : (1 - C₀) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2) ≤ (4 / 5) * s ^ 2 := by
    have hquad : 4 * ε - 1 - ε ^ 2 ≤ 2 := by nlinarith only [hε_lo, hε_le1]
    have hquad_nn : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_lo, hε_le1]
    have hsum : C₀ + 1 ≤ 2 := by linarith only [hC₀_le1]
    have h1 : 2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) ≤ 8 := by
      nlinarith only [hquad, hquad_nn, hsum, hC₀_pos]
    have hs3_sinv : s ^ 3 * s⁻¹ = s ^ 2 := by field_simp [hs.1.ne']
    rw [hsub_eq, hu2_eq]
    have hprod : (s ^ 3 / 10) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * s⁻¹) =
        (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1)) / 10 * (s ^ 3 * s⁻¹) := by ring
    rw [hprod, hs3_sinv]
    nlinarith only [h1, sq_nonneg s]
  have ht2 : (1 - C₀) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4) ≤ (2 / 5) * s ^ 5 := by
    have he2 : ε ^ 2 ≤ 1 := by nlinarith only [hε0, hε_le1]
    have hsum1 : C₀ + 1 ≤ 2 := by linarith only [hC₀_le1]
    have hsum2 : C₀ ^ 2 + 1 ^ 2 ≤ 2 := by nlinarith only [hC₀_pos, hC₀_le1]
    have hu4 : u ^ 4 = s ^ 2 := by rw [hs_eq]; ring
    rw [hsub_eq, hu4]
    have hprod : ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) ≤ 4 := by
      have h12 : ε ^ 2 * (C₀ + 1) ≤ 2 := by nlinarith only [he2, hsum1, hC₀_pos, sq_nonneg ε]
      nlinarith only [h12, hsum2, hC₀_pos, sq_nonneg ε]
    have hs5_nn : 0 ≤ s ^ 5 := pow_nonneg hs.1.le 5
    have hfac_eq : (s ^ 3 / 10) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * s ^ 2) =
        (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2)) / 10 * s ^ 5 := by ring
    nlinarith only [hprod, hs5_nn, hfac_eq]
  have ht3 : (1 - C₀) * (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u) ≤ (6 / 25) * s ^ 6 := by
    have hS2 : C₀ ^ 2 + C₀ * 1 + 1 ^ 2 ≤ 3 := by nlinarith only [hC₀_pos, hC₀_le1]
    have hprod1 : ε * (1 - ε) ≤ (4 / 5) * s ^ 3 := by
      nlinarith only [hε0, hε_le1, h1mε_le, h1mε_nn]
    have hprod2 : ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) ≤ (12 / 5) * s ^ 3 := by
      have hnn : 0 ≤ C₀ ^ 2 + C₀ * 1 + 1 ^ 2 := by positivity
      have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs.1.le 3
      linarith only [mul_le_mul hprod1 hS2 hnn (mul_nonneg (by norm_num) hs3_nn)]
    have hprod3 : ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u ≤ (12 / 5) * s ^ 3 := by
      have hnn : 0 ≤ ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) := by positivity
      nlinarith only [hprod2, hnn, hu.le, hu_le1]
    rw [hsub_eq]
    have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs.1.le 3
    nlinarith only [hprod3, hs3_nn, show (s ^ 3 / 10) *
      (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u) =
      (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u) * s ^ 3 / 10 by ring]
  have ht4 : 0 ≤ (1 - C₀) * (7 * (1 - ε) * u⁻¹ ^ 5) := by
    have hs3_nn : 0 ≤ s ^ 3 := pow_nonneg hs.1.le 3
    rw [hsub_eq]; positivity
  rw [hdiff_eq]
  have hexp : (1 - C₀) *
      (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2
        + ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4
        + ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u
        - 7 * (1 - ε) * u⁻¹ ^ 5) =
      (1 - C₀) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2)
        + (1 - C₀) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4)
        + (1 - C₀) * (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u)
        - (1 - C₀) * (7 * (1 - ε) * u⁻¹ ^ 5) := by ring
  rw [hexp]; linarith only [ht1, ht2, ht3, ht4]

private lemma residueFunc_epsTildePlus_pert_diff_le_one {s : ℝ} (hs : s ∈ Ioc (2 / 3) 1) :
    residueFunc s⁻¹ 1 (1 - s ^ 3 / 10) (epsTildePlus s) -
        residueFunc s⁻¹ 1 1 (epsTildePlus s) ≤
      (83 / 50) * s ^ 2 := by
  set u := Real.sqrt s
  have hu : 0 < u := Real.sqrt_pos.mpr (by linarith only [hs.1])
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs.2
  have hs0 : 0 < s := by linarith only [hs.1]
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs0.le).symm
  have hsinv : s⁻¹ = (u⁻¹) ^ 2 := by rw [hs_eq, inv_pow]
  set ε := epsTildePlus s
  obtain ⟨hε_lo, hε_hi⟩ := epsTildePlus_bounds_Ioc ⟨hs0, hs.2⟩
  have h1mε_eq : 1 - ε = s ^ 3 * (2 - s) * (2 - 3 * s) / 5 := by
    dsimp [ε]; rw [epsTildePlus_expr]; ring
  have hε_sub_ge : 0 ≤ ε - 1 := by
    have : ε - 1 = s ^ 3 * (3 * s - 2) * (2 - s) / 5 := by linear_combination -h1mε_eq
    rw [this]; have h1 : 0 < 3 * s - 2 := by linarith only [hs.1]
    have h2 : 0 < 2 - s := by linarith only [hs.2]
    positivity
  have hε_sub_le : ε - 1 ≤ s ^ 4 / 5 := by
    have heq : ε - 1 = s ^ 3 * ((3 * s - 2) * (2 - s)) / 5 := by linear_combination -h1mε_eq
    rw [heq]
    have hfac : (3 * s - 2) * (2 - s) ≤ s := by
      have : s - (3 * s - 2) * (2 - s) = (1 - s) * (4 - 3 * s) := by ring
      have h1 : 0 ≤ 1 - s := sub_nonneg.mpr hs.2
      have h2 : 0 ≤ 4 - 3 * s := by linarith only [hs.2]
      linarith only [this, mul_nonneg h1 h2]
    nlinarith only [hfac, pow_nonneg hs0.le 3]
  set C₀ := 1 - s ^ 3 / 10
  have hs3_le1 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs.2
  have hC₀_pos : 0 < C₀ := by dsimp [C₀]; linarith only [hs3_le1]
  have hC₀_le1 : C₀ ≤ 1 := by dsimp [C₀]; linarith only [pow_nonneg hs0.le 3]
  have hdiff_eq := residueFunc_sq_diff_C u C₀ 1 ε hu
  conv_lhs at hdiff_eq => rw [← hsinv]
  have hsub_eq : 1 - C₀ = s ^ 3 / 10 := by dsimp [C₀]; ring
  have hu2_eq : u⁻¹ ^ 2 = s⁻¹ := by rw [hs_eq, inv_pow]
  have ht1 : (1 - C₀) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2) ≤ (118 / 125) * s ^ 2 := by
    have hquad : 4 * ε - 1 - ε ^ 2 ≤ 59 / 25 := by nlinarith only [hε_sub_ge, hε_hi]
    have hquad_nn : 0 ≤ 4 * ε - 1 - ε ^ 2 := by nlinarith only [hε_sub_ge, hε_hi]
    have hsum : C₀ + 1 ≤ 2 := by linarith only [hC₀_le1]
    have h1 : 2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) ≤ 236 / 25 := by
      nlinarith only [hquad, hquad_nn, hsum, hC₀_pos]
    have hs3_sinv : s ^ 3 * s⁻¹ = s ^ 2 := by field_simp [hs0.ne']
    rw [hsub_eq, hu2_eq]
    have hprod : (s ^ 3 / 10) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * s⁻¹) =
        (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1)) / 10 * (s ^ 3 * s⁻¹) := by ring
    rw [hprod, hs3_sinv]; nlinarith only [h1, sq_nonneg s]
  have ht2 : (1 - C₀) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4) ≤ (72 / 125) * s ^ 2 := by
    have he2 : ε ^ 2 ≤ 36 / 25 := by nlinarith only [hε_sub_ge, hε_hi]
    have hsum1 : C₀ + 1 ≤ 2 := by linarith only [hC₀_le1]
    have hsum2 : C₀ ^ 2 + 1 ^ 2 ≤ 2 := by nlinarith only [hC₀_pos, hC₀_le1]
    have hprod : ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) ≤ 144 / 25 := by
      have h12 : ε ^ 2 * (C₀ + 1) ≤ 72 / 25 := by
        nlinarith only [he2, hsum1, hC₀_pos, sq_nonneg ε]
      nlinarith only [h12, hsum2, hC₀_pos, sq_nonneg ε]
    have hs5_le : s ^ 5 ≤ s ^ 2 := by
      have : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs.2
      nlinarith only [this, sq_nonneg s]
    have hu4 : u ^ 4 = s ^ 2 := by rw [hs_eq]; ring
    rw [hsub_eq, hu4]
    have hstep : (s ^ 3 / 10) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * s ^ 2) ≤
        (144 / 250) * s ^ 5 := by
      have hs5_nn : 0 ≤ s ^ 5 := pow_nonneg hs0.le 5
      have hfac_eq : (s ^ 3 / 10) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * s ^ 2) =
          (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2)) / 10 * s ^ 5 := by ring
      nlinarith only [hprod, hs5_nn, hfac_eq]
    linarith only [hstep, hs5_le]
  have ht3 : (1 - C₀) * (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u) ≤ 0 := by
    have h1mε_np : 1 - ε ≤ 0 := by linarith only [hε_sub_ge]
    have hε_nn : 0 ≤ ε := by linarith only [hε_sub_ge]
    have hS2_nn : 0 ≤ C₀ ^ 2 + C₀ * 1 + 1 ^ 2 := by positivity
    have hsub_nn : 0 ≤ 1 - C₀ := by rw [hsub_eq]; positivity
    exact mul_nonpos_of_nonneg_of_nonpos hsub_nn
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hε_nn h1mε_np) hS2_nn) hu.le)
  have ht4 : -(1 - C₀) * (7 * (1 - ε) * u⁻¹ ^ 5) ≤ (7 / 50) * s ^ 2 := by
    have heq : -(1 - C₀) * (7 * (1 - ε) * u⁻¹ ^ 5) = (7 / 10) * (ε - 1) * u := by
      rw [hsub_eq, hs_eq]; field_simp [hu.ne']; ring
    rw [heq]
    have hs2_le : s ^ 2 ≤ 1 := pow_le_one₀ hs0.le hs.2
    have h4_le_2 : s ^ 4 ≤ s ^ 2 := by
      have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
      nlinarith only [this, hs2_le, sq_nonneg s]
    have h0 : 0 ≤ (7 / 10) * (ε - 1) := by linarith only [hε_sub_ge]
    have h1 : (7 / 10) * (ε - 1) * u ≤ (7 / 10) * (ε - 1) :=
      mul_le_of_le_one_right h0 hu_le1
    linarith only [h1, hε_sub_le, h4_le_2]
  rw [hdiff_eq]
  have hexp : (1 - C₀) *
      (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2
        + ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4
        + ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u
        - 7 * (1 - ε) * u⁻¹ ^ 5) =
      (1 - C₀) * (2 * (4 * ε - 1 - ε ^ 2) * (C₀ + 1) * u⁻¹ ^ 2)
        + (1 - C₀) * (ε ^ 2 * (C₀ + 1) * (C₀ ^ 2 + 1 ^ 2) * u ^ 4)
        + (1 - C₀) * (ε * (1 - ε) * (C₀ ^ 2 + C₀ * 1 + 1 ^ 2) * u)
        - (1 - C₀) * (7 * (1 - ε) * u⁻¹ ^ 5) := by ring
  rw [hexp]; linarith only [ht1, ht2, ht3, ht4]

private lemma epsTildePlus_base_le_two_thirds {s : ℝ} (hs : s ∈ Ioc 0 (2 / 3)) :
    residueFunc s⁻¹ 1 (1 - s ^ 3 / 10) (epsTildePlus s) ≤ -(565 / 1000) := by
  have hs1 : s ≤ 1 := by linarith only [hs.2]
  have hdiff := residueFunc_epsTildePlus_pert_diff_le_two_thirds hs
  rcases le_or_gt s (1 / 4) with hs14 | hs14
  · have hupp := lemma_es_upper ⟨hs.1, hs1⟩
    have hs2_le : s ^ 2 ≤ 1 / 16 := by nlinarith only [hs.1, hs14]
    have hs5_le : s ^ 5 ≤ 1 / 1024 := by
      have : s ^ 5 = s ^ 2 * s ^ 2 * s := by ring
      nlinarith only [this, hs.1, hs14, hs2_le, sq_nonneg s]
    have hs6_le : s ^ 6 ≤ 1 / 4096 := by
      have : s ^ 6 = s ^ 5 * s := by ring
      have hs5_nn : 0 ≤ s ^ 5 := pow_nonneg hs.1.le 5
      nlinarith only [this, hs.1, hs14, hs5_le, hs5_nn]
    linarith only [hupp, hdiff, hs2_le, hs5_le, hs6_le]
  · set u := Real.sqrt s
    have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs.1.le).symm
    have hR1_eq : residueFunc s⁻¹ 1 1 (epsTildePlus s) = resPlusPoly u :=
      residueFunc_inv_epsTildePlus_eq ⟨hs.1, hs1⟩
    have hu_ge : 1 / 2 < u := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num; exact hs14
    have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs1
    have hP := resPlusPoly_le_quad_half_one ⟨hu_ge.le, hu_le1⟩
    rcases le_or_gt u (5 / 8) with hu58 | hu58
    · have hs_le : s ≤ 25 / 64 := by nlinarith only [hs_eq, hu58, hu_ge]
      have hs5_le : (2 / 5) * s ^ 5 + (6 / 25) * s ^ 6 ≤ (3 / 100) * s ^ 2 := by
        have hs3 : s ^ 3 ≤ (25 / 64) ^ 3 := pow_le_pow_left₀ hs.1.le hs_le 3
        have hs4 : s ^ 4 ≤ (25 / 64) ^ 4 := pow_le_pow_left₀ hs.1.le hs_le 4
        nlinarith only [hs3, hs4, sq_nonneg s, show s ^ 5 = s ^ 3 * s ^ 2 by ring,
          show s ^ 6 = s ^ 4 * s ^ 2 by ring]
      have ha : 0 ≤ u - 1 / 2 := by linarith only [hu_ge]
      have hv : 0 ≤ 5 / 8 - u := sub_nonneg.mpr hu58
      have hpos : 0 ≤ (5 / 8 - 1 / 2 : ℝ) ^ 4 * (-(566 / 1000) -
          (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (83 / 100) * u ^ 4)) :=
        calc (0 : ℝ) ≤
            9311 / 120000 * ((5 / 8) - u) ^ 4
              + 16619 / 120000 * (u - (1 / 2)) * ((5 / 8) - u) ^ 3
              + 17751 / 320000 * (u - (1 / 2)) ^ 2 * ((5 / 8) - u) ^ 2
              + 4979 / 1920000 * (u - (1 / 2)) ^ 3 * ((5 / 8) - u)
              + 240191 / 30720000 * (u - (1 / 2)) ^ 4 := by positivity
          _ = (5 / 8 - 1 / 2 : ℝ) ^ 4 * (-(566 / 1000) -
                (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (83 / 100) * u ^ 4)) := by ring
      have hq := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (5 / 8 - 1 / 2) ^ 4)).mp hpos
      have hs2_u4 : s ^ 2 = u ^ 4 := by rw [hs_eq]; ring
      linarith only [hdiff, hR1_eq, hP, hs5_le, hq, hs2_u4]
    · rcases le_or_gt u (11 / 16) with hu11 | hu11
      · have hs_le : s ≤ 121 / 256 := by nlinarith only [hs_eq, hu11, hu_ge]
        have hs5_le : (2 / 5) * s ^ 5 + (6 / 25) * s ^ 6 ≤ (11 / 200) * s ^ 2 := by
          have hs3 : s ^ 3 ≤ (121 / 256) ^ 3 := pow_le_pow_left₀ hs.1.le hs_le 3
          have hs4 : s ^ 4 ≤ (121 / 256) ^ 4 := pow_le_pow_left₀ hs.1.le hs_le 4
          nlinarith only [hs3, hs4, sq_nonneg s, show s ^ 5 = s ^ 3 * s ^ 2 by ring,
            show s ^ 6 = s ^ 4 * s ^ 2 by ring]
        have ha : 0 ≤ u - 5 / 8 := by linarith only [hu58]
        have hv : 0 ≤ 11 / 16 - u := sub_nonneg.mpr hu11
        have hpos : 0 ≤ (11 / 16 - 5 / 8 : ℝ) ^ 4 * (-(566 / 1000) -
            (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (171 / 200) * u ^ 4)) :=
          calc (0 : ℝ) ≤
              246007 / 61440000 * ((11 / 16) - u) ^ 4
                + 885689 / 30720000 * (u - (5 / 8)) * ((11 / 16) - u) ^ 3
                + 3518103 / 40960000 * (u - (5 / 8)) ^ 2 * ((11 / 16) - u) ^ 2
                + 12384281 / 122880000 * (u - (5 / 8)) ^ 3 * ((11 / 16) - u)
                + 39032887 / 983040000 * (u - (5 / 8)) ^ 4 := by positivity
            _ = (11 / 16 - 5 / 8 : ℝ) ^ 4 * (-(566 / 1000) -
                  (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (171 / 200) * u ^ 4)) := by ring
        have hq :=
          (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (11 / 16 - 5 / 8) ^ 4)).mp hpos
        have hs2_u4 : s ^ 2 = u ^ 4 := by rw [hs_eq]; ring
        linarith only [hdiff, hR1_eq, hP, hs5_le, hq, hs2_u4]
      · rcases le_or_gt u (3 / 4) with hu34 | hu34
        · have hs_le : s ≤ 9 / 16 := by nlinarith only [hs_eq, hu34, hu_ge]
          have hs5_le : (2 / 5) * s ^ 5 + (6 / 25) * s ^ 6 ≤ 31 / 1000 := by
            have hs5 : s ^ 5 ≤ (9 / 16) ^ 5 := pow_le_pow_left₀ hs.1.le hs_le 5
            have hs6 : s ^ 6 ≤ (9 / 16) ^ 6 := pow_le_pow_left₀ hs.1.le hs_le 6
            linarith only [hs5, hs6]
          have ha : 0 ≤ u - 11 / 16 := by linarith only [hu11]
          have hv : 0 ≤ 3 / 4 - u := sub_nonneg.mpr hu34
          have hpos : 0 ≤ (3 / 4 - 11 / 16 : ℝ) ^ 4 * (-(566 / 1000) -
              (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (4 / 5) * u ^ 4 + 31 / 1000)) :=
            calc (0 : ℝ) ≤
                644921 / 30720000 * ((3 / 4) - u) ^ 4
                  + 281249 / 1920000 * (u - (11 / 16)) * ((3 / 4) - u) ^ 3
                  + 107481 / 320000 * (u - (11 / 16)) ^ 2 * ((3 / 4) - u) ^ 2
                  + 37889 / 120000 * (u - (11 / 16)) ^ 3 * ((3 / 4) - u)
                  + 12641 / 120000 * (u - (11 / 16)) ^ 4 := by positivity
              _ = (3 / 4 - 11 / 16 : ℝ) ^ 4 * (-(566 / 1000) -
                    (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (4 / 5) * u ^ 4 + 31 / 1000)) := by ring
          have hq :=
            (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (3 / 4 - 11 / 16) ^ 4)).mp hpos
          have hs2_u4 : s ^ 2 = u ^ 4 := by rw [hs_eq]; ring
          linarith only [hdiff, hR1_eq, hP, hs5_le, hq, hs2_u4]
        · have hu56 : u ≤ 5 / 6 := by
            rw [Real.sqrt_le_iff]; refine ⟨by norm_num, ?_⟩; linarith only [hs.2]
          have hs5_le : (2 / 5) * s ^ 5 + (6 / 25) * s ^ 6 ≤ 37 / 500 := by
            have hs5 : s ^ 5 ≤ (2 / 3) ^ 5 := pow_le_pow_left₀ hs.1.le hs.2 5
            have hs6 : s ^ 6 ≤ (2 / 3) ^ 6 := pow_le_pow_left₀ hs.1.le hs.2 6
            linarith only [hs5, hs6]
          have ha : 0 ≤ u - 3 / 4 := by linarith only [hu34]
          have hv : 0 ≤ 5 / 6 - u := sub_nonneg.mpr hu56
          have hpos : 0 ≤ (5 / 6 - 3 / 4 : ℝ) ^ 4 * (-(565 / 1000) -
              (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (4 / 5) * u ^ 4 + 37 / 500)) :=
            calc (0 : ℝ) ≤
                7601 / 120000 * ((5 / 6) - u) ^ 4
                  + 1971 / 5000 * (u - (3 / 4)) * ((5 / 6) - u) ^ 3
                  + 37771 / 45000 * (u - (3 / 4)) ^ 2 * ((5 / 6) - u) ^ 2
                  + 4208 / 5625 * (u - (3 / 4)) ^ 3 * ((5 / 6) - u)
                  + 97019 / 405000 * (u - (3 / 4)) ^ 4 := by positivity
              _ = (5 / 6 - 3 / 4 : ℝ) ^ 4 * (-(565 / 1000) -
                    (-(2 / 3) - 8 * (u - 14 / 25) ^ 2 + (4 / 5) * u ^ 4 + 37 / 500)) := by ring
          have hq :=
            (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (5 / 6 - 3 / 4) ^ 4)).mp hpos
          have hs2_u4 : s ^ 2 = u ^ 4 := by rw [hs_eq]; ring
          linarith only [hdiff, hR1_eq, hP, hs5_le, hq, hs2_u4]

private lemma epsTildePlus_base_le_one {s : ℝ} (hs : s ∈ Ioc (2 / 3) 1) :
    residueFunc s⁻¹ 1 (1 - s ^ 3 / 10) (epsTildePlus s) ≤ -(565 / 1000) := by
  have hs0 : 0 < s := by linarith only [hs.1]
  set u := Real.sqrt s
  have hs_eq : s = u ^ 2 := (Real.sq_sqrt hs0.le).symm
  have hR1_eq : residueFunc s⁻¹ 1 1 (epsTildePlus s) = resPlusPoly u :=
    residueFunc_inv_epsTildePlus_eq ⟨hs0, hs.2⟩
  have hu_ge : 4 / 5 ≤ u := by
    rw [Real.le_sqrt (by norm_num) hs0.le]; norm_num; linarith only [hs.1]
  have hu_le1 : u ≤ 1 := Real.sqrt_le_one.mpr hs.2
  have hP := resPlusPoly_le_linear_four_fifths_one ⟨hu_ge, hu_le1⟩
  have hdiff := residueFunc_epsTildePlus_pert_diff_le_one hs
  have ha : 0 ≤ u - 4 / 5 := sub_nonneg.mpr hu_ge
  have hv : 0 ≤ 1 - u := sub_nonneg.mpr hu_le1
  have hpos : 0 ≤ (1 - 4 / 5 : ℝ) ^ 4 * (-(6 / 10) -
      (-(13 / 10) - 5 * (u - 4 / 5) + (83 / 50) * u ^ 4)) :=
    calc (0 : ℝ) ≤
        627 / 31250 * (1 - u) ^ 4
          + 1251 / 3125 * (u - (4 / 5)) * (1 - u) ^ 3
          + 516 / 625 * (u - (4 / 5)) ^ 2 * (1 - u) ^ 2
          + 61 / 125 * (u - (4 / 5)) ^ 3 * (1 - u)
          + 1 / 25 * (u - (4 / 5)) ^ 4 := by positivity
      _ = (1 - 4 / 5 : ℝ) ^ 4 * (-(6 / 10) -
            (-(13 / 10) - 5 * (u - 4 / 5) + (83 / 50) * u ^ 4)) := by ring
  have hq := (mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < (1 - 4 / 5) ^ 4)).mp hpos
  have hs2_u4 : s ^ 2 = u ^ 4 := by rw [hs_eq]; ring
  linarith only [hdiff, hR1_eq, hP, hq, hs2_u4]

/-- Uniform upper bound `R(s⁻¹, q, C, epsTildePlus s) < -(1 / 2)` for all `s ∈ (0, 1]`,
`|q - 1| ≤ s⁴ / 200`, and `|1 - C| ≤ s³ / 10`. -/
theorem lemma_es_perturbed_upper {s q C : ℝ} (hs : s ∈ Ioc 0 1)
    (hq : |q - 1| ≤ s ^ 4 / 200) (hC : |1 - C| ≤ s ^ 3 / 10) :
    residueFunc s⁻¹ q C (epsTildePlus s) < -(1 / 2) := by
  have hs0 : 0 < s := hs.1
  have hs3_le1 : s ^ 3 ≤ 1 := pow_le_one₀ hs0.le hs.2
  have hC_bds := abs_le.mp hC
  have hC_lo : 1 - s ^ 3 / 10 ≤ C := by linarith only [hC_bds.2]
  have hC_ge9 : 9 / 10 ≤ 1 - s ^ 3 / 10 := by linarith only [hs3_le1]
  have hC_le1 : 1 - s ^ 3 / 10 ≤ 11 / 10 := by linarith only [pow_nonneg hs0.le 3]
  have hC_hi : C ≤ 11 / 10 := by linarith only [hC_bds.1, hs3_le1]
  have hClo_mem : 1 - s ^ 3 / 10 ∈ Icc (9 / 10) (11 / 10) := ⟨hC_ge9, hC_le1⟩
  have hC_mem : C ∈ Icc (9 / 10) (11 / 10) := ⟨hC_ge9.trans hC_lo, hC_hi⟩
  have hanti := residueFunc_anti_C_epsTildePlus hs hClo_mem hC_mem hC_lo
  have hbase : residueFunc s⁻¹ 1 (1 - s ^ 3 / 10) (epsTildePlus s) ≤ -(565 / 1000) := by
    rcases le_or_gt s (2 / 3) with hs23 | hs23
    · exact epsTildePlus_base_le_two_thirds ⟨hs0, hs23⟩
    · exact epsTildePlus_base_le_one ⟨hs23, hs.2⟩
  obtain ⟨hε_lo, hε_hi⟩ := epsTildePlus_bounds_Ioc hs
  have hq_err := (abs_le.mp (residueFunc_q_pert_abs_le (C := C) hs hq hε_lo hε_hi)).2
  linarith only [hanti, hbase, hq_err]

/-- **Lemma 4.1 (`\label{lm:es}`, perturbed parameters)**: for every `s ∈ (0, 1]`,
`|q - 1| ≤ s⁴ / 200`, `|1 - C| ≤ s³ / 10`, and target residue `r ∈ [-1 / 2, 1 / 2]`, there exists
`ε ∈ (epsTildeMinus s, epsTildePlus s)` solving `residueFunc s⁻¹ q C ε = r`. -/
theorem exists_root_residueFunc_perturbed_mem_Ioo {s q C r : ℝ} (hs : s ∈ Ioc 0 1)
    (hq : |q - 1| ≤ s ^ 4 / 200) (hC : |1 - C| ≤ s ^ 3 / 10)
    (hr : r ∈ Icc (-(1 / 2)) (1 / 2)) :
    ∃ ε ∈ Ioo (epsTildeMinus s) (epsTildePlus s), residueFunc s⁻¹ q C ε = r := by
  have hs0 : 0 < s := hs.1
  have hs5 : 0 < 5 - 3 * s := by linarith only [hs.2]
  have hlt : epsTildeMinus s < epsTildePlus s := by
    have hdiff : epsTildePlus s - epsTildeMinus s = (5 - 3 * s) / 5 * s ^ 4 := by
      rw [epsTildeMinus_expr, epsTildePlus_expr]; ring
    linarith only [hdiff, show 0 < (5 - 3 * s) / 5 * s ^ 4 by positivity]
  have hcont : Continuous (residueFunc s⁻¹ q C) := by
    have hfun : residueFunc s⁻¹ q C = fun ε ↦
        (1 - q ^ 2 * (1 + ε) ^ 2 / 4) * 5 * (s⁻¹) ^ 4
          + 7 * (1 - ε) * C * (s⁻¹) ^ ((5 : ℝ) / 2)
          - 2 * (4 * ε - 1 - ε ^ 2) * C ^ 2 * s⁻¹
          - ε * (1 - ε) * C ^ 3 * (s⁻¹) ^ (-(1 : ℝ) / 2)
          - ε ^ 2 * C ^ 4 * (s⁻¹) ^ (-2 : ℝ)
          + 5 * q ^ 2 * (1 + ε) ^ 2 / 4 := by
      funext ε; exact residueFunc_def s⁻¹ q C ε
    rw [hfun]; fun_prop
  have hlow := lemma_es_perturbed_lower hs hq hC
  have hupp := lemma_es_perturbed_upper hs hq hC
  have hr_mem : r ∈ Icc (residueFunc s⁻¹ q C (epsTildePlus s))
      (residueFunc s⁻¹ q C (epsTildeMinus s)) :=
    ⟨by linarith only [hr.1, hupp], by linarith only [hr.2, hlow]⟩
  obtain ⟨ε, hε_mem, hε_eq⟩ := intermediate_value_Icc' hlt.le hcont.continuousOn hr_mem
  refine ⟨ε, ⟨lt_of_le_of_ne hε_mem.1 ?_, lt_of_le_of_ne hε_mem.2 ?_⟩, hε_eq⟩
  · rintro rfl; linarith only [hr.2, hlow, hε_eq]
  · rintro rfl; linarith only [hr.1, hupp, hε_eq]

end Papers.arxiv_2311_04065

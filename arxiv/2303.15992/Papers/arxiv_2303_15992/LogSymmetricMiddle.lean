module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenz Frühwirth, Manuel Hauke, "On the
   metric upper density of Birkhoff sums for irrational rotations", arXiv:2303.15992,
   https://arxiv.org/abs/2303.15992, DOI: https://doi.org/10.1088/1361-6544/ad086f. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
 -/

public import Papers.arxiv_2303_15992.LogSymmetricPrep

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Paired Grid Cancellation and Middle Block Estimate for Symmetric Logarithmic Singularities

This module proves the middle-block Birkhoff sum estimate along the maximal-partial-quotient
Ostrowski block `b_{K₀ - 1} q_{K₀ - 1}` for centered symmetric logarithmic singularities
(`arXiv:2303.15992`, Subsection 4.3):

- **Paired cell cancellation**: Taylor comparison of `symLogKernel` on symmetric grid cells
  `[j / q₀, (j + 1) / q₀]` and `[(q₀ - 1 - j) / q₀, (q₀ - j) / q₀]` cancels the first-order
  `1 / j` logarithmic terms up to `|ε₁ - ε₂| / j + 1 / j^2`.
- **Boundary-cell clearance**: across `0 ≤ b < b_{K₀ - 1}`, at most one sub-block approaches `q`
  closer than `1 / (4 q_{K₀})`, while all remaining boundary cells are controlled via `a_{K₀}`.
- **Partition `B₁ ∪ B₂ ∪ B₃` and middle-block bound**
  (`exists_abs_middle_block_centeredSymLog_le`): partitions `Finset.range b_{K₀ - 1}` into two
  non-wrapping regimes `B₁, B₂` and at most one integer-crossing index `B₃`, bounding
  `|S_{b_{K₀ - 1} q_{K₀ - 1}}(centeredSymLog q, α, N' α)|`.

## Main declarations

- `exists_abs_middle_block_centeredSymLog_le`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Subsection 4.3):
  - `\label{final_symm_log_estim}` (middle-block paired cancellation, `B₁, B₂, B₃` split, and
    boundary clearance, lines 1161–1270): `exists_abs_middle_block_centeredSymLog_le`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset MeasureTheory Set
open PaperLib PaperLib.Dynamics

namespace Papers.arxiv_2303_15992

/-! ### 3. Paired Grid Cancellation and Middle Block Estimate -/

section MiddleBlockEstimate

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.distInt u = |u| := by
  simpa using Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 0) (by simpa using hu)

private lemma distInt_on_first_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.distInt u = u := by
  rw [distInt_eq_abs_of_abs_le_half (by rw [abs_of_nonneg hu0]; exact hu1), abs_of_nonneg hu0]

private lemma distInt_on_second_half {u : ℝ} (hu0 : 1 / 2 ≤ u) (hu1 : u ≤ 1) :
    Real.distInt u = 1 - u := by
  have h := Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 1)
    (by rw [Int.cast_one, abs_le]; constructor <;> linarith)
  simpa [abs_of_nonpos (by linarith : u - 1 ≤ 0)] using h

private lemma setIntegral_Ico_eq_intervalIntegral (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

private lemma log_one_add_div_bounds {u : ℝ} {j : ℕ} (hj : 1 ≤ j) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) ≤ Real.log (1 + u / (j : ℝ)) ∧
      Real.log (1 + u / (j : ℝ)) ≤ u / (j : ℝ) := by
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  refine ⟨?_, by linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + u / (j : ℝ))]⟩
  have h1 := Real.le_log_one_add_of_nonneg (div_nonneg hu0 hjR.le)
  have hden : 0 < u + 2 * (j : ℝ) := by positivity
  have hrew : 2 * (u / (j : ℝ)) / (u / (j : ℝ) + 2) = 2 * u / (u + 2 * (j : ℝ)) := by
    field_simp [hjR.ne', hden.ne']
  have hlhs : u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) =
      (2 * (j : ℝ) * u - 1) / (2 * (j : ℝ) ^ 2) := by field_simp [hjR.ne']
  have h2 : u / (j : ℝ) - 1 / (2 * (j : ℝ) ^ 2) ≤ 2 * (u / (j : ℝ)) / (u / (j : ℝ) + 2) := by
    rw [hlhs, hrew, div_le_div_iff₀ (by positivity) hden]
    have hu_sq : u ^ 2 ≤ 1 := by nlinarith
    nlinarith
  exact h2.trans h1

private lemma cell_log_taylor_approx {q₀ j : ℕ} (hq₀ : 1 ≤ q₀) (hj : 1 ≤ j) {w : ℝ}
    (hw0 : 0 < w) (hw1 : w < 1) :
    |(Real.log (((j : ℝ) + w) / (q₀ : ℝ)) -
        (q₀ : ℝ) * (∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x)) -
        (w - 1 / 2) / (j : ℝ)| ≤ 1 / (2 * (j : ℝ) ^ 2) := by
  have hqR : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr hq₀
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj
  have hcell : Real.log (((j : ℝ) + w) / (q₀ : ℝ)) -
      (q₀ : ℝ) * (∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x) =
      Real.log (1 + w / (j : ℝ)) - ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) + 1 := by
    rw [integral_log]
    have hlog1 : Real.log (((j : ℝ) + w) / (q₀ : ℝ)) =
        Real.log ((j : ℝ) / (q₀ : ℝ)) + Real.log (1 + w / (j : ℝ)) := by
      rw [← Real.log_mul (div_pos hjR hqR).ne' (by positivity)]; congr 1
      field_simp [hjR.ne', hqR.ne']
    have hlog2 : Real.log (((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)) =
        Real.log ((j : ℝ) / (q₀ : ℝ)) + Real.log (1 + 1 / (j : ℝ)) := by
      rw [← Real.log_mul (div_pos hjR hqR).ne' (by positivity)]; congr 1
      push_cast; field_simp [hjR.ne', hqR.ne']
    rw [hlog1, hlog2]; push_cast; field_simp [hqR.ne']; ring
  rw [hcell]
  obtain ⟨hu_lo, hu_hi⟩ := log_one_add_div_bounds hj hw0.le hw1.le
  let x : ℝ := 1 / (2 * (j : ℝ) + 1)
  have h1 : 2 * (j : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (j : ℝ) + 1 ≠ 0 := by positivity
  have hdiv : (1 + x) / (1 - x) = 1 + 1 / (j : ℝ) := by
    dsimp only [x]; field_simp [hjR.ne', h1]; ring
  have hbound := Real.log_div_le_sum_range_add (by positivity : 0 ≤ x)
    ((div_lt_one (by positivity)).mpr (by linarith) : x < 1) 1
  rw [hdiv, Finset.sum_range_one] at hbound; norm_num at hbound
  have hrem : x + x ^ 3 / (1 - x ^ 2) =
      1 / (2 * (j : ℝ) + 1) + 1 / (4 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1)) := by
    dsimp only [x]
    have h3 : 1 - (1 / (2 * (j : ℝ) + 1)) ^ 2 =
        4 * (j : ℝ) * ((j : ℝ) + 1) / (2 * (j : ℝ) + 1) ^ 2 := by field_simp [h1]; ring
    rw [h3]; field_simp [hjR.ne', h1, h2]
  rw [hrem] at hbound
  have hv_hi : ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) ≤ 1 + 1 / (2 * (j : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hbound (by positivity : (0 : ℝ) ≤ 2 * ((j : ℝ) + 1))
    rw [← one_div] at hmul
    have hlin : 2 * ((j : ℝ) + 1) *
        (1 / (2 * (j : ℝ) + 1) + 1 / (4 * (j : ℝ) * ((j : ℝ) + 1) * (2 * (j : ℝ) + 1))) =
        1 + 1 / (2 * (j : ℝ)) := by field_simp [hjR.ne', h1, h2]; ring
    linarith [show 2 * ((j : ℝ) + 1) * (1 / 2 * Real.log (1 + 1 / (j : ℝ))) =
      ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) by ring]
  have hv_lo : 1 + 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) ^ 2) ≤
      ((j : ℝ) + 1) * Real.log (1 + 1 / (j : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left
      (Real.le_log_one_add_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (j : ℝ)))
      (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
    have hrew : ((j : ℝ) + 1) * (2 * (1 / (j : ℝ)) / (1 / (j : ℝ) + 2)) =
        1 + 1 / (2 * (j : ℝ) + 1) := by field_simp [hjR.ne', h1]; ring
    have hdiff : 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) + 1) =
        1 / (2 * (j : ℝ) * (2 * (j : ℝ) + 1)) := by field_simp [hjR.ne', h1]; ring
    have hgap : 1 / (2 * (j : ℝ)) - 1 / (2 * (j : ℝ) + 1) ≤ 1 / (2 * (j : ℝ) ^ 2) := by
      rw [hdiff]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    linarith
  have hlin : (w - 1 / 2) / (j : ℝ) = w / (j : ℝ) - 1 / (2 * (j : ℝ)) := by field_simp [hjR.ne']
  rw [hlin, abs_le]; exact ⟨by linarith, by linarith⟩

private noncomputable def symCellIntegral (q₀ j : ℕ) : ℝ :=
  (q₀ : ℝ) * ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), symLogKernel x

private lemma symCellIntegral_lower {q₀ j : ℕ} (hq₀ : 2 ≤ q₀) (hj : j < q₀ / 2) :
    symCellIntegral q₀ j =
      (q₀ : ℝ) * ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x := by
  have hqR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hhi : ((j + 1 : ℕ) : ℝ) / (q₀ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqR]
    have h2R : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
      exact_mod_cast (show 2 * (j + 1) ≤ q₀ by omega)
    linarith
  dsimp only [symCellIntegral]; congr 1
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by gcongr; omega)] at hx
  rw [symLogKernel_eq, distInt_on_first_half ((div_nonneg (Nat.cast_nonneg j) hqR.le).trans hx.1)
    (hx.2.trans hhi)]

private lemma symCellIntegral_upper {q₀ j : ℕ} (hq₀ : 2 ≤ q₀) (hj : j < q₀ / 2) :
    symCellIntegral q₀ (q₀ - 1 - j) =
      (q₀ : ℝ) * ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x := by
  have hqR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  let k : ℕ := q₀ - 1 - j
  have hk_ge : 1 / 2 ≤ (k : ℝ) / (q₀ : ℝ) := by
    rw [le_div_iff₀ hqR]
    have h2R : (q₀ : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show q₀ ≤ 2 * k by omega)
    linarith
  have hk1_le : ((k + 1 : ℕ) : ℝ) / (q₀ : ℝ) ≤ 1 :=
    (div_le_one hqR).mpr (by exact_mod_cast (show k + 1 ≤ q₀ by omega))
  dsimp only [symCellIntegral]
  change (q₀ : ℝ) *
      (∫ x in ((k : ℝ) / (q₀ : ℝ))..(((k + 1 : ℕ) : ℝ) / (q₀ : ℝ)), symLogKernel x) =
    (q₀ : ℝ) * ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x
  congr 1
  have hcongr : (∫ x in ((k : ℝ) / (q₀ : ℝ))..(((k + 1 : ℕ) : ℝ) / (q₀ : ℝ)), symLogKernel x) =
      ∫ x in ((k : ℝ) / (q₀ : ℝ))..(((k + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log (1 - x) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le (by gcongr; omega)] at hx
    rw [symLogKernel_eq, distInt_on_second_half (hk_ge.trans hx.1) (hx.2.trans hk1_le)]
  rw [hcongr, intervalIntegral.integral_comp_sub_left Real.log 1]
  have ha : 1 - ((k + 1 : ℕ) : ℝ) / (q₀ : ℝ) = (j : ℝ) / (q₀ : ℝ) := by
    have hkR : ((k + 1 : ℕ) : ℝ) + (j : ℝ) = (q₀ : ℝ) := by
      exact_mod_cast (show (k + 1) + j = q₀ by omega)
    field_simp [hqR.ne']; linarith
  have hb : 1 - (k : ℝ) / (q₀ : ℝ) = ((j + 1 : ℕ) : ℝ) / (q₀ : ℝ) := by
    have hkR : (k : ℝ) + ((j + 1 : ℕ) : ℝ) = (q₀ : ℝ) := by
      exact_mod_cast (show k + (j + 1) = q₀ by omega)
    field_simp [hqR.ne']; linarith
  rw [ha, hb]

private lemma paired_cell_symLog_sub_le {q₀ j : ℕ} (hq₀ : 2 ≤ q₀)
    (hj : j ∈ Finset.Ico 1 (q₀ / 2)) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁ ∧ ε₁ < 1)
    (hε₂ : 0 < ε₂ ∧ ε₂ < 1) :
    |(symLogKernel (((j : ℝ) + ε₁) / (q₀ : ℝ)) - symCellIntegral q₀ j) +
        (symLogKernel ((((q₀ - 1 - j : ℕ) : ℝ) + ε₂) / (q₀ : ℝ)) -
          symCellIntegral q₀ (q₀ - 1 - j))| ≤
      |ε₁ - ε₂| / (j : ℝ) + 1 / (j : ℝ) ^ 2 := by
  obtain ⟨hj1, hj_lt⟩ := Finset.mem_Ico.mp hj
  have hqR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hjR : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj1
  have hy1_hi : ((j : ℝ) + ε₁) / (q₀ : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqR]
    have h2R : (2 : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ (q₀ : ℝ) := by
      exact_mod_cast (show 2 * (j + 1) ≤ q₀ by omega)
    push_cast at h2R; linarith [hε₁.2]
  have hy1_eq : symLogKernel (((j : ℝ) + ε₁) / (q₀ : ℝ)) =
      Real.log (((j : ℝ) + ε₁) / (q₀ : ℝ)) := by
    rw [symLogKernel_eq, distInt_on_first_half (div_nonneg (by linarith [hε₁.1]) hqR.le) hy1_hi]
  let k : ℕ := q₀ - 1 - j
  have hy2_lo : 1 / 2 ≤ ((k : ℝ) + ε₂) / (q₀ : ℝ) := by
    rw [le_div_iff₀ hqR]
    have h2R : (q₀ : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (show q₀ ≤ 2 * k by omega)
    linarith [hε₂.1]
  have hy2_hi : ((k : ℝ) + ε₂) / (q₀ : ℝ) ≤ 1 := by
    rw [div_le_one hqR]
    have hk_le : (k : ℝ) + 1 ≤ (q₀ : ℝ) := by exact_mod_cast (show k + 1 ≤ q₀ by omega)
    linarith [hε₂.2]
  have hy2_eq : symLogKernel (((k : ℝ) + ε₂) / (q₀ : ℝ)) =
      Real.log (((j : ℝ) + (1 - ε₂)) / (q₀ : ℝ)) := by
    rw [symLogKernel_eq, distInt_on_second_half hy2_lo hy2_hi]; congr 1
    have hkR : (k : ℝ) + 1 + (j : ℝ) = (q₀ : ℝ) := by
      exact_mod_cast (show k + 1 + j = q₀ by omega)
    field_simp [hqR.ne']; linarith
  rw [hy1_eq, hy2_eq, symCellIntegral_lower hq₀ hj_lt, symCellIntegral_upper hq₀ hj_lt]
  have ht1 := cell_log_taylor_approx (by omega : 1 ≤ q₀) hj1 hε₁.1 hε₁.2
  have ht2 := cell_log_taylor_approx (by omega : 1 ≤ q₀) hj1 (by linarith [hε₂.2] : 0 < 1 - ε₂)
    (by linarith [hε₂.1] : 1 - ε₂ < 1)
  let I_j : ℝ := (q₀ : ℝ) *
    ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), Real.log x
  let A₁ : ℝ := (Real.log (((j : ℝ) + ε₁) / (q₀ : ℝ)) - I_j) - (ε₁ - 1 / 2) / (j : ℝ)
  let A₂ : ℝ := (Real.log (((j : ℝ) + (1 - ε₂)) / (q₀ : ℝ)) - I_j) -
    ((1 - ε₂) - 1 / 2) / (j : ℝ)
  have hsum_id : (Real.log (((j : ℝ) + ε₁) / (q₀ : ℝ)) - I_j) +
      (Real.log (((j : ℝ) + (1 - ε₂)) / (q₀ : ℝ)) - I_j) =
      (ε₁ - ε₂) / (j : ℝ) + A₁ + A₂ := by dsimp only [A₁, A₂]; field_simp [hjR.ne']; ring
  change |(Real.log (((j : ℝ) + ε₁) / (q₀ : ℝ)) - I_j) +
    (Real.log (((j : ℝ) + (1 - ε₂)) / (q₀ : ℝ)) - I_j)| ≤ _
  rw [hsum_id]
  have htri1 := abs_add_le ((ε₁ - ε₂) / (j : ℝ) + A₁) A₂
  have htri2 := abs_add_le ((ε₁ - ε₂) / (j : ℝ)) A₁
  rw [abs_div, abs_of_pos hjR] at htri2
  have hsq : 1 / (2 * (j : ℝ) ^ 2) + 1 / (2 * (j : ℝ) ^ 2) = 1 / (j : ℝ) ^ 2 := by ring
  linarith

private lemma odd_mid_cell_symLog_sub_le {q₀ : ℕ} (hq₀ : 3 ≤ q₀) (hodd : q₀ % 2 = 1)
    {ε : ℝ} (hε : 0 < ε ∧ ε < 1) :
    |symLogKernel ((((q₀ / 2 : ℕ) : ℝ) + ε) / (q₀ : ℝ)) - symCellIntegral q₀ (q₀ / 2)| ≤ 4 := by
  let m : ℕ := q₀ / 2
  have hqR : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hbounds : ∀ x : ℝ, (m : ℝ) / (q₀ : ℝ) ≤ x → x ≤ ((m + 1 : ℕ) : ℝ) / (q₀ : ℝ) →
      |symLogKernel x| ≤ 2 := fun x hx1 hx2 ↦ by
    have hlo : 1 / 3 ≤ x :=
      (by rw [le_div_iff₀ hqR]
          have hqm : (q₀ : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (show q₀ ≤ 3 * m by omega)
          linarith : 1 / 3 ≤ (m : ℝ) / (q₀ : ℝ)).trans hx1
    have hhi : x ≤ 2 / 3 := hx2.trans (by
      rw [div_le_iff₀ hqR]
      have hmq : 3 * ((m + 1 : ℕ) : ℝ) ≤ 2 * (q₀ : ℝ) := by
        exact_mod_cast (show 3 * (m + 1) ≤ 2 * q₀ by omega)
      linarith)
    have hd_lo : 1 / 3 ≤ Real.distInt x := by
      rcases le_total x (1 / 2) with h12 | h12
      · rw [distInt_on_first_half (by linarith) h12]; exact hlo
      · rw [distInt_on_second_half h12 (by linarith)]; linarith
    have hd_hi : Real.distInt x ≤ 1 := (Real.distInt_le_half x).trans (by norm_num)
    rw [symLogKernel_eq, abs_of_nonpos (Real.log_nonpos (by linarith) hd_hi)]
    have hlog3 : Real.log 3 ≤ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
    have hge := Real.log_le_log (by norm_num) hd_lo
    rw [one_div, Real.log_inv] at hge; linarith
  have hy_abs : |symLogKernel (((m : ℝ) + ε) / (q₀ : ℝ))| ≤ 2 :=
    hbounds _ (div_le_div_of_nonneg_right (by linarith [hε.1]) hqR.le)
      (div_le_div_of_nonneg_right (by push_cast; linarith [hε.2]) hqR.le)
  have hint_abs : |symCellIntegral q₀ m| ≤ 2 := by
    dsimp only [symCellIntegral]
    rw [abs_mul, abs_of_pos hqR, ← Real.norm_eq_abs]
    have hle : ((m : ℝ) / (q₀ : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / (q₀ : ℝ) := by gcongr; omega
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (m : ℝ) / (q₀ : ℝ))
      (b := ((m + 1 : ℕ) : ℝ) / (q₀ : ℝ)) (C := 2) fun x hx ↦ by
        rw [Set.uIoc_of_le hle] at hx; rw [Real.norm_eq_abs]; exact hbounds x hx.1.le hx.2
    have hlen : |((m + 1 : ℕ) : ℝ) / (q₀ : ℝ) - (m : ℝ) / (q₀ : ℝ)| = 1 / (q₀ : ℝ) := by
      rw [abs_of_nonneg (sub_nonneg.mpr hle)]; push_cast; field_simp [hqR.ne']; ring
    rw [hlen] at hnorm
    calc (q₀ : ℝ) * ‖∫ x in ((m : ℝ) / (q₀ : ℝ))..(((m + 1 : ℕ) : ℝ) / (q₀ : ℝ)), symLogKernel x‖
        ≤ (q₀ : ℝ) * (2 * (1 / (q₀ : ℝ))) := mul_le_mul_of_nonneg_left hnorm hqR.le
      _ = 2 := by field_simp [hqR.ne']
  exact (abs_sub _ _).trans (by linarith)

private lemma sum_inv_sq_Ico_le_two (m : ℕ) :
    ∑ j ∈ Finset.Ico 1 m, 1 / (j : ℝ) ^ 2 ≤ 2 := by
  rcases le_or_gt m 1 with hm1 | hm1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have hsplit1 : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit1, Finset.sum_insert (by simp)]
    let φ : ℕ → ℝ := fun k ↦ -(1 / ((k - 1 : ℕ) : ℝ))
    have hterm : ∀ j ∈ Finset.Ico 2 m, 1 / (j : ℝ) ^ 2 ≤ φ (j + 1) - φ j := fun j hj ↦ by
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      have h1 : 0 < (j : ℝ) - 1 := by linarith
      have h2 : 0 < (j : ℝ) := by linarith
      have hφ : φ (j + 1) - φ j = 1 / (((j : ℝ) - 1) * (j : ℝ)) := by
        dsimp only [φ]; rw [Nat.add_sub_cancel, Nat.cast_sub (by omega), Nat.cast_one]
        field_simp [h1.ne', h2.ne']; ring
      rw [hφ]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_Ico_sub φ (by omega)] at hsum_le
    have hφ2 : φ 2 = -1 := by dsimp only [φ]; norm_num
    have hφm : -φ m = 1 / ((m - 1 : ℕ) : ℝ) := by dsimp only [φ]; ring
    have hnonneg : (0 : ℝ) ≤ 1 / ((m - 1 : ℕ) : ℝ) := by positivity
    have h1_val : 1 / ((1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
    rw [h1_val]; linarith

private lemma sum_inv_Ico_le_one_add_log {m q₀ : ℕ} (hm : m ≤ q₀) (hq₀ : 1 ≤ q₀) :
    ∑ j ∈ Finset.Ico 1 m, 1 / (j : ℝ) ≤ 1 + Real.log (q₀ : ℝ) := by
  have hlog_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀)
  rcases le_or_gt m 1 with hm1 | hm1
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty]; linarith
  · have hsplit : Finset.Ico 1 m = insert 1 (Finset.Ico 2 m) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    let ψ : ℕ → ℝ := fun k ↦ Real.log ((k - 1 : ℕ) : ℝ)
    have hterm : ∀ j ∈ Finset.Ico 2 m, 1 / (j : ℝ) ≤ ψ (j + 1) - ψ j := fun j hj ↦ by
      have hj2 : 2 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hjR : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj2
      dsimp only [ψ]
      rw [Nat.add_sub_cancel, ← neg_sub, ← Real.log_div hjm1_pos.ne' hj_pos.ne',
        Nat.cast_sub (by omega), Nat.cast_one]
      have hdiv : ((j : ℝ) - 1) / (j : ℝ) = 1 - 1 / (j : ℝ) := by field_simp [hj_pos.ne']
      rw [hdiv]
      have hpos1 : 0 < 1 - 1 / (j : ℝ) := by
        have hle := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hjR
        linarith
      linarith [Real.log_le_sub_one_of_pos hpos1]
    have hsum_le := Finset.sum_le_sum hterm
    rw [Finset.sum_Ico_sub ψ (by omega)] at hsum_le
    have hψ2 : ψ 2 = 0 := by dsimp only [ψ]; norm_num
    have hψm : ψ m ≤ Real.log (q₀ : ℝ) := by
      dsimp only [ψ]
      exact Real.log_le_log (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast (show m - 1 ≤ q₀ by omega))
    have h1_val : 1 / ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1_val]; linarith

private lemma sum_Ico_sym_pairing (q₀ : ℕ) (hq₀ : 2 ≤ q₀) (F : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico 1 (q₀ - 1), F j =
      (∑ j ∈ Finset.Ico 1 (q₀ / 2), (F j + F (q₀ - 1 - j))) +
        (if q₀ % 2 = 1 then F (q₀ / 2) else 0) := by
  let S₁ : Finset ℕ := Finset.Ico 1 (q₀ / 2)
  let S₂ : Finset ℕ := Finset.Ico ((q₀ + 1) / 2) (q₀ - 1)
  have hS₂_eq : ∑ k ∈ S₂, F k = ∑ j ∈ S₁, F (q₀ - 1 - j) := by
    refine Finset.sum_bij (fun k _ ↦ q₀ - 1 - k) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hk; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · obtain ⟨_, h1⟩ := Finset.mem_Ico.mp hk₁; obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hk₂; omega
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      exact ⟨q₀ - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · obtain ⟨_, h2⟩ := Finset.mem_Ico.mp hk; congr 1; omega
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
    have hx1 := (Finset.mem_Ico.mp hx₁).2
    have hx2 := (Finset.mem_Ico.mp hx₂).1
    omega
  rcases Nat.mod_two_eq_zero_or_one q₀ with hev | hodd
  · rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
    have hunion : Finset.Ico 1 (q₀ - 1) = S₁ ∪ S₂ := by
      ext j; simp only [S₁, S₂, Finset.mem_Ico, Finset.mem_union]; omega
    rw [hunion, Finset.sum_union hdisj, hS₂_eq, Finset.sum_add_distrib]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hodd h]
    have hnot : q₀ / 2 ∉ S₁ ∪ S₂ := by
      simp only [S₁, S₂, Finset.mem_union, Finset.mem_Ico]; omega
    have hunion : Finset.Ico 1 (q₀ - 1) = insert (q₀ / 2) (S₁ ∪ S₂) := by
      ext j; simp only [S₁, S₂, Finset.mem_Ico, Finset.mem_insert, Finset.mem_union]; omega
    rw [hunion, Finset.sum_insert hnot, Finset.sum_union hdisj, hS₂_eq, Finset.sum_add_distrib]
    ring

private lemma distInt_sub_le_add (x y : ℝ) :
    Real.distInt (x - y) ≤ Real.distInt x + Real.distInt y := by
  obtain ⟨m₁, hm₁⟩ := Real.exists_int_distInt_eq x
  obtain ⟨m₂, hm₂⟩ := Real.exists_int_distInt_eq y
  calc Real.distInt (x - y)
      ≤ |(x - y) - ((m₁ - m₂ : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ _
    _ = |(x - (m₁ : ℝ)) - (y - (m₂ : ℝ))| := by push_cast; ring_nf
    _ ≤ |x - (m₁ : ℝ)| + |y - (m₂ : ℝ)| := abs_sub _ _
    _ = Real.distInt x + Real.distInt y := by rw [hm₁, hm₂]

private lemma exists_convDen_perm_shifted (α : ℝ) (hα : Irrational α) (k : ℕ) (a : ℤ) :
    ∃ g : ℕ → ℕ,
      (∀ i < convDen α k, g i ∈ Finset.Icc 1 (convDen α k)) ∧
      Set.BijOn g (Finset.range (convDen α k)) (Finset.Icc 1 (convDen α k)) ∧
      ∀ i < convDen α k, ∃ c : ℤ,
        (a : ℝ) + (g i : ℝ) * (convNum α k : ℝ) = (c : ℝ) * (convDen α k : ℝ) + (i : ℝ) := by
  classical
  let m := convDen α k; let p := convNum α k
  have hmZ : (0 : ℤ) < (m : ℤ) := by exact_mod_cast one_le_convDen hα k
  let res : ℕ → ℕ := fun n ↦ ((a + (n : ℤ) * p) % (m : ℤ)).toNat
  have hres_cast : ∀ n, (res n : ℤ) = (a + (n : ℤ) * p) % (m : ℤ) := fun n ↦
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ.ne')
  have hres_lt : ∀ n, res n < m := fun n ↦ by
    have hlt := Int.emod_lt_of_pos (a + (n : ℤ) * p) hmZ
    rw [← hres_cast n] at hlt; exact_mod_cast hlt
  have hinj : Set.InjOn res (Finset.Icc 1 m) := fun n₁ hn₁ n₂ hn₂ heq ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hmod : (a + (n₁ : ℤ) * p) % (m : ℤ) = (a + (n₂ : ℤ) * p) % (m : ℤ) := by
      rw [← hres_cast n₁, ← hres_cast n₂, heq]
    have hdvd_p : (m : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) * p := by
      rw [show ((n₁ : ℤ) - (n₂ : ℤ)) * p = (a + (n₁ : ℤ) * p) - (a + (n₂ : ℤ) * p) by ring,
        Int.dvd_iff_emod_eq_zero, Int.sub_emod, hmod, sub_self, Int.zero_emod]
    obtain ⟨d, hd⟩ :=
      (isCoprime_convNum_convDen_of_le_cfLength α k).symm.dvd_of_dvd_mul_right hdvd_p
    have hd0 : d = 0 := by nlinarith
    rw [hd0, mul_zero] at hd; omega
  have himg : (Finset.Icc 1 m).image res = Finset.range m := by
    refine Finset.eq_of_subset_of_card_le (fun r hr ↦ ?_) ?_
    · obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hr; exact Finset.mem_range.mpr (hres_lt n)
    · rw [Finset.card_image_of_injOn hinj, Nat.card_Icc, Finset.card_range, Nat.add_sub_cancel]
  have hsurj : ∀ i < m, ∃ n ∈ Finset.Icc 1 m, res n = i := fun i hi ↦
    Finset.mem_image.mp (himg.symm ▸ Finset.mem_range.mpr hi)
  let g : ℕ → ℕ := fun i ↦ if hi : i < m then (hsurj i hi).choose else 0
  have hg_mem : ∀ i < m, g i ∈ Finset.Icc 1 m := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.1
  have hg_res : ∀ i < m, res (g i) = i := fun i hi ↦ by
    simp only [g, hi, ↓reduceDIte]; exact (hsurj i hi).choose_spec.2
  refine ⟨g, hg_mem, ⟨fun i hi ↦ Finset.mem_coe.mpr (hg_mem i (Finset.mem_range.mp hi)),
    fun i₁ hi₁ i₂ hi₂ heq ↦ ?_, fun n hn ↦ ?_⟩, fun i hi ↦ ?_⟩
  · rw [Finset.mem_coe, Finset.mem_range] at hi₁ hi₂
    rw [← hg_res i₁ hi₁, ← hg_res i₂ hi₂, heq]
  · rw [Finset.mem_coe] at hn
    exact ⟨res n, Finset.mem_coe.mpr (Finset.mem_range.mpr (hres_lt n)),
      hinj (hg_mem (res n) (hres_lt n)) hn (hg_res (res n) (hres_lt n))⟩
  · refine ⟨(a + (g i : ℤ) * p) / (m : ℤ), ?_⟩
    have hdiv := (Int.mul_ediv_add_emod (a + (g i : ℤ) * p) (m : ℤ)).symm
    rw [← hres_cast (g i), hg_res i hi, mul_comm (m : ℤ)] at hdiv; exact_mod_cast hdiv

private lemma sum_boundary_distInt_log_le {α : ℝ} (hα : Irrational α) (q : ℚ) {K₀ b_top N' N : ℕ}
    (hK₀ : 1 ≤ K₀) (hb_le : b_top ≤ cfPartQuotNat α K₀)
    (hb_k1 : K₀ = 1 → b_top < cfPartQuotNat α 1)
    (hN_bound : N' + b_top * convDen α (K₀ - 1) ≤ N)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range b_top)
    {n_star : ℕ} (hn_star : n_star ∈ Finset.Icc 1 (convDen α (K₀ - 1)))
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    ∑ b ∈ B, (-Real.log ((convDen α (K₀ - 1) : ℝ) *
        Real.distInt (((n_star + b * convDen α (K₀ - 1) + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2) ≤
      (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) +
        (-Real.log r₀ + 2) := by
  classical
  let q₀ : ℕ := convDen α (K₀ - 1)
  let q₁ : ℕ := convDen α K₀
  let a₀ : ℕ := cfPartQuotNat α K₀
  have hq₀1 : 1 ≤ q₀ := one_le_convDen hα (K₀ - 1)
  have hq₀R : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀1
  have hq₁_pos : (0 : ℝ) < (q₁ : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα K₀)
  have ha₀1 : 1 ≤ a₀ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK₀; exact one_le_cfPartQuotNat_succ hα k
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
  obtain ⟨hn1, hnq₀⟩ := Finset.mem_Icc.mp hn_star
  let D : ℕ → ℝ := fun b ↦ Real.distInt (((n_star + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))
  let S_close : Finset ℕ := B.filter fun b ↦ D b ≤ 1 / (4 * (q₁ : ℝ))
  have hcard_close : S_close.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
    by_contra hne
    obtain ⟨hb₁B, hD₁⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨hb₂B, hD₂⟩ := Finset.mem_filter.mp hb₂
    have hb₁_lt : b₁ < b_top := Finset.mem_range.mp (hB_sub hb₁B)
    have hb₂_lt : b₂ < b_top := Finset.mem_range.mp (hB_sub hb₂B)
    let d : ℕ := if b₂ < b₁ then b₁ - b₂ else b₂ - b₁
    have hd_pos : 1 ≤ d := by dsimp only [d]; split_ifs <;> omega
    have hd_lt : d * q₀ < q₁ := by
      have hd_b : d < b_top := by dsimp only [d]; split_ifs <;> omega
      rcases eq_or_lt_of_le hK₀ with rfl | hK₀2
      · have hq0_eq : q₀ = 1 := convDen_zero α
        have hq1_eq : q₁ = a₀ := by dsimp only [q₁, a₀]; simp [convDen_one]
        have hk1 := hb_k1 rfl; rw [hq0_eq, hq1_eq, mul_one]; omega
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hK₀2
        have hrec : q₁ = a₀ * q₀ + convDen α k := by
          dsimp only [q₁, q₀, a₀]
          rw [hk, show 2 + k - 1 = k + 1 by omega, show 2 + k = k + 2 by omega, convDen_add_two]
        have hqk1 : 1 ≤ convDen α k := one_le_convDen hα k
        have hmul_le : d * q₀ ≤ a₀ * q₀ := Nat.mul_le_mul_right q₀ (hd_b.le.trans hb_le)
        omega
    have hbest := cfApproxDist_le_distInt_of_lt hα (K₀ - 1) (Nat.mul_pos hd_pos hq₀1)
      (by rwa [Nat.sub_add_cancel hK₀])
    have hgt := one_div_convDen_add_lt_cfApproxDist hα (K₀ - 1)
    rw [Nat.sub_add_cancel hK₀] at hgt
    have hq0_le_q1 : (q₀ : ℝ) ≤ (q₁ : ℝ) := by
      have h := convDen_le_succ hα (K₀ - 1); rw [Nat.sub_add_cancel hK₀] at h; exact_mod_cast h
    have hlo : 1 / (2 * (q₁ : ℝ)) < Real.distInt (((d * q₀ : ℕ) : ℝ) * α) :=
      ((one_div_le_one_div_of_le (by positivity) (by linarith)).trans_lt hgt).trans_le hbest
    have htri : Real.distInt (((d * q₀ : ℕ) : ℝ) * α) ≤ D b₁ + D b₂ := by
      by_cases hlt : b₂ < b₁
      · have hd_eq : d = b₁ - b₂ := ite_eq_left_iff.mpr fun h ↦ absurd hlt h
        have hdiff : ((d * q₀ : ℕ) : ℝ) * α =
            (((n_star + b₁ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) -
              (((n_star + b₂ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) := by
          rw [hd_eq]; push_cast [Nat.cast_sub hlt.le]; ring
        rw [hdiff]; exact distInt_sub_le_add _ _
      · have hlt' : b₁ < b₂ := by omega
        have hd_eq : d = b₂ - b₁ := ite_eq_right_iff.mpr fun h ↦ absurd h hlt
        have hdiff : ((d * q₀ : ℕ) : ℝ) * α =
            (((n_star + b₂ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) -
              (((n_star + b₁ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) := by
          rw [hd_eq]; push_cast [Nat.cast_sub hlt'.le]; ring
        rw [hdiff]; linarith [distInt_sub_le_add
          (((n_star + b₂ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))
          (((n_star + b₁ * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))]
    have hsum12 : 1 / (4 * (q₁ : ℝ)) + 1 / (4 * (q₁ : ℝ)) = 1 / (2 * (q₁ : ℝ)) := by ring
    linarith
  let term : ℕ → ℝ := fun b ↦ -Real.log ((q₀ : ℝ) * D b) + 2
  rw [← Finset.sum_filter_add_sum_filter_not B (fun b ↦ D b ≤ 1 / (4 * (q₁ : ℝ))) term]
  have hlogr₀_nn : 0 ≤ -Real.log r₀ + 2 := by
    have hlog_np := Real.log_nonpos hr₀_pos.le hr₀_le1; linarith
  have hclose_sum : ∑ b ∈ S_close, term b ≤ -Real.log r₀ + 2 := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_close with ⟨b₀, hsub⟩
    by_cases hne : S_close.Nonempty
    · obtain ⟨b, hb⟩ := hne
      have hb_eq : b = b₀ := Finset.mem_singleton.mp (hsub hb)
      have hS_eq : S_close = {b₀} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hb_eq ▸ hb))
      rw [hS_eq, Finset.sum_singleton]
      have hb₀_lt : b₀ < b_top :=
        Finset.mem_range.mp (hB_sub (Finset.mem_filter.mp (hb_eq ▸ hb)).1)
      have hm_le : n_star + b₀ * q₀ + N' ≤ N := by
        have h1 : (b₀ + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb₀_lt
        rw [Nat.succ_mul] at h1
        change n_star ≤ q₀ at hnq₀
        change N' + b_top * q₀ ≤ N at hN_bound
        omega
      have hD_ge : r₀ ≤ D b₀ := horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
      have hlog := Real.log_le_log hr₀_pos (by nlinarith : r₀ ≤ (q₀ : ℝ) * D b₀)
      dsimp only [term]; linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; exact hlogr₀_nn
  have hfar_sum : ∑ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), term b ≤
      (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) := by
    have hq1_le : (q₁ : ℝ) ≤ 2 * (a₀ : ℝ) * (q₀ : ℝ) := by
      have hrec : q₁ ≤ (a₀ + 1) * q₀ := by
        have h := convDen_succ_le_mul_of_le hα (k := K₀ - 1) (A := a₀)
          (by rw [Nat.sub_add_cancel hK₀])
        rwa [Nat.sub_add_cancel hK₀] at h
      have hrecR : (q₁ : ℝ) ≤ ((a₀ : ℝ) + 1) * (q₀ : ℝ) := by exact_mod_cast hrec
      nlinarith
    have hterm_le : ∀ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))),
        term b ≤ Real.log (8 * (a₀ : ℝ)) + 2 := fun b hb ↦ by
      have hD_gt : 1 / (4 * (q₁ : ℝ)) < D b := not_le.mp (Finset.mem_filter.mp hb).2
      have hqD_ge : 1 / (8 * (a₀ : ℝ)) ≤ (q₀ : ℝ) * D b := by
        calc 1 / (8 * (a₀ : ℝ))
            = (q₀ : ℝ) * (1 / (4 * (2 * (a₀ : ℝ) * (q₀ : ℝ)))) := by
              field_simp [(zero_lt_one.trans_le hq₀R).ne', (zero_lt_one.trans_le ha₀R).ne']; ring
          _ ≤ (q₀ : ℝ) * (1 / (4 * (q₁ : ℝ))) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) (by linarith))
                (by positivity)
          _ ≤ (q₀ : ℝ) * D b := mul_le_mul_of_nonneg_left hD_gt.le (by positivity)
      have hlog := Real.log_le_log (by positivity) hqD_ge
      rw [one_div, Real.log_inv] at hlog; dsimp only [term]; linarith
    have hcard_le : ((B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card : ℝ) ≤ (a₀ : ℝ) := by
      have h1 : (B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card ≤ b_top :=
        (Finset.card_le_card ((Finset.filter_subset _ B).trans hB_sub)).trans_eq
          (Finset.card_range b_top)
      exact_mod_cast h1.trans hb_le
    have hlog8_nn : 0 ≤ Real.log (8 * (a₀ : ℝ)) + 2 := by
      have hlog_nn := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 8 * (a₀ : ℝ)); linarith
    calc ∑ b ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), term b
        ≤ ∑ _ ∈ B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ))), (Real.log (8 * (a₀ : ℝ)) + 2) :=
          Finset.sum_le_sum hterm_le
      _ = ((B.filter (fun b ↦ ¬ D b ≤ 1 / (4 * (q₁ : ℝ)))).card : ℝ) *
            (Real.log (8 * (a₀ : ℝ)) + 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) := mul_le_mul_of_nonneg_right hcard_le hlog8_nn
  linarith

private lemma abs_sum_nonwrapping_blocks_le {α : ℝ} (hα : Irrational α) (q : ℚ)
    {K₀ b_top N' N : ℕ} (hK₀ : 1 ≤ K₀) (hq₀2 : 2 ≤ convDen α (K₀ - 1))
    (hb_le : b_top ≤ cfPartQuotNat α K₀)
    (hb_k1 : K₀ = 1 → b_top < cfPartQuotNat α 1)
    (hN_bound : N' + b_top * convDen α (K₀ - 1) ≤ N)
    {B : Finset ℕ} (hB_sub : B ⊆ Finset.range b_top) (a_shift : ℤ)
    {θ : ℕ → ℕ → ℝ}
    (hθ_mem : ∀ b ∈ B, ∀ n ∈ Finset.Icc 1 (convDen α (K₀ - 1)), 0 < θ b n ∧ θ b n < 1)
    (hθ_diff : ∀ b ∈ B, ∀ n₁ ∈ Finset.Icc 1 (convDen α (K₀ - 1)),
      ∀ n₂ ∈ Finset.Icc 1 (convDen α (K₀ - 1)),
      |θ b n₁ - θ b n₂| ≤ 1 / (cfPartQuotNat α K₀ : ℝ))
    (hθ_arg : ∀ b ∈ B, ∀ n ∈ Finset.Icc 1 (convDen α (K₀ - 1)),
      (convDen α (K₀ - 1) : ℝ) * (((n + b * convDen α (K₀ - 1) + N' : ℕ) : ℝ) * α - (q : ℝ)) =
        (a_shift : ℝ) + (n : ℝ) * (convNum α (K₀ - 1) : ℝ) +
          ((b : ℤ) * convNum α (K₀ - 1) : ℤ) * (convDen α (K₀ - 1) : ℝ) + θ b n)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_le1 : r₀ ≤ 1)
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    |∑ b ∈ B, periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
        (((N' + b * convDen α (K₀ - 1) : ℕ) : ℝ) * α) (convDen α (K₀ - 1))| ≤
      Real.log (convDen α (K₀ - 1) : ℝ) + 7 * (cfPartQuotNat α K₀ : ℝ) +
        2 * (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) +
        2 * (-Real.log r₀ + 2) := by
  let q₀ : ℕ := convDen α (K₀ - 1)
  let a₀ : ℕ := cfPartQuotNat α K₀
  have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have hq₀R2 : (2 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq₀2
  have ha₀1 : 1 ≤ a₀ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK₀; exact one_le_cfPartQuotNat_succ hα k
  have ha₀R : (0 : ℝ) < (a₀ : ℝ) := by positivity
  obtain ⟨g, hg_mem, hg_bij, hg_div⟩ := exists_convDen_perm_shifted α hα (K₀ - 1) a_shift
  have hcell_sum : (∑ j ∈ Finset.range q₀, symCellIntegral q₀ j) =
      (q₀ : ℝ) * ∫ x in Set.Ico (0 : ℝ) 1, symLogKernel (x - (q : ℝ)) := by
    rw [setIntegral_symLogKernel_sub_Ico, ← setIntegral_symLogKernel_sub_Ico 0]
    simp only [sub_zero, setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
    have hadj : (∑ j ∈ Finset.range q₀,
          ∫ x in ((j : ℝ) / (q₀ : ℝ))..(((j + 1 : ℕ) : ℝ) / (q₀ : ℝ)), symLogKernel x) =
        ∫ x in (0 : ℝ)..1, symLogKernel x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (f := symLogKernel)
        (a := fun k : ℕ ↦ (k : ℝ) / (q₀ : ℝ)) (n := q₀) fun _ _ ↦
          intervalIntegrable_symLogKernel _ _
      simpa [div_self hq₀R.ne'] using h
    simp only [symCellIntegral, ← Finset.mul_sum, hadj]
  have hblock_le : ∀ b ∈ B,
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b * q₀ : ℕ) : ℝ) * α) q₀| ≤
        ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) +
        (-Real.log ((q₀ : ℝ) *
          Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2) +
        (-Real.log ((q₀ : ℝ) *
          Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2) := fun b hb ↦ by
    have hsum_y : (∑ n ∈ Finset.Icc 1 q₀,
          symLogKernel ((n : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ))) =
        ∑ j ∈ Finset.range q₀, symLogKernel (((j : ℝ) + θ b (g j)) / (q₀ : ℝ)) := by
      rw [← Finset.sum_bij (fun j _ ↦ g j) (fun j hj ↦ hg_bij.mapsTo hj)
        (fun j₁ hj₁ j₂ hj₂ h ↦ hg_bij.injOn hj₁ hj₂ h)
        (fun n hn ↦ let ⟨j, hj, hgj⟩ := hg_bij.surjOn hn; ⟨j, Finset.mem_coe.mpr hj, hgj⟩)
        (fun _ _ ↦ rfl)]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < q₀ := Finset.mem_range.mp hj
      obtain ⟨c, hc⟩ := hg_div j hj_lt
      have harg_b := hθ_arg b hb (g j) (hg_mem j hj_lt)
      have heq_arg : (g j : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) =
          ((j : ℝ) + θ b (g j)) / (q₀ : ℝ) +
            ((c + (b : ℤ) * convNum α (K₀ - 1) : ℤ) : ℝ) * 1 := by
        have hstep : (q₀ : ℝ) * ((g j : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ)) =
            ((j : ℝ) + θ b (g j)) + ((c + (b : ℤ) * convNum α (K₀ - 1) : ℤ) : ℝ) * (q₀ : ℝ) := by
          have h1 : ((g j + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ) =
              (g j : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
          rw [← h1, harg_b]
          have hc' : (a_shift : ℝ) + (g j : ℝ) * (convNum α (K₀ - 1) : ℝ) =
              (c : ℝ) * (q₀ : ℝ) + (j : ℝ) := hc
          push_cast; linarith
        field_simp [hq₀R.ne']; linarith
      rw [heq_arg, symLogKernel_periodic.int_mul]
    rw [periodicBirkhoffSum_def, hsum_y, ← hcell_sum, ← Finset.sum_sub_distrib]
    let F : ℕ → ℝ := fun j ↦
      symLogKernel (((j : ℝ) + θ b (g j)) / (q₀ : ℝ)) - symCellIntegral q₀ j
    have hsplit_range : Finset.range q₀ = insert 0 (insert (q₀ - 1) (Finset.Ico 1 (q₀ - 1))) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0_not : (0 : ℕ) ∉ insert (q₀ - 1) (Finset.Ico 1 (q₀ - 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    change |∑ j ∈ Finset.range q₀, F j| ≤ _
    rw [hsplit_range, Finset.sum_insert h0_not, Finset.sum_insert (by simp)]
    have hint_le : |∑ j ∈ Finset.Ico 1 (q₀ - 1), F j| ≤
        (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6 := by
      rw [sum_Ico_sym_pairing q₀ hq₀2 F]
      have hmid_le : |(if q₀ % 2 = 1 then F (q₀ / 2) else 0)| ≤ 4 := by
        split_ifs with hodd
        · exact odd_mid_cell_symLog_sub_le (by omega) hodd
            (hθ_mem b hb (g (q₀ / 2)) (hg_mem (q₀ / 2) (by omega)))
        · simp
      have hpair_le : ∀ j ∈ Finset.Ico 1 (q₀ / 2),
          |F j + F (q₀ - 1 - j)| ≤
            (1 / (a₀ : ℝ)) * (1 / (j : ℝ)) + 1 / (j : ℝ) ^ 2 := fun j hj ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hj
        have hp := paired_cell_symLog_sub_le hq₀2 hj
          (hθ_mem b hb (g j) (hg_mem j (by omega)))
          (hθ_mem b hb (g (q₀ - 1 - j)) (hg_mem (q₀ - 1 - j) (by omega)))
        have hdiff := hθ_diff b hb (g j) (hg_mem j (by omega))
          (g (q₀ - 1 - j)) (hg_mem (q₀ - 1 - j) (by omega))
        have hdiv : |θ b (g j) - θ b (g (q₀ - 1 - j))| / (j : ℝ) ≤
            (1 / (a₀ : ℝ)) * (1 / (j : ℝ)) := by
          rw [mul_one_div]; exact div_le_div_of_nonneg_right hdiff (Nat.cast_nonneg j)
        exact hp.trans (by linarith)
      have hsum_pair : |∑ j ∈ Finset.Ico 1 (q₀ / 2), (F j + F (q₀ - 1 - j))| ≤
          (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2 := by
        calc |∑ j ∈ Finset.Ico 1 (q₀ / 2), (F j + F (q₀ - 1 - j))|
            ≤ ∑ j ∈ Finset.Ico 1 (q₀ / 2), |F j + F (q₀ - 1 - j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.Ico 1 (q₀ / 2),
                ((1 / (a₀ : ℝ)) * (1 / (j : ℝ)) + 1 / (j : ℝ) ^ 2) :=
              Finset.sum_le_sum hpair_le
          _ = (1 / (a₀ : ℝ)) * (∑ j ∈ Finset.Ico 1 (q₀ / 2), 1 / (j : ℝ)) +
                ∑ j ∈ Finset.Ico 1 (q₀ / 2), 1 / (j : ℝ) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          _ ≤ (1 / (a₀ : ℝ)) * (1 + Real.log (q₀ : ℝ)) + 2 :=
              add_le_add (mul_le_mul_of_nonneg_left
                (sum_inv_Ico_le_one_add_log (Nat.div_le_self q₀ 2) (by omega)) (by positivity))
                (sum_inv_sq_Ico_le_two (q₀ / 2))
          _ = (1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 2 := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have hI0_eq : symCellIntegral q₀ 0 = -Real.log (q₀ : ℝ) - 1 := by
      rw [symCellIntegral_lower hq₀2 (by omega), Nat.cast_zero, zero_div, zero_add, Nat.cast_one,
        integral_log]
      simp only [zero_mul, sub_zero, add_zero, one_div, Real.log_inv]
      field_simp [hq₀R.ne']; ring
    have hF0_le : |F 0| ≤
        -Real.log ((q₀ : ℝ) *
          Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2 := by
      obtain ⟨hθ0, hθ1⟩ := hθ_mem b hb (g 0) (hg_mem 0 (by omega))
      obtain ⟨c, hc⟩ := hg_div 0 (by omega)
      have harg_b := hθ_arg b hb (g 0) (hg_mem 0 (by omega))
      have hθ_half : θ b (g 0) / (q₀ : ℝ) ≤ 1 / 2 := (div_le_iff₀ hq₀R).mpr (by linarith)
      have hdist_eq : Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) =
          θ b (g 0) / (q₀ : ℝ) := by
        have hstep : ((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ) =
            θ b (g 0) / (q₀ : ℝ) + ((c + (b : ℤ) * convNum α (K₀ - 1) : ℤ) : ℝ) := by
          have hc' : (a_shift : ℝ) + (g 0 : ℝ) * (convNum α (K₀ - 1) : ℝ) =
              (c : ℝ) * (q₀ : ℝ) + 0 := by simpa using hc
          field_simp [hq₀R.ne']; push_cast at harg_b ⊢; linarith
        rw [hstep, Real.distInt_add_intCast, distInt_on_first_half (by positivity) hθ_half]
      have hF0_eq : F 0 = Real.log (θ b (g 0)) + 1 := by
        dsimp only [F]; rw [Nat.cast_zero, zero_add, hI0_eq, symLogKernel_eq,
          distInt_on_first_half (by positivity) hθ_half, Real.log_div hθ0.ne' hq₀R.ne']
        ring
      have hqD_eq : (q₀ : ℝ) * Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) =
          θ b (g 0) := by rw [hdist_eq]; field_simp [hq₀R.ne']
      rw [hF0_eq, hqD_eq]
      have htri := abs_add_le (Real.log (θ b (g 0))) 1
      rw [abs_one, abs_of_nonpos (Real.log_nonpos hθ0.le hθ1.le)] at htri; linarith
    have hFq_le : |F (q₀ - 1)| ≤
        -Real.log ((q₀ : ℝ) *
          Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2 := by
      obtain ⟨hθ0, hθ1⟩ := hθ_mem b hb (g (q₀ - 1)) (hg_mem (q₀ - 1) (by omega))
      obtain ⟨c, hc⟩ := hg_div (q₀ - 1) (by omega)
      have harg_b := hθ_arg b hb (g (q₀ - 1)) (hg_mem (q₀ - 1) (by omega))
      have h1m_pos : 0 < 1 - θ b (g (q₀ - 1)) := by linarith
      have hy_lo : 1 / 2 ≤ (((q₀ - 1 : ℕ) : ℝ) + θ b (g (q₀ - 1))) / (q₀ : ℝ) := by
        rw [le_div_iff₀ hq₀R]
        have hq2 : (q₀ : ℝ) ≤ 2 * ((q₀ - 1 : ℕ) : ℝ) := by
          exact_mod_cast (show q₀ ≤ 2 * (q₀ - 1) by omega)
        linarith
      have hq_sub1 : ((q₀ - 1 : ℕ) : ℝ) + 1 = (q₀ : ℝ) := by
        exact_mod_cast (Nat.sub_add_cancel (by omega))
      have hy_hi : (((q₀ - 1 : ℕ) : ℝ) + θ b (g (q₀ - 1))) / (q₀ : ℝ) ≤ 1 :=
        (div_le_one hq₀R).mpr (by linarith)
      have hsub1 : 1 - (((q₀ - 1 : ℕ) : ℝ) + θ b (g (q₀ - 1))) / (q₀ : ℝ) =
          (1 - θ b (g (q₀ - 1))) / (q₀ : ℝ) := by field_simp [hq₀R.ne']; linarith
      have hdist_eq : Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) =
          (1 - θ b (g (q₀ - 1))) / (q₀ : ℝ) := by
        have hstep : ((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ) =
            (((q₀ - 1 : ℕ) : ℝ) + θ b (g (q₀ - 1))) / (q₀ : ℝ) +
              ((c + (b : ℤ) * convNum α (K₀ - 1) : ℤ) : ℝ) := by
          have hc' : (a_shift : ℝ) + (g (q₀ - 1) : ℝ) * (convNum α (K₀ - 1) : ℝ) =
              (c : ℝ) * (q₀ : ℝ) + ((q₀ - 1 : ℕ) : ℝ) := hc
          field_simp [hq₀R.ne']; push_cast at harg_b ⊢; linarith
        rw [hstep, Real.distInt_add_intCast, distInt_on_second_half hy_lo hy_hi, hsub1]
      have hIq_eq : symCellIntegral q₀ (q₀ - 1) = -Real.log (q₀ : ℝ) - 1 := by
        have hup := symCellIntegral_upper hq₀2 (j := 0) (by omega)
        simp only [Nat.sub_zero] at hup
        rw [hup, Nat.cast_zero, zero_div, zero_add, Nat.cast_one, integral_log]
        simp only [zero_mul, sub_zero, add_zero, one_div, Real.log_inv]
        field_simp [hq₀R.ne']; ring
      have hFq_eq : F (q₀ - 1) = Real.log (1 - θ b (g (q₀ - 1))) + 1 := by
        dsimp only [F]; rw [hIq_eq, symLogKernel_eq, distInt_on_second_half hy_lo hy_hi, hsub1,
          Real.log_div h1m_pos.ne' hq₀R.ne']
        ring
      have hqD_eq : (q₀ : ℝ) *
          Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) =
          1 - θ b (g (q₀ - 1)) := by rw [hdist_eq]; field_simp [hq₀R.ne']
      rw [hFq_eq, hqD_eq]
      have htri := abs_add_le (Real.log (1 - θ b (g (q₀ - 1)))) 1
      rw [abs_one, abs_of_nonpos (Real.log_nonpos h1m_pos.le (by linarith))] at htri; linarith
    have htri1 := abs_add_le (F 0) (F (q₀ - 1) + ∑ j ∈ Finset.Ico 1 (q₀ - 1), F j)
    have htri2 := abs_add_le (F (q₀ - 1)) (∑ j ∈ Finset.Ico 1 (q₀ - 1), F j)
    linarith
  have hB_card : (B.card : ℝ) ≤ (a₀ : ℝ) := by
    have h1 : B.card ≤ b_top := (Finset.card_le_card hB_sub).trans_eq (Finset.card_range b_top)
    exact_mod_cast h1.trans hb_le
  have hconst_sum : (B.card : ℝ) * ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) ≤
      Real.log (q₀ : ℝ) + 7 * (a₀ : ℝ) := by
    have hlog_nn : 0 ≤ Real.log (q₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q₀))
    have h1_le_a : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
    have h1 : (B.card : ℝ) * ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) ≤
        (a₀ : ℝ) * ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) :=
      mul_le_mul_of_nonneg_right hB_card (by positivity)
    have h2 : (a₀ : ℝ) * ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) =
        1 + Real.log (q₀ : ℝ) + 6 * (a₀ : ℝ) := by field_simp [ha₀R.ne']
    linarith
  have hb0 := sum_boundary_distInt_log_le hα q hK₀ hb_le hb_k1 hN_bound hB_sub
    (hg_mem 0 (by omega)) hr₀_pos hr₀_le1 horb_r₀
  have hbq := sum_boundary_distInt_log_le hα q hK₀ hb_le hb_k1 hN_bound hB_sub
    (hg_mem (q₀ - 1) (by omega)) hr₀_pos hr₀_le1 horb_r₀
  have hsum_add : ∑ b ∈ B, (((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) +
        (-Real.log ((q₀ : ℝ) * Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2) +
        (-Real.log ((q₀ : ℝ) *
          Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2)) =
      (B.card : ℝ) * ((1 + Real.log (q₀ : ℝ)) / (a₀ : ℝ) + 6) +
      (∑ b ∈ B, (-Real.log ((q₀ : ℝ) *
        Real.distInt (((g 0 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2)) +
      (∑ b ∈ B, (-Real.log ((q₀ : ℝ) *
        Real.distInt (((g (q₀ - 1) + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hle_sum := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hblock_le)
  rw [hsum_add] at hle_sum
  linarith

private lemma absurd_of_linear_eq_int {α : ℝ} (hα : Irrational α) (q : ℚ)
    {q₀ N' b : ℕ} (hq₀ : 1 ≤ q₀) (hb : 1 ≤ b) (m_sh p₀ k : ℤ)
    (heq : (q₀ : ℝ) * (((N' : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ)) =
      (m_sh : ℝ) + (b : ℝ) * (p₀ : ℝ) * (q₀ : ℝ) + (k : ℝ)) : False := by
  have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpos : 1 ≤ N' + b * q₀ := by have hmul := Nat.mul_pos hb hq₀; omega
  have hdenR : ((N' + b * q₀ : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let r_rat : ℚ := (((m_sh + (b : ℤ) * p₀ * (q₀ : ℤ) + k : ℤ) : ℚ) / (q₀ : ℚ) + q) /
    ((N' + b * q₀ : ℕ) : ℚ)
  refine hα ⟨r_rat, ?_⟩
  dsimp only [r_rat]; push_cast
  have hmul : ((N' : ℝ) + (b : ℝ) * (q₀ : ℝ)) * (q₀ : ℝ) * α =
      (m_sh : ℝ) + (b : ℝ) * (p₀ : ℝ) * (q₀ : ℝ) + (k : ℝ) + (q₀ : ℝ) * (q : ℝ) := by linarith
  have hdenR' : (N' : ℝ) + (b : ℝ) * (q₀ : ℝ) ≠ 0 := by exact_mod_cast hdenR
  field_simp [hq₀R, hdenR']; linarith

private lemma abs_middle_block_symLog_le {α : ℝ} (hα : Irrational α) (q : ℚ)
    {C_q : ℝ} (hCq_pos : 0 < C_q)
    (hdk_single : ∀ {phase : ℝ} {K M : ℕ}, M < convDen α K →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / (4 * (convDen α K : ℝ)) →
      (∀ n ∈ Finset.Icc 1 M, r ≤ Real.distInt ((n : ℝ) * α + phase - (q : ℝ))) →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α phase M| ≤
        C_q * (-Real.log r + 3) * ((∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) + 1))
    {K N K₀ N' b_top : ℕ} (hK₀ : 1 ≤ K₀) (hb_le : b_top ≤ cfPartQuotNat α K₀)
    (hb_k1 : K₀ = 1 → b_top < cfPartQuotNat α 1)
    (hN_bound : N' + b_top * convDen α (K₀ - 1) ≤ N)
    (hq₀_single : 1 ≤ b_top → convDen α (K₀ - 1) < convDen α K ∧
      (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α (convDen α (K₀ - 1)) ℓ : ℝ)) = 1)
    {r₀ : ℝ} (hr₀_pos : 0 < r₀) (hr₀_qK : r₀ ≤ 1 / (4 * (convDen α K : ℝ)))
    (horb_r₀ : ∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) :
    |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α ((N' : ℝ) * α)
        (b_top * convDen α (K₀ - 1))| ≤
      2 * Real.log (convDen α (K₀ - 1) : ℝ) + 14 * (cfPartQuotNat α K₀ : ℝ) +
        4 * (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) +
        4 * (-Real.log r₀ + 2) + 2 * C_q * (-Real.log r₀ + 3) := by
  classical
  let q₀ : ℕ := convDen α (K₀ - 1)
  let a₀ : ℕ := cfPartQuotNat α K₀
  have hq₀1 : 1 ≤ q₀ := one_le_convDen hα (K₀ - 1)
  have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by positivity
  have ha₀1 : 1 ≤ a₀ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hK₀; exact one_le_cfPartQuotNat_succ hα k
  have ha₀R : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀1
  have hqK1 : (1 : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast one_le_convDen hα K
  have hr₀_le1 : r₀ ≤ 1 := hr₀_qK.trans (by
    have hdiv := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4)
      (by linarith : 4 ≤ 4 * (convDen α K : ℝ))
    linarith)
  have hlogr₀_nn : 0 ≤ -Real.log r₀ := neg_nonneg.mpr (Real.log_nonpos hr₀_pos.le hr₀_le1)
  have hlogq₀_nn : 0 ≤ Real.log (q₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hq₀1)
  have hlog8a_nn : 0 ≤ Real.log (8 * (a₀ : ℝ)) := Real.log_nonneg (by linarith)
  rcases Nat.eq_zero_or_pos b_top with rfl | hb_pos
  · rw [zero_mul, periodicBirkhoffSum_zero, abs_zero]; positivity
  have hsplit_blocks : ∀ m : ℕ,
      periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α ((N' : ℝ) * α) (m * q₀) =
        ∑ b ∈ Finset.range m, periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b * q₀ : ℕ) : ℝ) * α) q₀ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, periodicBirkhoffSum_add, ih, Finset.sum_range_succ]
      congr 1; congr 1; push_cast; ring
  rw [hsplit_blocks b_top]
  by_cases hq₀_eq1 : q₀ = 1
  · have hterm_q1 : ∀ b ∈ Finset.range b_top,
        |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
            (((N' + b * q₀ : ℕ) : ℝ) * α) q₀| ≤
          -Real.log ((q₀ : ℝ) *
            Real.distInt (((1 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2 := by
      intro b hb
      have hb_lt : b < b_top := Finset.mem_range.mp hb
      have hm_le : 1 + b * q₀ + N' ≤ N := by
        have h1 : (b + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb_lt
        rw [Nat.succ_mul] at h1
        change N' + b_top * q₀ ≤ N at hN_bound; omega
      have hD_pos : 0 < Real.distInt (((1 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) :=
        hr₀_pos.trans_le (horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩))
      have hD_le1 : Real.distInt (((1 + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) ≤ 1 :=
        (Real.distInt_le_half _).trans (by norm_num)
      have hmean_abs : |symLogMean| ≤ 2 := abs_symLogMean_le_two
      rw [hq₀_eq1, periodicBirkhoffSum_one, setIntegral_symLogKernel_sub_Ico,
        Nat.cast_one, one_mul]
      have harg_eq : α + ((N' + b * 1 : ℕ) : ℝ) * α - (q : ℝ) =
          ((1 + b * 1 + N' : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
      rw [symLogKernel_eq, harg_eq]
      calc |Real.log (Real.distInt (((1 + b * 1 + N' : ℕ) : ℝ) * α - (q : ℝ))) - symLogMean|
          ≤ |Real.log (Real.distInt (((1 + b * 1 + N' : ℕ) : ℝ) * α - (q : ℝ)))| +
              |symLogMean| := abs_sub _ _
        _ ≤ -Real.log (Real.distInt (((1 + b * 1 + N' : ℕ) : ℝ) * α - (q : ℝ))) + 2 := by
            rw [abs_of_nonpos (Real.log_nonpos (by simpa [hq₀_eq1] using hD_pos.le)
              (by simpa [hq₀_eq1] using hD_le1))]
            linarith
    have hbd := sum_boundary_distInt_log_le hα q hK₀ hb_le hb_k1 hN_bound
      (Finset.Subset.refl (Finset.range b_top)) (n_star := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, hq₀1⟩) hr₀_pos hr₀_le1 horb_r₀
    have hsum1 : |∑ b ∈ Finset.range b_top,
        periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b * q₀ : ℕ) : ℝ) * α) q₀| ≤
        (a₀ : ℝ) * (Real.log (8 * (a₀ : ℝ)) + 2) + (-Real.log r₀ + 2) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm_q1).trans hbd)
    nlinarith
  have hq₀2 : 2 ≤ q₀ := by omega
  let Δ : ℝ := cfApproxDist α (K₀ - 1)
  have hΔ_pos : 0 < Δ := cfApproxDist_pos hα (K₀ - 1)
  have hq₀Δ_lt : (q₀ : ℝ) * Δ < 1 / (a₀ : ℝ) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hK₀
    have hΔ_lt : Δ < 1 / (convDen α K₀ : ℝ) := by
      dsimp only [Δ]
      simpa [Nat.sub_add_cancel hK₀] using cfApproxDist_lt_one_div_convDen hα (K₀ - 1)
    have hq1_ge : (a₀ : ℝ) * (q₀ : ℝ) ≤ (convDen α K₀ : ℝ) := by
      dsimp only [a₀, q₀]
      have h1 : cfPartQuotNat α (k + 1) * convDen α k ≤ convDen α (k + 1) := by
        rw [convDen_succ_eq]; exact Nat.le_add_right _ _
      exact_mod_cast (by simpa [hk] using h1)
    calc (q₀ : ℝ) * Δ < (q₀ : ℝ) * (1 / (convDen α K₀ : ℝ)) := mul_lt_mul_of_pos_left hΔ_lt hq₀R
      _ ≤ (q₀ : ℝ) * (1 / ((a₀ : ℝ) * (q₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hq1_ge) hq₀R.le
      _ = 1 / (a₀ : ℝ) := by field_simp [hq₀R.ne', (zero_lt_one.trans_le ha₀R).ne']
  have hα_err : (q₀ : ℝ) * α = (convNum α (K₀ - 1) : ℝ) + (-1 : ℝ) ^ (K₀ - 1) * Δ := by
    have hsign := cfApproxDist_eq_neg_one_pow_mul hα (K₀ - 1)
    have hsq : (-1 : ℝ) ^ (K₀ - 1) * (-1 : ℝ) ^ (K₀ - 1) = 1 := by rw [← mul_pow]; norm_num
    have hmul : (q₀ : ℝ) * α - (convNum α (K₀ - 1) : ℝ) = (-1 : ℝ) ^ (K₀ - 1) * Δ := by
      dsimp only [q₀, Δ]; rw [hsign, ← mul_assoc, hsq, one_mul]
    linarith
  let m_sh : ℤ := ⌊(q₀ : ℝ) * ((N' : ℝ) * α - (q : ℝ))⌋
  let r' : ℝ := Int.fract ((q₀ : ℝ) * ((N' : ℝ) * α - (q : ℝ)))
  have hr'_mem : 0 ≤ r' ∧ r' < 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hm_eq : (q₀ : ℝ) * ((N' : ℝ) * α - (q : ℝ)) = (m_sh : ℝ) + r' :=
    (Int.floor_add_fract _).symm
  have hB3_single : ∀ b < b_top,
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α
          (((N' + b * q₀ : ℕ) : ℝ) * α) q₀| ≤ 2 * C_q * (-Real.log r₀ + 3) := fun b hb_lt ↦ by
    obtain ⟨hq₀_lt, hq₀_dig⟩ := hq₀_single hb_pos
    have horb_b : ∀ n ∈ Finset.Icc 1 q₀,
        r₀ ≤ Real.distInt ((n : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ)) := fun n hn ↦ by
      obtain ⟨hn1, hnq⟩ := Finset.mem_Icc.mp hn
      have hm_le : n + b * q₀ + N' ≤ N := by
        have h1 : (b + 1) * q₀ ≤ b_top * q₀ := Nat.mul_le_mul_right q₀ hb_lt
        rw [Nat.succ_mul] at h1
        change N' + b_top * q₀ ≤ N at hN_bound; omega
      have harg : (n : ℝ) * α + ((N' + b * q₀ : ℕ) : ℝ) * α - (q : ℝ) =
          ((n + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ) := by push_cast; ring
      rw [harg]; exact horb_r₀ _ (Finset.mem_Icc.mpr ⟨by omega, hm_le⟩)
    have hdk := hdk_single hq₀_lt hr₀_pos hr₀_qK horb_b
    rw [hq₀_dig] at hdk; linarith
  let sgn : ℝ := (-1 : ℝ) ^ (K₀ - 1)
  have hsgn_eq : sgn = 1 ∨ sgn = -1 := by
    rcases Nat.even_or_odd (K₀ - 1) with hev | hodd
    · exact Or.inl hev.neg_one_pow
    · exact Or.inr hodd.neg_one_pow
  let step : ℝ := sgn * ((q₀ : ℝ) * Δ)
  let d : ℕ → ℝ := fun b ↦ r' + (b : ℝ) * step
  let p₁ : ℕ → Prop := fun b ↦ if sgn = 1 then d (b + 1) < 1 else 0 < d (b + 1)
  let p₂ : ℕ → Prop := fun b ↦ if sgn = 1 then 1 < d b else d b < 0
  let B₁ : Finset ℕ := (Finset.range b_top).filter p₁
  let B₂ : Finset ℕ := (Finset.range b_top).filter p₂
  let B₃ : Finset ℕ := (Finset.range b_top).filter fun b ↦ ¬ p₁ b ∧ ¬ p₂ b
  have hdb_val : ∀ b : ℕ, (q₀ : ℝ) * (((N' : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ)) =
      (m_sh : ℝ) + (b : ℝ) * (convNum α (K₀ - 1) : ℝ) * (q₀ : ℝ) + d b := fun b ↦ by
    dsimp only [d, step]
    calc (q₀ : ℝ) * (((N' : ℝ) + (b : ℝ) * (q₀ : ℝ)) * α - (q : ℝ))
        = (q₀ : ℝ) * ((N' : ℝ) * α - (q : ℝ)) +
            (b : ℝ) * (q₀ : ℝ) * ((q₀ : ℝ) * α) := by ring
      _ = ((m_sh : ℝ) + r') +
            (b : ℝ) * (q₀ : ℝ) * ((convNum α (K₀ - 1) : ℝ) + sgn * Δ) := by
          rw [hm_eq, hα_err]
      _ = _ := by ring
  have hcard_B3 : B₃.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ ↦ ?_
    obtain ⟨_, h1a, h1b⟩ := Finset.mem_filter.mp hb₁
    obtain ⟨_, h2a, h2b⟩ := Finset.mem_filter.mp hb₂
    by_contra hne
    have hqΔ_pos : 0 < (q₀ : ℝ) * Δ := by positivity
    suffices haux : ∀ u v : ℕ, u < v → ¬ p₁ u → ¬ p₂ u → ¬ p₁ v → ¬ p₂ v → False by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact haux b₁ b₂ hlt h1a h1b h2a h2b
      · exact haux b₂ b₁ hgt h2a h2b h1a h1b
    intro u v huv hu1 _ _ hv2
    have hle : ((u + 1 : ℕ) : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    rcases hsgn_eq with h1 | hm1
    · simp only [p₁, p₂, h1, ↓reduceIte] at hu1 hv2
      have hd_le : d (u + 1) ≤ d v := by
        dsimp only [d, step]; rw [h1, one_mul]
        linarith [mul_le_mul_of_nonneg_right hle hqΔ_pos.le]
      have hdv : d v = 1 := by linarith
      exact absurd_of_linear_eq_int hα q hq₀1 (by omega : 1 ≤ v) m_sh (convNum α (K₀ - 1)) 1
        (by simpa [hdv] using hdb_val v)
    · have hne1 : sgn ≠ 1 := by linarith
      simp only [p₁, p₂, hne1, ↓reduceIte] at hu1 hv2
      have hd_le : d v ≤ d (u + 1) := by
        dsimp only [d, step]; rw [hm1, neg_one_mul]
        linarith [mul_le_mul_of_nonneg_right hle hqΔ_pos.le]
      have hdv : d v = 0 := by linarith
      exact absurd_of_linear_eq_int hα q hq₀1 (by omega : 1 ≤ v) m_sh (convNum α (K₀ - 1)) 0
        (by simpa [hdv] using hdb_val v)
  have hdisj12 : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
    have h1 := (Finset.mem_filter.mp hb₁).2
    have h2 := (Finset.mem_filter.mp hb₂).2
    rcases hsgn_eq with hs | hs
    · simp only [p₁, p₂, hs, ↓reduceIte] at h1 h2
      have hlt : d b < d (b + 1) := by
        dsimp only [d, step]; rw [hs, one_mul]; push_cast; nlinarith [mul_pos hq₀R hΔ_pos]
      linarith
    · have hne1 : sgn ≠ 1 := by linarith
      simp only [p₁, p₂, hne1, ↓reduceIte] at h1 h2
      have hlt : d (b + 1) < d b := by
        dsimp only [d, step]; rw [hs, neg_one_mul]; push_cast; nlinarith [mul_pos hq₀R hΔ_pos]
      linarith
  have hdisj12_3 : Disjoint (B₁ ∪ B₂) B₃ := Finset.disjoint_left.mpr fun b hb12 hb3 ↦ by
    obtain ⟨_, h3a, h3b⟩ := Finset.mem_filter.mp hb3
    rcases Finset.mem_union.mp hb12 with h1 | h2
    · exact h3a (Finset.mem_filter.mp h1).2
    · exact h3b (Finset.mem_filter.mp h2).2
  have hcov : Finset.range b_top = (B₁ ∪ B₂) ∪ B₃ := by
    ext b; simp only [B₁, B₂, B₃, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hb
      by_cases h1 : p₁ b
      · exact Or.inl (Or.inl ⟨hb, h1⟩)
      · by_cases h2 : p₂ b
        · exact Or.inl (Or.inr ⟨hb, h2⟩)
        · exact Or.inr ⟨hb, h1, h2⟩
    · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | ⟨hb, _⟩) <;> exact hb
  have htop_lt : ∀ b < b_top, ∀ n ∈ Finset.Icc 1 q₀, ((b : ℝ) * (q₀ : ℝ) + (n : ℝ)) * Δ < 1 := by
    intro b hb_lt n hn
    have hnq : (n : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).2
    have hb_add1 : (b : ℝ) + 1 ≤ (a₀ : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt hb_lt).trans hb_le
    have h1 : (b : ℝ) * (q₀ : ℝ) + (n : ℝ) ≤ ((b : ℝ) + 1) * (q₀ : ℝ) := by linarith
    calc ((b : ℝ) * (q₀ : ℝ) + (n : ℝ)) * Δ
        ≤ ((b : ℝ) + 1) * ((q₀ : ℝ) * Δ) := by
          have hmul := mul_le_mul_of_nonneg_right h1 hΔ_pos.le; linarith
      _ ≤ (a₀ : ℝ) * ((q₀ : ℝ) * Δ) := mul_le_mul_of_nonneg_right hb_add1 (by positivity)
      _ < (a₀ : ℝ) * (1 / (a₀ : ℝ)) := mul_lt_mul_of_pos_left hq₀Δ_lt (by positivity)
      _ = 1 := by field_simp [(zero_lt_one.trans_le ha₀R).ne']
  have harg_gen : ∀ (k_sh : ℤ) (b n : ℕ),
      (q₀ : ℝ) * (((n + b * q₀ + N' : ℕ) : ℝ) * α - (q : ℝ)) =
        ((m_sh + k_sh : ℤ) : ℝ) + (n : ℝ) * (convNum α (K₀ - 1) : ℝ) +
          ((b : ℤ) * convNum α (K₀ - 1) : ℤ) * (q₀ : ℝ) +
          (d b - (k_sh : ℝ) + sgn * ((n : ℝ) * Δ)) := fun k_sh b n ↦ by
    dsimp only [d, step]; push_cast
    calc (q₀ : ℝ) * (((n : ℝ) + (b : ℝ) * (q₀ : ℝ) + (N' : ℝ)) * α - (q : ℝ))
        = (q₀ : ℝ) * ((N' : ℝ) * α - (q : ℝ)) +
            ((n : ℝ) + (b : ℝ) * (q₀ : ℝ)) * ((q₀ : ℝ) * α) := by ring
      _ = ((m_sh : ℝ) + r') +
            ((n : ℝ) + (b : ℝ) * (q₀ : ℝ)) * ((convNum α (K₀ - 1) : ℝ) + sgn * Δ) := by
          rw [hm_eq, hα_err]
      _ = _ := by ring
  have hdiff_gen : ∀ (c : ℝ) (n₁ n₂ : ℕ),
      n₁ ∈ Finset.Icc 1 q₀ → n₂ ∈ Finset.Icc 1 q₀ →
      |(c + sgn * ((n₁ : ℝ) * Δ)) - (c + sgn * ((n₂ : ℝ) * Δ))| ≤ 1 / (a₀ : ℝ) := by
    intro c n₁ n₂ hn₁ hn₂
    obtain ⟨h1a, h1b⟩ := Finset.mem_Icc.mp hn₁
    obtain ⟨h2a, h2b⟩ := Finset.mem_Icc.mp hn₂
    have hEq : (c + sgn * ((n₁ : ℝ) * Δ)) - (c + sgn * ((n₂ : ℝ) * Δ)) =
        sgn * (((n₁ : ℝ) - (n₂ : ℝ)) * Δ) := by ring
    have hsgn_abs : |sgn| = 1 := by rcases hsgn_eq with h | h <;> simp [h]
    rw [hEq, abs_mul, hsgn_abs, one_mul, abs_mul, abs_of_pos hΔ_pos]
    have habs_n : |(n₁ : ℝ) - (n₂ : ℝ)| ≤ (q₀ : ℝ) := by
      rw [abs_le]; constructor <;>
        linarith [show (1 : ℝ) ≤ (n₁ : ℝ) by exact_mod_cast h1a,
          show (n₁ : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast h1b,
          show (1 : ℝ) ≤ (n₂ : ℝ) by exact_mod_cast h2a,
          show (n₂ : ℝ) ≤ (q₀ : ℝ) by exact_mod_cast h2b]
    exact (mul_le_mul_of_nonneg_right habs_n hΔ_pos.le).trans hq₀Δ_lt.le
  let S : ℕ → ℝ := fun b ↦
    periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α (((N' + b * q₀ : ℕ) : ℝ) * α) q₀
  change |∑ b ∈ Finset.range b_top, S b| ≤ _
  rw [hcov, Finset.sum_union hdisj12_3, Finset.sum_union hdisj12]
  have hB1_le := abs_sum_nonwrapping_blocks_le hα q hK₀ hq₀2 hb_le hb_k1 hN_bound
    (B := B₁) (Finset.filter_subset p₁ _) m_sh (θ := fun b n ↦ d b + sgn * ((n : ℝ) * Δ))
    (fun b hb n hn ↦ by
      obtain ⟨hn1, hnq⟩ := Finset.mem_Icc.mp hn
      have hp1 : p₁ b := (Finset.mem_filter.mp hb).2
      have hnΔ_pos : 0 < (n : ℝ) * Δ := mul_pos (Nat.cast_pos.mpr hn1) hΔ_pos
      have hnΔ_le : (n : ℝ) * Δ ≤ (q₀ : ℝ) * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hnq) hΔ_pos.le
      rcases hsgn_eq with hs | hs
      · simp only [p₁, hs, ↓reduceIte] at hp1
        have hstep_eq : d (b + 1) = d b + (q₀ : ℝ) * Δ := by
          dsimp only [d, step]; rw [hs, one_mul]; push_cast; ring
        have hdb_nn : 0 ≤ d b := by
          dsimp only [d, step]; rw [hs, one_mul]; positivity
        rw [hs, one_mul]; exact ⟨by linarith, by linarith⟩
      · have hne1 : sgn ≠ 1 := by linarith
        simp only [p₁, hne1, ↓reduceIte] at hp1
        have hstep_eq : d (b + 1) = d b - (q₀ : ℝ) * Δ := by
          dsimp only [d, step]; rw [hs, neg_one_mul]; push_cast; ring
        have hdb_lt1 : d b < 1 := by
          dsimp only [d, step]; rw [hs, neg_one_mul]
          linarith [hr'_mem.2, mul_nonneg (Nat.cast_nonneg b) (mul_nonneg hq₀R.le hΔ_pos.le)]
        rw [hs, neg_one_mul]; exact ⟨by linarith, by linarith⟩)
    (fun b _ n₁ hn₁ n₂ hn₂ ↦ hdiff_gen (d b) n₁ n₂ hn₁ hn₂)
    (fun b _ n _ ↦ by simpa using harg_gen 0 b n)
    hr₀_pos hr₀_le1 horb_r₀
  let k₂ : ℤ := if sgn = 1 then 1 else -1
  have hB2_le := abs_sum_nonwrapping_blocks_le hα q hK₀ hq₀2 hb_le hb_k1 hN_bound
    (B := B₂) (Finset.filter_subset p₂ _) (m_sh + k₂)
    (θ := fun b n ↦ (d b - (k₂ : ℝ)) + sgn * ((n : ℝ) * Δ))
    (fun b hb n hn ↦ by
      obtain ⟨hn1, _⟩ := Finset.mem_Icc.mp hn
      have hb_lt : b < b_top := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      have hp2 : p₂ b := (Finset.mem_filter.mp hb).2
      have hnΔ_pos : 0 < (n : ℝ) * Δ := mul_pos (Nat.cast_pos.mpr hn1) hΔ_pos
      have htop := htop_lt b hb_lt n hn
      rcases hsgn_eq with hs | hs
      · simp only [p₂, k₂, hs, ↓reduceIte] at hp2 ⊢
        rw [one_mul, Int.cast_one]
        dsimp only [d, step] at hp2 ⊢; rw [hs, one_mul] at hp2 ⊢
        exact ⟨by linarith, by linarith [hr'_mem.2]⟩
      · have hne1 : sgn ≠ 1 := by linarith
        simp only [p₂, k₂, hne1, ↓reduceIte] at hp2 ⊢
        rw [hs, neg_one_mul, Int.cast_neg, Int.cast_one]
        dsimp only [d, step] at hp2 ⊢; rw [hs, neg_one_mul] at hp2 ⊢
        exact ⟨by linarith [hr'_mem.1], by linarith⟩)
    (fun b _ n₁ hn₁ n₂ hn₂ ↦ hdiff_gen (d b - (k₂ : ℝ)) n₁ n₂ hn₁ hn₂)
    (fun b _ n _ ↦ harg_gen k₂ b n)
    hr₀_pos hr₀_le1 horb_r₀
  have hB3_le : |∑ b ∈ B₃, S b| ≤ 2 * C_q * (-Real.log r₀ + 3) := by
    rcases Finset.card_le_one_iff_subset_singleton.mp hcard_B3 with ⟨b₀, hsub⟩
    by_cases hne : B₃.Nonempty
    · obtain ⟨b, hb⟩ := hne
      have hb_eq : b = b₀ := Finset.mem_singleton.mp (hsub hb)
      have hS_eq : B₃ = {b₀} := Finset.Subset.antisymm hsub
        (Finset.singleton_subset_iff.mpr (hb_eq ▸ hb))
      rw [hS_eq, Finset.sum_singleton]
      exact hB3_single b₀ (Finset.mem_range.mp (Finset.mem_filter.mp (hb_eq ▸ hb)).1)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]; positivity
  have htri1 := abs_add_le ((∑ b ∈ B₁, S b) + ∑ b ∈ B₂, S b) (∑ b ∈ B₃, S b)
  have htri2 := abs_add_le (∑ b ∈ B₁, S b) (∑ b ∈ B₂, S b)
  dsimp only [S, q₀, a₀] at hB1_le hB2_le hB3_le htri1 htri2 ⊢
  linarith

/-- Middle-block Birkhoff sum estimate for `centeredSymLog q` along the Ostrowski block of length
`ostrowskiDigit α N (K₀ - 1) * convDen α (K₀ - 1)` starting at phase
`(∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ) * α`: when `K₀ ∈ Finset.Icc 1 K`,
`N < convDen α K`, and every orbit point `1 ≤ m ≤ N` avoids `q` by circle distance `≥ r₀`, the
middle block sum is bounded in terms of `Real.log (convDen α (K₀ - 1))`,
`cfPartQuotNat α K₀ * Real.log (8 * cfPartQuotNat α K₀)`, and `-Real.log r₀`. -/
theorem exists_abs_middle_block_centeredSymLog_le (q : ℚ) :
    ∃ C_mid > (0 : ℝ), ∀ {α : ℝ}, Irrational α →
      ∀ {K N K₀ : ℕ}, K₀ ∈ Finset.Icc 1 K → N < convDen α K →
      ∀ {r₀ : ℝ}, 0 < r₀ → r₀ ≤ 1 / (4 * (convDen α K : ℝ)) →
      (∀ m ∈ Finset.Icc 1 N, r₀ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) →
      let N' := ∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ
      let b_top := ostrowskiDigit α N (K₀ - 1)
      let q₀ := convDen α (K₀ - 1)
      |periodicBirkhoffSum (centeredSymLog q) α ((N' : ℝ) * α) (b_top * q₀)| ≤
        2 * Real.log (q₀ : ℝ) + 14 * (cfPartQuotNat α K₀ : ℝ) +
          4 * (cfPartQuotNat α K₀ : ℝ) * (Real.log (8 * (cfPartQuotNat α K₀ : ℝ)) + 2) +
          4 * (-Real.log r₀ + 2) + 2 * C_mid * (-Real.log r₀ + 3) := by
  obtain ⟨C_q, hCq_pos, hdk⟩ := exists_abs_birkhoff_symLog_le_of_avoid q
  refine ⟨C_q, hCq_pos, fun {α} hα {K N K₀} hK₀_mem hN_lt {r₀} hr₀_pos hr₀_qK horb_r₀ ↦ ?_⟩
  intro N' b_top q₀
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN_lt
  have hb_le : b_top ≤ cfPartQuotNat α K₀ := by
    have h := hadm.2.1 (K₀ - 1) (by omega); rwa [Nat.sub_add_cancel hK₀1] at h
  have hb_k1 : K₀ = 1 → b_top < cfPartQuotNat α 1 := fun h1 ↦ by
    simpa [b_top, h1] using hadm.1 (by omega)
  have hN_mid_le : N' + b_top * q₀ ≤ N := by
    rw [← sum_ostrowskiDigit_mul_convDen_eq hKL hN_lt]
    have hsub : insert (K₀ - 1) (Finset.Ico K₀ K) ⊆ Finset.range K := fun ℓ hℓ ↦ by
      rcases Finset.mem_insert.mp hℓ with rfl | hmem
      · exact Finset.mem_range.mpr (by omega)
      · exact Finset.mem_range.mpr (Finset.mem_Ico.mp hmem).2
    have hnot : K₀ - 1 ∉ Finset.Ico K₀ K := by simp only [Finset.mem_Ico]; omega
    have hle := Finset.sum_le_sum_of_subset
      (f := fun ℓ ↦ ostrowskiDigit α N ℓ * convDen α ℓ) hsub
    rw [Finset.sum_insert hnot] at hle
    dsimp only [N', b_top, q₀]; omega
  rw [← periodicBirkhoffSum_symLog_eq_centered]
  exact abs_middle_block_symLog_le hα q hCq_pos
    (fun {_ _ _} hM {_} hr0 hrq horb ↦ hdk hα hM hr0 hrq horb)
    hK₀1 hb_le hb_k1 hN_mid_le (ostrowskiDigit_convDen_pred hα hK₀_mem hN_lt)
    hr₀_pos hr₀_qK horb_r₀

end MiddleBlockEstimate

end Papers.arxiv_2303_15992

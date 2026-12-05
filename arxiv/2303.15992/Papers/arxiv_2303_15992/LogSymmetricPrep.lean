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

public import PaperLib.Algebra.GeneralisedGaussKuzmin.DiamondVaaler
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Papers.arxiv_2303_15992.Defs

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Papers.arxiv_2303_15992.LogAsymmetricPrep

/-!
# Preparatory Estimates for Symmetric Logarithmic Singularities

This module establishes the kernel integral identities, cutoff Denjoy–Koksma bounds, inhomogeneous
Diophantine clearance estimates, and three-part Ostrowski decomposition for observables with a
symmetric rational logarithmic singularity (`arXiv:2303.15992`, Subsection 4.3):

- **Centered symmetric logarithmic kernel** (`symLogMean`, `centeredSymLog`,
  `isSymmetricLogSingularity_centeredSymLog`): for every `q : ℚ`,
  `x ↦ symLogKernel (x - q) - (-1 - Real.log 2)` is `1`-periodic of mean zero and satisfies
  `IsSymmetricLogSingularity · 1 0 q`.
- **Cutoff Denjoy–Koksma bound** (`abs_setIntegral_modOneBall_centeredSymLog_le`,
  `sSup_abs_centeredSymLog_sdiff_le`, `exists_abs_birkhoff_symLog_le_of_avoid`): controls
  `|S_M(x ↦ symLogKernel (x - q), α, phase)|` whenever the orbit avoids the circle arc of radius
  `r` around `q`.
- **Inhomogeneous orbit clearance and three-part Ostrowski decomposition**
  (`orbit_clearance_ge_inv_convDen`, `exists_cutoff_radius_bounds`,
  `ostrowskiDigit_convDen_pred`, `ostrowski_three_part_split`): decomposes
  `N = N' + b_{K₀ - 1} q_{K₀ - 1} + N''` around the maximal partial quotient index `K₀ ∈ [1, K]`
  and bounds the Ostrowski digit sums of `N'` and `N''` by `GenContFract.trimmedPartQuotSum α K`.

## Main declarations

- `symLogMean`, `centeredSymLog`, `symLogMean_eq`, `abs_symLogMean_le_two`,
  `centeredSymLog_apply`, `symLogKernel_eq`
- `intervalIntegrable_symLogKernel`, `integrableOn_symLogKernel_sub`,
  `setIntegral_symLogKernel_sub_Ico`, `isSymmetricLogSingularity_centeredSymLog`,
  `periodicBirkhoffSum_symLog_eq_centered`
- `abs_setIntegral_modOneBall_centeredSymLog_le`, `sSup_abs_centeredSymLog_sdiff_le`,
  `exists_abs_birkhoff_symLog_le_of_avoid`
- `orbit_clearance_ge_inv_convDen`, `exists_cutoff_radius_bounds`,
  `ostrowskiDigit_convDen_pred`, `ostrowski_three_part_split`

## Source correspondence

- `main.tex` (`arXiv:2303.15992`, Subsections 4.3–4.4):
  - `\label{def_fct2}` & `\label{logthm}`(ii): `isSymmetricLogSingularity_centeredSymLog`.
  - `\label{denj_koks_log}` & `\label{final_symm_log_estim}` (preparatory three-part Ostrowski
    split and clearance bounds, lines 1085–1160): `exists_abs_birkhoff_symLog_le_of_avoid`,
    `orbit_clearance_ge_inv_convDen`, `exists_cutoff_radius_bounds`,
    `ostrowski_three_part_split`.

## Formalization notes

None.
-/

@[expose] public section

open Dynamics Finset MeasureTheory Set
open PaperLib PaperLib.Dynamics
open scoped ENNReal

namespace Papers.arxiv_2303_15992

/-! ### 1. Symmetric Logarithmic Kernel Integrals and Cutoff Bounds -/

section SymLogKernelAPI

/-- Mean value `∫ x in Ico 0 1, symLogKernel (x - q) = -1 - Real.log 2` of the symmetric
logarithmic kernel on `[0, 1)`. -/
noncomputable def symLogMean : ℝ := -1 - Real.log 2

/-- Zero-mean centered symmetric logarithmic kernel `x ↦ symLogKernel (x - q) - symLogMean`
with singularity at `q : ℚ`. -/
noncomputable def centeredSymLog (q : ℚ) (x : ℝ) : ℝ :=
  symLogKernel (x - (q : ℝ)) - symLogMean

/-- Definitional formula for `symLogMean`. -/
lemma symLogMean_eq : symLogMean = -1 - Real.log 2 := rfl

/-- Pointwise evaluation formula for `centeredSymLog`. -/
lemma centeredSymLog_apply (q : ℚ) (x : ℝ) :
    centeredSymLog q x = symLogKernel (x - (q : ℝ)) - symLogMean := rfl

/-- Elementary numerical bound `|symLogMean| ≤ 2`. -/
lemma abs_symLogMean_le_two : |symLogMean| ≤ 2 := by
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [symLogMean, abs_of_nonpos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)])]
  linarith

private lemma distInt_eq_abs_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    Real.distInt u = |u| := by
  simpa using Real.distInt_eq_abs_sub_int_of_le_half (y := u) (m := 0) (by simpa using hu)

private lemma distInt_on_first_half {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.distInt u = u := by
  rw [distInt_eq_abs_of_abs_le_half (by rw [abs_of_nonneg hu0]; exact hu1), abs_of_nonneg hu0]

private lemma setIntegral_Ico_eq_intervalIntegral (g : ℝ → ℝ) (a b : ℝ) (hab : a ≤ b) :
    ∫ x in Set.Ico a b, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.setIntegral_congr_set Ico_ae_eq_Ioc]

/-- Definitional formula `symLogKernel x = Real.log (Real.distInt x)`. -/
lemma symLogKernel_eq (x : ℝ) : symLogKernel x = Real.log (Real.distInt x) := rfl

private lemma symLogKernel_eq_log_on_symm_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    symLogKernel u = Real.log u := by
  rw [symLogKernel_eq, distInt_eq_abs_of_abs_le_half hu, Real.log_abs]

/-- The `1`-periodic symmetric logarithmic kernel `symLogKernel` is interval-integrable on every
real interval `[a, b]`. -/
lemma intervalIntegrable_symLogKernel (a b : ℝ) :
    IntervalIntegrable symLogKernel volume a b := by
  have hhalf : IntervalIntegrable symLogKernel volume (-1 / 2) (-1 / 2 + 1) := by
    refine (intervalIntegral.intervalIntegrable_log' (a := -1 / 2) (b := -1 / 2 + 1)).congr ?_
    intro u hu; rw [Set.uIoc_of_le (by norm_num)] at hu
    exact (symLogKernel_eq_log_on_symm_half
      (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)).symm
  exact symLogKernel_periodic.intervalIntegrable one_ne_zero hhalf a b

/-- Every real translate `x ↦ symLogKernel (x - c)` is integrable on `[0, 1)`. -/
lemma integrableOn_symLogKernel_sub (c : ℝ) :
    IntegrableOn (fun x ↦ symLogKernel (x - c)) (Set.Ico (0 : ℝ) 1) := by
  rw [← intervalIntegrable_iff_integrableOn_Ico_of_le zero_le_one]
  have hcomp := (intervalIntegrable_symLogKernel (0 + -c) (1 + -c)).comp_add_right (-c)
  simp only [add_sub_cancel_right] at hcomp
  exact hcomp.congr fun x _ ↦ by rw [sub_eq_add_neg]

/-- Integral of any real translate `x ↦ symLogKernel (x - c)` over `[0, 1)` equals `symLogMean`. -/
lemma setIntegral_symLogKernel_sub_Ico (c : ℝ) :
    ∫ x in Set.Ico (0 : ℝ) 1, symLogKernel (x - c) = symLogMean := by
  have h01 : ∫ x in (0 : ℝ)..1, symLogKernel x = symLogMean := by
    have hshift := symLogKernel_periodic.intervalIntegral_add_eq (-1 / 2) 0
    rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hshift
    rw [← hshift]
    have hcongr : ∫ u in (-1 / 2 : ℝ)..(1 / 2), symLogKernel u =
        ∫ u in (-1 / 2 : ℝ)..(1 / 2), Real.log u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le (by norm_num)] at hu
        exact symLogKernel_eq_log_on_symm_half (abs_le.mpr ⟨by linarith [hu.1], hu.2⟩)
    rw [hcongr, integral_log, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.log_neg_eq_log,
      show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, symLogMean]
    ring
  rw [setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
  have hcomp : ∫ x in (0 : ℝ)..1, symLogKernel (x - c) =
      ∫ x in (0 : ℝ)..1, symLogKernel (x + -c) :=
    intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_eq_add_neg]
  rw [hcomp, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 (-c),
    symLogKernel_periodic.intervalIntegral_add_eq (-c) 0, zero_add, h01]

/-- For every rational `q : ℚ`, `x ↦ symLogKernel (x - q) - (-1 - Real.log 2)` is a `1`-periodic
zero-mean observable satisfying `IsSymmetricLogSingularity · 1 0 q`. -/
theorem isSymmetricLogSingularity_centeredSymLog (q : ℚ) :
    IsSymmetricLogSingularity (fun x ↦ symLogKernel (x - (q : ℝ)) - (-1 - Real.log 2)) 1 0 q := by
  refine ⟨⟨?_, ?_, ?_, ⟨fun _ ↦ -symLogMean, fun _ ↦ rfl, ?_, ?_, ?_⟩⟩, rfl, one_ne_zero⟩
  · intro x; dsimp only
    rw [show x + 1 - (q : ℝ) = (x - (q : ℝ)) + 1 by ring, symLogKernel_periodic]
  · exact (integrableOn_symLogKernel_sub (q : ℝ)).sub
      (integrableOn_const (hs := measure_Ico_lt_top.ne))
  · rw [integral_sub (integrableOn_symLogKernel_sub (q : ℝ))
        (integrableOn_const (hs := measure_Ico_lt_top.ne)),
      setIntegral_symLogKernel_sub_Ico, MeasureTheory.setIntegral_const,
      Real.volume_real_Ico_of_le zero_le_one, sub_zero, one_smul, symLogMean]
    ring
  · change eVariationOn (fun _ ↦ -symLogMean) (Set.Ico (0 : ℝ) 1) ≠ ⊤
    rw [eVariationOn.constant_on (fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ ↦ h1.symm.trans h2)]
    exact ENNReal.zero_ne_top
  · intro x _; dsimp only; rw [symLogKernel_eq, symLogMean]; ring
  · intro x hx; dsimp only
    have hint : x - (q : ℝ) = (⌊x - (q : ℝ)⌋ : ℝ) := by
      have h := Int.fract_add_floor (x - (q : ℝ)); linarith
    have hdist : Real.distInt (x - (q : ℝ)) = 0 := by
      rw [hint, show (⌊x - (q : ℝ)⌋ : ℝ) = 0 + (⌊x - (q : ℝ)⌋ : ℝ) by ring,
        Real.distInt_add_intCast, Real.distInt_zero]
    rw [symLogKernel_eq, hdist, Real.log_zero, symLogMean]; ring

/-- Subtracting the constant `symLogMean` leaves centered circle Birkhoff sums unchanged. -/
lemma periodicBirkhoffSum_symLog_eq_centered (q : ℚ) (α phase : ℝ) (N : ℕ) :
    periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α phase N =
      periodicBirkhoffSum (centeredSymLog q) α phase N := by
  have hfun : centeredSymLog q = fun x ↦ symLogKernel (x - (q : ℝ)) - symLogMean := rfl
  rw [hfun, periodicBirkhoffSum_sub_fun (integrableOn_symLogKernel_sub (q : ℝ))
    (integrableOn_const (hs := measure_Ico_lt_top.ne)), periodicBirkhoffSum_const, sub_zero]

/-- Integral of `centeredSymLog q` over a small circle arc `modOneBall q r` (`0 < r ≤ 1/4`) is
bounded in absolute value by `2 * r * (-Real.log r)`. -/
lemma abs_setIntegral_modOneBall_centeredSymLog_le (q : ℚ) {r : ℝ} (hr0 : 0 < r)
    (hr14 : r ≤ 1 / 4) :
    |∫ x in modOneBall (q : ℝ) r, centeredSymLog q x| ≤ 2 * r * (-Real.log r) := by
  let h : ℝ → ℝ := fun u ↦ if Real.distInt u < r then symLogKernel u - symLogMean else 0
  have hh_per : Function.Periodic h 1 := fun u ↦ by
    dsimp only [h]; rw [Real.distInt_add_one, symLogKernel_periodic]
  have hh_left : IntervalIntegrable h volume (-1 / 2) (-r) ∧
      ∫ u in (-1 / 2 : ℝ)..(-r), h u = 0 := by
    have hcongr : ∀ u ∈ Set.uIoc (-1 / 2 : ℝ) (-r), h u = 0 := fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hu; dsimp only [h]
      have hd : Real.distInt u = -u := by
        rw [distInt_eq_abs_of_abs_le_half (abs_le.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩),
          abs_of_nonpos (by linarith [hu.2])]
      rw [hd]
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by linarith [hu.2])
    exact ⟨intervalIntegrable_const.congr fun u hu ↦ (hcongr u hu).symm,
      (intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ hcongr u hu)).trans
        intervalIntegral.integral_zero⟩
  have hh_right : IntervalIntegrable h volume r (1 / 2) ∧
      ∫ u in r..(1 / 2 : ℝ), h u = 0 := by
    have hcongr : ∀ u ∈ Set.uIoc r (1 / 2 : ℝ), h u = 0 := fun u hu ↦ by
      rw [Set.uIoc_of_le (by linarith)] at hu; dsimp only [h]
      have hd : Real.distInt u = u := distInt_on_first_half (by linarith [hu.1]) hu.2
      rw [hd]
      exact ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (by linarith [hu.1])
    exact ⟨intervalIntegrable_const.congr fun u hu ↦ (hcongr u hu).symm,
      (intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu ↦ hcongr u hu)).trans
        intervalIntegral.integral_zero⟩
  have hh_mid_ae : ∀ᵐ u ∂volume, u ∈ Set.uIoc (-r) r → h u = Real.log u - symLogMean := by
    have hsingleton : ({r} : Set ℝ)ᶜ ∈ ae volume := by
      rw [mem_ae_iff, compl_compl]; exact measure_singleton r
    filter_upwards [hsingleton] with u hur hu
    rw [Set.uIoc_of_le (by linarith)] at hu
    have habs : |u| < r := abs_lt.mpr ⟨hu.1, lt_of_le_of_ne hu.2 hur⟩
    dsimp only [h]
    rw [distInt_eq_abs_of_abs_le_half (habs.le.trans (by linarith)),
      ite_eq_left_iff.mpr fun hnot ↦ absurd habs hnot,
      symLogKernel_eq_log_on_symm_half (habs.le.trans (by linarith))]
  have hlog_int : IntervalIntegrable (fun u ↦ Real.log u - symLogMean) volume (-r) r :=
    intervalIntegral.intervalIntegrable_log'.sub intervalIntegrable_const
  have hh_mid_int : IntervalIntegrable h volume (-r) r :=
    hlog_int.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (hh_mid_ae.mono fun _ h hu ↦ (h hu).symm))
  have hh_mid_val : ∫ u in (-r)..r, h u = 2 * r * (Real.log r + Real.log 2) := by
    rw [intervalIntegral.integral_congr_ae hh_mid_ae,
      intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_log'
        intervalIntegrable_const,
      integral_log, intervalIntegral.integral_const, Real.log_neg_eq_log, smul_eq_mul, symLogMean]
    ring
  have hh_half_val : ∫ u in (-1 / 2 : ℝ)..(1 / 2), h u = 2 * r * (Real.log r + Real.log 2) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hh_left.1.trans hh_mid_int) hh_right.1,
      ← intervalIntegral.integral_add_adjacent_intervals hh_left.1 hh_mid_int,
      hh_left.2, hh_mid_val, hh_right.2]
    ring
  have hind_eq : Set.EqOn ((modOneBall (q : ℝ) r).indicator (centeredSymLog q))
      (fun x ↦ h (x - (q : ℝ))) (Set.Ico (0 : ℝ) 1) := fun x hx ↦ by
    dsimp only [h]
    by_cases hlt : Real.distInt (x - (q : ℝ)) < r
    · have hmem : x ∈ modOneBall (q : ℝ) r := ⟨hx, hlt⟩
      rw [Set.indicator_of_mem hmem, ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot]; rfl
    · have hnot : x ∉ modOneBall (q : ℝ) r := fun hm ↦ hlt hm.2
      rw [Set.indicator_of_notMem hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hlt]
  have hint_ball : ∫ x in modOneBall (q : ℝ) r, centeredSymLog q x =
      2 * r * (Real.log r + Real.log 2) := by
    have hsplit : ∫ x in modOneBall (q : ℝ) r, centeredSymLog q x =
        ∫ x in Set.Ico (0 : ℝ) 1, (modOneBall (q : ℝ) r).indicator (centeredSymLog q) x := by
      rw [MeasureTheory.setIntegral_indicator (measurableSet_modOneBall (q : ℝ) r),
        Set.inter_eq_self_of_subset_right (modOneBall_subset_Ico (q : ℝ) r)]
    rw [hsplit, MeasureTheory.setIntegral_congr_fun measurableSet_Ico hind_eq,
      setIntegral_Ico_eq_intervalIntegral _ 0 1 zero_le_one]
    have hcomp : ∫ x in (0 : ℝ)..1, h (x - (q : ℝ)) = ∫ x in (0 : ℝ)..1, h (x + -(q : ℝ)) :=
      intervalIntegral.integral_congr fun _ _ ↦ by rw [sub_eq_add_neg]
    have h01 : ∫ x in (0 : ℝ)..1, h x = ∫ u in (-1 / 2 : ℝ)..(1 / 2), h u := by
      have hsh := hh_per.intervalIntegral_add_eq (-1 / 2) 0
      rw [zero_add, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hsh
      exact hsh.symm
    rw [hcomp, intervalIntegral.integral_comp_add_right, zero_add, add_comm 1 (-(q : ℝ)),
      hh_per.intervalIntegral_add_eq (-(q : ℝ)) 0, zero_add, h01, hh_half_val]
  rw [hint_ball]
  have hlog2r_neg : Real.log r + Real.log 2 ≤ 0 := by
    rw [← Real.log_mul hr0.ne' two_ne_zero]
    exact Real.log_nonpos (by positivity) (by linarith)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hlog2r_neg)]
  nlinarith

/-- Supremum of `|centeredSymLog q|` outside `modOneBall q r` (`0 < r ≤ 1/4`) is at most
`-Real.log r + 2`. -/
lemma sSup_abs_centeredSymLog_sdiff_le (q : ℚ) {r : ℝ} (hr0 : 0 < r) (hr14 : r ≤ 1 / 4) :
    sSup ((fun x ↦ |centeredSymLog q x|) '' (Set.Ico (0 : ℝ) 1 \ modOneBall (q : ℝ) r)) ≤
      -Real.log r + 2 := by
  have hne : ((fun x ↦ |centeredSymLog q x|) ''
      (Set.Ico (0 : ℝ) 1 \ modOneBall (q : ℝ) r)).Nonempty := by
    refine ⟨|centeredSymLog q (Int.fract ((q : ℝ) + r))|, Int.fract ((q : ℝ) + r), ⟨?_, ?_⟩, rfl⟩
    · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    · refine notMem_modOneBall_of_distInt_ge ?_
      rw [show (q : ℝ) + r - (q : ℝ) = r by ring, distInt_on_first_half hr0.le (by linarith)]
  refine csSup_le hne ?_
  rintro _ ⟨x, ⟨hx_Ico, hx_not⟩, rfl⟩
  have hge : r ≤ Real.distInt (x - (q : ℝ)) := by
    by_contra hlt; push Not at hlt; exact hx_not ⟨hx_Ico, hlt⟩
  have hhi : Real.distInt (x - (q : ℝ)) ≤ 1 := (Real.distInt_le_half _).trans (by norm_num)
  have hlog_abs : |symLogKernel (x - (q : ℝ))| ≤ -Real.log r := by
    rw [symLogKernel_eq, abs_of_nonpos (Real.log_nonpos (hr0.trans_le hge).le hhi),
      neg_le_neg_iff]
    exact Real.log_le_log hr0 hge
  calc |centeredSymLog q x| = |symLogKernel (x - (q : ℝ)) - symLogMean| := rfl
    _ ≤ |symLogKernel (x - (q : ℝ))| + |symLogMean| := abs_sub _ _
    _ ≤ -Real.log r + 2 := add_le_add hlog_abs abs_symLogMean_le_two

/-- Cutoff Denjoy–Koksma bound for `x ↦ symLogKernel (x - q)` when `M < convDen α K` and every
orbit point `n * α + phase` (`1 ≤ n ≤ M`) stays at circle distance `≥ r` from `q`. -/
lemma exists_abs_birkhoff_symLog_le_of_avoid (q : ℚ) :
    ∃ C_q > (0 : ℝ), ∀ {α phase : ℝ}, Irrational α → ∀ {K M : ℕ}, M < convDen α K →
      ∀ {r : ℝ}, 0 < r → r ≤ 1 / (4 * (convDen α K : ℝ)) →
      (∀ n ∈ Finset.Icc 1 M, r ≤ Real.distInt ((n : ℝ) * α + phase - (q : ℝ))) →
      |periodicBirkhoffSum (fun x ↦ symLogKernel (x - (q : ℝ))) α phase M| ≤
        C_q * (-Real.log r + 3) * ((∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) + 1) := by
  obtain ⟨C_f, hCf_pos, hdk⟩ := denjoyKoksma_singularity_log_observable
    (isSymmetricLogSingularity_centeredSymLog q).1 (Or.inl one_ne_zero)
  refine ⟨C_f + 1, by positivity, fun {α phase} hα {K M} hM {r} hr0 hr_qK horb ↦ ?_⟩
  have hqK1 : (1 : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast one_le_convDen hα K
  have hr14 : r ≤ 1 / 4 := hr_qK.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have havoid : ∀ n ∈ Finset.Icc 1 M,
      Int.fract ((n : ℝ) * α + phase) ∉ modOneBall (q : ℝ) r :=
    fun n hn ↦ notMem_modOneBall_of_distInt_ge (horb n hn)
  rw [periodicBirkhoffSum_symLog_eq_centered]
  have hbound := hdk hα hM hr0 hr14 havoid
  have hsup := sSup_abs_centeredSymLog_sdiff_le q hr0 hr14
  have hint := abs_setIntegral_modOneBall_centeredSymLog_le q hr0 hr14
  have hlogr_nn : 0 ≤ -Real.log r := neg_nonneg.mpr (Real.log_nonpos hr0.le (by linarith))
  have hsum_nn : 0 ≤ ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hMr_le : 2 * (M : ℝ) * r ≤ 1 := by
    have hM_le : (M : ℝ) ≤ (convDen α K : ℝ) := by exact_mod_cast hM.le
    calc 2 * (M : ℝ) * r ≤ 2 * (convDen α K : ℝ) * (1 / (4 * (convDen α K : ℝ))) := by gcongr
      _ = 1 / 2 := by field_simp [(zero_lt_one.trans_le hqK1).ne']; ring
      _ ≤ 1 := by norm_num
  have hint_M : (M : ℝ) * |∫ x in modOneBall (q : ℝ) r, centeredSymLog q x| ≤
      -Real.log r + 3 := by
    calc (M : ℝ) * |∫ x in modOneBall (q : ℝ) r, centeredSymLog q x|
        ≤ (M : ℝ) * (2 * r * (-Real.log r)) := mul_le_mul_of_nonneg_left hint (Nat.cast_nonneg M)
      _ = (2 * (M : ℝ) * r) * (-Real.log r) := by ring
      _ ≤ 1 * (-Real.log r) := mul_le_mul_of_nonneg_right hMr_le hlogr_nn
      _ ≤ -Real.log r + 3 := by linarith
  have hmain : C_f * sSup ((fun x ↦ |centeredSymLog q x|) ''
        (Set.Ico (0 : ℝ) 1 \ modOneBall (q : ℝ) r)) *
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) ≤
      C_f * (-Real.log r + 3) * ∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCf_pos.le) hsum_nn
  calc |periodicBirkhoffSum (centeredSymLog q) α phase M|
      ≤ C_f * (-Real.log r + 3) * (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) +
          (-Real.log r + 3) := hbound.trans (add_le_add hmain hint_M)
    _ ≤ (C_f + 1) * (-Real.log r + 3) *
          ((∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) + 1) := by nlinarith

end SymLogKernelAPI

/-! ### 2. Orbit Clearance and Three-Part Ostrowski Decomposition -/

section OstrowskiSplitAndClearance

/-- Inhomogeneous Diophantine orbit clearance: for irrational `α`, `q : ℚ`, `N < convDen α K`,
and `1 ≤ m ≤ N`, `Real.distInt (m * α - q)` is bounded below by
`1 / (4 * q.den * convDen α (K + 2 * q.den + 1))`. -/
lemma orbit_clearance_ge_inv_convDen {α : ℝ} (hα : Irrational α) (q : ℚ) {K N : ℕ}
    (hN_lt : N < convDen α K) {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    1 / (4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ)) ≤
      Real.distInt ((m : ℝ) * α - (q : ℝ)) := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  let s : ℕ := q.den
  have hs1 : 1 ≤ s := q.pos
  have hsR : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hsm_lt : s * m < convDen α (K + 2 * s) := by
    have h1 : s * m < s * convDen α K := Nat.mul_lt_mul_of_pos_left (hmN.trans_lt hN_lt) hs1
    have h2 : s * convDen α K ≤ 2 ^ s * convDen α K := Nat.mul_le_mul_right _ s.lt_two_pow_self.le
    have h3 := two_pow_mul_convDen_le hα K s; omega
  have hm_div : (m : ℝ) < (convDen α (K + 2 * s) : ℝ) / (s : ℝ) := by
    rw [lt_div_iff₀ hsR]
    have hcast : ((s * m : ℕ) : ℝ) < (convDen α (K + 2 * s) : ℝ) := by exact_mod_cast hsm_lt
    push_cast at hcast; linarith
  have hdist_gt := distInt_convDen_div_den_lt_distInt_sub hα q hm1 hm_div
  have hq_ge2 : 2 ≤ convDen α (K + 2 * s + 1) := by
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le (show 2 ≤ K + 2 * s + 1 by omega)
    rw [hu, add_comm 2 u]; exact two_le_convDen_add_two hα u
  have hlo := one_div_add_le_distInt_convDen hα hq_ge2
  have hle_succ : (convDen α (K + 2 * s) : ℝ) ≤ (convDen α (K + 2 * s + 1) : ℝ) := by
    exact_mod_cast convDen_le_succ hα (K + 2 * s)
  have hq_pos : (0 : ℝ) < (convDen α (K + 2 * s + 1) : ℝ) := by positivity
  calc 1 / (4 * (s : ℝ) * (convDen α (K + 2 * s + 1) : ℝ))
      ≤ (1 / ((convDen α (K + 2 * s + 1) : ℝ) + (convDen α (K + 2 * s) : ℝ))) / (s : ℝ) := by
        rw [div_div]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    _ ≤ Real.distInt ((convDen α (K + 2 * s) : ℝ) * α) / (s : ℝ) :=
        div_le_div_of_nonneg_right hlo hsR.le
    _ ≤ Real.distInt ((m : ℝ) * α - (q : ℝ)) := hdist_gt.le

/-- Existence of a Denjoy–Koksma cutoff radius `r` below `1 / (4 * convDen α K)` cleared by
every orbit point `m * α - q` (`1 ≤ m ≤ N < convDen α K`), with
`-Real.log r ≤ Real.log (4 * q.den * convDen α (K + 2 * q.den + 1))`. -/
lemma exists_cutoff_radius_bounds {α : ℝ} (hα : Irrational α) (q : ℚ) {K N : ℕ}
    (hN_lt : N < convDen α K) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / (4 * (convDen α K : ℝ)) ∧
      (∀ m ∈ Finset.Icc 1 N, r ≤ Real.distInt ((m : ℝ) * α - (q : ℝ))) ∧
      -Real.log r ≤ Real.log (4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ)) := by
  let D : ℝ := 4 * (q.den : ℝ) * (convDen α (K + 2 * q.den + 1) : ℝ)
  have hs1 : (1 : ℝ) ≤ (q.den : ℝ) := by exact_mod_cast q.pos
  have hqK_pos : (0 : ℝ) < (convDen α K : ℝ) := Nat.cast_pos.mpr (one_le_convDen hα K)
  have hq_pos : (0 : ℝ) < (convDen α (K + 2 * q.den + 1) : ℝ) :=
    Nat.cast_pos.mpr (one_le_convDen hα _)
  have hD_pos : 0 < D := by dsimp only [D]; positivity
  have hq_mono : (convDen α K : ℝ) ≤ (convDen α (K + 2 * q.den + 1) : ℝ) := by
    have hL : ((K + 2 * q.den + 1 : ℕ) : ℕ∞) ≤ cfLength α := by
      rw [cfLength_eq_top_iff.mpr hα]; exact le_top
    exact_mod_cast convDen_mono_of_le_cfLength (by omega) hL
  refine ⟨1 / D, one_div_pos.mpr hD_pos,
    one_div_le_one_div_of_le (by positivity) (by dsimp only [D]; nlinarith),
    fun m hm ↦ orbit_clearance_ge_inv_convDen hα q hN_lt hm, ?_⟩
  rw [one_div, Real.log_inv, neg_neg]

private lemma sum_range_eq_add_Ico {α : Type*} [AddCommMonoid α] (f : ℕ → α) {m K : ℕ}
    (hmK : m ≤ K) :
    ∑ ℓ ∈ Finset.range K, f ℓ = (∑ ℓ ∈ Finset.range m, f ℓ) + ∑ ℓ ∈ Finset.Ico m K, f ℓ := by
  have h1 := Finset.sum_Ico_consecutive f (Nat.zero_le m) hmK
  have h0 : ∀ n : ℕ, Finset.Ico 0 n = Finset.range n := fun n ↦ by
    ext k; simp only [Finset.mem_Ico, Finset.mem_range]; omega
  rw [h0 m, h0 K] at h1; exact h1.symm

/-- When `K₀ ∈ Finset.Icc 1 K`, `N < convDen α K`, and `1 ≤ ostrowskiDigit α N (K₀ - 1)`, the
single convergent denominator `q₀ = convDen α (K₀ - 1)` satisfies `q₀ < convDen α K` and has
unit Ostrowski digit sum across `range K`. -/
lemma ostrowskiDigit_convDen_pred {α : ℝ} (hα : Irrational α) {K N K₀ : ℕ}
    (hK₀_mem : K₀ ∈ Finset.Icc 1 K) (hN_lt : N < convDen α K)
    (hb1 : 1 ≤ ostrowskiDigit α N (K₀ - 1)) :
    convDen α (K₀ - 1) < convDen α K ∧
      (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α (convDen α (K₀ - 1)) ℓ : ℝ)) = 1 := by
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN_lt
  let q₀ := convDen α (K₀ - 1)
  have hmem : K₀ - 1 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  have hq0_le_N : q₀ ≤ N := by
    rw [← sum_ostrowskiDigit_mul_convDen_eq hKL hN_lt, ← Finset.add_sum_erase _ _ hmem]
    have hmul : q₀ ≤ ostrowskiDigit α N (K₀ - 1) * q₀ := Nat.le_mul_of_pos_left q₀ hb1
    exact hmul.trans (Nat.le_add_right _ _)
  have hq0_lt : q₀ < convDen α K := hq0_le_N.trans_lt hN_lt
  let d_mid : ℕ → ℕ := fun ℓ ↦ if ℓ = K₀ - 1 then 1 else 0
  have hadm_mid : IsOstrowskiAdmissible α K d_mid := by
    refine ⟨fun h0 ↦ ?_, fun ℓ _ ↦ ?_, fun ℓ _ heq ↦ ?_⟩
    · dsimp only [d_mid]; split_ifs with heq0
      · have hlt0 := hadm.1 h0
        have hb0 : 1 ≤ ostrowskiDigit α N 0 := by simpa [heq0] using hb1
        omega
      · exact one_le_cfPartQuotNat_succ hα 0
    · dsimp only [d_mid]; split_ifs
      · exact one_le_cfPartQuotNat_succ hα ℓ
      · exact Nat.zero_le _
    · dsimp only [d_mid] at heq ⊢
      have ha_pos : 1 ≤ cfPartQuotNat α (ℓ + 2) := one_le_cfPartQuotNat_succ hα (ℓ + 1)
      split_ifs at heq with h1
      · exact ite_eq_right_iff.mpr fun h2 ↦ by omega
      · exfalso; omega
  have hsum_mid : ∑ ℓ ∈ Finset.range K, d_mid ℓ * convDen α ℓ = q₀ := by
    rw [← Finset.add_sum_erase _ _ hmem, Finset.sum_eq_zero fun ℓ hℓ ↦ by
      dsimp only [d_mid]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hℓ).1, zero_mul], add_zero]
    dsimp only [d_mid, q₀]; simp
  have huniq_mid := ostrowskiDigit_unique hKL hadm_mid hsum_mid
  refine ⟨hq0_lt, ?_⟩
  rw [Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [← huniq_mid ℓ (Finset.mem_range.mp hℓ)],
    ← Finset.add_sum_erase _ _ hmem, Finset.sum_eq_zero fun ℓ hℓ ↦ by
      dsimp only [d_mid]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_erase.mp hℓ).1, Nat.cast_zero],
    add_zero]
  dsimp only [d_mid]; simp

/-- Three-part Ostrowski decomposition `N = N' + b_{K₀ - 1} q_{K₀ - 1} + N''` around the index
`K₀ ∈ Finset.Icc 1 K` realizing `GenContFract.trimmedPartQuotSum α K`, bounding the Ostrowski
digit sums of both `N'` and `N''` by `GenContFract.trimmedPartQuotSum α K`. -/
lemma ostrowski_three_part_split {α : ℝ} (hα : Irrational α) {K N K₀ : ℕ}
    (hK₀_mem : K₀ ∈ Finset.Icc 1 K) (hN_lt : N < convDen α K)
    (htrim : GenContFract.trimmedPartQuotSum α K =
      ∑ l ∈ (Finset.Icc 1 K).erase K₀, cfPartQuotNat α l) :
    let N' := ∑ ℓ ∈ Finset.Ico K₀ K, ostrowskiDigit α N ℓ * convDen α ℓ
    let b_top := ostrowskiDigit α N (K₀ - 1)
    let q₀ := convDen α (K₀ - 1)
    let N'' := ∑ ℓ ∈ Finset.range (K₀ - 1), ostrowskiDigit α N ℓ * convDen α ℓ
    N = N' + b_top * q₀ + N'' ∧
      N' < convDen α K ∧
      (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N' ℓ : ℝ)) ≤
        (GenContFract.trimmedPartQuotSum α K : ℝ) ∧
      N'' < convDen α K ∧
      (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α N'' ℓ : ℝ)) ≤
        (GenContFract.trimmedPartQuotSum α K : ℝ) ∧
      (1 ≤ b_top → q₀ < convDen α K ∧
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α q₀ ℓ : ℝ)) = 1) := by
  intro N' b_top q₀ N''
  obtain ⟨hK₀1, hK₀K⟩ := Finset.mem_Icc.mp hK₀_mem
  have hKL : (K : ℕ∞) ≤ cfLength α := by rw [cfLength_eq_top_iff.mpr hα]; exact le_top
  have hadm := isOstrowskiAdmissible_ostrowskiDigit hKL hN_lt
  have hdecomp : N = N' + b_top * q₀ + N'' := by
    rw [← sum_ostrowskiDigit_mul_convDen_eq hKL hN_lt,
      sum_range_eq_add_Ico _ (by omega : K₀ - 1 ≤ K)]
    have h2 : Finset.Ico (K₀ - 1) K = insert (K₀ - 1) (Finset.Ico K₀ K) := by
      ext ℓ; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : K₀ - 1 ∉ Finset.Ico K₀ K := by simp only [Finset.mem_Ico]; omega
    rw [h2, Finset.sum_insert hnot]; dsimp only [N', b_top, q₀, N'']; ring
  have hslice : ∀ (S : Finset ℕ), S ⊆ Finset.range K → K₀ - 1 ∉ S →
      let M := ∑ ℓ ∈ S, ostrowskiDigit α N ℓ * convDen α ℓ
      M < convDen α K ∧
        (∑ ℓ ∈ Finset.range K, (ostrowskiDigit α M ℓ : ℝ)) ≤
          (GenContFract.trimmedPartQuotSum α K : ℝ) := fun S hS_sub hS_not ↦ by
    intro M
    classical
    let d : ℕ → ℕ := fun ℓ ↦ if ℓ ∈ S then ostrowskiDigit α N ℓ else 0
    have hadm_d : IsOstrowskiAdmissible α K d := by
      refine ⟨fun h0 ↦ ?_, fun ℓ hℓ ↦ ?_, fun ℓ hℓ heq ↦ ?_⟩
      · dsimp only [d]; split_ifs
        · exact hadm.1 h0
        · exact one_le_cfPartQuotNat_succ hα 0
      · dsimp only [d]; split_ifs
        · exact hadm.2.1 ℓ hℓ
        · exact Nat.zero_le _
      · dsimp only [d] at heq ⊢
        have ha_pos : 1 ≤ cfPartQuotNat α (ℓ + 2) := one_le_cfPartQuotNat_succ hα (ℓ + 1)
        split_ifs at heq with h1
        · split_ifs with h2
          · exact hadm.2.2 ℓ hℓ heq
          · rfl
        · exfalso; omega
    have hsum_d : ∑ ℓ ∈ Finset.range K, d ℓ * convDen α ℓ = M := by
      have h1 : ∑ ℓ ∈ Finset.range K, d ℓ * convDen α ℓ =
          ∑ ℓ ∈ Finset.range K, if ℓ ∈ S then ostrowskiDigit α N ℓ * convDen α ℓ else 0 :=
        Finset.sum_congr rfl fun ℓ _ ↦ by dsimp only [d]; split_ifs <;> simp
      rw [h1, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hS_sub]
    have hM_lt : M < convDen α K :=
      hsum_d ▸ sum_mul_convDen_lt_of_isOstrowskiAdmissible hadm_d le_rfl
    have huniq := ostrowskiDigit_unique hKL hadm_d hsum_d
    have hsum_dig : ∑ ℓ ∈ Finset.range K, ostrowskiDigit α M ℓ =
        ∑ ℓ ∈ S, ostrowskiDigit α N ℓ := by
      rw [Finset.sum_congr rfl fun ℓ hℓ ↦ (huniq ℓ (Finset.mem_range.mp hℓ)).symm]
      change (∑ ℓ ∈ Finset.range K, if ℓ ∈ S then ostrowskiDigit α N ℓ else 0) = _
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS_sub]
    refine ⟨hM_lt, ?_⟩
    exact_mod_cast (by
      rw [hsum_dig, htrim]
      calc ∑ ℓ ∈ S, ostrowskiDigit α N ℓ
          ≤ ∑ ℓ ∈ S, cfPartQuotNat α (ℓ + 1) :=
            Finset.sum_le_sum fun ℓ hℓ ↦ hadm.2.1 ℓ (Finset.mem_range.mp (hS_sub hℓ))
        _ = ∑ l ∈ S.image (· + 1), cfPartQuotNat α l :=
            (Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h).symm
        _ ≤ ∑ l ∈ (Finset.Icc 1 K).erase K₀, cfPartQuotNat α l :=
            Finset.sum_le_sum_of_subset fun l hl ↦ by
              obtain ⟨ℓ, hℓS, rfl⟩ := Finset.mem_image.mp hl
              have hℓK : ℓ < K := Finset.mem_range.mp (hS_sub hℓS)
              refine Finset.mem_erase.mpr ⟨?_, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
              intro heq; exact hS_not (by convert hℓS using 1; omega))
  have hhi := hslice (Finset.Ico K₀ K)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hℓ).2)
    (by simp only [Finset.mem_Ico]; omega)
  have hlo := hslice (Finset.range (K₀ - 1))
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have h := Finset.mem_range.mp hℓ; omega))
    (by simp only [Finset.mem_range]; omega)
  exact ⟨hdecomp, hhi.1, hhi.2, hlo.1, hlo.2, ostrowskiDigit_convDen_pred hα hK₀_mem hN_lt⟩

end OstrowskiSplitAndClearance

end Papers.arxiv_2303_15992

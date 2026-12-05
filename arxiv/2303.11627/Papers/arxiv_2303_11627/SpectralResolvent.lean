module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, "Schatten-von Neumann
   classes with more subtle asymptotics than one of the power type", arXiv:2303.11627v1,
   https://arxiv.org/abs/2303.11627. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.QuasiSchatten
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_11627.Defs

import PaperLib.Analysis.Complex.HadamardFactorization.Factorization
import PaperLib.Analysis.Fredholm.EssentialSpectralRadius
import PaperLib.Analysis.Fredholm.OuterSpectralSplitting
import PaperLib.Analysis.FredholmDeterminant.Basic
import PaperLib.Analysis.FredholmDeterminant.Perturbation
import PaperLib.Analysis.FredholmDeterminant.SingularValueBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Complex.GrowthOrder
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Resolvent Bounds and Quasinilpotent Sectorial Rigidity

Sectorial and Neumann resolvent estimates (Lemma 6), quasinilpotent sectorial rigidity, and
infinite eigenvalue enumeration for `arXiv:2303.11627v1`, proved under standard Lean axioms on
canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Main declarations

- `norm_sub_mem_closedSector_ge`, `isUnit_one_sub_smul_of_inv_notMem_spectrum`,
  `isUnit_one_sub_smul_and_norm_ringInverse_le`, `isUnit_one_sub_smul_of_norm_lt_inv`,
  `norm_le_of_mem_spectrum`.
- `tprod_one_add_mul_le_exp_rpow`, `spectrum_pow_subset_singleton_zero`,
  `quasinilpotent_sectorial_eq_zero`, `infinite_spectrum_of_memSchattenStar_sectorial`,
  `tendsto_norm_zero_of_inj_mem_spectrum`, `exists_isEigenvalueEnum_of_infinite_compact`.

## Source correspondence

`main.tex` (`arXiv:2303.11627v1`, compiled lines 1--1487):
- Section 3.3 (line 480): `infinite_spectrum_of_memSchattenStar_sectorial`,
  `exists_isEigenvalueEnum_of_infinite_compact`.
- Section 3.5 (lines 1079--1082, Lemma 6): `norm_sub_mem_closedSector_ge`,
  `isUnit_one_sub_smul_and_norm_ringInverse_le`.

## Formalization Notes

None.
-/

open scoped InnerProductSpace NNReal ENNReal BigOperators
open Bornology Complex Filter MeasureTheory Set Topology

namespace Papers.arxiv_2303_11627

public section

/-! ### 1. Lemma 6: Resolvent bounds outside the sector and inside the spectral radius -/

private lemma clm_ringInverse_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : E →L[ℂ] E} (hA : IsUnit A) (y : E) : A (Ring.inverse A y) = y := by
  rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A hA, one_apply_eq_self]

private lemma clm_norm_one_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ‖(1 : E →L[ℂ] E)‖ ≤ 1 := by
  rw [ContinuousLinearMap.one_def]
  exact ContinuousLinearMap.norm_id_le

private lemma abs_arg_inv (z : ℂ) : |(z⁻¹).arg| = |z.arg| := by
  rw [Complex.arg_inv]; split_ifs <;> simp [*]

/-- Distance from a point `z ≠ 0` with `θ + ε ≤ |z.arg|` to `Complex.closedSector θ`
(`0 ≤ θ < π/2`, `0 < ε`, `θ + ε < π/2`) is bounded below by `‖z‖ * Real.sin ε`. -/
theorem norm_sub_mem_closedSector_ge {θ ε : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < Real.pi / 2)
    (hε0 : 0 < ε) (hθε : θ + ε < Real.pi / 2) {z w : ℂ} (hz0 : z ≠ 0)
    (harg : θ + ε ≤ |z.arg|) (hw : w ∈ Complex.closedSector θ) : ‖z‖ * Real.sin ε ≤ ‖z - w‖ := by
  obtain ⟨hw_re, hw_im⟩ := (mem_closedSector_iff_tan hθ0 hθ).mp hw
  have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ⟩
  have hsin_nn : 0 ≤ Real.sin |z.arg| :=
    Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg _) (Complex.abs_arg_le_pi z)
  have hsin_abs : |z.im| = ‖z‖ * Real.sin |z.arg| := by
    rw [← Complex.norm_mul_sin_arg z, abs_mul, abs_of_nonneg hz_pos.le]; congr 1
    rcases le_total 0 z.arg with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by rwa [abs_of_nonneg h] at hsin_nn)]
    · rw [abs_of_nonpos h] at hsin_nn ⊢
      rw [← abs_neg (Real.sin z.arg), ← Real.sin_neg, abs_of_nonneg hsin_nn]
  have hre : z.re = ‖z‖ * Real.cos |z.arg| := by rw [← Complex.norm_mul_cos_arg z, Real.cos_abs]
  have hw_im_cos : |w.im| * Real.cos θ ≤ w.re * Real.sin θ := by
    rw [Real.tan_eq_sin_div_cos, div_mul_eq_mul_div, le_div_iff₀ hcosθ] at hw_im; linarith
  have hnorm_sq (u : ℂ) : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rcases le_or_gt |z.arg| (Real.pi / 2 + θ) with hle | _hgt
  · let sgn : ℝ := if 0 ≤ z.im then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    have hsgn_im : sgn * z.im = |z.im| := by
      dsimp [sgn]; split_ifs with h
      · exact (one_mul _).trans (abs_of_nonneg h).symm
      · exact (neg_one_mul _).trans (abs_of_neg (not_le.mp h)).symm
    have hz_proj : z.re * (-Real.sin θ) + z.im * (sgn * Real.cos θ) =
        ‖z‖ * Real.sin (|z.arg| - θ) := by
      rw [mul_neg, ← mul_assoc, mul_comm z.im sgn, hsgn_im, hre, hsin_abs, Real.sin_sub]; ring
    have hsin_le := Real.monotoneOn_sin ⟨by linarith [Real.pi_pos], by linarith⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith : ε ≤ |z.arg| - θ)
    have hw_bd : w.im * (sgn * Real.cos θ) ≤ |w.im| * Real.cos θ :=
      (le_abs_self _).trans_eq (by rw [abs_mul, abs_mul, hsgn_abs, one_mul, abs_of_pos hcosθ])
    have hproj : ‖z‖ * Real.sin ε ≤
        (z - w).re * (-Real.sin θ) + (z - w).im * (sgn * Real.cos θ) := by
      have := mul_le_mul_of_nonneg_left hsin_le hz_pos.le
      simp only [Complex.sub_re, Complex.sub_im]; linarith
    have hunit_vec : (-Real.sin θ) ^ 2 + (sgn * Real.cos θ) ^ 2 = 1 := by
      linear_combination (Real.cos θ ^ 2) * hsgn_sq + Real.sin_sq_add_cos_sq θ
    have hcs : ((z - w).re * (-Real.sin θ) + (z - w).im * (sgn * Real.cos θ)) ^ 2 ≤
        ‖z - w‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg ((z - w).re * (sgn * Real.cos θ) -
        (z - w).im * (-Real.sin θ)), hunit_vec]
    exact hproj.trans (abs_le_of_sq_le_sq' hcs (norm_nonneg _)).2
  · have hz_ang : z.re * Real.cos θ + |z.im| * Real.sin θ ≤ 0 := by
      rw [show z.re * Real.cos θ + |z.im| * Real.sin θ = ‖z‖ * Real.cos (|z.arg| - θ) by
        rw [hre, hsin_abs, Real.cos_sub]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos hz_pos.le (Real.cos_nonpos_of_pi_div_two_le_of_le
        (by linarith : Real.pi / 2 ≤ |z.arg| - θ) (by linarith [Complex.abs_arg_le_pi z]))
    have hdot : z.re * w.re + z.im * w.im ≤ 0 := nonpos_of_mul_nonpos_left (by
      linarith [mul_le_mul_of_nonneg_right ((le_abs_self (z.im * w.im)).trans_eq (abs_mul _ _))
        hcosθ.le, mul_le_mul_of_nonneg_left hw_im_cos (abs_nonneg z.im),
        mul_nonpos_of_nonpos_of_nonneg hz_ang hw_re]) hcosθ
    have hsq : ‖z‖ ^ 2 ≤ ‖z - w‖ ^ 2 := by
      rw [hnorm_sq (z - w), hnorm_sq z, Complex.sub_re, Complex.sub_im]
      nlinarith [sq_nonneg w.re, sq_nonneg w.im]
    exact (mul_le_mul_of_nonneg_left (Real.sin_le_one ε) hz_pos.le).trans
      (by simpa using le_of_sq_le_sq hsq (norm_nonneg _))

private lemma isUnit_one_sub_smul_of_isUnit_sub {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : E →L[ℂ] E} {z : ℂ} (hz0 : z ≠ 0)
    (hu : IsUnit (z⁻¹ • (1 : E →L[ℂ] E) - S)) : IsUnit (1 - z • S) := by
  rw [show 1 - z • S = z • (z⁻¹ • (1 : E →L[ℂ] E) - S) by
    ext x; simp [smul_sub, smul_smul, mul_inv_cancel₀ hz0]]
  exact (isUnit_smul_iff (Units.mk0 z hz0) _).mpr hu

/-- Invertibility of `1 - z • S` whenever `z = 0` or `z⁻¹ ∉ spectrum ℂ S`. -/
theorem isUnit_one_sub_smul_of_inv_notMem_spectrum {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : E →L[ℂ] E} {z : ℂ} (hz : z = 0 ∨ z⁻¹ ∉ spectrum ℂ S) :
    IsUnit (1 - z • S) := by
  rcases hz with rfl | hinv; · simp
  by_cases hz0 : z = 0; · simp [hz0]
  rw [spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one] at hinv
  exact isUnit_one_sub_smul_of_isUnit_sub hz0 hinv

/-- **Lemma 6 (sectorial resolvent bound)**: if `IsSectorialCLM B θ` on a complex Hilbert space
`H`, `0 < ε`, `θ + ε < π/2`, and either `z = 0` or `θ + ε ≤ |z.arg|`, then `1 - z • B` is
invertible and `‖Ring.inverse (1 - z • B)‖ ≤ (Real.sin ε)⁻¹`. -/
theorem isUnit_one_sub_smul_and_norm_ringInverse_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ ε : ℝ}
    (hB : IsSectorialCLM B θ) (hε0 : 0 < ε) (hθε : θ + ε < Real.pi / 2) {z : ℂ}
    (hz : z = 0 ∨ θ + ε ≤ |z.arg|) :
    IsUnit (1 - z • B) ∧ ‖Ring.inverse (1 - z • B)‖ ≤ (Real.sin ε)⁻¹ := by
  obtain ⟨hB0, hB_lt, hB_nr⟩ := isSectorialCLM_iff.mp hB
  have hsin : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith [Real.pi_pos])
  rcases hz with rfl | harg
  · exact ⟨by simp, by simpa [Ring.inverse_one] using
      clm_norm_one_le.trans ((one_le_inv₀ hsin).mpr (Real.sin_le_one ε))⟩
  · have hz0 : z ≠ 0 := by rintro rfl; simp only [Complex.arg_zero, abs_zero] at harg; linarith
    have hinv_ne : z⁻¹ ≠ 0 := inv_ne_zero hz0
    let A : H →L[ℂ] H := z⁻¹ • (1 : H →L[ℂ] H) - B
    have hinner_lb (x : H) : ‖x‖ ^ 2 * (‖z⁻¹‖ * Real.sin ε) ≤ ‖⟪A x, x⟫_ℂ‖ := by
      by_cases hx : x = 0; · simp [hx]
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      let u : H := ((‖x‖⁻¹ : ℝ) : ℂ) • x
      have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hxpos.ne']
      have hdist := norm_sub_mem_closedSector_ge hB0 hB_lt hε0 hθε hinv_ne (by rwa [abs_arg_inv])
        (hB_nr (ContinuousLinearMap.inner_apply_self_mem_numericalRange B hu))
      have hscale : ⟪A x, x⟫_ℂ = ((‖x‖ ^ 2 : ℝ) : ℂ) * ⟪A u, u⟫_ℂ := by
        conv_lhs => rw [show x = (‖x‖ : ℂ) • u by simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']]
        simp only [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; push_cast
        ring
      rw [hscale, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        ← inner_conj_symm (A u) u, RCLike.norm_conj, show ⟪u, A u⟫_ℂ = z⁻¹ - ⟪u, B u⟫_ℂ by
          simp [A, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]]
      exact mul_le_mul_of_nonneg_left hdist (sq_nonneg _)
    let c : ℝ≥0 := ⟨‖z⁻¹‖ * Real.sin ε, mul_nonneg (norm_nonneg _) hsin.le⟩
    have hc : 0 < c := mul_pos (norm_pos_iff.mpr hinv_ne) hsin
    have h1zB : 1 - z • B = z • A := by ext x; simp [A, smul_sub, smul_smul, mul_inv_cancel₀ hz0]
    have hunit : IsUnit (1 - z • B) := isUnit_one_sub_smul_of_isUnit_sub hz0
      (ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map A hc hinner_lb)
    refine ⟨hunit, ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hsin.le) fun y ↦ ?_⟩
    let x := Ring.inverse (1 - z • B) y; have hxy := clm_ringInverse_apply hunit y
    have hzz : ‖z‖ * ‖z⁻¹‖ = 1 := by rw [norm_inv, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz0)]
    have hx_le : ‖x‖ ^ 2 * Real.sin ε ≤ ‖z‖ * ‖⟪A x, x⟫_ℂ‖ :=
      (le_of_eq (by linear_combination -(‖x‖ ^ 2 * Real.sin ε) * hzz :
        ‖x‖ ^ 2 * Real.sin ε = ‖z‖ * (‖x‖ ^ 2 * (‖z⁻¹‖ * Real.sin ε)))).trans
        (mul_le_mul_of_nonneg_left (hinner_lb x) (norm_nonneg z))
    have hcs_x : ‖z‖ * ‖⟪A x, x⟫_ℂ‖ ≤ ‖y‖ * ‖x‖ := by
      have hzx : z • A x = y := by
        have h := congrArg (fun M : H →L[ℂ] H ↦ M x) h1zB
        simp only [smul_apply] at h; exact h.symm.trans hxy
      calc ‖z‖ * ‖⟪A x, x⟫_ℂ‖ ≤ ‖z‖ * (‖A x‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg z)
        _ = ‖y‖ * ‖x‖ := by rw [← mul_assoc, ← norm_smul, hzx]
    by_cases hx0 : x = 0
    · rw [show Ring.inverse (1 - z • B) y = x from rfl, hx0, norm_zero]; positivity
    · rw [inv_mul_eq_div, le_div_iff₀' hsin]
      exact le_of_mul_le_mul_right (by linarith [hx_le.trans hcs_x]) (norm_pos_iff.mpr hx0)

/-- Neumann-series invertibility and norm bound for `1 - z • B` when `‖z‖ * ‖B‖ < 1`. -/
theorem isUnit_one_sub_smul_of_norm_lt_inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {z : ℂ} (hz : ‖z‖ * ‖B‖ < 1) :
    IsUnit (1 - z • B) ∧ ‖Ring.inverse (1 - z • B)‖ ≤ (1 - ‖z‖ * ‖B‖)⁻¹ := by
  have hunit : IsUnit (1 - z • B) :=
    isUnit_one_sub_of_norm_lt_one ((norm_smul_le z B).trans_lt hz)
  have hmul := Ring.mul_inverse_cancel (1 - z • B) hunit
  rw [sub_mul, one_mul, sub_eq_iff_eq_add] at hmul
  have hle : ‖Ring.inverse (1 - z • B)‖ ≤ 1 + (‖z‖ * ‖B‖) * ‖Ring.inverse (1 - z • B)‖ := by
    calc ‖Ring.inverse (1 - z • B)‖
        = ‖1 + (z • B) * Ring.inverse (1 - z • B)‖ := by rw [← hmul]
      _ ≤ ‖(1 : H →L[ℂ] H)‖ + ‖(z • B) * Ring.inverse (1 - z • B)‖ := norm_add_le _ _
      _ ≤ 1 + ‖z • B‖ * ‖Ring.inverse (1 - z • B)‖ :=
          add_le_add clm_norm_one_le (ContinuousLinearMap.opNorm_comp_le _ _)
      _ ≤ 1 + (‖z‖ * ‖B‖) * ‖Ring.inverse (1 - z • B)‖ := by gcongr; exact norm_smul_le z B
  exact ⟨hunit, by rw [inv_eq_one_div, le_div_iff₀' (sub_pos.mpr hz)]; linarith⟩

/-- Spectral radius bound: every spectral point `μ ∈ spectrum ℂ B` satisfies `‖μ‖ ≤ ‖B‖`. -/
theorem norm_le_of_mem_spectrum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {B : H →L[ℂ] H} {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : ‖μ‖ ≤ ‖B‖ := by
  by_contra! hlt
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hlt; linarith [norm_nonneg B]
  have hu := (isUnit_one_sub_smul_of_norm_lt_inv
    (by rwa [norm_inv, inv_mul_lt_iff₀ (norm_pos_iff.mpr hμ0), mul_one] : ‖μ⁻¹‖ * ‖B‖ < 1)).1
  have hmul : μ • (1 - μ⁻¹ • B) = μ • (1 : H →L[ℂ] H) - B := by
    ext x; simp [smul_sub, smul_smul, mul_inv_cancel₀ hμ0]
  exact (spectrum.mem_iff.mp hμ) <| by
    rw [Algebra.algebraMap_eq_smul_one, ← hmul]; exact (isUnit_smul_iff (Units.mk0 μ hμ0) _).mpr hu

/-! ### 2. Quasinilpotent sectorial rigidity & infinite eigenvalue enumeration -/

/-- Infinite product bound `∏' n, (1 + r * s n) ≤ exp (γ⁻¹ * (∑' n, (s n)^γ) * r^γ)` for
`0 < γ ≤ 1`. -/
theorem tprod_one_add_mul_le_exp_rpow {γ r : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) (hr : 0 ≤ r)
    {s : ℕ → ℝ≥0} (hs : Summable fun n ↦ (s n : ℝ) ^ γ) :
    ∏' n : ℕ, (1 + r * (s n : ℝ)) ≤ Real.exp (γ⁻¹ * (∑' n : ℕ, (s n : ℝ) ^ γ) * r ^ γ) := by
  have hpos (n : ℕ) : 0 < (1 : ℝ) + r * (s n : ℝ) := by positivity
  have hlog_bd (n : ℕ) : 0 ≤ Real.log (1 + r * (s n : ℝ)) ∧
      Real.log (1 + r * (s n : ℝ)) ≤ γ⁻¹ * r ^ γ * (s n : ℝ) ^ γ := by
    refine ⟨Real.log_nonneg (by linarith [mul_nonneg hr (s n).coe_nonneg]), ?_⟩
    have h1 : Real.log (1 + r * (s n : ℝ)) = γ⁻¹ * Real.log ((1 + r * (s n : ℝ)) ^ γ) := by
      rw [Real.log_rpow (hpos n), inv_mul_cancel_left₀ hγ0.ne']
    have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (hpos n) γ)
    have h3 : (1 + r * (s n : ℝ)) ^ γ ≤ 1 + (r * (s n : ℝ)) ^ γ := by
      simpa using Real.rpow_add_le_add_rpow zero_le_one (mul_nonneg hr (s n).coe_nonneg) hγ0.le hγ1
    rw [h1, mul_assoc (γ⁻¹), ← Real.mul_rpow hr (s n).coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hγ0.le)
  have hlog_sum := (hs.mul_left _).of_nonneg_of_le (fun n ↦ (hlog_bd n).1) fun n ↦ (hlog_bd n).2
  rw [← Real.rexp_tsum_eq_tprod hpos hlog_sum]; refine Real.exp_le_exp.mpr ?_
  calc ∑' n : ℕ, Real.log (1 + r * (s n : ℝ))
      ≤ ∑' n : ℕ, (γ⁻¹ * r ^ γ) * (s n : ℝ) ^ γ :=
        hlog_sum.tsum_le_tsum (fun n ↦ (hlog_bd n).2) (hs.mul_left _)
    _ = γ⁻¹ * (∑' n : ℕ, (s n : ℝ) ^ γ) * r ^ γ := by rw [tsum_mul_left]; ring

/-- If `spectrum ℂ T ⊆ {0}` and `0 < p`, then `spectrum ℂ (T ^ p) ⊆ {0}`. -/
theorem spectrum_pow_subset_singleton_zero {A : Type*} [Ring A] [Algebra ℂ A] {T : A}
    (hT : spectrum ℂ T ⊆ {0}) {p : ℕ} (hp : 0 < p) : spectrum ℂ (T ^ p) ⊆ {0} := by
  rw [spectrum.map_pow_of_pos T hp]; rintro _ ⟨μ, hμ, rfl⟩
  simp [show μ = 0 by simpa using hT hμ, hp.ne']

/-- **Quasinilpotent sectorial rigidity**: a sectorial operator `T` with semi-angle
`θ < π / (2 * α)` belonging to `MemSchatten (α + ε)` for every `ε > 0` whose spectrum is
contained in `{0}` must be zero. -/
theorem quasinilpotent_sectorial_eq_zero {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {T : K →L[ℂ] K} {θ α : ℝ}
    (hTs : IsSectorialCLM T θ) (hTq : spectrum ℂ T ⊆ {0})
    (hα : 0 < α) (hθα : θ < Real.pi / (2 * α))
    (hTm : ∀ ε : ℝ, 0 < ε → T.MemSchatten (α + ε)) : T = 0 := by
  obtain ⟨hT0, hT_lt, _⟩ := isSectorialCLM_iff.mp hTs; let m : ℕ := ⌊α⌋₊
  let U : ℝ := if θ ≤ 0 then (m : ℝ) + 1 else min ((m : ℝ) + 1) (Real.pi / (2 * θ))
  have hα_lt_U : α < U := by
    dsimp [U]; split_ifs with h
    · exact Nat.lt_floor_add_one α
    · have := not_le.mp h; exact lt_min (Nat.lt_floor_add_one α)
        (by rw [lt_div_iff₀ (by positivity)] at hθα ⊢; linarith)
  let α' : ℝ := (α + U) / 2
  have hα_lt_α' : α < α' := by dsimp [α']; linarith
  have hα'_lt_U : α' < U := by dsimp [α']; linarith
  have hα'_pos : 0 < α' := hα.trans hα_lt_α'
  have hα'_lt : α' < (m : ℝ) + 1 :=
    hα'_lt_U.trans_le (by dsimp [U]; split_ifs <;> [exact le_rfl; exact min_le_left _ _])
  have hθα' : θ < Real.pi / (2 * α') := by
    rcases le_or_gt θ 0 with hθ | hθ; · exact hθ.trans_lt (div_pos Real.pi_pos (by positivity))
    have h1 : α' < Real.pi / (2 * θ) := hα'_lt_U.trans_le (by simp [U, not_le.mpr hθ])
    rw [lt_div_iff₀ (by positivity)] at h1 ⊢; linarith
  let δ : ℝ := (min (Real.pi / 2) (Real.pi / (2 * α')) - θ) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (lt_min hT_lt hθα')); let φ : ℝ := θ + δ
  have hφ_M : φ < min (Real.pi / 2) (Real.pi / (2 * α')) := by
    have := lt_min hT_lt hθα'; dsimp [φ, δ]; linarith
  have hφ_pi2 : φ < Real.pi / 2 := hφ_M.trans_le (min_le_left _ _)
  let A : K →L[ℂ] K := T ^ (m + 1); let γ : ℝ := α' / ((m : ℝ) + 1)
  have hγ_pos : 0 < γ := div_pos hα'_pos (by positivity)
  have hγ_lt : γ < 1 := (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr hα'_lt
  have hT_sch : T.MemSchatten α' := by
    simpa [add_sub_cancel] using hTm (α' - α) (sub_pos.mpr hα_lt_α')
  have hA_tc := ContinuousLinearMap.nuclearENorm_pow_lt_top_of_memSchatten hT_sch hα'_lt.le
  have hA_sch := ContinuousLinearMap.memSchatten_pow_of_memSchatten hT_sch m
  let f : ℂ → ℂ := fun z ↦ ((-z) • A).fredholmDet
  have hunit_inv {S : K →L[ℂ] K} (hSq : spectrum ℂ S ⊆ {0}) (z : ℂ) : IsUnit (1 - z • S) :=
    isUnit_one_sub_smul_of_inv_notMem_spectrum <|
      if hz : z = 0 then Or.inl hz else Or.inr fun hm ↦ (inv_ne_zero hz) (by simpa using hSq hm)
  have hunit_A := hunit_inv (spectrum_pow_subset_singleton_zero hTq (Nat.succ_pos m))
  have hunit_T := hunit_inv hTq
  have hf_ne0 (z : ℂ) : f z ≠ 0 := by
    have htc : ((-z) • A).nuclearENorm < ∞ :=
      (ContinuousLinearMap.nuclearENorm_smul (-z) A).symm ▸ ENNReal.mul_lt_top eNorm_lt_top hA_tc
    dsimp only [f]; rw [← ContinuousLinearMap.isUnit_one_add_iff_fredholmDet_ne_zero htc]
    simpa [sub_eq_add_neg, neg_smul] using hunit_A z
  let C_γ : ℝ := γ⁻¹ * ∑' n : ℕ, (A.singularValue n : ℝ) ^ γ
  have hf_ord : TauCeti.OrderLE f γ := TauCeti.orderLE_def.mpr fun B hB ↦
    (Asymptotics.IsBigO.of_bound 1 <| Eventually.of_forall fun z ↦ by
      dsimp only [f]; rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact (ContinuousLinearMap.norm_fredholmDet_neg_smul_le_tprod hA_tc z).trans
        (tprod_one_add_mul_le_exp_rpow hγ_pos hγ_lt.le (norm_nonneg z) hA_sch.summable)).trans
      (TauCeti.isBigO_exp_mul_norm_rpow C_γ hB)
  obtain ⟨P, hP_deg, hP_eq⟩ := Complex.exists_eq_cexp_polynomial_of_orderLE_ne_zero hγ_pos.le
    (ContinuousLinearMap.differentiable_fredholmDet_neg_smul hA_tc) hf_ord hf_ne0
  have hf_eq_one (z : ℂ) : f z = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero
      (Nat.le_zero.mp (hP_deg.trans (Nat.floor_eq_zero.mpr hγ_lt).le))] at hP_eq
    have h0 := hP_eq 0
    simp only [neg_zero, zero_smul, ContinuousLinearMap.fredholmDet_zero, Polynomial.eval_C] at h0
    dsimp only [f]; rw [hP_eq z, Polynomial.eval_C, ← h0]
  let Sm (z : ℂ) : K →L[ℂ] K := ∑ k ∈ Finset.range (m + 1), (z • T) ^ k
  have h8a (z : ℂ) : (1 - z • T) * Sm z = 1 - z ^ (m + 1) • A := by
    have hid := congrArg Neg.neg (mul_geom_sum (z • T) (m + 1))
    rw [← neg_mul, neg_sub] at hid; simpa [Sm, A, smul_pow] using hid
  have hres_le (z : ℂ) : ‖Ring.inverse (1 - z • T)‖ ≤
      ((m : ℝ) + 1) * (1 + ‖z‖ * ‖T‖) ^ m * Real.exp (C_γ * ‖z‖ ^ α') := by
    obtain ⟨uA, huA⟩ := hunit_A (z ^ (m + 1))
    have hinv_T : Ring.inverse (1 - z • T) = Sm z * (↑(uA⁻¹) : K →L[ℂ] K) := by
      have hmul : (1 - z • T) * (Sm z * (↑(uA⁻¹) : K →L[ℂ] K)) = 1 := by
        rw [← mul_assoc, h8a z, ← huA]; exact uA.mul_inv
      simpa [← mul_assoc, Ring.inverse_mul_cancel _ (hunit_T z)] using
        (congrArg (fun M : K →L[ℂ] K ↦ Ring.inverse (1 - z • T) * M) hmul).symm
    have hdet_inv := ContinuousLinearMap.norm_fredholmDet_mul_inv_le_tprod hA_tc
      (z ^ (m + 1)) uA huA
    rw [show ‖((- (z ^ (m + 1))) • A).fredholmDet‖ = 1 by
      have := hf_eq_one (z ^ (m + 1)); dsimp only [f] at this; rw [this, norm_one], one_mul]
      at hdet_inv
    have hrpow : ‖z ^ (m + 1)‖ ^ γ = ‖z‖ ^ α' := by
      rw [norm_pow, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg z)]
      congr 1; dsimp [γ]; push_cast; exact mul_div_cancel₀ _ (by positivity)
    have hprod_le := hrpow ▸ tprod_one_add_mul_le_exp_rpow hγ_pos hγ_lt.le
      (norm_nonneg (z ^ (m + 1))) hA_sch.summable
    have hSm_le : ‖Sm z‖ ≤ ((m : ℝ) + 1) * (1 + ‖z‖ * ‖T‖) ^ m := by
      have hbase : 1 ≤ 1 + ‖z‖ * ‖T‖ := le_add_of_nonneg_right (by positivity)
      calc ‖Sm z‖ ≤ ∑ k ∈ Finset.range (m + 1), ‖(z • T) ^ k‖ := norm_sum_le _ _
        _ ≤ ∑ _k ∈ Finset.range (m + 1), (1 + ‖z‖ * ‖T‖) ^ m := Finset.sum_le_sum fun k hk ↦ by
            rcases Nat.eq_zero_or_pos k with rfl | hk0
            · simpa using clm_norm_one_le.trans (one_le_pow₀ hbase)
            · exact ((norm_pow_le' _ hk0).trans (pow_le_pow_left₀ (norm_nonneg _)
                ((norm_smul_le z T).trans (le_add_of_nonneg_left zero_le_one)) k)).trans
                (pow_le_pow_right₀ hbase (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
        _ = ((m : ℝ) + 1) * (1 + ‖z‖ * ‖T‖) ^ m := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hinv_T]; exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hSm_le (hdet_inv.trans hprod_le) (norm_nonneg _) (by positivity))
  let g : ℂ → K →L[ℂ] K := fun w ↦ Ring.inverse (1 - Complex.exp w • T)
  have hg_diff : Differentiable ℂ g := (Differentiable.sub (differentiable_const _)
    (Complex.differentiable_exp.smul_const T)).inverse fun w ↦ hunit_T (Complex.exp w)
  let C₀ : ℝ := ((m : ℝ) + 1) * (2 * max 1 ‖T‖) ^ m; let B₀ : ℝ := (m : ℝ) / α' + C_γ
  have hg_bd (w : ℂ) : ‖g w‖ ≤ C₀ * Real.exp (B₀ * Real.exp (α' * |w.re|)) := by
    have hnw := (Complex.norm_exp w).le.trans (Real.exp_le_exp.mpr (le_abs_self w.re))
    have h1nw : 1 + ‖Complex.exp w‖ * ‖T‖ ≤ (2 * max 1 ‖T‖) * Real.exp |w.re| := by
      have hexp1 : 1 ≤ Real.exp |w.re| := Real.one_le_exp (abs_nonneg w.re)
      nlinarith [mul_le_mul hnw (le_max_right 1 ‖T‖) (norm_nonneg T) (by positivity),
        le_mul_of_one_le_left (by positivity) (le_max_left 1 ‖T‖)]
    have hpow_le : (1 + ‖Complex.exp w‖ * ‖T‖) ^ m ≤
        (2 * max 1 ‖T‖) ^ m * Real.exp (m * |w.re|) :=
      (pow_le_pow_left₀ (by positivity) h1nw m).trans_eq (by rw [mul_pow, ← Real.exp_nat_mul])
    have hrpow_le : ‖Complex.exp w‖ ^ α' ≤ Real.exp (α' * |w.re|) :=
      (Real.rpow_le_rpow (norm_nonneg _) hnw hα'_pos.le).trans_eq
        (by rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring)
    have hm_le : (m : ℝ) * |w.re| ≤ ((m : ℝ) / α') * Real.exp (α' * |w.re|) := by
      have hlin : α' * |w.re| ≤ Real.exp (α' * |w.re|) := by
        linarith [Real.add_one_le_exp (α' * |w.re|)]
      calc (m : ℝ) * |w.re| = ((m : ℝ) / α') * (α' * |w.re|) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hlin (by positivity)
    calc ‖g w‖ ≤ ((m : ℝ) + 1) * (1 + ‖Complex.exp w‖ * ‖T‖) ^ m *
            Real.exp (C_γ * ‖Complex.exp w‖ ^ α') := hres_le (Complex.exp w)
      _ ≤ ((m : ℝ) + 1) * ((2 * max 1 ‖T‖) ^ m * Real.exp (m * |w.re|)) *
            Real.exp (C_γ * Real.exp (α' * |w.re|)) := by gcongr
      _ = C₀ * Real.exp ((m : ℝ) * |w.re| + C_γ * Real.exp (α' * |w.re|)) := by
          dsimp [C₀]; rw [Real.exp_add]; ring
      _ ≤ C₀ * Real.exp (B₀ * Real.exp (α' * |w.re|)) := by dsimp [B₀]; gcongr; linarith
  have hg_bigO : ∃ c < Real.pi / (φ - (-φ)), ∃ B,
      g =O[comap (_root_.abs ∘ Complex.re) atTop ⊓ 𝓟 (Complex.im ⁻¹' Ioo (-φ) φ)]
        fun z ↦ Real.exp (B * Real.exp (c * |z.re|)) := by
    refine ⟨α', ?_, B₀, Asymptotics.IsBigO.of_bound C₀ <| Eventually.of_forall fun w ↦ by
      simpa [Real.norm_of_nonneg (Real.exp_pos _).le] using hg_bd w⟩
    rw [show φ - (-φ) = 2 * φ by ring, lt_div_iff₀ (by positivity)]
    have hlt := mul_lt_mul_of_pos_right
      (hφ_M.trans_le (min_le_right _ _)) (by positivity : 0 < 2 * α')
    rw [div_mul_cancel₀ _ (by positivity)] at hlt; linarith
  have hbd_line (sgn : ℝ) (hsgn : sgn = -1 ∨ sgn = 1) (w : ℂ) (hw : w.im = sgn * φ) :
      ‖g w‖ ≤ (Real.sin δ)⁻¹ := by
    have harg : |(Complex.exp w).arg| = φ := by
      have hφ0 : 0 ≤ φ := add_nonneg hT0 hδ.le
      rw [Complex.arg_exp w, hw, (toIocMod_eq_self Real.two_pi_pos).mpr
        (by rcases hsgn with rfl | rfl <;> constructor <;> linarith [Real.pi_pos, hφ_pi2])]
      rcases hsgn with rfl | rfl <;> simp [abs_of_nonneg hφ0]
    exact (isUnit_one_sub_smul_and_norm_ringInverse_le hTs hδ hφ_pi2 (Or.inr harg.ge)).2
  have hbound_all (z : ℂ) : ‖Ring.inverse (1 - z • T)‖ ≤ (Real.sin δ)⁻¹ := by
    by_cases hz : z = 0
    · exact (isUnit_one_sub_smul_and_norm_ringInverse_le hTs hδ hφ_pi2 (Or.inl hz)).2
    rcases le_or_gt φ |z.arg| with hle | hlt
    · exact (isUnit_one_sub_smul_and_norm_ringInverse_le hTs hδ hφ_pi2 (Or.inr hle)).2
    · have hpl := PhragmenLindelof.horizontal_strip (a := -φ) (b := φ) (C := (Real.sin δ)⁻¹)
        (f := g) (z := Complex.log z) hg_diff.diffContOnCl hg_bigO
        (fun w hw ↦ hbd_line (-1) (Or.inl rfl) w (by simpa using hw))
        (fun w hw ↦ hbd_line 1 (Or.inr rfl) w (by simpa using hw))
        (by rw [Complex.log_im]; linarith [(abs_lt.mp hlt).1])
        (by rw [Complex.log_im]; linarith [(abs_lt.mp hlt).2])
      dsimp only [g] at hpl; rwa [Complex.exp_log hz] at hpl
  have hconst := ((Differentiable.sub (differentiable_const _)
    (differentiable_id.smul_const T)).inverse hunit_T).apply_eq_apply_of_bounded
    (isBounded_iff_forall_norm_le.mpr
      ⟨(Real.sin δ)⁻¹, by rintro _ ⟨z, rfl⟩; exact hbound_all z⟩) 1 0
  simp only [Pi.sub_apply, one_smul, zero_smul, sub_zero, Ring.inverse_one] at hconst
  have h1T : 1 - T = 1 := by
    have hm := Ring.mul_inverse_cancel (1 - T) (by simpa using hunit_T 1)
    rwa [hconst, mul_one] at hm
  simpa using congrArg (fun M : K →L[ℂ] K ↦ 1 - M) h1T

/-- **Infinitude of nonzero eigenvalues**: a compact sectorial operator `B` in `MemSchattenStar α`
with `θ < π / (2 * α)` has infinitely many nonzero spectral points. -/
theorem infinite_spectrum_of_memSchattenStar_sectorial {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} {θ α : ℝ}
    (hBs : IsSectorialCLM B θ) (hα : 0 < α) (hθα : θ < Real.pi / (2 * α))
    (hBm : MemSchattenStar α B) : (spectrum ℂ B \ {0}).Infinite := by
  classical
  have hBc := hBm.isCompactOperator; by_contra hnot; have hfin := Set.not_infinite.mp hnot
  let ρ : ℝ := if hne : (spectrum ℂ B \ {0}).Nonempty then
      (hfin.toFinset.image norm).min' (by simpa [Set.Nonempty] using hne) / 2 else 1
  have hρ_pos : 0 < ρ := by
    dsimp [ρ]; split_ifs with hne
    · obtain ⟨μ, hμ, hn⟩ := Finset.mem_image.mp
        ((hfin.toFinset.image norm).min'_mem (by simpa [Set.Nonempty] using hne))
      exact hn ▸ half_pos (norm_pos_iff.mpr (hfin.mem_toFinset.mp hμ).2)
    · exact zero_lt_one
  have hρ_lt : ∀ μ ∈ spectrum ℂ B \ {0}, ρ < ‖μ‖ := fun μ hμ ↦ by
    have hmin := Finset.min'_le _ _
      (Finset.mem_image_of_mem (norm : ℂ → ℝ) (hfin.mem_toFinset.mpr hμ))
    have hρeq : ρ = (hfin.toFinset.image norm).min'
        (by simpa [Set.Nonempty] using ⟨μ, hμ⟩) / 2 := by
      dsimp [ρ]; split_ifs with hne
      · rfl
      · exact absurd ⟨μ, hμ⟩ hne
    linarith [norm_pos_iff.mpr hμ.2]
  have hρ_ess : B.essentialSpectralRadiusReal < ρ := by
    rwa [B.essentialSpectralRadiusReal_of_isCompactOperator hBc]
  let P := B.outerRieszProjection ρ; let K₀ := LinearMap.ker P.toLinearMap
  have : CompleteSpace K₀ := (B.isClosed_ker_outerRieszProjection ρ).completeSpace_coe
  let B₀ := B.innerSpectralPart ρ hρ_ess
  have hB₀_spec : spectrum ℂ B₀ ⊆ {0} := by
    dsimp only [B₀]; rw [B.spectrum_innerSpectralPart hρ_ess]
    intro μ hμ; by_contra hμ0; have hle : ‖μ‖ ≤ ρ := hμ.2; linarith [hρ_lt μ ⟨hμ.1, hμ0⟩]
  have hB₀_sec : IsSectorialCLM B₀ θ := by
    obtain ⟨hB0, hB_lt, hB_nr⟩ := isSectorialCLM_iff.mp hBs
    refine isSectorialCLM_iff.mpr ⟨hB0, hB_lt, fun z hz ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := ContinuousLinearMap.mem_numericalRange_iff.mp hz
    have hinner : ⟪u, B₀ u⟫_ℂ = ⟪(u : H), B (u : H)⟫_ℂ := by
      rw [Submodule.coe_inner]; dsimp only [B₀]; rw [B.coe_innerSpectralPart_apply]
    exact hinner ▸ hB_nr (B.inner_apply_self_mem_numericalRange hu)
  have hB₀_eq : B₀ = K₀.orthogonalProjectionOnto.comp (B.comp K₀.subtypeL) := by
    ext x; exact (B.coe_innerSpectralPart_apply hρ_ess x).trans (congrArg Subtype.val
      (K₀.orthogonalProjectionOnto_mem_subspace_eq_self
        ⟨B (x : H), B.mapsTo_ker_outerRieszProjection hρ_ess (x : H) x.2⟩)).symm
  have hB₀_zero : B₀ = 0 := quasinilpotent_sectorial_eq_zero hB₀_sec hB₀_spec hα hθα
    fun ε hε ↦ hB₀_eq ▸ (hBm.memSchatten_add hε).comp_comp K₀.orthogonalProjectionOnto K₀.subtypeL
  have hBP : B = B.comp P := by
    ext x
    have hPx : x - P x ∈ K₀ := by
      change P (x - P x) = 0; rw [map_sub, ← ContinuousLinearMap.comp_apply,
        ← ContinuousLinearMap.mul_def, B.outerRieszProjection_mul_self hρ_ess, sub_self]
    have h0 := congrArg Subtype.val (congrArg (fun T : K₀ →L[ℂ] K₀ ↦ T ⟨x - P x, hPx⟩) hB₀_zero)
    dsimp only [B₀] at h0
    rwa [B.coe_innerSpectralPart_apply, zero_apply, Submodule.coe_zero, map_sub, sub_eq_zero]
      at h0
  have := B.finiteDimensional_range_outerRieszProjection hρ_ess
  have hrank_le : (B.comp P).rank ≤ Module.finrank ℂ (LinearMap.range P.toLinearMap) :=
    (LinearMap.rank_comp_le_right _ _).trans_eq
      (Module.finrank_eq_rank ℂ (LinearMap.range P.toLinearMap)).symm
  exact hBm.not_memSchatten (hBP ▸ ContinuousLinearMap.memSchatten_of_rank_le hα hrank_le)

/-- Norms of an injective sequence of nonzero spectral values of a compact operator tend to `0`. -/
theorem tendsto_norm_zero_of_inj_mem_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    {ev : ℕ → ℂ} (hinj : Function.Injective ev) (hmem : ∀ q : ℕ, ev q ∈ spectrum ℂ B \ {0}) :
    Tendsto (fun q ↦ ‖ev q‖) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]; intro ε hε
  have hpre_fin : {q : ℕ | ε ≤ ‖ev q‖}.Finite :=
    ((hBc.finite_spectrum_norm_ge hε).preimage hinj.injOn).subset fun q hq ↦ ⟨(hmem q).1, hq⟩
  by_cases hne : hpre_fin.toFinset.Nonempty
  · obtain ⟨N, _, hNmax⟩ := Finset.exists_max_image hpre_fin.toFinset id hne
    refine ⟨N + 1, fun q hq ↦ ?_⟩
    have hq_not : q ∉ hpre_fin.toFinset := fun hm ↦ by have := hNmax q hm; simp at this; omega
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), hpre_fin.mem_toFinset] using hq_not
  · refine ⟨0, fun q _ ↦ ?_⟩
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _), hpre_fin.mem_toFinset] using
      fun hm ↦ hne ⟨q, hm⟩

/-- Existence of a non-increasing-modulus enumeration `ev : ℕ → ℂ` of all distinct nonzero
spectral points of a compact operator with infinite nonzero spectrum, tending to `0` in norm. -/
theorem exists_isEigenvalueEnum_of_infinite_compact {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {B : H →L[ℂ] H} (hBc : IsCompactOperator B)
    (hinf : (spectrum ℂ B \ {0}).Infinite) :
    ∃ ev : ℕ → ℂ, IsEigenvalueEnum B ev ∧ Tendsto (fun q ↦ ‖ev q‖) atTop (𝓝 0) := by
  classical
  let S := spectrum ℂ B \ {0}
  have hex_max (T : Set ℂ) (hTS : T ⊆ S) : T.Nonempty → ∃ z ∈ T, ∀ w ∈ T, ‖w‖ ≤ ‖z‖ := by
    rintro ⟨w₀, hw₀⟩
    have hF : {μ ∈ T | ‖w₀‖ ≤ ‖μ‖}.Finite :=
      (hBc.finite_spectrum_norm_ge (norm_pos_iff.mpr (hTS hw₀).2)).subset
        fun μ hμ ↦ ⟨(hTS hμ.1).1, hμ.2⟩
    obtain ⟨z, hz_mem, hz_max⟩ :=
      Finset.exists_max_image hF.toFinset norm ⟨w₀, hF.mem_toFinset.mpr ⟨hw₀, le_rfl⟩⟩
    obtain ⟨hzT, hz_ge⟩ := hF.mem_toFinset.mp hz_mem
    refine ⟨z, hzT, fun w hw ↦ ?_⟩
    by_cases hw_ge : ‖w₀‖ ≤ ‖w‖
    · exact hz_max w (hF.mem_toFinset.mpr ⟨hw, hw_ge⟩)
    · exact (not_le.mp hw_ge).le.trans hz_ge
  let State := {T : Set ℂ // T ⊆ S ∧ T.Infinite}
  let step (st : State) : ℂ × State :=
    let z := (hex_max st.1 st.2.1 st.2.2.nonempty).choose
    ⟨z, ⟨st.1 \ {z}, Set.sdiff_subset.trans st.2.1, st.2.2.sdiff (Set.finite_singleton z)⟩⟩
  let seq : ℕ → State := Nat.rec ⟨S, Subset.rfl, hinf⟩ fun _ st ↦ (step st).2
  let ev : ℕ → ℂ := fun n ↦ (step (seq n)).1
  have hev_mem (n : ℕ) : ev n ∈ (seq n).1 ∧ ∀ w ∈ (seq n).1, ‖w‖ ≤ ‖ev n‖ :=
    (hex_max (seq n).1 (seq n).2.1 (seq n).2.2.nonempty).choose_spec
  have hseq_sub {m n : ℕ} (hmn : m ≤ n) : (seq n).1 ⊆ (seq m).1 := by
    induction hmn with | refl => exact Subset.rfl | @step k _ ih => exact Set.sdiff_subset.trans ih
  have hnot_mem {m n : ℕ} (hmn : m < n) : ev m ∉ (seq n).1 := fun hm ↦
    (by change ev m ∉ (seq m).1 \ {ev m}; simp : ev m ∉ (seq (m + 1)).1) (hseq_sub hmn hm)
  have hev_inj : Function.Injective ev := fun m n hmn ↦ by
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · exact False.elim (hnot_mem hlt (hmn ▸ (hev_mem n).1))
    · rfl
    · exact False.elim (hnot_mem hgt (hmn.symm ▸ (hev_mem m).1))
  have hev_anti : Antitone fun q ↦ ‖ev q‖ := antitone_nat_of_succ_le fun n ↦
    (hev_mem n).2 (ev (n + 1)) (hseq_sub (Nat.le_succ n) (hev_mem (n + 1)).1)
  have hev_tend :=
    tendsto_norm_zero_of_inj_mem_spectrum hBc hev_inj fun q ↦ (seq q).2.1 (hev_mem q).1
  have hev_range : Set.range ev = S := by
    ext μ; constructor
    · rintro ⟨q, rfl⟩; exact (seq q).2.1 (hev_mem q).1
    · intro hμ; by_contra hnot
      have hmem_all (q : ℕ) : μ ∈ (seq q).1 := by
        induction q with | zero => exact hμ | succ q ih => exact ⟨ih, fun heq ↦ hnot ⟨q, heq.symm⟩⟩
      obtain ⟨q, hq⟩ := (Metric.tendsto_atTop.mp hev_tend) ‖μ‖ (norm_pos_iff.mpr hμ.2)
      linarith [(hev_mem q).2 μ (hmem_all q),
        (by simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hq q le_rfl : ‖ev q‖ < ‖μ‖)]
  exact ⟨ev, isEigenvalueEnum_iff.mpr ⟨hev_inj, hev_range, hev_anti⟩, hev_tend⟩

end

end Papers.arxiv_2303_11627

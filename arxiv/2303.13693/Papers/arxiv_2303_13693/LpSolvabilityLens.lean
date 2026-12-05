module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.LpSolvabilitySharp

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Open $L^p$ Spectral Lens Non-Existence for $p > 2$ (Section 2.2)

This module completes the sharp $L^p(\Omega)$ solvability dichotomy from Section 2.2
(, line 232) of Martin Costabel's *Convergence of a simple discretization of the
finite Hilbert transformation* (`arXiv:2303.13693v2`):

- `nonexistence_of_const_one_lens`: for $2 < p \le \infty$ and $\lambda = -i\cot(\pi\alpha)$ in
  the open $L^p$ spectral lens $1/p < \mathrm{Re}\,\alpha < 1 - 1/p$, the equation
  $(\lambda I - A_\Omega) u = 1$ admits no solution in $L^p(a, b)$.

## Main declarations

- `Papers.arxiv_2303_13693.nonexistence_of_const_one_lens`.

## Source correspondence

- `Conv1D-v2.tex` (`arXiv:2303.13693v2`), Section 2.2
  (, line 232): non-existence in the $L^p$ spectral lens for $p > 2$.
-/

public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- Non-existence of $L^p(a, b)$ solutions ($2 < p \le \infty$) to $(\lambda I - A_\Omega) u = 1$
throughout the open $L^p$ spectral lens $1/p < \mathrm{Re}\,\alpha < 1 - 1/p$ (Section 2.2,
line 232). -/
theorem nonexistence_of_const_one_lens {a b : ℝ} (hab : a < b) {p : ℝ≥0∞} (hp2 : 2 < p)
    {α : ℂ} (hlo : (p⁻¹).toReal < α.re) (hhi : α.re < 1 - (p⁻¹).toReal)
    {lam : ℂ} (hlam : lam = -Complex.I * Complex.cot (Real.pi * α)) :
    ¬ ∃ u : ℝ → ℂ, ∃ hu : MemLp u p (volume.restrict (Ioo a b)),
        (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b)
          ((memLp_two_of_le_Ioo hp2.le hu).toLp u) =
          (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
  have h1p_nn : 0 ≤ (p⁻¹).toReal := ENNReal.toReal_nonneg
  rcases lt_trichotomy α.re (1 / 2) with hlt | heq | hgt
  · have hα_pos : 0 < α.re := lt_of_le_of_lt h1p_nn hlo
    set γ : ℂ := -α
    have hγ_lo : -1 / 2 < γ.re := by simp [γ]; linarith
    have hγ_hi : γ.re < 1 / 2 := by simp [γ]; linarith
    have hγ_ne0 : γ.re ≠ 0 := by simp [γ]; linarith
    have hsin : Complex.sin (Real.pi * γ) ≠ 0 := by
      have h := sin_pi_mul_ne_zero_of_re_Ioo hα_pos (by linarith)
      simpa [γ, mul_neg, Complex.sin_neg] using h
    have hlam' : lam = Complex.I * Complex.cot (Real.pi * γ) := by
      rw [hlam]
      have hcot : Complex.cot (Real.pi * γ) = -Complex.cot (Real.pi * α) := by
        simp only [γ, mul_neg, Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg,
          div_neg]
      rw [hcot]; ring
    rintro ⟨u, hu, heq_op⟩
    have hu2_sol : MemLp (exactSol2 a b γ) 2 (volume.restrict (Ioo a b)) :=
      memLp_exactSol2_of_re_Ioo hab (by norm_num) (by norm_num)
        (by rw [ENNReal.toReal_ofNat]; exact hγ_lo)
        (by rw [ENNReal.toReal_ofNat]; exact hγ_hi)
    have hbr := finiteHilbertOp_exactSol2_ae_eq hab hγ_lo hγ_hi hγ_ne0
    set vLp : L2Interval a b := (1 / 2 : ℂ) • hu2_sol.toLp (exactSol2 a b γ)
    have hv_op : (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) vLp =
        (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
      apply Lp.ext
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        Lp.coeFn_sub (lam • vLp) (finiteHilbertOp a b vLp),
        Lp.coeFn_smul lam vLp,
        Lp.coeFn_smul (1 / 2 : ℂ) (hu2_sol.toLp (exactSol2 a b γ)),
        Lp.coeFn_smul (1 / 2 : ℂ) (finiteHilbertOp a b (hu2_sol.toLp (exactSol2 a b γ))),
        hu2_sol.coeFn_toLp, hbr, (memLp_const_one_Ioo a b 2).coeFn_toLp]
        with x _ ha hb hc hd he hf hg
      have hlin : (finiteHilbertOp a b vLp : ℝ → ℂ) x =
          (1 / 2 : ℂ) * (finiteHilbertOp a b (hu2_sol.toLp (exactSol2 a b γ)) : ℝ → ℂ) x := by
        dsimp only [vLp]
        rw [map_smul, hd, Pi.smul_apply, smul_eq_mul]
      have hvx : (vLp : ℝ → ℂ) x = (1 / 2 : ℂ) * exactSol2 a b γ x := by
        dsimp only [vLp]
        rw [hc, Pi.smul_apply, smul_eq_mul, he]
      have hrhs := exactRhs2_eq_two_of_eq_I_mul_cot (a := a) (b := b) hsin hlam' x
      change ((((lam • vLp - finiteHilbertOp a b vLp : L2Interval a b) : ℝ → ℂ) x)) = _
      rw [ha, Pi.sub_apply, hb, Pi.smul_apply, smul_eq_mul, hvx, hlin, hf, hg]
      rw [exactRhs2_def] at hrhs
      linear_combination (1 / 2 : ℂ) * hrhs
    have heq_l2 := injective_sub_finiteHilbertOp hab lam (heq_op.trans hv_op.symm)
    have hmem_ex : MemLp (exactSol2 a b γ) p (volume.restrict (Ioo a b)) := by
      have hae_ex : exactSol2 a b γ =ᵐ[volume.restrict (Ioo a b)] (2 : ℂ) • u := by
        filter_upwards [(memLp_two_of_le_Ioo hp2.le hu).coeFn_toLp,
          Lp.coeFn_smul (1 / 2 : ℂ) (hu2_sol.toLp (exactSol2 a b γ)), hu2_sol.coeFn_toLp]
          with x h1 h2 h3
        have hv_x : (vLp : ℝ → ℂ) x = (1 / 2 : ℂ) * exactSol2 a b γ x := by
          dsimp only [vLp]; rw [h2, Pi.smul_apply, smul_eq_mul, h3]
        have hu_x : u x = (vLp : ℝ → ℂ) x := by rw [← h1, heq_l2]
        rw [Pi.smul_apply, smul_eq_mul, hu_x, hv_x]
        ring
      exact (hu.const_smul (2 : ℂ)).ae_eq hae_ex.symm
    by_cases hp_top : p = ∞
    · subst hp_top
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      set q : ℝ := 2 / |γ.re| + 2
      have hq_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by dsimp [q]; linarith [show 0 ≤ 2 / |γ.re| by positivity])
      have hm_q := (memLp_exactSol2_iff hab hq_ge ENNReal.ofReal_ne_top hsin).mp
        (hmem_ex.mono_exponent le_top)
      rw [ENNReal.toReal_ofReal (by dsimp [q]; positivity)] at hm_q
      have hq_gt : 2 / |γ.re| < q := by dsimp [q]; linarith
      have habs_pos : 0 < |γ.re| := abs_pos.mpr hγ_ne0
      have hq_pos : 0 < q := by dsimp [q]; positivity
      have hmul : 2 < q * |γ.re| := (div_lt_iff₀ habs_pos).mp hq_gt
      have h1_lt : 1 / q < |γ.re| / 2 := by
        rw [div_lt_div_iff₀ hq_pos zero_lt_two, one_mul]; linarith
      have hneg_lt : |γ.re| = -γ.re := abs_of_neg (by simp [γ]; linarith)
      have hq1_pos : 0 < 1 / q := by positivity
      rw [neg_div] at hm_q
      linarith [hm_q.1]
    · have hp1 : 1 ≤ p := le_trans (by norm_num) hp2.le
      have hiff := (memLp_exactSol2_iff hab hp1 hp_top hsin).mp hmem_ex
      have hγ_re : γ.re = -α.re := by simp [γ]
      rw [ENNReal.toReal_inv] at hlo
      rw [neg_div, one_div] at hiff
      linarith [hiff.1]
  · have hmem_arc : lam ∈ circleArc (1 / 2) := by
      have hsin := sin_pi_mul_ne_zero_of_re_Ioo (by linarith) (by linarith : α.re < 1)
      rw [hlam, ← heq]
      exact mem_circleArc_of_eq_neg_I_mul_cot hsin
    obtain ⟨him0, h1, h2⟩ := mem_Ioo_neg_one_one_of_mem_circleArc_half hmem_arc
    have hunit : lam ∈ unitRealIntervalℂ := ⟨lam.re, ⟨h1.le, h2.le⟩, Complex.ext rfl him0.symm⟩
    exact nonexistence_of_const_one_ge_two hab hp2.le hunit
  · have hα_lt1 : α.re < 1 := by linarith
    set γ : ℂ := 1 - α
    have hγ_lo : -1 / 2 < γ.re := by simp [γ]; linarith
    have hγ_hi : γ.re < 1 / 2 := by simp [γ]; linarith
    have hγ_ne0 : γ.re ≠ 0 := by simp [γ]; linarith
    have hsin : Complex.sin (Real.pi * γ) ≠ 0 :=
      sin_pi_mul_ne_zero_of_re_Ioo (by simp [γ]; linarith) (by simp [γ]; linarith)
    have hlam' : lam = Complex.I * Complex.cot (Real.pi * γ) := by
      have hcot : Complex.cot (Real.pi * α) = -Complex.cot (Real.pi * γ) := by
        have harg : (Real.pi : ℂ) * α = Real.pi - Real.pi * γ := by simp only [γ]; ring
        rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_pi_sub, Complex.sin_pi_sub,
          Complex.cot_eq_cos_div_sin, neg_div]
      rw [hlam, hcot]; ring
    rintro ⟨u, hu, heq_op⟩
    have hu2_sol : MemLp (exactSol2 a b γ) 2 (volume.restrict (Ioo a b)) :=
      memLp_exactSol2_of_re_Ioo hab (by norm_num) (by norm_num)
        (by rw [ENNReal.toReal_ofNat]; exact hγ_lo)
        (by rw [ENNReal.toReal_ofNat]; exact hγ_hi)
    have hbr := finiteHilbertOp_exactSol2_ae_eq hab hγ_lo hγ_hi hγ_ne0
    set vLp : L2Interval a b := (1 / 2 : ℂ) • hu2_sol.toLp (exactSol2 a b γ)
    have hv_op : (lam • (1 : L2Interval a b →L[ℂ] L2Interval a b) - finiteHilbertOp a b) vLp =
        (memLp_const_one_Ioo a b 2).toLp (fun _ : ℝ ↦ (1 : ℂ)) := by
      apply Lp.ext
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        Lp.coeFn_sub (lam • vLp) (finiteHilbertOp a b vLp),
        Lp.coeFn_smul lam vLp,
        Lp.coeFn_smul (1 / 2 : ℂ) (hu2_sol.toLp (exactSol2 a b γ)),
        Lp.coeFn_smul (1 / 2 : ℂ) (finiteHilbertOp a b (hu2_sol.toLp (exactSol2 a b γ))),
        hu2_sol.coeFn_toLp, hbr, (memLp_const_one_Ioo a b 2).coeFn_toLp]
        with x _ ha hb hc hd he hf hg
      have hlin : (finiteHilbertOp a b vLp : ℝ → ℂ) x =
          (1 / 2 : ℂ) * (finiteHilbertOp a b (hu2_sol.toLp (exactSol2 a b γ)) : ℝ → ℂ) x := by
        dsimp only [vLp]
        rw [map_smul, hd, Pi.smul_apply, smul_eq_mul]
      have hvx : (vLp : ℝ → ℂ) x = (1 / 2 : ℂ) * exactSol2 a b γ x := by
        dsimp only [vLp]
        rw [hc, Pi.smul_apply, smul_eq_mul, he]
      have hrhs := exactRhs2_eq_two_of_eq_I_mul_cot (a := a) (b := b) hsin hlam' x
      change ((((lam • vLp - finiteHilbertOp a b vLp : L2Interval a b) : ℝ → ℂ) x)) = _
      rw [ha, Pi.sub_apply, hb, Pi.smul_apply, smul_eq_mul, hvx, hlin, hf, hg]
      rw [exactRhs2_def] at hrhs
      linear_combination (1 / 2 : ℂ) * hrhs
    have heq_l2 := injective_sub_finiteHilbertOp hab lam (heq_op.trans hv_op.symm)
    have hmem_ex : MemLp (exactSol2 a b γ) p (volume.restrict (Ioo a b)) := by
      have hae_ex : exactSol2 a b γ =ᵐ[volume.restrict (Ioo a b)] (2 : ℂ) • u := by
        filter_upwards [(memLp_two_of_le_Ioo hp2.le hu).coeFn_toLp,
          Lp.coeFn_smul (1 / 2 : ℂ) (hu2_sol.toLp (exactSol2 a b γ)), hu2_sol.coeFn_toLp]
          with x h1 h2 h3
        have hv_x : (vLp : ℝ → ℂ) x = (1 / 2 : ℂ) * exactSol2 a b γ x := by
          dsimp only [vLp]; rw [h2, Pi.smul_apply, smul_eq_mul, h3]
        have hu_x : u x = (vLp : ℝ → ℂ) x := by rw [← h1, heq_l2]
        rw [Pi.smul_apply, smul_eq_mul, hu_x, hv_x]
        ring
      exact (hu.const_smul (2 : ℂ)).ae_eq hae_ex.symm
    by_cases hp_top : p = ∞
    · subst hp_top
      have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
        isFiniteMeasure_restrict.mpr measure_Ioo_lt_top.ne
      set q : ℝ := 2 / |γ.re| + 2
      have hq_ge : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by dsimp [q]; linarith [show 0 ≤ 2 / |γ.re| by positivity])
      have hm_q := (memLp_exactSol2_iff hab hq_ge ENNReal.ofReal_ne_top hsin).mp
        (hmem_ex.mono_exponent le_top)
      rw [ENNReal.toReal_ofReal (by dsimp [q]; positivity)] at hm_q
      have hq_gt : 2 / |γ.re| < q := by dsimp [q]; linarith
      have habs_pos : 0 < |γ.re| := abs_pos.mpr hγ_ne0
      have hq_pos : 0 < q := by dsimp [q]; positivity
      have hmul : 2 < q * |γ.re| := (div_lt_iff₀ habs_pos).mp hq_gt
      have h1_lt : 1 / q < |γ.re| / 2 := by
        rw [div_lt_div_iff₀ hq_pos zero_lt_two, one_mul]; linarith
      have hpos_eq : |γ.re| = γ.re := abs_of_pos (by simp [γ]; linarith)
      have hq1_pos : 0 < 1 / q := by positivity
      linarith [hm_q.2]
    · have hp1 : 1 ≤ p := le_trans (by norm_num) hp2.le
      have hiff := (memLp_exactSol2_iff hab hp1 hp_top hsin).mp hmem_ex
      have hγ_re : γ.re = 1 - α.re := by simp [γ]
      simp only [ENNReal.toReal_inv, one_div] at hhi hiff
      linarith [hiff.2]

end Papers.arxiv_2303_13693

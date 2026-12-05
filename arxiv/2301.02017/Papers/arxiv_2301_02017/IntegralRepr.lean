module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anatoly Serdyuk, Tetiana Stepaniuk,
   "Uniform approximations by Fourier sums on the sets of convolutions of periodic functions of
   high smoothness", arXiv:2301.02017, https://arxiv.org/abs/2301.02017. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02017.KernelNorms

import PaperLib.Analysis.Normed.BestApproximation
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Integral Representations and $L_1$-$L_\infty$ Approximation Bound

This module establishes the Fourier coefficient identities and convolution integral representations
from Section 2 of `arXiv:2301.02017`:

* Exact Fourier coefficients of `psiBetaKernel` and `psiBetaTailKernel`
  (`fourierCoeff_psiBetaKernel`, `fourierCoeff_psiBetaTailKernel_eq_zero`).
* Integral representation of $f(x) - S_{n-1}(f; x)$ (`sub_fourierPartialSum_eq_integral`),
  orthogonality of $\Psi_{\beta, n}(x - \cdot)$ to $\mathcal{T}_{2n-1}$
  (`integral_trigPoly_mul_psiBetaTailKernel_eq_zero`), and the shifted representation
  (`sub_fourierPartialSum_eq_integral_sub_trigPoly`).
* Continuity and unit-ball membership of `psiBetaIntegralC`, existence of best $L_1$ trigonometric
  approximants (`exists_bestL1TrigApprox`), $L_1$-$L_\infty$ Hölder bound
  (`norm_integral_mul_kernel_le`), and the upper bound
  `norm_sub_fourierPartialSum_le_kernelI1_mul_bestL1TrigError`.

## Source correspondence

* `main.tex` (`arXiv:2301.02017`, , ,
  , ).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2301_02017

noncomputable section

open Filter MeasureTheory Metric Set
open scoped BigOperators Convolution ENNReal Finset Real

public section

local instance instFactTwoPiPosIntegralRepr : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

private lemma fourier_add_arg {T : ℝ} (j : ℤ) (x y : AddCircle T) :
    fourier (T := T) j (x + y) = fourier (T := T) j x * fourier (T := T) j y := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective y
  rw [← QuotientAddGroup.mk_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma complex_re_eq_add_conj_div_two (z : ℂ) :
    ((z.re : ℝ) : ℂ) = (z + starRingEnd ℂ z) / 2 := by
  rw [Complex.add_conj]
  simp

private lemma cosSeries_term_complex (c : ℕ → ℝ) (β : ℝ) (k : ℕ)
    (t : AddCircle (2 * Real.pi)) :
    ((if k = 0 then (0 : ℝ) else c k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t).re : ℝ) : ℂ) =
      if k = 0 then 0 else ((c k / 2 : ℝ) : ℂ) *
        (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          fourier (T := 2 * Real.pi) (k : ℤ) t +
          Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            fourier (T := 2 * Real.pi) (-(k : ℤ)) t) := by
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ↓reduceIte, Complex.ofReal_mul]
    rw [complex_re_eq_add_conj_div_two]
    have hstar : starRingEnd ℂ (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t) =
        Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          fourier (T := 2 * Real.pi) (-(k : ℤ)) t := by
      rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
        fourier_neg]
      ring_nf
    rw [hstar]
    push_cast
    ring

private lemma cosSeries_summand_norm_le (c : ℕ → ℝ) (β : ℝ) (k : ℕ)
    (t : AddCircle (2 * Real.pi)) :
    ‖if k = 0 then (0 : ℝ) else c k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t).re‖ ≤ |c k| := by
  by_cases hk : k = 0
  · simp [hk, abs_nonneg]
  · simp only [hk, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
    have hre : (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) (s : AddCircle (2 * Real.pi))).re =
        Real.cos ((k : ℝ) * s - β * Real.pi / 2) := by
      rw [fourier_coe_apply, ← Complex.exp_add]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have harg : -((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I +
          2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) * (s : ℂ) / ((2 * Real.pi : ℝ) : ℂ) =
          (((k : ℝ) * s - β * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; field_simp [hpi]; ring
      rw [harg, Complex.exp_ofReal_mul_I_re]
    rw [hre]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private lemma fourierCoeff_cosSeries {c : ℕ → ℝ} (hc : Summable fun k : ℕ ↦ |c k|) (β : ℝ)
    (j : ℤ) :
    fourierCoeff (T := 2 * Real.pi)
        (fun t ↦ ((∑' k : ℕ, if k = 0 then (0 : ℝ) else c k *
          (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
            fourier (T := 2 * Real.pi) (k : ℤ) t).re : ℝ) : ℂ)) j =
      if j = 0 then 0
      else if 0 < j then
        ((c j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      else
        ((c j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  let term : ℕ → AddCircle (2 * Real.pi) → ℝ := fun k t ↦
    if k = 0 then 0 else c k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) t).re
  let μH : Measure (AddCircle (2 * Real.pi)) := AddCircle.haarAddCircle
  have hterm_cont (k : ℕ) : Continuous (term k) := by
    by_cases hk : k = 0
    · simp only [term, hk, ↓reduceIte]; exact continuous_const
    · simp only [term, hk, ↓reduceIte]
      exact continuous_const.mul (Complex.continuous_re.comp
        (continuous_const.mul (fourier (T := 2 * Real.pi) (k : ℤ)).continuous))
  have hsum_t (t : AddCircle (2 * Real.pi)) : Summable fun k ↦ term k t :=
    Summable.of_norm_bounded hc fun k ↦ cosSeries_summand_norm_le c β k t
  have hofReal (t : AddCircle (2 * Real.pi)) :
      ((∑' k : ℕ, term k t : ℝ) : ℂ) = ∑' k : ℕ, (term k t : ℂ) :=
    Complex.ofRealCLM.map_tsum (hsum_t t)
  have hint_k (k : ℕ) :
      Integrable (fun t ↦ fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ)) μH :=
    ((fourier (T := 2 * Real.pi) (-j)).continuous.mul
      (Complex.continuous_ofReal.comp (hterm_cont k))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hsum_int : Summable fun k ↦
      ∫ t : AddCircle (2 * Real.pi), ‖fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ)‖ ∂μH := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hc
    calc ∫ t : AddCircle (2 * Real.pi),
          ‖fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ)‖ ∂μH
        ≤ ∫ _t : AddCircle (2 * Real.pi), |c k| ∂μH := by
          refine integral_mono ((hint_k k).norm) (integrable_const _) fun t ↦ ?_
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_real]
          exact cosSeries_summand_norm_le c β k t
      _ = |c k| := by simp [μH]
  have hfc_eq : fourierCoeff (T := 2 * Real.pi) (fun t ↦ ((∑' k : ℕ, term k t : ℝ) : ℂ)) j =
      ∑' k : ℕ, ∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ) ∂μH := by
    change (∫ t : AddCircle (2 * Real.pi),
        fourier (T := 2 * Real.pi) (-j) t • ((∑' k : ℕ, term k t : ℝ) : ℂ) ∂μH) = _
    simp only [smul_eq_mul]
    rw [show (fun t ↦ fourier (T := 2 * Real.pi) (-j) t * ((∑' k : ℕ, term k t : ℝ) : ℂ)) =
        fun t ↦ ∑' k : ℕ, fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ) by
      ext t
      rw [hofReal t, ← tsum_mul_left]]
    exact (integral_tsum_of_summable_integral_norm hint_k hsum_int).symm
  have heval_k (k : ℕ) :
      (∫ t : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ) ∂μH) =
        if k = 0 then 0 else ((c k / 2 : ℝ) : ℂ) *
          (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              (Pi.single (M := fun _ : ℤ ↦ ℂ) (k : ℤ) (1 : ℂ) j) +
            Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              (Pi.single (M := fun _ : ℤ ↦ ℂ) (-(k : ℤ)) (1 : ℂ) j)) := by
    by_cases hk : k = 0
    · simp [term, hk]
    · simp only [hk, ↓reduceIte]
      have hterm_c : (fun t ↦ fourier (T := 2 * Real.pi) (-j) t * (term k t : ℂ)) =
          fun t ↦ ((c k / 2 : ℝ) : ℂ) *
            (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
                (fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (k : ℤ) t) +
              Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
                (fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (-(k : ℤ)) t)) := by
        ext t
        have htc := cosSeries_term_complex c β k t
        simp only [hk, ↓reduceIte] at htc
        dsimp only [term]; simp only [hk, ↓reduceIte] at *; rw [htc]; ring
      rw [hterm_c, integral_const_mul]
      have hint1 : Integrable (fun t ↦ Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          (fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (k : ℤ) t)) μH :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      have hint2 : Integrable (fun t ↦ Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          (fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (-(k : ℤ)) t)) μH :=
        Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
      rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul]
      have h1 : (∫ t : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (k : ℤ) t ∂μH) =
          Pi.single (M := fun _ : ℤ ↦ ℂ) (k : ℤ) (1 : ℂ) j := by
        simpa [fourierCoeff, smul_eq_mul, μH] using
          congrFun (fourierCoeff_fourier (T := 2 * Real.pi) (k : ℤ)) j
      have h2 : (∫ t : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (-j) t * fourier (T := 2 * Real.pi) (-(k : ℤ)) t ∂μH) =
          Pi.single (M := fun _ : ℤ ↦ ℂ) (-(k : ℤ)) (1 : ℂ) j := by
        simpa [fourierCoeff, smul_eq_mul, μH] using
          congrFun (fourierCoeff_fourier (T := 2 * Real.pi) (-(k : ℤ))) j
      rw [h1, h2]
  rw [hfc_eq]
  simp_rw [heval_k]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [↓reduceIte]
    have hzero_terms : (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
        ((c k / 2 : ℝ) : ℂ) *
          (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              (Pi.single (M := fun _ : ℤ ↦ ℂ) (k : ℤ) (1 : ℂ) 0) +
            Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
              (Pi.single (M := fun _ : ℤ ↦ ℂ) (-(k : ℤ)) (1 : ℂ) 0))) =
        fun _ : ℕ ↦ (0 : ℂ) := by
      ext k
      split_ifs with hk
      · rfl
      · have hne1 : (k : ℤ) ≠ 0 := by omega
        have hne2 : -(k : ℤ) ≠ 0 := by omega
        simp [Pi.single_eq_of_ne hne1.symm, Pi.single_eq_of_ne hne2.symm]
    rw [hzero_terms, tsum_zero]
  · simp only [hj0, ↓reduceIte]
    have hnat_pos : 0 < j.natAbs := Int.natAbs_pos.mpr hj0
    rw [tsum_eq_single j.natAbs]
    · simp only [hnat_pos.ne', ↓reduceIte]
      by_cases hjpos : 0 < j
      · simp only [hjpos, ↓reduceIte]
        have hjk : (j.natAbs : ℤ) = j := Int.natAbs_of_nonneg hjpos.le
        have hne : -(j.natAbs : ℤ) ≠ j := by omega
        rw [Pi.single_eq_of_ne hne.symm, hjk, Pi.single_eq_same]
        simp
      · simp only [hjpos, ↓reduceIte]
        have hjneg : j < 0 := lt_of_le_of_ne (not_lt.mp hjpos) hj0
        have hjk : -(j.natAbs : ℤ) = j := by omega
        have hne : (j.natAbs : ℤ) ≠ j := by omega
        rw [Pi.single_eq_of_ne hne.symm, hjk, Pi.single_eq_same]
        simp
    · intro k hk
      split_ifs with hk0
      · rfl
      · have hne1 : (k : ℤ) ≠ j := fun h ↦ hk (by omega)
        have hne2 : -(k : ℤ) ≠ j := fun h ↦ hk (by omega)
        simp [Pi.single_eq_of_ne hne1.symm, Pi.single_eq_of_ne hne2.symm]

/-- Exact Fourier coefficients of `psiBetaKernel ψ β`. -/
theorem fourierCoeff_psiBetaKernel {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    (j : ℤ) :
    fourierCoeff (T := 2 * Real.pi) (fun t ↦ (psiBetaKernel ψ β t : ℂ)) j =
      if j = 0 then 0
      else if 0 < j then
        ((ψ j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      else
        ((ψ j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
  simpa [psiBetaKernel_def] using fourierCoeff_cosSeries habs β j

/-- Exact Fourier coefficients of `psiBetaTailKernel ψ β n` for `1 ≤ n`. -/
theorem fourierCoeff_psiBetaTailKernel {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) (j : ℤ) :
    fourierCoeff (T := 2 * Real.pi) (fun t ↦ (psiBetaTailKernel ψ β n t : ℂ)) j =
      if n ≤ j.natAbs then
        if j = 0 then 0
        else if 0 < j then
          ((ψ j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
        else
          ((ψ j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
      else 0 := by
  let c : ℕ → ℝ := fun k ↦ if n ≤ k then ψ k else 0
  have hc_abs : Summable fun k : ℕ ↦ |c k| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ by
      dsimp only [c]; split_ifs <;> simp [abs_nonneg]) habs
  have hker : psiBetaTailKernel ψ β n = fun t ↦ ∑' k : ℕ, if k = 0 then (0 : ℝ) else c k *
      (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) t).re := by
    ext t
    rw [psiBetaTailKernel_def, max_eq_right hn]
    refine tsum_congr fun k ↦ ?_
    by_cases hk0 : k = 0
    · simp [hk0, show ¬(n ≤ 0) by omega]
    · by_cases hnk : n ≤ k <;> simp [hk0, hnk, c]
  rw [hker, fourierCoeff_cosSeries hc_abs β j]
  by_cases hnj : n ≤ j.natAbs
  · simp [c, hnj]
  · simp [c, hnj]

/-- Fourier coefficients of `psiBetaTailKernel ψ β n` vanish for `|j| < n` (`1 ≤ n`). -/
theorem fourierCoeff_psiBetaTailKernel_eq_zero {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {j : ℤ} (hj : |j| < (n : ℤ)) :
    fourierCoeff (T := 2 * Real.pi) (fun t ↦ (psiBetaTailKernel ψ β n t : ℂ)) j = 0 := by
  rw [fourierCoeff_psiBetaTailKernel habs β hn j]
  have habs_j : (j.natAbs : ℤ) = |j| := Int.natCast_natAbs j
  have hlt : ¬(n ≤ j.natAbs) := by omega
  simp [hlt]

private lemma psiBetaKernel_sub_psiBetaTailKernel {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (u : AddCircle (2 * Real.pi)) :
    psiBetaKernel ψ β u - psiBetaTailKernel ψ β n u =
      ∑ k ∈ Finset.Ico 1 n, ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) u).re := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else ψ k *
    (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) u).re
  let g : ℕ → ℝ := fun k ↦ if n ≤ k then ψ k *
    (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) u).re else 0
  have hf_sum : Summable f :=
    Summable.of_norm_bounded habs fun k ↦ cosSeries_summand_norm_le ψ β k u
  have hg_sum : Summable g := by
    refine Summable.of_norm_bounded habs fun k ↦ ?_
    dsimp only [g]
    split_ifs with hk
    · simpa [show k ≠ 0 by omega] using cosSeries_summand_norm_le ψ β k u
    · simp [abs_nonneg]
  rw [psiBetaKernel_def, psiBetaTailKernel_def, max_eq_right hn]
  change (∑' k : ℕ, f k) - (∑' k : ℕ, g k) = _
  rw [← hf_sum.tsum_sub hg_sum]
  have hsub_eq : (fun k : ℕ ↦ f k - g k) = fun k : ℕ ↦
      if k ∈ Finset.Ico 1 n then ψ k * (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (k : ℤ) u).re else 0 := by
    ext k
    dsimp only [f, g]
    by_cases hk0 : k = 0
    · have hnot : k ∉ Finset.Ico 1 n := by rw [Finset.mem_Ico]; omega
      simp [hk0, show ¬(n ≤ 0) by omega]
    · by_cases hkn : k < n
      · have hmem : k ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨by omega, hkn⟩
        simp [hk0, hmem, show ¬(n ≤ k) by omega]
      · have hnot : k ∉ Finset.Ico 1 n := by rw [Finset.mem_Ico]; omega
        simp [hk0, hnot, show n ≤ k by omega]
  rw [hsub_eq, tsum_eq_sum]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  · intro k hk
    simp [hk]

private lemma sum_fourier_mul_fourierCoeff_psiBetaKernel {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    (u : AddCircle (2 * Real.pi)) :
    (∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        fourier (T := 2 * Real.pi) j u *
          fourierCoeff (T := 2 * Real.pi) (fun y ↦ (psiBetaKernel ψ β y : ℂ)) j).re =
      psiBetaKernel ψ β u - psiBetaTailKernel ψ β n u := by
  simp_rw [fourierCoeff_psiBetaKernel habs β]
  have hre : (∑ j ∈ Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ),
        fourier (T := 2 * Real.pi) j u *
          (if j = 0 then (0 : ℂ)
           else if 0 < j then
             ((ψ j.natAbs / 2 : ℝ) : ℂ) * Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I)
           else
             ((ψ j.natAbs / 2 : ℝ) : ℂ) *
               Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I))).re =
      (∑ k ∈ Finset.Ico 1 n,
        (ψ k : ℂ) * ((Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          fourier (T := 2 * Real.pi) (k : ℤ) u +
          Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
          fourier (T := 2 * Real.pi) (-(k : ℤ)) u) / 2)).re := by
    congr 1
    let posMap : ℕ → ℤ := fun k ↦ (k : ℤ)
    let negMap : ℕ → ℤ := fun k ↦ -(k : ℤ)
    have hmn : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hsplit : Finset.Icc (-((n - 1 : ℕ) : ℤ)) ((n - 1 : ℕ) : ℤ) =
        insert (0 : ℤ) ((Finset.Ico 1 n).image posMap ∪ (Finset.Ico 1 n).image negMap) := by
      rw [hmn]
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Ico, posMap, negMap]
      constructor
      · intro hj
        by_cases hj0 : j = 0
        · exact Or.inl hj0
        · refine Or.inr ?_
          by_cases hjp : 0 < j
          · refine Or.inl ⟨j.toNat, ⟨by omega, by omega⟩, by omega⟩
          · refine Or.inr ⟨(-j).toNat, ⟨by omega, by omega⟩, by omega⟩
      · rintro (rfl | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) <;> omega
    have h0_not : (0 : ℤ) ∉ (Finset.Ico 1 n).image posMap ∪ (Finset.Ico 1 n).image negMap := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Ico, posMap, negMap]
      omega
    have hdisj : Disjoint ((Finset.Ico 1 n).image posMap) ((Finset.Ico 1 n).image negMap) := by
      rw [Finset.disjoint_left]
      simp only [Finset.mem_image, Finset.mem_Ico, posMap, negMap]
      rintro x ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
      omega
    rw [hsplit, Finset.sum_insert h0_not, Finset.sum_union hdisj]
    simp only [↓reduceIte, mul_zero, zero_add]
    rw [Finset.sum_image (fun a _ b _ h ↦ by dsimp [posMap] at h; omega),
      Finset.sum_image (fun a _ b _ h ↦ by dsimp [negMap] at h; omega),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    have hkp : (k : ℤ) ≠ 0 := by omega
    have hkn : -(k : ℤ) ≠ 0 := by omega
    have hkpos : 0 < (k : ℤ) := by omega
    have hkneg : ¬(0 < -(k : ℤ)) := by omega
    simp only [posMap, negMap, hkp, hkn, hkpos, hkneg, ↓reduceIte, Int.natAbs_natCast,
      Int.natAbs_neg]
    push_cast
    ring
  rw [hre, Complex.re_sum, psiBetaKernel_sub_psiBetaTailKernel habs β hn u]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hre_k := complex_re_eq_add_conj_div_two
    (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) u)
  have hstar : starRingEnd ℂ (Complex.exp (-((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
      fourier (T := 2 * Real.pi) (k : ℤ) u) =
      Complex.exp (((β * Real.pi / 2 : ℝ) : ℂ) * Complex.I) *
        fourier (T := 2 * Real.pi) (-(k : ℤ)) u := by
    rw [map_mul, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I,
      fourier_neg]
    ring_nf
  rw [hstar] at hre_k
  rw [← hre_k, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_kernel_prod_lp (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (j : ℤ) :
    Integrable (Function.uncurry fun (y t : AddCircle (2 * Real.pi)) ↦
        fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ))
      ((volume : Measure (AddCircle (2 * Real.pi))).prod volume) := by
  let μ : Measure (AddCircle (2 * Real.pi)) := volume
  have hφ_int : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (φ t : ℝ)) μ :=
    L1.integrable_coeFn φ
  have hφ_aesm : AEStronglyMeasurable (fun t : AddCircle (2 * Real.pi) ↦ φ t) μ :=
    hφ_int.aestronglyMeasurable
  have haesm_prod : AEStronglyMeasurable (Function.uncurry fun (y t : AddCircle (2 * Real.pi)) ↦
      fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ)) (μ.prod μ) := by
    have h1 : Continuous fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
        fourier (T := 2 * Real.pi) (-j) p.1 * (K (p.1 - p.2) : ℂ) :=
      ((fourier (T := 2 * Real.pi) (-j)).continuous.comp continuous_fst).mul
        (Complex.continuous_ofReal.comp (K.continuous.comp (continuous_fst.sub continuous_snd)))
    have h2 : AEStronglyMeasurable
        (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦ (φ p.2 : ℂ)) (μ.prod μ) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ_aesm).comp_snd
    refine AEStronglyMeasurable.congr (h1.aestronglyMeasurable.mul h2)
      (Filter.Eventually.of_forall fun ⟨y, t⟩ ↦ ?_)
    change fourier (T := 2 * Real.pi) (-j) y * (K (y - t) : ℂ) * (φ t : ℂ) =
      fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ)
    push_cast
    ring
  have hbound_int : Integrable (fun p : AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi) ↦
      ‖K‖ * ‖φ p.2‖) (μ.prod μ) :=
    ((integrable_const (‖K‖ : ℝ)).mul_prod hφ_int.norm)
  refine hbound_int.mono' haesm_prod (Filter.Eventually.of_forall fun ⟨y, t⟩ ↦ ?_)
  simp only [Function.uncurry_apply_pair, norm_mul, fourier_apply, Circle.norm_coe, one_mul,
    Complex.norm_real]
  exact mul_le_mul_of_nonneg_right (K.norm_coe_le_norm _) (norm_nonneg _)

/-- Slice integrability for `t ↦ K (x - t) * φ t` (`K` continuous, `φ ∈ L₁`). -/
theorem integrable_continuous_mul_lp (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (x : AddCircle (2 * Real.pi)) :
    Integrable (fun t : AddCircle (2 * Real.pi) ↦ K (x - t) * φ t) := by
  have hφ := L1.integrable_coeFn φ
  exact hφ.bdd_mul (K.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ K.norm_coe_le_norm (x - t))

/-- Slice integrability for `t ↦ K t * φ t` (`K` continuous, `φ ∈ L₁`). -/
theorem integrable_continuous_mul_lp_self (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Integrable (fun t : AddCircle (2 * Real.pi) ↦ K t * φ t) := by
  have hφ := L1.integrable_coeFn φ
  exact hφ.bdd_mul K.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ K.norm_coe_le_norm t)

/-- Integral representation `\eqref{repr}`: for $1 \le n$ and $f \in C^\psi_\beta L_1$ with
$(\psi, \beta)$-derivative $\varphi$,
`f x - fourierPartialSum (n - 1) f x = (1 / π) * ∫ t, φ t * psiBetaTailKernel ψ β n (x - t)`. -/
theorem sub_fourierPartialSum_eq_integral {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) {n : ℕ} (hn : 1 ≤ n) {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) (x : AddCircle (2 * Real.pi)) :
    f x - fourierPartialSum (n - 1) f x =
      (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), φ t * psiBetaTailKernel ψ β n (x - t) := by
  obtain ⟨_, a₀, hf_repr⟩ := (isPsiBetaDeriv_iff _ _ _ _).mp hfφ
  have hK_cont : Continuous (psiBetaKernel ψ β) := continuous_psiBetaKernel habs β
  have hTail_cont : Continuous (psiBetaTailKernel ψ β n) :=
    continuous_psiBetaTailKernel habs β n
  let K : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaKernel ψ β, hK_cont⟩
  let KTail : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β n, hTail_cont⟩
  let m : ℕ := n - 1
  have hfourier_coeff (j : ℤ) :
      fourierCoeff (T := 2 * Real.pi) (fun y ↦ (f y : ℂ)) j =
        fourierCoeff (T := 2 * Real.pi) (fun _ : AddCircle (2 * Real.pi) ↦ ((a₀ / 2 : ℝ) : ℂ)) j +
          (1 / (Real.pi : ℂ)) *
            ∫ t : AddCircle (2 * Real.pi), (φ t : ℂ) *
              fourier (T := 2 * Real.pi) (-j) t *
              fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j := by
    have hf_eq : (fun y : AddCircle (2 * Real.pi) ↦ (f y : ℂ)) =
        fun y ↦ ((a₀ / 2 : ℝ) : ℂ) + (1 / (Real.pi : ℂ)) *
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ) := by
      ext y
      have hK_eq : (fun t : AddCircle (2 * Real.pi) ↦ psiBetaKernel ψ β (y - t) * φ t) =
          fun t ↦ K (y - t) * φ t := rfl
      have hint_ofReal : ((∫ t : AddCircle (2 * Real.pi), K (y - t) * φ t : ℝ) : ℂ) =
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ) := by
        simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume)
          (f := fun t : AddCircle (2 * Real.pi) ↦ K (y - t) * φ t)).symm
      rw [hf_repr y, psiBetaIntegral_def, hK_eq, Complex.ofReal_add]
      congr 1
      rw [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one, hint_ofReal]
    have hprod_int := integrable_kernel_prod_lp K φ j
    have hint_c1 : Integrable
        (fun _ : AddCircle (2 * Real.pi) ↦ ((a₀ / 2 : ℝ) : ℂ)) AddCircle.haarAddCircle :=
      integrable_const _
    have hint_c2 : Integrable
        (fun y : AddCircle (2 * Real.pi) ↦ (1 / (Real.pi : ℂ)) *
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ)) AddCircle.haarAddCircle := by
      have hswap : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          ∫ t : AddCircle (2 * Real.pi),
            fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ))
          (volume : Measure (AddCircle (2 * Real.pi))) :=
        hprod_int.integral_prod_left
      have hraw : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ))
          (volume : Measure (AddCircle (2 * Real.pi))) := by
        have hmul_back : (fun y : AddCircle (2 * Real.pi) ↦
            ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ)) =
            fun y ↦ fourier (T := 2 * Real.pi) j y *
              ∫ t : AddCircle (2 * Real.pi),
                fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ) := by
          ext y
          rw [integral_const_mul, ← mul_assoc, ← fourier_add, add_neg_cancel, fourier_zero,
            one_mul]
        rw [hmul_back]
        have hb : ∀ y, ‖fourier (T := 2 * Real.pi) j y‖ ≤ (1 : ℝ) := fun y ↦ by
          rw [fourier_apply, Circle.norm_coe]
        exact hswap.bdd_mul (fourier (T := 2 * Real.pi) j).continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall hb)
      have hsmul : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ))
          (ENNReal.ofReal (2 * Real.pi) • AddCircle.haarAddCircle) := by
        rw [← AddCircle.volume_eq_smul_haarAddCircle]
        exact hraw
      have hhaar : Integrable (fun y : AddCircle (2 * Real.pi) ↦
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ)) AddCircle.haarAddCircle :=
        (integrable_smul_measure (by positivity) ENNReal.ofReal_ne_top).mp hsmul
      exact hhaar.const_mul _
    rw [hf_eq]
    have hadd := congrFun (fourierCoeff.add (T := 2 * Real.pi) hint_c1 hint_c2) j
    change fourierCoeff (T := 2 * Real.pi)
      ((fun _ : AddCircle (2 * Real.pi) ↦ ((a₀ / 2 : ℝ) : ℂ)) +
        fun y ↦ (1 / (Real.pi : ℂ)) *
          ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ)) j = _
    rw [hadd, Pi.add_apply]
    congr 1
    rw [fourierCoeff.const_mul]
    congr 1
    rw [fourierCoeff, AddCircle.integral_haarAddCircle]
    simp only [smul_eq_mul]
    have hint_move : (∫ y : AddCircle (2 * Real.pi), fourier (T := 2 * Real.pi) (-j) y *
        ∫ t : AddCircle (2 * Real.pi), ((K (y - t) * φ t : ℝ) : ℂ)) =
        ∫ y : AddCircle (2 * Real.pi), ∫ t : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ) :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (integral_const_mul _ _).symm)
    rw [hint_move, integral_integral_swap hprod_int]
    have hinner (t : AddCircle (2 * Real.pi)) :
        (∫ y : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (-j) y * ((K (y - t) * φ t : ℝ) : ℂ)) =
          (2 * Real.pi : ℂ) * ((φ t : ℂ) * fourier (T := 2 * Real.pi) (-j) t *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) := by
      have hsub := integral_add_right_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
        (fun u : AddCircle (2 * Real.pi) ↦
          fourier (T := 2 * Real.pi) (-j) u * ((K (u - t) * φ t : ℝ) : ℂ)) t
      rw [← hsub]
      have hrew : (fun u : AddCircle (2 * Real.pi) ↦
          fourier (T := 2 * Real.pi) (-j) (u + t) * ((K (u + t - t) * φ t : ℝ) : ℂ)) =
          fun u ↦ ((2 * Real.pi : ℂ) * ((φ t : ℂ) * fourier (T := 2 * Real.pi) (-j) t)) *
            ((2 * Real.pi : ℂ)⁻¹ * (fourier (T := 2 * Real.pi) (-j) u * (K u : ℂ))) := by
        ext u
        rw [add_sub_cancel_right, fourier_add_arg]
        push_cast
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        field_simp [hpi]
      rw [hrew, integral_const_mul, integral_const_mul]
      have hfcK : (2 * (Real.pi : ℂ))⁻¹ * ∫ u : AddCircle (2 * Real.pi),
          fourier (T := 2 * Real.pi) (-j) u * (K u : ℂ) =
          fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j := by
        rw [fourierCoeff, AddCircle.integral_haarAddCircle, Complex.real_smul]
        simp [K, smul_eq_mul]
      rw [hfcK, mul_assoc]
    simp_rw [hinner, integral_const_mul]
    rw [Complex.real_smul]
    push_cast
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    rw [inv_mul_cancel_left₀ hpi]
  have hS : fourierPartialSum m f x =
      a₀ / 2 + (1 / Real.pi) *
        ∫ t : AddCircle (2 * Real.pi),
          (psiBetaKernel ψ β (x - t) - psiBetaTailKernel ψ β n (x - t)) * φ t := by
    rw [fourierPartialSum_apply, AddCircle.circlePartialSum_apply]
    simp_rw [smul_eq_mul, hfourier_coeff, mul_add, Finset.sum_add_distrib]
    have hconst_sum : (∑ j ∈ Finset.Icc (-(m : ℤ)) m, fourier (T := 2 * Real.pi) j x *
        fourierCoeff (T := 2 * Real.pi) (fun _ ↦ ((a₀ / 2 : ℝ) : ℂ)) j) = ((a₀ / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_eq_single (0 : ℤ)]
      · simp [fourierCoeff_const]
      · intro j _ hj; simp [fourierCoeff_const, Pi.single_eq_of_ne hj]
      · intro h0; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h0
    have h_int_t (j : ℤ) : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        (φ t : ℂ) * (fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
          fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j)) := by
      have hφc : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (φ t : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn φ)
      have hcont_j : Continuous fun t : AddCircle (2 * Real.pi) ↦
          fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j := by
        fun_prop
      have hb : ∀ t : AddCircle (2 * Real.pi),
          ‖fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j‖ ≤
            ‖fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j‖ := fun t ↦ by
        rw [norm_mul, norm_mul, fourier_apply, fourier_apply, Circle.norm_coe, Circle.norm_coe,
          one_mul, one_mul]
      have hint_swap := hφc.bdd_mul hcont_j.aestronglyMeasurable (Filter.Eventually.of_forall hb)
      exact hint_swap.congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
    have hrew_sum : (∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        fourier (T := 2 * Real.pi) j x * ((1 / (Real.pi : ℂ)) *
          ∫ t : AddCircle (2 * Real.pi), (φ t : ℂ) * fourier (T := 2 * Real.pi) (-j) t *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j)) =
        (1 / (Real.pi : ℂ)) * ∫ t : AddCircle (2 * Real.pi), ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          (φ t : ℂ) * (fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) := by
      have heach (j : ℤ) :
          fourier (T := 2 * Real.pi) j x * ((1 / (Real.pi : ℂ)) *
            ∫ t : AddCircle (2 * Real.pi), (φ t : ℂ) * fourier (T := 2 * Real.pi) (-j) t *
              fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) =
            (1 / (Real.pi : ℂ)) * ∫ t : AddCircle (2 * Real.pi),
              (φ t : ℂ) * (fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
                fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) := by
        rw [mul_left_comm, ← integral_const_mul]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
      rw [Finset.sum_congr rfl fun j _ ↦ heach j, ← Finset.mul_sum,
        ← integral_finsetSum _ fun j _ ↦ h_int_t j]
    rw [hconst_sum, hrew_sum, Complex.add_re, Complex.ofReal_re]
    congr 1
    have hfactor : (fun t : AddCircle (2 * Real.pi) ↦ ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        (φ t : ℂ) * (fourier (T := 2 * Real.pi) j x * fourier (T := 2 * Real.pi) (-j) t *
          fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j)) =
        fun t ↦ (φ t : ℂ) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          fourier (T := 2 * Real.pi) j (x - t) *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j := by
      ext t
      rw [← Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_eq_add_neg, fourier_add_arg]
      have hneg : fourier (T := 2 * Real.pi) j (-t) = fourier (T := 2 * Real.pi) (-j) t := by
        simp only [fourier_apply, smul_neg, neg_smul]
      rw [hneg]
    rw [hfactor]
    have hint_c : Integrable (fun t : AddCircle (2 * Real.pi) ↦
        (φ t : ℂ) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          fourier (T := 2 * Real.pi) j (x - t) *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) := by
      have hφc : Integrable (fun t : AddCircle (2 * Real.pi) ↦ (φ t : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp (L1.integrable_coeFn φ)
      have hcont_sum : Continuous (fun t : AddCircle (2 * Real.pi) ↦
          ∑ j ∈ Finset.Icc (-(m : ℤ)) m, fourier (T := 2 * Real.pi) j (x - t) *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j) := by
        fun_prop
      have hb : ∀ t : AddCircle (2 * Real.pi),
          ‖∑ j ∈ Finset.Icc (-(m : ℤ)) m, fourier (T := 2 * Real.pi) j (x - t) *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j‖ ≤
            ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
              ‖fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j‖ := fun t ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ by
          rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul])
      exact (hφc.bdd_mul hcont_sum.aestronglyMeasurable
        (Filter.Eventually.of_forall hb)).congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
    have hre_mul : ((1 / (Real.pi : ℂ)) * ∫ t : AddCircle (2 * Real.pi),
        (φ t : ℂ) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
          fourier (T := 2 * Real.pi) j (x - t) *
            fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j).re =
        (1 / Real.pi) * (∫ t : AddCircle (2 * Real.pi),
          (φ t : ℂ) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
            fourier (T := 2 * Real.pi) j (x - t) *
              fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j).re := by
      rw [show (1 / (Real.pi : ℂ)) = ((1 / Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    rw [hre_mul]
    congr 1
    change Complex.reCLM (∫ t : AddCircle (2 * Real.pi), _) = _
    rw [← Complex.reCLM.integral_comp_comm hint_c]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    change ((φ t : ℂ) * ∑ j ∈ Finset.Icc (-(m : ℤ)) m,
        fourier (T := 2 * Real.pi) j (x - t) *
          fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaKernel ψ β u : ℂ)) j).re = _
    rw [Complex.re_ofReal_mul, sum_fourier_mul_fourierCoeff_psiBetaKernel habs β hn (x - t),
      mul_comm]
  rw [hf_repr x, psiBetaIntegral_def, hS]
  have hint1 : Integrable (fun t : AddCircle (2 * Real.pi) ↦ psiBetaKernel ψ β (x - t) * φ t) :=
    integrable_continuous_mul_lp K φ x
  have hint2 : Integrable
      (fun t : AddCircle (2 * Real.pi) ↦ psiBetaTailKernel ψ β n (x - t) * φ t) :=
    integrable_continuous_mul_lp KTail φ x
  have hint_diff : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      (psiBetaKernel ψ β (x - t) - psiBetaTailKernel ψ β n (x - t)) * φ t) :=
    (hint1.sub hint2).congr (Filter.Eventually.of_forall fun t ↦ by simp [sub_mul])
  have hsub_int : (∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) * φ t) -
      (∫ t : AddCircle (2 * Real.pi),
        (psiBetaKernel ψ β (x - t) - psiBetaTailKernel ψ β n (x - t)) * φ t) =
      ∫ t : AddCircle (2 * Real.pi), φ t * psiBetaTailKernel ψ β n (x - t) := by
    rw [← integral_sub hint1 hint_diff]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    ring
  calc (a₀ / 2 + (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) * φ t) -
      (a₀ / 2 + (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi),
        (psiBetaKernel ψ β (x - t) - psiBetaTailKernel ψ β n (x - t)) * φ t)
      = (1 / Real.pi) *
          ((∫ t : AddCircle (2 * Real.pi), psiBetaKernel ψ β (x - t) * φ t) -
            (∫ t : AddCircle (2 * Real.pi),
              (psiBetaKernel ψ β (x - t) - psiBetaTailKernel ψ β n (x - t)) * φ t)) := by ring
    _ = (1 / Real.pi) * ∫ t : AddCircle (2 * Real.pi), φ t * psiBetaTailKernel ψ β n (x - t) := by
        rw [hsub_int]

private lemma integral_fourier_mul_psiBetaTailKernel_eq_zero {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {j : ℤ} (hj : |j| < (n : ℤ)) (x : AddCircle (2 * Real.pi)) :
    (∫ t : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) j t * (psiBetaTailKernel ψ β n (x - t) : ℂ)) = 0 := by
  have hsub := integral_sub_left_eq_self (μ := (volume : Measure (AddCircle (2 * Real.pi))))
    (fun u : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) j (x - u) * (psiBetaTailKernel ψ β n u : ℂ)) x
  have hrew : (fun t : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) j (x - (x - t)) * (psiBetaTailKernel ψ β n (x - t) : ℂ)) =
      fun t ↦ fourier (T := 2 * Real.pi) j t * (psiBetaTailKernel ψ β n (x - t) : ℂ) := by
    ext t; simp [sub_sub_cancel]
  rw [← hrew, hsub]
  have hfac : (fun u : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) j (x - u) * (psiBetaTailKernel ψ β n u : ℂ)) =
      fun u ↦ ((2 * Real.pi : ℂ) * fourier (T := 2 * Real.pi) j x) *
        ((2 * Real.pi : ℂ)⁻¹ * (fourier (T := 2 * Real.pi) (-j) u *
          (psiBetaTailKernel ψ β n u : ℂ))) := by
    ext u
    rw [sub_eq_add_neg, fourier_add_arg]
    have hneg : fourier (T := 2 * Real.pi) j (-u) = fourier (T := 2 * Real.pi) (-j) u := by
      simp only [fourier_apply, smul_neg, neg_smul]
    rw [hneg]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  rw [hfac, integral_const_mul, integral_const_mul]
  have hfc : (2 * (Real.pi : ℂ))⁻¹ * ∫ u : AddCircle (2 * Real.pi),
      fourier (T := 2 * Real.pi) (-j) u * (psiBetaTailKernel ψ β n u : ℂ) =
      fourierCoeff (T := 2 * Real.pi) (fun u ↦ (psiBetaTailKernel ψ β n u : ℂ)) j := by
    rw [fourierCoeff, AddCircle.integral_haarAddCircle, Complex.real_smul]
    simp [smul_eq_mul]
  rw [hfc, fourierCoeff_psiBetaTailKernel_eq_zero habs β hn hj, mul_zero]

/-- Orthogonality of `psiBetaTailKernel ψ β n (x - ·)` to every
`P ∈ AddCircle.realTrigPolySubspace (2 * π) (n - 1)`. -/
theorem integral_trigPoly_mul_psiBetaTailKernel_eq_zero {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1))
    (x : AddCircle (2 * Real.pi)) :
    (∫ t : AddCircle (2 * Real.pi), P t * psiBetaTailKernel ψ β n (x - t)) = 0 := by
  have hTail_cont : Continuous (psiBetaTailKernel ψ β n) :=
    continuous_psiBetaTailKernel habs β n
  have hint_c (k : ℕ) : Integrable (fun t : AddCircle (2 * Real.pi) ↦
      fourier (T := 2 * Real.pi) (k : ℤ) t * (psiBetaTailKernel ψ β n (x - t) : ℂ)) :=
    Continuous.integrable_of_hasCompactSupport
      (((fourier (T := 2 * Real.pi) (k : ℤ)).continuous).mul
        (Complex.continuous_ofReal.comp (hTail_cont.comp (continuous_const.sub continuous_id))))
      (.of_compactSpace _)
  rw [AddCircle.realTrigPolySubspace_def] at hP
  induction hP using Submodule.span_induction with
  | mem Q hQ =>
    rcases hQ with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · have hk' : k ≤ n - 1 := hk
      have hklt : |(k : ℤ)| < (n : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg k)]
        omega
      have hz := integral_fourier_mul_psiBetaTailKernel_eq_zero habs β hn hklt x
      have hre := congrArg Complex.reCLM hz
      rw [← Complex.reCLM.integral_comp_comm (hint_c k), map_zero] at hre
      convert hre using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change AddCircle.realFourierCos (2 * Real.pi) k t * psiBetaTailKernel ψ β n (x - t) =
        (fourier (T := 2 * Real.pi) (k : ℤ) t * (psiBetaTailKernel ψ β n (x - t) : ℂ)).re
      rw [AddCircle.realFourierCos_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
    · have hk' : k ≤ n - 1 := hk
      have hklt : |(k : ℤ)| < (n : ℤ) := by
        rw [abs_of_nonneg (Int.natCast_nonneg k)]
        omega
      have hz := integral_fourier_mul_psiBetaTailKernel_eq_zero habs β hn hklt x
      have him := congrArg Complex.imCLM hz
      rw [← Complex.imCLM.integral_comp_comm (hint_c k), map_zero] at him
      convert him using 1
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      change AddCircle.realFourierSin (2 * Real.pi) k t * psiBetaTailKernel ψ β n (x - t) =
        (fourier (T := 2 * Real.pi) (k : ℤ) t * (psiBetaTailKernel ψ β n (x - t) : ℂ)).im
      rw [AddCircle.realFourierSin_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, zero_add]
  | zero => simp
  | add P₁ P₂ _ _ ih₁ ih₂ =>
    have hint (Q : C(AddCircle (2 * Real.pi), ℝ)) :
        Integrable (fun t : AddCircle (2 * Real.pi) ↦ Q t * psiBetaTailKernel ψ β n (x - t)) :=
      Continuous.integrable_of_hasCompactSupport
        (Q.continuous.mul (hTail_cont.comp (continuous_const.sub continuous_id)))
        (.of_compactSpace _)
    simp_rw [ContinuousMap.add_apply, add_mul]
    rw [integral_add (hint P₁) (hint P₂), ih₁, ih₂, add_zero]
  | smul c Q _ ih =>
    simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
    rw [integral_const_mul, ih, mul_zero]

/-- Shifted integral representation `\eqref{for1}` for any
`P ∈ AddCircle.realTrigPolySubspace (2 * π) (n - 1)`. -/
theorem sub_fourierPartialSum_eq_integral_sub_trigPoly {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) {P : C(AddCircle (2 * Real.pi), ℝ)}
    (hP : P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1))
    (x : AddCircle (2 * Real.pi)) :
    f x - fourierPartialSum (n - 1) f x =
      (1 / Real.pi) *
        ∫ t : AddCircle (2 * Real.pi), (φ t - P t) * psiBetaTailKernel ψ β n (x - t) := by
  rw [sub_fourierPartialSum_eq_integral habs β hn hfφ x]
  have hTail_cont : Continuous (psiBetaTailKernel ψ β n) :=
    continuous_psiBetaTailKernel habs β n
  let KTail : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β n, hTail_cont⟩
  have hint1 : Integrable
      (fun t : AddCircle (2 * Real.pi) ↦ φ t * psiBetaTailKernel ψ β n (x - t)) :=
    (integrable_continuous_mul_lp KTail φ x).congr
      (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
  have hint2 : Integrable
      (fun t : AddCircle (2 * Real.pi) ↦ P t * psiBetaTailKernel ψ β n (x - t)) :=
    Continuous.integrable_of_hasCompactSupport
      (P.continuous.mul (hTail_cont.comp (continuous_const.sub continuous_id)))
      (.of_compactSpace _)
  have horth := integral_trigPoly_mul_psiBetaTailKernel_eq_zero habs β hn hP x
  congr 1
  simp_rw [sub_mul]
  rw [integral_sub hint1 hint2, horth, sub_zero]

/-- $L_1$-$L_\infty$ Hölder bound `\eqref{HolderIneq}`:
`|∫ t, K (x - t) * φ t| ≤ ‖K‖ * ‖φ‖` for continuous `K` and `φ ∈ L₁`. -/
theorem norm_integral_mul_kernel_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (x : AddCircle (2 * Real.pi)) :
    |∫ t : AddCircle (2 * Real.pi), K (x - t) * φ t| ≤ ‖K‖ * ‖φ‖ := by
  have hnorm : ‖φ‖ = ∫ t : AddCircle (2 * Real.pi), |φ t| := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
  have hint_norm : Integrable (fun t : AddCircle (2 * Real.pi) ↦ ‖K‖ * |φ t|) :=
    (L1.integrable_coeFn φ).norm.const_mul ‖K‖
  calc |∫ t : AddCircle (2 * Real.pi), K (x - t) * φ t|
      ≤ ∫ t : AddCircle (2 * Real.pi), ‖K (x - t) * φ t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t : AddCircle (2 * Real.pi), ‖K‖ * |φ t| := by
        refine integral_mono (integrable_continuous_mul_lp K φ x).norm hint_norm fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _).symm.trans_le (K.norm_coe_le_norm _)) (abs_nonneg _)
    _ = ‖K‖ * ∫ t : AddCircle (2 * Real.pi), |φ t| := integral_const_mul _ _
    _ = ‖K‖ * ‖φ‖ := by rw [hnorm]

/-- $L_1$-$L_\infty$ Hölder bound for `t ↦ K t * φ t`:
`|∫ t, K t * φ t| ≤ ‖K‖ * ‖φ‖` for continuous `K` and `φ ∈ L₁`. -/
theorem norm_integral_mul_kernel_self_le (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    |∫ t : AddCircle (2 * Real.pi), K t * φ t| ≤ ‖K‖ * ‖φ‖ := by
  have hnorm : ‖φ‖ = ∫ t : AddCircle (2 * Real.pi), |φ t| := by
    rw [MeasureTheory.L1.norm_eq_integral_norm]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ Real.norm_eq_abs _)
  have hint_norm : Integrable (fun t : AddCircle (2 * Real.pi) ↦ ‖K‖ * |φ t|) :=
    (L1.integrable_coeFn φ).norm.const_mul ‖K‖
  calc |∫ t : AddCircle (2 * Real.pi), K t * φ t|
      ≤ ∫ t : AddCircle (2 * Real.pi), ‖K t * φ t‖ := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
    _ ≤ ∫ t : AddCircle (2 * Real.pi), ‖K‖ * |φ t| := by
        refine integral_mono (integrable_continuous_mul_lp_self K φ).norm hint_norm fun t ↦ ?_
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right
          ((Real.norm_eq_abs _).symm.trans_le (K.norm_coe_le_norm t)) (abs_nonneg _)
    _ = ‖K‖ * ∫ t : AddCircle (2 * Real.pi), |φ t| := integral_const_mul _ _
    _ = ‖K‖ * ‖φ‖ := by rw [hnorm]

/-- Continuity of `x ↦ ∫ t, K (x - t) * φ t` for continuous `K` and `φ ∈ L₁`. -/
theorem continuous_integral_mul_kernel (K : C(AddCircle (2 * Real.pi), ℝ))
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Continuous fun x : AddCircle (2 * Real.pi) ↦
      ∫ t : AddCircle (2 * Real.pi), K (x - t) * φ t := by
  have hconv : Continuous (K ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] fun t ↦ φ t) :=
    (HasCompactSupport.of_compactSpace K).continuous_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
      K.continuous (L1.integrable_coeFn φ).locallyIntegrable
  convert hconv using 1
  ext x
  rw [MeasureTheory.convolution_eq_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp [ContinuousLinearMap.mul_apply']

/-- Continuity of `psiBetaIntegral ψ β φ` when `∑ |ψ k| < ∞`. -/
theorem continuous_psiBetaIntegral {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    Continuous (psiBetaIntegral ψ β φ) := by
  have hK : Continuous (psiBetaKernel ψ β) := continuous_psiBetaKernel habs β
  rw [show psiBetaIntegral ψ β φ = fun x ↦ (1 / Real.pi) *
      ∫ t : AddCircle (2 * Real.pi),
        (⟨psiBetaKernel ψ β, hK⟩ : C(AddCircle (2 * Real.pi), ℝ)) (x - t) * φ t from
    funext fun x ↦ psiBetaIntegral_def ψ β φ x]
  exact continuous_const.mul (continuous_integral_mul_kernel ⟨psiBetaKernel ψ β, hK⟩ φ)

/-- Continuous-map bundle for `psiBetaIntegral ψ β φ` when `∑ |ψ k| < ∞`. -/
def psiBetaIntegralC {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    C(AddCircle (2 * Real.pi), ℝ) :=
  ⟨psiBetaIntegral ψ β φ, continuous_psiBetaIntegral habs β φ⟩

/-- Pointwise evaluation of `psiBetaIntegralC`. -/
@[simp, grind =]
theorem psiBetaIntegralC_apply {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) (x : AddCircle (2 * Real.pi)) :
    psiBetaIntegralC habs β φ x = psiBetaIntegral ψ β φ x := by
  rfl

/-- `psiBetaIntegralC habs β φ` has `(ψ, β)`-derivative `φ` whenever `∫ φ = 0`. -/
theorem isPsiBetaDeriv_psiBetaIntegralC {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ)
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hmean : ∫ t : AddCircle (2 * Real.pi), φ t = 0) :
    IsPsiBetaDeriv ψ β (psiBetaIntegralC habs β φ) φ :=
  (isPsiBetaDeriv_iff _ _ _ _).mpr ⟨hmean, 0, fun x ↦ by simp⟩

/-- `psiBetaIntegralC habs β φ ∈ psiBetaUnitBall ψ β` whenever `∫ φ = 0` and `‖φ‖ ≤ 1`. -/
theorem psiBetaIntegralC_mem_psiBetaUnitBall {ψ : ℕ → ℝ} (habs : Summable fun k : ℕ ↦ |ψ k|)
    (β : ℝ) {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hmean : ∫ t : AddCircle (2 * Real.pi), φ t = 0) (hnorm : ‖φ‖ ≤ 1) :
    psiBetaIntegralC habs β φ ∈ psiBetaUnitBall ψ β :=
  (mem_psiBetaUnitBall_iff _ _ _).mpr ⟨φ, isPsiBetaDeriv_psiBetaIntegralC habs β hmean, hnorm⟩

/-- Existence of a best $L_1$ trigonometric approximant in
`AddCircle.realTrigPolySubspace (2 * π) (n - 1)` for `1 ≤ n`. -/
theorem exists_bestL1TrigApprox {n : ℕ} (hn : 1 ≤ n)
    (φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))) :
    ∃ P ∈ AddCircle.realTrigPolySubspace (2 * Real.pi) (n - 1),
      ‖φ - ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ P‖ =
        bestL1TrigError n φ := by
  have hprox : NormedSpace.IsProximinal (trigPolyLpSubspace (n - 1) :
      Set (Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))))) :=
    (trigPolyLpSubspace (n - 1)).isProximinal_of_finiteDimensional
  obtain ⟨g, hg, hdist⟩ := (NormedSpace.isProximinal_iff.mp hprox) φ
  obtain ⟨P, hP, rfl⟩ := mem_trigPolyLpSubspace_iff.mp hg
  refine ⟨P, hP, ?_⟩
  rw [bestL1TrigError_of_one_le hn, ← dist_eq_norm]
  exact hdist

/-- Norm estimate `\eqref{for2}`:
`‖f - fourierPartialSum (n - 1) f‖ ≤ (1 / π) * kernelI1 ψ β n * bestL1TrigError n φ`. -/
theorem norm_sub_fourierPartialSum_le_kernelI1_mul_bestL1TrigError {ψ : ℕ → ℝ}
    (habs : Summable fun k : ℕ ↦ |ψ k|) (β : ℝ) {n : ℕ} (hn : 1 ≤ n)
    {f : C(AddCircle (2 * Real.pi), ℝ)}
    {φ : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi)))}
    (hfφ : IsPsiBetaDeriv ψ β f φ) :
    ‖f - fourierPartialSum (n - 1) f‖ ≤
      (1 / Real.pi) * kernelI1 ψ β n * bestL1TrigError n φ := by
  obtain ⟨P, hP, hP_norm⟩ := exists_bestL1TrigApprox hn φ
  have hTail_cont : Continuous (psiBetaTailKernel ψ β n) :=
    continuous_psiBetaTailKernel habs β n
  let KTail : C(AddCircle (2 * Real.pi), ℝ) := ⟨psiBetaTailKernel ψ β n, hTail_cont⟩
  let g : Lp ℝ 1 (volume : Measure (AddCircle (2 * Real.pi))) :=
    ContinuousMap.toLp (1 : ℝ≥0∞) (volume : Measure (AddCircle (2 * Real.pi))) ℝ P
  rw [ContinuousMap.norm_eq_iSup_norm]
  refine ciSup_le fun x ↦ ?_
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs,
    sub_fourierPartialSum_eq_integral_sub_trigPoly habs β hn hfφ hP x]
  have hae : (fun t : AddCircle (2 * Real.pi) ↦
        (φ t - P t) * psiBetaTailKernel ψ β n (x - t)) =ᵐ[volume]
      fun t : AddCircle (2 * Real.pi) ↦ KTail (x - t) * (φ - g) t := by
    have h1 := Lp.coeFn_sub φ g
    have h2 := ContinuousMap.coeFn_toLp (E := ℝ) (p := (1 : ℝ≥0∞))
      (μ := (volume : Measure (AddCircle (2 * Real.pi)))) (𝕜 := ℝ) P
    filter_upwards [h1, h2] with t ht1 ht2
    have hgt : g t = P t := ht2
    rw [ht1, Pi.sub_apply, hgt]
    change (φ t - P t) * KTail (x - t) = KTail (x - t) * (φ t - P t)
    ring
  rw [abs_mul, abs_of_nonneg (by positivity), integral_congr_ae hae]
  calc (1 / Real.pi) * |∫ t : AddCircle (2 * Real.pi), KTail (x - t) * (φ - g) t|
      ≤ (1 / Real.pi) * (‖KTail‖ * ‖φ - g‖) := by
        gcongr
        exact norm_integral_mul_kernel_le KTail (φ - g) x
    _ = (1 / Real.pi) * kernelI1 ψ β n * bestL1TrigError n φ := by
        rw [kernelI1_eq_norm hTail_cont, hP_norm]
        ring

end

end

end Papers.arxiv_2301_02017

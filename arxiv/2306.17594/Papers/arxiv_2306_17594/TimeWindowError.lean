module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, Manfred
   Tasche, "On numerical realizations of Shannon's sampling theorem", arXiv:2306.17594,
   https://arxiv.org/abs/2306.17594, DOI: https://doi.org/10.1007/s43670-024-00087-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17594.TimeWindowFT
public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith

/-!
# General Error Bound and cKB Auxiliary Estimates for Time-Window Regularization

Formalization of the general time-window error estimate and the analytical auxiliary bounds for
`φ_cKB` in Section 4 of Melanie Kircheis,
Daniel Potts, and Manfred Tasche, *On numerical realizations of Shannon's sampling theorem*
(`arXiv:2306.17594`), under standard Lean axioms.

## Main declarations

* General time-window error bound:
  `regShannon_error_bound_of_aliasing_le`
* Analytical auxiliary bounds for `φ_cKB`:
  `cKB_eta_bracket`, `exp_div_mul_besselI_sub_one_lt`

The cKB exponential error bound (`cKBRegShannon_error_bound`) is proved in `TimeWindowBounds.lean`,
the repaired `sinh`-window bound (`sinhRegShannon_error_bound`) in `SinhWindowError.lean`, and the
Section 4 counterexamples in `TimeWindowErrata.lean`.
-/

public section
noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2306_17594

/-! ### 1. General Time-Window Error Estimate -/

/-- Master aliasing-and-truncation error bound for any time window `φ ∈ Φ_{m/L}` whose Fourier
transform `φHat` is integrable on `ℝ`: if the main-lobe discrepancy plus the `j ≠ 0` aliasing
tail is uniformly bounded by `M` on `[-N/2, N/2]`, then
`‖f t - regShannonSum L φ f t‖ ≤ Real.sqrt N * M * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)`. -/
theorem regShannon_error_bound_of_aliasing_le {N L : ℝ} (hN : 0 < N) (hNL : N < L) {m : ℕ}
    (hm : 2 ≤ m) {φ : ℝ → ℝ} (hφ : IsTimeWindow L m φ)
    (hφHat_int : Integrable (fun v : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * v * s)) volume)
    {M : ℝ} (hM_nonneg : 0 ≤ M)
    (hM : ∀ v ∈ Icc (-N / 2) (N / 2),
      |1 - ∫ u in (v - L / 2)..(v + L / 2), ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * u * s)| +
        (∑' j : ℤ, if j = 0 then (0 : ℝ) else
          |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2),
            ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * u * s)|) ≤ M)
    {f : ℝ → ℂ} (hf_cont : Continuous f) (hf : IsBandlimitedHalfN N f) (t : ℝ) :
    ‖f t - regShannonSum L φ f t‖ ≤ Real.sqrt N * M * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
  have hL : 0 < L := lt_trans hN hNL
  have hpw : MeasureTheory.IsPaleyWiener (N / 2) f := isBandlimitedHalfN_iff.mp hf
  set u : Lp ℂ 2 (volume : Measure ℝ) := hpw.memLp_two.toLp f
  set fHat : ℝ → ℂ := (Lp.fourierTransformₗᵢ ℝ ℂ u : ℝ → ℂ)
  have hf_rep : ∀ x : ℝ, f x =
      ∫ v in Icc (-N / 2) (N / 2),
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)) := by
    intro x
    rw [hpw.eq_paleyWienerExt_of_continuous hf_cont x, MeasureTheory.Lp.paleyWienerExt_apply]
    have hneg : -(N / 2) = -N / 2 := by ring
    rw [hneg]
  obtain ⟨_, S, _, hS1⟩ := regShannonSum_localized_support hL hφ (fun _ : ℝ ↦ (1 : ℂ)) t
  have hker_zero : ∀ k : ℤ, k ∉ S → regSincKernel L φ (t - (k : ℝ) / L) = 0 := by
    intro k hk
    by_contra hne
    apply hk (hS1 k ?_)
    rw [one_mul]
    exact Complex.ofReal_ne_zero.mpr hne
  have hsum_finite : regShannonSum L φ f t =
      ∑ k ∈ S, f ((k : ℝ) / L) * (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
    rw [regShannonSum_apply]
    refine tsum_eq_sum fun k hk ↦ ?_
    rw [hker_zero k hk, Complex.ofReal_zero, mul_zero]
  have hint_fHat : IntegrableOn fHat (Icc (-N / 2) (N / 2)) volume := by
    have hfin : Fact (volume (Icc (-N / 2) (N / 2)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    exact ((Lp.memLp (Lp.fourierTransformₗᵢ ℝ ℂ u)).restrict (Icc (-N / 2) (N / 2))).integrable
      one_le_two
  have hint_term : ∀ x : ℝ, Integrable (fun v : ℝ ↦
      fHat v * Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ)))
      (volume.restrict (Icc (-N / 2) (N / 2))) := by
    intro x
    refine hint_fHat.norm.mono'
      (hint_fHat.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with v
    rw [norm_mul]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (x : ℂ) * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [hexp1, mul_one]
  let φHat : ℝ → ℝ := fun w : ℝ ↦ ∫ s : ℝ, φ s * Real.cos (2 * Real.pi * w * s)
  let K : ℝ → ℂ := fun v : ℝ ↦
    1 - ∑' j : ℤ, Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
      ((∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u : ℝ) : ℂ)
  have hdiff_int : f t - regShannonSum L φ f t =
      ∫ v in Icc (-N / 2) (N / 2),
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ)) * K v := by
    rw [hsum_finite, hf_rep t]
    simp_rw [hf_rep]
    have hint_fin : ∀ S' : Finset ℤ, Integrable (fun v : ℝ ↦
        ∑ k ∈ S', fHat v *
          Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ)) *
          (regSincKernel L φ (t - (k : ℝ) / L) : ℂ))
        (volume.restrict (Icc (-N / 2) (N / 2))) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => simp
      | @insert a S'' ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hint_term ((a : ℝ) / L)).mul_const _).add ih
    have hfin_int_aux : ∀ S' : Finset ℤ, (∑ k ∈ S', (∫ v in Icc (-N / 2) (N / 2),
        fHat v * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ))) *
        (regSincKernel L φ (t - (k : ℝ) / L) : ℂ)) =
        ∫ v in Icc (-N / 2) (N / 2), ∑ k ∈ S',
          fHat v * Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ)) *
            (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => simp
      | @insert a S'' ha ih =>
        simp only [Finset.sum_insert ha]
        rw [← integral_mul_const, ih,
          ← integral_add ((hint_term ((a : ℝ) / L)).mul_const _) (hint_fin S'')]
    have hfin_int := hfin_int_aux S
    rw [hfin_int, ← integral_sub (hint_term t) (hint_fin S)]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    dsimp only
    have hsum_all : (∑ k ∈ S, fHat v *
        Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) / L : ℝ) : ℂ) * (v : ℂ)) *
        (regSincKernel L φ (t - (k : ℝ) / L) : ℂ)) =
        fHat v * ∑' k : ℤ, (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ)) := by
      have htsum_S : (∑' k : ℤ, (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ))) =
          ∑ k ∈ S, (regSincKernel L φ (t - (k : ℝ) / L) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * ((k : ℝ) / L : ℂ) * (v : ℂ)) := by
        refine tsum_eq_sum fun k hk ↦ ?_
        rw [hker_zero k hk, Complex.ofReal_zero, zero_mul]
      rw [htsum_S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      push_cast; ring
    rw [hsum_all, poisson_summation_regSincKernel hL hm hφ hφHat_int t v]
    dsimp only [K, φHat]
    ring
  have hK_le : ∀ v ∈ Icc (-N / 2) (N / 2), ‖K v‖ ≤ M := by
    intro v hv
    let S0 : Set ℤ := ({0} : Finset ℤ)
    have hc_sum : Summable (fun j : ℤ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ)) *
          ((∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u : ℝ) : ℂ)) := by
      refine Summable.of_norm_bounded (summable_interval_integral_of_integrable hφHat_int hL v)
        fun j ↦ ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * (j : ℂ) * (L : ℂ) * (t : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
      rw [hexp1, one_mul]
    dsimp only [K]
    rw [← hc_sum.sum_add_tsum_compl (s := ({0} : Finset ℤ)), Finset.sum_singleton]
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, one_mul, sub_zero]
    have hsplit : 1 - (((∫ u in (v - L / 2)..(v + L / 2), φHat u : ℝ) : ℂ) +
        ∑' j : ↥(S0ᶜ),
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (L : ℂ) * (t : ℂ)) *
            ((∫ u in (v - ((j : ℤ) : ℝ) * L - L / 2)..(v - ((j : ℤ) : ℝ) * L + L / 2),
              φHat u : ℝ) : ℂ)) =
        (((1 - ∫ u in (v - L / 2)..(v + L / 2), φHat u : ℝ) : ℂ)) -
        ∑' j : ↥(S0ᶜ),
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (L : ℂ) * (t : ℂ)) *
            ((∫ u in (v - ((j : ℤ) : ℝ) * L - L / 2)..(v - ((j : ℤ) : ℝ) * L + L / 2),
              φHat u : ℝ) : ℂ) := by
      push_cast; ring
    rw [hsplit]
    have htri := norm_sub_le
      (((1 - ∫ u in (v - L / 2)..(v + L / 2), φHat u : ℝ) : ℂ))
      (∑' j : ↥(S0ᶜ),
        Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (L : ℂ) * (t : ℂ)) *
          ((∫ u in (v - ((j : ℤ) : ℝ) * L - L / 2)..(v - ((j : ℤ) : ℝ) * L + L / 2),
            φHat u : ℝ) : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at htri
    have htail_norm :
        ‖∑' j : ↥(S0ᶜ),
          Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (L : ℂ) * (t : ℂ)) *
            ((∫ u in (v - ((j : ℤ) : ℝ) * L - L / 2)..(v - ((j : ℤ) : ℝ) * L + L / 2),
              φHat u : ℝ) : ℂ)‖ ≤
        ∑' j : ℤ, if j = 0 then (0 : ℝ) else
          |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u| := by
      have hindicator : (∑' j : ℤ, if j = 0 then (0 : ℝ) else
          |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u|) =
          ∑' j : ↥(S0ᶜ),
            |∫ u in (v - ((j : ℤ) : ℝ) * L - L / 2)..(v - ((j : ℤ) : ℝ) * L + L / 2), φHat u| := by
        symm
        refine (tsum_subtype (S0ᶜ)
          (fun j : ℤ ↦
            |∫ u in (v - (j : ℝ) * L - L / 2)..(v - (j : ℝ) * L + L / 2), φHat u|)).trans ?_
        congr 1 with j
        simp [S0, Set.indicator_apply, ite_not]
      rw [hindicator]
      refine (norm_tsum_le_tsum_norm (hc_sum.subtype _ |>.norm)).trans
        ((hc_sum.subtype _).norm.tsum_le_tsum (fun j ↦ ?_)
          ((summable_interval_integral_of_integrable hφHat_int hL v).subtype _))
      dsimp only [Function.comp_apply]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hexp1 : ‖Complex.exp (-2 * Real.pi * Complex.I * ((j : ℤ) : ℂ) * (L : ℂ) * (t : ℂ))‖ =
          1 := by
        rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
      rw [hexp1, one_mul]
    linarith [hM v hv]
  have hbound1 :
      ‖f t - regShannonSum L φ f t‖ ≤ M * ∫ v in Icc (-N / 2) (N / 2), ‖fHat v‖ := by
    rw [hdiff_int, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint_fHat.norm.const_mul M) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
    rw [norm_mul, norm_mul]
    have hexp1 : ‖Complex.exp (2 * Real.pi * Complex.I * (t : ℂ) * (v : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]; simp [Complex.mul_re, Complex.mul_im]
    rw [hexp1, mul_one, mul_comm]
    exact mul_le_mul_of_nonneg_right (hK_le v hv) (norm_nonneg _)
  have hfHat_memLp : MemLp fHat 2 volume := Lp.memLp _
  have hfHat_sq_int : Integrable (fun v : ℝ ↦ ‖fHat v‖ ^ 2) volume :=
    hfHat_memLp.norm.integrable_sq
  have hfHat_sq_Icc : IntegrableOn (fun v : ℝ ↦ ‖fHat v‖ ^ 2) (Icc (-N / 2) (N / 2)) volume :=
    hfHat_sq_int.integrableOn
  have hcs :
      ∫ v in Icc (-N / 2) (N / 2), ‖fHat v‖ ≤ Real.sqrt N * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by
    set A : ℝ := ∫ v in Icc (-N / 2) (N / 2), ‖fHat v‖
    set B : ℝ := ∫ v in Icc (-N / 2) (N / 2), ‖fHat v‖ ^ 2
    have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
    have hB_nonneg : 0 ≤ B := integral_nonneg fun _ ↦ sq_nonneg _
    have hvol : (volume.restrict (Icc (-N / 2) (N / 2))).real univ = N := by
      rw [Measure.real, Measure.restrict_apply_univ, Real.volume_Icc]
      have hlen : N / 2 - -N / 2 = N := by ring
      rw [hlen, ENNReal.toReal_ofReal hN.le]
    have hquad_nonneg : 0 ≤ ∫ v in Icc (-N / 2) (N / 2), (‖fHat v‖ - A / N) ^ 2 :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hquad_eq :
        ∫ v in Icc (-N / 2) (N / 2), (‖fHat v‖ - A / N) ^ 2 = B - A ^ 2 / N := by
      have hsub_int : IntegrableOn (fun v : ℝ ↦ ‖fHat v‖ ^ 2 - (2 * (A / N)) * ‖fHat v‖)
          (Icc (-N / 2) (N / 2)) volume :=
        hfHat_sq_Icc.sub (hint_fHat.norm.const_mul (2 * (A / N)))
      have hfun : (fun v : ℝ ↦ (‖fHat v‖ - A / N) ^ 2) =
          fun v : ℝ ↦ (‖fHat v‖ ^ 2 - (2 * (A / N)) * ‖fHat v‖) + (A / N) ^ 2 := by
        ext v; ring
      rw [hfun, integral_add hsub_int (integrableOn_const (by simp [Real.volume_Icc])),
        integral_sub hfHat_sq_Icc (hint_fHat.norm.const_mul (2 * (A / N))),
        integral_const_mul, integral_const, hvol, smul_eq_mul]
      change B - 2 * (A / N) * A + N * (A / N) ^ 2 = B - A ^ 2 / N
      field_simp [hN.ne']; ring
    have hA_sq_le : A ^ 2 ≤ N * B := by
      have h1 : 0 ≤ B - A ^ 2 / N := hquad_eq ▸ hquad_nonneg
      have h2 : A ^ 2 / N ≤ B := by linarith
      exact mul_comm B N ▸ (div_le_iff₀ hN).mp h2
    have hB_le : B ≤ ∫ s : ℝ, ‖f s‖ ^ 2 := by
      have hB_le_all : B ≤ ∫ v : ℝ, ‖fHat v‖ ^ 2 :=
        setIntegral_le_integral hfHat_sq_int (.of_forall fun _ ↦ sq_nonneg _)
      have hplanch : ∫ v : ℝ, ‖fHat v‖ ^ 2 = ∫ s : ℝ, ‖f s‖ ^ 2 := by
        have hnorm_eq : ‖Lp.fourierTransformₗᵢ ℝ ℂ u‖ = ‖u‖ :=
          (Lp.fourierTransformₗᵢ ℝ ℂ).norm_map u
        have h1 : ‖Lp.fourierTransformₗᵢ ℝ ℂ u‖ ^ 2 = ∫ v : ℝ, ‖fHat v‖ ^ 2 := by
          rw [Lp.norm_def]
          change (eLpNorm fHat 2 volume).toReal ^ 2 = ∫ v : ℝ, ‖fHat v‖ ^ 2
          rw [hfHat_memLp.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
          norm_num
        have h2 : ‖u‖ ^ 2 = ∫ s : ℝ, ‖f s‖ ^ 2 := by
          dsimp only [u]
          rw [Lp.norm_toLp f hpw.memLp_two,
            hpw.memLp_two.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
          simp only [ENNReal.toReal_ofNat, Real.rpow_two]
          rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
            ← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
          norm_num
        linarith [congrArg (· ^ 2) hnorm_eq]
      linarith
    have hA_le_sqrt : A ≤ Real.sqrt (N * B) := by
      rw [← Real.sqrt_sq hA_nonneg]
      exact Real.sqrt_le_sqrt hA_sq_le
    rw [Real.sqrt_mul hN.le] at hA_le_sqrt
    exact hA_le_sqrt.trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_le) (Real.sqrt_nonneg N))
  calc ‖f t - regShannonSum L φ f t‖
      ≤ M * ∫ v in Icc (-N / 2) (N / 2), ‖fHat v‖ := hbound1
    _ ≤ M * (Real.sqrt N * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs hM_nonneg
    _ = Real.sqrt N * M * Real.sqrt (∫ s : ℝ, ‖f s‖ ^ 2) := by ring

/-! ### 2. Analytical Bounds for `φ_cKB` -/

private lemma abs_sinc_sqrt_sub_sinc_le {β w : ℝ} (hβ : 0 < β) (hw : 1 ≤ |w|) :
    |Real.sinc (β * Real.sqrt (w ^ 2 - 1)) - Real.sinc (β * w)| ≤ 2 / w ^ 2 := by
  have hw_pos : 0 < |w| := lt_of_lt_of_le zero_lt_one hw
  have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hw_pos)
  have hw1 : 0 ≤ w ^ 2 - 1 := by nlinarith [sq_abs w]
  have hsqrt_lt : Real.sqrt (w ^ 2 - 1) < |w| := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt hw1 (by linarith)
  have hdiff_le : |w| - Real.sqrt (w ^ 2 - 1) ≤ 1 / |w| := by
    have hsum_pos : 0 < |w| + Real.sqrt (w ^ 2 - 1) := by positivity
    have hid : (|w| - Real.sqrt (w ^ 2 - 1)) * (|w| + Real.sqrt (w ^ 2 - 1)) = 1 := by
      nlinarith [sq_abs w, Real.sq_sqrt hw1]
    rw [le_div_iff₀ hw_pos]
    nlinarith [Real.sqrt_nonneg (w ^ 2 - 1)]
  have hsinc_abs : Real.sinc (β * w) = Real.sinc (β * |w|) := by
    rcases le_total 0 w with hw0 | hw0
    · rw [abs_of_nonneg hw0]
    · rw [abs_of_nonpos hw0, mul_neg, Real.sinc_neg]
  rw [hsinc_abs]
  set u : ℝ := β * |w|
  set v : ℝ := β * Real.sqrt (w ^ 2 - 1)
  have hu_pos : 0 < u := mul_pos hβ hw_pos
  have hv_nonneg : 0 ≤ v := mul_nonneg hβ.le (Real.sqrt_nonneg _)
  have huv_le : u - v ≤ β / |w| := by
    dsimp only [u, v]
    rw [← mul_sub, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hdiff_le hβ.le
  rcases eq_or_lt_of_le hv_nonneg with hv0 | hv_pos
  · rw [← hv0, Real.sinc_zero]
    have h1 : |1 - Real.sinc u| ≤ 2 := by
      calc |1 - Real.sinc u| ≤ |1| + |Real.sinc u| := abs_sub 1 (Real.sinc u)
        _ ≤ 1 + 1 := add_le_add (by norm_num) (Real.abs_sinc_le_one u)
        _ = 2 := by norm_num
    have hw_eq1 : w ^ 2 = 1 := by
      have hsq : Real.sqrt (w ^ 2 - 1) = 0 := by nlinarith [hβ]
      have : w ^ 2 - 1 = 0 := by nlinarith [Real.sq_sqrt hw1]
      linarith
    rw [hw_eq1, div_one]
    exact h1
  · rw [Real.sinc_of_ne_zero hv_pos.ne', Real.sinc_of_ne_zero hu_pos.ne']
    have hdecomp : Real.sin v / v - Real.sin u / u =
        (Real.sin v - Real.sin u) / u + Real.sin v * ((u - v) / (v * u)) := by
      field_simp [hv_pos.ne', hu_pos.ne']; ring
    rw [hdecomp]
    have huv_nn : 0 ≤ u - v := by dsimp only [u, v]; nlinarith
    have hsin_diff : |Real.sin v - Real.sin u| ≤ u - v :=
      (Real.abs_sin_sub_sin_le v u).trans_eq (by rw [abs_sub_comm, abs_of_nonneg huv_nn])
    have h1 : |(Real.sin v - Real.sin u) / u| ≤ 1 / w ^ 2 := by
      rw [abs_div, abs_of_pos hu_pos]
      calc |Real.sin v - Real.sin u| / u
          ≤ (u - v) / u := div_le_div_of_nonneg_right hsin_diff hu_pos.le
        _ ≤ (β / |w|) / (β * |w|) := div_le_div_of_nonneg_right huv_le hu_pos.le
        _ = 1 / w ^ 2 := by rw [← sq_abs]; field_simp [hβ.ne', hw_pos.ne']
    have h2 : |Real.sin v * ((u - v) / (v * u))| ≤ 1 / w ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (mul_pos hv_pos hu_pos), abs_of_nonneg huv_nn]
      have hsin_le : |Real.sin v| ≤ v := by
        simpa [abs_of_pos hv_pos] using Real.abs_sin_le_abs (x := v)
      calc |Real.sin v| * ((u - v) / (v * u))
          ≤ v * ((u - v) / (v * u)) :=
            mul_le_mul_of_nonneg_right hsin_le (div_nonneg huv_nn (mul_pos hv_pos hu_pos).le)
        _ = (u - v) / u := by field_simp [hv_pos.ne', hu_pos.ne']
        _ ≤ 1 / w ^ 2 := by
            calc (u - v) / u ≤ (β / |w|) / (β * |w|) :=
                  div_le_div_of_nonneg_right huv_le hu_pos.le
              _ = 1 / w ^ 2 := by rw [← sq_abs]; field_simp [hβ.ne', hw_pos.ne']
    calc |(Real.sin v - Real.sin u) / u + Real.sin v * ((u - v) / (v * u))|
        ≤ |(Real.sin v - Real.sin u) / u| + |Real.sin v * ((u - v) / (v * u))| := abs_add_le _ _
      _ ≤ 1 / w ^ 2 + 1 / w ^ 2 := add_le_add h1 h2
      _ = 2 / w ^ 2 := by ring

private lemma integrableOn_cos_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ Real.cos u / u ^ m) (Ioi x) := by
  have hm_lt : -(m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmaj : IntegrableOn (fun u : ℝ ↦ (u ^ m)⁻¹) (Ioi x) := by
    refine (integrableOn_Ioi_rpow_of_lt hm_lt hx).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp; rw [Real.rpow_neg (hx.trans hu).le, Real.rpow_natCast]
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (hx.trans hu).le m))
    (Real.abs_cos_le_one u)

private lemma integrableOn_sin_div_pow_Ioi {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun u : ℝ ↦ Real.sin u / u ^ m) (Ioi x) := by
  have hm_lt : -(m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hmaj : IntegrableOn (fun u : ℝ ↦ (u ^ m)⁻¹) (Ioi x) := by
    refine (integrableOn_Ioi_rpow_of_lt hm_lt hx).congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    dsimp; rw [Real.rpow_neg (hx.trans hu).le, Real.rpow_natCast]
  refine hmaj.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (hx.trans hu).le m))
    (Real.abs_sin_le_one u)

private lemma abs_integral_cos_div_pow_Ioi_le {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    |∫ u in Ioi x, Real.cos u / u ^ m| ≤ 1 / (((m - 1 : ℕ) : ℝ) * x ^ (m - 1)) := by
  have hm_lt : -(m : ℝ) < -1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h1 : |∫ u in Ioi x, Real.cos u / u ^ m| ≤ ∫ u in Ioi x, u ^ (-(m : ℝ)) := by
    calc |∫ u in Ioi x, Real.cos u / u ^ m|
        = ‖∫ u in Ioi x, Real.cos u / u ^ m‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ u in Ioi x, ‖Real.cos u / u ^ m‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ u in Ioi x, u ^ (-(m : ℝ)) := by
          refine setIntegral_mono_on (integrableOn_cos_div_pow_Ioi hx hm).norm
            (integrableOn_Ioi_rpow_of_lt hm_lt hx) measurableSet_Ioi fun u hu ↦ ?_
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos (hx.trans hu) m),
            Real.rpow_neg (hx.trans hu).le, Real.rpow_natCast, div_eq_mul_inv]
          exact mul_le_of_le_one_left (inv_nonneg.mpr (pow_nonneg (hx.trans hu).le m))
            (Real.abs_cos_le_one u)
  rw [integral_Ioi_rpow_of_lt hm_lt hx] at h1
  have hpow : -x ^ (-(m : ℝ) + 1) / (-(m : ℝ) + 1) =
      1 / (((m - 1 : ℕ) : ℝ) * x ^ (m - 1)) := by
    have hsub : -(m : ℝ) + 1 = -(((m - 1 : ℕ) : ℝ)) := by
      have hm1 : 1 ≤ m := by omega
      push_cast [hm1]; ring
    rw [hsub, Real.rpow_neg hx.le, Real.rpow_natCast]
    have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    field_simp [hm1_pos.ne', hx.ne']
  rwa [hpow] at h1

private lemma integral_cos_div_pow_Ioi_eq {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    (∫ u in Ioi x, Real.cos u / u ^ m) =
      -Real.sin x / x ^ m + (m : ℝ) * ∫ u in Ioi x, Real.sin u / u ^ (m + 1) := by
  have hsin_lim : Tendsto (fun R : ℝ ↦ Real.sin R / R ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : m ≠ 0))) :
        Tendsto (fun R : ℝ ↦ (1 : ℝ) / R ^ m) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hR m)]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one R) (pow_nonneg hR.le m)
  have hint_cos := intervalIntegral_tendsto_integral_Ioi x (integrableOn_cos_div_pow_Ioi hx hm)
    tendsto_id
  have hint_sin := intervalIntegral_tendsto_integral_Ioi x
    (integrableOn_sin_div_pow_Ioi hx (by omega : 2 ≤ m + 1)) tendsto_id
  have hR_eq : ∀ R : ℝ, x ≤ R →
      (∫ u in x..R, Real.cos u / u ^ m) =
        Real.sin R / R ^ m - Real.sin x / x ^ m +
          (m : ℝ) * ∫ u in x..R, Real.sin u / u ^ (m + 1) := by
    intro R hR
    have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦
      (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u ^ m) volume x R :=
      (Real.continuous_cos.continuousOn.div ((continuous_pow m).continuousOn)
        (fun u hu ↦ pow_ne_zero m (hpos u hu))).intervalIntegrable
    have h2 : IntervalIntegrable (fun u : ℝ ↦ -((m : ℝ) * Real.sin u / u ^ (m + 1))) volume x R :=
      (((continuous_const.mul Real.continuous_sin).continuousOn.div
        ((continuous_pow (m + 1)).continuousOn)
        (fun u hu ↦ pow_ne_zero (m + 1) (hpos u hu))).neg).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ Real.sin u / u ^ m)
      (fun u hu ↦ by
        have hu0 := hpos u hu
        have hd := (Real.hasDerivAt_sin u).div ((hasDerivAt_pow m u)) (pow_ne_zero m hu0)
        refine hd.congr_deriv ?_
        cases m with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hu0]; ring)
      (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    have hneg : (∫ u in x..R, -((m : ℝ) * Real.sin u / u ^ (m + 1))) =
        -(m : ℝ) * ∫ u in x..R, Real.sin u / u ^ (m + 1) := by
      have hrew : (fun u : ℝ ↦ -((m : ℝ) * Real.sin u / u ^ (m + 1))) =
          fun u : ℝ ↦ -(m : ℝ) * (Real.sin u / u ^ (m + 1)) := by ext u; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hneg] at hftc
    linarith
  have hlimR : Tendsto (fun R : ℝ ↦ Real.sin R / R ^ m - Real.sin x / x ^ m +
      (m : ℝ) * ∫ u in x..R, Real.sin u / u ^ (m + 1)) atTop
      (𝓝 (0 - Real.sin x / x ^ m + (m : ℝ) * ∫ u in Ioi x, Real.sin u / u ^ (m + 1))) :=
    (hsin_lim.sub tendsto_const_nhds).add (hint_sin.const_mul _)
  have huniq := tendsto_nhds_unique hint_cos (hlimR.congr' (by
    filter_upwards [eventually_ge_atTop x] with R hR
    exact (hR_eq R hR).symm))
  rw [huniq]; ring

private lemma integral_sin_div_pow_Ioi_eq {x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 2 ≤ m) :
    (∫ u in Ioi x, Real.sin u / u ^ m) =
      Real.cos x / x ^ m - (m : ℝ) * ∫ u in Ioi x, Real.cos u / u ^ (m + 1) := by
  have hcos_lim : Tendsto (fun R : ℝ ↦ -Real.cos R / R ^ m) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by omega : m ≠ 0))) :
        Tendsto (fun R : ℝ ↦ (1 : ℝ) / R ^ m) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (pow_pos hR m)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one R) (pow_nonneg hR.le m)
  have hint_sin := intervalIntegral_tendsto_integral_Ioi x (integrableOn_sin_div_pow_Ioi hx hm)
    tendsto_id
  have hint_cos := intervalIntegral_tendsto_integral_Ioi x
    (integrableOn_cos_div_pow_Ioi hx (by omega : 2 ≤ m + 1)) tendsto_id
  have hR_eq : ∀ R : ℝ, x ≤ R →
      (∫ u in x..R, Real.sin u / u ^ m) =
        -Real.cos R / R ^ m - (-Real.cos x / x ^ m) -
          (m : ℝ) * ∫ u in x..R, Real.cos u / u ^ (m + 1) := by
    intro R hR
    have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦
      (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u / u ^ m) volume x R :=
      (Real.continuous_sin.continuousOn.div ((continuous_pow m).continuousOn)
        (fun u hu ↦ pow_ne_zero m (hpos u hu))).intervalIntegrable
    have h2 : IntervalIntegrable (fun u : ℝ ↦ (m : ℝ) * Real.cos u / u ^ (m + 1)) volume x R :=
      ((continuous_const.mul Real.continuous_cos).continuousOn.div
        ((continuous_pow (m + 1)).continuousOn)
        (fun u hu ↦ pow_ne_zero (m + 1) (hpos u hu))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.cos u / u ^ m)
      (fun u hu ↦ by
        have hu0 := hpos u hu
        have hd := (Real.hasDerivAt_cos u).fun_neg.div ((hasDerivAt_pow m u)) (pow_ne_zero m hu0)
        refine hd.congr_deriv ?_
        cases m with
        | zero => omega
        | succ k =>
          simp only [Nat.add_sub_cancel, pow_succ]
          field_simp [hu0]; ring)
      (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2] at hftc
    have hpos_m : (∫ u in x..R, (m : ℝ) * Real.cos u / u ^ (m + 1)) =
        (m : ℝ) * ∫ u in x..R, Real.cos u / u ^ (m + 1) := by
      have hrew : (fun u : ℝ ↦ (m : ℝ) * Real.cos u / u ^ (m + 1)) =
          fun u : ℝ ↦ (m : ℝ) * (Real.cos u / u ^ (m + 1)) := by ext u; ring
      rw [hrew, intervalIntegral.integral_const_mul]
    rw [hpos_m] at hftc
    linarith
  have hlimR : Tendsto (fun R : ℝ ↦ -Real.cos R / R ^ m - (-Real.cos x / x ^ m) -
      (m : ℝ) * ∫ u in x..R, Real.cos u / u ^ (m + 1)) atTop
      (𝓝 (0 - (-Real.cos x / x ^ m) - (m : ℝ) * ∫ u in Ioi x, Real.cos u / u ^ (m + 1))) :=
    (hcos_lim.sub tendsto_const_nhds).sub (hint_cos.const_mul _)
  have huniq := tendsto_nhds_unique hint_sin (hlimR.congr' (by
    filter_upwards [eventually_ge_atTop x] with R hR
    exact (hR_eq R hR).symm))
  rw [huniq]; ring

private lemma pi_div_two_sub_sineIntegral_eq {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - Real.sineIntegral x =
      Real.cos x / x - ∫ u in Ioi x, Real.cos u / u ^ 2 := by
  have hcos : Tendsto (fun R : ℝ ↦ Real.cos R / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds.div_atTop tendsto_id) : Tendsto (fun R : ℝ ↦ (1 : ℝ) / R) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one R) hR.le
  have hint := intervalIntegral_tendsto_integral_Ioi x (integrableOn_cos_div_pow_Ioi hx le_rfl)
    tendsto_id
  have hR_eq : ∀ R : ℝ, x ≤ R →
      Real.sineIntegral R - Real.sineIntegral x =
        Real.cos x / x - Real.cos R / R - ∫ u in x..R, Real.cos u / u ^ 2 := by
    intro R hR
    have hpos : ∀ u ∈ uIcc x R, u ≠ 0 := fun u hu ↦
      (hx.trans_le ((uIcc_of_le hR ▸ hu).1)).ne'
    have hdiff : Real.sineIntegral R - Real.sineIntegral x = ∫ u in x..R, Real.sin u / u := by
      rw [Real.sineIntegral_def, Real.sineIntegral_def,
        ← intervalIntegral.integral_add_adjacent_intervals
          (Real.continuous_sinc.intervalIntegrable 0 x)
          (Real.continuous_sinc.intervalIntegrable x R),
        add_sub_cancel_left]
      exact intervalIntegral.integral_congr fun u hu ↦ Real.sinc_of_ne_zero (hpos u hu)
    have h1 : IntervalIntegrable (fun u : ℝ ↦ Real.sin u / u) volume x R :=
      (Real.continuous_sin.continuousOn.div continuousOn_id hpos).intervalIntegrable
    have h2 : IntervalIntegrable (fun u : ℝ ↦ Real.cos u / u ^ 2) volume x R :=
      (Real.continuous_cos.continuousOn.div (continuous_pow 2).continuousOn
        (fun u hu ↦ pow_ne_zero 2 (hpos u hu))).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ ↦ -Real.cos u / u)
      (fun u hu ↦ by
        have hu0 := hpos u hu
        exact ((Real.hasDerivAt_cos u).fun_neg.fun_div (hasDerivAt_id u) hu0).congr_deriv (by
          simp only [id_eq]; field_simp [hu0]; ring))
      (h1.add h2)
    rw [intervalIntegral.integral_add h1 h2, neg_div, neg_div] at hftc
    rw [hdiff]
    linarith
  have hL : Tendsto (fun R : ℝ ↦ Real.sineIntegral R - Real.sineIntegral x) atTop
      (𝓝 (Real.pi / 2 - Real.sineIntegral x)) :=
    Real.tendsto_sineIntegral_atTop.sub_const (Real.sineIntegral x)
  have hR : Tendsto (fun R : ℝ ↦ Real.cos x / x - Real.cos R / R -
      ∫ u in x..R, Real.cos u / u ^ 2) atTop
      (𝓝 (Real.cos x / x - 0 - ∫ u in Ioi x, Real.cos u / u ^ 2)) :=
    (tendsto_const_nhds.sub hcos).sub hint
  have huniq := tendsto_nhds_unique hL (hR.congr' (by
    filter_upwards [eventually_ge_atTop x] with R hR'
    exact (hR_eq R hR').symm))
  simpa only [sub_zero] using huniq

private lemma integral_exp_neg_mul_cos_lower {β : ℝ} (hβ : 0 < β) :
    (1 / β + 1 / β ^ 3 - Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3)) ≤
      ∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s) := by
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  let f : ℝ → ℝ := fun s ↦
    (Real.exp (-β * Real.cos s) / β) *
      (1 + Real.cos s ^ 2 / 2 + Real.cos s / β + 1 / β ^ 2)
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt f
        (Real.exp (-β * Real.cos s) * Real.sin s * (1 + Real.cos s ^ 2 / 2)) s := by
    intro s _
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-β * Real.cos x))
        (Real.exp (-β * Real.cos s) * (β * Real.sin s)) s := by
      have hd := (Real.hasDerivAt_exp (-β * Real.cos s)).comp s
        ((Real.hasDerivAt_cos s).const_mul (-β))
      refine hd.congr_deriv ?_
      ring
    have h2 : HasDerivAt
        (fun x : ℝ ↦ 1 + Real.cos x ^ 2 / 2 + Real.cos x / β + 1 / β ^ 2)
        (-(Real.cos s * Real.sin s) - Real.sin s / β) s := by
      have hc2 := ((Real.hasDerivAt_cos s).pow 2).div_const 2
      have hc1 := (Real.hasDerivAt_cos s).div_const β
      have h12 := (hasDerivAt_const s (1 : ℝ)).add hc2
      have h123 := h12.add hc1
      have h1234 := h123.add (hasDerivAt_const s (1 / β ^ 2))
      refine h1234.congr_deriv ?_
      simp only [Nat.cast_ofNat]
      ring
    have hprod := (h1.div_const β).mul h2
    refine hprod.congr_deriv ?_
    field_simp [hβ.ne']; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-β * Real.cos s) * Real.sin s * (1 + Real.cos s ^ 2 / 2)).intervalIntegrable _ _)
  have hval : f (Real.pi / 2) - f 0 =
      1 / β + 1 / β ^ 3 - Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3) := by
    dsimp only [f]
    rw [Real.cos_pi_div_two, Real.cos_zero]
    simp only [mul_zero, mul_one, Real.exp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div,
      add_zero, one_pow]
    field_simp [hβ.ne']; ring
  rw [hval] at hftc
  rw [← hftc]
  refine intervalIntegral.integral_mono_on hpi2
    ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-β * Real.cos s) * Real.sin s * (1 + Real.cos s ^ 2 / 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * Real.cos s)).intervalIntegrable _ _)
    fun s hs ↦ ?_
  have hsin_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_mem_Icc ⟨hs.1, by linarith [hs.2]⟩
  have hsin_le1 : Real.sin s ≤ 1 := Real.sin_le_one s
  have hcos2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
  have hpoly : Real.sin s * (1 + Real.cos s ^ 2 / 2) ≤ 1 := by
    rw [hcos2]
    nlinarith [sq_nonneg (1 - Real.sin s)]
  nlinarith [Real.exp_pos (-β * Real.cos s)]

private lemma cKB_eta_exp_rem_lt {β : ℝ} (hβ : Real.pi ≤ β) :
    Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3) < 1 / (8 * β) := by
  have hpi_gt3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hβ_gt3 : 3 < β := lt_of_lt_of_le hpi_gt3 hβ
  have hpoly : 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 < 2 / β := by
    rw [show 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 = (3 * β ^ 2 + 2 * β + 2) / (2 * β ^ 3) by
      field_simp [hβ_pos.ne'], div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_pos_of_pos hβ_pos]
  have hexp3 : (18 : ℝ) < Real.exp 3 := by
    have hs := Real.sum_le_exp_of_nonneg (x := (3 : ℝ)) (by norm_num) 6
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
    norm_num at hs; linarith
  have hexpβ : 18 < Real.exp β := hexp3.trans (Real.exp_lt_exp.mpr hβ_gt3)
  have hneg_exp : Real.exp (-β) < 1 / 18 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos β) (by norm_num)]
    linarith
  calc Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3)
      < (1 / 18) * (2 / β) := mul_lt_mul'' hneg_exp hpoly (Real.exp_pos _).le (by positivity)
    _ = 1 / (9 * β) := by ring
    _ < 1 / (8 * β) := div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)

private lemma cKB_eta_tail_order3_le {β : ℝ} (hβ_pos : 0 < β) :
    Real.pi / 2 - Real.sineIntegral β ≤
      Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3 := by
  have hi := abs_integral_cos_div_pow_Ioi_le hβ_pos (by norm_num : 2 ≤ 4)
  have h3eq : Real.pi / 2 - Real.sineIntegral β =
      Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 +
        6 * ∫ u in Ioi β, Real.cos u / u ^ 4 := by
    rw [pi_div_two_sub_sineIntegral_eq hβ_pos,
      integral_cos_div_pow_Ioi_eq hβ_pos (by norm_num),
      integral_sin_div_pow_Ioi_eq hβ_pos (by norm_num)]
    push_cast; ring
  have hle4 := (le_abs_self _).trans hi
  have h6 : 6 * ∫ u in Ioi β, Real.cos u / u ^ 4 ≤
      6 * (1 / (((4 - 1 : ℕ) : ℝ) * β ^ (4 - 1))) := by gcongr
  have h6eq : 6 * (1 / (((4 - 1 : ℕ) : ℝ) * β ^ (4 - 1))) = 2 / β ^ 3 := by
    norm_num; ring
  linarith

private lemma cKB_eta_tail_order5_le {β : ℝ} (hβ_pos : 0 < β) :
    Real.pi / 2 - Real.sineIntegral β ≤
      Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 -
        6 * Real.sin β / β ^ 4 + 48 / β ^ 5 := by
  have htail_eq : Real.pi / 2 - Real.sineIntegral β =
      Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 -
        6 * Real.sin β / β ^ 4 + 24 * Real.cos β / β ^ 5 -
        120 * ∫ u in Ioi β, Real.cos u / u ^ 6 := by
    rw [pi_div_two_sub_sineIntegral_eq hβ_pos,
      integral_cos_div_pow_Ioi_eq hβ_pos (by norm_num),
      integral_sin_div_pow_Ioi_eq hβ_pos (by norm_num),
      integral_cos_div_pow_Ioi_eq hβ_pos (by norm_num),
      integral_sin_div_pow_Ioi_eq hβ_pos (by norm_num)]
    push_cast; ring
  have h1 : |24 * Real.cos β / β ^ 5| ≤ 24 / β ^ 5 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num), abs_of_pos (pow_pos hβ_pos 5)]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 24) (Real.abs_cos_le_one β))
      (pow_nonneg hβ_pos.le 5)
  have h2 : |120 * ∫ u in Ioi β, Real.cos u / u ^ 6| ≤ 24 / β ^ 5 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have hi := abs_integral_cos_div_pow_Ioi_le hβ_pos (by norm_num : 2 ≤ 6)
    have h120 : 120 * |∫ u in Ioi β, Real.cos u / u ^ 6| ≤
        120 * (1 / (((6 - 1 : ℕ) : ℝ) * β ^ (6 - 1))) := by gcongr
    have hsimp : 120 * (1 / (((6 - 1 : ℕ) : ℝ) * β ^ (6 - 1))) = 24 / β ^ 5 := by
      norm_num; ring
    linarith
  have hrem_bound : |24 * Real.cos β / β ^ 5 - 120 * ∫ u in Ioi β, Real.cos u / u ^ 6| ≤
      48 / β ^ 5 := by
    calc |24 * Real.cos β / β ^ 5 - 120 * ∫ u in Ioi β, Real.cos u / u ^ 6|
        ≤ |24 * Real.cos β / β ^ 5| + |120 * ∫ u in Ioi β, Real.cos u / u ^ 6| := abs_sub _ _
      _ ≤ 24 / β ^ 5 + 24 / β ^ 5 := add_le_add h1 h2
      _ = 48 / β ^ 5 := by ring
  have hle := (le_abs_self _).trans hrem_bound
  linarith

private lemma cKB_eta_lower_case1 {β : ℝ} (hβ : Real.pi ≤ β) (h3pi2 : β ≤ 3 * Real.pi / 2) :
    0 < (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
      (Real.pi / 2 - Real.sineIntegral β) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hlow := integral_exp_neg_mul_cos_lower hβ_pos
  have hexp_bound := cKB_eta_exp_rem_lt hβ
  have htail := cKB_eta_tail_order3_le hβ_pos
  have hcos_le0 : Real.cos β ≤ 0 :=
    Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith)
  have hsin_ge : -1 ≤ Real.sin β := Real.neg_one_le_sin β
  have hsin_le : Real.sin β ≤ 1 := Real.sin_le_one β
  have hβ2_ge9 : (9 : ℝ) ≤ β ^ 2 := by nlinarith [Real.pi_gt_three]
  have hmain : 0 < (1 / β + 1 / β ^ 3 - 1 / (8 * β)) -
      (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) := by
    rw [show (1 / β + 1 / β ^ 3 - 1 / (8 * β)) -
        (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) =
        ((7 / 8 - Real.cos β) * β ^ 2 - Real.sin β * β + (2 * Real.cos β - 1)) / β ^ 3 by
      field_simp [hβ_pos.ne']; ring]
    refine div_pos ?_ (pow_pos hβ_pos 3)
    have hcos_ge : -1 ≤ Real.cos β := Real.neg_one_le_cos β
    have hβ3 : (3 : ℝ) ≤ β := by linarith [Real.pi_gt_three]
    have h1 : (7 / 8 : ℝ) * β ^ 2 ≤ (7 / 8 - Real.cos β) * β ^ 2 := by nlinarith [sq_nonneg β]
    have h2 : -β ≤ -Real.sin β * β := by nlinarith
    have h3 : (3 : ℝ) * β ≤ β ^ 2 := by nlinarith
    linarith
  linarith

private lemma cKB_eta_lower_case2 {β : ℝ} (h3pi2 : 3 * Real.pi / 2 < β) (h2pi : β ≤ 2 * Real.pi) :
    0 < (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
      (Real.pi / 2 - Real.sineIntegral β) := by
  have hβ_pos : 0 < β := by linarith [Real.pi_pos]
  have hβ : Real.pi ≤ β := by linarith [Real.pi_pos]
  have hlow := integral_exp_neg_mul_cos_lower hβ_pos
  have htail := cKB_eta_tail_order3_le hβ_pos
  have hsin_le0 : Real.sin β ≤ 0 := by
    have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := β - Real.pi)
      (by linarith) (by linarith)
    rwa [Real.sin_sub_pi, neg_nonneg] at hs
  have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hcos_ge_neg1 : -1 ≤ Real.cos β := Real.neg_one_le_cos β
  have hsin_term : 0 ≤ -Real.sin β * β := mul_nonneg (neg_nonneg.mpr hsin_le0) hβ_pos.le
  have hβ_gt45 : (9 / 2 : ℝ) < β := by nlinarith [Real.pi_gt_three]
  have hβ_lt7 : β < 7 := by linarith [Real.pi_lt_d2]
  have hβ2_gt20 : (20 : ℝ) ≤ β ^ 2 := by nlinarith
  have hβ2_lt49 : β ^ 2 ≤ 49 := by nlinarith
  by_cases h523 : β ≤ 523 / 100
  · have hexp_bound := cKB_eta_exp_rem_lt hβ
    have hcos_lt : Real.cos β < 1 / 2 := by
      rw [← Real.cos_two_pi_sub β, ← Real.cos_pi_div_three]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_gt_d4, Real.pi_lt_d4])
    have h1c : (1 / 2 : ℝ) * 20 ≤ (1 - Real.cos β) * β ^ 2 := by nlinarith
    have hmain : 0 < (1 / β + 1 / β ^ 3 - 1 / (8 * β)) -
        (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) := by
      rw [show (1 / β + 1 / β ^ 3 - 1 / (8 * β)) -
          (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) =
          ((1 - Real.cos β) * β ^ 2 - Real.sin β * β + (2 * Real.cos β - 1) - β ^ 2 / 8) / β ^ 3 by
        field_simp [hβ_pos.ne']; ring]
      refine div_pos ?_ (pow_pos hβ_pos 3)
      linarith
    linarith
  · push Not at h523
    have hβ2_gt27 : (27 : ℝ) ≤ β ^ 2 := by nlinarith
    have hpoly : 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 < 2 / β := by
      rw [show 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 = (3 * β ^ 2 + 2 * β + 2) / (2 * β ^ 3) by
        field_simp [hβ_pos.ne'], div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hβ_pos]
    have hexp_q : (368 / 100 : ℝ) < Real.exp (13075 / 10000) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (13075 / 10000 : ℝ)) (by norm_num) 6
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
      norm_num at hs; linarith
    have hexp523 : (180 : ℝ) < Real.exp (523 / 100) := by
      have hpow : (368 / 100 : ℝ) ^ 4 < Real.exp (13075 / 10000) ^ 4 :=
        pow_lt_pow_left₀ hexp_q (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow; linarith
    have hexpβ : 180 < Real.exp β := hexp523.trans (Real.exp_lt_exp.mpr h523)
    have hneg_exp : Real.exp (-β) < 1 / 180 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos β) (by norm_num)]
      linarith
    have hexp_bound : Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3) < 1 / (90 * β) := by
      calc Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3)
          < (1 / 180) * (2 / β) := mul_lt_mul'' hneg_exp hpoly (Real.exp_pos _).le (by positivity)
        _ = 1 / (90 * β) := by ring
    have hmain : 0 < (1 / β + 1 / β ^ 3 - 1 / (90 * β)) -
        (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) := by
      rw [show (1 / β + 1 / β ^ 3 - 1 / (90 * β)) -
          (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) =
          ((1 - Real.cos β) * β ^ 2 - Real.sin β * β +
            (2 * Real.cos β - 1) - β ^ 2 / 90) / β ^ 3 by
        field_simp [hβ_pos.ne']; ring]
      refine div_pos ?_ (pow_pos hβ_pos 3)
      by_cases hcos45 : (4 / 5 : ℝ) ≤ Real.cos β
      · have h1c : 0 ≤ (1 - Real.cos β) * β ^ 2 := mul_nonneg (by linarith) (sq_nonneg β)
        linarith
      · push Not at hcos45
        have h1c : (1 / 5 : ℝ) * 27 ≤ (1 - Real.cos β) * β ^ 2 := by nlinarith
        linarith
    linarith

private lemma cKB_eta_lower_case3 {β : ℝ} (h2pi : 2 * Real.pi < β) :
    0 < (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
      (Real.pi / 2 - Real.sineIntegral β) := by
  have hβ_pos : 0 < β := by linarith [Real.pi_pos]
  have hβ_gt628 : (628 / 100 : ℝ) < β := by linarith [Real.pi_gt_d4]
  have hlow := integral_exp_neg_mul_cos_lower hβ_pos
  have hexp_rem : Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3) < 2 / (13 * β ^ 3) := by
    have hpoly : 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 < 2 / β := by
      rw [show 3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3 = (3 * β ^ 2 + 2 * β + 2) / (2 * β ^ 3) by
        field_simp [hβ_pos.ne'], div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_pos_of_pos hβ_pos]
    have hexp_q : (48 / 10 : ℝ) < Real.exp (157 / 100) := by
      have hs := Real.sum_le_exp_of_nonneg (x := (157 / 100 : ℝ)) (by norm_num) 7
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
      norm_num at hs; linarith
    have hexp628 : (530 : ℝ) < Real.exp (628 / 100) := by
      have hpow : (48 / 10 : ℝ) ^ 4 < Real.exp (157 / 100) ^ 4 :=
        pow_lt_pow_left₀ hexp_q (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow; linarith
    set y : ℝ := β - 628 / 100
    have hy : 0 < y := sub_pos.mpr hβ_gt628
    have hexp_y : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
      have hs := Real.sum_le_exp_of_nonneg hy.le 5
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
        Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
      norm_num at hs; linarith
    have hpoly_y : 13 * β ^ 2 < 530 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) := by
      have hid : 530 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) - 13 * β ^ 2 =
          (530 - 13 * (628 / 100) ^ 2) + (530 - 26 * (628 / 100)) * y +
            (265 - 13) * y ^ 2 + (530 / 6) * y ^ 3 + (530 / 24) * y ^ 4 := by
        dsimp only [y]; ring
      have hpos : (0 : ℝ) < (530 - 13 * (628 / 100) ^ 2) + (530 - 26 * (628 / 100)) * y +
          (265 - 13) * y ^ 2 + (530 / 6) * y ^ 3 + (530 / 24) * y ^ 4 := by positivity
      linarith
    have hexp_quad : 13 * β ^ 2 < Real.exp β := by
      have h1 : 530 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) <
          Real.exp (628 / 100) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) :=
        mul_lt_mul_of_pos_right hexp628 (by positivity)
      have h2 : Real.exp (628 / 100) * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) ≤
          Real.exp (628 / 100) * Real.exp y :=
        mul_le_mul_of_nonneg_left hexp_y (Real.exp_pos _).le
      rw [← Real.exp_add, show 628 / 100 + y = β by dsimp only [y]; ring] at h2
      linarith
    have hneg_exp : Real.exp (-β) < 1 / (13 * β ^ 2) := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos β) (by positivity), inv_div, div_one]
      exact hexp_quad
    calc Real.exp (-β) * (3 / (2 * β) + 1 / β ^ 2 + 1 / β ^ 3)
        < (1 / (13 * β ^ 2)) * (2 / β) :=
          mul_lt_mul'' hneg_exp hpoly (Real.exp_pos _).le (by positivity)
      _ = 2 / (13 * β ^ 3) := by ring
  have hcos_le1 : Real.cos β ≤ 1 := Real.cos_le_one β
  have hcos_ge_neg1 : -1 ≤ Real.cos β := Real.neg_one_le_cos β
  have hsin_ge : -1 ≤ Real.sin β := Real.neg_one_le_sin β
  have hsin_le : Real.sin β ≤ 1 := Real.sin_le_one β
  have hβ2 : (39 : ℝ) ≤ β ^ 2 := by nlinarith
  by_cases hsin_le0 : Real.sin β ≤ 0
  · have htail := cKB_eta_tail_order3_le hβ_pos
    have hsin_term : 0 ≤ -Real.sin β * β := mul_nonneg (neg_nonneg.mpr hsin_le0) hβ_pos.le
    have hmain : 0 < (1 / β + 1 / β ^ 3 - 2 / (13 * β ^ 3)) -
        (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) := by
      rw [show (1 / β + 1 / β ^ 3 - 2 / (13 * β ^ 3)) -
          (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 + 2 / β ^ 3) =
          ((1 - Real.cos β) * β ^ 2 - Real.sin β * β + (2 * Real.cos β - 15 / 13)) / β ^ 3 by
        field_simp [hβ_pos.ne']; ring]
      refine div_pos ?_ (pow_pos hβ_pos 3)
      by_cases hcos34 : (3 / 4 : ℝ) ≤ Real.cos β
      · have h1c : 0 ≤ (1 - Real.cos β) * β ^ 2 := mul_nonneg (by linarith) (sq_nonneg β)
        linarith
      · push Not at hcos34
        have h1c : (1 / 4 : ℝ) * 39 ≤ (1 - Real.cos β) * β ^ 2 := by nlinarith
        linarith
    linarith
  · push Not at hsin_le0
    have htail := cKB_eta_tail_order5_le hβ_pos
    have hmain : 0 < (1 / β + 1 / β ^ 3 - 2 / (13 * β ^ 3)) -
        (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 -
          6 * Real.sin β / β ^ 4 + 48 / β ^ 5) := by
      rw [show (1 / β + 1 / β ^ 3 - 2 / (13 * β ^ 3)) -
          (Real.cos β / β + Real.sin β / β ^ 2 - 2 * Real.cos β / β ^ 3 -
            6 * Real.sin β / β ^ 4 + 48 / β ^ 5) =
          ((1 - Real.cos β) * β ^ 4 - Real.sin β * β ^ 3 +
            (11 / 13 + 2 * Real.cos β) * β ^ 2 + 6 * Real.sin β * β - 48) / β ^ 5 by
        field_simp [hβ_pos.ne']; ring]
      refine div_pos ?_ (pow_pos hβ_pos 5)
      by_cases hcos12 : Real.cos β ≤ 1 / 2
      · have hβ3 : (240 : ℝ) ≤ β ^ 3 := by nlinarith
        have hβ4_eq : β ^ 4 = β ^ 3 * β := by ring
        have h1 : (1 / 2 : ℝ) * β ^ 4 ≤ (1 - Real.cos β) * β ^ 4 :=
          mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hβ_pos.le 4)
        have h2 : -β ^ 3 ≤ -Real.sin β * β ^ 3 := by nlinarith [pow_pos hβ_pos 3]
        have h3 : -2 * β ^ 2 ≤ (11 / 13 + 2 * Real.cos β) * β ^ 2 := by nlinarith [sq_nonneg β]
        have h4 : 0 ≤ 6 * Real.sin β * β := by positivity
        nlinarith
      · push Not at hcos12
        have hcsq : Real.sin β ^ 2 / 2 ≤ 1 - Real.cos β := by
          nlinarith [Real.sin_sq_add_cos_sq β]
        have hcsq4 : (Real.sin β ^ 2 / 2) * β ^ 4 ≤ (1 - Real.cos β) * β ^ 4 :=
          mul_le_mul_of_nonneg_right hcsq (pow_nonneg hβ_pos.le 4)
        have hcomp4 : 0 ≤ (Real.sin β * β - 1) ^ 2 * β ^ 2 / 2 := by positivity
        have hquad_cancel : (Real.sin β ^ 2 / 2) * β ^ 4 - Real.sin β * β ^ 3 =
            (Real.sin β * β - 1) ^ 2 * β ^ 2 / 2 - β ^ 2 / 2 := by ring
        have hmid : (24 / 13 : ℝ) * β ^ 2 ≤ (11 / 13 + 2 * Real.cos β) * β ^ 2 := by
          nlinarith [sq_nonneg β]
        have h6 : 0 ≤ 6 * Real.sin β * β := by positivity
        linarith
    linarith

private lemma cKB_eta_upper {β : ℝ} (hβ : Real.pi ≤ β) :
    (2 / Real.pi) * ((∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
      (Real.pi / 2 - Real.sineIntegral β)) < 1 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  have hpi3 : (0 : ℝ) ≤ Real.pi / 3 := by positivity
  have hpi3_le : Real.pi / 3 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hexp_pi2 : Real.exp (-Real.pi / 2) < 1 / 3 := by
    have hs := Real.sum_le_exp_of_nonneg (x := Real.pi / 2) hpi2 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
    have hexp3 : 3 < Real.exp (Real.pi / 2) := by norm_num at hs; nlinarith [Real.pi_gt_three]
    rw [show -Real.pi / 2 = -(Real.pi / 2) by ring, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  have hsplit : (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) =
      (∫ s in (0 : ℝ)..(Real.pi / 3), Real.exp (-β * Real.cos s)) +
        (∫ s in (Real.pi / 3)..(Real.pi / 2), Real.exp (-β * Real.cos s)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * Real.cos s)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * Real.cos s)).intervalIntegrable _ _)
    ).symm
  have hpart1 : (∫ s in (0 : ℝ)..(Real.pi / 3), Real.exp (-β * Real.cos s)) ≤
      (Real.pi / 3) * (1 / 3) := by
    have h1 : (∫ s in (0 : ℝ)..(Real.pi / 3), Real.exp (-β * Real.cos s)) ≤
        ∫ _ in (0 : ℝ)..(Real.pi / 3), (1 / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_on hpi3
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * Real.cos s)).intervalIntegrable _ _)
        intervalIntegrable_const fun s hs ↦ ?_
      have hcos_ge : 1 / 2 ≤ Real.cos s := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi hs.1 (by linarith [Real.pi_pos, hs.2]) hs.2
      have harg : -β * Real.cos s ≤ -Real.pi / 2 := by nlinarith
      exact (Real.exp_le_exp.mpr harg).trans hexp_pi2.le
    simpa [intervalIntegral.integral_const, smul_eq_mul] using h1
  have hpart2 : (∫ s in (Real.pi / 3)..(Real.pi / 2), Real.exp (-β * Real.cos s)) ≤
      Real.pi / 6 := by
    have h1 : (∫ s in (Real.pi / 3)..(Real.pi / 2), Real.exp (-β * Real.cos s)) ≤
        ∫ _ in (Real.pi / 3)..(Real.pi / 2), (1 : ℝ) := by
      refine intervalIntegral.integral_mono_on hpi3_le
        ((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-β * Real.cos s)).intervalIntegrable _ _)
        intervalIntegrable_const fun s hs ↦ ?_
      have hcos_nn : 0 ≤ Real.cos s :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hs.1], hs.2⟩
      rw [Real.exp_le_one_iff]
      nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at h1
    linarith
  have hsi : Real.sineIntegral β - Real.pi / 2 ≤ 2 / β :=
    (le_abs_self (Real.sineIntegral β - Real.pi / 2)).trans
      (Real.abs_sineIntegral_sub_pi_div_two_le hβ_pos)
  have h2β : 2 / β ≤ 2 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hβ
  have hprod : (2 / Real.pi) * (5 * Real.pi / 18 + 2 / Real.pi) < 1 := by
    have h1 : (2 / Real.pi) * (5 * Real.pi / 18 + 2 / Real.pi) =
        5 / 9 + 4 / Real.pi ^ 2 := by field_simp [Real.pi_ne_zero]; ring
    rw [h1]
    have hpi2_gt9 : 9 < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h4pi2 : 4 / Real.pi ^ 2 < 4 / 9 :=
      div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi2_gt9
    linarith
  have hdiff_le : (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
      (Real.pi / 2 - Real.sineIntegral β) ≤ 5 * Real.pi / 18 + 2 / Real.pi := by
    linarith
  calc (2 / Real.pi) * ((∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
        (Real.pi / 2 - Real.sineIntegral β))
      ≤ (2 / Real.pi) * (5 * Real.pi / 18 + 2 / Real.pi) :=
        mul_le_mul_of_nonneg_left hdiff_le (by positivity)
    _ < 1 := hprod

/-- Tight unit-interval bracket `0 < I_0(β) - 𝐋_0(β) - 1 + (2 / π) Si(β) < 1` for all `β ≥ π`. -/
theorem cKB_eta_bracket {β : ℝ} (hβ : Real.pi ≤ β) :
    0 < Real.besselI 0 β - Real.modStruveL 0 β - 1 + (2 / Real.pi) * Real.sineIntegral β ∧
      Real.besselI 0 β - Real.modStruveL 0 β - 1 + (2 / Real.pi) * Real.sineIntegral β < 1 := by
  rw [besselI_zero_sub_modStruveL_zero_eq_integral β]
  have hrewrite : (2 / Real.pi) * (∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) - 1 +
      (2 / Real.pi) * Real.sineIntegral β =
      (2 / Real.pi) * ((∫ s in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * Real.cos s)) -
        (Real.pi / 2 - Real.sineIntegral β)) := by
    field_simp [Real.pi_ne_zero]; ring
  rw [hrewrite]
  refine ⟨mul_pos (by positivity) ?_, cKB_eta_upper hβ⟩
  by_cases h2pi : β ≤ 2 * Real.pi
  · by_cases h3pi2 : β ≤ 3 * Real.pi / 2
    · exact cKB_eta_lower_case1 hβ h3pi2
    · exact cKB_eta_lower_case2 (not_le.mp h3pi2) h2pi
  · exact cKB_eta_lower_case3 (not_le.mp h2pi)

private lemma exp_neg_ge_taylor5 (u : ℝ) (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 ≤ Real.exp (-u) := by
  let g : ℝ → ℝ := fun x ↦
    Real.exp x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120)
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-(x ^ 5 / 120) * Real.exp x) x := by
    intro x
    have h1 := hasDerivAt_id x
    have h2 := (hasDerivAt_pow 2 x).div_const 2
    have h3 := (hasDerivAt_pow 3 x).div_const 6
    have h4 := (hasDerivAt_pow 4 x).div_const 24
    have h5 := (hasDerivAt_pow 5 x).div_const 120
    have hp : HasDerivAt
        (fun y : ℝ ↦ 1 - y + y ^ 2 / 2 - y ^ 3 / 6 + y ^ 4 / 24 - y ^ 5 / 120)
        (-1 + x - x ^ 2 / 2 + x ^ 3 / 6 - x ^ 4 / 24) x := by
      refine (((((hasDerivAt_const x (1 : ℝ)).sub h1).add h2).sub h3).add h4).sub h5
        |>.congr_deriv ?_
      simp only [Nat.cast_ofNat]; ring
    refine ((Real.hasDerivAt_exp x).mul hp).congr_deriv ?_
    ring
  have hg_anti : AntitoneOn g (Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0) hg_cont.continuousOn
      (fun x _ ↦ (hg_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hg_deriv x).deriv]
        have hx' : 0 ≤ x := interior_subset hx
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
          (Real.exp_pos x).le)
  have hle : g u ≤ g 0 := hg_anti (le_refl 0) hu hu
  dsimp only [g] at hle
  norm_num at hle
  calc 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120
      = Real.exp (-u) *
          (Real.exp u * (1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-u) * 1 := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-u) := mul_one _

private lemma besselI_zero_ge_exp_div_sqrt {β : ℝ} (hβ : Real.pi ≤ β) :
    (5 * Real.sqrt 2 / (6 * Real.pi * Real.sqrt β)) * Real.exp β ≤ Real.besselI 0 β := by
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hpois := Real.besselI_eq_poisson_integral_cosh (ν := 0) (by norm_num) hβ_pos
  have hgam : Real.Gamma ((0 : ℝ) + 1 / 2) * Real.sqrt Real.pi = Real.pi := by
    rw [zero_add, Real.Gamma_one_half_eq]
    exact Real.mul_self_sqrt Real.pi_pos.le
  rw [hgam, Real.rpow_zero, one_div] at hpois
  rw [hpois]
  have hcont_g : ContinuousOn (fun s : ℝ ↦ Real.cosh (β * s) * (1 - s ^ 2) ^ (0 - 1 / 2 : ℝ))
      (Real.sin '' Ioo (min (-(Real.pi / 2)) (Real.pi / 2))
        (max (-(Real.pi / 2)) (Real.pi / 2))) := by
    refine ContinuousOn.mul (Real.continuous_cosh.comp (by fun_prop)).continuousOn ?_
    refine ContinuousOn.rpow_const ((continuous_const.sub (continuous_pow 2)).continuousOn)
      fun s hs ↦ ?_
    rcases hs with ⟨θ, hθ, rfl⟩
    rw [min_eq_left (by linarith [Real.pi_pos]),
      max_eq_right (by linarith [Real.pi_pos])] at hθ
    have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hθ
    have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    exact Or.inl (by rw [hsc]; positivity)
  have hθ_subst := intervalIntegral.integral_comp_mul_deriv'''
    (a := -(Real.pi / 2)) (b := Real.pi / 2)
    (f := Real.sin) (f' := Real.cos)
    (g := fun s : ℝ ↦ Real.cosh (β * s) * (1 - s ^ 2) ^ (0 - 1 / 2 : ℝ))
    Real.continuous_sin.continuousOn
    (fun θ _ ↦ (Real.hasDerivAt_sin θ).hasDerivWithinAt)
    hcont_g
    (by
      have himg : Real.sin '' uIcc (-(Real.pi / 2)) (Real.pi / 2) = Icc (-1) 1 := by
        rw [uIcc_of_le (by linarith [Real.pi_pos])]
        ext s; constructor
        · rintro ⟨θ, _, rfl⟩; exact ⟨Real.neg_one_le_sin θ, Real.sin_le_one θ⟩
        · intro hs
          have hiv := intermediate_value_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)
            (by linarith [Real.pi_pos]) Real.continuous_sin.continuousOn
          rw [Real.sin_neg, Real.sin_pi_div_two] at hiv
          exact hiv hs
      rw [himg]
      have hint_p := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (Real.intervalIntegrable_poissonBesselI (ν := 0) (by norm_num) (-β))
      have hint_n := (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        (Real.intervalIntegrable_poissonBesselI (ν := 0) (by norm_num) β)
      have hint_sum : IntegrableOn
          (fun s : ℝ ↦ (Real.exp (-(-β) * s) * (1 - s ^ 2) ^ ((0 : ℝ) - 1 / 2) +
            Real.exp (-β * s) * (1 - s ^ 2) ^ ((0 : ℝ) - 1 / 2)) / 2) (Icc (-1) 1) volume := by
        rw [IntegrableOn, ← MeasureTheory.Measure.restrict_congr_set Ioc_ae_eq_Icc]
        exact (hint_p.add hint_n).div_const 2
      refine hint_sum.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
      dsimp only
      rw [Real.cosh_eq, neg_mul, zero_sub]; ring)
    (by
      have hcont : Continuous (fun θ : ℝ ↦ Real.cosh (β * Real.sin θ)) :=
        Real.continuous_cosh.comp (continuous_const.mul Real.continuous_sin)
      have hsing : volume (({-(Real.pi / 2), Real.pi / 2} : Set ℝ)) = 0 := by
        rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
      have hae : ∀ᵐ θ ∂volume, θ ≠ -(Real.pi / 2) ∧ θ ≠ Real.pi / 2 := by
        rw [ae_iff]; refine measure_mono_null (fun θ hθ ↦ ?_) hsing
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hθ
        simpa using hθ
      refine (hcont.continuousOn.integrableOn_uIcc).congr ?_
      filter_upwards [ae_restrict_of_ae hae,
        ae_restrict_mem measurableSet_uIcc] with θ ⟨h1, h2⟩ hθ
      rw [uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_pos : 0 < Real.cos θ :=
        Real.cos_pos_of_mem_Ioo ⟨lt_of_le_of_ne hθ.1 h1.symm, lt_of_le_of_ne hθ.2 h2⟩
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      dsimp only [Function.comp_apply]
      rw [hsc, ← Real.rpow_two, ← Real.rpow_mul hcos_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel_right₀ hcos_pos.ne'])
  · rw [Real.sin_neg, Real.sin_pi_div_two] at hθ_subst
    simp only [Function.comp_apply] at hθ_subst
    have hθ_eq : (∫ s in (-1 : ℝ)..1, Real.cosh (β * s) * (1 - s ^ 2) ^ (0 - 1 / 2 : ℝ)) =
        ∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cosh (β * Real.sin θ) := by
      rw [← hθ_subst]
      refine intervalIntegral.integral_congr_ae ?_
      have hsing : volume (({-(Real.pi / 2), Real.pi / 2} : Set ℝ)) = 0 := by
        rw [Set.insert_eq, measure_union_null (measure_singleton _) (measure_singleton _)]
      have hae : ∀ᵐ θ ∂volume, θ ≠ -(Real.pi / 2) ∧ θ ≠ Real.pi / 2 := by
        rw [ae_iff]; refine measure_mono_null (fun θ hθ ↦ ?_) hsing
        simp only [Set.mem_ofPred_eq, not_and_or, not_not] at hθ
        simpa using hθ
      filter_upwards [hae] with θ ⟨h1, h2⟩ hθ
      rw [uIoc_of_le (by linarith [Real.pi_pos])] at hθ
      have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨hθ.1, lt_of_le_of_ne hθ.2 h2⟩
      have hsc : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      rw [hsc, ← Real.rpow_two, ← Real.rpow_mul hcos_pos.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel_right₀ hcos_pos.ne']
    have hsplit : (∫ θ in (-(Real.pi / 2))..(Real.pi / 2), Real.cosh (β * Real.sin θ)) =
        (∫ θ in (-(Real.pi / 2))..(0 : ℝ), Real.cosh (β * Real.sin θ)) +
          (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.sin θ)) :=
      (intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cosh (β * Real.sin θ)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.cosh (β * Real.sin θ)).intervalIntegrable _ _)
      ).symm
    have hneg_cosh : (∫ θ in (-(Real.pi / 2))..(0 : ℝ), Real.cosh (β * Real.sin θ)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.sin θ) := by
      have hcomp := (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := Real.pi / 2)
        (fun θ : ℝ ↦ Real.cosh (β * Real.sin θ))).symm
      simp only [neg_zero] at hcomp
      rw [hcomp]
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [Real.sin_neg, mul_neg, Real.cosh_neg]
    have hsin_to_cos : (∫ u in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.sin u)) =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.cos θ) := by
      have hsub := (intervalIntegral.integral_comp_sub_left
        (fun θ : ℝ ↦ Real.cosh (β * Real.cos θ)) (Real.pi / 2)
        (a := 0) (b := Real.pi / 2)).symm
      simp only [sub_zero, sub_self] at hsub
      rw [hsub]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [Real.cos_pi_div_two_sub]
    have hge_exp : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ)) ≤
        2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (β * Real.cos θ)).intervalIntegrable _ _)
        ((by fun_prop :
          Continuous fun θ : ℝ ↦ 2 * Real.cosh (β * Real.cos θ)).intervalIntegrable _ _)
        fun θ _ ↦ ?_
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-(β * Real.cos θ))]
    have hgauss_ge : Real.exp β * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * θ ^ 2 / 2) ≤
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (β * Real.cos θ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on (by positivity)
        ((by fun_prop :
          Continuous fun θ : ℝ ↦ Real.exp β * Real.exp (-β * θ ^ 2 / 2)).intervalIntegrable _ _)
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (β * Real.cos θ)).intervalIntegrable _ _)
        fun θ _ ↦ ?_
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith [Real.one_sub_sq_div_two_le_cos (x := θ)]
    let c : ℝ := Real.sqrt (β / 2)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have hsub_t := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ Real.exp (-t ^ 2)) hc_pos.ne' (a := 0) (b := Real.pi / 2)
    simp only [mul_zero, smul_eq_mul] at hsub_t
    have hrew_t : (∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * θ ^ 2 / 2)) =
        c⁻¹ * ∫ t in (0 : ℝ)..(c * (Real.pi / 2)), Real.exp (-t ^ 2) := by
      have hfun : (fun θ : ℝ ↦ Real.exp (-β * θ ^ 2 / 2)) =
          fun θ : ℝ ↦ Real.exp (-(c * θ) ^ 2) := by
        ext θ; congr 1; dsimp only [c]
        have hcsq : Real.sqrt (β / 2) ^ 2 = β / 2 := Real.sq_sqrt (by positivity)
        calc -β * θ ^ 2 / 2 = -((β / 2) * θ ^ 2) := by ring
          _ = -(Real.sqrt (β / 2) ^ 2 * θ ^ 2) := by rw [hcsq]
          _ = -(Real.sqrt (β / 2) * θ) ^ 2 := by ring
      rw [hfun, hsub_t]
    have hlim_ge : (3 / 2 : ℝ) ≤ c * (Real.pi / 2) := by
      dsimp only [c]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2),
        ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.pi_gt_three])
    have htrunc : (5 / 6 : ℝ) ≤ ∫ t in (0 : ℝ)..(c * (Real.pi / 2)), Real.exp (-t ^ 2) := by
      have h1 : (∫ t in (0 : ℝ)..(3 / 2 : ℝ), Real.exp (-t ^ 2)) ≤
          ∫ t in (0 : ℝ)..(c * (Real.pi / 2)), Real.exp (-t ^ 2) :=
        intervalIntegral.integral_mono_interval le_rfl (by norm_num) hlim_ge
          (.of_forall fun _ ↦ (Real.exp_pos _).le)
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _)
      have hpoly : (5 / 6 : ℝ) ≤ ∫ t in (0 : ℝ)..(3 / 2 : ℝ),
          (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) (3 / 2 : ℝ),
            HasDerivAt (fun x : ℝ ↦
              x - x ^ 3 / 3 + x ^ 5 / 10 - x ^ 7 / 42 + x ^ 9 / 216 - x ^ 11 / 1320)
              (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120) t := by
          intro t _
          have h1 := hasDerivAt_id t
          have h3 := (hasDerivAt_pow 3 t).div_const 3
          have h5 := (hasDerivAt_pow 5 t).div_const 10
          have h7 := (hasDerivAt_pow 7 t).div_const 42
          have h9 := (hasDerivAt_pow 9 t).div_const 216
          have h11 := (hasDerivAt_pow 11 t).div_const 1320
          refine ((((h1.sub h3).add h5).sub h7).add h9).sub h11 |>.congr_deriv ?_
          simp only [Nat.cast_ofNat]; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((by fun_prop : Continuous fun x : ℝ ↦
            1 - x ^ 2 + x ^ 4 / 2 - x ^ 6 / 6 + x ^ 8 / 24 - x ^ 10 / 120).intervalIntegrable
            _ _)]
        norm_num
      have hpoly_le : (∫ t in (0 : ℝ)..(3 / 2 : ℝ),
          (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120)) ≤
          ∫ t in (0 : ℝ)..(3 / 2 : ℝ), Real.exp (-t ^ 2) := by
        refine intervalIntegral.integral_mono_on (by norm_num)
          ((by fun_prop : Continuous fun x : ℝ ↦
            1 - x ^ 2 + x ^ 4 / 2 - x ^ 6 / 6 + x ^ 8 / 24 - x ^ 10 / 120).intervalIntegrable
            _ _)
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _)
          fun t _ ↦ by
            have h := exp_neg_ge_taylor5 (t ^ 2) (sq_nonneg t)
            linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring,
              show (t ^ 2) ^ 4 = t ^ 8 by ring, show (t ^ 2) ^ 5 = t ^ 10 by ring]
      linarith
    rw [hθ_eq, hsplit, hneg_cosh, ← two_mul, hsin_to_cos]
    have hcinv : c⁻¹ = Real.sqrt 2 / Real.sqrt β := by
      dsimp only [c]; rw [Real.sqrt_div (by positivity), inv_div]
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * θ ^ 2 / 2) :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ (Real.exp_pos _).le
    calc (5 * Real.sqrt 2 / (6 * Real.pi * Real.sqrt β)) * Real.exp β
        = Real.pi⁻¹ * (Real.exp β * ((Real.sqrt 2 / Real.sqrt β) * (5 / 6))) := by
          field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hβ_pos).ne']
      _ ≤ Real.pi⁻¹ * (Real.exp β * (c⁻¹ * ∫ t in (0 : ℝ)..(c * (Real.pi / 2)),
            Real.exp (-t ^ 2))) := by
          rw [hcinv]; gcongr
      _ = Real.pi⁻¹ * (Real.exp β * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.exp (-β * θ ^ 2 / 2)) := by
          rw [hrew_t]
      _ ≤ Real.pi⁻¹ * (2 * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cosh (β * Real.cos θ)) :=
          mul_le_mul_of_nonneg_left (hgauss_ge.trans hge_exp) (by positivity)

private lemma besselI_zero_sub_one_ge_poly {β : ℝ} (hβ_pos : 0 < β) :
    (β / 2) ^ 2 + (β / 2) ^ 4 / 4 + (β / 2) ^ 6 / 36 + (β / 2) ^ 8 / 576 ≤
      Real.besselI 0 β - 1 := by
  have hs := Real.hasSum_besselI_natCast 0 β
  simp only [Nat.cast_zero, add_zero] at hs
  have hle := hs.summable.sum_le_tsum (Finset.range 5) fun k _ ↦ by positivity
  rw [hs.tsum_eq] at hle
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_one, Nat.cast_one, mul_one, div_one, zero_add] at hle
  norm_num at hle
  linarith

private lemma exp_div_mul_besselI_sub_one_lt_le_four {β : ℝ} (hβ : Real.pi ≤ β) (hβ4 : β ≤ 4) :
    (4 / 7) * Real.exp β < β * (Real.besselI 0 β - 1) := by
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hexp3 : Real.exp 3 < 201 / 10 := by
    have hq := Real.exp_bound' (x := (3 / 4 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hq
    norm_num at hq
    have hpow : Real.exp (3 / 4) ^ 4 ≤ (211702 / 100000 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (Real.exp_pos _).le (by linarith) 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow; linarith
  set x : ℝ := β - 3
  have hx0 : 0 ≤ x := by linarith [Real.pi_gt_three]
  have hx1 : x ≤ 1 := by linarith
  have hx_exp := Real.exp_bound' hx0 hx1 (n := 4) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
    Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hx_exp
  norm_num at hx_exp
  have hexp_prod : Real.exp β ≤ (201 / 10) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96) := by
    rw [show β = 3 + x by dsimp only [x]; ring, Real.exp_add]
    exact mul_le_mul (by linarith) hx_exp (by positivity) (by positivity)
  have hI0 := mul_le_mul_of_nonneg_left (besselI_zero_sub_one_ge_poly hβ_pos) hβ_pos.le
  have hpoly_id :
      β * ((β / 2) ^ 2 + (β / 2) ^ 4 / 4 + (β / 2) ^ 6 / 36 + (β / 2) ^ 8 / 576) -
        (4 / 7) * ((201 / 10) * (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 * 5 / 96)) =
      82497 / 573440 + (2412867 / 573440) * x + (498129 / 143360) * x ^ 2 +
        (198943 / 143360) * x ^ 3 + (14563 / 57344) * x ^ 4 + (1367 / 8192) * x ^ 5 +
        (301 / 12288) * x ^ 6 + (97 / 36864) * x ^ 7 + (3 / 16384) * x ^ 8 +
        (1 / 147456) * x ^ 9 := by
    rw [show β = 3 + x by dsimp only [x]; ring]
    ring
  have hpoly_pos :
      (0 : ℝ) < 82497 / 573440 + (2412867 / 573440) * x + (498129 / 143360) * x ^ 2 +
        (198943 / 143360) * x ^ 3 + (14563 / 57344) * x ^ 4 + (1367 / 8192) * x ^ 5 +
        (301 / 12288) * x ^ 6 + (97 / 36864) * x ^ 7 + (3 / 16384) * x ^ 8 +
        (1 / 147456) * x ^ 9 := by positivity
  linarith

private lemma exp_div_mul_besselI_sub_one_lt_gt_four {β : ℝ} (hβ4 : 4 < β) :
    (4 / 7) * Real.exp β < β * (Real.besselI 0 β - 1) := by
  have hβ_pos : 0 < β := by positivity
  have hI0_lower := besselI_zero_ge_exp_div_sqrt (by linarith [Real.pi_lt_four])
  have hsqrt_prod : 14142 / 10000 < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14142 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrtβ_ge : 2 ≤ Real.sqrt β := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpi_lt : Real.pi < 3.1416 := Real.pi_lt_d4
  have hcoeff : (4 / 7 + 1 / 13 : ℝ) < 5 * Real.sqrt 2 * Real.sqrt β / (6 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hexp_ge : 13 * β < Real.exp β := by
    have hs := Real.sum_le_exp_of_nonneg (x := β) hβ_pos.le 10
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial_zero,
      Nat.factorial_succ, Nat.cast_one, pow_zero, pow_one] at hs
    norm_num at hs
    have hβ2 : 4 * β ≤ β ^ 2 := by nlinarith
    have hβ3 : 16 * β ≤ β ^ 3 := by nlinarith
    have hβ4p : 64 * β ≤ β ^ 4 := by nlinarith
    have hβ5 : 256 * β ≤ β ^ 5 := by nlinarith
    have hβ6 : 1024 * β ≤ β ^ 6 := by nlinarith
    have hβ7 : 4096 * β ≤ β ^ 7 := by nlinarith
    have hβ8 : 16384 * β ≤ β ^ 8 := by nlinarith
    have hβ9 : 65536 * β ≤ β ^ 9 := by nlinarith
    linarith
  have hterm1 : (4 / 7 + 1 / 13) * Real.exp β <
      (5 * Real.sqrt 2 * Real.sqrt β / (6 * Real.pi)) * Real.exp β :=
    mul_lt_mul_of_pos_right hcoeff (Real.exp_pos β)
  have hterm3 : (5 * Real.sqrt 2 * Real.sqrt β / (6 * Real.pi)) * Real.exp β =
      β * ((5 * Real.sqrt 2 / (6 * Real.pi * Real.sqrt β)) * Real.exp β) := by
    have hsq : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt hβ_pos.le
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hβ_pos).ne']
    nlinarith
  have hterm4 : β * ((5 * Real.sqrt 2 / (6 * Real.pi * Real.sqrt β)) * Real.exp β) ≤
      β * Real.besselI 0 β :=
    mul_le_mul_of_nonneg_left hI0_lower hβ_pos.le
  linarith

/-- Explicit upper bound `exp β / (β * (I_0(β) - 1)) < 7 / 4` for all `β ≥ π`. -/
theorem exp_div_mul_besselI_sub_one_lt {β : ℝ} (hβ : Real.pi ≤ β) :
    Real.exp β / (β * (Real.besselI 0 β - 1)) < 7 / 4 := by
  have hβ_pos : 0 < β := lt_of_lt_of_le Real.pi_pos hβ
  have hI0_gt1 : 1 < Real.besselI 0 β := by
    have h := besselI_zero_sub_one_ge_poly hβ_pos
    have h4 : 0 < (β / 2) ^ 4 := by positivity
    have h6 : 0 < (β / 2) ^ 6 := by positivity
    have h8 : 0 < (β / 2) ^ 8 := by positivity
    nlinarith [sq_pos_of_pos hβ_pos]
  rw [div_lt_iff₀ (mul_pos hβ_pos (sub_pos.mpr hI0_gt1))]
  have hmain : (4 / 7) * Real.exp β < β * (Real.besselI 0 β - 1) := by
    by_cases hβ4 : β ≤ 4
    · exact exp_div_mul_besselI_sub_one_lt_le_four hβ hβ4
    · exact exp_div_mul_besselI_sub_one_lt_gt_four (not_le.mp hβ4)
  linarith

end Papers.arxiv_2306_17594

end


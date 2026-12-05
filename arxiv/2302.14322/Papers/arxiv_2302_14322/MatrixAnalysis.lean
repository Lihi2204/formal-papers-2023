module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ankit Pal, Kiran Kumari, "Euler-type
   integrals for the generalized hypergeometric matrix function", arXiv:2302.14322,
   https://arxiv.org/abs/2302.14322. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14322.Defs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Spectral Asymptotics, Binomial Expansions, and Matrix Convergence Tools

This module develops the analytic matrix estimates and convergence theorems needed for the
Euler-type integral representations in `arXiv:2302.14322`:

* Matrix exponential and power growth envelopes (`norm_exp_smul_le_of_spectralAbscissa_lt`,
  `norm_matrixPow_le_Ioc`, `norm_matrixPow_le_Ici`).
* Integrability of Beta integrands `u^{Q-I} (1-u)^{R-Q-I}` and Gamma integrands `e^{-t} t^{P-I}`
  for positive stable matrices.
* Elementary scalar Pochhammer bounds (`norm_one_add_le_exp`, `harmonic_sub_log_bounds`,
  `norm_ascPochhammer_div_factorial_le`, `norm_ascPochhammer_div_ascPochhammer_uniform`).
* Matrix negative binomial expansions (`hasSum_matrixPochhammer_div_factorial`,
  `hasSum_matrixChoose_mul_pow`).
* Ordered alternating summation-by-parts convergence (`tendsto_sum_range_alternating_of_diff`) and
  Abel limit theorem (`tendsto_tsum_pow_nhdsLT_one`).

## Main declarations

* `norm_exp_smul_le_of_spectralAbscissa_lt`, `norm_matrixPow_le_Ioc`, `norm_matrixPow_le_Ici`.
* `integrableOn_matrixBeta`, `integrableOn_matrixGamma`.
* `norm_one_add_le_exp`, `harmonic_sub_log_bounds`, `norm_ascPochhammer_div_factorial_le`,
  `norm_ascPochhammer_div_ascPochhammer_uniform`.
* `hasSum_matrixPochhammer_div_factorial`, `hasSum_matrixChoose_mul_pow`.
* `tendsto_sum_range_alternating_of_diff`, `tendsto_tsum_pow_nhdsLT_one`.

## Source correspondence

Supports Section 1 (lines 80–134) and convergence/boundary arguments in Section 2 of
`main.tex` (`arXiv:2302.14322`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Polynomial Set Topology
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2302_14322

section ExponentialAndPowerBounds

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Exponential growth envelope from spectral abscissa: for any `M > A.spectralAbscissa`, there
exists `C > 0` such that `‖exp ((t : ℂ) • A)‖ ≤ C * Real.exp (t * M)` for all `0 ≤ t`. -/
theorem norm_exp_smul_le_of_spectralAbscissa_lt [Nonempty n] (A : Matrix n n ℂ) {M : ℝ}
    (hM : A.spectralAbscissa < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ C * Real.exp (t * M) := by
  have htend := Matrix.tendsto_inv_mul_log_l2_opNorm_exp_atTop A
  have hev := htend.eventually (gt_mem_nhds hM)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨T₀, hT₀⟩ := hev
  let T : ℝ := max T₀ 1
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let φ : ℝ → ℝ := fun t ↦ ‖NormedSpace.exp ((t : ℂ) • A)‖ * Real.exp (-(t * M))
  have hcont : Continuous φ := by
    have hexp : Continuous fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • A) :=
      (differentiable_exp_smul_const ℂ A).continuous.comp Complex.continuous_ofReal
    exact hexp.norm.mul (Real.continuous_exp.comp (continuous_id.mul continuous_const).neg)
  have h0T : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hTpos.le⟩
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨0, h0T⟩ hcont.continuousOn
  let C : ℝ := max 1 (φ t₀)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hCpos, fun t ht ↦ ?_⟩
  by_cases htT : t ≤ T
  · have hφ : φ t ≤ C := (ht₀ ⟨ht, htT⟩).trans (le_max_right _ _)
    calc ‖NormedSpace.exp ((t : ℂ) • A)‖
        = φ t * Real.exp (t * M) := by
          dsimp only [φ]
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (t * M) := mul_le_mul_of_nonneg_right hφ (Real.exp_pos _).le
  · have ht_gt : T < t := lt_of_not_ge htT
    have ht0 : 0 < t := hTpos.trans ht_gt
    have hlog : t⁻¹ * Real.log ‖NormedSpace.exp ((t : ℂ) • A)‖ < M :=
      hT₀ t ((le_max_left T₀ 1).trans ht_gt.le)
    have hnorm_pos : 0 < ‖NormedSpace.exp ((t : ℂ) • A)‖ := by
      have hlow := Matrix.exp_smul_spectralAbscissa_le_l2_opNorm_exp A ht
      exact lt_of_lt_of_le (Real.exp_pos _) hlow
    have hmul : Real.log ‖NormedSpace.exp ((t : ℂ) • A)‖ < t * M := by
      have hm := mul_lt_mul_of_pos_left hlog ht0
      rwa [mul_inv_cancel_left₀ ht0.ne'] at hm
    have hle : ‖NormedSpace.exp ((t : ℂ) • A)‖ ≤ Real.exp (t * M) :=
      (Real.exp_log hnorm_pos).symm ▸ (Real.exp_lt_exp.mpr hmul).le
    calc ‖NormedSpace.exp ((t : ℂ) • A)‖
        ≤ 1 * Real.exp (t * M) := by simpa using hle
      _ ≤ C * Real.exp (t * M) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- Power norm bound on `(0, 1]`: for any `r < spectralMinRe P`, there exists `C > 0` such that
`‖matrixPow (t : ℂ) P‖ ≤ C * t ^ r` for all `t ∈ Set.Ioc 0 1`. -/
theorem norm_matrixPow_le_Ioc [Nonempty n] (P : Matrix n n ℂ) {r : ℝ} (hr : r < spectralMinRe P) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, t ∈ Set.Ioc 0 1 → ‖matrixPow (t : ℂ) P‖ ≤ C * t ^ r := by
  have hspec : (-P).spectralAbscissa < -r := by
    rw [spectralMinRe_def] at hr
    linarith
  obtain ⟨C, hCpos, hbound⟩ := norm_exp_smul_le_of_spectralAbscissa_lt (-P) hspec
  refine ⟨C, hCpos, fun t ht ↦ ?_⟩
  have hlog_nonpos : Real.log t ≤ 0 := Real.log_nonpos ht.1.le ht.2
  have hs_nonneg : 0 ≤ -Real.log t := neg_nonneg.mpr hlog_nonpos
  have heq : matrixPow (t : ℂ) P = NormedSpace.exp (((-Real.log t : ℝ) : ℂ) • (-P)) := by
    rw [matrixPow_def, ← Complex.ofReal_log ht.1.le]
    simp [smul_neg, neg_smul]
  rw [heq]
  have hb := hbound (-Real.log t) hs_nonneg
  have hrhs : Real.exp ((-Real.log t) * (-r)) = t ^ r := by
    rw [neg_mul_neg, Real.rpow_def_of_pos ht.1, mul_comm]
  simpa only [hrhs] using hb

/-- Power norm bound on `[1, ∞)`: for any `M > P.spectralAbscissa`, there exists `C > 0` such that
`‖matrixPow (t : ℂ) P‖ ≤ C * t ^ M` for all `1 ≤ t`. -/
theorem norm_matrixPow_le_Ici [Nonempty n] (P : Matrix n n ℂ) {M : ℝ}
    (hM : P.spectralAbscissa < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t → ‖matrixPow (t : ℂ) P‖ ≤ C * t ^ M := by
  obtain ⟨C, hCpos, hbound⟩ := norm_exp_smul_le_of_spectralAbscissa_lt P hM
  refine ⟨C, hCpos, fun t ht ↦ ?_⟩
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have heq : matrixPow (t : ℂ) P = NormedSpace.exp (((Real.log t : ℝ) : ℂ) • P) := by
    rw [matrixPow_def, ← Complex.ofReal_log htpos.le]
  rw [heq]
  have hb := hbound (Real.log t) (Real.log_nonneg ht)
  have hrhs : Real.exp (Real.log t * M) = t ^ M := (Real.rpow_def_of_pos htpos M).symm
  simpa only [hrhs] using hb

/-- Continuity of `t ↦ matrixPow (t : ℂ) P` on `Set.Ioi (0 : ℝ)`. -/
theorem continuousOn_matrixPow_Ioi (P : Matrix n n ℂ) :
    ContinuousOn (fun t : ℝ ↦ matrixPow (t : ℂ) P) (Set.Ioi (0 : ℝ)) := by
  intro t ht
  have htpos : 0 < t := ht
  have hlog : ContinuousAt (fun x : ℝ ↦ ((Real.log x : ℝ) : ℂ)) t :=
    Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log htpos.ne')
  have hexp : ContinuousAt
      (fun x : ℝ ↦ NormedSpace.exp (((Real.log x : ℝ) : ℂ) • P)) t :=
    (differentiable_exp_smul_const ℂ P).continuous.continuousAt.comp hlog
  have heq_nhds : ∀ᶠ (x : ℝ) in 𝓝 t, matrixPow (x : ℂ) P =
      NormedSpace.exp (((Real.log x : ℝ) : ℂ) • P) := by
    filter_upwards [Ioi_mem_nhds htpos] with (x : ℝ) (hx : 0 < x)
    rw [matrixPow_def, ← Complex.ofReal_log hx.le]
  exact hexp.continuousWithinAt.congr_of_eventuallyEq
    (heq_nhds.filter_mono nhdsWithin_le_nhds)
    (by rw [matrixPow_def, ← Complex.ofReal_log htpos.le])

/-- Beta integrand `t ↦ matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1)` is
integrable on `Set.Ioo 0 1` whenever `P` and `Q` are positive stable. -/
theorem integrableOn_matrixBeta {P Q : Matrix n n ℂ}
    (hP : IsPositiveStable P) (hQ : IsPositiveStable Q) :
    IntegrableOn
      (fun t : ℝ ↦ matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  rcases isEmpty_or_nonempty n with h_empty | hne
  · have h0 : (fun t : ℝ ↦ matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1)) =
        fun _ ↦ (0 : Matrix n n ℂ) := funext fun _ ↦ Subsingleton.elim _ _
    rw [h0]
    exact integrableOn_zero
  have hbP : 0 < spectralMinRe P := (isPositiveStable_iff_spectralMinRe_pos P).mp hP
  have hbQ : 0 < spectralMinRe Q := (isPositiveStable_iff_spectralMinRe_pos Q).mp hQ
  have hbP1 : spectralMinRe (P - 1) = spectralMinRe P - 1 := by
    simpa [sub_eq_add_neg] using spectralMinRe_add_ofReal_smul_one P (-1)
  have hbQ1 : spectralMinRe (Q - 1) = spectralMinRe Q - 1 := by
    simpa [sub_eq_add_neg] using spectralMinRe_add_ofReal_smul_one Q (-1)
  let α : ℝ := spectralMinRe P / 2
  let β : ℝ := spectralMinRe Q / 2
  have hα_pos : 0 < α := half_pos hbP
  have hβ_pos : 0 < β := half_pos hbQ
  have hltα : α - 1 < spectralMinRe (P - 1) := by rw [hbP1]; dsimp only [α]; linarith
  have hltβ : β - 1 < spectralMinRe (Q - 1) := by rw [hbQ1]; dsimp only [β]; linarith
  obtain ⟨C₁, hC₁pos, hB₁⟩ := norm_matrixPow_le_Ioc (P - 1) hltα
  obtain ⟨C₂, hC₂pos, hB₂⟩ := norm_matrixPow_le_Ioc (Q - 1) hltβ
  have h_dom_int : IntegrableOn (fun t : ℝ ↦ (C₁ * C₂) * (t ^ (α - 1) * (1 - t) ^ (β - 1)))
      (Set.Ioo (0 : ℝ) 1) :=
    (TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hα_pos, hβ_pos⟩).const_mul (C₁ * C₂)
  refine h_dom_int.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine ((continuousOn_matrixPow_Ioi (P - 1)).mono
      fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ ht.1).mul ?_
    refine (continuousOn_matrixPow_Ioi (Q - 1)).comp
      (continuous_const.sub continuous_id).continuousOn
      fun (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) 1) ↦ sub_pos.mpr ht.2
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards with t ht
    have ht' : t ∈ Set.Ioo (0 : ℝ) 1 := ht
    have h1 := hB₁ t ⟨ht'.1, ht'.2.le⟩
    have h2 := hB₂ (1 - t) ⟨sub_pos.mpr ht'.2, sub_le_self 1 ht'.1.le⟩
    calc ‖matrixPow (t : ℂ) (P - 1) * matrixPow ((1 - t : ℝ) : ℂ) (Q - 1)‖
        ≤ ‖matrixPow (t : ℂ) (P - 1)‖ * ‖matrixPow ((1 - t : ℝ) : ℂ) (Q - 1)‖ :=
          norm_mul_le _ _
      _ ≤ (C₁ * t ^ (α - 1)) * (C₂ * (1 - t) ^ (β - 1)) :=
          mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hC₁pos.le (Real.rpow_nonneg ht'.1.le _))
      _ = (C₁ * C₂) * (t ^ (α - 1) * (1 - t) ^ (β - 1)) := by ring

/-- Gamma integrand `t ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ)` is
integrable on `Set.Ioi (0 : ℝ)` whenever `P` is positive stable. -/
theorem integrableOn_matrixGamma {P : Matrix n n ℂ} (hP : IsPositiveStable P) :
    IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ))
      (Set.Ioi (0 : ℝ)) := by
  rcases isEmpty_or_nonempty n with h_empty | hne
  · have h0 : (fun t : ℝ ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ)) =
        fun _ ↦ (0 : Matrix n n ℂ) := funext fun _ ↦ Subsingleton.elim _ _
    rw [h0]
    exact integrableOn_zero
  have hbP : 0 < spectralMinRe P := (isPositiveStable_iff_spectralMinRe_pos P).mp hP
  have hbP1 : spectralMinRe (P - 1) = spectralMinRe P - 1 := by
    simpa [sub_eq_add_neg] using spectralMinRe_add_ofReal_smul_one P (-1)
  let α : ℝ := spectralMinRe P / 2
  have hα_pos : 0 < α := half_pos hbP
  have hltα : α - 1 < spectralMinRe (P - 1) := by rw [hbP1]; dsimp only [α]; linarith
  obtain ⟨C₁, _, hB₁⟩ := norm_matrixPow_le_Ioc (P - 1) hltα
  let M : ℝ := max 1 ((P - 1).spectralAbscissa + 1)
  have hM_gt : (P - 1).spectralAbscissa < M := lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨C₂, _, hB₂⟩ := norm_matrixPow_le_Ici (P - 1) hM_gt
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ))
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Real.continuous_exp.comp continuous_neg).continuousOn.smul
      (continuousOn_matrixPow_Ioi (P - 1))
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ))
      (Set.Ioc 0 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ C₁ * (Real.exp (-t) * t ^ (α - 1))) (Set.Ioc 0 1) := by
      have hgamma := (Real.GammaIntegral_convergent hα_pos).mono_set
        (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)
      exact (hgamma.congr_fun (fun t _ ↦ by ring) measurableSet_Ioc).const_mul C₁
    refine hdom.mono' (hmeas.mono_set (Set.Ioc_subset_Ioi_self : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioi 0)) ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (-t) * ‖matrixPow (t : ℂ) (P - 1)‖
        ≤ Real.exp (-t) * (C₁ * t ^ (α - 1)) :=
          mul_le_mul_of_nonneg_left (hB₁ t ht) (Real.exp_pos _).le
      _ = C₁ * (Real.exp (-t) * t ^ (α - 1)) := by ring
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ (Real.exp (-t) • matrixPow (t : ℂ) (P - 1) : Matrix n n ℂ))
      (Set.Ioi 1) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ C₂ * (Real.exp (-t) * t ^ ((M + 1) - 1)))
        (Set.Ioi 1) := by
      have hgamma := (Real.GammaIntegral_convergent (by linarith : 0 < M + 1)).mono_set
        (Set.Ioi_subset_Ioi zero_le_one)
      exact (hgamma.congr_fun (fun t _ ↦ by ring) measurableSet_Ioi).const_mul C₂
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with t ht
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, add_sub_cancel_right]
    calc Real.exp (-t) * ‖matrixPow (t : ℂ) (P - 1)‖
        ≤ Real.exp (-t) * (C₂ * t ^ M) :=
          mul_le_mul_of_nonneg_left (hB₂ t (le_of_lt ht)) (Real.exp_pos _).le
      _ = C₂ * (Real.exp (-t) * t ^ M) := by ring
  rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  exact hint1.union hint2

end ExponentialAndPowerBounds

section ScalarPochhammerBounds

/-- Elementary exponential bound on `1 + w` for any `w : ℂ`:
`‖1 + w‖ ≤ Real.exp (w.re + ‖w‖ ^ 2 / 2)`. -/
theorem norm_one_add_le_exp (w : ℂ) :
    ‖1 + w‖ ≤ Real.exp (w.re + ‖w‖ ^ 2 / 2) := by
  have hsq : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  have hexp : ‖1 + w‖ ^ 2 ≤ Real.exp (2 * w.re + ‖w‖ ^ 2) := by
    rw [hsq]
    have h1 := Real.add_one_le_exp (2 * w.re + ‖w‖ ^ 2)
    linarith
  have h2 : Real.exp (2 * w.re + ‖w‖ ^ 2) = (Real.exp (w.re + ‖w‖ ^ 2 / 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    congr 1; ring
  rw [h2] at hexp
  exact (sq_le_sq₀ (norm_nonneg _) (Real.exp_pos _).le).mp hexp

/-- Harmonic sum minus logarithm bounds:
`Real.log (m + 1) ≤ ∑ k ∈ Finset.range m, (k + 1 : ℝ)⁻¹ ≤ Real.log (m + 1) + 1`. -/
theorem harmonic_sub_log_bounds (m : ℕ) :
    Real.log (m + 1) ≤ ∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹) ∧
      ∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹) ≤ Real.log (m + 1) + 1 := by
  constructor
  · induction m with
    | zero => simp
    | succ m ih =>
      have hm1 : (0 : ℝ) < m + 1 := by positivity
      have hlog : Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) ≤ (m + 1 : ℝ)⁻¹ := by
        rw [← Real.log_div (by positivity) hm1.ne']
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < m + 2) hm1)
        have hsub : (m + 2 : ℝ) / (m + 1) - 1 = (m + 1 : ℝ)⁻¹ := by field_simp [hm1.ne']; ring
        linarith
      rw [Finset.sum_range_succ]
      push_cast
      have h2 : (m : ℝ) + 1 + 1 = m + 2 := by ring
      rw [h2]
      linarith
  · have h_strong : ∀ m : ℕ, 1 ≤ m →
        ∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹) ≤ Real.log m + 1 := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero => simp
        | succ m =>
          have hm1 : (0 : ℝ) < m + 1 := by positivity
          have hm2 : (0 : ℝ) < m + 2 := by positivity
          have hlog : (m + 2 : ℝ)⁻¹ ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
            rw [← Real.log_div hm2.ne' hm1.ne']
            have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hm2 hm1)
            have hsub : 1 - ((m + 2 : ℝ) / (m + 1))⁻¹ = (m + 2 : ℝ)⁻¹ := by
              field_simp [hm1.ne']; ring
            linarith
          have ih' := ih (by omega)
          rw [Finset.sum_range_succ]
          push_cast at ih' ⊢
          have h2 : (m : ℝ) + 1 + 1 = m + 2 := by ring
          rw [h2] at ⊢
          linarith
    rcases m with _ | m
    · simp
    · calc ∑ k ∈ Finset.range (m + 1), ((k + 1 : ℝ)⁻¹)
          ≤ Real.log (m + 1 : ℕ) + 1 := h_strong (m + 1) (Nat.succ_pos m)
        _ ≤ Real.log ((m + 1 : ℕ) + 1 : ℝ) + 1 := by
          gcongr
          push_cast
          linarith

/-- Sharp upper bound for scalar Pochhammer ratio: for any `α : ℂ`, there exists `C > 0`
such that `‖(ascPochhammer ℂ m).eval α / (m.factorial : ℂ)‖ ≤ C * (m + 1 : ℝ) ^ (α.re - 1)` for
all `m : ℕ`. -/
theorem norm_ascPochhammer_div_factorial_le (α : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval α / (m.factorial : ℂ)‖ ≤ C * (m + 1 : ℝ) ^ (α.re - 1) := by
  let k₀ : ℕ := Nat.ceil ‖α - 1‖ + 1
  let coeff : ℕ → ℂ := fun m ↦ (ascPochhammer ℂ m).eval α / (m.factorial : ℂ)
  have hstep : ∀ k : ℕ, coeff (k + 1) = coeff k * (1 + (α - 1) / (k + 1 : ℂ)) := fun k ↦ by
    dsimp only [coeff]
    rw [ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
    field_simp [hk1, Nat.cast_ne_zero.mpr k.factorial_ne_zero]
    push_cast; ring
  have hprod_ge : ∀ m : ℕ, k₀ ≤ m →
      ‖coeff m‖ ≤ ‖coeff k₀‖ *
        Real.exp ((α.re - 1) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) +
          (‖α - 1‖ ^ 2 / 2) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← add_assoc, hstep (k₀ + d), norm_mul]
      have hfac := norm_one_add_le_exp ((α - 1) / ((k₀ + d : ℕ) + 1 : ℂ))
      have hre : ((α - 1) / ((k₀ + d : ℕ) + 1 : ℂ)).re =
          (α.re - 1) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ := by
        have hcast : ((k₀ + d : ℕ) + 1 : ℂ) = (((k₀ + d : ℕ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.sub_re,
          Complex.one_re]
      have hnsq : ‖(α - 1) / ((k₀ + d : ℕ) + 1 : ℂ)‖ ^ 2 / 2 =
          (‖α - 1‖ ^ 2 / 2) * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹ := by
        rw [norm_div, div_pow, ← Nat.cast_add_one, Complex.norm_natCast]
        push_cast; ring
      rw [hre, hnsq] at hfac
      have hico : Finset.Ico k₀ (k₀ + d + 1) = insert (k₀ + d) (Finset.Ico k₀ (k₀ + d)) := by
        ext x; simp [Finset.mem_Ico]
      have hnotmem : k₀ + d ∉ Finset.Ico k₀ (k₀ + d) := by simp
      calc ‖coeff (k₀ + d)‖ * ‖1 + (α - 1) / ((k₀ + d : ℕ) + 1 : ℂ)‖
          ≤ (‖coeff k₀‖ * Real.exp ((α.re - 1) * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ)⁻¹) +
              (‖α - 1‖ ^ 2 / 2) * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ) ^ 2)⁻¹)) *
            Real.exp ((α.re - 1) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ +
              (‖α - 1‖ ^ 2 / 2) * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ = ‖coeff k₀‖ * Real.exp ((α.re - 1) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ)⁻¹) +
              (‖α - 1‖ ^ 2 / 2) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ) ^ 2)⁻¹) := by
            rw [mul_assoc, ← Real.exp_add, hico, Finset.sum_insert hnotmem,
              Finset.sum_insert hnotmem]
            congr 2; push_cast; ring
  have hs_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hp
  let S₂ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹
  let H₀ : ℝ := ∑ k ∈ Finset.range k₀, ((k + 1 : ℝ)⁻¹)
  let B_exp : ℝ := |α.re - 1| * (1 + H₀) + (‖α - 1‖ ^ 2 / 2) * S₂
  have hge_bound : ∀ m : ℕ, k₀ ≤ m →
      ‖coeff m‖ ≤ (‖coeff k₀‖ * Real.exp B_exp) * (m + 1 : ℝ) ^ (α.re - 1) := by
    intro m hm
    have hsplit : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) =
        (∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹)) - H₀ := by
      have hu : Finset.range k₀ ∪ Finset.Ico k₀ m = Finset.range m := by
        ext x; simp [Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range k₀) (Finset.Ico k₀ m) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega
      rw [← hu, Finset.sum_union hd]; ring
    have hlog := harmonic_sub_log_bounds m
    have hH0 : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hre_le : (α.re - 1) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) ≤
        (α.re - 1) * Real.log (m + 1) + |α.re - 1| * (1 + H₀) := by
      rw [hsplit]
      rcases le_or_gt 0 (α.re - 1) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith [hlog.2]
      · rw [abs_of_neg hneg]; nlinarith [hlog.1]
    have hs2_le : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹ ≤ S₂ :=
      hs_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    have hrhs_exp : Real.exp ((α.re - 1) * Real.log (m + 1) + B_exp) =
        Real.exp B_exp * (m + 1 : ℝ) ^ (α.re - 1) := by
      rw [Real.exp_add, mul_comm (α.re - 1),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < m + 1), mul_comm]
    calc ‖coeff m‖
        ≤ ‖coeff k₀‖ * Real.exp ((α.re - 1) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) +
            (‖α - 1‖ ^ 2 / 2) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := hprod_ge m hm
      _ ≤ ‖coeff k₀‖ * Real.exp ((α.re - 1) * Real.log (m + 1) + B_exp) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
          dsimp only [B_exp]
          nlinarith [hre_le, hs2_le, sq_nonneg ‖α - 1‖]
      _ = (‖coeff k₀‖ * Real.exp B_exp) * (m + 1 : ℝ) ^ (α.re - 1) := by rw [hrhs_exp]; ring
  have hfin_lt : ∃ C_fin : ℝ, 0 ≤ C_fin ∧
      ∀ m < k₀, ‖coeff m‖ / (m + 1 : ℝ) ^ (α.re - 1) ≤ C_fin := by
    induction k₀ with
    | zero => exact ⟨0, le_rfl, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩
    | succ N ih =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih
      refine ⟨max C₁ (‖coeff N‖ / (N + 1 : ℝ) ^ (α.re - 1)), le_max_of_le_left hC₁, fun m hm ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hlt | rfl
      · exact (hb₁ m hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨C_fin, hCfin_nn, hfin_le⟩ := hfin_lt
  let C : ℝ := max 1 (max C_fin (‖coeff k₀‖ * Real.exp B_exp))
  refine ⟨C, by positivity, fun m ↦ ?_⟩
  by_cases hm : m < k₀
  · have hrpos : 0 < (m + 1 : ℝ) ^ (α.re - 1) := Real.rpow_pos_of_pos (by positivity) _
    have hdiv : ‖coeff m‖ / (m + 1 : ℝ) ^ (α.re - 1) ≤ C := calc
      ‖coeff m‖ / (m + 1 : ℝ) ^ (α.re - 1) ≤ C_fin := hfin_le m hm
      _ ≤ max C_fin (‖coeff k₀‖ * Real.exp B_exp) := le_max_left _ _
      _ ≤ C := le_max_right _ _
    exact (div_le_iff₀ hrpos).mp hdiv
  · exact (hge_bound m (le_of_not_gt hm)).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _))
        (Real.rpow_nonneg (by positivity) _))

/-- Uniform upper bound on Pochhammer ratios `(β + s)_m / (γ + s)_m` for `s` in a compact set
avoiding non-positive integer poles of `γ + s`. -/
theorem norm_ascPochhammer_div_ascPochhammer_uniform {K : Set ℂ} (hK : IsCompact K) (β γ : ℂ)
    (hγ : ∀ s ∈ K, ∀ k : ℕ, γ + s + (k : ℂ) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ K, ∀ m : ℕ,
      ‖(ascPochhammer ℂ m).eval (β + s) / (ascPochhammer ℂ m).eval (γ + s)‖ ≤
        C * (m + 1 : ℝ) ^ (β.re - γ.re) := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨1, zero_lt_one, fun _ hs ↦ hs.elim⟩
  obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall 0
  let M : ℝ := max 1 M₀
  have hs_le : ∀ s ∈ K, ‖s‖ ≤ M := fun s hs ↦
    (mem_closedBall_zero_iff.mp (hM₀ hs)).trans (le_max_right _ _)
  let k₀ : ℕ := Nat.ceil (2 * (‖γ‖ + M) + 2) + 1
  have hγs_ge : ∀ s ∈ K, ∀ k : ℕ, k₀ ≤ k →
      ((k + 1 : ℝ) / 2) ≤ ‖γ + s + (k : ℂ)‖ := fun s hs k hk ↦ by
    have hnorm : ‖γ + s‖ ≤ ‖γ‖ + M := (norm_add_le _ _).trans
      (by linarith [hs_le s hs])
    have hk_ge : 2 * (‖γ‖ + M) + 2 ≤ (k : ℝ) := by
      have h1 : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
      have h2 : 2 * (‖γ‖ + M) + 2 ≤ Nat.ceil (2 * (‖γ‖ + M) + 2) := Nat.le_ceil _
      have h3 : (k₀ : ℝ) = Nat.ceil (2 * (‖γ‖ + M) + 2) + 1 := by dsimp [k₀]; push_cast; rfl
      linarith
    have hrev := norm_sub_norm_le ((k : ℂ)) (-(γ + s))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_natCast] at hrev
    have htri : (k : ℝ) - ‖γ + s‖ ≤ ‖γ + s + (k : ℂ)‖ := by simpa [add_comm] using hrev
    linarith
  let ratio : ℂ → ℕ → ℂ := fun s m ↦
    (ascPochhammer ℂ m).eval (β + s) / (ascPochhammer ℂ m).eval (γ + s)
  have hγ_poch_ne : ∀ s ∈ K, ∀ m : ℕ, (ascPochhammer ℂ m).eval (γ + s) ≠ 0 := fun s hs m ↦ by
    rw [ne_eq, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨k, _, hk⟩
    exact hγ s hs k (by rw [hk]; ring)
  have hfin_bound : ∀ m : ℕ, ∃ C_m : ℝ, 0 < C_m ∧ ∀ s ∈ K,
      ‖ratio s m‖ ≤ C_m * (m + 1 : ℝ) ^ (β.re - γ.re) := fun m ↦ by
    let g : ℂ → ℝ := fun s ↦ ‖ratio s m‖ / (m + 1 : ℝ) ^ (β.re - γ.re)
    have hcont : ContinuousOn g K := by
      refine ContinuousOn.div (ContinuousOn.norm ?_) continuousOn_const fun _ _ ↦
        (Real.rpow_pos_of_pos (by positivity) _).ne'
      refine ContinuousOn.div ?_ ?_ fun s hs ↦ hγ_poch_ne s hs m
      · exact ((ascPochhammer ℂ m).continuous.comp
          (continuous_const.add continuous_id)).continuousOn
      · exact ((ascPochhammer ℂ m).continuous.comp
          (continuous_const.add continuous_id)).continuousOn
    obtain ⟨s₀, _, hs₀⟩ := hK.exists_isMaxOn hKne hcont
    let C_m : ℝ := max 1 (g s₀)
    refine ⟨C_m, by positivity, fun s hs ↦ ?_⟩
    have hg : g s ≤ C_m := (hs₀ hs).trans (le_max_right _ _)
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (by positivity) _)).mp hg
  have hle_k₀ : ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ m ≤ k₀, ∀ s ∈ K,
      ‖ratio s m‖ ≤ C₀ * (m + 1 : ℝ) ^ (β.re - γ.re) := by
    induction k₀ with
    | zero =>
      obtain ⟨C₀, hC₀, hb⟩ := hfin_bound 0
      exact ⟨C₀, hC₀, fun m hm s hs ↦ Nat.le_zero.mp hm ▸ hb s hs⟩
    | succ N ih =>
      obtain ⟨C₁, hC₁, hb₁⟩ := ih
      obtain ⟨C₂, hC₂, hb₂⟩ := hfin_bound (N + 1)
      refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁ (le_max_left _ _), fun m hm s hs ↦ ?_⟩
      rcases Nat.lt_or_eq_of_le hm with hlt | rfl
      · exact (hb₁ m (Nat.lt_succ_iff.mp hlt) s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
      · exact (hb₂ s hs).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _))
  obtain ⟨C₀, hC₀pos, hfin⟩ := hle_k₀
  let E_err : ℝ := 2 * ‖β - γ‖ * (1 + ‖γ‖ + M) + 2 * ‖β - γ‖ ^ 2
  have hstep : ∀ s ∈ K, ∀ k : ℕ, k₀ ≤ k →
      ‖1 + (β - γ) / (γ + s + (k : ℂ))‖ ≤
        Real.exp ((β.re - γ.re) * (k + 1 : ℝ)⁻¹ + E_err * ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro s hs k hk
    have hfac := norm_one_add_le_exp ((β - γ) / (γ + s + (k : ℂ)))
    have hden := hγs_ge s hs k hk
    have hden_pos : (0 : ℝ) < (k + 1 : ℝ) / 2 := by positivity
    have hinv_diff : ‖(γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹‖ ≤
        2 * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      have hk1 : (k + 1 : ℂ) ≠ 0 := Nat.cast_add_one_ne_zero k
      have hgs : γ + s + (k : ℂ) ≠ 0 := hγ s hs k
      have heq : (γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹ =
          (1 - γ - s) / ((γ + s + (k : ℂ)) * (k + 1 : ℂ)) := by
        field_simp [hk1, hgs]; ring
      rw [heq, norm_div, norm_mul, ← Nat.cast_add_one, Complex.norm_natCast]
      have hnum : ‖1 - γ - s‖ ≤ 1 + ‖γ‖ + M := by
        calc ‖1 - γ - s‖ ≤ ‖(1 : ℂ) - γ‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ ‖(1 : ℂ)‖ + ‖γ‖ + M := add_le_add (norm_sub_le _ _) (hs_le s hs)
          _ = 1 + ‖γ‖ + M := by rw [norm_one]
      have hprod_ge : ((k + 1 : ℝ) ^ 2 / 2) ≤ ‖γ + s + (k : ℂ)‖ * (k + 1 : ℝ) := by
        calc (k + 1 : ℝ) ^ 2 / 2 = ((k + 1 : ℝ) / 2) * (k + 1 : ℝ) := by ring
          _ ≤ ‖γ + s + (k : ℂ)‖ * (k + 1 : ℝ) := mul_le_mul_of_nonneg_right hden (by positivity)
      calc ‖1 - γ - s‖ / (‖γ + s + (k : ℂ)‖ * ↑(k + 1))
          ≤ (1 + ‖γ‖ + M) / ((k + 1 : ℝ) ^ 2 / 2) := by
            push_cast
            exact div_le_div₀ (by positivity) hnum (by positivity) hprod_ge
        _ = 2 * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by field_simp
    have hre : ((β - γ) / (γ + s + (k : ℂ))).re ≤
        (β.re - γ.re) * (k + 1 : ℝ)⁻¹ +
          2 * ‖β - γ‖ * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      have hsplit : (β - γ) / (γ + s + (k : ℂ)) =
          (β - γ) * (k + 1 : ℂ)⁻¹ + (β - γ) * ((γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹) := by ring
      rw [hsplit, Complex.add_re]
      have hre1 : ((β - γ) * (k + 1 : ℂ)⁻¹).re = (β.re - γ.re) * (k + 1 : ℝ)⁻¹ := by
        have hc : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [hc, ← Complex.ofReal_inv, Complex.re_mul_ofReal, Complex.sub_re]
      have hre2 : ((β - γ) * ((γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)).re ≤
          2 * ‖β - γ‖ * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
        calc ((β - γ) * ((γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)).re
            ≤ ‖(β - γ) * ((γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹)‖ := Complex.re_le_norm _
          _ = ‖β - γ‖ * ‖(γ + s + (k : ℂ))⁻¹ - (k + 1 : ℂ)⁻¹‖ := norm_mul _ _
          _ ≤ ‖β - γ‖ * (2 * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_diff (norm_nonneg _)
          _ = 2 * ‖β - γ‖ * (1 + ‖γ‖ + M) * ((k + 1 : ℝ) ^ 2)⁻¹ := by ring
      linarith
    have hnsq : ‖(β - γ) / (γ + s + (k : ℂ))‖ ^ 2 / 2 ≤
        2 * ‖β - γ‖ ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by
      rw [norm_div, div_pow]
      have hsq_ge : ((k + 1 : ℝ) / 2) ^ 2 ≤ ‖γ + s + (k : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ hden_pos.le hden 2
      calc ‖β - γ‖ ^ 2 / ‖γ + s + (k : ℂ)‖ ^ 2 / 2
          ≤ ‖β - γ‖ ^ 2 / ((k + 1 : ℝ) / 2) ^ 2 / 2 := by gcongr
        _ = 2 * ‖β - γ‖ ^ 2 * ((k + 1 : ℝ) ^ 2)⁻¹ := by field_simp
    refine hfac.trans (Real.exp_le_exp.mpr ?_)
    dsimp only [E_err]
    linarith
  have hprod_ge : ∀ s ∈ K, ∀ m : ℕ, k₀ ≤ m →
      ‖ratio s m‖ ≤ ‖ratio s k₀‖ *
        Real.exp ((β.re - γ.re) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) +
          E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := by
    intro s hs m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hmul_step : ratio s (k₀ + d + 1) =
          ratio s (k₀ + d) * (1 + (β - γ) / (γ + s + (k₀ + d : ℕ))) := by
        dsimp only [ratio]
        rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval]
        have hden0 : γ + s + (k₀ + d : ℕ) ≠ 0 := hγ s hs (k₀ + d)
        field_simp [hγ_poch_ne s hs (k₀ + d), hden0]
        ring
      rw [← add_assoc, hmul_step, norm_mul]
      have hfac := hstep s hs (k₀ + d) (Nat.le_add_right k₀ d)
      have hico : Finset.Ico k₀ (k₀ + d + 1) = insert (k₀ + d) (Finset.Ico k₀ (k₀ + d)) := by
        ext x; simp [Finset.mem_Ico]
      have hnotmem : k₀ + d ∉ Finset.Ico k₀ (k₀ + d) := by simp
      calc ‖ratio s (k₀ + d)‖ * ‖1 + (β - γ) / (γ + s + ↑(k₀ + d))‖
          ≤ (‖ratio s k₀‖ * Real.exp ((β.re - γ.re) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d), ((k + 1 : ℝ) ^ 2)⁻¹)) *
            Real.exp ((β.re - γ.re) * ((k₀ + d : ℕ) + 1 : ℝ)⁻¹ +
              E_err * (((k₀ + d : ℕ) + 1 : ℝ) ^ 2)⁻¹) :=
            mul_le_mul ih hfac (norm_nonneg _) (by positivity)
        _ = ‖ratio s k₀‖ * Real.exp ((β.re - γ.re) *
              ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ)⁻¹) +
              E_err * ∑ k ∈ Finset.Ico k₀ (k₀ + d + 1), ((k + 1 : ℝ) ^ 2)⁻¹) := by
            rw [mul_assoc, ← Real.exp_add, hico, Finset.sum_insert hnotmem,
              Finset.sum_insert hnotmem]
            congr 2; push_cast; ring
  have hs_sum : Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 2)⁻¹) := by
    have hp := (Real.summable_nat_pow_inv (p := 2)).mpr (by norm_num)
    simpa [one_div] using (summable_nat_add_iff 1).mpr hp
  let S₂ : ℝ := ∑' k : ℕ, ((k + 1 : ℝ) ^ 2)⁻¹
  let H₀ : ℝ := ∑ k ∈ Finset.range k₀, ((k + 1 : ℝ)⁻¹)
  let B_exp : ℝ := |β.re - γ.re| * (1 + H₀) + E_err * S₂
  let C_fin : ℝ := C₀ * (k₀ + 1 : ℝ) ^ (β.re - γ.re)
  let C : ℝ := max C₀ (C_fin * Real.exp B_exp)
  refine ⟨C, lt_of_lt_of_le hC₀pos (le_max_left _ _), fun s hs m ↦ ?_⟩
  by_cases hm : m ≤ k₀
  · exact (hfin m hm s hs).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _))
  · have hm_ge : k₀ ≤ m := le_of_not_ge hm
    have hsplit : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) =
        (∑ k ∈ Finset.range m, ((k + 1 : ℝ)⁻¹)) - H₀ := by
      have hu : Finset.range k₀ ∪ Finset.Ico k₀ m = Finset.range m := by
        ext x; simp [Finset.mem_Ico]; omega
      have hd : Disjoint (Finset.range k₀) (Finset.Ico k₀ m) :=
        Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by simp at hx1 hx2; omega
      rw [← hu, Finset.sum_union hd]; ring
    have hlog := harmonic_sub_log_bounds m
    have hH0 : 0 ≤ H₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hre_le : (β.re - γ.re) * (∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹)) ≤
        (β.re - γ.re) * Real.log (m + 1) + |β.re - γ.re| * (1 + H₀) := by
      rw [hsplit]
      rcases le_or_gt 0 (β.re - γ.re) with hpos | hneg
      · rw [abs_of_nonneg hpos]; nlinarith [hlog.2]
      · rw [abs_of_neg hneg]; nlinarith [hlog.1]
    have hs2_le : ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹ ≤ S₂ :=
      hs_sum.sum_le_tsum _ fun _ _ ↦ by positivity
    have hE_nn : 0 ≤ E_err := by dsimp [E_err]; positivity
    have hrhs_exp : Real.exp ((β.re - γ.re) * Real.log (m + 1) + B_exp) =
        Real.exp B_exp * (m + 1 : ℝ) ^ (β.re - γ.re) := by
      rw [Real.exp_add, mul_comm (β.re - γ.re),
        ← Real.rpow_def_of_pos (by positivity : (0 : ℝ) < m + 1), mul_comm]
    have hk0_le := hfin k₀ le_rfl s hs
    calc ‖ratio s m‖
        ≤ ‖ratio s k₀‖ * Real.exp ((β.re - γ.re) * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ)⁻¹) +
            E_err * ∑ k ∈ Finset.Ico k₀ m, ((k + 1 : ℝ) ^ 2)⁻¹) := hprod_ge s hs m hm_ge
      _ ≤ C_fin * Real.exp ((β.re - γ.re) * Real.log (m + 1) + B_exp) := by
          refine mul_le_mul hk0_le (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
            (by dsimp [C_fin]; positivity)
          dsimp only [B_exp]
          nlinarith [hre_le, hs2_le, hE_nn]
      _ = (C_fin * Real.exp B_exp) * (m + 1 : ℝ) ^ (β.re - γ.re) := by rw [hrhs_exp]; ring
      _ ≤ C * (m + 1 : ℝ) ^ (β.re - γ.re) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)

end ScalarPochhammerBounds

section BinomialAndAbel

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma norm_ascPochhammer_eval_le {p : ℂ} {R : ℝ} (hp : ‖p‖ ≤ R) (m : ℕ) :
    ‖(ascPochhammer ℂ m).eval p‖ ≤ (ascPochhammer ℝ m).eval R := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have hfac : ‖p + (m : ℂ)‖ ≤ R + (m : ℝ) :=
      (norm_add_le _ _).trans (by simpa [Complex.norm_natCast] using add_le_add_right hp (m : ℝ))
    exact mul_le_mul ih hfac (norm_nonneg _) (le_trans (norm_nonneg _) ih)

private lemma norm_matrixPochhammer_le (P : Matrix n n ℂ) (m : ℕ) :
    ‖matrixPochhammer P m‖ ≤ (ascPochhammer ℝ m).eval ‖P‖ := by
  rcases isEmpty_or_nonempty n with h_empty | hne
  · rw [Subsingleton.elim (matrixPochhammer P m) 0, norm_zero]
    have hpos : ∀ k : ℕ, 0 ≤ (ascPochhammer ℝ k).eval ‖P‖ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval]; positivity
    exact hpos m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [matrixPochhammer_succ, ascPochhammer_succ_eval]
    refine (norm_mul_le _ _).trans ?_
    have hfac : ‖P + (m : ℂ) • (1 : Matrix n n ℂ)‖ ≤ ‖P‖ + (m : ℝ) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_natCast, norm_one, mul_one]
    exact mul_le_mul ih hfac (norm_nonneg _) (le_trans (norm_nonneg _) ih)

/-- Negative binomial matrix power series: for `‖z‖ < 1`,
`∑' m : ℕ, ((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m = matrixPow (1 - z) (-P)`. -/
theorem hasSum_matrixPochhammer_div_factorial (P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m)
      (matrixPow (1 - z) (-P)) := by
  have h1z_re : 0 < (1 - z).re := by
    have hzr : z.re < 1 := lt_of_le_of_lt (Complex.re_le_norm z) hz
    simp only [Complex.sub_re, Complex.one_re]; linarith
  have h1z_ne : (1 - z : ℂ) ≠ 0 := fun h ↦ by simp [h] at h1z_re
  let term : ℕ → ℂ → ℂ := fun m p ↦
    ((m.factorial : ℂ)⁻¹ * z ^ m) * (ascPochhammer ℂ m).eval p
  let φ : ℂ → ℂ := fun p ↦ (1 - z) ^ (-p)
  let Φ : ℕ → ℂ → ℂ := fun N p ↦ ∑ m ∈ Finset.range N, term m p
  have hφ_diff : DifferentiableOn ℂ φ Set.univ :=
    (Differentiable.const_cpow (differentiable_id (𝕜 := ℂ)).neg (Or.inl h1z_ne)).differentiableOn
  have hΦ_diff : ∀ N : ℕ, DifferentiableOn ℂ (Φ N) Set.univ := fun N ↦ by
    refine Differentiable.differentiableOn ?_
    exact Differentiable.fun_sum fun m _ ↦ (ascPochhammer ℂ m).differentiable.const_mul _
  have hpoint : ∀ p : ℂ, HasSum (fun m : ℕ ↦ term m p) (φ p) := fun p ↦ by
    have htau := TauCeti.hasSum_multichoose_mul_geometric_complex_of_norm_lt_one (r := p) hz
    have hcongr : (fun m : ℕ ↦ Ring.multichoose p m * z ^ m) = fun m ↦ term m p := by
      ext m
      have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer p m
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
      dsimp only [term]
      have hfac_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      rw [← hm]
      field_simp [hfac_ne]
    rw [hcongr, one_div, ← Complex.cpow_neg] at htau
    exact htau
  have hconv : ∀ K ⊆ Set.univ, IsCompact K → TendstoUniformlyOn Φ φ Filter.atTop K := by
    intro K _ hK
    rcases K.eq_empty_or_nonempty with rfl | _
    · exact tendstoUniformlyOn_empty
    obtain ⟨M₀, hM₀⟩ := hK.isBounded.subset_closedBall 0
    let R : ℝ := max 0 M₀
    have hR_nn : 0 ≤ R := le_max_left _ _
    let u : ℕ → ℝ := fun m ↦ Ring.multichoose R m * ‖z‖ ^ m
    have hu : Summable u := by
      have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
      exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz').summable
    have hbound : ∀ m : ℕ, ∀ p ∈ K, ‖term m p‖ ≤ u m := fun m p hp ↦ by
      have hpR : ‖p‖ ≤ R := (mem_closedBall_zero_iff.mp (hM₀ hp)).trans (le_max_right _ _)
      have heval := norm_ascPochhammer_eval_le hpR m
      have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer R m
      rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
      dsimp only [term, u]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hmul_le : ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * ‖(ascPochhammer ℂ m).eval p‖ ≤
          ((m.factorial : ℝ)⁻¹ * ‖z‖ ^ m) * (ascPochhammer ℝ m).eval R :=
        mul_le_mul_of_nonneg_left heval (by positivity)
      refine hmul_le.trans_eq ?_
      rw [← hm]
      have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
      field_simp [hfac_ne]
    have htunif := tendstoUniformlyOn_tsum_nat hu hbound
    have htsum_eq : (fun p : ℂ ↦ ∑' m : ℕ, term m p) = φ := funext fun p ↦ (hpoint p).tsum_eq
    simpa [Φ, htsum_eq] using htunif
  have htend_calc := Matrix.tendsto_holoCalc_of_tendstoUniformlyOn (M := P) isOpen_univ
    (Set.subset_univ _) (Eventually.of_forall hΦ_diff) hφ_diff hconv
  have hΦ_calc : ∀ N : ℕ, Matrix.holoCalc Set.univ (Φ N) P =
      ∑ m ∈ Finset.range N, ((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m := by
    intro N
    induction N with
    | zero =>
      have h0 : Φ 0 = fun _ ↦ (0 : ℂ) := by ext p; simp [Φ]
      rw [h0, Matrix.holoCalc_const (0 : ℂ) isOpen_univ (Set.subset_univ _), zero_smul,
        Finset.range_zero, Finset.sum_empty]
    | succ N ih =>
      have hdiffN : DifferentiableOn ℂ (Φ N) Set.univ := hΦ_diff N
      have hdiff_term : DifferentiableOn ℂ (term N) Set.univ :=
        ((ascPochhammer ℂ N).differentiable.const_mul _).differentiableOn
      have hsplit : Φ (N + 1) = fun p ↦ Φ N p + term N p := by
        ext p; simp [Φ, Finset.sum_range_succ]
      rw [hsplit, Matrix.holoCalc_add isOpen_univ (Set.subset_univ _) hdiffN hdiff_term, ih,
        Finset.sum_range_succ]
      congr 1
      dsimp only [term]
      rw [Matrix.holoCalc_smul, Matrix.holoCalc_polynomial isOpen_univ (Set.subset_univ _),
        matrixPochhammer_def]
  have hφ_calc : Matrix.holoCalc Set.univ φ P = matrixPow (1 - z) (-P) := by
    have hcpow_diff : DifferentiableOn ℂ (fun w : ℂ ↦ (1 - z) ^ w) Set.univ :=
      (Differentiable.const_cpow differentiable_id (Or.inl h1z_ne)).differentiableOn
    let ψ : ℂ → ℂ := fun p ↦ -p
    have hcomp := Matrix.holoCalc_comp (M := P) (ψ := ψ) isOpen_univ isOpen_univ
      (Set.subset_univ _) (differentiable_id (𝕜 := ℂ)).neg.differentiableOn
      (Set.mapsTo_univ ψ Set.univ) hcpow_diff
    have hneg_id : Matrix.holoCalc Set.univ ψ P = -P := by
      have hneg : ψ = fun p ↦ (-1 : ℂ) * id p := by ext p; simp [ψ]
      rw [hneg, Matrix.holoCalc_smul, Matrix.holoCalc_id isOpen_univ (Set.subset_univ _),
        neg_one_smul]
    have hφ_eq : φ = (fun w : ℂ ↦ (1 - z) ^ w) ∘ ψ := rfl
    rw [hφ_eq, hcomp.2, hneg_id, ← Matrix.analyticCalc_eq_holoCalc isOpen_univ (Set.subset_univ _)
      hcpow_diff, ← matrixPow_eq_analyticCalc h1z_ne (-P)]
  simp_rw [hΦ_calc, hφ_calc] at htend_calc
  have hsum_norm : Summable fun m : ℕ ↦ ‖((m.factorial : ℂ)⁻¹ * z ^ m) • matrixPochhammer P m‖ := by
    have hz' : |‖z‖| < 1 := by simpa [abs_of_nonneg (norm_nonneg z)] using hz
    have hu := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hz' (r := ‖P‖)).summable
    refine hu.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_
    have hm := Ring.factorial_nsmul_multichoose_eq_ascPochhammer ‖P‖ m
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at hm
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
    have hcoeff_nn : 0 ≤ (m.factorial : ℝ)⁻¹ * ‖z‖ ^ m := by positivity
    have h1 := mul_le_mul_of_nonneg_left (norm_matrixPochhammer_le P m) hcoeff_nn
    refine h1.trans_eq ?_
    rw [← hm]
    have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    field_simp [hfac_ne]
  exact (hasSum_iff_tendsto_nat_of_summable_norm hsum_norm).mpr htend_calc

/-- Matrix binomial series: for `‖z‖ < 1`,
`∑' m : ℕ, z ^ m • matrixChoose P m = matrixPow (1 + z) P`. -/
theorem hasSum_matrixChoose_mul_pow (P : Matrix n n ℂ) {z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun m : ℕ ↦ z ^ m • matrixChoose P m) (matrixPow (1 + z) P) := by
  have hz' : ‖-z‖ < 1 := by simpa using hz
  have hs := hasSum_matrixPochhammer_div_factorial (-P) hz'
  have heq_sum : (fun m : ℕ ↦ ((m.factorial : ℂ)⁻¹ * (-z) ^ m) • matrixPochhammer (-P) m) =
      fun m ↦ z ^ m • matrixChoose P m := by
    ext m
    have hch := matrixChoose_neg (-P) m
    rw [neg_neg] at hch
    have hscalar : (m.factorial : ℂ)⁻¹ * (-z) ^ m =
        z ^ m * ((-1 : ℂ) ^ m / (m.factorial : ℂ)) := by
      rw [neg_eq_neg_one_mul z, mul_pow, div_eq_inv_mul]
      ring
    rw [hch, smul_smul, hscalar]
  have h1z : (1 - -z : ℂ) = 1 + z := sub_neg_eq_add 1 z
  have hPP : -(-P) = P := neg_neg P
  rwa [heq_sum, h1z, hPP] at hs

/-- Ordered Dirichlet/summation-by-parts convergence for alternating normed-space series:
if `a m → 0` and `∑' m, ‖a (m + 1) - a m‖ < ∞`, then `∑ m ∈ Finset.range N, (-1) ^ m • a m`
converges to a limit as `N → ∞`. -/
theorem tendsto_sum_range_alternating_of_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {a : ℕ → E}
    (ha : Filter.Tendsto a Filter.atTop (𝓝 0))
    (hdiff : Summable fun m : ℕ ↦ ‖a (m + 1) - a m‖) :
    ∃ S : E, Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • a m) Filter.atTop (𝓝 S) := by
  let s : ℕ → ℂ := fun m ↦ (1 - (-1 : ℂ) ^ m) / 2
  have hs_diff : ∀ m : ℕ, s (m + 1) - s m = (-1 : ℂ) ^ m := fun m ↦ by
    dsimp only [s]; rw [pow_succ]; ring
  have hs_norm : ∀ m : ℕ, ‖s m‖ ≤ 1 := fun m ↦ by
    dsimp only [s]
    rw [norm_div, Complex.norm_ofNat]
    have htri : ‖1 - (-1 : ℂ) ^ m‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by norm_num)
    linarith
  have hsbp : ∀ N : ℕ,
      ∑ m ∈ Finset.range N, ((-1 : ℂ) ^ m) • a m =
        s N • a N - ∑ m ∈ Finset.range N, s (m + 1) • (a (m + 1) - a m) := by
    intro N
    induction N with
    | zero => simp [s]
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, ← hs_diff N]
      simp only [sub_smul, smul_sub]
      abel
  have hsum_diff : Summable fun m : ℕ ↦ s (m + 1) • (a (m + 1) - a m) := by
    refine hdiff.of_norm_bounded fun m ↦ ?_
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs_norm (m + 1))
  let D : E := ∑' m : ℕ, s (m + 1) • (a (m + 1) - a m)
  refine ⟨-D, ?_⟩
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ s N • a N) Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) (by simpa using ha.norm)
    rw [norm_smul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hs_norm N)
  have ht2 : Filter.Tendsto
      (fun N : ℕ ↦ ∑ m ∈ Finset.range N, s (m + 1) • (a (m + 1) - a m))
      Filter.atTop (𝓝 D) := hsum_diff.hasSum.tendsto_sum_nat
  have hsub := ht1.sub ht2
  rw [zero_sub] at hsub
  exact hsub.congr fun N ↦ (hsbp N).symm

end BinomialAndAbel

section AbelLimit

/-- Abel's limit theorem for matrix power series: if the partial sums
`∑ m ∈ Finset.range N, c m` converge to `S`, then `∑' m : ℕ, (r : ℂ) ^ m • c m` converges to
`S` as `r → 1⁻` in `ℝ`. -/
theorem tendsto_tsum_pow_nhdsLT_one {n : Type*} {c : ℕ → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hc : Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c m) Filter.atTop (𝓝 S)) :
    Filter.Tendsto (fun r : ℝ ↦ ∑' m : ℕ, (r : ℂ) ^ m • c m) (𝓝[<] (1 : ℝ)) (𝓝 S) := by
  let e : Matrix n n ℂ ≃+ (n → n → ℂ) :=
    { toFun := fun A i j ↦ A i j
      invFun := Matrix.of
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  have he_symm_cont : Continuous e.symm :=
    continuous_matrix fun i j ↦ (continuous_apply_apply i j)
  have hc_entry : ∀ a b : n, Filter.Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, c m a b)
      Filter.atTop (𝓝 (S a b)) := fun a b ↦ by
    have hev := (Continuous.matrix_elem continuous_id a b).continuousAt.tendsto.comp hc
    refine hev.congr fun N ↦ ?_
    simp [Matrix.sum_apply]
  have hentry : ∀ i j : n, Filter.Tendsto (fun r : ℝ ↦ (∑' m : ℕ, (r : ℂ) ^ m • c m) i j)
      (𝓝[<] (1 : ℝ)) (𝓝 (S i j)) := by
    intro i j
    have habel : Filter.Tendsto (fun r : ℝ ↦ ∑' m : ℕ, c m i j * (r : ℂ) ^ m)
        (𝓝[<] (1 : ℝ)) (𝓝 (S i j)) :=
      (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (hc_entry i j)).comp Filter.tendsto_map
    have hev_eq : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ),
        ∑' m : ℕ, c m i j * (r : ℂ) ^ m = (∑' m : ℕ, ((r : ℂ) ^ m • c m)) i j := by
      filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r (hr : r ∈ Set.Ioo 0 1)
      have hr1 : ‖(r : ℂ)‖ < 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hr.1.le]
        exact hr.2
      have hhas_pi : HasSum (fun m : ℕ ↦ fun a b : n ↦ c m a b * (r : ℂ) ^ m)
          (fun a b : n ↦ ∑' m : ℕ, c m a b * (r : ℂ) ^ m) := by
        refine Pi.hasSum.mpr fun a ↦ Pi.hasSum.mpr fun b ↦ ?_
        have hs := summable_powerSeries_of_norm_lt_one (hc_entry a b).cauchySeq hr1
        exact hs.hasSum
      have hhas_mat : HasSum (fun m : ℕ ↦ (r : ℂ) ^ m • c m)
          (e.symm fun a b : n ↦ ∑' m : ℕ, c m a b * (r : ℂ) ^ m) := by
        have hm := hhas_pi.map e.symm he_symm_cont
        refine hm.congr_fun fun m ↦ ?_
        ext a b
        change ((r : ℂ) ^ m • c m) a b = Matrix.of (fun a b ↦ c m a b * (r : ℂ) ^ m) a b
        simp [mul_comm]
      rw [hhas_mat.tsum_eq]
      rfl
    exact habel.congr' hev_eq
  have hpi : Filter.Tendsto (fun r : ℝ ↦ e (∑' m : ℕ, (r : ℂ) ^ m • c m))
      (𝓝[<] (1 : ℝ)) (𝓝 (e S)) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ hentry i j
  have hback := he_symm_cont.continuousAt.tendsto.comp hpi
  exact hback.congr fun _ ↦ rfl

end AbelLimit

end Papers.arxiv_2302_14322

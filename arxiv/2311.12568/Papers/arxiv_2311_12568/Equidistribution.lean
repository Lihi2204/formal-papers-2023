module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alec Schiavoni Piazza, David Meadon,
   Stefano Serra-Capizzano, "The $\beta$ Maps: Strong Clustering and Distribution Results on the
   Complex Unit Circle", arXiv:2311.12568, https://arxiv.org/abs/2311.12568. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.ZeroClustering
public import Mathlib.Analysis.Complex.Polynomial.Basic

import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Polynomial Root Equidistribution on the Complex Unit Circle

This module proves unconditionally under standard Lean axioms the Szegő--Jentzsch--Bilu
equidistribution theorem for the roots of complex polynomials $P_n \in \mathbb{C}[X]$ satisfying
$P_n(0) \neq 0$, $\deg P_n \to \infty$, and $\frac{1}{\deg P_n} \log L(P_n) \to 0$, where $L(P_n)$
is the Erdős--Turán ratio `Polynomial.erdosTuranRatio`.

## Main declarations

- `Papers.arxiv_2311_12568.norm_roots_unit_zpow_sum_div_le`: quantitative bound on unit-projected
  Fourier moments $\frac{1}{\deg P} \sum_{\rho} (\rho / \|\rho\|)^m$ for $m \neq 0$.
- `Papers.arxiv_2311_12568.tendsto_roots_unit_zpow_sum_div`: vanishing of all nonzero Fourier
  moments of the unit-projected root distribution.
- `Papers.arxiv_2311_12568.tendsto_roots_unit_continuous_sum_div`: equidistribution of the
  unit-projected roots against any continuous test function on $S^1$.
- `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_erdosTuranRatio`: main unconditional
  equidistribution theorem for bounded continuous functions on $\mathbb{C}$.
- `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_bounded_support`: specialization to
  continuous functions of bounded support.
- `Papers.arxiv_2311_12568.tendsto_log_erdosTuranRatio_div_natDegree_of_circleSupNorm_or_l1Norm`:
  vanishing of $\frac{1}{\deg P_n} \log L(P_n)$ under endpoint lower bounds and polynomial growth
  of `Polynomial.circleSupNorm` or `Polynomial.l1Norm`.
- `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm`: corollary for
  polynomial sequences with fixed nonzero endpoint coefficient lower bounds and polynomial growth
  of either `Polynomial.circleSupNorm` or `Polynomial.l1Norm`.
- `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm_bounded_support`:
  bounded-support specialization of `tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm`.
- `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_monic_l1Norm`: monic `l1Norm`
  specialization indexed directly by `n`.

## Source correspondence

Corresponds to `Beta-matrix-sequence.tex` (Section 5):
- `\label{Weyl-distributions}` (Part 1, unconditional Szegő--Jentzsch--Bilu polynomial root
  equidistribution infrastructure):
  `Papers.arxiv_2311_12568.norm_roots_unit_zpow_sum_div_le`,
  `Papers.arxiv_2311_12568.tendsto_roots_unit_zpow_sum_div`,
  `Papers.arxiv_2311_12568.tendsto_roots_unit_continuous_sum_div`,
  `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_erdosTuranRatio`,
  `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_bounded_support`,
  `Papers.arxiv_2311_12568.tendsto_log_erdosTuranRatio_div_natDegree_of_circleSupNorm_or_l1Norm`,
  `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm`,
  `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm_bounded_support`,
  `Papers.arxiv_2311_12568.tendsto_roots_sum_div_of_monic_l1Norm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped Polynomial Real ComplexConjugate
open Filter MeasureTheory Metric Topology

namespace Papers.arxiv_2311_12568

/-! ### Multiset and $L^1(S^1)$ Mahler-Measure Helpers -/

private lemma multiset_prod_le_prod {m : Multiset ℂ} {f g : ℂ → ℝ}
    (hf : ∀ x ∈ m, 0 ≤ f x) (hfg : ∀ x ∈ m, f x ≤ g x) :
    (m.map f).prod ≤ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    have hf_a := hf a (Multiset.mem_cons_self _ _)
    have hfg_a := hfg a (Multiset.mem_cons_self _ _)
    have hf_m : ∀ x ∈ m, 0 ≤ f x := fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)
    have hprod0 : 0 ≤ (m.map f).prod := Multiset.prod_nonneg fun y hy ↦ by
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy
      exact hf_m x hx
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_le_mul hfg_a (ih hf_m fun x hx ↦ hfg x (Multiset.mem_cons_of_mem hx))
      hprod0 (hf_a.trans hfg_a)

private lemma norm_multiset_prod (m : Multiset ℂ) : ‖m.prod‖ = (m.map norm).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

private lemma re_multiset_sum (m : Multiset ℂ) : m.sum.re = (m.map Complex.re).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]

private lemma norm_multiset_sum_le (m : Multiset ℂ) : ‖m.sum‖ ≤ (m.map norm).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
    simp only [Multiset.sum_cons, Multiset.map_cons]
    exact (norm_add_le _ _).trans (add_le_add_right ih _)

private lemma multiset_map_sub (m : Multiset ℂ) (f g : ℂ → ℝ) :
    (m.map fun x ↦ f x - g x).sum = (m.map f).sum - (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]; ring

private lemma multiset_map_add_complex (m : Multiset ℂ) (f g : ℂ → ℂ) :
    (m.map fun x ↦ f x + g x).sum = (m.map f).sum + (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]; ring

private lemma multiset_map_sub_complex (m : Multiset ℂ) (f g : ℂ → ℂ) :
    (m.map fun x ↦ f x - g x).sum = (m.map f).sum - (m.map g).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih]; ring

private lemma multiset_map_const_mul_complex (m : Multiset ℂ) (c : ℂ) (f : ℂ → ℂ) :
    (m.map fun x ↦ c * f x).sum = c * (m.map f).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [ih, mul_add]

private lemma root_ne_zero_of_coeff_zero_ne_zero {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {ρ : ℂ} (hρ : ρ ∈ P.roots) : ρ ≠ 0 := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  rintro rfl
  exact h0 (by simpa [Polynomial.IsRoot, Polynomial.coeff_zero_eq_eval_zero] using
    (Polynomial.mem_roots hP).mp hρ)

private lemma norm_coeff_zero_le_mahlerMeasure (P : ℂ[X]) :
    ‖P.coeff 0‖ ≤ P.mahlerMeasure := by
  by_cases hP : P = 0
  · simp [hP]
  have hfac : P = Polynomial.C P.leadingCoeff * (P.roots.map fun ρ ↦ Polynomial.X -
      Polynomial.C ρ).prod := (IsAlgClosed.splits P).eq_prod_roots
  have heval0 : P.coeff 0 = P.leadingCoeff * (P.roots.map fun ρ ↦ -ρ).prod := by
    rw [Polynomial.coeff_zero_eq_eval_zero]
    conv_lhs => rw [hfac]
    simp [Polynomial.eval_multiset_prod]
  have hnorm0 : ‖P.coeff 0‖ = ‖P.leadingCoeff‖ * (P.roots.map norm).prod := by
    rw [heval0, norm_mul, norm_multiset_prod, Multiset.map_map]
    congr 1; congr 1
    exact Multiset.map_congr rfl fun ρ _ ↦ by simp
  have hprod_le : (P.roots.map norm).prod ≤ (P.roots.map fun ρ ↦ max 1 ‖ρ‖).prod :=
    multiset_prod_le_prod (fun ρ _ ↦ norm_nonneg ρ) (fun ρ _ ↦ le_max_right 1 ‖ρ‖)
  rw [hnorm0, P.mahlerMeasure_eq_leadingCoeff_mul_prod_roots]
  exact mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)

private lemma log_l1Norm_sub_logMahlerMeasure_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    Real.log P.l1Norm - P.logMahlerMeasure ≤ Real.log P.erdosTuranRatio := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hl1_pos : 0 < P.l1Norm := (norm_pos_iff.mpr h0).trans_le (P.norm_coeff_le_l1Norm 0)
  have hmm_pos : 0 < P.mahlerMeasure := P.mahlerMeasure_pos_of_ne_zero hP
  have ha0 : 0 < ‖P.coeff 0‖ := norm_pos_iff.mpr h0
  have haN : 0 < ‖P.leadingCoeff‖ := norm_pos_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP)
  have hsqrt_pos : 0 < √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) := Real.sqrt_pos.mpr (mul_pos ha0 haN)
  have hsqrt_le : √(‖P.coeff 0‖ * ‖P.leadingCoeff‖) ≤ P.mahlerMeasure := by
    rw [← Real.sqrt_sq hmm_pos.le]
    exact Real.sqrt_le_sqrt (by
      rw [sq]
      exact mul_le_mul (norm_coeff_zero_le_mahlerMeasure P) (P.leadingCoeff_le_mahlerMeasure)
        (norm_nonneg _) hmm_pos.le)
  have hdiv_le : P.l1Norm / P.mahlerMeasure ≤ P.erdosTuranRatio := by
    rw [P.erdosTuranRatio_def]
    exact div_le_div_of_nonneg_left hl1_pos.le hsqrt_pos hsqrt_le
  rw [P.logMahlerMeasure_eq_log_MahlerMeasure, ← Real.log_div hl1_pos.ne' hmm_pos.ne']
  exact Real.log_le_log (div_pos hl1_pos hmm_pos) hdiv_le

private lemma ae_eval_circleMap_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    ∀ᵐ θ : ℝ ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
      P.eval (circleMap 0 1 θ) ≠ 0 := by
  rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
  have hs : {θ : ℝ | θ ∈ Set.Icc 0 (2 * Real.pi) ∧ P.eval (circleMap 0 1 θ) = 0} ⊆
      {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ P.eval (circleMap 0 1 θ) = 0} ∪
        {2 * Real.pi} := fun θ ⟨hθ, hev⟩ ↦
    (eq_or_lt_of_le hθ.2).elim (fun h ↦ Or.inr h) (fun h ↦ Or.inl ⟨⟨hθ.1, h⟩, hev⟩)
  have hinj : ({θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      P.eval (circleMap 0 1 θ) = 0}).InjOn (circleMap 0 1) :=
    (injOn_circleMap_of_abs_sub_le' (c := 0) (R := 1) (a := 0) (b := 2 * Real.pi)
      one_ne_zero (by linarith)).mono fun _ h ↦ h.1
  have hfin : {θ : ℝ | θ ∈ Set.Ico 0 (2 * Real.pi) ∧ P.eval (circleMap 0 1 θ) = 0}.Finite :=
    Set.Finite.of_finite_image (f := circleMap 0 1) (P.roots.finite_toSet.subset fun z hz ↦ by
      rcases hz with ⟨θ, ⟨_, hev⟩, rfl⟩; exact (Polynomial.mem_roots hP).mpr hev) hinj
  refine ((hfin.union (Set.finite_singleton (2 * Real.pi))).subset fun θ hθ ↦ ?_).measure_zero
    volume
  simp only [Set.mem_ofPred_eq, Classical.not_imp, not_not] at hθ
  exact hs hθ

private lemma circleAverage_abs_log_norm_sub_logMahlerMeasure_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0) :
    Real.circleAverage (fun z ↦ |Real.log ‖P.eval z‖ - P.logMahlerMeasure|) 0 1 ≤
      2 * Real.log P.erdosTuranRatio := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hmm_pos : 0 < P.mahlerMeasure := P.mahlerMeasure_pos_of_ne_zero hP
  let C : ℝ := Real.log P.l1Norm - P.logMahlerMeasure
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    rw [P.logMahlerMeasure_eq_log_MahlerMeasure, sub_nonneg]
    exact Real.log_le_log hmm_pos P.mahlerMeasure_le_l1Norm
  have hint_log : CircleIntegrable (fun z ↦ Real.log ‖P.eval z‖) 0 1 :=
    P.intervalIntegrable_mahlerMeasure
  have hint_diff : CircleIntegrable (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure) 0 1 :=
    hint_log.sub (circleIntegrable_const _ _ _)
  have hae : ∀ᵐ θ : ℝ ∂volume.restrict (Set.Icc 0 (2 * Real.pi)),
      |Real.log ‖P.eval (circleMap 0 1 θ)‖ - P.logMahlerMeasure| ≤
        2 * C - (Real.log ‖P.eval (circleMap 0 1 θ)‖ - P.logMahlerMeasure) := by
    filter_upwards [ae_eval_circleMap_ne_zero hP] with θ hθ
    have hnorm_le : ‖P.eval (circleMap 0 1 θ)‖ ≤ P.l1Norm :=
      (Polynomial.norm_eval_le_circleSupNorm (by simp)).trans P.circleSupNorm_le_l1Norm
    have hle_C : Real.log ‖P.eval (circleMap 0 1 θ)‖ - P.logMahlerMeasure ≤ C :=
      sub_le_sub_right (Real.log_le_log (norm_pos_iff.mpr hθ) hnorm_le) _
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmono : Real.circleAverage (fun z ↦ |Real.log ‖P.eval z‖ - P.logMahlerMeasure|) 0 1 ≤
      Real.circleAverage (fun z ↦ 2 * C - (Real.log ‖P.eval z‖ - P.logMahlerMeasure)) 0 1 := by
    rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict
      Real.two_pi_pos.le hint_diff.abs ((circleIntegrable_const _ _ _).sub hint_diff) hae)
      (by positivity)
  have havg0 : Real.circleAverage (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure) 0 1 = 0 := by
    rw [Real.circleAverage_fun_sub hint_log (circleIntegrable_const _ _ _),
      Real.circleAverage_const, ← P.logMahlerMeasure_def, sub_self]
  have hrhs_eq : Real.circleAverage (fun z ↦ 2 * C - (Real.log ‖P.eval z‖ - P.logMahlerMeasure))
      0 1 = 2 * C := by
    rw [Real.circleAverage_fun_sub (circleIntegrable_const _ _ _) hint_diff,
      Real.circleAverage_const, havg0, sub_zero]
  refine (hmono.trans_eq hrhs_eq).trans ?_
  exact mul_le_mul_of_nonneg_left (log_l1Norm_sub_logMahlerMeasure_le h0) (by norm_num)

/-! ### Step 2: Herglotz--Riesz--Poisson Formula and Reflected Root Moments -/

private noncomputable def reflInv (ρ : ℂ) : ℂ :=
  if 1 ≤ ‖ρ‖ then ρ⁻¹ else star ρ

private lemma norm_reflInv_le_one (ρ : ℂ) : ‖reflInv ρ‖ ≤ 1 := by
  dsimp only [reflInv]
  split_ifs with h
  · rw [norm_inv]; exact inv_le_one_of_one_le₀ h
  · rw [norm_star]; exact (lt_of_not_ge h).le

private lemma reflInv_eq_min_mul_star_unit {ρ : ℂ} (hρ : ρ ≠ 0) :
    reflInv ρ = ((min ‖ρ‖ ‖ρ‖⁻¹ : ℝ) : ℂ) * star (ρ / ‖ρ‖) := by
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hstar_div : star (ρ / (‖ρ‖ : ℂ)) = star ρ / (‖ρ‖ : ℂ) := by
    rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
  dsimp only [reflInv]
  split_ifs with h
  · rw [min_eq_right ((inv_le_one_of_one_le₀ h).trans h), hstar_div, Complex.ofReal_inv,
      Complex.inv_def, Complex.normSq_eq_norm_sq, Complex.star_def]
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  · push Not at h
    rw [min_eq_left (h.le.trans ((one_le_inv₀ hr).mpr h.le)), hstar_div]
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne']

private lemma norm_reflInv_sub_star_unit_le {ρ : ℂ} (hρ : ρ ≠ 0) {δ : ℝ} (hδ : 0 < δ)
    (hmem : ρ ∈ Complex.circleAnnulus 1 δ) :
    ‖reflInv ρ - star (ρ / ‖ρ‖)‖ ≤ δ := by
  simp only [Complex.mem_circleAnnulus_iff, mul_one] at hmem
  have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
  have hu_norm : ‖star (ρ / (‖ρ‖ : ℂ))‖ = 1 := by
    rw [norm_star, norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']
  have hdiff : reflInv ρ - star (ρ / (‖ρ‖ : ℂ)) =
      ((min ‖ρ‖ ‖ρ‖⁻¹ - 1 : ℝ) : ℂ) * star (ρ / (‖ρ‖ : ℂ)) := by
    rw [reflInv_eq_min_mul_star_unit hρ, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
  rw [hdiff, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hmin_le : min ‖ρ‖ ‖ρ‖⁻¹ ≤ 1 := (le_total ‖ρ‖ 1).elim
    (fun h ↦ (min_le_left _ _).trans h) (fun h ↦ (min_le_right _ _).trans (inv_le_one_of_one_le₀ h))
  have hmin_ge : 1 - δ ≤ min ‖ρ‖ ‖ρ‖⁻¹ := by
    refine le_min hmem.1.le ?_
    have h1δ : 1 + δ ≠ 0 := by linarith
    have hsub : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [h1δ]; ring
    have hdiv : δ / (1 + δ) ≤ δ := div_le_self hδ.le (by linarith)
    have hinv_ge : (1 + δ)⁻¹ ≤ ‖ρ‖⁻¹ := inv_anti₀ hr hmem.2.le
    exact (by linarith : 1 - δ ≤ (1 + δ)⁻¹).trans hinv_ge
  rw [abs_of_nonpos (sub_nonpos.mpr hmin_le), neg_sub]
  linarith

private lemma circleAverage_re_herglotzRieszKernel_const (c : ℝ) {w : ℂ}
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun _ : ℂ ↦ c)) 0 1 = c := by
  have hharm : InnerProductSpace.HarmonicOnNhd (fun _ : ℂ ↦ c) (Metric.closedBall 0 1) :=
    fun _ _ ↦ (analyticAt_const (v := (c : ℂ))).harmonicAt_re
  exact hharm.circleAverage_re_herglotzRieszKernel_smul hw

private lemma continuousOn_re_herglotzRieszKernel {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ContinuousOn (Complex.re ∘ herglotzRieszKernel 0 w) (Metric.sphere 0 |1|) :=
  Complex.continuous_re.comp_continuousOn <| continuousOn_herglotzRieszKernel_sphere <| by
    have hw_lt : ‖w‖ < 1 := by simpa using hw
    simpa [mem_sphere_zero_iff_norm] using hw_lt.ne

private lemma circleAverage_re_herglotzRieszKernel_mul_log_sub_posLog {ρ : ℂ} (hρ : ρ ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    Real.circleAverage
        ((Complex.re ∘ herglotzRieszKernel 0 w) •
          (fun z ↦ Real.log ‖z - ρ‖ - Real.log (max 1 ‖ρ‖))) 0 1 =
      Real.log ‖1 - reflInv ρ * w‖ := by
  have hw_lt : ‖w‖ < 1 := by simpa using hw
  have hK_cont := continuousOn_re_herglotzRieszKernel hw
  have hint_log : CircleIntegrable (fun z ↦ Real.log ‖z - ρ‖) 0 1 :=
    (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
  have hsplit : Real.circleAverage
      ((Complex.re ∘ herglotzRieszKernel 0 w) •
        (fun z ↦ Real.log ‖z - ρ‖ - Real.log (max 1 ‖ρ‖))) 0 1 =
      Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ‖))
        0 1 - Real.log (max 1 ‖ρ‖) := by
    have hfun : ((Complex.re ∘ herglotzRieszKernel 0 w) •
        (fun z ↦ Real.log ‖z - ρ‖ - Real.log (max 1 ‖ρ‖))) =
        ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ‖)) -
          ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun _ ↦ Real.log (max 1 ‖ρ‖))) := by
      ext z; simp [mul_sub]
    rw [hfun, Real.circleAverage_sub (hint_log.continuousOn_smul hK_cont)
      ((circleIntegrable_const _ _ _).continuousOn_smul hK_cont),
      circleAverage_re_herglotzRieszKernel_const (Real.log (max 1 ‖ρ‖)) hw]
  rw [hsplit]
  have hgt_one : ∀ {a : ℂ}, 1 < ‖a‖ →
      Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) •
        (fun z ↦ Real.log ‖z - a‖)) 0 1 = Real.log ‖w - a‖ := fun {a} ha ↦ by
    have hharm : InnerProductSpace.HarmonicOnNhd (fun z ↦ Real.log ‖z - a‖)
        (Metric.closedBall 0 1) := fun z hz ↦ by
      refine (AnalyticAt.sub analyticAt_id analyticAt_const).harmonicAt_log_norm ?_
      change z - a ≠ 0
      rw [sub_ne_zero]
      rintro rfl
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      linarith
    exact hharm.circleAverage_re_herglotzRieszKernel_smul hw
  have hmain : Real.circleAverage
      ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ‖)) 0 1 =
      Real.log (max 1 ‖ρ‖) + Real.log ‖1 - reflInv ρ * w‖ := by
    rcases lt_trichotomy ‖ρ‖ 1 with hlt | heq | hgt
    · have hr_pos : 0 < ‖ρ‖ := norm_pos_iff.mpr hρ
      have hstar_ne : star ρ ≠ 0 := star_ne_zero.mpr hρ
      let ρ' : ℂ := (star ρ)⁻¹
      have hρ'_gt : 1 < ‖ρ'‖ := by
        dsimp only [ρ']; rw [norm_inv, norm_star]; exact (one_lt_inv₀ hr_pos).mpr hlt
      have hcircle_eq : Set.EqOn
          ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ‖))
          ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun _ ↦ Real.log ‖ρ‖) +
            (Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ'‖))
          (Metric.sphere (0 : ℂ) |1|) := fun z hz ↦ by
        have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
        have hzz : z * star z = 1 := by
          have := Complex.mul_conj z
          rw [Complex.normSq_eq_norm_sq, hz1, one_pow, Complex.ofReal_one] at this
          simpa [Complex.star_def] using this
        have hfac : star (z - ρ) = -(star ρ) * star z * (z - ρ') := by
          dsimp only [ρ']
          calc star (z - ρ) = star z - star ρ := by simp
            _ = -(star ρ) * (star z * z - star z * (star ρ)⁻¹) := by
              rw [mul_comm (star z) z, hzz]; field_simp [hstar_ne]; ring
            _ = -(star ρ) * star z * (z - (star ρ)⁻¹) := by ring
        have hnorm_eq : ‖z - ρ‖ = ‖ρ‖ * ‖z - ρ'‖ := by
          rw [← Complex.norm_conj (z - ρ), ← Complex.star_def, hfac, norm_mul, norm_mul,
            norm_neg, norm_star, norm_star, hz1, mul_one]
        have hzp'_pos : 0 < ‖z - ρ'‖ := by
          rw [norm_pos_iff, sub_ne_zero]; rintro rfl; linarith
        change (herglotzRieszKernel 0 w z).re * Real.log ‖z - ρ‖ =
          (herglotzRieszKernel 0 w z).re * Real.log ‖ρ‖ +
            (herglotzRieszKernel 0 w z).re * Real.log ‖z - ρ'‖
        rw [hnorm_eq, Real.log_mul hr_pos.ne' hzp'_pos.ne', mul_add]
      have hint_ρ' : CircleIntegrable
          ((Complex.re ∘ herglotzRieszKernel 0 w) • (fun z ↦ Real.log ‖z - ρ'‖)) 0 1 := by
        have hlog' : CircleIntegrable (fun z ↦ Real.log ‖z - ρ'‖) 0 1 :=
          (analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm
        exact hlog'.continuousOn_smul hK_cont
      rw [Real.circleAverage_congr_sphere hcircle_eq,
        Real.circleAverage_add ((circleIntegrable_const _ _ _).continuousOn_smul hK_cont) hint_ρ',
        circleAverage_re_herglotzRieszKernel_const (Real.log ‖ρ‖) hw, hgt_one hρ'_gt]
      have hprod : ‖ρ‖ * ‖w - ρ'‖ = ‖1 - star ρ * w‖ := by
        calc ‖ρ‖ * ‖w - ρ'‖ = ‖-(star ρ)‖ * ‖w - (star ρ)⁻¹‖ := by simp [ρ']
          _ = ‖-(star ρ) * (w - (star ρ)⁻¹)‖ := (norm_mul _ _).symm
          _ = ‖1 - star ρ * w‖ := by congr 1; field_simp [hstar_ne]; ring
      have hwρ'_pos : 0 < ‖w - ρ'‖ := by rw [norm_pos_iff, sub_ne_zero]; rintro rfl; linarith
      rw [max_eq_left hlt.le, Real.log_one, zero_add, show reflInv ρ = star ρ from
        ite_eq_right (not_le_of_gt hlt), ← Real.log_mul hr_pos.ne' hwρ'_pos.ne', hprod]
    · have hρ_sph : ρ ∈ Metric.sphere (0 : ℂ) 1 := by
        simpa [mem_sphere_zero_iff_norm] using heq
      rw [circleAverage_re_herglotzRieszKernel_mul_log₀ hρ_sph hw]
      have hprod : ‖w - ρ‖ = ‖1 - ρ⁻¹ * w‖ := by
        calc ‖w - ρ‖ = ‖(-ρ) * (1 - ρ⁻¹ * w)‖ := by congr 1; field_simp [hρ]; ring
          _ = ‖ρ‖ * ‖1 - ρ⁻¹ * w‖ := by rw [norm_mul, norm_neg]
          _ = ‖1 - ρ⁻¹ * w‖ := by rw [heq, one_mul]
      rw [max_eq_left heq.le, Real.log_one, zero_add,
        show reflInv ρ = ρ⁻¹ from ite_eq_left heq.ge, hprod]
    · rw [hgt_one hgt]
      have hwρ_eq : ‖w - ρ‖ = ‖ρ‖ * ‖1 - ρ⁻¹ * w‖ := by
        calc ‖w - ρ‖ = ‖(-ρ) * (1 - ρ⁻¹ * w)‖ := by congr 1; field_simp [hρ]; ring
          _ = ‖ρ‖ * ‖1 - ρ⁻¹ * w‖ := by rw [norm_mul, norm_neg]
      have h1_pos : 0 < ‖1 - ρ⁻¹ * w‖ := by
        rw [norm_pos_iff, sub_ne_zero]; intro heq1
        have hlt1 : ‖ρ⁻¹ * w‖ < 1 := by
          rw [norm_mul, norm_inv]
          have hmul : ‖ρ‖⁻¹ * ‖w‖ < 1 * 1 :=
            mul_lt_mul' (inv_le_one_of_one_le₀ hgt.le) hw_lt (norm_nonneg w) zero_lt_one
          exact hmul.trans_eq (one_mul 1)
        rw [← heq1, norm_one] at hlt1; exact lt_irrefl 1 hlt1
      rw [max_eq_right hgt.le, show reflInv ρ = ρ⁻¹ from ite_eq_left hgt.le, hwρ_eq,
        Real.log_mul (norm_pos_iff.mpr hρ).ne' h1_pos.ne']
  linarith

private lemma circleIntegrable_multiset_sum (m : Multiset ℂ) (f : ℂ → ℂ → ℝ)
    (hf : ∀ ρ ∈ m, CircleIntegrable (f ρ) 0 1) :
    CircleIntegrable (fun z ↦ (m.map fun ρ ↦ f ρ z).sum) 0 1 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self _ _)).add
      (ih fun ρ hρ ↦ hf ρ (Multiset.mem_cons_of_mem hρ))

private lemma circleAverage_multiset_sum (m : Multiset ℂ) (f : ℂ → ℂ → ℝ)
    (hf : ∀ ρ ∈ m, CircleIntegrable (f ρ) 0 1) :
    Real.circleAverage (fun z ↦ (m.map fun ρ ↦ f ρ z).sum) 0 1 =
      (m.map fun ρ ↦ Real.circleAverage (f ρ) 0 1).sum := by
  induction m using Multiset.induction_on with
  | empty => simp [Real.circleAverage_const]
  | cons a s ih =>
    have ha : CircleIntegrable (f a) 0 1 := hf a (Multiset.mem_cons_self _ _)
    have hs : ∀ ρ ∈ s, CircleIntegrable (f ρ) 0 1 :=
      fun ρ hρ ↦ hf ρ (Multiset.mem_cons_of_mem hρ)
    have hsum_int : CircleIntegrable (fun z ↦ (s.map fun ρ ↦ f ρ z).sum) 0 1 :=
      circleIntegrable_multiset_sum s f hs
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [Real.circleAverage_fun_add ha hsum_int, ih hs]

private lemma sum_log_norm_one_sub_reflInv_eq_circleAverage {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    (P.roots.map fun ρ ↦ Real.log ‖1 - reflInv ρ * w‖).sum =
      Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) •
        (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure)) 0 1 := by
  have hP : P ≠ 0 := fun h ↦ h0 (by simp [h])
  have hK_cont := continuousOn_re_herglotzRieszKernel hw
  let f : ℂ → ℂ → ℝ := fun ρ z ↦
    (herglotzRieszKernel 0 w z).re * (Real.log ‖z - ρ‖ - Real.log (max 1 ‖ρ‖))
  have hterm_int : ∀ ρ ∈ P.roots, CircleIntegrable (f ρ) 0 1 := fun ρ _ ↦
    (((analyticOnNhd_id.sub analyticOnNhd_const).meromorphicOn.circleIntegrable_log_norm).sub
      (circleIntegrable_const _ _ _)).continuousOn_smul hK_cont
  have hsum_terms : (P.roots.map fun ρ ↦ Real.log ‖1 - reflInv ρ * w‖).sum =
      Real.circleAverage (fun z ↦ (P.roots.map fun ρ ↦ f ρ z).sum) 0 1 := by
    rw [circleAverage_multiset_sum P.roots f hterm_int]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun ρ hρ ↦ ?_)
    exact (circleAverage_re_herglotzRieszKernel_mul_log_sub_posLog
      (root_ne_zero_of_coeff_zero_ne_zero h0 hρ) hw).symm
  rw [hsum_terms]
  refine Real.circleAverage_congr_codiscreteWithin ?_ one_ne_zero
  have hcod : {z : ℂ | P.eval z ≠ 0} ∈ codiscreteWithin (Metric.sphere (0 : ℂ) |1|) := by
    rw [codiscreteWithin_iff_locallyFiniteComplementWithin]
    intro z _
    refine ⟨Set.univ, univ_mem, P.roots.finite_toSet.subset fun x hx ↦ ?_⟩
    simp only [Set.univ_inter, Set.mem_sdiff, Set.mem_ofPred_eq, not_not] at hx
    exact (Polynomial.mem_roots hP).mpr hx.2
  filter_upwards [hcod] with z hz
  have hfac : P = Polynomial.C P.leadingCoeff * (P.roots.map fun ρ ↦ Polynomial.X -
      Polynomial.C ρ).prod := (IsAlgClosed.splits P).eq_prod_roots
  have hev_prod : P.eval z = P.leadingCoeff * (P.roots.map fun ρ ↦ z - ρ).prod := by
    conv_lhs => rw [hfac]; simp [Polynomial.eval_multiset_prod]
  have hfac_ne : ∀ ρ ∈ P.roots, z - ρ ≠ 0 := fun ρ hρ hzr ↦
    hz ((sub_eq_zero.mp hzr) ▸ (Polynomial.mem_roots hP).mp hρ)
  have hlog_eval : Real.log ‖P.eval z‖ =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun ρ ↦ Real.log ‖z - ρ‖).sum := by
    rw [hev_prod, norm_mul, norm_multiset_prod, Multiset.map_map,
      Real.log_mul (norm_ne_zero_iff.mpr (Polynomial.leadingCoeff_ne_zero.mpr hP))
        (Multiset.prod_ne_zero fun h0' ↦ by
          obtain ⟨ρ, hρ, hnorm0⟩ := Multiset.mem_map.mp h0'
          exact hfac_ne ρ hρ (norm_eq_zero.mp hnorm0))]
    congr 1
    rw [Real.log_multiset_prod fun x hx ↦ by
      obtain ⟨ρ, hρ, rfl⟩ := Multiset.mem_map.mp hx
      exact norm_ne_zero_iff.mpr (hfac_ne ρ hρ), Multiset.map_map]
    rfl
  have hlog_mm : P.logMahlerMeasure =
      Real.log ‖P.leadingCoeff‖ + (P.roots.map fun ρ ↦ Real.log (max 1 ‖ρ‖)).sum := by
    rw [P.logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
    congr 1; congr 1
    exact Multiset.map_congr rfl fun ρ _ ↦ Real.posLog_eq_log_max_one (norm_nonneg ρ)
  have hdiff_eq : Real.log ‖P.eval z‖ - P.logMahlerMeasure =
      (P.roots.map fun ρ ↦ Real.log ‖z - ρ‖ - Real.log (max 1 ‖ρ‖)).sum := by
    rw [hlog_eval, hlog_mm, multiset_map_sub]; ring
  change (P.roots.map fun ρ ↦ f ρ z).sum =
    (herglotzRieszKernel 0 w z).re * (Real.log ‖P.eval z‖ - P.logMahlerMeasure)
  rw [hdiff_eq]
  clear hsum_terms hlog_eval hlog_mm hdiff_eq hfac hev_prod hfac_ne hcod hterm_int hK_cont
  induction P.roots using Multiset.induction_on with
  | empty => simp
  | cons a m ih => simp [f, mul_add, ih]

private lemma abs_sum_log_norm_one_sub_reflInv_div_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) (3 / 4)) :
    |(P.roots.map fun ρ ↦ Real.log ‖1 - reflInv ρ * w‖).sum / P.natDegree| ≤
      14 * Real.log P.erdosTuranRatio / P.natDegree := by
  have hw1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.ball_subset_ball (by norm_num) hw
  have hw_lt : ‖w‖ < 3 / 4 := by simpa using hw
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hK_le : ∀ z ∈ Metric.sphere (0 : ℂ) |1|, |(herglotzRieszKernel 0 w z).re| ≤ 7 :=
    fun z hz ↦ by
    have hz1 : z ∈ Metric.sphere (0 : ℂ) 1 := by simpa using hz
    have hhi := by simpa only [sub_zero] using re_herglotzRieszKernel_le hz1 hw1
    have hlo := by simpa only [sub_zero] using le_re_herglotzRieszKernel hz1 hw1
    have hlo_nonneg : 0 ≤ ((z + w) / (z - w)).re :=
      le_trans (div_nonneg (by linarith) (by linarith [norm_nonneg w])) hlo
    have hhi_le : (1 + ‖w‖) / (1 - ‖w‖) ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hker : herglotzRieszKernel 0 w z = (z + w) / (z - w) := by
      simp [herglotzRieszKernel_def]
    rw [hker, abs_of_nonneg hlo_nonneg]
    exact hhi.trans hhi_le
  have hint_log : CircleIntegrable (fun z ↦ Real.log ‖P.eval z‖) 0 1 :=
    P.intervalIntegrable_mahlerMeasure
  have hint_diff : CircleIntegrable (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure) 0 1 :=
    hint_log.sub (circleIntegrable_const _ _ _)
  have hint_ker : CircleIntegrable ((Complex.re ∘ herglotzRieszKernel 0 w) •
      (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure)) 0 1 :=
    hint_diff.continuousOn_smul (continuousOn_re_herglotzRieszKernel hw1)
  rw [sum_log_norm_one_sub_reflInv_eq_circleAverage h0 hw1, abs_div,
    abs_of_pos hd_pos, div_le_div_iff_of_pos_right hd_pos]
  calc |Real.circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) •
          (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure)) 0 1|
      ≤ Real.circleAverage |((Complex.re ∘ herglotzRieszKernel 0 w) •
          (fun z ↦ Real.log ‖P.eval z‖ - P.logMahlerMeasure))| 0 1 :=
        Real.abs_circleAverage_le_circleAverage_abs
    _ ≤ Real.circleAverage (fun z ↦ 7 * |Real.log ‖P.eval z‖ - P.logMahlerMeasure|) 0 1 := by
        refine Real.circleAverage_mono hint_ker.abs (hint_diff.abs.const_mul 7) fun z hz ↦ ?_
        change |(herglotzRieszKernel 0 w z).re * (Real.log ‖P.eval z‖ - P.logMahlerMeasure)| ≤
          7 * |Real.log ‖P.eval z‖ - P.logMahlerMeasure|
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hK_le z hz) (abs_nonneg _)
    _ = 7 * Real.circleAverage (fun z ↦ |Real.log ‖P.eval z‖ - P.logMahlerMeasure|) 0 1 := by
        simpa [smul_eq_mul] using Real.circleAverage_fun_smul (a := (7 : ℝ))
          (f := fun z ↦ |Real.log ‖P.eval z‖ - P.logMahlerMeasure|) (c := 0) (R := 1)
    _ ≤ 7 * (2 * Real.log P.erdosTuranRatio) :=
        mul_le_mul_of_nonneg_left (circleAverage_abs_log_norm_sub_logMahlerMeasure_le h0)
          (by norm_num)
    _ = 14 * Real.log P.erdosTuranRatio := by ring

/-! ### Step 3: Borel--Carathéodory and Cauchy Moment Bounds -/

private noncomputable def logReflSum (P : ℂ[X]) (w : ℂ) : ℂ :=
  (P.roots.map fun ρ ↦ Complex.log (1 - reflInv ρ * w)).sum / (P.natDegree : ℂ)

private lemma one_sub_mul_mem_slitPlane {a w : ℂ} (ha : ‖a‖ ≤ 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - a * w ∈ Complex.slitPlane := by
  have hw_lt : ‖w‖ < 1 := by simpa using hw
  have hnorm_lt : ‖a * w‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg w)).trans_lt (by simpa using hw_lt)
  exact Complex.mem_slitPlane_iff.mpr (Or.inl <| by
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    exact (Complex.re_le_norm (a * w)).trans_lt hnorm_lt)

private lemma differentiableOn_multiset_sum (m : Multiset ℂ) (f : ℂ → ℂ → ℂ) (s : Set ℂ)
    (hf : ∀ ρ ∈ m, DifferentiableOn ℂ (f ρ) s) :
    DifferentiableOn ℂ (fun w ↦ (m.map fun ρ ↦ f ρ w).sum) s := by
  induction m using Multiset.induction_on with
  | empty => simp [differentiableOn_const]
  | cons a m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self _ _)).add
      (ih fun ρ hρ ↦ hf ρ (Multiset.mem_cons_of_mem hρ))

private lemma differentiableOn_logReflSum (P : ℂ[X]) :
    DifferentiableOn ℂ (logReflSum P) (Metric.ball (0 : ℂ) 1) := by
  refine DifferentiableOn.div_const (differentiableOn_multiset_sum P.roots _ _ fun ρ _ ↦ ?_) _
  refine DifferentiableOn.clog ?_ fun w hw ↦
    one_sub_mul_mem_slitPlane (norm_reflInv_le_one ρ) hw
  exact differentiableOn_const _ |>.sub ((differentiableOn_const _).mul differentiableOn_id)

private lemma contDiffAt_multiset_sum (n : ℕ) (m : Multiset ℂ) (f : ℂ → ℂ → ℂ) (x : ℂ)
    (hf : ∀ ρ ∈ m, ContDiffAt ℂ n (f ρ) x) :
    ContDiffAt ℂ n (fun w ↦ (m.map fun ρ ↦ f ρ w).sum) x := by
  induction m using Multiset.induction_on with
  | empty => simp [contDiffAt_const]
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (hf a (Multiset.mem_cons_self _ _)).add
      (ih fun ρ hρ ↦ hf ρ (Multiset.mem_cons_of_mem hρ))

private lemma iteratedDeriv_multiset_sum (n : ℕ) (m : Multiset ℂ) (f : ℂ → ℂ → ℂ) (x : ℂ)
    (hf : ∀ ρ ∈ m, ContDiffAt ℂ n (f ρ) x) :
    iteratedDeriv n (fun w ↦ (m.map fun ρ ↦ f ρ w).sum) x =
      (m.map fun ρ ↦ iteratedDeriv n (f ρ) x).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have hs : ∀ ρ ∈ s, ContDiffAt ℂ n (f ρ) x := fun ρ hρ ↦ hf ρ (Multiset.mem_cons_of_mem hρ)
    have hsum_cd : ContDiffAt ℂ n (fun w ↦ (s.map fun ρ ↦ f ρ w).sum) x :=
      contDiffAt_multiset_sum n s f x hs
    simp only [Multiset.map_cons, Multiset.sum_cons]
    rw [iteratedDeriv_fun_add (hf a (Multiset.mem_cons_self _ _)) hsum_cd, ih hs]

private lemma iteratedDeriv_one_sub_mul_zpow_zero {a : ℂ} (ha : ‖a‖ ≤ 1) :
    ∀ (m r : ℕ), 1 ≤ r →
      iteratedDeriv m (fun w ↦ (1 - a * w) ^ (-(r : ℤ))) 0 =
        (∏ j ∈ Finset.range m, ((r + j : ℕ) : ℂ)) * a ^ m := by
  intro m
  induction m with
  | zero => intro r _; simp
  | succ m ih =>
    intro r hr
    have hev : deriv (fun z ↦ (1 - a * z) ^ (-(r : ℤ))) =ᶠ[𝓝 (0 : ℂ)]
        fun z ↦ (r : ℂ) * a * (1 - a * z) ^ (-((r + 1 : ℕ) : ℤ)) :=
      Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun w hw ↦ by
        have hne := Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane ha hw)
        have h1 : HasDerivAt (fun z ↦ 1 - a * z) (-a) w := by
          simpa using ((hasDerivAt_id w).const_mul a).const_sub (1 : ℂ)
        have h2 := ((hasDerivAt_zpow (-(r : ℤ)) (1 - a * w) (Or.inl hne)).comp w h1).deriv
        rw [show (fun z ↦ (1 - a * z) ^ (-(r : ℤ))) =
          (fun x : ℂ ↦ x ^ (-(r : ℤ))) ∘ fun z ↦ 1 - a * z from rfl, h2]
        rw [show -(r : ℤ) - 1 = -((r + 1 : ℕ) : ℤ) by push_cast; ring,
          Int.cast_neg, Int.cast_natCast]
        ring
    rw [iteratedDeriv_succ', (hev.iteratedDeriv m).eq_of_nhds, iteratedDeriv_const_mul_field,
      ih (r + 1) (by omega)]
    have hprod : ((r : ℂ) * (∏ j ∈ Finset.range m, ((r + 1 + j : ℕ) : ℂ))) =
        ∏ j ∈ Finset.range (m + 1), ((r + j : ℕ) : ℂ) := by
      rw [Finset.prod_range_succ', add_zero, mul_comm]
      congr 1; congr 1; ext j; rw [add_assoc, add_comm 1 j]
    rw [pow_succ', ← hprod]
    ring

private lemma prod_range_one_add_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.range m, ((1 + j : ℕ) : ℂ) = (m.factorial : ℂ) := by
  induction m with
  | zero => simp
  | succ k ihk => rw [Finset.prod_range_succ, ihk, Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_log_one_sub_mul_zero {a : ℂ} (ha : ‖a‖ ≤ 1) (m : ℕ) :
    iteratedDeriv (m + 1) (fun w ↦ Complex.log (1 - a * w)) 0 =
      -((m.factorial : ℂ) * a ^ (m + 1)) := by
  have hev : deriv (fun z ↦ Complex.log (1 - a * z)) =ᶠ[𝓝 (0 : ℂ)]
      fun z ↦ (-a) * (1 - a * z) ^ (-1 : ℤ) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 one_pos) fun w hw ↦ by
      have h1 : HasDerivAt (fun z ↦ 1 - a * z) (-a) w := by
        simpa using ((hasDerivAt_id w).const_mul a).const_sub (1 : ℂ)
      change deriv (fun z ↦ Complex.log (1 - a * z)) w = _
      rw [(h1.clog (one_sub_mul_mem_slitPlane ha hw)).deriv, div_eq_mul_inv, ← zpow_neg_one]
  rw [iteratedDeriv_succ', (hev.iteratedDeriv m).eq_of_nhds, iteratedDeriv_const_mul_field]
  have hpow := iteratedDeriv_one_sub_mul_zpow_zero ha m 1 le_rfl
  simp only [Nat.cast_one] at hpow
  rw [hpow, prod_range_one_add_eq_factorial m, pow_succ']
  ring

private lemma iteratedDeriv_logReflSum_zero (P : ℂ[X]) (m : ℕ) :
    iteratedDeriv (m + 1) (logReflSum P) 0 =
      -((m.factorial : ℂ) *
        ((P.roots.map fun ρ ↦ (reflInv ρ) ^ (m + 1)).sum / (P.natDegree : ℂ))) := by
  change iteratedDeriv (m + 1)
    (fun w ↦ (P.roots.map fun ρ ↦ Complex.log (1 - reflInv ρ * w)).sum / (P.natDegree : ℂ)) 0 = _
  rw [iteratedDeriv_div_const, iteratedDeriv_multiset_sum]
  · have hcongr : (P.roots.map fun ρ ↦
        iteratedDeriv (m + 1) (fun w ↦ Complex.log (1 - reflInv ρ * w)) 0) =
        P.roots.map fun ρ ↦ -((m.factorial : ℂ) * (reflInv ρ) ^ (m + 1)) :=
      Multiset.map_congr rfl fun ρ _ ↦ iteratedDeriv_log_one_sub_mul_zero (norm_reflInv_le_one ρ) m
    have hsum : (P.roots.map fun ρ ↦ -((m.factorial : ℂ) * (reflInv ρ) ^ (m + 1))).sum =
        -((m.factorial : ℂ) * (P.roots.map fun ρ ↦ (reflInv ρ) ^ (m + 1)).sum) := by
      induction P.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ihs => simp only [Multiset.map_cons, Multiset.sum_cons, ihs]; ring
    rw [hcongr, hsum]; ring
  · intro ρ _
    have hdiff : DifferentiableOn ℂ (fun w ↦ Complex.log (1 - reflInv ρ * w))
        (Metric.ball (0 : ℂ) 1) :=
      DifferentiableOn.clog
        (differentiableOn_const _ |>.sub ((differentiableOn_const _).mul differentiableOn_id))
        fun w hw ↦ one_sub_mul_mem_slitPlane (norm_reflInv_le_one ρ) hw
    exact ((hdiff.contDiffOn Metric.isOpen_ball).contDiffAt
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))).of_le le_top

private lemma norm_roots_reflInv_pow_sum_div_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {k : ℕ} (hk : 1 ≤ k) :
    ‖(P.roots.map fun ρ ↦ (reflInv ρ) ^ k).sum / (P.natDegree : ℂ)‖ ≤
      (k : ℝ) * 2 ^ k * 56 * Real.log P.erdosTuranRatio / P.natDegree := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log P.erdosTuranRatio :=
    lt_of_lt_of_le (Real.log_pos one_lt_two)
      (Real.log_le_log zero_lt_two (Polynomial.two_le_erdosTuranRatio h0 hdeg))
  let M : ℝ := 14 * Real.log P.erdosTuranRatio / P.natDegree
  have hM_pos : 0 < M := by positivity
  have hdiff1 := differentiableOn_logReflSum P
  have hdiff34 := hdiff1.mono (Metric.ball_subset_ball (by norm_num : (3 / 4 : ℝ) ≤ 1))
  have hmaps : Set.MapsTo (logReflSum P) (Metric.ball (0 : ℂ) (3 / 4)) {z : ℂ | z.re ≤ M} := by
    intro w hw
    simp only [Set.mem_ofPred_eq]
    have hre : (logReflSum P w).re =
        (P.roots.map fun ρ ↦ Real.log ‖1 - reflInv ρ * w‖).sum / P.natDegree := by
      dsimp only [logReflSum]
      rw [div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, re_multiset_sum,
        Multiset.map_map, div_eq_mul_inv]
      congr 1; congr 1
      exact Multiset.map_congr rfl fun ρ _ ↦ Complex.log_re _
    rw [hre]
    exact (le_abs_self _).trans (abs_sum_log_norm_one_sub_reflInv_div_le h0 hdeg hw)
  have hf0 : logReflSum P 0 = 0 := by
    dsimp only [logReflSum]
    have heq : (P.roots.map fun ρ ↦ Complex.log (1 - reflInv ρ * 0)) =
        P.roots.map fun _ ↦ (0 : ℂ) := Multiset.map_congr rfl fun _ _ ↦ by simp
    rw [heq, Multiset.map_const', Multiset.sum_replicate, smul_zero, zero_div]
  have hbc : ∀ z ∈ Metric.sphere (0 : ℂ) (1 / 2),
      ‖logReflSum P z‖ ≤ 56 * Real.log P.erdosTuranRatio / P.natDegree := fun z hz ↦ by
    have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hbound := Complex.borelCaratheodory_zero hM_pos hdiff34 hmaps (by norm_num)
      (by rw [Metric.mem_ball, dist_zero_right, hz_norm]; norm_num) hf0
    rw [hz_norm] at hbound
    exact hbound.trans_eq (by dsimp only [M]; ring)
  have hdiff_cl : DiffContOnCl ℂ (logReflSum P) (Metric.ball (0 : ℂ) (1 / 2)) :=
    (hdiff1.mono (by
      rw [closure_ball (0 : ℂ) (by norm_num)]
      exact Metric.closedBall_subset_ball (by norm_num))).diffContOnCl
  have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
    (m + 1) (by norm_num : (0 : ℝ) < 1 / 2) hdiff_cl hbc
  rw [iteratedDeriv_logReflSum_zero, norm_neg, norm_mul, Complex.norm_natCast] at hcauchy
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [← le_div_iff₀' hfac_pos] at hcauchy
  refine hcauchy.trans_eq ?_
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, one_div, inv_pow,
    div_inv_eq_mul]
  field_simp [hfac_pos.ne']

/-! ### Step 4: Angular Moment Vanishing and Equidistribution on $S^1$ -/

private lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b by ring,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    calc ‖a ^ k * (a - b) + (a ^ k - b ^ k) * b‖
        ≤ ‖a ^ k * (a - b)‖ + ‖(a ^ k - b ^ k) * b‖ := norm_add_le _ _
      _ = ‖a‖ ^ k * ‖a - b‖ + ‖a ^ k - b ^ k‖ * ‖b‖ := by rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 * ‖a - b‖ + ((k : ℝ) * ‖a - b‖) * 1 := by
          gcongr; exact pow_le_one₀ (norm_nonneg a) ha
      _ = (k : ℝ) * ‖a - b‖ + ‖a - b‖ := by ring

private lemma norm_multiset_sum_annulus_split (m : Multiset ℂ) (g : ℂ → ℂ) (A : Set ℂ)
    [DecidablePred (fun ρ : ℂ ↦ ρ ∉ A)]
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (h1 : ∀ ρ ∈ m, ρ ∈ A → ‖g ρ‖ ≤ c₁) (h2 : ∀ ρ ∈ m, ‖g ρ‖ ≤ c₂) :
    ‖(m.map g).sum‖ ≤ (m.card : ℝ) * c₁ + (m.countP (fun ρ ↦ ρ ∉ A) : ℝ) * c₂ := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ih' := ih (fun ρ hρ ↦ h1 ρ (Multiset.mem_cons_of_mem hρ))
      (fun ρ hρ ↦ h2 ρ (Multiset.mem_cons_of_mem hρ))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Multiset.countP_cons,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine (norm_add_le _ _).trans ?_
    by_cases ha : a ∈ A
    · simp only [ha, not_true_eq_false, ↓reduceIte, Nat.cast_zero, zero_mul]
      linarith [h1 a (Multiset.mem_cons_self _ _) ha]
    · simp only [ha, not_false_eq_true, ↓reduceIte, Nat.cast_one, one_mul]
      linarith [h2 a (Multiset.mem_cons_self _ _)]

private lemma multiset_countP_compl_add (s : Multiset ℂ) (A : Set ℂ)
    [DecidablePred (· ∈ A)] [DecidablePred (fun ρ : ℂ ↦ ρ ∉ A)] :
    s.countP (· ∈ A) + s.countP (fun ρ ↦ ρ ∉ A) = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.countP_cons, Multiset.card_cons]
    by_cases ha : a ∈ A <;> simp [ha] <;> omega

private lemma multiset_map_star_sum (m : Multiset ℂ) :
    (m.map star).sum = star m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, star_add]

/-- Quantitative bound on the nonzero Fourier moments of the unit-projected roots of a complex
polynomial in terms of `Polynomial.erdosTuranRatio` and a radial annulus parameter `δ ∈ (0, 1]`. -/
theorem norm_roots_unit_zpow_sum_div_le {P : ℂ[X]} (h0 : P.coeff 0 ≠ 0)
    (hdeg : 1 ≤ P.natDegree) {m : ℤ} (hm : m ≠ 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ‖(P.roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m).sum / (P.natDegree : ℂ)‖ ≤
      (m.natAbs : ℝ) * 2 ^ m.natAbs * 56 * Real.log P.erdosTuranRatio / P.natDegree +
        (m.natAbs : ℝ) * δ + 6 * Real.log P.erdosTuranRatio / (δ * P.natDegree) := by
  classical
  have hd_pos : (0 : ℝ) < P.natDegree := Nat.cast_pos.mpr (by omega)
  let k : ℕ := m.natAbs
  have hk : 1 ≤ k := Int.natAbs_pos.mpr hm
  have hstar_norm : ∀ ρ ∈ P.roots, ‖star (ρ / (‖ρ‖ : ℂ))‖ = 1 := fun ρ hρ ↦ by
    have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr (root_ne_zero_of_coeff_zero_ne_zero h0 hρ)
    rw [norm_star, norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']
  have hdiff_star :
      ‖(P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ)‖ ≤
        (k : ℝ) * 2 ^ k * 56 * Real.log P.erdosTuranRatio / P.natDegree +
          (k : ℝ) * δ + 6 * Real.log P.erdosTuranRatio / (δ * P.natDegree) := by
    let g : ℂ → ℂ := fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k - (reflInv ρ) ^ k
    have hg1 : ∀ ρ ∈ P.roots, ρ ∈ Complex.circleAnnulus 1 δ → ‖g ρ‖ ≤ (k : ℝ) * δ :=
      fun ρ hρ hmem ↦ by
      refine (norm_pow_sub_pow_le (hstar_norm ρ hρ).le (norm_reflInv_le_one ρ) k).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
      rw [norm_sub_rev]
      exact norm_reflInv_sub_star_unit_le (root_ne_zero_of_coeff_zero_ne_zero h0 hρ) hδ0 hmem
    have hg2 : ∀ ρ ∈ P.roots, ‖g ρ‖ ≤ 2 := fun ρ hρ ↦ by
      calc ‖(star (ρ / (‖ρ‖ : ℂ))) ^ k - (reflInv ρ) ^ k‖
          ≤ ‖(star (ρ / (‖ρ‖ : ℂ))) ^ k‖ + ‖(reflInv ρ) ^ k‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            rw [norm_pow, norm_pow]
            exact add_le_add (pow_le_one₀ (norm_nonneg _) (hstar_norm ρ hρ).le)
              (pow_le_one₀ (norm_nonneg _) (norm_reflInv_le_one ρ))
        _ = 2 := by norm_num
    have hsplit := norm_multiset_sum_annulus_split P.roots g (Complex.circleAnnulus 1 δ)
      (mul_nonneg (Nat.cast_nonneg k) hδ0.le) hg1 hg2
    rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots] at hsplit
    have hcount : (P.roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) : ℝ) / P.natDegree =
        1 - P.zeroCountingMeasure.real (Complex.circleAnnulus 1 δ) := by
      have hsum := multiset_countP_compl_add P.roots (Complex.circleAnnulus 1 δ)
      rw [← (IsAlgClosed.splits P).natDegree_eq_card_roots] at hsum
      rw [P.zeroCountingMeasure_real_apply (Complex.circleAnnulus 1 δ), one_sub_div hd_pos.ne',
        ← show P.natDegree - P.roots.countP (· ∈ Complex.circleAnnulus 1 δ) =
          P.roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) by omega,
        Nat.cast_sub (by omega)]
    have hdiv_diff :
        ‖(P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ) -
            (P.roots.map fun ρ ↦ (reflInv ρ) ^ k).sum / (P.natDegree : ℂ)‖ ≤
          (k : ℝ) * δ + 6 * Real.log P.erdosTuranRatio / (δ * P.natDegree) := by
      rw [← sub_div, ← multiset_map_sub_complex, norm_div, Complex.norm_natCast,
        div_le_iff₀ hd_pos]
      refine hsplit.trans ?_
      have hrj := P.one_sub_zeroCountingMeasure_circleAnnulus_le h0 hdeg hδ0 hδ1
      rw [← hcount, div_le_iff₀ hd_pos] at hrj
      calc (P.natDegree : ℝ) * ((k : ℝ) * δ) +
            (P.roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) : ℝ) * 2
          ≤ (P.natDegree : ℝ) * ((k : ℝ) * δ) +
              (3 * Real.log P.erdosTuranRatio / (δ * P.natDegree) * P.natDegree) * 2 := by gcongr
        _ = ((k : ℝ) * δ + 6 * Real.log P.erdosTuranRatio / (δ * P.natDegree)) * P.natDegree := by
            field_simp [hδ0.ne', hd_pos.ne']; ring
    have hrefl_le := norm_roots_reflInv_pow_sum_div_le h0 hdeg hk
    calc ‖(P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ)‖
        ≤ ‖(P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ) -
              (P.roots.map fun ρ ↦ (reflInv ρ) ^ k).sum / (P.natDegree : ℂ)‖ +
            ‖(P.roots.map fun ρ ↦ (reflInv ρ) ^ k).sum / (P.natDegree : ℂ)‖ :=
          norm_le_norm_sub_add _ _
      _ ≤ _ := add_le_add hdiv_diff hrefl_le
      _ = _ := by ring
  have hunit_eq :
      ‖(P.roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m).sum / (P.natDegree : ℂ)‖ =
        ‖(P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ)‖ := by
    have hconj_inv : ∀ ρ ∈ P.roots, (ρ / (‖ρ‖ : ℂ))⁻¹ = star (ρ / (‖ρ‖ : ℂ)) := fun ρ hρ ↦ by
      have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr (root_ne_zero_of_coeff_zero_ne_zero h0 hρ)
      have hu1 : ‖ρ / (‖ρ‖ : ℂ)‖ = 1 := by
        rw [norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']
      rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hu1, one_pow, inv_one, Complex.ofReal_one,
        mul_one, Complex.star_def]
    rcases le_or_gt 0 m with hm_nonneg | hm_neg
    · have hmk : m = (k : ℤ) := by dsimp [k]; omega
      have hstar_sum :
          (P.roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m).sum / (P.natDegree : ℂ) =
            star ((P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).sum / (P.natDegree : ℂ)) := by
        rw [star_div₀, star_natCast]
        congr 1
        have hcongr : (P.roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m) =
            (P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k).map star := by
          rw [Multiset.map_map]
          exact Multiset.map_congr rfl fun ρ _ ↦ by
            simp only [Function.comp_apply]
            rw [hmk, zpow_natCast, ← star_pow, star_star]
        rw [hcongr, multiset_map_star_sum]
      rw [hstar_sum, norm_star]
    · have hmk : m = -(k : ℤ) := by dsimp [k]; omega
      have hcongr : (P.roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m) =
          P.roots.map fun ρ ↦ (star (ρ / (‖ρ‖ : ℂ))) ^ k :=
        Multiset.map_congr rfl fun ρ hρ ↦ by
          rw [hmk, zpow_neg, zpow_natCast, ← inv_pow, hconj_inv ρ hρ]
      rw [hcongr]
  exact hunit_eq.symm ▸ hdiff_star

/-- Vanishing of all nonzero Fourier moments of the unit-projected root distribution when
$\log L(P_n) / \deg P_n \to 0$. -/
theorem tendsto_roots_unit_zpow_sum_div {P : ℕ → ℂ[X]}
    (h0 : ∀ᶠ n in atTop, (P n).coeff 0 ≠ 0)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hL : Tendsto (fun n ↦ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ)) atTop (𝓝 0))
    {m : ℤ} (hm : m ≠ 0) :
    Tendsto (fun n ↦ ((P n).roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ m).sum / ((P n).natDegree : ℂ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let k : ℕ := m.natAbs
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (Int.natAbs_pos.mpr hm)
  let δ : ℝ := min 1 (ε / (3 * k))
  have hδ_pos : 0 < δ := lt_min one_pos (by positivity)
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hkδ : (k : ℝ) * δ ≤ ε / 3 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hk_pos.le).trans_eq (by field_simp [hk_pos.ne'])
  let C₁ : ℝ := (k : ℝ) * 2 ^ k * 56
  let C₂ : ℝ := 6 / δ
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hL_bound : ∀ᶠ n in atTop,
      Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ) <
        min (ε / (3 * C₁)) (ε / (3 * C₂)) :=
    hL.eventually (gt_mem_nhds (lt_min (by positivity) (by positivity)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h0.and ((hdeg.eventually_ge_atTop 1).and hL_bound))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn0, hndeg, hnL⟩ := hN n hn
  have hmain := norm_roots_unit_zpow_sum_div_le hn0 hndeg hm hδ_pos hδ_le_one
  have hterm1 : (k : ℝ) * 2 ^ k * 56 * Real.log (P n).erdosTuranRatio / (P n).natDegree < ε / 3 :=
    (mul_lt_mul_of_pos_left (hnL.trans_le (min_le_left _ _)) hC₁_pos).trans_eq'
      (by dsimp [C₁]; ring) |>.trans_eq (by field_simp [hC₁_pos.ne'])
  have hterm2 : 6 * Real.log (P n).erdosTuranRatio / (δ * (P n).natDegree) < ε / 3 :=
    (mul_lt_mul_of_pos_left (hnL.trans_le (min_le_right _ _)) hC₂_pos).trans_eq'
      (by dsimp [C₂]; ring) |>.trans_eq (by field_simp [hC₂_pos.ne'])
  rw [Complex.dist_eq, sub_zero]
  exact hmain.trans_lt (by linarith)

private lemma tendsto_roots_unit_zpow_zero_sum_div {P : ℕ → ℂ[X]}
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop) :
    Tendsto (fun n ↦ ((P n).roots.map fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ (0 : ℤ)).sum /
        ((P n).natDegree : ℂ)) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hdeg.eventually_ge_atTop 1] with n hndeg
  have hcard : (P n).roots.card = (P n).natDegree :=
    (IsAlgClosed.splits (P n)).natDegree_eq_card_roots.symm
  have heq : (P n).roots.map (fun ρ ↦ (ρ / (‖ρ‖ : ℂ)) ^ (0 : ℤ)) =
      Multiset.replicate (P n).roots.card (1 : ℂ) :=
    Multiset.eq_replicate.mpr ⟨by simp, fun x hx ↦ by
      obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx; simp⟩
  rw [heq, Multiset.sum_replicate, nsmul_eq_mul, mul_one, hcard,
    div_self (Nat.cast_ne_zero.mpr (by omega))]

private lemma integrable_haarAddCircle (φ : C(AddCircle (2 * Real.pi), ℂ)) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    Integrable (fun x : AddCircle (2 * Real.pi) ↦ φ x) AddCircle.haarAddCircle := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact Integrable.of_bound φ.continuous.aestronglyMeasurable ‖φ‖
    (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm φ x)

private lemma integral_haarAddCircle_fourier (m : ℤ) :
    let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
    ∫ x : AddCircle (2 * Real.pi), fourier m x ∂AddCircle.haarAddCircle =
      if m = 0 then (1 : ℂ) else 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have h0 := congrFun (fourierCoeff_fourier (T := 2 * Real.pi) m) 0
  rw [fourierCoeff] at h0
  simp only [neg_zero, fourier_zero, one_smul, Pi.single_apply] at h0
  simpa [eq_comm] using h0

/-- Equidistribution of the unit-circle projections `ρ / ‖ρ‖` against any continuous test function
`F : ℂ → ℂ`. -/
theorem tendsto_roots_unit_continuous_sum_div {P : ℕ → ℂ[X]}
    (h0 : ∀ᶠ n in atTop, (P n).coeff 0 ≠ 0)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hL : Tendsto (fun n ↦ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ)) atTop (𝓝 0))
    {F : ℂ → ℂ} (hF : Continuous F) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map fun ρ ↦ F (ρ / (‖ρ‖ : ℂ))).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let e : Circle ≃ₜ AddCircle (2 * Real.pi) := (AddCircle.homeomorphCircle Real.two_pi_pos.ne').symm
  let unitProj (ρ : ℂ) : Circle :=
    if h : ρ = 0 then 1 else ⟨ρ / (‖ρ‖ : ℂ), by
      have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr h
      exact mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']⟩
  have hunitProj_coe {ρ : ℂ} (hρ : ρ ≠ 0) : (unitProj ρ : ℂ) = ρ / (‖ρ‖ : ℂ) := by
    dsimp only [unitProj]
    simp [hρ]
  have he_toCircle (z : Circle) : AddCircle.toCircle (e z) = z := by
    rw [← AddCircle.homeomorphCircle_apply Real.two_pi_pos.ne' (e z)]
    exact (AddCircle.homeomorphCircle Real.two_pi_pos.ne').apply_symm_apply z
  have hfourier_unit (m : ℤ) {ρ : ℂ} (hρ : ρ ≠ 0) :
      fourier m (e (unitProj ρ)) = (ρ / (‖ρ‖ : ℂ)) ^ m := by
    rw [fourier_apply, AddCircle.toCircle_zsmul, he_toCircle, Circle.coe_zpow, hunitProj_coe hρ]
  let evalAvg (φ : C(AddCircle (2 * Real.pi), ℂ)) (n : ℕ) : ℂ :=
    ((P n).roots.map fun ρ ↦ φ (e (unitProj ρ))).sum / ((P n).natDegree : ℂ)
  let intCircle (φ : C(AddCircle (2 * Real.pi), ℂ)) : ℂ :=
    ∫ x : AddCircle (2 * Real.pi), φ x ∂AddCircle.haarAddCircle
  have hspan : ∀ φ ∈ Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))),
      Tendsto (evalAvg φ) atTop (𝓝 (intCircle φ)) := by
    intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨m, rfl⟩ := hψ
      dsimp only [evalAvg, intCircle]
      rw [integral_haarAddCircle_fourier m]
      by_cases hm : m = 0
      · subst hm; simp only [↓reduceIte]
        refine (tendsto_roots_unit_zpow_zero_sum_div hdeg).congr' ?_
        filter_upwards [h0] with n hn0
        congr 1; congr 1
        exact Multiset.map_congr rfl fun ρ hρ ↦
          (hfourier_unit 0 (root_ne_zero_of_coeff_zero_ne_zero hn0 hρ)).symm
      · simp only [hm, ↓reduceIte]
        refine (tendsto_roots_unit_zpow_sum_div h0 hdeg hL hm).congr' ?_
        filter_upwards [h0] with n hn0
        congr 1; congr 1
        exact Multiset.map_congr rfl fun ρ hρ ↦
          (hfourier_unit m (root_ne_zero_of_coeff_zero_ne_zero hn0 hρ)).symm
    | zero =>
      have hev : ∀ n : ℕ, evalAvg 0 n = 0 := fun n ↦ by
        dsimp only [evalAvg]
        simp only [ContinuousMap.zero_apply, Multiset.map_const', Multiset.sum_replicate,
          smul_zero, zero_div]
      rw [show intCircle 0 = 0 by simp [intCircle]]
      exact tendsto_const_nhds.congr fun n ↦ (hev n).symm
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      have hint_add : intCircle (f₁ + f₂) = intCircle f₁ + intCircle f₂ :=
        integral_add (integrable_haarAddCircle f₁) (integrable_haarAddCircle f₂)
      rw [hint_add]
      exact (ih₁.add ih₂).congr fun n ↦ by
        dsimp only [evalAvg]; simp only [ContinuousMap.add_apply, multiset_map_add_complex, add_div]
    | smul c f₁ _ ih₁ =>
      have hint_smul : intCircle (c • f₁) = c * intCircle f₁ :=
        integral_smul c (f₁ : AddCircle (2 * Real.pi) → ℂ)
      rw [hint_smul]
      exact (ih₁.const_mul c).congr fun n ↦ by
        dsimp only [evalAvg]
        simp only [ContinuousMap.smul_apply, smul_eq_mul, multiset_map_const_mul_complex,
          mul_div_assoc]
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨fun x ↦ F ((AddCircle.toCircle x : Circle) : ℂ),
      hF.comp (continuous_subtype_val.comp AddCircle.continuous_toCircle)⟩
  have hg_int : intCircle g = (1 / (2 * Real.pi : ℂ)) *
      ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))) := by
    dsimp only [intCircle]
    rw [AddCircle.integral_haarAddCircle,
      ← AddCircle.intervalIntegral_preimage (2 * Real.pi) (-Real.pi) g,
      show -Real.pi + 2 * Real.pi = Real.pi by ring, Complex.real_smul, Complex.ofReal_inv]
    push_cast; rw [one_div]; congr 1
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g, ContinuousMap.coe_mk]
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul, Circle.coe_exp,
      mul_comm Complex.I (θ : ℂ)]
  have hg_tendsto : Tendsto (evalAvg g) atTop (𝓝 (intCircle g)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hd : g ∈
        closure ((Submodule.span ℂ (Set.range (@fourier (2 * Real.pi))) :
          Submodule ℂ C(AddCircle (2 * Real.pi), ℂ)) : Set C(AddCircle (2 * Real.pi), ℂ)) := by
      rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
      trivial
    obtain ⟨φ, hφ_mem, hφ_dist⟩ := Metric.mem_closure_iff.mp hd (ε / 3) (by positivity)
    rw [dist_comm] at hφ_dist
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hdeg.eventually_ge_atTop 1)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp (hspan φ hφ_mem) (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hndeg : 1 ≤ (P n).natDegree := hN₁ n (le_trans (le_max_left _ _) hn)
    have hnφ : dist (evalAvg φ n) (intCircle φ) < ε / 3 := hN₂ n (le_trans (le_max_right _ _) hn)
    have hcard : (P n).roots.card = (P n).natDegree :=
      (IsAlgClosed.splits (P n)).natDegree_eq_card_roots.symm
    have hd_pos : (0 : ℝ) < (P n).natDegree := Nat.cast_pos.mpr (by omega)
    have h1 : dist (evalAvg g n) (evalAvg φ n) < ε / 3 := by
      rw [Complex.dist_eq]; dsimp only [evalAvg]
      rw [← sub_div, ← multiset_map_sub_complex, norm_div, Complex.norm_natCast, div_lt_iff₀ hd_pos]
      have hsum_le : ‖((P n).roots.map fun ρ ↦ g (e (unitProj ρ)) - φ (e (unitProj ρ))).sum‖ ≤
          ((P n).roots.card : ℝ) * ‖g - φ‖ := by
        refine (norm_multiset_sum_le _).trans ?_
        have hle_const :
            ∀ x ∈ (P n).roots.map (fun ρ ↦ ‖g (e (unitProj ρ)) - φ (e (unitProj ρ))‖),
              x ≤ ‖g - φ‖ := fun x hx ↦ by
          obtain ⟨ρ, _, rfl⟩ := Multiset.mem_map.mp hx
          exact ContinuousMap.norm_coe_le_norm (g - φ) (e (unitProj ρ))
        simpa [Multiset.card_map, nsmul_eq_mul] using
          Multiset.sum_le_card_nsmul _ ‖g - φ‖ hle_const
      rw [hcard] at hsum_le
      have hdist_lt : ‖g - φ‖ < ε / 3 := by simpa [dist_eq_norm, norm_sub_rev] using hφ_dist
      exact hsum_le.trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_right hdist_lt hd_pos)
    have h2 : dist (intCircle φ) (intCircle g) < ε / 3 := by
      rw [dist_comm, Complex.dist_eq]; dsimp only [intCircle]
      rw [← integral_sub (integrable_haarAddCircle g) (integrable_haarAddCircle φ)]
      have hle : ‖∫ x : AddCircle (2 * Real.pi), g x - φ x ∂AddCircle.haarAddCircle‖ ≤ ‖g - φ‖ := by
        simpa [MeasureTheory.probReal_univ] using norm_integral_le_of_norm_le_const
          (μ := AddCircle.haarAddCircle) (f := fun x ↦ g x - φ x) (C := ‖g - φ‖)
          (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm (g - φ) x)
      exact hle.trans_lt (by simpa [dist_eq_norm, norm_sub_rev] using hφ_dist)
    exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)
  rw [← hg_int]
  refine hg_tendsto.congr' ?_
  filter_upwards [h0] with n hn0
  dsimp only [evalAvg, g, ContinuousMap.coe_mk]
  congr 1; congr 1
  refine Multiset.map_congr rfl fun ρ hρ ↦ ?_
  rw [he_toCircle, hunitProj_coe (root_ne_zero_of_coeff_zero_ne_zero hn0 hρ)]

/-- **Main Unconditional Root Equidistribution Theorem on $S^1$**: if complex polynomials
`P : ℕ → ℂ[X]` satisfy `P n 0 ≠ 0` eventually, `natDegree (P n) → ∞`, and
`Real.log (P n).erdosTuranRatio / (P n).natDegree → 0`, then for every bounded continuous
function `F : ℂ → ℂ`, the empirical averages of `F` over `(P n).roots` converge to the normalized
Lebesgue integral of `F(e^{i θ})` over `(-π, π)`. -/
theorem tendsto_roots_sum_div_of_erdosTuranRatio {P : ℕ → ℂ[X]}
    (h0 : ∀ᶠ n in atTop, (P n).coeff 0 ≠ 0)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hL : Tendsto (fun n ↦ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ)) atTop (𝓝 0))
    {F : ℂ → ℂ} (hF : Continuous F) (hF_bdd : ∃ B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ B) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) := by
  classical
  obtain ⟨B, hB⟩ := hF_bdd
  have hB_nonneg : 0 ≤ B := (norm_nonneg (F 0)).trans (hB 0)
  have hunit := tendsto_roots_unit_continuous_sum_div h0 hdeg hL hF
  rw [Metric.tendsto_atTop] at hunit ⊢
  intro ε hε
  have huc : UniformContinuousOn F (Metric.closedBall (0 : ℂ) 2) :=
    (isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨η, hη, huc_η⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 3) (by positivity)
  let δ : ℝ := min (1 / 2) (η / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hδ_η : δ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  let C₃ : ℝ := 2 * B * (3 / δ) + 1
  have hC₃_pos : 0 < C₃ := by positivity
  have hL_ev : ∀ᶠ n in atTop, Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ) <
      ε / (3 * C₃) := hL.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (h0.and ((hdeg.eventually_ge_atTop 1).and hL_ev))
  obtain ⟨N₂, hN₂⟩ := hunit (ε / 3) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  obtain ⟨hn0, hndeg, hnL⟩ := hN₁ n (le_trans (le_max_left _ _) hn)
  have hn_unit := hN₂ n (le_trans (le_max_right _ _) hn)
  have hd_pos : (0 : ℝ) < (P n).natDegree := Nat.cast_pos.mpr (by omega)
  let g : ℂ → ℂ := fun ρ ↦ F ρ - F (ρ / (‖ρ‖ : ℂ))
  have hg1 : ∀ ρ ∈ (P n).roots, ρ ∈ Complex.circleAnnulus 1 δ → ‖g ρ‖ ≤ ε / 3 :=
    fun ρ hρ hmem ↦ by
    simp only [Complex.mem_circleAnnulus_iff, mul_one] at hmem
    have hr : 0 < ‖ρ‖ := norm_pos_iff.mpr (root_ne_zero_of_coeff_zero_ne_zero hn0 hρ)
    have hρ_mem : ρ ∈ Metric.closedBall (0 : ℂ) 2 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hmem.2.le.trans ((add_le_add le_rfl (min_le_left (1 / 2) (η / 2))).trans
        (by norm_num : (1 : ℝ) + 1 / 2 ≤ 2))
    have hu_norm : ‖ρ / (‖ρ‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_of_nonneg hr.le, div_self hr.ne']
    have hdist : dist ρ (ρ / (‖ρ‖ : ℂ)) < η := by
      rw [Complex.dist_eq]
      have hdiff_eq : ρ - ρ / (‖ρ‖ : ℂ) = ((‖ρ‖ - 1 : ℝ) : ℂ) * (ρ / (‖ρ‖ : ℂ)) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
        field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      rw [hdiff_eq, norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact (abs_lt.mpr ⟨lt_sub_iff_add_lt.mpr ((neg_add_eq_sub δ 1).symm ▸ hmem.1),
        sub_lt_iff_lt_add'.mpr hmem.2⟩).trans hδ_η
    simpa [g, Complex.dist_eq] using (huc_η ρ hρ_mem (ρ / (‖ρ‖ : ℂ))
      (by rw [Metric.mem_closedBall, dist_zero_right, hu_norm]; norm_num) hdist).le
  have hg2 : ∀ ρ ∈ (P n).roots, ‖g ρ‖ ≤ 2 * B := fun ρ _ ↦
    (norm_sub_le _ _).trans ((add_le_add (hB ρ) (hB (ρ / (‖ρ‖ : ℂ)))).trans_eq (two_mul B).symm)
  have hsplit := norm_multiset_sum_annulus_split (P n).roots g (Complex.circleAnnulus 1 δ)
    (by positivity) hg1 hg2
  rw [← (IsAlgClosed.splits (P n)).natDegree_eq_card_roots] at hsplit
  have hcount : ((P n).roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) : ℝ) /
      (P n).natDegree = 1 - (P n).zeroCountingMeasure.real (Complex.circleAnnulus 1 δ) := by
    have hsum := multiset_countP_compl_add (P n).roots (Complex.circleAnnulus 1 δ)
    rw [← (IsAlgClosed.splits (P n)).natDegree_eq_card_roots] at hsum
    rw [(P n).zeroCountingMeasure_real_apply (Complex.circleAnnulus 1 δ), one_sub_div hd_pos.ne',
      ← show (P n).natDegree - (P n).roots.countP (· ∈ Complex.circleAnnulus 1 δ) =
        (P n).roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) by omega,
      Nat.cast_sub (by omega)]
  have hdiff_lt : dist (((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      (((P n).roots.map fun ρ ↦ F (ρ / (‖ρ‖ : ℂ))).sum / ((P n).natDegree : ℂ)) < 2 * ε / 3 := by
    rw [Complex.dist_eq, ← sub_div, ← multiset_map_sub_complex, norm_div, Complex.norm_natCast,
      div_lt_iff₀ hd_pos]
    have hrj := (P n).one_sub_zeroCountingMeasure_circleAnnulus_le hn0 hndeg hδ_pos hδ_one
    rw [← hcount, div_le_iff₀ hd_pos] at hrj
    have hlog_nonneg : 0 ≤ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ) :=
      div_nonneg (Real.log_nonneg ((P n).one_le_erdosTuranRatio hn0)) (Nat.cast_nonneg _)
    have hbound_C₃ :
        (3 * Real.log (P n).erdosTuranRatio / (δ * (P n).natDegree) * (P n).natDegree) * (2 * B) ≤
          (C₃ * (Real.log (P n).erdosTuranRatio / (P n).natDegree)) * (P n).natDegree := by
      have heq : 3 * Real.log (P n).erdosTuranRatio / (δ * (P n).natDegree) * (P n).natDegree *
          (2 * B) = (2 * B * (3 / δ)) * (Real.log (P n).erdosTuranRatio / (P n).natDegree) *
          (P n).natDegree := by field_simp [hδ_pos.ne', hd_pos.ne']
      rw [heq]; dsimp only [C₃]
      rw [add_mul, one_mul, add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hlog_nonneg hd_pos.le)
    calc ‖((P n).roots.map g).sum‖
        ≤ ((P n).natDegree : ℝ) * (ε / 3) +
            ((P n).roots.countP (fun ρ ↦ ρ ∉ Complex.circleAnnulus 1 δ) : ℝ) * (2 * B) := hsplit
      _ ≤ ((P n).natDegree : ℝ) * (ε / 3) +
            (3 * Real.log (P n).erdosTuranRatio / (δ * (P n).natDegree) * (P n).natDegree) *
              (2 * B) := by gcongr
      _ ≤ ((P n).natDegree : ℝ) * (ε / 3) +
            (C₃ * (Real.log (P n).erdosTuranRatio / (P n).natDegree)) * (P n).natDegree := by
          gcongr
      _ < ((P n).natDegree : ℝ) * (ε / 3) + (C₃ * (ε / (3 * C₃))) * (P n).natDegree := by gcongr
      _ = (2 * ε / 3) * (P n).natDegree := by field_simp [hC₃_pos.ne']; ring
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hdiff_lt hn_unit).trans_eq (by ring))

private lemma exists_norm_le_of_isBounded_support {F : ℂ → ℂ} (hF : Continuous F)
    (hF_supp : Bornology.IsBounded (Function.support F)) :
    ∃ B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ B := by
  obtain ⟨R, hR⟩ := hF_supp.subset_closedBall (0 : ℂ)
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) (max 0 R)).exists_bound_of_continuousOn
    hF.continuousOn
  refine ⟨max 0 B, fun z ↦ ?_⟩
  by_cases hz : z ∈ Function.support F
  · exact (hB z (Metric.closedBall_subset_closedBall (le_max_right 0 R) (hR hz))).trans
      (le_max_right 0 B)
  · simp only [Function.mem_support, not_not] at hz
    rw [hz, norm_zero]
    exact le_max_left 0 B

/-- Equidistribution for continuous functions `F : ℂ → ℂ` with bounded support. -/
theorem tendsto_roots_sum_div_of_bounded_support {P : ℕ → ℂ[X]}
    (h0 : ∀ᶠ n in atTop, (P n).coeff 0 ≠ 0)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hL : Tendsto (fun n ↦ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ)) atTop (𝓝 0))
    {F : ℂ → ℂ} (hF : Continuous F) (hF_supp : Bornology.IsBounded (Function.support F)) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) :=
  tendsto_roots_sum_div_of_erdosTuranRatio h0 hdeg hL hF
    (exists_norm_le_of_isBounded_support hF hF_supp)

/-! ### Polynomial-Growth Corollaries via `circleSupNorm` and `l1Norm` -/

private lemma tendsto_log_natDegree_add_one_div_natDegree {P : ℕ → ℂ[X]}
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop) :
    Tendsto (fun n ↦ Real.log (((P n).natDegree : ℝ) + 1) / ((P n).natDegree : ℝ))
      atTop (𝓝 0) := by
  have h_real : Tendsto (fun n ↦ ((P n).natDegree : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hdeg
  have h1 : Tendsto (fun n ↦ Real.log (((P n).natDegree : ℝ) + 1) /
      (((P n).natDegree : ℝ) + 1)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (h_real.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n ↦ (((P n).natDegree : ℝ) + 1) / ((P n).natDegree : ℝ))
      atTop (𝓝 1) := by
    have h2' : Tendsto (fun n ↦ (1 : ℝ) + (((P n).natDegree : ℝ))⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp h_real)
    refine h2'.congr' ?_
    filter_upwards [hdeg.eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < (P n).natDegree := Nat.cast_pos.mpr (by omega)
    field_simp [hnpos.ne']
  have h12 : Tendsto (fun n ↦ (Real.log (((P n).natDegree : ℝ) + 1) /
      (((P n).natDegree : ℝ) + 1)) * ((((P n).natDegree : ℝ) + 1) / ((P n).natDegree : ℝ)))
      atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine h12.congr' ?_
  filter_upwards [hdeg.eventually_ge_atTop 1] with n hn
  have hnpos : (0 : ℝ) < (P n).natDegree := Nat.cast_pos.mpr (by omega)
  have hne : ((P n).natDegree : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hnpos.ne', hne]

/-- If a polynomial sequence has uniform positive lower bounds on `‖(P n).coeff 0‖` and
`‖(P n).leadingCoeff‖`, `natDegree → ∞`, and polynomial growth in `natDegree` for either
`Polynomial.circleSupNorm` or `Polynomial.l1Norm`, then `Real.log (P n).erdosTuranRatio /
(P n).natDegree → 0`. -/
theorem tendsto_log_erdosTuranRatio_div_natDegree_of_circleSupNorm_or_l1Norm {P : ℕ → ℂ[X]}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ᶠ n in atTop, c₀ ≤ ‖(P n).coeff 0‖)
    (h1 : ∀ᶠ n in atTop, c₁ ≤ ‖(P n).leadingCoeff‖)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hnorm : (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).circleSupNorm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k) ∨
      (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).l1Norm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k)) :
    Tendsto (fun n ↦ Real.log (P n).erdosTuranRatio / ((P n).natDegree : ℝ)) atTop (𝓝 0) := by
  have hl1_poly : ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ᶠ n in atTop,
      (P n).l1Norm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k := by
    rcases hnorm with ⟨C, k, hC⟩ | ⟨C, k, hC⟩
    · refine ⟨max 1 C, k + 1, by positivity, ?_⟩
      filter_upwards [hC] with n hn
      have h1 : (P n).l1Norm ≤ (((P n).natDegree : ℝ) + 1) * (P n).circleSupNorm :=
        (P n).l1Norm_le_natDegree_add_one_mul_supNorm.trans
          (mul_le_mul_of_nonneg_left (P n).supNorm_le_circleSupNorm (by positivity))
      calc (P n).l1Norm ≤ (((P n).natDegree : ℝ) + 1) * (P n).circleSupNorm := h1
        _ ≤ (((P n).natDegree : ℝ) + 1) * (C * (((P n).natDegree : ℝ) + 1) ^ k) := by gcongr
        _ ≤ (((P n).natDegree : ℝ) + 1) * (max 1 C * (((P n).natDegree : ℝ) + 1) ^ k) := by
            gcongr; exact le_max_right 1 C
        _ = max 1 C * (((P n).natDegree : ℝ) + 1) ^ (k + 1) := by rw [pow_succ']; ring
    · refine ⟨max 1 C, k, by positivity, ?_⟩
      filter_upwards [hC] with n hn
      exact hn.trans (mul_le_mul_of_nonneg_right (le_max_right 1 C) (by positivity))
  obtain ⟨C, k, hC_pos, hC⟩ := hl1_poly
  let D : ℝ := C / √(c₀ * c₁)
  have hD_pos : 0 < D := div_pos hC_pos (Real.sqrt_pos.mpr (mul_pos hc₀ hc₁))
  have hupper : Tendsto
      (fun n ↦ (Real.log D + k * Real.log (((P n).natDegree : ℝ) + 1)) / ((P n).natDegree : ℝ))
      atTop (𝓝 0) := by
    have hconst : Tendsto (fun n ↦ Real.log D / ((P n).natDegree : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hdeg)).const_mul (Real.log D)
    have hlogd := (tendsto_log_natDegree_add_one_div_natDegree hdeg).const_mul (k : ℝ)
    simpa [add_div, mul_div_assoc] using hconst.add hlogd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [h0] with n hn0
    have hn0' : (P n).coeff 0 ≠ 0 := norm_pos_iff.mp (hc₀.trans_le hn0)
    exact div_nonneg (Real.log_nonneg ((P n).one_le_erdosTuranRatio hn0')) (Nat.cast_nonneg _)
  · filter_upwards [h0, h1, hdeg.eventually_ge_atTop 1, hC] with n hn0 hn1 _ hnC
    have hn0' : (P n).coeff 0 ≠ 0 := norm_pos_iff.mp (hc₀.trans_le hn0)
    have hET_pos : 0 < (P n).erdosTuranRatio :=
      lt_of_lt_of_le zero_lt_one ((P n).one_le_erdosTuranRatio hn0')
    have hsqrt_le : √(c₀ * c₁) ≤ √(‖(P n).coeff 0‖ * ‖(P n).leadingCoeff‖) :=
      Real.sqrt_le_sqrt (mul_le_mul hn0 hn1 hc₁.le (norm_nonneg _))
    have hET_le : (P n).erdosTuranRatio ≤ D * (((P n).natDegree : ℝ) + 1) ^ k := by
      rw [(P n).erdosTuranRatio_def]
      calc (P n).l1Norm / √(‖(P n).coeff 0‖ * ‖(P n).leadingCoeff‖)
          ≤ (C * (((P n).natDegree : ℝ) + 1) ^ k) / √(c₀ * c₁) :=
            div_le_div₀ (by positivity) hnC (Real.sqrt_pos.mpr (mul_pos hc₀ hc₁)) hsqrt_le
        _ = D * (((P n).natDegree : ℝ) + 1) ^ k := by dsimp [D]; ring
    have hlog_le : Real.log (P n).erdosTuranRatio ≤
        Real.log D + k * Real.log (((P n).natDegree : ℝ) + 1) := by
      refine (Real.log_le_log hET_pos hET_le).trans_eq ?_
      rw [Real.log_mul hD_pos.ne' (pow_ne_zero k (by positivity)), Real.log_pow]
    exact div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)

/-- Corollary tailored to polynomial sequences with uniform positive lower bounds on the constant
and leading coefficients and polynomial growth (in `natDegree`) of either `Polynomial.circleSupNorm`
or `Polynomial.l1Norm`. -/
theorem tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm {P : ℕ → ℂ[X]}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ᶠ n in atTop, c₀ ≤ ‖(P n).coeff 0‖)
    (h1 : ∀ᶠ n in atTop, c₁ ≤ ‖(P n).leadingCoeff‖)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hnorm : (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).circleSupNorm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k) ∨
      (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).l1Norm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k))
    {F : ℂ → ℂ} (hF : Continuous F) (hF_bdd : ∃ B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ B) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) :=
  tendsto_roots_sum_div_of_erdosTuranRatio
    (h0.mono fun _ hn0 ↦ norm_pos_iff.mp (hc₀.trans_le hn0)) hdeg
    (tendsto_log_erdosTuranRatio_div_natDegree_of_circleSupNorm_or_l1Norm hc₀ hc₁ h0 h1 hdeg hnorm)
    hF hF_bdd

/-- Specialization of `tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm` to bounded-support
continuous test functions. -/
theorem tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm_bounded_support {P : ℕ → ℂ[X]}
    {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (h0 : ∀ᶠ n in atTop, c₀ ≤ ‖(P n).coeff 0‖)
    (h1 : ∀ᶠ n in atTop, c₁ ≤ ‖(P n).leadingCoeff‖)
    (hdeg : Tendsto (fun n ↦ (P n).natDegree) atTop atTop)
    (hnorm : (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).circleSupNorm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k) ∨
      (∃ C : ℝ, ∃ k : ℕ, ∀ᶠ n in atTop,
        (P n).l1Norm ≤ C * (((P n).natDegree : ℝ) + 1) ^ k))
    {F : ℂ → ℂ} (hF : Continuous F) (hF_supp : Bornology.IsBounded (Function.support F)) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) :=
  tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm hc₀ hc₁ h0 h1 hdeg hnorm hF
    (exists_norm_le_of_isBounded_support hF hF_supp)

/-- Monic `l1Norm` specialization indexed directly by `n` (covering both `p_n` of degree `n` and
`g_{n-1}` of degree `n - 1`). -/
theorem tendsto_roots_sum_div_of_monic_l1Norm {P : ℕ → ℂ[X]}
    (hmonic : ∀ᶠ n in atTop, (P n).Monic)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (h0 : ∀ᶠ n in atTop, c₀ ≤ ‖(P n).coeff 0‖)
    (hdeg : ∀ᶠ n in atTop, n ≤ (P n).natDegree + 1)
    {C : ℝ} {k : ℕ} (hl1 : ∀ᶠ n in atTop, (P n).l1Norm ≤ C * ((n : ℝ) + 1) ^ k)
    {F : ℂ → ℂ} (hF : Continuous F) (hF_supp : Bornology.IsBounded (Function.support F)) :
    Tendsto
      (fun n : ℕ ↦ ((P n).roots.map F).sum / ((P n).natDegree : ℂ))
      atTop
      (𝓝 ((1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (-Real.pi)..Real.pi, F (Complex.exp (Complex.I * (θ : ℂ))))) := by
  have h1 : ∀ᶠ n in atTop, (1 : ℝ) ≤ ‖(P n).leadingCoeff‖ :=
    hmonic.mono fun _ hn ↦ by rw [hn.leadingCoeff, norm_one]
  have hdeg_top : Tendsto (fun n ↦ (P n).natDegree) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    obtain ⟨N, hN⟩ := eventually_atTop.mp hdeg
    refine ⟨max N (b + 1), fun n hn ↦ ?_⟩
    have := hN n (le_trans (le_max_left _ _) hn)
    omega
  have hl1_deg : ∀ᶠ n in atTop,
      (P n).l1Norm ≤ (max 0 C * 2 ^ k) * (((P n).natDegree : ℝ) + 1) ^ k := by
    filter_upwards [hl1, hdeg, eventually_ge_atTop 1] with n hnC hnd hn1
    have hnat : (n : ℝ) + 1 ≤ 2 * (((P n).natDegree : ℝ) + 1) := by
      have hnd' : (n : ℝ) ≤ ((P n).natDegree : ℝ) + 1 := by exact_mod_cast hnd
      have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith
    refine hnC.trans ?_
    calc C * ((n : ℝ) + 1) ^ k
        ≤ max 0 C * ((n : ℝ) + 1) ^ k :=
          mul_le_mul_of_nonneg_right (le_max_right 0 C) (by positivity)
      _ ≤ max 0 C * (2 * (((P n).natDegree : ℝ) + 1)) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hnat k) (le_max_left 0 C)
      _ = (max 0 C * 2 ^ k) * (((P n).natDegree : ℝ) + 1) ^ k := by rw [mul_pow]; ring
  exact tendsto_roots_sum_div_of_circleSupNorm_or_l1Norm_bounded_support hc₀ zero_lt_one h0 h1
    hdeg_top (Or.inr ⟨max 0 C * 2 ^ k, k, hl1_deg⟩) hF hF_supp

end Papers.arxiv_2311_12568

end

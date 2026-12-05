module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subham De, "A Brief Introduction To
   Splitting Of Primes Over Number Fields", arXiv:2307.12175 (v1),
   https://arxiv.org/abs/2307.12175v1, DOI: https://doi.org/10.33140/JMTCM.02.09.02. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# Analytic Properties of Dirichlet Series

This file formalizes the analytic theory of complex Dirichlet series via summation by parts and
Weierstrass's theorem under standard Lean axioms.

## Main declarations

- `isHolomorphic_iff_analyticOnNhd` and `differentiableOn_iff_analyticOnNhd_of_isOpen`: equivalence
  between local complex differentiability and analyticity (`AnalyticOnNhd`).
- `partialDirichletSum`, `partialDirichletSum_def`, `partialDirichletSum_zero`,
  `partialDirichletSum_succ`, `partialDirichletSum_eq_sum_range_term`, `partialDirichletSum_add`,
  `partialDirichletSum_sub`, `partialDirichletSum_const_mul`, `analyticOnNhd_partialDirichletSum`:
  finite partial sums of Dirichlet series and their entire analyticity.
- `weierstrass_analyticOnNhd_of_tendstoUniformlyOn`: Weierstrass's theorem on analyticity of
  compactly uniformly convergent sequences of analytic functions and uniform convergence of their
  derivatives.
- `dirichletSeries_tendsto_and_analyticOnNhd`, `dirichletSeries_tendsto_and_analyticOnNhd_real`,
  `eq_LSeries_of_tendsto_partialDirichletSum`, `exists_analyticOnNhd_eqOn_LSeries_of_isBigO`:
  half-plane convergence and analyticity of Dirichlet series whose coefficient partial sums are
  `O(N ^ r)`.
- `riemannZeta_tendsto_and_analyticOnNhd`: convergence of the partial sums of `riemannZeta` and
  analyticity of `riemannZeta` on `{s : ℂ | 1 < s.re}`.
-/

@[expose] public section

namespace Papers.arxiv_2307_12175

open Complex Filter Finset MeasureTheory Set
open scoped Topology

/-! ### Holomorphic functions and partial Dirichlet sums -/

/-- Complex differentiability in a neighborhood of each point of `U : Set ℂ` coincides with
`AnalyticOnNhd ℂ f U`. -/
theorem isHolomorphic_iff_analyticOnNhd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} :
    (∀ z ∈ U, ∃ V ∈ 𝓝 z, DifferentiableOn ℂ f V) ↔ AnalyticOnNhd ℂ f U := by
  constructor
  · intro h z hz
    obtain ⟨V, hV, hfV⟩ := h z hz
    obtain ⟨W, hWV, hW, hzW⟩ := mem_nhds_iff.mp hV
    exact ((Complex.analyticOnNhd_iff_differentiableOn hW).mpr (hfV.mono hWV)) z hzW
  · intro hf z hz
    refine ⟨{w | AnalyticAt ℂ f w}, (hf z hz).eventually_analyticAt, fun w hw ↦ ?_⟩
    exact hw.differentiableAt.differentiableWithinAt

/-- On an open subset `U : Set ℂ`, complex differentiability `DifferentiableOn ℂ f U` is
equivalent to `AnalyticOnNhd ℂ f U`. -/
theorem differentiableOn_iff_analyticOnNhd_of_isOpen {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) :
    DifferentiableOn ℂ f U ↔ AnalyticOnNhd ℂ f U := by
  rw [← isHolomorphic_iff_analyticOnNhd]
  refine ⟨fun h z hz ↦ ⟨U, hU.mem_nhds hz, h⟩, fun h z hz ↦ ?_⟩
  obtain ⟨V, hV, hfV⟩ := h z hz
  exact (hfV.differentiableAt hV).differentiableWithinAt

/-- The `N`-th partial sum `∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s` of a Dirichlet series with
coefficients `a : ℕ → ℂ`. -/
noncomputable def partialDirichletSum (a : ℕ → ℂ) (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s

/-- Definitional unfolding of `partialDirichletSum`. -/
theorem partialDirichletSum_def (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum a N s = ∑ n ∈ Finset.Icc 1 N, a n / (n : ℂ) ^ s :=
  rfl

/-- The `0`-th partial Dirichlet sum is `0`. -/
@[simp]
theorem partialDirichletSum_zero (a : ℕ → ℂ) (s : ℂ) :
    partialDirichletSum a 0 s = 0 := by
  simp [partialDirichletSum_def]

/-- Inductive recurrence for `partialDirichletSum` at `N + 1`. -/
@[simp]
theorem partialDirichletSum_succ (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum a (N + 1) s =
      partialDirichletSum a N s + a (N + 1) / ((N + 1 : ℕ) : ℂ) ^ s := by
  rw [partialDirichletSum_def, partialDirichletSum_def,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N))]

/-- Expressing `partialDirichletSum` as a `Finset.range` sum of `LSeries.term`. -/
theorem partialDirichletSum_eq_sum_range_term (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum a N s = ∑ n ∈ Finset.range (N + 1), LSeries.term a s n := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [partialDirichletSum_succ, ih]
    nth_rw 2 [Finset.sum_range_succ]
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero N)]

/-- Additivity of `partialDirichletSum` in the coefficient sequence. -/
theorem partialDirichletSum_add (a b : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum (fun n ↦ a n + b n) N s =
      partialDirichletSum a N s + partialDirichletSum b N s := by
  simp only [partialDirichletSum_def, add_div, Finset.sum_add_distrib]

/-- Subtractivity of `partialDirichletSum` in the coefficient sequence. -/
theorem partialDirichletSum_sub (a b : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum (fun n ↦ a n - b n) N s =
      partialDirichletSum a N s - partialDirichletSum b N s := by
  simp only [partialDirichletSum_def, sub_div, Finset.sum_sub_distrib]

/-- Scalar homogeneity of `partialDirichletSum` in the coefficient sequence. -/
theorem partialDirichletSum_const_mul (c : ℂ) (a : ℕ → ℂ) (N : ℕ) (s : ℂ) :
    partialDirichletSum (fun n ↦ c * a n) N s = c * partialDirichletSum a N s := by
  simp only [partialDirichletSum_def, mul_div_assoc, Finset.mul_sum]

/-- Every partial Dirichlet sum is entire on `ℂ`. -/
theorem analyticOnNhd_partialDirichletSum (a : ℕ → ℂ) (N : ℕ) :
    AnalyticOnNhd ℂ (partialDirichletSum a N) Set.univ := by
  refine (differentiableOn_iff_analyticOnNhd_of_isOpen isOpen_univ).mp ?_
  have hdiff : Differentiable ℂ (partialDirichletSum a N) := by
    have hfun : partialDirichletSum a N =
        fun z ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-z) := by
      ext z
      rw [partialDirichletSum_def]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Complex.cpow_neg, div_eq_mul_inv]
    rw [hfun]
    refine Differentiable.fun_sum fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by
      have := (Finset.mem_Icc.mp hn).1
      omega)
    exact (differentiable_neg.const_cpow (Or.inl hn0)).const_mul (a n)
  exact hdiff.differentiableOn

/-! ### Weierstrass theorem -/

/-- Weierstrass's theorem for sequences of analytic functions converging uniformly on every
compact subset of an open domain `Ω`. -/
theorem weierstrass_analyticOnNhd_of_tendstoUniformlyOn
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {Ωn : ℕ → Set ℂ} (hΩn : ∀ n, IsOpen (Ωn n))
    {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    (hFn : ∀ n, AnalyticOnNhd ℂ (F n) (Ωn n))
    (hcov : ∀ K ⊆ Ω, IsCompact K → ∀ᶠ n in Filter.atTop, K ⊆ Ωn n)
    (hunif : ∀ K ⊆ Ω, IsCompact K → TendstoUniformlyOn F f Filter.atTop K) :
    AnalyticOnNhd ℂ f Ω ∧
      ∀ K ⊆ Ω, IsCompact K →
        TendstoUniformlyOn (fun n z ↦ deriv (F n) z) (deriv f) Filter.atTop K := by
  have hdiff_on : DifferentiableOn ℂ f Ω := by
    intro z hz
    obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hz)
    have hK_comp : IsCompact (Metric.closedBall z r) := isCompact_closedBall z r
    have hBn : ∀ᶠ n in Filter.atTop, DifferentiableOn ℂ (F n) (Metric.ball z r) := by
      filter_upwards [hcov (Metric.closedBall z r) hrΩ hK_comp] with n hn
      have hFn_diff : DifferentiableOn ℂ (F n) (Ωn n) :=
        (differentiableOn_iff_analyticOnNhd_of_isOpen (hΩn n)).mpr (hFn n)
      exact hFn_diff.mono (Metric.ball_subset_closedBall.trans hn)
    have hloc : TendstoLocallyUniformlyOn F f Filter.atTop (Metric.ball z r) :=
      ((hunif (Metric.closedBall z r) hrΩ hK_comp).mono
        Metric.ball_subset_closedBall).tendstoLocallyUniformlyOn
    have hdiffB : DifferentiableOn ℂ f (Metric.ball z r) :=
      hloc.differentiableOn hBn Metric.isOpen_ball
    exact (hdiffB.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      ).differentiableWithinAt
  refine ⟨(differentiableOn_iff_analyticOnNhd_of_isOpen hΩ).mp hdiff_on, ?_⟩
  intro K hKΩ hK
  obtain ⟨δ, hδ, hKδ⟩ := hK.exists_cthickening_subset_open hΩ hKΩ
  let U : Set ℂ := Metric.thickening δ K
  have hU_open : IsOpen U := Metric.isOpen_thickening
  have hKU : K ⊆ U := Metric.self_subset_thickening hδ K
  have hUK' : U ⊆ Metric.cthickening δ K := Metric.thickening_subset_cthickening δ K
  have hUn : ∀ᶠ n in Filter.atTop, DifferentiableOn ℂ (F n) U := by
    filter_upwards [hcov (Metric.cthickening δ K) hKδ hK.cthickening] with n hn
    have hFn_diff : DifferentiableOn ℂ (F n) (Ωn n) :=
      (differentiableOn_iff_analyticOnNhd_of_isOpen (hΩn n)).mpr (hFn n)
    exact hFn_diff.mono (hUK'.trans hn)
  have hlocU : TendstoLocallyUniformlyOn F f Filter.atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open]
    intro C hCU hC
    exact hunif C (hCU.trans (hUK'.trans hKδ)) hC
  have hderivU : TendstoLocallyUniformlyOn (deriv ∘ F) (deriv f) Filter.atTop U :=
    hlocU.deriv hUn hU_open
  exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU_open).mp hderivU K hKU hK

/-! ### Summation by parts and half-plane convergence of Dirichlet series -/

private lemma partialDirichletSum_sub_eq (a : ℕ → ℂ) {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    (s : ℂ) :
    partialDirichletSum a M s - partialDirichletSum a (m - 1) s =
      ∑ n ∈ Finset.Icc m M, a n / (n : ℂ) ^ s := by
  induction M, hM using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simp [Finset.Icc_self]
  | succ M hM ih =>
    rw [partialDirichletSum_succ, add_sub_right_comm, ih,
      Finset.sum_Icc_succ_top (a := m) (b := M) (by omega) (fun n ↦ a n / (n : ℂ) ^ s)]

private lemma sum_Icc_dirichlet_by_parts (a : ℕ → ℂ) {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M)
    (s : ℂ) :
    ∑ n ∈ Finset.Icc m M, a n / (n : ℂ) ^ s =
      (∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ) ^ s -
        (∑ k ∈ Finset.Icc 1 (m - 1), a k) / (m : ℂ) ^ s +
        ∑ n ∈ Finset.Ico m M,
          (∑ k ∈ Finset.Icc 1 n, a k) * (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
  induction M, hM using Nat.le_induction with
  | base =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    have hsplit : ∑ j ∈ Finset.Icc 1 (k + 1), a j =
        (∑ j ∈ Finset.Icc 1 k, a j) + a (k + 1) :=
      Finset.sum_Icc_succ_top (a := 1) (b := k) (by omega) a
    simp [Finset.Icc_self, hsplit]
    ring
  | succ M hM ih =>
    rw [Finset.sum_Icc_succ_top (a := m) (b := M) (by omega) (fun n ↦ a n / (n : ℂ) ^ s),
      ih, Finset.sum_Ico_succ_top hM]
    have hsplit : ∑ k ∈ Finset.Icc 1 (M + 1), a k =
        (∑ k ∈ Finset.Icc 1 M, a k) + a (M + 1) :=
      Finset.sum_Icc_succ_top (a := 1) (b := M) (by omega) a
    rw [hsplit]
    ring

private lemma one_div_cpow_sub_succ_eq_integral {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s =
      s * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  · have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ n), Set.mem_Icc]
      intro ⟨h1, _⟩
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      linarith
    have hr : -(s + 1) ≠ -1 := by
      intro h
      apply hs
      have h1 : s + 1 = 1 := neg_inj.mp h
      exact add_eq_right.mp h1
    rw [integral_cpow (Or.inr ⟨hr, h0⟩)]
    have hpow : -(s + 1) + 1 = -s := by ring
    rw [hpow, Complex.ofReal_natCast, Complex.ofReal_natCast, mul_div_assoc',
      div_neg, mul_div_cancel_left₀ _ hs, neg_sub, Complex.cpow_neg, Complex.cpow_neg,
      one_div, one_div]

private lemma natCast_rpow_le_const_mul_rpow (r : ℝ) {n : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht1 : (n : ℝ) ≤ t) (ht2 : t ≤ ((n + 1 : ℕ) : ℝ)) :
    (n : ℝ) ^ r ≤ max 1 ((2 : ℝ) ^ (-r)) * t ^ r := by
  have ht_pos : 0 < t := lt_of_lt_of_le (by exact_mod_cast hn) ht1
  rcases le_or_gt 0 r with hr | hr
  · calc
      (n : ℝ) ^ r ≤ 1 * t ^ r := by
        simpa using Real.rpow_le_rpow (Nat.cast_nonneg n) ht1 hr
      _ ≤ max 1 ((2 : ℝ) ^ (-r)) * t ^ r :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have ht_le_two : t ≤ 2 * (n : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      linarith
    have ht2_pos : 0 < t / 2 := by linarith
    have hpow := Real.rpow_le_rpow_of_nonpos ht2_pos (by linarith : t / 2 ≤ (n : ℝ)) hr.le
    have hdiv : (t / 2) ^ r = (2 : ℝ) ^ (-r) * t ^ r := by
      rw [Real.div_rpow (by linarith) zero_le_two, Real.rpow_neg zero_le_two,
        div_eq_mul_inv, mul_comm]
    calc
      (n : ℝ) ^ r ≤ (2 : ℝ) ^ (-r) * t ^ r := hdiv ▸ hpow
      _ ≤ max 1 ((2 : ℝ) ^ (-r)) * t ^ r :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

private lemma rpow_mul_norm_one_div_cpow_sub_succ_le (r : ℝ) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (n : ℝ) ^ r * ‖1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s‖ ≤
      max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ *
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1) := by
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h0 : (0 : ℝ) ∉ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
    rw [Set.uIcc_of_le hle, Set.mem_Icc]
    intro ⟨h1, _⟩
    linarith
  have hcont : ContinuousOn (fun t : ℝ ↦ (n : ℝ) ^ r * ‖(t : ℂ) ^ (-(s + 1))‖)
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    refine continuousOn_const.mul (ContinuousOn.norm fun t ht ↦ ?_)
    have ht_ne : t ≠ 0 := fun h ↦ h0 (h ▸ ht)
    exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr ht_ne)).continuousWithinAt
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (n : ℝ) ^ r * ‖(t : ℂ) ^ (-(s + 1))‖)
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    hcont.intervalIntegrable
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ max 1 ((2 : ℝ) ^ (-r)) * t ^ (r - s.re - 1))
      volume (n : ℝ) ((n + 1 : ℕ) : ℝ) :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul _
  have hmono :
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (n : ℝ) ^ r * ‖(t : ℂ) ^ (-(s + 1))‖ ≤
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          max 1 ((2 : ℝ) ^ (-r)) * t ^ (r - s.re - 1) := by
    refine intervalIntegral.integral_mono_on hle hint1 hint2 fun t ht ↦ ?_
    have ht_pos : 0 < t := hn_pos.trans_le ht.1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (-(s + 1)).re = -(s.re + 1) := by simp
    rw [hre]
    have hpow := natCast_rpow_le_const_mul_rpow r hn ht.1 ht.2
    have hrhs : max 1 ((2 : ℝ) ^ (-r)) * t ^ (r - s.re - 1) =
        (max 1 ((2 : ℝ) ^ (-r)) * t ^ r) * t ^ (-(s.re + 1)) := by
      rw [mul_assoc, ← Real.rpow_add ht_pos]
      ring_nf
    rw [hrhs]
    exact mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg ht_pos.le _)
  rw [one_div_cpow_sub_succ_eq_integral hn s, norm_mul]
  calc
    (n : ℝ) ^ r * (‖s‖ * ‖∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (t : ℂ) ^ (-(s + 1))‖)
      ≤ (n : ℝ) ^ r * (‖s‖ *
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), ‖(t : ℂ) ^ (-(s + 1))‖) := by
        gcongr
        exact intervalIntegral.norm_integral_le_integral_norm hle
    _ = ‖s‖ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          (n : ℝ) ^ r * ‖(t : ℂ) ^ (-(s + 1))‖ := by
        rw [intervalIntegral.integral_const_mul]
        ring
    _ ≤ ‖s‖ * ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ),
          max 1 ((2 : ℝ) ^ (-r)) * t ^ (r - s.re - 1) := by
        gcongr
    _ = max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ *
          ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1) := by
        rw [intervalIntegral.integral_const_mul]
        ring

private lemma sum_Ico_integral_rpow {m M : ℕ} (hm : 1 ≤ m) (hM : m ≤ M) (α : ℝ) :
    (∑ n ∈ Finset.Ico m M, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ α) =
      ∫ t in (m : ℝ)..(M : ℝ), t ^ α := by
  induction M, hM using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih, intervalIntegral.integral_add_adjacent_intervals]
    · refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
      rw [Set.uIcc_of_le (by exact_mod_cast hmk), Set.mem_Icc]
      intro ⟨h1, _⟩
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith
    · refine intervalIntegral.intervalIntegrable_rpow (Or.inr ?_)
      rw [Set.uIcc_of_le (by exact_mod_cast Nat.le_succ k), Set.mem_Icc]
      intro ⟨h1, _⟩
      have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (hm.trans hmk)
      linarith

private lemma norm_partialDirichletSum_sub_le (a : ℕ → ℂ) (r B : ℝ) (hB : 0 ≤ B)
    (N₀ : ℕ) (hbound : ∀ k ≥ N₀, ‖∑ j ∈ Finset.Icc 1 k, a j‖ ≤ B * (k : ℝ) ^ r)
    {N M : ℕ} (hN : max 1 N₀ ≤ N) (hNM : N ≤ M) {s : ℂ} (hs : r < s.re) :
    ‖partialDirichletSum a M s - partialDirichletSum a N s‖ ≤
      B * (1 + max 1 ((2 : ℝ) ^ (-s.re)) +
        max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := by
  set Cr : ℝ := max 1 ((2 : ℝ) ^ (-r))
  set Cs : ℝ := max 1 ((2 : ℝ) ^ (-s.re))
  have hCr : 0 ≤ Cr := zero_le_one.trans (le_max_left _ _)
  have hCs : 0 ≤ Cs := zero_le_one.trans (le_max_left _ _)
  have hN1 : 1 ≤ N := (le_max_left 1 N₀).trans hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hsr : 0 < s.re - r := sub_pos.mpr hs
  have hrs : r - s.re ≤ 0 := sub_nonpos.mpr hs.le
  rcases eq_or_lt_of_le hNM with rfl | hlt
  · simp only [sub_self, norm_zero]
    positivity
  · set m : ℕ := N + 1
    have hm1 : 1 ≤ m := by omega
    have hmM : m ≤ M := hlt
    have hm_sub : m - 1 = N := Nat.succ_sub_one N
    have hM1 : 1 ≤ M := hm1.trans hmM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hpart : partialDirichletSum a M s - partialDirichletSum a N s =
        (∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ) ^ s -
          (∑ k ∈ Finset.Icc 1 N, a k) / (m : ℂ) ^ s +
          ∑ n ∈ Finset.Ico m M,
            (∑ k ∈ Finset.Icc 1 n, a k) *
              (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s) := by
      rw [← hm_sub, partialDirichletSum_sub_eq a hm1 hmM s,
        sum_Icc_dirichlet_by_parts a hm1 hmM s, hm_sub]
    have hterm1 : ‖(∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ) ^ s‖ ≤ B * (N : ℝ) ^ (r - s.re) := by
      rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      have hAM := hbound M (by omega)
      have hdiv : B * (M : ℝ) ^ r / (M : ℝ) ^ s.re = B * (M : ℝ) ^ (r - s.re) := by
        rw [mul_div_assoc, ← Real.rpow_sub hM_pos]
      have hNM_r : (M : ℝ) ^ (r - s.re) ≤ (N : ℝ) ^ (r - s.re) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast hNM) hrs
      calc
        ‖∑ k ∈ Finset.Icc 1 M, a k‖ / (M : ℝ) ^ s.re
          ≤ B * (M : ℝ) ^ r / (M : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right hAM (Real.rpow_nonneg hM_pos.le _)
        _ = B * (M : ℝ) ^ (r - s.re) := hdiv
        _ ≤ B * (N : ℝ) ^ (r - s.re) := mul_le_mul_of_nonneg_left hNM_r hB
    have hterm2 : ‖(∑ k ∈ Finset.Icc 1 N, a k) / (m : ℂ) ^ s‖ ≤
        B * Cs * (N : ℝ) ^ (r - s.re) := by
      rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos]
      have hAN := hbound N ((le_max_right 1 N₀).trans hN)
      have hmN : (m : ℝ) ^ (-s.re) ≤ Cs * (N : ℝ) ^ (-s.re) := by
        rcases le_or_gt 0 s.re with hs0 | hs0
        · calc
            (m : ℝ) ^ (-s.re) ≤ 1 * (N : ℝ) ^ (-s.re) := by
              simpa using Real.rpow_le_rpow_of_nonpos hN_pos
                (by exact_mod_cast Nat.le_succ N) (neg_nonpos.mpr hs0)
            _ ≤ Cs * (N : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hN_pos.le _)
        · have hm2N : (m : ℝ) ≤ 2 * (N : ℝ) := by
            have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
            have : (m : ℝ) = (N : ℝ) + 1 := by simp [m]
            linarith
          have hpow := Real.rpow_le_rpow hm_pos.le hm2N (neg_nonneg.mpr hs0.le)
          rw [Real.mul_rpow zero_le_two hN_pos.le] at hpow
          calc
            (m : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) * (N : ℝ) ^ (-s.re) := hpow
            _ ≤ Cs * (N : ℝ) ^ (-s.re) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
      calc
        ‖∑ k ∈ Finset.Icc 1 N, a k‖ / (m : ℝ) ^ s.re
          ≤ B * (N : ℝ) ^ r / (m : ℝ) ^ s.re :=
            div_le_div_of_nonneg_right hAN (Real.rpow_nonneg hm_pos.le _)
        _ = B * (N : ℝ) ^ r * (m : ℝ) ^ (-s.re) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hm_pos.le]
        _ ≤ B * (N : ℝ) ^ r * (Cs * (N : ℝ) ^ (-s.re)) :=
            mul_le_mul_of_nonneg_left hmN (mul_nonneg hB (Real.rpow_nonneg hN_pos.le _))
        _ = B * Cs * (N : ℝ) ^ (r - s.re) := by
            rw [sub_eq_add_neg, Real.rpow_add hN_pos]
            ring
    have hint_eval :
        ∫ t in (m : ℝ)..(M : ℝ), t ^ (r - s.re - 1) ≤ (N : ℝ) ^ (r - s.re) / (s.re - r) := by
      have h0 : (0 : ℝ) ∉ Set.uIcc (m : ℝ) (M : ℝ) := by
        rw [Set.uIcc_of_le (by exact_mod_cast hmM), Set.mem_Icc]
        intro ⟨h1, _⟩
        linarith
      have hexp : r - s.re - 1 ≠ -1 := by linarith
      rw [integral_rpow (Or.inr ⟨hexp, h0⟩)]
      have hexp1 : r - s.re - 1 + 1 = r - s.re := by ring
      rw [hexp1]
      have hM_nonneg : 0 ≤ (M : ℝ) ^ (r - s.re) := Real.rpow_nonneg hM_pos.le _
      have hmN_r : (m : ℝ) ^ (r - s.re) ≤ (N : ℝ) ^ (r - s.re) :=
        Real.rpow_le_rpow_of_nonpos hN_pos (by exact_mod_cast Nat.le_succ N) hrs
      have hdiv_eq : ((M : ℝ) ^ (r - s.re) - (m : ℝ) ^ (r - s.re)) / (r - s.re) =
          ((m : ℝ) ^ (r - s.re) - (M : ℝ) ^ (r - s.re)) / (s.re - r) := by
        have hne1 : r - s.re ≠ 0 := by linarith
        have hne2 : s.re - r ≠ 0 := by linarith
        rw [div_eq_div_iff hne1 hne2]
        ring
      rw [hdiv_eq]
      exact div_le_div_of_nonneg_right (by linarith) hsr.le
    have hterm3 :
        ‖∑ n ∈ Finset.Ico m M,
            (∑ k ∈ Finset.Icc 1 n, a k) *
              (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s)‖ ≤
          B * (Cr * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := by
      calc
        ‖∑ n ∈ Finset.Ico m M,
            (∑ k ∈ Finset.Icc 1 n, a k) *
              (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s)‖
          ≤ ∑ n ∈ Finset.Ico m M,
              ‖(∑ k ∈ Finset.Icc 1 n, a k) *
                (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ico m M,
              B * Cr * ‖s‖ *
                ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn_ge : N₀ ≤ n := by
              have := (Finset.mem_Ico.mp hn).1
              have := (le_max_right 1 N₀).trans hN
              omega
            have hn1 : 1 ≤ n := by
              have := (Finset.mem_Ico.mp hn).1
              omega
            rw [norm_mul]
            calc
              ‖∑ k ∈ Finset.Icc 1 n, a k‖ *
                  ‖1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s‖
                ≤ (B * (n : ℝ) ^ r) *
                    ‖1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s‖ :=
                  mul_le_mul_of_nonneg_right (hbound n hn_ge) (norm_nonneg _)
              _ = B * ((n : ℝ) ^ r *
                    ‖1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s‖) := by ring
              _ ≤ B * (Cr * ‖s‖ *
                    ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1)) :=
                  mul_le_mul_of_nonneg_left
                    (rpow_mul_norm_one_div_cpow_sub_succ_le r hn1 s) hB
              _ = B * Cr * ‖s‖ *
                    ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1) := by ring
        _ = B * Cr * ‖s‖ *
              ∑ n ∈ Finset.Ico m M,
                ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), t ^ (r - s.re - 1) := by
            rw [← Finset.mul_sum]
        _ = B * Cr * ‖s‖ * ∫ t in (m : ℝ)..(M : ℝ), t ^ (r - s.re - 1) := by
            rw [sum_Ico_integral_rpow hm1 hmM]
        _ ≤ B * Cr * ‖s‖ * ((N : ℝ) ^ (r - s.re) / (s.re - r)) :=
            mul_le_mul_of_nonneg_left hint_eval (by positivity)
        _ = B * (Cr * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := by ring
    calc
      ‖partialDirichletSum a M s - partialDirichletSum a N s‖
        ≤ ‖(∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ) ^ s -
              (∑ k ∈ Finset.Icc 1 N, a k) / (m : ℂ) ^ s‖ +
            ‖∑ n ∈ Finset.Ico m M,
              (∑ k ∈ Finset.Icc 1 n, a k) *
                (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s)‖ := by
          rw [hpart]
          exact norm_add_le _ _
      _ ≤ (‖(∑ k ∈ Finset.Icc 1 M, a k) / (M : ℂ) ^ s‖ +
              ‖(∑ k ∈ Finset.Icc 1 N, a k) / (m : ℂ) ^ s‖) +
            ‖∑ n ∈ Finset.Ico m M,
              (∑ k ∈ Finset.Icc 1 n, a k) *
                (1 / (n : ℂ) ^ s - 1 / ((n + 1 : ℕ) : ℂ) ^ s)‖ := by
          gcongr
          exact norm_sub_le _ _
      _ ≤ (B * (N : ℝ) ^ (r - s.re) + B * Cs * (N : ℝ) ^ (r - s.re)) +
            B * (Cr * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := by
          gcongr
      _ = B * (1 + Cs + Cr * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := by ring

/-- **Half-plane convergence and analyticity of Dirichlet series**: if the coefficient partial sums
`∑ k ∈ Finset.Icc 1 N, a k` are `O(N ^ r)` as `N → ∞`, then the partial sums
`partialDirichletSum a N` converge locally uniformly on `{s : ℂ | r < s.re}` to an analytic
function `f : ℂ → ℂ`. -/
theorem dirichletSeries_tendsto_and_analyticOnNhd {a : ℕ → ℂ} {r : ℝ}
    (hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, a k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ r) :
    ∃ f : ℂ → ℂ,
      (∀ K ⊆ {s : ℂ | r < s.re}, IsCompact K →
        TendstoUniformlyOn (partialDirichletSum a) f Filter.atTop K) ∧
      (∀ s : ℂ, r < s.re → Tendsto (fun N ↦ partialDirichletSum a N s) Filter.atTop (𝓝 (f s))) ∧
      AnalyticOnNhd ℂ f {s : ℂ | r < s.re} := by
  obtain ⟨B₀, hB₀⟩ := hO.bound
  rw [Filter.eventually_atTop] at hB₀
  obtain ⟨N₀, hN₀⟩ := hB₀
  set B : ℝ := max B₀ 1
  have hB : 0 ≤ B := zero_le_one.trans (le_max_right _ _)
  have hbound : ∀ k ≥ N₀, ‖∑ j ∈ Finset.Icc 1 k, a j‖ ≤ B * (k : ℝ) ^ r := by
    intro k hk
    have hk_norm := hN₀ k hk
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) r)] at hk_norm
    exact hk_norm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg k) r))
  set Ω : Set ℂ := {s : ℂ | r < s.re}
  have hΩ : IsOpen Ω := isOpen_lt continuous_const Complex.continuous_re
  have hcauchy_pt : ∀ s ∈ Ω, CauchySeq (fun N ↦ partialDirichletSum a N s) := by
    intro s (hs : r < s.re)
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set K0 : ℝ := B * (1 + max 1 ((2 : ℝ) ^ (-s.re)) +
      max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ / (s.re - r))
    have hK0 : 0 ≤ K0 := by
      have : 0 < s.re - r := sub_pos.mpr hs
      positivity
    have hlim : Tendsto (fun N : ℕ ↦ K0 * (N : ℝ) ^ (r - s.re)) Filter.atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul K0
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    refine ⟨max (max 1 N₀) N₁, fun m hm n hn ↦ ?_⟩
    rcases le_or_gt m n with hmn | hnm
    · rw [dist_eq_norm, norm_sub_rev]
      calc
        ‖partialDirichletSum a n s - partialDirichletSum a m s‖
          ≤ K0 * (m : ℝ) ^ (r - s.re) :=
            norm_partialDirichletSum_sub_le a r B hB N₀ hbound
              ((le_max_left _ _).trans hm) hmn hs
        _ = dist (K0 * (m : ℝ) ^ (r - s.re)) 0 := by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Nat.cast_nonneg m) _))]
        _ < ε := hN₁ m ((le_max_right _ _).trans hm)
    · rw [dist_eq_norm]
      calc
        ‖partialDirichletSum a m s - partialDirichletSum a n s‖
          ≤ K0 * (n : ℝ) ^ (r - s.re) :=
            norm_partialDirichletSum_sub_le a r B hB N₀ hbound
              ((le_max_left _ _).trans hn) hnm.le hs
        _ = dist (K0 * (n : ℝ) ^ (r - s.re)) 0 := by
            rw [Real.dist_eq, sub_zero,
              abs_of_nonneg (mul_nonneg hK0 (Real.rpow_nonneg (Nat.cast_nonneg n) _))]
        _ < ε := hN₁ n ((le_max_right _ _).trans hn)
  choose f hf_pt using fun s (hs : s ∈ Ω) ↦ cauchySeq_tendsto_of_complete (hcauchy_pt s hs)
  let g : ℂ → ℂ := fun s ↦ if hs : s ∈ Ω then f s hs else 0
  have hg_pt : ∀ s ∈ Ω, Tendsto (fun N ↦ partialDirichletSum a N s) Filter.atTop (𝓝 (g s)) := by
    intro s hs
    simpa [g, hs] using hf_pt s hs
  have hunif : ∀ K ⊆ Ω, IsCompact K →
      TendstoUniformlyOn (partialDirichletSum a) g Filter.atTop K := by
    intro K hKΩ hK
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    · obtain ⟨s_min, hs_minK, hs_min⟩ :=
        hK.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨s_norm, hs_normK, hs_norm⟩ :=
        hK.exists_isMaxOn hKne continuous_norm.continuousOn
      have hmin_gt : r < s_min.re := hKΩ hs_minK
      set δ : ℝ := s_min.re - r
      have hδ : 0 < δ := sub_pos.mpr hmin_gt
      set C_re : ℝ := max 1 ((2 : ℝ) ^ (-s_min.re))
      set M_norm : ℝ := ‖s_norm‖
      set K_unif : ℝ := B * (1 + C_re + max 1 ((2 : ℝ) ^ (-r)) * M_norm / δ)
      have hK_unif : 0 ≤ K_unif := by positivity
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim : Tendsto (fun N : ℕ ↦ K_unif * (N : ℝ) ^ (-δ)) Filter.atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul K_unif
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      rw [Filter.eventually_atTop]
      refine ⟨max (max 1 N₀) N₁, fun N hN s hsK ↦ ?_⟩
      have hsΩ : s ∈ Ω := hKΩ hsK
      have hs_ge : s_min.re ≤ s.re := hs_min hsK
      have hs_norm_le : ‖s‖ ≤ M_norm := hs_norm hsK
      have hN_ge1 : 1 ≤ N := (le_max_left 1 N₀).trans ((le_max_left _ _).trans hN)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_ge1
      have hN1_le : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      have htail : ∀ M ≥ N, ‖partialDirichletSum a M s - partialDirichletSum a N s‖ ≤
          K_unif * (N : ℝ) ^ (-δ) := by
        intro M hNM
        have hbase := norm_partialDirichletSum_sub_le a r B hB N₀ hbound
          ((le_max_left _ _).trans hN) hNM hsΩ
        have hCs_le : max 1 ((2 : ℝ) ^ (-s.re)) ≤ C_re := by
          refine max_le (le_max_left _ _) ?_
          exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans (le_max_right _ _)
        have hdiv_le : max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ / (s.re - r) ≤
            max 1 ((2 : ℝ) ^ (-r)) * M_norm / δ := by
          calc
            max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ / (s.re - r)
              ≤ max 1 ((2 : ℝ) ^ (-r)) * M_norm / (s.re - r) :=
                div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs_norm_le (by positivity))
                  (sub_pos.mpr hsΩ).le
            _ ≤ max 1 ((2 : ℝ) ^ (-r)) * M_norm / δ :=
                div_le_div_of_nonneg_left (by positivity) hδ
                  (by linarith [show δ = s_min.re - r from rfl])
        have hpow_le : (N : ℝ) ^ (r - s.re) ≤ (N : ℝ) ^ (-δ) :=
          Real.rpow_le_rpow_of_exponent_le hN1_le (by linarith [show δ = s_min.re - r from rfl])
        calc
          ‖partialDirichletSum a M s - partialDirichletSum a N s‖
            ≤ B * (1 + max 1 ((2 : ℝ) ^ (-s.re)) +
                max 1 ((2 : ℝ) ^ (-r)) * ‖s‖ / (s.re - r)) * (N : ℝ) ^ (r - s.re) := hbase
          _ ≤ K_unif * (N : ℝ) ^ (r - s.re) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _)
              dsimp only [K_unif]
              gcongr
          _ ≤ K_unif * (N : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_left hpow_le hK_unif
      have hlim_sub : Tendsto (fun M ↦ dist (partialDirichletSum a M s) (partialDirichletSum a N s))
          Filter.atTop (𝓝 (dist (g s) (partialDirichletSum a N s))) :=
        (hg_pt s hsΩ).dist tendsto_const_nhds
      have hle_lim : dist (g s) (partialDirichletSum a N s) ≤ K_unif * (N : ℝ) ^ (-δ) :=
        le_of_tendsto hlim_sub (Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ by
          rw [dist_eq_norm]
          exact htail M hNM⟩)
      exact hle_lim.trans_lt (by
        have hN_norm := hN₁ N ((le_max_right _ _).trans hN)
        rw [Real.dist_eq, sub_zero,
          abs_of_nonneg (mul_nonneg hK_unif (Real.rpow_nonneg hN_pos.le _))] at hN_norm
        exact hN_norm)
  have hgan : AnalyticOnNhd ℂ g Ω :=
    (weierstrass_analyticOnNhd_of_tendstoUniformlyOn hΩ (fun _ ↦ isOpen_univ)
      (fun n ↦ (analyticOnNhd_partialDirichletSum a n).mono (Set.subset_univ _))
      (fun _ _ _ ↦ Filter.Eventually.of_forall fun _ ↦ Set.subset_univ _) hunif).1
  exact ⟨g, hunif, hg_pt, hgan⟩

/-- Real-valued coefficient specialization of `dirichletSeries_tendsto_and_analyticOnNhd`. -/
theorem dirichletSeries_tendsto_and_analyticOnNhd_real {a : ℕ → ℝ} {r : ℝ}
    (hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, a k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ r) :
    ∃ f : ℂ → ℂ,
      (∀ K ⊆ {s : ℂ | r < s.re}, IsCompact K →
        TendstoUniformlyOn (partialDirichletSum fun n ↦ (a n : ℂ)) f Filter.atTop K) ∧
      (∀ s : ℂ, r < s.re →
        Tendsto (fun N ↦ partialDirichletSum (fun n ↦ (a n : ℂ)) N s) Filter.atTop (𝓝 (f s))) ∧
      AnalyticOnNhd ℂ f {s : ℂ | r < s.re} := by
  refine dirichletSeries_tendsto_and_analyticOnNhd ?_
  obtain ⟨C, hC⟩ := hO.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with N hN
  have hsum : ∑ k ∈ Finset.Icc 1 N, (a k : ℂ) = ((∑ k ∈ Finset.Icc 1 N, a k : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hsum, Complex.norm_real]
  exact hN

/-- Where `LSeriesSummable a s`, the limit of `partialDirichletSum a N s` as `N → ∞` agrees with
Mathlib's `LSeries a s`. -/
theorem eq_LSeries_of_tendsto_partialDirichletSum {a : ℕ → ℂ} {s c : ℂ}
    (hs : LSeriesSummable a s)
    (ht : Tendsto (fun N ↦ partialDirichletSum a N s) Filter.atTop (𝓝 c)) :
    c = LSeries a s := by
  have hrange : Tendsto (fun N ↦ ∑ n ∈ Finset.range (N + 1), LSeries.term a s n)
      Filter.atTop (𝓝 (LSeries a s)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have ht' : Tendsto (fun N ↦ ∑ n ∈ Finset.range (N + 1), LSeries.term a s n)
      Filter.atTop (𝓝 c) := by
    simpa only [partialDirichletSum_eq_sum_range_term] using ht
  exact tendsto_nhds_unique ht' hrange

/-- On `{s : ℂ | r < s.re}`, if `LSeriesSummable a s` holds everywhere and coefficient partial
sums are `O(N ^ r)`, then `LSeries a` is complex-analytic on `{s : ℂ | r < s.re}`. -/
theorem exists_analyticOnNhd_eqOn_LSeries_of_isBigO {a : ℕ → ℂ} {r : ℝ}
    (hO : (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, a k) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ r)
    (hsum : ∀ s : ℂ, r < s.re → LSeriesSummable a s) :
    AnalyticOnNhd ℂ (LSeries a) {s : ℂ | r < s.re} := by
  obtain ⟨f, -, hpt, hgan⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO
  refine hgan.congr (isOpen_lt continuous_const Complex.continuous_re) fun s hs ↦ ?_
  exact eq_LSeries_of_tendsto_partialDirichletSum (hsum s hs) (hpt s hs)

/-- Application to the Riemann zeta function: the partial sums `∑ n ∈ Finset.Icc 1 N, 1 / n ^ s`
converge locally uniformly on `{s : ℂ | 1 < s.re}` to `riemannZeta s`, and `riemannZeta` is
complex-analytic on `{s : ℂ | 1 < s.re}`. -/
theorem riemannZeta_tendsto_and_analyticOnNhd :
    (∀ K ⊆ {s : ℂ | 1 < s.re}, IsCompact K →
      TendstoUniformlyOn (partialDirichletSum fun _ ↦ (1 : ℂ)) riemannZeta Filter.atTop K) ∧
    (∀ s : ℂ, 1 < s.re →
      Tendsto (fun N ↦ partialDirichletSum (fun _ ↦ (1 : ℂ)) N s) Filter.atTop
        (𝓝 (riemannZeta s))) ∧
    AnalyticOnNhd ℂ riemannZeta {s : ℂ | 1 < s.re} := by
  have hO : (fun N : ℕ ↦ ∑ _k ∈ Finset.Icc 1 N, (1 : ℂ)) =O[Filter.atTop]
      fun N : ℕ ↦ (N : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun N ↦ ?_)
    simp [Nat.card_Icc]
  obtain ⟨f, hunif, hpt, hgan⟩ := dirichletSeries_tendsto_and_analyticOnNhd hO
  have hfeq : Set.EqOn f riemannZeta {s : ℂ | 1 < s.re} := by
    intro s hs
    have hsum : LSeriesSummable (fun _ ↦ (1 : ℂ)) s := by
      change LSeriesSummable (1 : ℕ → ℂ) s
      rw [LSeriesSummable_one_iff]
      exact hs
    rw [eq_LSeries_of_tendsto_partialDirichletSum hsum (hpt s hs)]
    change LSeries (1 : ℕ → ℂ) s = riemannZeta s
    exact LSeries_one_eq_riemannZeta hs
  refine ⟨fun K hKΩ hK ↦ (hunif K hKΩ hK).congr_right fun s hsK ↦ hfeq (hKΩ hsK), ?_, ?_⟩
  · intro s hs
    rw [← hfeq hs]
    exact hpt s hs
  · exact hgan.congr (isOpen_lt continuous_const Complex.continuous_re)
      fun s hs ↦ hfeq hs

end Papers.arxiv_2307_12175

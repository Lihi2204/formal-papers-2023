module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Gutiérrez, Adrián Canella-Ortiz,
   Carlos Pérez-Espigares, "Finding the effective dynamics to make rare events typical in
   chaotic maps", arXiv:2304.13754 (v3), https://arxiv.org/abs/2304.13754v3, DOI:
   https://doi.org/10.1103/PhysRevLett.131.227201. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IntervalMap.TentLogistic
public import Papers.arxiv_2304_13754.FrobeniusPerron
public import Papers.arxiv_2304_13754.LargeDeviationRate
public import Papers.arxiv_2304_13754.LogisticLyapunovScgf
public import Papers.arxiv_2304_13754.LogisticPeriodTwo
public import TauCeti.Probability.Distributions.Arcsine.PDF

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Full Logistic Map: Trajectory Lyapunov SCGF Convergence and Critical MGF Divergence

Formalizes the dynamical-phase-transition (DPT) trajectory convergence and critical-point MGF
divergence for the finite-time Lyapunov exponent `logisticLyapunovObs` of
`Dynamics.fullLogisticMap` from Ricardo Gutiérrez, Adrián Canella-Ortiz, and Carlos
Pérez-Espigares, *Finding the effective dynamics to make rare events typical in chaotic maps*
(`arXiv:2304.13754v3`), under standard Lean axioms:

1. **Exact Ulam–von Neumann trigonometric representation**: Maps finite-horizon Lebesgue partition
   sums to trigonometric integrals
   $\frac{\pi}{2} 2^{-s N} \int_0^1 \sin(\pi u)^{s + 1} |\sin(2^N \pi u)|^{-s}\, du$ via Viète's
   product formula.
2. **Convergent trajectory SCGF for $s < 1$ (`tendsto_scgf_fullLogisticMap_lyapunov`)**:
   Establishes $N^{-1} \log Z_N(s) \to \mathrm{logisticLyapunovScgf}(s)$ on $[0, 1]$ with uniform
   Lebesgue initial density for every $s < 1$, capturing the kink at $s_0 = -2$ from the
   $x \approx 0$ boundary layer.
3. **Critical-point MGF divergence for $s \ge 1$
   (`lintegral_tiltedPathWeight_fullLogisticMap_eq_top_of_one_le`)**: Proves that for all
   $s \ge 1$ and $N \ge 1$, the trajectory MGF diverges to $+\infty$ both on $[0, 1]$ under
   Lebesgue measure and under the invariant `TauCeti.Probability.arcsineMeasure`.

## Main declarations

* `Papers.arxiv_2304_13754.tendsto_scgf_fullLogisticMap_lyapunov`
* `Papers.arxiv_2304_13754.lintegral_tiltedPathWeight_fullLogisticMap_eq_top_of_one_le`

## Source correspondence

* Main text line 125 and Fig. 3 in
  `LDs_chaotic_arXiv_vdef.tex` (`arXiv:2304.13754v3`).

## Formalization Notes

* Main text line 125 and Fig. 3 state and plot $\theta(s) = -s \ln 2$ for all $s \ge -2$
  without an upper cutoff on $s$. By `lintegral_tiltedPathWeight_fullLogisticMap_eq_top_of_one_le`,
  for every $s \ge 1$ and $N \ge 1$ the trajectory MGF $Z_N(s)$ diverges to $+\infty$ near the
  critical preimages of $x = 1/2$ both against Lebesgue measure on $[0, 1]$ and against
  `TauCeti.Probability.arcsineMeasure`, so asymptotic `scgf` convergence holds strictly on
  $s < 1$ (`tendsto_scgf_fullLogisticMap_lyapunov`).
-/

public section

namespace Papers.arxiv_2304_13754

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section LogisticLyapunovDPT

private lemma sin_pi_ge_two_mul {t : ℝ} (ht0 : 0 ≤ t) (ht2 : t ≤ 1 / 2) :
    2 * t ≤ Real.sin (Real.pi * t) := by
  linarith [Real.mul_le_sin (mul_nonneg Real.pi_pos.le ht0) (by nlinarith [Real.pi_pos, ht2]),
    show 2 * t = 2 / Real.pi * (Real.pi * t) by field_simp [Real.pi_ne_zero]]

private lemma sin_pi_pos_of_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.sin (Real.pi * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (by nlinarith [Real.pi_pos, hu.2])

private lemma sin_pi_ge_half_of_Icc {t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    (1 / 2 : ℝ) ≤ Real.sin (Real.pi * t) := by
  rcases le_total t (1 / 2) with ht2 | ht2
  · linarith [sin_pi_ge_two_mul (by linarith [ht.1]) ht2, ht.1]
  · rw [← Real.sin_pi_sub, show Real.pi - Real.pi * t = Real.pi * (1 - t) by ring]
    linarith [sin_pi_ge_two_mul (by linarith [ht.2] : 0 ≤ 1 - t) (by linarith), ht.2]

private lemma fullLogisticMap_iterate_ulam (u : ℝ) (k : ℕ) :
    (Dynamics.fullLogisticMap^[k]) (Dynamics.ulamVonNeumannMap u) =
      Real.sin ((2 : ℝ) ^ k * Real.pi * u / 2) ^ 2 := by
  induction k with
  | zero => simp [Dynamics.ulamVonNeumannMap_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, Dynamics.fullLogisticMap_apply,
      show (2 : ℝ) ^ (k + 1) * Real.pi * u / 2 = 2 * ((2 : ℝ) ^ k * Real.pi * u / 2) by ring,
      Real.sin_two_mul]
    linear_combination -4 * Real.sin ((2 : ℝ) ^ k * Real.pi * u / 2) ^ 2 *
      Real.sin_sq_add_cos_sq ((2 : ℝ) ^ k * Real.pi * u / 2)

private lemma tiltedPathWeight_ulamVonNeumannMap_eq {s : ℝ} {N : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) (hsinN : Real.sin ((2 : ℝ) ^ N * Real.pi * u) ≠ 0) :
    tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N
        (Dynamics.ulamVonNeumannMap u) =
      (2 : ℝ) ^ (-s * (N : ℝ)) * Real.sin (Real.pi * u) ^ s *
        |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ (-s) := by
  have hcos : ∀ k, 1 - 2 * (Dynamics.fullLogisticMap^[k]) (Dynamics.ulamVonNeumannMap u) =
      Real.cos ((2 : ℝ) ^ k * Real.pi * u) := fun k ↦ by
    rw [fullLogisticMap_iterate_ulam]
    let θ := (2 : ℝ) ^ k * Real.pi * u / 2
    change 1 - 2 * Real.sin θ ^ 2 = Real.cos ((2 : ℝ) ^ k * Real.pi * u)
    rw [show (2 : ℝ) ^ k * Real.pi * u = 2 * θ by dsimp [θ]; ring, Real.cos_two_mul]
    linear_combination -2 * Real.sin_sq_add_cos_sq θ
  have hviete : ∀ n, (2 : ℝ) ^ n * Real.sin ((2 : ℝ) ^ n * Real.pi * u) = Real.sin (Real.pi * u) *
      ∏ k ∈ Finset.range n, (4 * Real.cos ((2 : ℝ) ^ k * Real.pi * u)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih,
        show (2 : ℝ) ^ (n + 1) * Real.pi * u = 2 * ((2 : ℝ) ^ n * Real.pi * u) by ring,
        Real.sin_two_mul, pow_succ]; ring
  have hs := sin_pi_pos_of_Ioo hu; have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have hv := hviete N; have habsN := abs_pos.mpr hsinN
  have hpne : (∏ k ∈ Finset.range N, (4 * Real.cos ((2 : ℝ) ^ k * Real.pi * u))) ≠ 0 :=
    fun h0 ↦ mul_ne_zero h2N.ne' hsinN (by rw [hv, h0, mul_zero])
  have hpabs : ∏ k ∈ Finset.range N, |4 * Real.cos ((2 : ℝ) ^ k * Real.pi * u)| =
      (2 : ℝ) ^ N * |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| / Real.sin (Real.pi * u) := by
    rw [← Finset.abs_prod]; have ha := congr_arg abs hv
    rw [abs_mul, abs_of_pos h2N, abs_mul, abs_of_pos hs] at ha
    exact (eq_div_iff hs.ne').mpr (by linarith)
  rw [tiltedPathWeight_apply, show ∑ k ∈ Finset.range N,
      logisticLyapunovObs ((Dynamics.fullLogisticMap^[k]) (Dynamics.ulamVonNeumannMap u)) =
      Real.log ((2 : ℝ) ^ N * |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| / Real.sin (Real.pi * u)) by
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [logisticLyapunovObs_apply, hcos k],
      ← Real.log_prod fun k hk ↦ abs_ne_zero.mpr (Finset.prod_ne_zero_iff.mp hpne k hk), hpabs],
    mul_comm (-s), ← Real.rpow_def_of_pos (div_pos (mul_pos h2N habsN) hs),
    Real.div_rpow (mul_pos h2N habsN).le hs.le, Real.mul_rpow h2N.le habsN.le, div_eq_mul_inv,
    ← Real.rpow_neg hs.le, neg_neg, ← Real.rpow_natCast 2 N, ← Real.rpow_mul zero_le_two,
    show (N : ℝ) * -s = -s * (N : ℝ) by ring]; ring

private noncomputable def lyapunovTrigIntegrand (s : ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  Real.sin (Real.pi * u) ^ (s + 1) * |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ (-s)

private lemma lyapunovTrigIntegrand_nonneg {s : ℝ} {N : ℕ} {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ lyapunovTrigIntegrand s N u :=
  mul_nonneg (Real.rpow_nonneg (Real.sin_nonneg_of_mem_Icc
    ⟨mul_nonneg Real.pi_pos.le hu.1, by nlinarith [Real.pi_pos, hu.2]⟩) _)
    (Real.rpow_nonneg (abs_nonneg _) _)

private lemma hasDerivAt_ulamVonNeumannMap (u : ℝ) :
    HasDerivAt Dynamics.ulamVonNeumannMap ((Real.pi / 2) * Real.sin (Real.pi * u)) u := by
  have h : HasDerivAt (fun x ↦ (1 - Real.cos (Real.pi * x)) / 2)
      ((Real.pi / 2) * Real.sin (Real.pi * u)) u :=
    ((((Real.hasDerivAt_cos (Real.pi * u)).comp u (by
      simpa using (hasDerivAt_id u).const_mul Real.pi)).const_sub 1).div_const 2).congr_deriv
      (by ring)
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall
    Dynamics.ulamVonNeumannMap_eq_one_sub_cos)

private lemma partitionFn_fullLogisticMap_eq_trig_integral (s : ℝ) (N : ℕ) :
    partitionFn Dynamics.fullLogisticMap (volume.restrict (Set.Icc (0 : ℝ) 1))
        logisticLyapunovObs (fun _ ↦ 1) s N =
      (Real.pi / 2) * (2 : ℝ) ^ (-s * (N : ℝ)) *
        ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u := by
  have hsubst := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (g := tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N)
    Dynamics.continuous_ulamVonNeumannMap.continuousOn (fun u _ ↦ hasDerivAt_ulamVonNeumannMap u)
    fun u hu ↦ by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hu
      exact mul_nonneg (half_pos Real.pi_pos).le (sin_pi_pos_of_Ioo hu).le
  rw [Dynamics.ulamVonNeumannMap_zero, Dynamics.ulamVonNeumannMap_one] at hsubst
  rw [partitionFn_def]; simp only [mul_one, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le zero_le_one]
  change ∫ x in (0 : ℝ)..1, _ = _; rw [← hsubst, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_ae ?_
  have hzero : volume {u : ℝ | Real.sin ((2 : ℝ) ^ N * Real.pi * u) = 0} = 0 :=
    Set.Countable.measure_zero ((Set.countable_iUnion fun n : ℤ ↦
      Set.countable_singleton ((n : ℝ) / (2 : ℝ) ^ N)).mono fun u hu ↦ by
        obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.mp hu
        exact Set.mem_iUnion.mpr ⟨n, Set.mem_singleton_iff.mpr (eq_div_of_mul_eq (by positivity)
          (mul_right_cancel₀ Real.pi_ne_zero (by linarith)))⟩) volume
  filter_upwards [(ae_iff.mpr (by simpa [not_not] using hzero) :
      ∀ᵐ u : ℝ, Real.sin ((2 : ℝ) ^ N * Real.pi * u) ≠ 0),
    (ae_iff.mpr (by simp) : ∀ᵐ u : ℝ, u ≠ 1)] with u hsinN hu1 hu_mem
  rw [uIoc_of_le zero_le_one, mem_Ioc] at hu_mem
  have hu : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu_mem.1, lt_of_le_of_ne hu_mem.2 hu1⟩
  dsimp only [Function.comp_apply, lyapunovTrigIntegrand]
  rw [tiltedPathWeight_ulamVonNeumannMap_eq hu hsinN,
    Real.rpow_add_one (sin_pi_pos_of_Ioo hu).ne' s]; ring

private lemma abs_sin_sub_nat_mul_pi (x : ℝ) (k : ℕ) :
    |Real.sin (x - (k : ℝ) * Real.pi)| = |Real.sin x| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show x - ((k + 1 : ℕ) : ℝ) * Real.pi = (x - (k : ℝ) * Real.pi) - Real.pi by
      push_cast; ring, Real.sin_sub_pi, abs_neg, ih]

private lemma intervalIntegrable_abs_sin_pi_rpow {p : ℝ} (hp : -1 < p) :
    IntervalIntegrable (fun t : ℝ ↦ |Real.sin (Real.pi * t)| ^ p) volume 0 1 := by
  let h : ℝ → ℝ := fun t ↦ |Real.sin (Real.pi * t)| ^ p
  have hm : Measurable h :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.measurable).pow_const p
  have hleft : IntervalIntegrable h volume 0 (1 / 2) := by
    rcases le_or_gt 0 p with hp0 | hp0
    · exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t ↦ by
          dsimp only [h]; rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
          exact Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) hp0)
    · refine ((intervalIntegral.intervalIntegrable_rpow' hp).const_mul ((2 : ℝ) ^ p)).mono_fun'
        hm.aestronglyMeasurable ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have h2t := sin_pi_ge_two_mul ht.1.le ht.2; dsimp only [h]
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p),
        abs_of_pos ((mul_pos zero_lt_two ht.1).trans_le h2t), ← Real.mul_rpow zero_le_two ht.1.le]
      exact Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two ht.1) h2t hp0.le
  have hsub := hleft.comp_sub_left 1
  simp only [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hsub
  refine hleft.trans ?_
  rw [show h = fun t ↦ h (1 - t) from funext fun t ↦ by
    simp only [h, show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub]]
  exact hsub.symm

private lemma dyadic_sum_abs_sin_rpow {p : ℝ} (hp : -1 < p) (N m k : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ p) volume
        ((m : ℝ) / (2 : ℝ) ^ N) (((m + k : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
      (∫ u in ((m : ℝ) / (2 : ℝ) ^ N)..(((m + k : ℕ) : ℝ) / (2 : ℝ) ^ N),
          |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ p) =
        (k : ℝ) * ((2 : ℝ) ^ N)⁻¹ * ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ p := by
  let h : ℝ → ℝ := fun t ↦ |Real.sin (Real.pi * t)| ^ p; have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  have hstep : ∀ j : ℕ, IntervalIntegrable (fun u : ℝ ↦ |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ p)
        volume ((j : ℝ) / (2 : ℝ) ^ N) (((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N) ∧
      (∫ u in ((j : ℝ) / (2 : ℝ) ^ N)..(((j + 1 : ℕ) : ℝ) / (2 : ℝ) ^ N),
          |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ p) = ((2 : ℝ) ^ N)⁻¹ * ∫ t in (0 : ℝ)..1, h t :=
    fun j ↦ by
      have hshift : IntervalIntegrable (fun v ↦ h (v - (j : ℝ))) volume
          (j : ℝ) ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one, zero_add, add_comm] using
          (intervalIntegrable_abs_sin_pi_rpow hp).comp_sub_right (j : ℝ)
      rw [show (fun u : ℝ ↦ |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ p) =
          fun u ↦ h ((2 : ℝ) ^ N * u - (j : ℝ)) from funext fun u ↦ by
        dsimp [h]; rw [show Real.pi * ((2 : ℝ) ^ N * u - (j : ℝ)) =
          (2 : ℝ) ^ N * Real.pi * u - (j : ℝ) * Real.pi by ring, abs_sin_sub_nat_mul_pi]]
      refine ⟨hshift.comp_mul_left (c := (2 : ℝ) ^ N), ?_⟩
      rw [intervalIntegral.integral_comp_mul_left (f := fun v ↦ h (v - (j : ℝ))) h2N]
      simp only [mul_div_cancel₀ _ h2N, smul_eq_mul,
        intervalIntegral.integral_comp_sub_right h (j : ℝ), sub_self,
        show (((j + 1 : ℕ) : ℝ) - (j : ℝ)) = 1 by push_cast; ring]
  induction k with
  | zero => simp
  | succ k ih =>
    have hs := hstep (m + k); rw [show m + (k + 1) = m + k + 1 by omega]
    exact ⟨ih.1.trans hs.1, by
      rw [← intervalIntegral.integral_add_adjacent_intervals ih.1 hs.1, ih.2, hs.2]; push_cast
      ring⟩

private lemma lyapunovTrigIntegrand_one_sub (s : ℝ) (N : ℕ) (u : ℝ) :
    lyapunovTrigIntegrand s N (1 - u) = lyapunovTrigIntegrand s N u := by
  dsimp only [lyapunovTrigIntegrand]
  rw [show Real.pi * (1 - u) = Real.pi - Real.pi * u by ring, Real.sin_pi_sub,
    show (2 : ℝ) ^ N * Real.pi * (1 - u) =
      -((2 : ℝ) ^ N * Real.pi * u - ((2 ^ N : ℕ) : ℝ) * Real.pi) by push_cast; ring,
    Real.sin_neg, abs_neg, abs_sin_sub_nat_mul_pi]

private lemma lyapunovTrigIntegrand_le_of_le_half {s : ℝ} (hs : s ≤ -1) (N : ℕ) {u : ℝ}
    (hu0 : 0 < u) (hu2 : u ≤ 1 / 2) :
    lyapunovTrigIntegrand s N u ≤ 2 ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi) ^ (-s) * u := by
  have h1 := Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two hu0) (sin_pi_ge_two_mul hu0.le hu2)
    (by linarith : s + 1 ≤ 0)
  have h2 := Real.rpow_le_rpow (abs_nonneg _)
    (Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity : 0 < (2 : ℝ) ^ N * Real.pi * u)))
    (by linarith : 0 ≤ -s)
  calc lyapunovTrigIntegrand s N u
      ≤ (2 * u) ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi * u) ^ (-s) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
    _ = 2 ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi) ^ (-s) * (u ^ (s + 1) * u ^ (-s)) := by
        rw [Real.mul_rpow zero_le_two hu0.le, Real.mul_rpow (by positivity) hu0.le]; ring
    _ = 2 ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi) ^ (-s) * u := by
        rw [← Real.rpow_add hu0, show s + 1 + -s = 1 by ring, Real.rpow_one]

private lemma intervalIntegrable_lyapunovTrigIntegrand {s : ℝ} (hs : s < 1) (N : ℕ) :
    IntervalIntegrable (lyapunovTrigIntegrand s N) volume 0 1 := by
  have hm : Measurable (lyapunovTrigIntegrand s N) :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.pow_const
      (s + 1)).mul (((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).abs.measurable).pow_const (-s))
  have hae : ∀ᵐ u ∂volume.restrict (Set.uIoc (0 : ℝ) 1), u ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  rcases lt_or_ge 0 s with hs0 | hs0
  · have hdom := (dyadic_sum_abs_sin_rpow (p := -s) (by linarith) N 0 (2 ^ N)).1
    simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_pow, Nat.cast_ofNat,
      div_self (by positivity : (2 : ℝ) ^ N ≠ 0)] at hdom
    refine hdom.mono_fun' hm.aestronglyMeasurable (hae.mono fun u hu ↦ ?_)
    dsimp only; rw [Real.norm_of_nonneg (lyapunovTrigIntegrand_nonneg ⟨hu.1.le, hu.2.le⟩)]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_le_one (sin_pi_pos_of_Ioo hu).le (Real.sin_le_one _) (by linarith))
  · rcases lt_or_ge (-2) s with hs2 | hs2
    · refine (intervalIntegrable_abs_sin_pi_rpow (p := s + 1) (by linarith)).mono_fun'
        hm.aestronglyMeasurable (hae.mono fun u hu ↦ ?_)
      have hsp := sin_pi_pos_of_Ioo hu; dsimp only [lyapunovTrigIntegrand]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hsp.le _)
          (Real.rpow_nonneg (abs_nonneg _) _)), abs_of_pos hsp]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hsp.le _)
        (Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) (by linarith))
    · refine (intervalIntegrable_const
        (c := 2 ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi) ^ (-s))).mono_fun'
        hm.aestronglyMeasurable (hae.mono fun u hu ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (lyapunovTrigIntegrand_nonneg ⟨hu.1.le, hu.2.le⟩)]
      rcases le_or_gt u (1 / 2) with hu2 | hu2
      · exact (lyapunovTrigIntegrand_le_of_le_half (by linarith) N hu.1 hu2).trans
          (mul_le_of_le_one_right (by positivity) hu.2.le)
      · rw [← lyapunovTrigIntegrand_one_sub]
        exact (lyapunovTrigIntegrand_le_of_le_half (by linarith) N (by linarith [hu.2])
          (by linarith)).trans (mul_le_of_le_one_right (by positivity) (by linarith [hu.1]))

private lemma half_rpow_le_sin_rpow {p t : ℝ} (ht : t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)) :
    min ((1 / 2 : ℝ) ^ p) 1 ≤ Real.sin (Real.pi * t) ^ p := by
  have hge := sin_pi_ge_half_of_Icc ht
  rcases le_or_gt 0 p with hp0 | hp0
  · exact (min_le_left _ _).trans (Real.rpow_le_rpow (by norm_num) hge hp0)
  · exact (min_le_right _ _).trans (by
      simpa using Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hge)
        (Real.sin_le_one (Real.pi * t)) hp0.le)

private lemma integral_abs_sin_pi_rpow_pos {p : ℝ} (hp : -1 < p) :
    0 < ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ p := by
  have hint := intervalIntegrable_abs_sin_pi_rpow hp
  have hsub := intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1)
    (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p) hint
  have hm := intervalIntegral.integral_mono_on (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (intervalIntegrable_const (c := min ((1 / 2 : ℝ) ^ p) 1))
    (hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))) fun t ht ↦ by
      rw [abs_of_pos (lt_of_lt_of_le (by norm_num) (sin_pi_ge_half_of_Icc ht))]
      exact half_rpow_le_sin_rpow ht
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4 - 1 / 4)
    (lt_min (by positivity : 0 < (1 / 2 : ℝ) ^ p) zero_lt_one)]

private lemma lyapunovTrigIntegrand_bounds_mid {s : ℝ} (hs1 : -2 < s) (hs2 : s < 1) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 2 ≤ N →
      c₁ ≤ ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u ∧
        ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u ≤ c₂ := by
  have hI := integral_abs_sin_pi_rpow_pos (p := -s) (by linarith)
  let c0 : ℝ := min ((1 / 2 : ℝ) ^ (s + 1)) 1
  have hupper : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u ≤ C := by
    rcases lt_or_ge 0 s with hs0 | hs0
    · refine ⟨∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ (-s), hI, fun N _ ↦ ?_⟩
      have hd := dyadic_sum_abs_sin_rpow (p := -s) (by linarith) N 0 (2 ^ N)
      simp only [Nat.cast_zero, zero_div, zero_add, Nat.cast_pow, Nat.cast_ofNat,
        div_self (by positivity : (2 : ℝ) ^ N ≠ 0),
        mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ N ≠ 0), one_mul] at hd
      rw [← hd.2]
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        (intervalIntegrable_lyapunovTrigIntegrand hs2 N) hd.1 ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ mul_le_of_le_one_left
        (Real.rpow_nonneg (abs_nonneg _) _)
        (Real.rpow_le_one (sin_pi_pos_of_Ioo hu).le (Real.sin_le_one _) (by linarith))
    · refine ⟨∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ (s + 1),
        integral_abs_sin_pi_rpow_pos (by linarith), fun N _ ↦ ?_⟩
      refine intervalIntegral.integral_mono_ae_restrict zero_le_one
        (intervalIntegrable_lyapunovTrigIntegrand hs2 N)
        (intervalIntegrable_abs_sin_pi_rpow (by linarith)) ?_
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hsp := sin_pi_pos_of_Ioo hu; dsimp only [lyapunovTrigIntegrand]; rw [abs_of_pos hsp]
      exact mul_le_of_le_one_right (Real.rpow_nonneg hsp.le _)
        (Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) (by linarith))
  obtain ⟨C, hC_pos, hC⟩ := hupper
  refine ⟨(1 / 2) * c0 * ∫ t in (0 : ℝ)..1, |Real.sin (Real.pi * t)| ^ (-s), C,
    by positivity, hC_pos, fun N hN ↦ ⟨?_, hC N hN⟩⟩
  have hsub := intervalIntegral.integral_mono_interval (by norm_num : (0 : ℝ) ≤ 1 / 4)
    (by norm_num) (by norm_num : (3 / 4 : ℝ) ≤ 1) ((ae_restrict_mem measurableSet_Ioc).mono fun _
      hu ↦ lyapunovTrigIntegrand_nonneg ⟨hu.1.le, hu.2⟩) (intervalIntegrable_lyapunovTrigIntegrand
      hs2 N)
  let m : ℕ := 2 ^ (N - 2); have h2N : (2 : ℝ) ^ N ≠ 0 := by positivity
  have h4m : (4 : ℝ) * (m : ℝ) = (2 : ℝ) ^ N := by
    exact_mod_cast (by dsimp [m]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_add,
      Nat.add_sub_of_le hN] : 4 * m = 2 ^ N)
  have hd := dyadic_sum_abs_sin_rpow (p := -s) (by linarith) N m (2 * m)
  rw [show (m : ℝ) / (2 : ℝ) ^ N = 1 / 4 by field_simp [h2N]; linarith,
    show ((m + 2 * m : ℕ) : ℝ) / (2 : ℝ) ^ N = 3 / 4 by push_cast; field_simp [h2N]; linarith] at hd
  have hm := intervalIntegral.integral_mono_on (by norm_num) (hd.1.const_mul c0)
    ((intervalIntegrable_lyapunovTrigIntegrand hs2 N).mono_set
      (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))) fun u hu ↦
    mul_le_mul_of_nonneg_right (half_rpow_le_sin_rpow hu) (Real.rpow_nonneg (abs_nonneg _) _)
  rw [intervalIntegral.integral_const_mul, hd.2,
    show ((2 * m : ℕ) : ℝ) * ((2 : ℝ) ^ N)⁻¹ = 1 / 2 by push_cast; field_simp [h2N]; linarith] at hm
  linarith

private lemma lyapunovTrigIntegrand_bounds_low {s : ℝ} (hs : s ≤ -2) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ N : ℕ, 2 ≤ N →
      c₁ * ((2 : ℝ) ^ N) ^ (-(s + 2)) ≤ ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u ∧
        ∫ u in (0 : ℝ)..1, lyapunovTrigIntegrand s N u ≤
          c₂ * (N : ℝ) * ((2 : ℝ) ^ N) ^ (-(s + 2)) := by
  let tail : ℝ := if s < -2 then 2 ^ (-(s + 2)) / (-(s + 2)) else Real.log 2
  have htail : 0 ≤ tail := by
    dsimp [tail]; split_ifs with hlt
    · exact div_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith)
    · exact (Real.log_pos one_lt_two).le
  refine ⟨(1 / 2) * Real.pi ^ (s + 1) * (1 / 2 : ℝ) ^ (-s),
    2 * (2 ^ (s + 1) * Real.pi ^ (-s) / 4 + 2 ^ (s + 1) * tail), by positivity,
    by have := mul_nonneg (Real.rpow_nonneg zero_le_two (s + 1)) htail
       linarith [(by positivity : 0 < (2 : ℝ) ^ (s + 1) * Real.pi ^ (-s) / 4)], fun N hN ↦ ?_⟩
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  have h2N_ge : (1 : ℝ) ≤ (2 : ℝ) ^ N := one_le_pow₀ one_le_two
  have hint := intervalIntegrable_lyapunovTrigIntegrand (by linarith : s < 1) N
  refine ⟨?_, ?_⟩
  · let a := 1 / (4 * (2 : ℝ) ^ N); let b := 3 / (4 * (2 : ℝ) ^ N)
    have hab : a ≤ b := by dsimp [a, b]; gcongr; norm_num
    have hb1 : b ≤ 1 := by dsimp [b]; rw [div_le_one (by positivity)]; linarith
    have hsub := intervalIntegral.integral_mono_interval (by positivity : (0 : ℝ) ≤ a) hab hb1
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hu ↦
        lyapunovTrigIntegrand_nonneg ⟨hu.1.le, hu.2⟩) hint
    have hm := intervalIntegral.integral_mono_on hab
      (intervalIntegrable_const (c := (Real.pi / (2 : ℝ) ^ N) ^ (s + 1) * (1 / 2 : ℝ) ^ (-s)))
      (hint.mono_set (Set.uIcc_subset_uIcc
        ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ⟨by positivity, hab.trans hb1⟩)
        ((Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ⟨by positivity, hb1⟩)))
      fun u hu ↦ by
      have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by positivity) hu.1,
        lt_of_le_of_lt hu.2 (by dsimp [b]; rw [div_lt_one (by positivity)]; linarith)⟩
      have hsp := sin_pi_pos_of_Ioo hu_Ioo
      have h1 := (Real.abs_sin_le_abs (x := Real.pi * u)).trans_eq
        (abs_of_pos (mul_pos Real.pi_pos hu_Ioo.1))
      rw [abs_of_pos hsp] at h1
      have h2 : u ≤ 1 / (2 : ℝ) ^ N :=
        hu.2.trans (by dsimp [b]; rw [div_le_div_iff₀ (by positivity) h2N]; linarith)
      have ht : (2 : ℝ) ^ N * u ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
        ⟨by have := mul_le_mul_of_nonneg_left hu.1 h2N.le
            dsimp [a] at this; field_simp [h2N.ne'] at this ⊢; linarith,
         by have := mul_le_mul_of_nonneg_left hu.2 h2N.le
            dsimp [b] at this; field_simp [h2N.ne'] at this ⊢; linarith⟩
      exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hsp (h1.trans ((mul_le_mul_of_nonneg_left
          h2 Real.pi_pos.le).trans_eq (by ring))) (by linarith))
        (Real.rpow_le_rpow (by norm_num) (by
          rw [show (2 : ℝ) ^ N * Real.pi * u = Real.pi * ((2 : ℝ) ^ N * u) by ring]
          exact (sin_pi_ge_half_of_Icc ht).trans (le_abs_self _)) (by linarith))
        (by positivity) (Real.rpow_nonneg hsp.le _)
    rw [intervalIntegral.integral_const, smul_eq_mul, Real.div_rpow Real.pi_pos.le h2N.le,
      div_eq_mul_inv (Real.pi ^ (s + 1)), ← Real.rpow_neg h2N.le,
      show b - a = (1 / 2) * ((2 : ℝ) ^ N)⁻¹ by dsimp [a, b]; field_simp [h2N.ne']; ring,
      ← Real.rpow_neg_one] at hm
    have hpow : ((2 : ℝ) ^ N) ^ (-1 : ℝ) * ((2 : ℝ) ^ N) ^ (-(s + 1)) =
        ((2 : ℝ) ^ N) ^ (-(s + 2)) := by rw [← Real.rpow_add h2N]; congr 1; ring
    linarith [show (1 / 2) * ((2 : ℝ) ^ N) ^ (-1 : ℝ) *
        (Real.pi ^ (s + 1) * ((2 : ℝ) ^ N) ^ (-(s + 1)) * (1 / 2 : ℝ) ^ (-s)) =
        (1 / 2 * Real.pi ^ (s + 1) * (1 / 2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ N) ^ (-(s + 2)) by
      linear_combination (1 / 2 * Real.pi ^ (s + 1) * (1 / 2 : ℝ) ^ (-s)) * hpow]
  · let δ := 1 / (2 * (2 : ℝ) ^ N); have hδ : 0 < δ := by positivity
    have hδ_half : δ ≤ 1 / 2 := by
      dsimp [δ]; rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hL := hint.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num) :
      Set.uIcc (0 : ℝ) (1 / 2) ⊆ Set.uIcc 0 1)
    have hδ_u : δ ∈ Set.uIcc (0 : ℝ) (1 / 2) :=
      (Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)).symm ▸ ⟨hδ.le, hδ_half⟩
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hp1 : ∫ u in (0 : ℝ)..δ, lyapunovTrigIntegrand s N u ≤
        (2 ^ (s + 1) * Real.pi ^ (-s) / 4) * (N : ℝ) * ((2 : ℝ) ^ N) ^ (-(s + 2)) := by
      have hm := intervalIntegral.integral_mono_ae_restrict hδ.le
        (hL.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hδ_u))
        (intervalIntegrable_const (c := 2 ^ (s + 1) * ((2 : ℝ) ^ N * Real.pi) ^ (-s) * δ))
        (by rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
            exact (ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦
              (lyapunovTrigIntegrand_le_of_le_half (by linarith) N hu.1 (hu.2.le.trans
                hδ_half)).trans (mul_le_mul_of_nonneg_left hu.2.le (by positivity)))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
        Real.mul_rpow h2N.le Real.pi_pos.le] at hm
      have hpow : ((2 : ℝ) ^ N) ^ (-s) * ((2 : ℝ) ^ N) ^ (-2 : ℝ) =
          ((2 : ℝ) ^ N) ^ (-(s + 2)) := by rw [← Real.rpow_add h2N]; congr 1; ring
      have hδ2 : δ * δ = (1 / 4 : ℝ) * ((2 : ℝ) ^ N) ^ (-2 : ℝ) := by
        dsimp [δ]; rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg h2N.le,
          Real.rpow_natCast]; field_simp [h2N.ne']; ring
      have h1 : δ * (2 ^ (s + 1) * (((2 : ℝ) ^ N) ^ (-s) * Real.pi ^ (-s)) * δ) =
          (2 ^ (s + 1) * Real.pi ^ (-s) / 4) * ((2 : ℝ) ^ N) ^ (-(s + 2)) := by
        linear_combination 2 ^ (s + 1) * Real.pi ^ (-s) * ((2 : ℝ) ^ N) ^ (-s) * hδ2 +
          (2 ^ (s + 1) * Real.pi ^ (-s) / 4) * hpow
      linarith [mul_le_mul_of_nonneg_left hN1
        (by positivity : 0 ≤ (2 ^ (s + 1) * Real.pi ^ (-s) / 4) * ((2 : ℝ) ^ N) ^ (-(s + 2)))]
    have hp2 : ∫ u in δ..(1 / 2), lyapunovTrigIntegrand s N u ≤
        2 ^ (s + 1) * tail * (N : ℝ) * ((2 : ℝ) ^ N) ^ (-(s + 2)) := by
      have hg_cont : ContinuousOn (fun u : ℝ ↦ 2 ^ (s + 1) * u ^ (s + 1))
          (Set.uIcc δ (1 / 2)) := by
        rw [Set.uIcc_of_le hδ_half]
        exact continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun u hu ↦
          Or.inl (lt_of_lt_of_le hδ hu.1).ne')
      have hm := intervalIntegral.integral_mono_on hδ_half
        (hL.mono_set (Set.uIcc_subset_uIcc hδ_u Set.right_mem_uIcc)) hg_cont.intervalIntegrable
        fun u hu ↦ by
          have h2u := sin_pi_ge_two_mul (lt_of_lt_of_le hδ hu.1).le hu.2
          exact (mul_le_of_le_one_right (Real.rpow_nonneg
            (mul_pos zero_lt_two (lt_of_lt_of_le hδ hu.1) |>.trans_le h2u).le _)
            (Real.rpow_le_one (abs_nonneg _) (Real.abs_sin_le_one _) (by linarith))).trans
            ((Real.rpow_le_rpow_of_nonpos (mul_pos zero_lt_two (lt_of_lt_of_le hδ hu.1)) h2u
              (by linarith)).trans_eq (Real.mul_rpow zero_le_two (lt_of_lt_of_le hδ hu.1).le))
      dsimp [tail]; split_ifs with hlt
      · have h0 : (0 : ℝ) ∉ Set.uIcc δ (1 / 2) := fun h ↦ by
          rw [Set.uIcc_of_le hδ_half, Set.mem_Icc] at h; linarith [h.1]
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inr ⟨by linarith, h0⟩)] at hm
        have hden : 0 < -(s + 2) := by linarith
        have hrhs : ((1 / 2 : ℝ) ^ (s + 1 + 1) - δ ^ (s + 1 + 1)) / (s + 1 + 1) ≤
            δ ^ (s + 2) / (-(s + 2)) := by
          rw [show ((1 / 2 : ℝ) ^ (s + 1 + 1) - δ ^ (s + 1 + 1)) / (s + 1 + 1) =
              (δ ^ (s + 2) - (1 / 2 : ℝ) ^ (s + 2)) / (-(s + 2)) by
                rw [show s + 1 + 1 = s + 2 by ring]; field_simp [hden.ne']; ring]
          exact div_le_div_of_nonneg_right
            (by linarith [(by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (s + 2))]) hden.le
        have hδ_pow : δ ^ (s + 2) = 2 ^ (-(s + 2)) * ((2 : ℝ) ^ N) ^ (-(s + 2)) := by
          dsimp [δ]; rw [one_div, Real.inv_rpow (by positivity), Real.mul_rpow zero_le_two h2N.le,
            mul_inv, ← Real.rpow_neg zero_le_two, ← Real.rpow_neg h2N.le]
        have hmul := mul_le_mul_of_nonneg_left hrhs (by positivity : (0 : ℝ) ≤ 2 ^ (s + 1))
        rw [hδ_pow] at hmul
        have h1le := mul_le_mul_of_nonneg_left hN1 (by positivity :
          0 ≤ 2 ^ (s + 1) * (2 ^ (-(s + 2)) / -(s + 2)) * ((2 : ℝ) ^ N) ^ (-(s + 2)))
        exact (hm.trans hmul).trans (Eq.trans_le (by ring) (h1le.trans_eq (by ring)))
      · have hs_eq : s = -2 := le_antisymm hs (not_lt.mp hlt)
        rw [show (fun u : ℝ ↦ (2 : ℝ) ^ (s + 1) * u ^ (s + 1)) = fun u ↦ (2 : ℝ) ^ (s + 1) * u⁻¹
            from funext fun u ↦ by
              rw [hs_eq, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one u],
          intervalIntegral.integral_const_mul, integral_inv_of_pos hδ (by norm_num),
          show (1 / 2 : ℝ) / δ = (2 : ℝ) ^ N by dsimp [δ]; field_simp [h2N.ne'],
          Real.log_pow] at hm
        rw [show ((2 : ℝ) ^ N) ^ (-(s + 2)) = 1 by rw [hs_eq]; norm_num, mul_one]; linarith
    have hsymm : ∫ u in (1 / 2 : ℝ)..1, lyapunovTrigIntegrand s N u =
        ∫ u in (0 : ℝ)..(1 / 2), lyapunovTrigIntegrand s N u := by
      have h := (intervalIntegral.integral_comp_sub_left (f := lyapunovTrigIntegrand s N) 1
        (a := (0 : ℝ)) (b := 1 / 2)).symm
      rw [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
      exact h.trans (intervalIntegral.integral_congr fun u _ ↦ lyapunovTrigIntegrand_one_sub s N u)
    rw [← intervalIntegral.integral_add_adjacent_intervals hL (hint.mono_set (Set.uIcc_subset_uIcc
        (by norm_num) (by norm_num) : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc 0 1)), hsymm,
      ← intervalIntegral.integral_add_adjacent_intervals (hL.mono_set (Set.uIcc_subset_uIcc
        Set.left_mem_uIcc hδ_u)) (hL.mono_set (Set.uIcc_subset_uIcc hδ_u Set.right_mem_uIcc))]
    linarith

private lemma tendsto_inv_log_sandwich {f : ℕ → ℝ} (β : ℝ) {k₁ k₂ α : ℝ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (hα : 0 < α)
    (hlb : ∀ N : ℕ, 2 ≤ N → k₁ * α ^ (N : ℝ) ≤ f N)
    (hub : ∀ N : ℕ, 2 ≤ N → f N ≤ k₂ * (N : ℝ) ^ β * α ^ (N : ℝ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (f N)) atTop (𝓝 (Real.log α)) := by
  have hinv := (tendsto_inv_atTop_zero (𝕜 := ℝ)).comp tendsto_natCast_atTop_atTop
  have hlogN : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (N : ℝ)) atTop (𝓝 0) :=
    ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop).congr fun N ↦ by simp [Function.comp_apply, div_eq_inv_mul]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using (hinv.mul_const (Real.log k₁)).add_const (Real.log α))
    (by simpa using
      ((hinv.mul_const (Real.log k₂)).add (hlogN.const_mul β)).add_const (Real.log α))
    ?_ ?_ <;> filter_upwards [eventually_ge_atTop 2] with N hN <;>
    have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega) <;>
    have hαp := Real.rpow_pos_of_pos hα (N : ℝ)
  · have hlog := Real.log_le_log (mul_pos hk₁ hαp) (hlb N hN)
    rw [Real.log_mul hk₁.ne' hαp.ne', Real.log_rpow hα] at hlog
    exact Eq.trans_le (by field_simp [hNp.ne']) (mul_le_mul_of_nonneg_left hlog (by positivity))
  · have hlog := Real.log_le_log (lt_of_lt_of_le (mul_pos hk₁ hαp) (hlb N hN)) (hub N hN)
    rw [Real.log_mul (mul_pos hk₂ (Real.rpow_pos_of_pos hNp _)).ne' hαp.ne',
      Real.log_mul hk₂.ne' (Real.rpow_pos_of_pos hNp _).ne',
      Real.log_rpow hNp, Real.log_rpow hα] at hlog
    exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by field_simp [hNp.ne'])

/-- Genuine trajectory SCGF convergence for `Dynamics.fullLogisticMap` and `logisticLyapunovObs`
under Lebesgue initial measure on $[0, 1]$ for all $s < 1$. -/
theorem tendsto_scgf_fullLogisticMap_lyapunov {s : ℝ} (hs : s < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn Dynamics.fullLogisticMap
        (volume.restrict (Set.Icc (0 : ℝ) 1)) logisticLyapunovObs (fun _ ↦ 1) s N))
      atTop (𝓝 (logisticLyapunovScgf s)) ∧
      scgf Dynamics.fullLogisticMap (volume.restrict (Set.Icc (0 : ℝ) 1))
        logisticLyapunovObs (fun _ ↦ 1) s = logisticLyapunovScgf s := by
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (partitionFn Dynamics.fullLogisticMap
        (volume.restrict (Set.Icc (0 : ℝ) 1)) logisticLyapunovObs (fun _ ↦ 1) s N))
      atTop (𝓝 (logisticLyapunovScgf s)) := by
    rcases lt_or_ge (-2) s with hmid | hlow
    · obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := lyapunovTrigIntegrand_bounds_mid hmid hs
      rw [logisticLyapunovScgf_of_ge hmid.le, ← Real.log_rpow zero_lt_two]
      refine tendsto_inv_log_sandwich 0 (mul_pos (half_pos Real.pi_pos) hc₁)
        (mul_pos (half_pos Real.pi_pos) hc₂) (Real.rpow_pos_of_pos zero_lt_two _)
        (fun N hN ↦ ?_) (fun N hN ↦ ?_) <;>
        rw [partitionFn_fullLogisticMap_eq_trig_integral, ← Real.rpow_mul zero_le_two]
      · exact Eq.trans_le (by ring) (mul_le_mul_of_nonneg_left (hb N hN).1 (by positivity))
      · exact (mul_le_mul_of_nonneg_left (hb N hN).2 (by positivity)).trans_eq (by simp; ring)
    · obtain ⟨c₁, c₂, hc₁, hc₂, hb⟩ := lyapunovTrigIntegrand_bounds_low hlow
      have hpow : ∀ N : ℕ, (2 : ℝ) ^ (-s * (N : ℝ)) * ((2 : ℝ) ^ N) ^ (-(s + 2)) =
          ((2 : ℝ) ^ (-2 * (s + 1))) ^ (N : ℝ) := fun N ↦ by
        rw [← Real.rpow_natCast 2 N, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_mul zero_le_two]; congr 1; ring
      rw [logisticLyapunovScgf_of_le hlow, ← Real.log_rpow zero_lt_two]
      refine tendsto_inv_log_sandwich 1 (mul_pos (half_pos Real.pi_pos) hc₁)
        (mul_pos (half_pos Real.pi_pos) hc₂) (Real.rpow_pos_of_pos zero_lt_two _)
        (fun N hN ↦ ?_) (fun N hN ↦ ?_) <;> rw [partitionFn_fullLogisticMap_eq_trig_integral]
      · exact Eq.trans_le (by rw [← hpow N]; ring)
          (mul_le_mul_of_nonneg_left (hb N hN).1 (by positivity))
      · exact (mul_le_mul_of_nonneg_left (hb N hN).2 (by positivity)).trans_eq
          (by rw [Real.rpow_one, ← hpow N]; ring)
  rw [scgf_def]; exact ⟨htend, htend.liminf_eq⟩

private lemma inv_two_pow_le_half {N : ℕ} (hN : 1 ≤ N) : ((2 : ℝ) ^ N)⁻¹ ≤ 1 / 2 := by
  rw [one_div, inv_le_inv₀ (by positivity) zero_lt_two]
  exact_mod_cast (Nat.pow_le_pow_right (by norm_num) hN : 2 ^ 1 ≤ 2 ^ N)

private lemma lintegral_tiltedPathWeight_ulam_Ioo_eq_top_of_one_le {s : ℝ} (hs : 1 ≤ s) {N : ℕ}
    (hN : 1 ≤ N) :
    ∫⁻ u in Set.Ioo (((2 : ℝ) ^ N)⁻¹ / 4) (((2 : ℝ) ^ N)⁻¹),
      ENNReal.ofReal (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N
        (Dynamics.ulamVonNeumannMap u)) = ⊤ := by
  have h2N : (0 : ℝ) < (2 : ℝ) ^ N := by positivity
  let u₀ := ((2 : ℝ) ^ N)⁻¹; have hu₀ : 0 < u₀ := inv_pos.mpr h2N
  have hu₀_half : u₀ ≤ 1 / 2 := inv_two_pow_le_half hN
  let δ := min (u₀ / 2) (1 / (Real.pi * (2 : ℝ) ^ N)); have hδ : 0 < δ := by positivity
  let c := (2 : ℝ) ^ (-s * (N : ℝ)) * u₀ ^ s * ((2 : ℝ) ^ N * Real.pi)⁻¹
  have hc : 0 < c := by positivity
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let M := (r : ℝ) / c + 1; let a := u₀ - δ; let b := u₀ - δ * Real.exp (-M)
  have hexp := Real.exp_pos (-M)
  have hab : a < b := by
    have : Real.exp (-M) < 1 := Real.exp_lt_one_iff.mpr
      (by dsimp [M]; linarith [show 0 ≤ (r : ℝ) / c by positivity])
    dsimp [a, b]; nlinarith
  have hb_lt : b < u₀ := by dsimp [b]; linarith [mul_pos hδ hexp]
  have ha_ge : u₀ / 2 ≤ a := by
    dsimp [a]; linarith [min_le_left (u₀ / 2) (1 / (Real.pi * (2 : ℝ) ^ N))]
  have hint_g : ∫ u in Set.Icc a b, c * (u₀ - u)⁻¹ = c * M := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t⁻¹) u₀,
      show u₀ - b = δ * Real.exp (-M) by dsimp [b]; ring, show u₀ - a = δ by dsimp [a]; ring,
      integral_inv_of_pos (mul_pos hδ hexp) hδ, show δ / (δ * Real.exp (-M)) = Real.exp M by
        rw [Real.exp_neg]; field_simp [hδ.ne', (Real.exp_pos M).ne'], Real.log_exp]
  have hcm : (r : ℝ) ≤ c * M := by dsimp [M]; field_simp [hc.ne']; linarith
  have hg_cont : ContinuousOn (fun u : ℝ ↦ c * (u₀ - u)⁻¹) (Set.Icc a b) :=
    continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀ fun _ hu ↦
      (sub_pos.mpr (hu.2.trans_lt hb_lt)).ne')
  have hg_nn : 0 ≤ᵐ[volume.restrict (Set.Icc a b)] (fun u : ℝ ↦ c * (u₀ - u)⁻¹) :=
    (ae_restrict_mem measurableSet_Icc).mono fun _ hu ↦
      mul_nonneg hc.le (inv_nonneg.mpr (sub_nonneg.mpr (hu.2.trans hb_lt.le)))
  have hle1 : (r : ℝ≥0∞) ≤ ∫⁻ u in Set.Icc a b, ENNReal.ofReal
      (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N
        (Dynamics.ulamVonNeumannMap u)) := by
    refine ((ENNReal.ofReal_coe_nnreal).symm.le.trans (ENNReal.ofReal_le_ofReal hcm)).trans ?_
    rw [← hint_g, ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc hg_nn]
    refine setLIntegral_mono' measurableSet_Icc fun u hu ↦ ENNReal.ofReal_le_ofReal ?_
    have hu_Ioo : u ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hu.1, ha_ge, hu₀], by linarith [hu.2, hb_lt, hu₀_half]⟩
    have hsinN : 0 < Real.sin ((2 : ℝ) ^ N * Real.pi * u) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (mul_pos h2N Real.pi_pos) hu_Ioo.1) (by
        have hlt := mul_lt_mul_of_pos_left (hu.2.trans_lt hb_lt) h2N
        rw [mul_inv_cancel₀ h2N.ne'] at hlt; nlinarith [Real.pi_pos, hlt])
    have hp : 0 < (2 : ℝ) ^ N * Real.pi * (u₀ - u) :=
      mul_pos (mul_pos h2N Real.pi_pos) (sub_pos.mpr (hu.2.trans_lt hb_lt))
    have hp1 : (2 : ℝ) ^ N * Real.pi * (u₀ - u) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left ((show u₀ - u ≤ δ by linarith [hu.1]).trans
        (min_le_right _ _)) (by positivity : 0 ≤ (2 : ℝ) ^ N * Real.pi)
      rwa [mul_one_div, mul_comm Real.pi _, div_self (mul_pos h2N Real.pi_pos).ne'] at this
    have hsinN_le : |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ≤ (2 : ℝ) ^ N * Real.pi * (u₀ - u) := by
      rw [abs_of_pos hsinN, show Real.sin ((2 : ℝ) ^ N * Real.pi * u) =
          Real.sin ((2 : ℝ) ^ N * Real.pi * (u₀ - u)) by
        rw [← Real.sin_pi_sub]; congr 1
        linear_combination -Real.pi * (mul_inv_cancel₀ h2N.ne' : (2 : ℝ) ^ N * u₀ = 1)]
      exact (le_abs_self _).trans (Real.abs_sin_le_abs.trans_eq (abs_of_pos hp))
    have hfac2 : ((2 : ℝ) ^ N * Real.pi * (u₀ - u))⁻¹ ≤
        |Real.sin ((2 : ℝ) ^ N * Real.pi * u)| ^ (-s) := by
      rw [← Real.rpow_neg_one]
      exact (Real.rpow_le_rpow_of_exponent_ge hp hp1 (by linarith)).trans
        (Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hsinN.ne') hsinN_le (by linarith))
    rw [tiltedPathWeight_ulamVonNeumannMap_eq hu_Ioo hsinN.ne']
    dsimp only [c]; rw [mul_assoc ((2 : ℝ) ^ (-s * (N : ℝ)) * u₀ ^ s), ← mul_inv]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu₀.le
      (by linarith [sin_pi_ge_two_mul hu_Ioo.1.le (by linarith [hu.2, hb_lt, hu₀_half]), hu.1,
        ha_ge]) (by linarith)) (by positivity)) (inv_nonneg.mpr hp.le)).trans
      (mul_le_mul_of_nonneg_left hfac2 (mul_nonneg (by positivity)
        (Real.rpow_nonneg (sin_pi_pos_of_Ioo hu_Ioo).le _)))
  exact hle1.trans (lintegral_mono_set fun u hu ↦
    ⟨by linarith [hu.1, ha_ge, hu₀], hu.2.trans_lt hb_lt⟩)

/-- Critical-point divergence of the trajectory MGF for `Dynamics.fullLogisticMap` and
`logisticLyapunovObs` for all $s \ge 1$ and $N \ge 1$ (on $[0, 1]$ and under
`TauCeti.Probability.arcsineMeasure`). -/
theorem lintegral_tiltedPathWeight_fullLogisticMap_eq_top_of_one_le {s : ℝ} (hs : 1 ≤ s)
    {N : ℕ} (hN : 1 ≤ N) :
    (∫⁻ x in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal
          (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N x) = ⊤) ∧
      (∫⁻ x, ENNReal.ofReal
          (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N x)
          ∂TauCeti.Probability.arcsineMeasure = ⊤) ∧
      ¬ IntegrableOn (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N)
          (Set.Icc (0 : ℝ) 1) volume := by
  let W := tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N
  have hW_meas : Measurable (fun x ↦ ENNReal.ofReal (W x)) := by
    refine Measurable.ennreal_ofReal ?_
    change Measurable (tiltedPathWeight Dynamics.fullLogisticMap logisticLyapunovObs s N)
    rw [tiltedPathWeight_def]
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (Finset.measurable_sum (Finset.range N) fun k _ ↦
        (by rw [logisticLyapunovObs_def]; exact Real.measurable_log.comp (by fun_prop) :
          Measurable logisticLyapunovObs).comp
          (Dynamics.continuous_fullLogisticMap.measurable.iterate k)))
  let u₀ := ((2 : ℝ) ^ N)⁻¹; have hu₀ : 0 < u₀ := by positivity
  have hu₀_half : u₀ ≤ 1 / 2 := inv_two_pow_le_half hN
  let S := Set.Ioo (u₀ / 4) u₀
  have hS_sub : S ⊆ Set.Icc (0 : ℝ) 1 := fun u hu ↦
    ⟨by linarith [hu.1, hu₀], by linarith [hu.2, hu₀_half]⟩
  have hulam_top := lintegral_tiltedPathWeight_ulam_Ioo_eq_top_of_one_le hs hN
  have hleb : ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (W x) = ⊤ := by
    have hmul_top : ENNReal.ofReal ((Real.pi / 2) * (u₀ / 2)) *
        (∫⁻ u in S, ENNReal.ofReal (W (Dynamics.ulamVonNeumannMap u))) ≤
        ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (W x) :=
      calc ENNReal.ofReal ((Real.pi / 2) * (u₀ / 2)) *
              (∫⁻ u in S, ENNReal.ofReal (W (Dynamics.ulamVonNeumannMap u)))
          = ∫⁻ u in S, ENNReal.ofReal ((Real.pi / 2) * (u₀ / 2)) *
              ENNReal.ofReal (W (Dynamics.ulamVonNeumannMap u)) :=
            (lintegral_const_mul _
              (hW_meas.comp Dynamics.continuous_ulamVonNeumannMap.measurable)).symm
        _ ≤ ∫⁻ u in S, ENNReal.ofReal |(Real.pi / 2) * Real.sin (Real.pi * u)| *
              ENNReal.ofReal (W (Dynamics.ulamVonNeumannMap u)) :=
            setLIntegral_mono' measurableSet_Ioo fun u hu ↦ mul_le_mul_left
              (ENNReal.ofReal_le_ofReal (by
                have h2u := sin_pi_ge_two_mul (by linarith [hu.1, hu₀] : 0 ≤ u)
                  (by linarith [hu.2, hu₀_half])
                exact (mul_le_mul_of_nonneg_left (by dsimp only [S] at hu; linarith [hu.1])
                  (half_pos Real.pi_pos).le).trans (le_abs_self _))) _
        _ = ∫⁻ x in Dynamics.ulamVonNeumannMap '' S, ENNReal.ofReal (W x) :=
            (MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
              (fun u _ ↦ (hasDerivAt_ulamVonNeumannMap u).hasDerivWithinAt)
              (fun x hx y hy hxy ↦ by
                have h := congr_arg Dynamics.ulamInvMap hxy
                rwa [Dynamics.ulamInvMap_ulamVonNeumannMap (hS_sub hx),
                  Dynamics.ulamInvMap_ulamVonNeumannMap (hS_sub hy)] at h)
              (fun x ↦ ENNReal.ofReal (W x))).symm
        _ ≤ ∫⁻ x in Set.Icc (0 : ℝ) 1, ENNReal.ofReal (W x) := lintegral_mono_set
            (by rintro _ ⟨u, hu, rfl⟩
                exact Dynamics.mapsTo_ulamVonNeumannMap_unitInterval (hS_sub hu))
    rw [show ∫⁻ u in S, ENNReal.ofReal (W (Dynamics.ulamVonNeumannMap u)) = ⊤ from hulam_top,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne'] at hmul_top
    exact top_le_iff.mp hmul_top
  refine ⟨hleb, ?_, fun hint ↦ ?_⟩
  · rw [arcsineMeasure_eq_dynamicsArcsineMeasure, Dynamics.arcsineMeasure_def,
      lintegral_map hW_meas Dynamics.continuous_ulamVonNeumannMap.measurable]
    exact eq_top_mono (lintegral_mono_set hS_sub) hulam_top
  · have hfin : ∫⁻ x in Set.Icc (0 : ℝ) 1, ‖W x‖ₑ < ⊤ := hint.2
    rw [show (fun x : ℝ ↦ ‖W x‖ₑ) = fun x ↦ ENNReal.ofReal (W x) from funext fun x ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (tiltedPathWeight_pos _ _ _ _ x)],
      hleb] at hfin
    exact lt_irrefl ⊤ hfin

end LogisticLyapunovDPT

end Papers.arxiv_2304_13754

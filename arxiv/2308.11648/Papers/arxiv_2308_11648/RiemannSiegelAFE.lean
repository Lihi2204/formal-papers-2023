module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Qi Chen, Zhao-Feng Ge, "A Regularized
   $(XP)^2$ Model", arXiv:2308.11648 (v2), https://arxiv.org/abs/2308.11648, DOI:
   https://doi.org/10.1088/1402-4896/ad25d4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2308_11648.RiemannSiegelAFEBounds
import Papers.arxiv_2308_11648.RiemannSiegelOscillatoryBounds

/-!
# Unsmoothed Approximate Functional Equation for `riemannZeta`

Paper-local internal helpers (`rsChi`, `rsApproxFuncEqRem`) and the unsmoothed Hardy–Littlewood
approximate functional equation bound `exists_norm_rsApproxFuncEqRem_le` on the critical strip,
built on `RiemannSiegelOscillatoryBounds` and `RiemannSiegelAFEBounds` using standard Lean axioms
only. These paper-local helpers avoid importing `PaperLib.NumberTheory.RiemannSiegel.Basic`
(which transitively depends on `PaperLib.NumberTheory.LFunctions.SelfDual`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11648

open Complex Filter MeasureTheory Real Set Topology

/-! ### Internal Functional-Equation Multiplier `rsChi` and AFE Remainder -/

/-- Paper-local internal helper for the symmetric functional-equation multiplier
$\chi(s) = 2^s \pi^{s - 1} \sin(\frac{\pi s}{2}) \Gamma(1 - s)$, used internally to avoid
transitively importing `PaperLib.NumberTheory.LFunctions.SelfDual`. -/
def rsChi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s)

/-- Definitional expansion of `rsChi`. -/
theorem rsChi_def (s : ℂ) :
    rsChi s =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin (Real.pi * s / 2) *
        Complex.Gamma (1 - s) := by
  rfl

/-- Ratio representation `rsChi s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s` for `s.re < 1`. -/
theorem rsChi_eq_Gammaℝ_div {s : ℂ} (hs1 : s.re < 1) :
    rsChi s = Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s := by
  have hnonpole : ∀ n : ℕ, 1 - s ≠ -(2 * (n : ℂ) + 1) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [sub_re, one_re, neg_re, add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero,
      natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrefl := Complex.Gammaℝ_div_Gammaℝ_one_sub hnonpole
  rw [sub_sub_cancel] at hrefl
  rw [hrefl, Complex.Gammaℂ_def, rsChi_def]
  have hpow : (2 : ℂ) * ((2 : ℂ) * Real.pi) ^ (-(1 - s)) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) := by
    rw [show -(1 - s) = s - 1 by ring,
      show (2 : ℂ) * (Real.pi : ℂ) = ((2 : ℝ) : ℂ) * Real.pi by push_cast; ring,
      Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, ← mul_assoc]
    rw [show (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ (1 : ℂ) * (2 : ℂ) ^ (s - 1) by simp,
      ← Complex.cpow_add _ _ two_ne_zero]
    congr 2; ring
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = Complex.sin (Real.pi * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = Real.pi / 2 - Real.pi * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  rw [← hpow, ← hcos]; ring

/-- Asymmetric functional equation on the open critical strip: `ζ(s) = rsChi s * ζ(1 - s)`. -/
theorem riemannZeta_eq_rsChi_mul {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    riemannZeta s = rsChi s * riemannZeta (1 - s) := by
  have hs_ne : s ≠ 0 := Complex.ne_zero_of_re_pos hs0
  have h1s_re : 0 < (1 - s).re := by simpa using sub_pos.mpr hs1
  have h1s_ne : 1 - s ≠ 0 := Complex.ne_zero_of_re_pos h1s_re
  have hGR1 : Complex.Gammaℝ (1 - s) ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos h1s_re
  rw [riemannZeta_def_of_ne_zero hs_ne, riemannZeta_def_of_ne_zero h1s_ne,
    ← completedRiemannZeta_one_sub s, rsChi_eq_Gammaℝ_div hs1,
    mul_comm (Complex.Gammaℝ (1 - s) / Complex.Gammaℝ s), div_mul_div_cancel₀ hGR1]

/-- Paper-local internal helper for the unsmoothed symmetric Approximate Functional Equation
remainder $R_N(s) = \zeta(s) - \sum_{n=1}^{N} n^{-s} - \chi(s)\sum_{n=1}^{N} n^{-(1 - s)}$,
used internally to avoid transitively importing `PaperLib.NumberTheory.LFunctions.SelfDual`. -/
def rsApproxFuncEqRem (N : ℕ) (s : ℂ) : ℂ :=
  riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) -
    rsChi s * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s))

/-- Definitional expansion of `rsApproxFuncEqRem`. -/
theorem rsApproxFuncEqRem_def (N : ℕ) (s : ℂ) :
    rsApproxFuncEqRem N s = riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) -
      rsChi s * ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 - s)) := by
  rfl

/-! ### Exact Sine-Integral Decomposition and Boundary Cancellation -/

private lemma rsChi_mul_cpow_eq_mellin_sin {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {m : ℕ} (hm : 1 ≤ m) :
    (s / (Real.pi * (m : ℂ))) * ∫ u in Ioi (0 : ℝ),
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) =
      rsChi s * (m : ℂ) ^ (-(1 - s)) := by
  have hmellin := PaperLib.RiemannSiegel.integral_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1
    (by positivity : 0 < 2 * Real.pi * m)
  rw [show 2 * s / ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = s / (Real.pi * (m : ℂ)) by
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
      Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]] at hmellin
  rw [hmellin, rsChi_def]
  have hpow : (2 : ℂ) * ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) ^ (s - 1) =
      (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * (m : ℂ) ^ (-(1 - s)) := by
    rw [show ((2 * Real.pi * (m : ℝ) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ) * ((m : ℝ) : ℂ) by
        push_cast; rfl, Complex.mul_cpow_ofReal_nonneg (by positivity) (Nat.cast_nonneg m),
      show ((2 * Real.pi : ℝ) : ℂ) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) by push_cast; rfl,
      Complex.mul_cpow_ofReal_nonneg (by positivity) Real.pi_pos.le,
      show ((2 : ℝ) : ℂ) = (2 : ℂ) by norm_num, Complex.ofReal_natCast,
      show (m : ℂ) ^ (s - 1) = (m : ℂ) ^ (-(1 - s)) by congr 1; ring]
    have h2 : (2 : ℂ) * (2 : ℂ) ^ (s - 1) = (2 : ℂ) ^ s := by
      nth_rw 1 [← Complex.cpow_one (2 : ℂ)]
      rw [← Complex.cpow_add _ _ two_ne_zero]; congr 1; ring
    linear_combination h2 * ((Real.pi : ℂ) ^ (s - 1) * (m : ℂ) ^ (-(1 - s)))
  linear_combination hpow * (Complex.sin (Real.pi * s / 2) * Complex.Gamma (1 - s))

private lemma rsApproxFuncEqRem_eq_decomp {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {N : ℕ} (hN : 1 ≤ N) :
    let T : ℕ → ℂ := fun m ↦ (s / (Real.pi * (m : ℂ))) *
      ∫ u in Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)
    Summable (fun k : ℕ ↦ T (k + N + 1)) ∧
      rsApproxFuncEqRem N s = (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) -
        (∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) +
        ∑' k : ℕ, T (k + N + 1) := by
  intro T
  obtain ⟨hsumm, htsum⟩ :=
    PaperLib.RiemannSiegel.riemannZeta_sub_sum_Icc_eq_tsum_sin_integral hs0 hs1 hN
  have hT_s : Summable (fun k : ℕ ↦ T (k + 1)) := hsumm.congr fun k ↦ by dsimp [T]; push_cast; rfl
  refine ⟨(summable_nat_add_iff N).mpr hT_s, ?_⟩
  have hfin_split : ∑ m ∈ Finset.Icc 1 N, T m =
      rsChi s * (∑ m ∈ Finset.Icc 1 N, (m : ℂ) ^ (-(1 - s))) -
        ∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
          (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hint := PaperLib.RiemannSiegel.integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1
      (by positivity : 0 < 2 * Real.pi * (m : ℝ))
    have hu := Ioc_union_Ioi_eq_Ioi (by positivity : (0 : ℝ) ≤ (N : ℝ))
    have hadd := setIntegral_union (s := Ioc (0 : ℝ) N) (t := Ioi (N : ℝ))
      (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
      (hint.mono_set (hu ▸ subset_union_left)) (hint.mono_set (hu ▸ subset_union_right))
    rw [hu] at hadd; dsimp only [T]
    rw [eq_sub_of_add_eq' hadd.symm, mul_sub, rsChi_mul_cpow_eq_mellin_sin hs0 hs1 hm1]
  have htsum' : riemannZeta s - ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s) =
      (N : ℂ) ^ (1 - s) / (s - 1) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + ∑' k : ℕ, T (k + 1) := by
    rw [htsum]; congr 1; exact tsum_congr fun k ↦ by dsimp [T]; push_cast; rfl
  have hfin_Icc : ∑ k ∈ Finset.range N, T (k + 1) = ∑ m ∈ Finset.Icc 1 N, T m := by
    simpa [show 1 + N - 1 = N by omega] using sum_range_shift_eq_Icc T le_rfl N
  rw [rsApproxFuncEqRem_def, htsum', ← hT_s.sum_add_tsum_nat_add N, hfin_Icc, hfin_split]; ring

private lemma sin_integral_Ioc_eq_two_cos_integral_Ioc {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    (s / (Real.pi * (m : ℂ))) * ∫ u in Ioc (0 : ℝ) N,
        (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ) =
      2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let a : ℝ := 2 * Real.pi * m; have ha_pos : 0 < a := by dsimp [a]; positivity
  let F : ℝ → ℂ := fun u ↦ (u : ℂ) ^ (-s) * (Real.sin (a * u) : ℂ)
  let F' : ℝ → ℂ := fun u ↦ -s * ((u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ)) +
    (a : ℂ) * ((u : ℂ) ^ (-s) * (Real.cos (a * u) : ℂ))
  have hderiv : ∀ u ∈ Ioo (0 : ℝ) N, HasDerivAt F (F' u) u := fun u hu ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (u : ℂ) ^ (-s - 1)) u := by
      simpa only [mul_one, id_eq] using
        ((hasDerivAt_id (u : ℂ)).cpow_const (Complex.ofReal_mem_slitPlane.mpr hu.1)).comp_ofReal
    have h2 : HasDerivAt (fun x : ℝ ↦ (Real.sin (a * x) : ℂ))
        ((a * Real.cos (a * u) : ℝ) : ℂ) u := ((Real.hasDerivAt_sin (a * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul a)).ofReal_comp.congr_deriv (by push_cast; ring)
    convert h1.mul h2 using 1; dsimp [F']; push_cast; ring
  have hint_sin : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s - 1) * (Real.sin (a * u) : ℂ))
      (Ioc (0 : ℝ) N) :=
    (PaperLib.RiemannSiegel.integrableOn_cpow_neg_sub_one_mul_sin_Ioi hs0 hs1 ha_pos).mono_set
      (fun _ hu ↦ hu.1)
  have hint_cos : IntegrableOn (fun u : ℝ ↦ (u : ℂ) ^ (-s) * (Real.cos (a * u) : ℂ))
      (Ioc (0 : ℝ) N) := by
    refine ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (N : ℝ))
      (by linarith : -1 < -s.re)).1).mono'
      (((show ContinuousOn (fun u : ℝ ↦ (u : ℂ) ^ (-s)) (Ioc (0 : ℝ) N) from fun u hu ↦
        (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.1.ne')).continuousWithinAt).mul
        (by fun_prop)).aestronglyMeasurable measurableSet_Ioc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_real, Real.norm_eq_abs,
      Complex.neg_re]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hu.1.le _) (Real.abs_cos_le_one _)
  have ht0 : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hc := ((Real.continuous_rpow_const (by linarith : 0 ≤ 1 - s.re)).continuousAt
      (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rw [Real.zero_rpow (by linarith : 1 - s.re ≠ 0)] at hc
    refine squeeze_zero' (g := fun u : ℝ ↦ a * u ^ (1 - s.re))
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by simpa using hc.const_mul a)
    filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
    dsimp [F]; rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.norm_real,
      Real.norm_eq_abs, Complex.neg_re, rpow_one_sub hu]
    nlinarith [Real.rpow_nonneg hu.le (-s.re),
      show |Real.sin (a * u)| ≤ a * u by
        simpa [abs_of_pos (mul_pos ha_pos hu)] using (Real.abs_sin_le_abs : |Real.sin (a * u)| ≤ _)]
  have htN : Tendsto F (𝓝[<] (N : ℝ)) (𝓝 0) :=
    (show F N = 0 by
      dsimp [F, a]
      rw [show 2 * Real.pi * m * N = ((2 * m * N : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]; simp) ▸
    ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hN_pos.ne')).mul
      (by fun_prop)).tendsto.mono_left nhdsWithin_le_nhds
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hN_pos hderiv
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hN_pos.le).mpr
      ((hint_sin.const_mul (-s)).add (hint_cos.const_mul (a : ℂ)))) ht0 htN
  rw [intervalIntegral.integral_of_le hN_pos.le, sub_self] at hftc; dsimp only [F'] at hftc
  rw [integral_add (hint_sin.const_mul (-s)) (hint_cos.const_mul (a : ℂ)), integral_const_mul,
    integral_const_mul, show (a : ℂ) = 2 * Real.pi * (m : ℂ) by dsimp [a]; push_cast; ring] at hftc
  have hdiv := congrArg (fun z : ℂ ↦ z / (Real.pi * (m : ℂ))) hftc
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero,
    Nat.cast_ne_zero.mpr (by omega : m ≠ 0)] at hdiv ⊢; linear_combination -hdiv

private lemma strip_param_bounds {s : ℂ} {N : ℕ}
    (hre_lo : 1 / 4 ≤ s.re) (hre_hi : s.re ≤ 3 / 4) (him : 5000 ≤ s.im)
    (hN : |(N : ℝ) - Real.sqrt (s.im / (2 * Real.pi))| ≤ 2) :
    23 ≤ N ∧ |(N : ℝ) - s.im / (2 * Real.pi * (N : ℝ))| ≤ 5 ∧
      (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im ∧ s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ∧
      ‖s‖ ≤ 20 * (N : ℝ) ^ 2 ∧ (N : ℝ) ^ (-s.re) ≤ 10 * s.im ^ (-s.re / 2) := by
  let x : ℝ := Real.sqrt (s.im / (2 * Real.pi))
  have hx_sq : x ^ 2 = s.im / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hx_ge : 25 ≤ x := by
    rw [show (25 : ℝ) = Real.sqrt (25 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity)).mpr (by linarith [Real.pi_lt_four]))
  have hNx := abs_le.mp hN
  have ⟨hN_r, hN_pos⟩ : (23 : ℝ) ≤ N ∧ (0 : ℝ) < N := ⟨by linarith, by linarith⟩
  let α : ℝ := s.im / (2 * Real.pi * N)
  have hδ : |(N : ℝ) - α| ≤ 5 := by
    rw [show (N : ℝ) - α = ((N : ℝ) - x) * ((N : ℝ) + x) / N by
        dsimp [α]; rw [← div_div, ← hx_sq]; field_simp [hN_pos.ne']; ring,
      abs_div, abs_mul, abs_of_pos hN_pos, abs_of_pos (by linarith : 0 < (N : ℝ) + x),
      div_le_iff₀ hN_pos]
    exact (mul_le_mul hN (by linarith : (N : ℝ) + x ≤ (5 / 2 : ℝ) * N)
      (by linarith) (by norm_num)).trans_eq (by ring)
  have hδα := abs_le.mp hδ
  have him_eq : s.im = 2 * Real.pi * N * α := by
    dsimp [α]; field_simp [Real.pi_ne_zero, hN_pos.ne']
  have ⟨him_lo, him_hi⟩ : (3 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 ≤ s.im ∧
      s.im ≤ (5 / 2 : ℝ) * Real.pi * (N : ℝ) ^ 2 :=
    ⟨by rw [him_eq]; nlinarith [Real.pi_pos], by rw [him_eq]; nlinarith [Real.pi_pos]⟩
  have hs_norm : ‖s‖ ≤ 20 * (N : ℝ) ^ 2 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h1; nlinarith [Real.pi_lt_four]
  have hrpow : (N : ℝ) ^ (-s.re) ≤ 10 * s.im ^ (-s.re / 2) := by
    rw [show (N : ℝ) ^ (-s.re) = ((N : ℝ) ^ 2) ^ (-s.re / 2) by
      rw [← Real.rpow_two, ← Real.rpow_mul hN_pos.le]; congr 1; ring]
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) (by
        linarith [show s.im ≤ 10 * (N : ℝ) ^ 2 by nlinarith [Real.pi_lt_four]]) (by linarith) :
      ((N : ℝ) ^ 2) ^ (-s.re / 2) ≤ (s.im / 10) ^ (-s.re / 2)).trans ?_
    rw [Real.div_rpow (by linarith : 0 ≤ s.im) (by norm_num),
      show (10 : ℝ) ^ (-s.re / 2) = ((10 : ℝ) ^ (s.re / 2))⁻¹ by
        rw [show -s.re / 2 = -(s.re / 2) by ring, Real.rpow_neg (by norm_num)],
      div_inv_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 10)
      (by linarith : s.re / 2 ≤ 1)).trans_eq (Real.rpow_one 10)) (Real.rpow_nonneg (by linarith) _)
  exact ⟨by exact_mod_cast hN_r, hδ, him_lo, him_hi, hs_norm, hrpow⟩

private lemma abs_combined_boundary_sum_le {N : ℕ} {α : ℝ} (hN23 : 23 ≤ N)
    (hδ : |(N : ℝ) - α| ≤ 5) :
    Summable (fun j : ℕ ↦ α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2)) ∧
      |(∑ m ∈ Finset.Icc 1 (N - 7), α / ((m : ℝ) ^ 2 - α ^ 2)) +
          ∑' j : ℕ, α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2)| ≤ 36 := by
  let δ : ℝ := (N : ℝ) - α; have hδα := abs_le.mp hδ
  have hN_r : (23 : ℝ) ≤ N := by exact_mod_cast hN23
  have ⟨hN_pos, hα_pos⟩ : (0 : ℝ) < N ∧ 0 < α := ⟨by linarith, by linarith⟩
  let f : ℕ → ℝ := fun m ↦ α / ((m : ℝ) ^ 2 - α ^ 2)
  have hf_summ : Summable (fun j : ℕ ↦ f (j + N + 7)) := by
    refine (summable_inv_add_one_sq.mul_left ((7 / 2 : ℝ) * α)).of_nonneg_of_le (fun j ↦ by
      dsimp [f]; have : 0 < ((j + N + 7 : ℕ) : ℝ) - α := by push_cast; linarith
      exact div_nonneg hα_pos.le (by nlinarith)) fun j ↦ by
      dsimp [f]
      have hma : (2 / 7 : ℝ) * ((j : ℝ) + 1) ≤ ((j + N + 7 : ℕ) : ℝ) - α := by push_cast; linarith
      have hsq : (2 / 7 : ℝ) * ((j : ℝ) + 1) ^ 2 ≤ ((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2 := by
        rw [show ((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2 =
          (((j + N + 7 : ℕ) : ℝ) - α) * (((j + N + 7 : ℕ) : ℝ) + α) by ring]
        nlinarith [show (j : ℝ) + 1 ≤ ((j + N + 7 : ℕ) : ℝ) + α by push_cast; linarith]
      exact (div_le_div_of_nonneg_left hα_pos.le (by positivity) hsq).trans_eq
        (by field_simp [(by positivity : ((j : ℝ) + 1) ≠ 0)])
  refine ⟨hf_summ, ?_⟩
  have hsplit := hf_summ.sum_add_tsum_nat_add (N - 7)
  have hlo : ∑ m ∈ Finset.Icc 1 (N - 7), f m = ∑ j ∈ Finset.Icc 7 (N - 1), f (N - j) := by
    simpa [show N - (N - 1) = 1 by omega] using
      (sum_Icc_reflect f (N := N) (a := 7) (b := N - 1) (by omega) (by omega)).symm
  have hhi : ∑ k ∈ Finset.range (N - 7), f (k + N + 7) = ∑ j ∈ Finset.Icc 7 (N - 1), f (N + j) := by
    have hs := sum_range_shift_eq_Icc (fun j ↦ f (N + j)) (by decide : 1 ≤ 7) (N - 7)
    rw [show 7 + (N - 7) - 1 = N - 1 by omega] at hs
    rw [Finset.sum_congr rfl fun k _ ↦ by rw [show k + N + 7 = N + (k + 7) by omega], hs]
  have hpair : |∑ j ∈ Finset.Icc 7 (N - 1), (f (N - j) + f (N + j))| ≤ 32 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ j ∈ Finset.Icc 7 (N - 1),
        |f (N - j) + f (N + j)| ≤ 15 * (1 / (j : ℝ) ^ 2) + 2 / N := fun j hj ↦ by
      rw [Finset.mem_Icc] at hj; have hj7 : (7 : ℝ) ≤ j := by exact_mod_cast hj.1
      have hpf : ∀ m : ℕ, (m : ℝ) ≠ α → 2 * f m = 1 / ((m : ℝ) - α) - 1 / ((m : ℝ) + α) :=
        fun m hm ↦ by
          dsimp [f]; have h1 : (m : ℝ) - α ≠ 0 := sub_ne_zero.mpr hm
          have h2 : (m : ℝ) + α ≠ 0 := by positivity
          have h3 : (m : ℝ) ^ 2 - α ^ 2 ≠ 0 := by rw [sq_sub_sq]; exact mul_ne_zero h2 h1
          field_simp [h1, h2, h3]; ring
      have h2f : 2 * (f (N - j) + f (N + j)) = (1 / (δ - j) + 1 / (δ + j)) -
            (1 / (((N - j : ℕ) : ℝ) + α) + 1 / (((N + j : ℕ) : ℝ) + α)) := by
        rw [mul_add, hpf (N - j) (by rw [Nat.cast_sub (by omega)]; linarith),
          hpf (N + j) (by push_cast; linarith),
          show ((N - j : ℕ) : ℝ) - α = δ - j by rw [Nat.cast_sub (by omega)]; dsimp [δ]; ring,
          show ((N + j : ℕ) : ℝ) - α = δ + j by push_cast; dsimp [δ]; ring]; ring
      have hb_a : |1 / (δ - j) + 1 / (δ + j)| ≤ 30 * (1 / (j : ℝ) ^ 2) := by
        rw [div_add_div _ _ (by linarith) (by linarith),
          show 1 * (δ + j) + (δ - j) * 1 = 2 * δ by ring,
          show (δ - j) * (δ + j) = -((j : ℝ) ^ 2 - δ ^ 2) by ring, abs_div, abs_neg, abs_mul,
          abs_two, abs_of_pos (by nlinarith : 0 < (j : ℝ) ^ 2 - δ ^ 2)]
        exact (div_le_div₀ (by norm_num) (by linarith : 2 * |δ| ≤ 10)
          (by positivity) (by nlinarith : (1 / 3 : ℝ) * (j : ℝ) ^ 2 ≤ _)).trans_eq (by ring)
      have hb_b : |1 / (((N - j : ℕ) : ℝ) + α) + 1 / (((N + j : ℕ) : ℝ) + α)| ≤ 4 / N := by
        rw [abs_of_nonneg (by positivity)]
        exact (add_le_add
          (show 1 / (((N - j : ℕ) : ℝ) + α) ≤ 2 / N by
            rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith)
          (show 1 / (((N + j : ℕ) : ℝ) + α) ≤ 2 / N by
            rw [div_le_div_iff₀ (by positivity) hN_pos]; linarith)).trans_eq (by ring)
      refine le_of_mul_le_mul_left ?_ zero_lt_two
      rw [← abs_of_pos (zero_lt_two (α := ℝ)), ← abs_mul, h2f]
      exact ((abs_sub _ _).trans (add_le_add hb_a hb_b)).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard : ((N - 1 + 1 - 7 : ℕ) : ℝ) * (2 / N) ≤ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - 1 + 1 - 7 ≤ N) :
        ((N - 1 + 1 - 7 : ℕ) : ℝ) ≤ N) (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
    linarith [sum_Icc_inv_sq_le_two (a := 7) (b := N - 1) (by decide)]
  have htail : |∑' r : ℕ, f (r + (N - 7) + N + 7)| ≤ 4 := by
    have h_nn : ∀ r : ℕ, 0 ≤ f (r + (N - 7) + N + 7) := fun r ↦ by
      dsimp [f]; rw [show r + (N - 7) + N + 7 = r + 2 * N by omega]
      exact div_nonneg hα_pos.le
        (by nlinarith [show 0 < ((r + 2 * N : ℕ) : ℝ) - α by push_cast; linarith])
    have h_le : ∀ r : ℕ, f (r + (N - 7) + N + 7) ≤
        ((10 / 3 : ℝ) * N) * (1 / ((r + (2 * N - 1) + 1 : ℕ) : ℝ) ^ 2) := fun r ↦ by
      dsimp [f]; rw [show r + (N - 7) + N + 7 = r + (2 * N - 1) + 1 by omega]
      let m : ℝ := ((r + (2 * N - 1) + 1 : ℕ) : ℝ)
      have hm2N : 2 * (N : ℝ) ≤ m := by
        dsimp [m]; exact_mod_cast (by omega : 2 * N ≤ r + (2 * N - 1) + 1)
      have hsq : (3 / 8 : ℝ) * m ^ 2 ≤ m ^ 2 - α ^ 2 := by
        rw [show m ^ 2 - α ^ 2 = (m - α) * (m + α) by ring]
        nlinarith [show α ≤ (5 / 8 : ℝ) * m by linarith]
      exact (div_le_div₀ (by positivity) (by linarith : α ≤ (5 / 4 : ℝ) * N)
        (by positivity) hsq).trans_eq (by field_simp [(by positivity : m ≠ 0)]; ring)
    have hdom := (summable_inv_add_sq (2 * N - 1) (by omega)).mul_left ((10 / 3 : ℝ) * N)
    rw [abs_of_nonneg (tsum_nonneg h_nn)]
    refine ((hdom.of_nonneg_of_le h_nn h_le).tsum_le_tsum h_le hdom).trans ?_
    rw [tsum_mul_left]
    have hinv : ∑' r : ℕ, (1 : ℝ) / ((r + (2 * N - 1) + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / N :=
      (tsum_inv_add_sq_le_inv (by omega)).trans (one_div_le_one_div_of_le hN_pos
        (by exact_mod_cast (by omega : N ≤ 2 * N - 1)))
    linarith [(mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ (10 / 3 : ℝ) * N)).trans_eq
      (by field_simp [hN_pos.ne'] : ((10 / 3 : ℝ) * N) * (1 / N) = 10 / 3)]
  rw [show (∑ m ∈ Finset.Icc 1 (N - 7), f m) + ∑' j : ℕ, f (j + N + 7) =
      (∑ j ∈ Finset.Icc 7 (N - 1), (f (N - j) + f (N + j))) +
        ∑' r : ℕ, f (r + (N - 7) + N + 7) by rw [← hsplit, hlo, hhi, Finset.sum_add_distrib]; ring]
  exact (abs_add_le _ _).trans (by linarith)

/-! ### Unsmoothed Hardy–Littlewood Approximate Functional Equation -/

/-- **Unsmoothed Hardy–Littlewood Approximate Functional Equation**: there exist absolute
constants $C > 0$ and $T_0 \ge 64$ such that for every $s \in \mathbb{C}$ with
$\frac{1}{4} \le \mathrm{Re}(s) \le \frac{3}{4}$, $T_0 \le \mathrm{Im}(s)$, and every
$N \in \mathbb{N}$ with $|N - \sqrt{\mathrm{Im}(s)/(2\pi)}| \le 2$,
$\|R_N(s)\| \le C\,(\mathrm{Im}\,s)^{-\mathrm{Re}(s)/2}$. -/
theorem exists_norm_rsApproxFuncEqRem_le :
    ∃ C > 0, ∃ T₀ ≥ (64 : ℝ), ∀ (s : ℂ) (N : ℕ),
      1 / 4 ≤ s.re → s.re ≤ 3 / 4 → T₀ ≤ s.im →
      |(N : ℝ) - Real.sqrt (s.im / (2 * Real.pi))| ≤ 2 →
      ‖rsApproxFuncEqRem N s‖ ≤ C * s.im ^ (-s.re / 2) := by
  refine ⟨35000, by norm_num, 5000, by norm_num, fun s N hre_lo hre_hi him hN ↦ ?_⟩
  obtain ⟨hN23, hδ, him_lo, him_hi, hs_norm, hrpow⟩ := strip_param_bounds hre_lo hre_hi him hN
  have ⟨hN1, hN_r, hN_pos, hs0, hs1⟩ : 1 ≤ N ∧ (23 : ℝ) ≤ N ∧ (0 : ℝ) < N ∧ 0 < s.re ∧ s.re < 1 :=
    ⟨by omega, by exact_mod_cast hN23, Nat.cast_pos.mpr (by omega), by linarith, by linarith⟩
  let α : ℝ := s.im / (2 * Real.pi * N)
  let C_int : ℕ → ℂ := fun m ↦
    2 * ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s) * (Real.cos (2 * Real.pi * (m : ℝ) * u) : ℂ)
  let T : ℕ → ℂ := fun m ↦ (s / (Real.pi * (m : ℂ))) *
    ∫ u in Ioi (N : ℝ), (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)
  let B : ℕ → ℂ := fun m ↦
    Complex.I * (N : ℂ) ^ (-s) * ((α / (Real.pi * ((m : ℝ) ^ 2 - α ^ 2)) : ℝ) : ℂ)
  obtain ⟨hT_summ, hdecomp⟩ := rsApproxFuncEqRem_eq_decomp hs0 hs1 hN1
  have hT_split : ∑' k : ℕ, T (k + N + 1) =
      (∑ k ∈ Finset.range 6, T (k + N + 1)) + ∑' j : ℕ, T (j + N + 7) := by
    rw [← hT_summ.sum_add_tsum_nat_add 6]; congr 1; exact tsum_congr fun j ↦ by congr 1; omega
  have hlow_split :
      (∑ m ∈ Finset.Icc 1 N, (s / (Real.pi * (m : ℂ))) *
        ∫ u in Ioc (0 : ℝ) N, (u : ℂ) ^ (-s - 1) * (Real.sin (2 * Real.pi * (m : ℝ) * u) : ℂ)) =
      (∑ m ∈ Finset.Icc 1 (N - 7), C_int m) + ∑ m ∈ Finset.Icc (N - 6) N, C_int m := by
    rw [sum_Icc_split _ (b := N - 7) (by omega) (by omega), show N - 7 + 1 = N - 6 by omega]
    congr 1 <;> refine Finset.sum_congr rfl fun m hm ↦
      sin_integral_Ioc_eq_two_cos_integral_Ioc hs0 hs1 (by rw [Finset.mem_Icc] at hm; omega) hN1
  obtain ⟨hB_real_summ, hB_abs⟩ := abs_combined_boundary_sum_le hN23 hδ
  have hB_eq : ∀ m : ℕ, B m = Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ) *
      ((α / ((m : ℝ) ^ 2 - α ^ 2) : ℝ) : ℂ) := fun m ↦ by
    dsimp [B]; rw [div_mul_eq_div_div_swap, Complex.ofReal_div]; ring
  have hB_summ : Summable (fun j : ℕ ↦ B (j + N + 7)) :=
    ((Complex.summable_ofReal.mpr hB_real_summ).mul_left
      (Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ))).congr fun j ↦ (hB_eq (j + N + 7)).symm
  have hT_tail_summ : Summable (fun j : ℕ ↦ T (j + N + 7)) :=
    ((summable_nat_add_iff 6).mpr hT_summ).congr fun j ↦ by congr 1; omega
  let e1 : ℂ := (N : ℂ) ^ (1 - s) / (s - 1); let e2 : ℂ := (1 / 2 : ℂ) * (N : ℂ) ^ (-s)
  let e3 := ∑ m ∈ Finset.Icc (N - 6) N, C_int m; let e4 := ∑ k ∈ Finset.range 6, T (k + N + 1)
  let e5 : ℂ := ∑ m ∈ Finset.Icc 1 (N - 7), (-C_int m - B m)
  let e6 : ℂ := ∑' j : ℕ, (T (j + N + 7) - B (j + N + 7))
  let e7 : ℂ := (∑ m ∈ Finset.Icc 1 (N - 7), B m) + ∑' j : ℕ, B (j + N + 7)
  have he1 : ‖e1‖ ≤ (N : ℝ) ^ (-s.re) := by
    dsimp [e1]; rw [norm_div, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.sub_re, Complex.one_re]
    have h1 := Complex.abs_im_le_norm (s - 1)
    rw [Complex.sub_im, Complex.one_im, sub_zero, abs_of_pos (by linarith)] at h1
    exact (div_le_div_of_nonneg_left (by positivity) hN_pos
      (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hN_pos])).trans_eq
      (by rw [rpow_one_sub hN_pos]; field_simp [hN_pos.ne'])
  have he2 : ‖e2‖ ≤ (N : ℝ) ^ (-s.re) := by
    dsimp [e2]; rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re]
    linarith [Real.rpow_nonneg hN_pos.le (-s.re)]
  have he3 : ‖e3‖ ≤ 714 * (N : ℝ) ^ (-s.re) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ hm ↦
      norm_near_lower_term_le hre_lo hre_hi hN23 him_lo (Finset.mem_Icc.mp hm).2).trans_eq
      (by simp [show (Finset.Icc (N - 6) N).card = 7 by rw [Nat.card_Icc]; omega]; ring))
  have he4 : ‖e4‖ ≤ 2400 * (N : ℝ) ^ (-s.re) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ _ ↦
      norm_near_upper_term_le hre_lo hN23 him_lo him_hi hs_norm (by omega)).trans_eq
      (by simp; ring))
  have he5 : ‖e5‖ ≤ 38 * (N : ℝ) ^ (-s.re) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun _ hm ↦
      norm_nonres_lower_sub_boundary_le hre_lo hre_hi hN23 hδ him_lo
        (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hm).2).trans ?_)
    rw [← Finset.sum_mul, Finset.sum_add_distrib]
    have hs1' : ∑ _m ∈ Finset.Icc 1 (N - 7), (2 / (N : ℝ)) ≤ 2 := by
      rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show N - 7 + 1 - 1 = N - 7 by omega]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : N - 7 ≤ N) :
        ((N - 7 : ℕ) : ℝ) ≤ N) (by positivity)).trans_eq (by field_simp [hN_pos.ne'])
    have hs2' : ∑ m ∈ Finset.Icc 1 (N - 7), (18 / ((N - m : ℕ) : ℝ) ^ 2) ≤ 36 := by
      rw [sum_Icc_reflect (fun j : ℕ ↦ (18 : ℝ) / (j : ℝ) ^ 2) (by omega) (by omega),
        show N - (N - 7) = 7 by omega]
      simp_rw [← mul_one_div (18 : ℝ)]; rw [← Finset.mul_sum]
      linarith [sum_Icc_inv_sq_le_two (a := 7) (b := N - 1) (by decide)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hN_pos.le _)
  have he6 : ‖e6‖ ≤ 147 * (N : ℝ) ^ (-s.re) := by
    let g : ℕ → ℝ := fun j ↦ ((N : ℝ) * ((1 : ℝ) / ((j + (N + 6) + 1 : ℕ) : ℝ) ^ 2) +
      73 * ((1 : ℝ) / ((j : ℝ) + 1) ^ 2)) * (N : ℝ) ^ (-s.re)
    have hg_summ : Summable g :=
      (((summable_inv_add_sq (N + 6) (by omega)).mul_left (N : ℝ)).add
        (summable_inv_add_one_sq.mul_left 73)).mul_right ((N : ℝ) ^ (-s.re))
    have hbd_j : ∀ j : ℕ, ‖T (j + N + 7) - B (j + N + 7)‖ ≤ g j := fun j ↦ by
      refine (norm_nonres_upper_sub_boundary_le (m := j + N + 7) hre_lo hre_hi hN23 hδ him_lo
        hs_norm (by omega)).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hN_pos.le _))
      rw [show j + N + 7 = j + (N + 6) + 1 by omega, show j + (N + 6) + 1 - N = j + 7 by omega,
        mul_one_div, mul_one_div]; gcongr; push_cast; linarith
    have hnorm_summ := hg_summ.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd_j
    refine (norm_tsum_le_tsum_norm hnorm_summ).trans
      ((hnorm_summ.tsum_le_tsum hbd_j hg_summ).trans ?_)
    dsimp only [g]; rw [tsum_mul_right,
      ((summable_inv_add_sq (N + 6) (by omega)).mul_left (N : ℝ)).tsum_add
        (summable_inv_add_one_sq.mul_left 73), tsum_mul_left, tsum_mul_left]
    have ht1 : (N : ℝ) * ∑' j : ℕ, (1 : ℝ) / ((j + (N + 6) + 1 : ℕ) : ℝ) ^ 2 ≤ 1 :=
      (mul_le_mul_of_nonneg_left ((tsum_inv_add_sq_le_inv (by omega)).trans
        (one_div_le_one_div_of_le hN_pos (by exact_mod_cast (by omega : N ≤ N + 6))))
        hN_pos.le).trans_eq (by field_simp [hN_pos.ne'])
    exact mul_le_mul_of_nonneg_right (by linarith [tsum_inv_add_one_sq_le_two])
      (Real.rpow_nonneg hN_pos.le _)
  have he7 : ‖e7‖ ≤ 36 * (N : ℝ) ^ (-s.re) := by
    have hfac : e7 = Complex.I * (N : ℂ) ^ (-s) / (Real.pi : ℂ) *
        (((∑ m ∈ Finset.Icc 1 (N - 7), α / ((m : ℝ) ^ 2 - α ^ 2)) +
          ∑' j : ℕ, α / (((j + N + 7 : ℕ) : ℝ) ^ 2 - α ^ 2) : ℝ) : ℂ) := by
      dsimp [e7]; rw [Complex.ofReal_add, Complex.ofReal_sum, Complex.ofReal_tsum, mul_add,
        Finset.mul_sum, ← tsum_mul_left]
      exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ ↦ hB_eq m)
        (tsum_congr fun j ↦ hB_eq (j + N + 7))
    rw [hfac, norm_mul, norm_div, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_natCast N,
      Complex.norm_cpow_eq_rpow_re_of_pos hN_pos, Complex.neg_re, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul (div_le_div_of_nonneg_left (Real.rpow_nonneg hN_pos.le _) zero_lt_one
      (by linarith [Real.pi_gt_three])) hB_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show rsApproxFuncEqRem N s = e1 - e2 - e3 + e4 + e5 + e6 + e7 by
    dsimp only [e1, e2, e3, e4, e5, e6, e7]
    rw [hdecomp, hlow_split, hT_split, hT_tail_summ.tsum_sub hB_summ,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib]; ring]
  have htri : ‖e1 - e2 - e3 + e4 + e5 + e6 + e7‖ ≤ 3337 * (N : ℝ) ^ (-s.re) := by
    linarith [norm_add_le (e1 - e2 - e3 + e4 + e5 + e6) e7,
      norm_add_le (e1 - e2 - e3 + e4 + e5) e6, norm_add_le (e1 - e2 - e3 + e4) e5,
      norm_add_le (e1 - e2 - e3) e4, norm_sub_le (e1 - e2) e3, norm_sub_le e1 e2]
  exact htri.trans ((mul_le_mul_of_nonneg_left hrpow (by norm_num)).trans
    (by nlinarith [Real.rpow_nonneg (by linarith : 0 ≤ s.im) (-s.re / 2)]))

end Papers.arxiv_2308_11648

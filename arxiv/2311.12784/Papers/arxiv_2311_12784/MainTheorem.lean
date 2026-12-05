module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trung Dang, Jasper C. H. Lee, Maoyuan Song,
   Paul Valiant, "Optimality in Mean Estimation: Beyond Worst-Case, Beyond Sub-Gaussian, and
   Beyond $1+\alpha$ Moments", arXiv:2311.12784, https://arxiv.org/abs/2311.12784. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_12784.HellingerTesting
public import Papers.arxiv_2311_12784.NeighborhoodOptimality
public import Papers.arxiv_2311_12784.PairConstruction

import PaperLib.InformationTheory.Renyi.Hellinger
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Main Indistinguishability Theorem and Mean Estimation Lower Bounds

This module formalizes the main technical indistinguishability result and testing-to-estimation
corollary from Dang, Lee, Song, and Valiant (`arXiv:2311.12784`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* Elementary exponential-convexity and logarithmic lower bounds (`arXiv-main.tex:893-905, 967`),
  including `sqrt_mul_add_sqrt_ge_exp` and `neg_two_mul_le_log_one_sub`.
* `\label{lem:hellinger-distance-case-1}` (`arXiv-main.tex:456-460, 870-915`): closed-form
  Hellinger affinity and logarithmic lower bound for `caseOnePartner`.
* `\label{lem:hellinger-distance-case-2}` (`arXiv-main.tex:465-469, 917-973`): shift-invariant
  Hellinger distance upper bound and logarithmic lower bound for `caseTwoPartner` across
  `target ∈ (0, 1 / 3]` (covering both `1 / 8` and `1 / 3`).
* Mean-shift lower bounds (`arXiv-main.tex:481-492` and `\label{lem:mean-shift-bound-case-small}`,
  `L495-505`) for `caseOnePartner`, `caseTwoPartner`, and `indistinguishablePartner`.
* Moment and variance preservation under `q ≤ 2 • p` (`arXiv-main.tex:200-201, 231, 283`).
* `\label{thm:main}` (`arXiv-main.tex:270-284`) and its impossibility corollary
  (`arXiv-main.tex:288-292`), together with a joint non-vacuity witness on `[0, 1]`.
-/

public section

namespace Papers.arxiv_2311_12784

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

/-! ### Elementary convexity and logarithmic inequalities (`arXiv-main.tex:893-905, 967`) -/

private theorem exp_neg_one_le_half : Real.exp (-1) ≤ 1 / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2

private theorem exp_neg_half_le_three_quarters : Real.exp (-1 / 2) ≤ 3 / 4 := by
  have hsq : Real.exp (-1 / 2) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by
    calc Real.exp (-1 / 2) ^ 2 = Real.exp (-1 / 2 + -1 / 2) := by rw [sq, ← Real.exp_add]
      _ = Real.exp (-1) := by ring_nf
      _ ≤ 1 / 2 := exp_neg_one_le_half
      _ ≤ (3 / 4 : ℝ) ^ 2 := by norm_num
  have habs := sq_le_sq.mp hsq
  rwa [abs_of_pos (Real.exp_pos _), abs_of_pos (by norm_num)] at habs

private theorem half_log_four_mul_le {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hc : c ≤ 1 / 4) : (1 / 2 : ℝ) * Real.log (4 * δ) ≤ -c * Real.log (1 / δ) := by
  have h16 : (16 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ0]; linarith
  have hlog16 : 2 * Real.log 4 ≤ Real.log (1 / δ) := by
    have h := Real.log_le_log (by norm_num) h16
    rwa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog_pos : 0 ≤ Real.log (1 / δ) := by linarith
  have hlog4δ : Real.log (4 * δ) = Real.log 4 - Real.log (1 / δ) := by
    rw [Real.log_mul (by norm_num) hδ0.ne', one_div, Real.log_inv]; ring
  rw [hlog4δ]; nlinarith

/-- The exponential threshold `Real.exp (-4)` is at most `1 / 16`. -/
theorem exp_neg_four_le_one_sixteenth : Real.exp (-4) ≤ 1 / 16 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h16 : (16 : ℝ) ≤ Real.exp 4 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ Real.exp 1 ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
      _ = Real.exp (4 * 1) := (Real.exp_nat_mul 1 4).symm
      _ = Real.exp 4 := by ring_nf
  rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h16

/-- Bivariate concavity-convexity inequality bounding `Real.exp ((lam - 1) * β)` above by the
two-point Hellinger affinity expression `√lam * β + √((1 - lam * β) * (1 - β))` on
`lam ∈ [3 / 4, 1]` and `β ∈ [0, 1]`. -/
theorem sqrt_mul_add_sqrt_ge_exp {lam β : ℝ} (hlam : lam ∈ Icc (3 / 4 : ℝ) 1)
    (hβ : β ∈ Icc (0 : ℝ) 1) :
    Real.exp ((lam - 1) * β) ≤ Real.sqrt lam * β + Real.sqrt ((1 - lam * β) * (1 - β)) := by
  have hexp_lam : Real.exp (2 * (lam - 1)) ≤ lam := by
    have hw1 : 0 ≤ 4 - 4 * lam := by linarith [hlam.2]
    have hw2 : 0 ≤ 4 * lam - 3 := by linarith [hlam.1]
    have hconv := convexOn_exp.2 (mem_univ (-1 / 2 : ℝ)) (mem_univ (0 : ℝ)) hw1 hw2 (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    rw [show (4 - 4 * lam) * (-1 / 2 : ℝ) = 2 * (lam - 1) by ring] at hconv
    calc Real.exp (2 * (lam - 1))
        ≤ (4 - 4 * lam) * Real.exp (-1 / 2) + (4 * lam - 3) := hconv
      _ ≤ (4 - 4 * lam) * (3 / 4) + (4 * lam - 3) := by
          gcongr; exact exp_neg_half_le_three_quarters
      _ = lam := by ring
  have hexp_sqrt : Real.exp (lam - 1) ≤ Real.sqrt lam := by
    have hsq : Real.exp (lam - 1) ^ 2 = Real.exp (2 * (lam - 1)) := by
      rw [sq, ← Real.exp_add]; ring_nf
    calc Real.exp (lam - 1)
        = Real.sqrt (Real.exp (lam - 1) ^ 2) := (Real.sqrt_sq (Real.exp_pos _).le).symm
      _ ≤ Real.sqrt lam := Real.sqrt_le_sqrt (hsq ▸ hexp_lam)
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2
  have hc := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (lam - 1)) h1β hβ.1 (sub_add_cancel 1 β)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hc
  have hconv_β : Real.exp ((lam - 1) * β) ≤ (1 - β) + Real.sqrt lam * β := by
    rw [mul_comm (lam - 1) β]; linarith [mul_le_mul_of_nonneg_left hexp_sqrt hβ.1]
  have h1β_sqrt : 1 - β ≤ Real.sqrt ((1 - lam * β) * (1 - β)) := by
    have hle : 1 - β ≤ 1 - lam * β := by nlinarith [hlam.2, hβ.1]
    calc 1 - β = Real.sqrt ((1 - β) ^ 2) := (Real.sqrt_sq h1β).symm
      _ ≤ Real.sqrt ((1 - lam * β) * (1 - β)) :=
          Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_mul_of_nonneg_right hle h1β)
  linarith

/-- Linear logarithmic lower bound `-2 * z ≤ Real.log (1 - z)` valid for all `z ∈ [0, 1 / 2]`. -/
theorem neg_two_mul_le_log_one_sub {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 2)) :
    -2 * z ≤ Real.log (1 - z) := by
  have hw1 : 0 ≤ 2 * z := by linarith [hz.1]
  have hw2 : 0 ≤ 1 - 2 * z := by linarith [hz.2]
  have hc := convexOn_exp.2 (mem_univ (-1 : ℝ)) (mem_univ (0 : ℝ)) hw1 hw2 (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_neg_one, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have hexp : Real.exp (-(2 * z)) ≤ 1 - z := by
    linarith [mul_le_mul_of_nonneg_left exp_neg_one_le_half hw1]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rw [Real.log_exp] at hlog; linarith

/-- Sharper linear logarithmic lower bound `-(6 / 5) * z ≤ Real.log (1 - z)` valid for all
`z ∈ [0, 1 / 6]`. -/
theorem neg_six_fifths_mul_le_log_one_sub {z : ℝ} (hz : z ∈ Icc (0 : ℝ) (1 / 6)) :
    -(6 / 5 : ℝ) * z ≤ Real.log (1 - z) := by
  have hexp_fifth : Real.exp (-1 / 5) ≤ 5 / 6 := by
    have hpos : (6 / 5 : ℝ) ≤ Real.exp (1 / 5) := by linarith [Real.add_one_le_exp (1 / 5 : ℝ)]
    rw [show (-1 / 5 : ℝ) = -(1 / 5 : ℝ) by ring, Real.exp_neg]
    exact (inv_anti₀ (by norm_num : (0 : ℝ) < 6 / 5) hpos).trans_eq (by norm_num)
  have hw1 : 0 ≤ 6 * z := by linarith [hz.1]
  have hw2 : 0 ≤ 1 - 6 * z := by linarith [hz.2]
  have hc := convexOn_exp.2 (mem_univ (-1 / 5 : ℝ)) (mem_univ (0 : ℝ)) hw1 hw2
    (add_sub_cancel _ _)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have hexp : Real.exp (-(6 / 5 : ℝ) * z) ≤ 1 - z := by
    rw [show -(6 / 5 : ℝ) * z = 6 * z * (-1 / 5 : ℝ) by ring]
    linarith [mul_le_mul_of_nonneg_left hexp_fifth hw1]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

/-! ### Case 1 Hellinger distance bound -/

/-- Exact closed-form Hellinger affinity
`1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ)` in terms of the standard
trimming level `stdTrimLevel n δ`. -/
theorem one_sub_sqHellingerDist_caseOnePartner {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht : stdTrimLevel n δ ∈ Ioo 0 1) :
    1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ) =
      Real.sqrt (3 / 4) * stdTrimLevel n δ +
        Real.sqrt ((1 - (3 / 4) * stdTrimLevel n δ) * (1 - stdTrimLevel n δ)) := by
  classical
  set t := stdTrimLevel n δ; set q := caseOnePartner p n δ; set S := trimmedInterval p t
  have : IsProbabilityMeasure q := isProbabilityMeasure_caseOnePartner ht
  have hq_ac : q ≪ p := fun s hs ↦ by
    rw [show q = caseOnePartner p n δ from rfl, caseOnePartner_def, add_apply, smul_apply,
      smul_apply, hs, stdTrimmed_def, trimmedDist_absolutelyContinuous p t hs]; simp
  have h1t : 0 < 1 - t := by linarith [ht.2]
  have hnum_nn : 0 ≤ (1 - (3 / 4 : ℝ) * t) / (1 - t) := div_nonneg (by linarith [ht.2]) h1t.le
  let g : ℝ → ℝ := fun x ↦
    if x ∈ S then Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) else Real.sqrt (3 / 4)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_trimmedInterval p t) measurable_const measurable_const
  have hg_int : Integrable g p := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable
      (Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) + Real.sqrt (3 / 4))
      (Filter.Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp [g]
    split_ifs <;> rw [abs_of_nonneg (Real.sqrt_nonneg _)] <;>
      linarith [Real.sqrt_nonneg ((1 - (3 / 4 : ℝ) * t) / (1 - t)), Real.sqrt_nonneg (3 / 4 : ℝ)]
  rw [one_sub_sqHellingerDist_eq_hellingerAffinity p q,
    InformationTheory.hellingerAffinity_eq_integral_of_ac Measure.AbsolutelyContinuous.rfl hq_ac]
  have hae : (fun x ↦ Real.sqrt ((p.rnDeriv p x).toReal * (q.rnDeriv p x).toReal)) =ᵐ[p] g := by
    filter_upwards [p.rnDeriv_self, rnDeriv_caseOnePartner_ae (p := p) ht] with x hxp hxq
    rw [hxp, ENNReal.toReal_one, one_mul]; dsimp [g, S, t]
    split_ifs with hx
    · rw [hxq.1 hx, ENNReal.toReal_ofReal hnum_nn]
    · rw [hxq.2 hx, ENNReal.toReal_ofReal (by norm_num)]
  rw [integral_congr_ae hae, ← integral_add_compl (measurableSet_trimmedInterval p t) hg_int]
  have hS_int : ∫ x in S, g x ∂p = (1 - t) * Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) := by
    have hc : ∫ x in S, g x ∂p = ∫ _ in S, Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) ∂p :=
      setIntegral_congr_fun (measurableSet_trimmedInterval p t) fun x hx ↦ by simp [g, S, hx]
    rw [hc, setIntegral_const, smul_eq_mul, measureReal_trimmedInterval ht]
  have hSc_int : ∫ x in Sᶜ, g x ∂p = t * Real.sqrt (3 / 4) := by
    have hc : ∫ x in Sᶜ, g x ∂p = ∫ _ in Sᶜ, Real.sqrt (3 / 4) ∂p :=
      setIntegral_congr_fun (measurableSet_trimmedInterval p t).compl fun x (hx : x ∉ S) ↦ by
        simp [g, hx]
    rw [hc, setIntegral_const, smul_eq_mul, measureReal_compl_trimmedInterval ht]
  have hsqrt_prod : (1 - t) * Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) =
      Real.sqrt ((1 - (3 / 4 : ℝ) * t) * (1 - t)) := by
    calc (1 - t) * Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t))
        = Real.sqrt ((1 - t) ^ 2) * Real.sqrt ((1 - (3 / 4 : ℝ) * t) / (1 - t)) := by
            rw [Real.sqrt_sq h1t.le]
      _ = Real.sqrt ((1 - t) ^ 2 * ((1 - (3 / 4 : ℝ) * t) / (1 - t))) :=
            (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((1 - (3 / 4 : ℝ) * t) * (1 - t)) := by congr 1; field_simp [h1t.ne']
  rw [hS_int, hSc_int, hsqrt_prod]; ring

/-- Logarithmic Hellinger affinity lower bound for `caseOnePartner`: when `0 < n`,
`0 < δ ≤ 1 / 16`, and `Real.log (1 / δ) / n ≤ 1`,
`1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ)` is strictly positive and its
logarithm is at least `(1 / (2 * n)) * Real.log (4 * δ)`. -/
theorem hellinger_log_caseOnePartner {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    0 < 1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ)) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set t := stdTrimLevel n δ
  have ht : t ∈ Ioo 0 1 :=
    stdTrimLevel_mem_Ioo hn hδ0 (by linarith) (stdTrimLevel_lt_one_of_le hbd)
  have hexp_le : Real.exp (((3 / 4 : ℝ) - 1) * t) ≤
      1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ) := by
    rw [one_sub_sqHellingerDist_caseOnePartner ht]
    exact sqrt_mul_add_sqrt_ge_exp ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩
  refine ⟨lt_of_lt_of_le (Real.exp_pos _) hexp_le, ?_⟩
  have hlog_ge : ((3 / 4 : ℝ) - 1) * t ≤
      Real.log (1 - InformationTheory.sqHellingerDist p (caseOnePartner p n δ)) := by
    have h := Real.log_le_log (Real.exp_pos _) hexp_le; rwa [Real.log_exp] at h
  have hnum := half_log_four_mul_le hδ0 hδ1 (c := 9 / 80) (by norm_num)
  have hdiv : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤ ((3 / 4 : ℝ) - 1) * t := by
    rw [show t = 0.45 * Real.log (1 / δ) / (n : ℝ) from stdTrimLevel_def n δ,
      show (1 / (2 * (n : ℝ))) * Real.log (4 * δ) =
        ((1 / 2 : ℝ) * Real.log (4 * δ)) / (n : ℝ) by ring,
      show ((3 / 4 : ℝ) - 1) * (0.45 * Real.log (1 / δ) / (n : ℝ)) =
        (-(9 / 80 : ℝ) * Real.log (1 / δ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
  exact hdiv.trans hlog_ge

/-! ### Case 2 Hellinger distance bound -/

/-- Shift invariance of `InformationTheory.sqHellingerDist` for `caseTwoPartner`: translating back
to `distMean p` preserves the squared Hellinger distance from `centeredMeasure p`. -/
theorem sqHellingerDist_caseTwoPartner_eq (p : Measure ℝ) [IsProbabilityMeasure p]
    (n : ℕ) (δ target : ℝ) :
    InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target) =
      InformationTheory.sqHellingerDist (centeredMeasure p)
        (normalizedSkewMeasure (centeredMeasure p) (skewParam p n δ target)) := by
  set p₀ := centeredMeasure p
  set q₀ := normalizedSkewMeasure p₀ (skewParam p n δ target)
  let e : ℝ ≃ᵐ ℝ := MeasurableEquiv.addRight (distMean p)
  have : IsProbabilityMeasure p₀ := isProbabilityMeasure_centeredMeasure
  have : IsProbabilityMeasure q₀ := isProbabilityMeasure_normalizedSkewMeasure p₀ _
  have hp_map : p₀.map e = p := by
    rw [show p₀ = p.map (· - distMean p) from centeredMeasure_def p,
      Measure.map_map e.measurable (by fun_prop),
      show (⇑e ∘ fun x : ℝ ↦ x - distMean p) = id from funext fun x ↦ by simp [e, sub_add_cancel],
      Measure.map_id]
  have hq_map : q₀.map e = caseTwoPartner p n δ target := by rw [caseTwoPartner_def]; rfl
  have : IsProbabilityMeasure (caseTwoPartner p n δ target) := by
    rw [← hq_map]; exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have haff : InformationTheory.hellingerAffinity p (caseTwoPartner p n δ target) =
      InformationTheory.hellingerAffinity p₀ q₀ := by
    rw [← hq_map, ← hellingerAffinity_map_measurableEquiv e p₀ q₀, hp_map]
  rw [sqHellingerDist_eq_one_sub_hellingerAffinity,
    sqHellingerDist_eq_one_sub_hellingerAffinity, haff]

/-- Normalizing `chosenSkewMeasure` does not increase the squared Hellinger distance from any
probability measure `μ`. -/
theorem sqHellingerDist_normalizedSkewMeasure_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (a : ℝ) :
    InformationTheory.sqHellingerDist μ (normalizedSkewMeasure μ a) ≤
      InformationTheory.sqHellingerDist μ (chosenSkewMeasure μ a) := by
  have : IsFiniteMeasure (chosenSkewMeasure μ a) := by
    rw [chosenSkewMeasure_def]; split_ifs <;> exact isFiniteMeasure_skewedMeasure μ _
  rw [normalizedSkewMeasure_def]
  exact sqHellingerDist_smul_le μ (chosenSkewMeasure μ a)
    (chosenSkewMeasure_real_univ_ge_one μ a)

/-- Pointwise quadratic bound `(1 - √(tiltWeight u x))^2 ≤ min 1 ((u * x)^2)` for the clamped
linear tilt weight. -/
theorem one_sub_sqrt_tiltWeight_sq_le (u x : ℝ) :
    (1 - Real.sqrt (tiltWeight u x)) ^ 2 ≤ min 1 ((u * x) ^ 2) := by
  set y := min (1 : ℝ) (max (-1) (u * x))
  have hy_lo : -1 ≤ y := le_min (by norm_num) (le_max_left (-1) (u * x))
  set s := Real.sqrt (1 + y)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 + y := Real.sq_sqrt (by linarith)
  have hle_y2 : (1 - s) ^ 2 ≤ y ^ 2 := by
    rw [show y = s ^ 2 - 1 by linarith]
    nlinarith [mul_nonneg (sq_nonneg (s - 1)) hs0, mul_nonneg (sq_nonneg (s - 1)) (sq_nonneg s)]
  have hy2_eq : y ^ 2 = min 1 ((u * x) ^ 2) := by
    dsimp [y]
    rcases le_total (u * x) (-1) with h1 | h1
    · rw [max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        min_eq_left (by nlinarith : 1 ≤ (u * x) ^ 2)]; norm_num
    · rcases le_total (u * x) 1 with h2 | h2
      · rw [max_eq_right h1, min_eq_right h2, min_eq_right (by nlinarith : (u * x) ^ 2 ≤ 1)]
      · rw [max_eq_right h1, min_eq_left h2, min_eq_left (by nlinarith : 1 ≤ (u * x) ^ 2)]
        norm_num
  rw [tiltWeight_def]; exact hle_y2.trans_eq hy2_eq
/-- Pointwise domination `min 1 ((a * x)^2) ≤ a * (x * min 1 (max (-1) (a * x)))`. -/
theorem min_one_mul_sq_le_tiltIntegrand (a x : ℝ) :
    min 1 ((a * x) ^ 2) ≤ a * (x * min 1 (max (-1) (a * x))) := by
  set t := a * x
  suffices min 1 (t ^ 2) ≤ t * min 1 (max (-1) t) by simpa [t, mul_assoc] using this
  rcases le_total t (-1) with h1 | h1
  · rw [min_eq_left (by nlinarith), max_eq_left h1, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    linarith
  · rcases le_total t 1 with h2 | h2
    · rw [min_eq_right (by nlinarith), max_eq_right h1, min_eq_right h2]; linarith [sq t]
    · rw [min_eq_left (by nlinarith), max_eq_right h1, min_eq_left h2]; linarith
/-- Squared Hellinger distance between a finite-mean measure `μ` and `skewedMeasure μ (±a)` is at
most `(a / 2) * skewFirstMomentShift μ a`. -/
theorem sqHellingerDist_skewedMeasure_le {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : Integrable id μ) (a u : ℝ) (hu : u = a ∨ u = -a) :
    InformationTheory.sqHellingerDist μ (skewedMeasure μ u) ≤
      (a / 2) * skewFirstMomentShift μ a := by
  have htw_meas : Measurable (tiltWeight u) := by
    rw [show tiltWeight u = fun x ↦ 1 + min 1 (max (-1) (u * x)) from funext (tiltWeight_def u)]
    exact measurable_const.add
      (measurable_const.min (measurable_const.max (measurable_const.mul measurable_id)))
  have htw_int : Integrable (tiltWeight u) μ :=
    Integrable.of_bound htw_meas.aestronglyMeasurable 2 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (tiltWeight_nonneg u x)]; exact tiltWeight_le_two u x)
  have hsq_int : Integrable (fun x : ℝ ↦ (1 - Real.sqrt (tiltWeight u x)) ^ 2) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact (one_sub_sqrt_tiltWeight_sq_le u x).trans (min_le_left _ _))
  have hmin_int : Integrable (fun x : ℝ ↦ min 1 ((a * x) ^ 2)) μ :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (le_min (by norm_num) (sq_nonneg _))]
      exact min_le_left _ _)
  have htilt_int : Integrable (fun x : ℝ ↦ x * min 1 (max (-1) (a * x))) μ :=
    hμ.mono (by fun_prop) (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, id_eq]
      exact mul_le_of_le_one_right (abs_nonneg x)
        (abs_le.mpr ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩))
  have hu_sq : ∀ x : ℝ, min 1 ((u * x) ^ 2) = min 1 ((a * x) ^ 2) := fun x ↦ by
    rcases hu with rfl | rfl <;> ring_nf
  rw [skewedMeasure_def, sqHellingerDist_withDensity μ htw_meas.aemeasurable
    (Filter.Eventually.of_forall (tiltWeight_nonneg u)) htw_int]
  have hint1 : ∫ x, (1 - Real.sqrt (tiltWeight u x)) ^ 2 ∂μ ≤ ∫ x, min 1 ((a * x) ^ 2) ∂μ :=
    integral_mono hsq_int hmin_int fun x ↦ by
      rw [← hu_sq x]; exact one_sub_sqrt_tiltWeight_sq_le u x
  have hint2 : ∫ x, min 1 ((a * x) ^ 2) ∂μ ≤ a * skewFirstMomentShift μ a := by
    rw [skewFirstMomentShift_def, ← integral_const_mul]
    exact integral_mono hmin_int (htilt_int.const_mul a) (min_one_mul_sq_le_tiltIntegrand a)
  linarith [hint1.trans hint2]
/-- Explicit upper bound
`InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target) ≤ (target / 2) * (ld / n)` for
Case 2 across all `target ∈ (0, 0.45]`. -/
theorem sqHellingerDist_caseTwoPartner_le {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target) (htgt1 : target ≤ 0.45) :
    InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target) ≤
      (target / 2) * (Real.log (1 / δ) / (n : ℝ)) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  set p₀ := centeredMeasure p; set a := skewParam p n δ target
  have hp₀ : IsAtomlessFiniteMeanDist p₀ := isAtomlessFiniteMeanDist_centeredMeasure hp
  have := hp₀.isProbabilityMeasure
  have ha_le := skewParam_le_aMax hp hn hδ0 hδ1 ht_le htgt0 htgt1
  have ha_eq := skewParam_eq hp hn hδ0 hδ1 ht_le htgt0 htgt1
  have hchosen : InformationTheory.sqHellingerDist p₀ (chosenSkewMeasure p₀ a) ≤
      (a / 2) * skewFirstMomentShift p₀ a := by
    rw [chosenSkewMeasure_def]; split_ifs
    · exact sqHellingerDist_skewedMeasure_le hp₀.integrable_id a a (Or.inl rfl)
    · exact sqHellingerDist_skewedMeasure_le hp₀.integrable_id a (-a) (Or.inr rfl)
  have hσ_pos : 0 < distStdDev (stdTrimmed n δ p) := by
    rw [stdTrimmed_def]
    exact distStdDev_pos_trimmedDist ⟨stdTrimLevel_pos hn hδ0 hδ1, by linarith⟩
  have hld_nn : 0 ≤ Real.log (1 / δ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (one_le_one_div hδ0 hδ1.le)) (Nat.cast_nonneg n)
  calc InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target)
      = InformationTheory.sqHellingerDist p₀ (normalizedSkewMeasure p₀ a) :=
          sqHellingerDist_caseTwoPartner_eq p n δ target
    _ ≤ InformationTheory.sqHellingerDist p₀ (chosenSkewMeasure p₀ a) :=
          sqHellingerDist_normalizedSkewMeasure_le p₀ a
    _ ≤ (a / 2) * skewFirstMomentShift p₀ a := hchosen
    _ = (a / 2) *
          (target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) := by
          rw [ha_eq]
    _ ≤ (((distStdDev (stdTrimmed n δ p))⁻¹ * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) / 2) *
          (target * distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) := by
          gcongr
    _ = (target / 2) * (Real.sqrt (Real.log (1 / δ) / (n : ℝ))) ^ 2 := by field_simp [hσ_pos.ne']
    _ = (target / 2) * (Real.log (1 / δ) / (n : ℝ)) := by rw [Real.sq_sqrt hld_nn]
/-- Logarithmic Hellinger affinity lower bound for `caseTwoPartner` across all
`target ∈ (0, 1 / 3]`: when `0 < n`, `0 < δ ≤ 1 / 16`, and `Real.log (1 / δ) / n ≤ 1`,
`1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target)` is strictly positive and
its logarithm is at least `(1 / (2 * n)) * Real.log (4 * δ)`. -/
theorem hellinger_log_caseTwoPartner {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) (htgt : target ∈ Ioc (0 : ℝ) (1 / 3)) :
    0 < 1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target)) := by
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; nlinarith
  set z := InformationTheory.sqHellingerDist p (caseTwoPartner p n δ target)
  have hz0 : 0 ≤ z := InformationTheory.sqHellingerDist_nonneg _ _
  have hld_nn : 0 ≤ Real.log (1 / δ) / (n : ℝ) :=
    div_nonneg (Real.log_nonneg (one_le_one_div hδ0 (by linarith))) (Nat.cast_nonneg n)
  have hz_le := sqHellingerDist_caseTwoPartner_le hp hn hδ0 (by linarith) ht_le htgt.1
    (htgt.2.trans (by norm_num))
  have hz_sixth : z ≤ (1 / 6 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) :=
    hz_le.trans (mul_le_mul_of_nonneg_right (by linarith [htgt.2]) hld_nn)
  have hz_mem : z ∈ Icc (0 : ℝ) (1 / 6) := ⟨hz0, by linarith⟩
  refine ⟨by linarith [hz_mem.2], ?_⟩
  have hlog_fifth : -(1 / 5 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) ≤ Real.log (1 - z) := by
    linarith [neg_six_fifths_mul_le_log_one_sub hz_mem]
  have hnum := half_log_four_mul_le hδ0 hδ1 (c := 1 / 5) (by norm_num)
  have hdiv : (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
      -(1 / 5 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) := by
    rw [show (1 / (2 * (n : ℝ))) * Real.log (4 * δ) =
          ((1 / 2 : ℝ) * Real.log (4 * δ)) / (n : ℝ) by ring,
      show -(1 / 5 : ℝ) * (Real.log (1 / δ) / (n : ℝ)) =
          (-(1 / 5 : ℝ) * Real.log (1 / δ)) / (n : ℝ) by ring]
    exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
  exact hdiv.trans hlog_fifth
/-- Specialization of `hellinger_log_caseTwoPartner` at `target = 1 / 8`. -/
theorem hellinger_log_caseTwoPartner_one_eighth {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    0 < 1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ (1 / 8)) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ (1 / 8))) :=
  hellinger_log_caseTwoPartner hp hn hδ0 hδ1 hbd ⟨by norm_num, by norm_num⟩
/-- Specialization of `hellinger_log_caseTwoPartner` at `target = 1 / 3`. -/
theorem hellinger_log_caseTwoPartner_one_third {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    0 < 1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ (1 / 3)) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p (caseTwoPartner p n δ (1 / 3))) :=
  hellinger_log_caseTwoPartner hp hn hδ0 hδ1 hbd ⟨by norm_num, le_rfl⟩
/-- Combined logarithmic Hellinger affinity lower bound for
`indistinguishablePartner p n δ target` across all `target ∈ (0, 1 / 3]`. -/
theorem hellinger_log_indistinguishablePartner {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) (htgt : target ∈ Ioc (0 : ℝ) (1 / 3)) :
    0 < 1 - InformationTheory.sqHellingerDist p (indistinguishablePartner p n δ target) ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log
          (1 - InformationTheory.sqHellingerDist p (indistinguishablePartner p n δ target)) := by
  rw [indistinguishablePartner_def]; split_ifs
  · exact hellinger_log_caseOnePartner hp hn hδ0 hδ1 hbd
  · exact hellinger_log_caseTwoPartner hp hn hδ0 hδ1 hbd htgt

/-! ### Mean-shift lower bounds (`L481-505`) -/

/-- Mean-shift lower bound in the large trimmed-mean-shift regime: if `isLargeMeanShiftCase p n δ`
holds, then `|distMean (caseOnePartner p n δ) - distMean p| ≥ (1 / 8) * errorFn n δ p`. -/
theorem mean_shift_caseOnePartner_ge {p : Measure ℝ} (hp : Integrable id p) {n : ℕ} {δ : ℝ}
    (hcase : isLargeMeanShiftCase p n δ) :
    (1 / 8 : ℝ) * errorFn n δ p ≤ |distMean (caseOnePartner p n δ) - distMean p| := by
  rw [distMean_caseOnePartner_sub hp n δ, abs_sub_comm, errorFn_def]
  rw [isLargeMeanShiftCase_iff] at hcase; linarith

/-- Parametric mean-shift lower bound in the small trimmed-mean-shift regime
(`¬ isLargeMeanShiftCase`) for any `target ∈ (0, 0.45]`. -/
theorem mean_shift_caseTwoPartner_ge {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ target : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (htgt0 : 0 < target) (htgt1 : target ≤ 0.45)
    (hcase : ¬ isLargeMeanShiftCase p n δ) :
    (target / (4 * Real.sqrt 4.5)) * errorFn n δ p ≤
      |distMean (caseTwoPartner p n δ target) - distMean p| := by
  have hle : |distMean p - distMean (stdTrimmed n δ p)| ≤
      distStdDev (stdTrimmed n δ p) * Real.sqrt (4.5 * Real.log (1 / δ) / (n : ℝ)) :=
    not_lt.mp (hcase ∘ (isLargeMeanShiftCase_iff p n δ).mpr)
  have herr : errorFn n δ p ≤
      2 * Real.sqrt 4.5 *
        (distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ))) := by
    rw [mul_div_assoc, Real.sqrt_mul (by norm_num)] at hle
    rw [errorFn_def, mul_div_assoc, Real.sqrt_mul (by norm_num)]; nlinarith
  have hsub := caseTwoPartner_mean_sub_ge hp hn hδ0 hδ1 ht_le htgt0 htgt1
  have hs45 : 0 < Real.sqrt 4.5 := Real.sqrt_pos.mpr (by norm_num)
  calc (target / (4 * Real.sqrt 4.5)) * errorFn n δ p
      ≤ (target / (4 * Real.sqrt 4.5)) *
          (2 * Real.sqrt 4.5 *
            (distStdDev (stdTrimmed n δ p) * Real.sqrt (Real.log (1 / δ) / (n : ℝ)))) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
    _ = (target / 2 : ℝ) * distStdDev (stdTrimmed n δ p) *
          Real.sqrt (Real.log (1 / δ) / (n : ℝ)) := by field_simp [hs45.ne']; ring
    _ ≤ |distMean (caseTwoPartner p n δ target) - distMean p| := hsub

private theorem one_div_68_le_one_div_32_sqrt_45 :
    (1 / 68 : ℝ) ≤ 1 / (32 * Real.sqrt 4.5) := by
  have hsq : (32 * Real.sqrt 4.5) ^ 2 ≤ (68 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have habs := sq_le_sq.mp hsq
  rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at habs
  exact one_div_le_one_div_of_le (by positivity) habs

private theorem one_div_32_le_one_div_12_sqrt_45 :
    (1 / 32 : ℝ) ≤ (1 / 3 : ℝ) / (4 * Real.sqrt 4.5) := by
  rw [show (1 / 3 : ℝ) / (4 * Real.sqrt 4.5) = 1 / (12 * Real.sqrt 4.5) by ring]
  have hsq : (12 * Real.sqrt 4.5) ^ 2 ≤ (32 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have habs := sq_le_sq.mp hsq
  rw [abs_of_pos (by positivity), abs_of_pos (by norm_num)] at habs
  exact one_div_le_one_div_of_le (by positivity) habs

/-- Mean-shift lower bounds in Case 2 at the literal target `1 / 8`: the mean separation is at
least `(1 / (32 * √4.5)) * errorFn n δ p`, hence at least `(1 / 68) * errorFn n δ p`. -/
theorem mean_shift_caseTwoPartner_one_eighth_ge {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (hcase : ¬ isLargeMeanShiftCase p n δ) :
    (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤
        |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| ∧
      (1 / 68 : ℝ) * errorFn n δ p ≤
        |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| := by
  have h1 : (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤
      |distMean (caseTwoPartner p n δ (1 / 8)) - distMean p| := by
    rw [show (1 / (32 * Real.sqrt 4.5)) = (1 / 8 : ℝ) / (4 * Real.sqrt 4.5) by ring]
    exact mean_shift_caseTwoPartner_ge hp hn hδ0 hδ1 ht_le (by norm_num) (by norm_num) hcase
  exact ⟨h1, (mul_le_mul_of_nonneg_right one_div_68_le_one_div_32_sqrt_45
    (errorFn_nonneg n δ p)).trans h1⟩

/-- Mean-shift lower bound in Case 2 at the adjusted target `1 / 3`, achieving the exact constant
`(1 / 32) * errorFn n δ p`. -/
theorem mean_shift_caseTwoPartner_one_third_ge {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) (hcase : ¬ isLargeMeanShiftCase p n δ) :
    (1 / 32 : ℝ) * errorFn n δ p ≤
      |distMean (caseTwoPartner p n δ (1 / 3)) - distMean p| :=
  (mul_le_mul_of_nonneg_right one_div_32_le_one_div_12_sqrt_45 (errorFn_nonneg n δ p)).trans
    (mean_shift_caseTwoPartner_ge hp hn hδ0 hδ1 ht_le (by norm_num) (by norm_num) hcase)

/-- Combined mean-shift lower bounds for `indistinguishablePartner p n δ (1 / 8)` across both
regimes. -/
theorem mean_shift_indistinguishablePartner_one_eighth_ge {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) :
    (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤
        |distMean (indistinguishablePartner p n δ (1 / 8)) - distMean p| ∧
      (1 / 68 : ℝ) * errorFn n δ p ≤
        |distMean (indistinguishablePartner p n δ (1 / 8)) - distMean p| := by
  have herr_nn : 0 ≤ errorFn n δ p := errorFn_nonneg n δ p
  have hlt8 : (1 / (32 * Real.sqrt 4.5)) ≤ (1 / 8 : ℝ) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 4.5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hmain : (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤
      |distMean (indistinguishablePartner p n δ (1 / 8)) - distMean p| := by
    rw [indistinguishablePartner_def]; split_ifs with hcase
    · exact (mul_le_mul_of_nonneg_right hlt8 herr_nn).trans
        (mean_shift_caseOnePartner_ge hp.integrable_id hcase)
    · exact (mean_shift_caseTwoPartner_one_eighth_ge hp hn hδ0 hδ1 ht_le hcase).1
  exact ⟨hmain, (mul_le_mul_of_nonneg_right one_div_68_le_one_div_32_sqrt_45 herr_nn).trans hmain⟩

/-- Combined mean-shift lower bound `(1 / 32) * errorFn n δ p` for
`indistinguishablePartner p n δ (1 / 3)` across both regimes. -/
theorem mean_shift_indistinguishablePartner_one_third_ge {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ht_le : stdTrimLevel n δ ≤ 1 / 2) :
    (1 / 32 : ℝ) * errorFn n δ p ≤
      |distMean (indistinguishablePartner p n δ (1 / 3)) - distMean p| := by
  rw [indistinguishablePartner_def]; split_ifs with hcase
  · exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 32 : ℝ) ≤ 1 / 8)
      (errorFn_nonneg n δ p)).trans (mean_shift_caseOnePartner_ge hp.integrable_id hcase)
  · exact mean_shift_caseTwoPartner_one_third_ge hp hn hδ0 hδ1 ht_le hcase

/-! ### Moment and variance preservation (`arXiv-main.tex:200-201, 231, 283`) -/

/-- Any measure `q ≤ 2 • p` preserves `L^r` moment finiteness `MemLp id r` from `p` for every
`r : ℝ≥0∞` (including fractional `(1 + α)`-th moments). -/
theorem memLp_id_of_le_two_smul {p q : Measure ℝ} (hq : q ≤ ENNReal.ofReal 2 • p) {r : ℝ≥0∞}
    (hp : MemLp id r p) : MemLp id r q :=
  (hp.smul_measure ENNReal.ofReal_ne_top).mono_measure hq

/-- If `p` and `q` are probability measures with `q ≤ 2 • p` and `MemLp id 2 p`, then
`variance id q ≤ 2 * variance id p`. -/
theorem variance_le_two_mul_of_le_two_smul {p q : Measure ℝ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] (hq : q ≤ ENNReal.ofReal 2 • p) (hp : MemLp id 2 p) :
    variance id q ≤ 2 * variance id p := by
  have hq_mem : MemLp id 2 q := memLp_id_of_le_two_smul hq hp
  have hsq_int : Integrable (fun x : ℝ ↦ (x - distMean p) ^ 2) (ENNReal.ofReal 2 • p) :=
    (hp.sub (memLp_const (distMean p))).integrable_sq.smul_measure ENNReal.ofReal_ne_top
  calc variance id q
      ≤ ∫ x, (x - distMean p) ^ 2 ∂q := variance_id_le_integral_sub_sq hq_mem (distMean p)
    _ ≤ ∫ x, (x - distMean p) ^ 2 ∂(ENNReal.ofReal 2 • p) :=
          integral_mono_measure hq (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsq_int
    _ = 2 * ∫ x, (x - distMean p) ^ 2 ∂p := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num), smul_eq_mul]
    _ = 2 * variance id p := by
          rw [variance_eq_integral measurable_id.aemeasurable]; simp only [id_eq, ← distMean_def]

/-- `indistinguishablePartner` preserves `MemLp id r` for all `r : ℝ≥0∞` whenever
`stdTrimLevel n δ ∈ (0, 4 / 5]`. -/
theorem memLp_id_indistinguishablePartner {p : Measure ℝ} [IsProbabilityMeasure p]
    [NullSingletonClass p] {n : ℕ} {δ : ℝ} (ht0 : 0 < stdTrimLevel n δ)
    (ht1 : stdTrimLevel n δ ≤ 4 / 5) (target : ℝ) {r : ℝ≥0∞} (hp : MemLp id r p) :
    MemLp id r (indistinguishablePartner p n δ target) :=
  memLp_id_of_le_two_smul (indistinguishablePartner_le_two_smul ht0 ht1 target) hp

/-! ### Main theorem and impossibility corollary (`L270-292`) -/

/-- Full indistinguishability and tail-preservation properties for the literal construction
`indistinguishablePartner p n δ (1 / 8)`. -/
theorem main_indistinguishability_one_eighth {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    let q := indistinguishablePartner p n δ (1 / 8)
    IsAtomlessFiniteMeanDist q ∧ q ≠ p ∧
      (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      (1 / 68 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ IndistinguishableAt n δ p q ∧
      (MemLp id 2 p → variance id q ≤ 2 * variance id p) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; nlinarith
  have ht0 : 0 < stdTrimLevel n δ := stdTrimLevel_pos hn hδ0 (by linarith)
  set q := indistinguishablePartner p n δ (1 / 8)
  have hq : IsAtomlessFiniteMeanDist q :=
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ⟨ht0, by linarith⟩ (1 / 8)
  have := hq.isProbabilityMeasure
  have hhel := hellinger_log_indistinguishablePartner hp hn hδ0 hδ1 hbd
    (target := 1 / 8) ⟨by norm_num, by norm_num⟩
  have hmean := mean_shift_indistinguishablePartner_one_eighth_ge hp hn hδ0 (by linarith) ht_le
  have hle2 : q ≤ ENNReal.ofReal 2 • p :=
    indistinguishablePartner_le_two_smul ht0 (by linarith) (1 / 8)
  exact ⟨hq,
    indistinguishablePartner_ne_self hp hn hδ0 (by linarith) ht_le (by norm_num) (by norm_num),
    hmean.1, hmean.2, hhel.1, hhel.2, hle2,
    rnDeriv_indistinguishablePartner_le_two ht0 (by linarith) (1 / 8),
    indistinguishableAt_of_hellinger_log hn hδ0 (by linarith) hhel.1 hhel.2,
    variance_le_two_mul_of_le_two_smul hle2⟩
/-- Main indistinguishability theorem for `indistinguishablePartner p n δ (1 / 3)`, achieving the
exact `(1 / 32) * errorFn n δ p` mean-separation constant alongside Hellinger
indistinguishability, bounded Radon–Nikodym derivative `≤ 2`, and variance bound
`≤ 2 * variance id p`. -/
theorem main_indistinguishability {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    let q := indistinguishablePartner p n δ (1 / 3)
    IsAtomlessFiniteMeanDist q ∧ q ≠ p ∧
      (1 / 32 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ IndistinguishableAt n δ p q ∧
      (MemLp id 2 p → variance id q ≤ 2 * variance id p) := by
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have ht_le : stdTrimLevel n δ ≤ 1 / 2 := by rw [stdTrimLevel_def, mul_div_assoc]; nlinarith
  have ht0 : 0 < stdTrimLevel n δ := stdTrimLevel_pos hn hδ0 (by linarith)
  set q := indistinguishablePartner p n δ (1 / 3)
  have hq : IsAtomlessFiniteMeanDist q :=
    isAtomlessFiniteMeanDist_indistinguishablePartner hp ⟨ht0, by linarith⟩ (1 / 3)
  have := hq.isProbabilityMeasure
  have hhel := hellinger_log_indistinguishablePartner hp hn hδ0 hδ1 hbd
    (target := 1 / 3) ⟨by norm_num, le_rfl⟩
  have hle2 : q ≤ ENNReal.ofReal 2 • p :=
    indistinguishablePartner_le_two_smul ht0 (by linarith) (1 / 3)
  exact ⟨hq,
    indistinguishablePartner_ne_self hp hn hδ0 (by linarith) ht_le (by norm_num) (by norm_num),
    mean_shift_indistinguishablePartner_one_third_ge hp hn hδ0 (by linarith) ht_le,
    hhel.1, hhel.2, hle2,
    rnDeriv_indistinguishablePartner_le_two ht0 (by linarith) (1 / 3),
    indistinguishableAt_of_hellinger_log hn hδ0 (by linarith) hhel.1 hhel.2,
    variance_le_two_mul_of_le_two_smul hle2⟩
/-- Existential statement of the main indistinguishability theorem: for every atomless finite-mean
distribution `p`, there exists a distinct atomless finite-mean distribution `q` separated in mean
by at least `(1 / 32) * errorFn n δ p`, indistinguishable from `p` at `(n, δ)`, dominated by
`2 • p` (preserving all `L^r` moments), and having variance at most `2 * variance id p`. -/
theorem exists_indistinguishable_partner {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) :
    ∃ q : Measure ℝ, IsAtomlessFiniteMeanDist q ∧ q ≠ p ∧
      (1 / 32 : ℝ) * errorFn n δ p ≤ |distMean q - distMean p| ∧
      0 < 1 - InformationTheory.sqHellingerDist p q ∧
      (1 / (2 * (n : ℝ))) * Real.log (4 * δ) ≤
        Real.log (1 - InformationTheory.sqHellingerDist p q) ∧
      q ≤ ENNReal.ofReal 2 • p ∧ (∀ᵐ x ∂p, q.rnDeriv p x ≤ 2) ∧ IndistinguishableAt n δ p q ∧
      (∀ r : ℝ≥0∞, MemLp id r p → MemLp id r q) ∧
      (MemLp id 2 p → variance id q ≤ 2 * variance id p) := by
  have hm := main_indistinguishability hp hn hδ0 hδ1 hbd
  exact ⟨indistinguishablePartner p n δ (1 / 3), hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1,
    hm.2.2.2.2.1, hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.1,
    fun _ ↦ memLp_id_of_le_two_smul hm.2.2.2.2.2.1, hm.2.2.2.2.2.2.2.2⟩
/-- Testing-to-estimation reduction for distinct indistinguishable distributions `p` and `q`: if
`r₁ + r₂ ≤ |distMean p - distMean q|` and `IndistinguishableAt n δ p q`, no Markov-kernel
estimator achieves `< r₁` on `p` and `≤ r₂` on `q`. -/
theorem not_achievesErrorLt_and_achievesErrorLe {n : ℕ} {δ r₁ r₂ : ℝ} {p q : Measure ℝ}
    [IsProbabilityMeasure p] [IsProbabilityMeasure q] (hne : q ≠ p)
    (hsep : r₁ + r₂ ≤ |distMean p - distMean q|) (hind : IndistinguishableAt n δ p q)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    ¬ (AchievesErrorLt κ p r₁ δ ∧ AchievesErrorLe κ q r₂ δ) := by
  classical
  rintro ⟨hp_lt, hq_le⟩
  let ε : Measure ℝ → ℝ := fun μ ↦ if μ = p then r₁ else r₂
  have hpb : NeighborhoodParetoBound {p} (fun _ ↦ {q}) ε n δ := by
    refine neighborhoodParetoBound_singleton_of_indistinguishable
      (fun μ hμ ↦ by rw [mem_singleton_iff.mp hμ]; infer_instance) (fun _ ↦ q) fun μ hμ ↦ ?_
    rw [mem_singleton_iff.mp hμ]; exact ⟨inferInstance, hne, by simp [ε, hne, hsep], hind⟩
  exact (neighborhoodParetoBound_iff {p} (fun _ ↦ {q}) ε n δ).mp hpb p (mem_singleton p) κ
    inferInstance (fun μ hμ ↦ by rw [mem_singleton_iff.mp hμ]; simpa [ε, hne] using hq_le)
    (by simpa [ε] using hp_lt)
/-- Strengthened estimator impossibility for `indistinguishablePartner p n δ (1 / 3)`: no Markov
kernel achieves error `< (1 / 64) * errorFn n δ p` on `p` and `≤ (1 / 64) * errorFn n δ p` on
`indistinguishablePartner p n δ (1 / 3)`. -/
theorem no_estimator_lt_and_le_one_64 {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    ¬ (AchievesErrorLt κ p ((1 / 64 : ℝ) * errorFn n δ p) δ ∧
      AchievesErrorLe κ (indistinguishablePartner p n δ (1 / 3))
        ((1 / 64 : ℝ) * errorFn n δ p) δ) := by
  have := hp.isProbabilityMeasure
  have hm := main_indistinguishability hp hn hδ0 hδ1 hbd
  have := hm.1.isProbabilityMeasure
  refine not_achievesErrorLt_and_achievesErrorLe hm.2.1 ?_ hm.2.2.2.2.2.2.2.1 κ
  rw [abs_sub_comm]; linarith [hm.2.2.1]
/-- Estimator impossibility corollary: no Markov-kernel estimator achieves error strictly less
than `(1 / 64) * errorFn n δ p` with probability `≥ 1 - δ` over `n` samples on both `p` and
`indistinguishablePartner p n δ (1 / 3)`. -/
theorem no_estimator_both_lt_one_64 {p : Measure ℝ} (hp : IsAtomlessFiniteMeanDist p)
    {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 16)
    (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1) (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    ¬ (AchievesErrorLt κ p ((1 / 64 : ℝ) * errorFn n δ p) δ ∧
      AchievesErrorLt κ (indistinguishablePartner p n δ (1 / 3))
        ((1 / 64 : ℝ) * errorFn n δ p) δ) := by
  have := (main_indistinguishability hp hn hδ0 hδ1 hbd).1.isProbabilityMeasure
  exact fun ⟨h1, h2⟩ ↦ no_estimator_lt_and_le_one_64 hp hn hδ0 hδ1 hbd κ ⟨h1, h2.to_le⟩
/-- Strengthened estimator impossibility for the literal partner
`indistinguishablePartner p n δ (1 / 8)` at `(1 / (64 * √4.5)) * errorFn n δ p` and
`(1 / 136) * errorFn n δ p`. -/
theorem no_estimator_lt_and_le_one_eighth_partner {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    ¬ (AchievesErrorLt κ p ((1 / (64 * Real.sqrt 4.5)) * errorFn n δ p) δ ∧
      AchievesErrorLe κ (indistinguishablePartner p n δ (1 / 8))
        ((1 / (64 * Real.sqrt 4.5)) * errorFn n δ p) δ) ∧
    ¬ (AchievesErrorLt κ p ((1 / 136 : ℝ) * errorFn n δ p) δ ∧
      AchievesErrorLe κ (indistinguishablePartner p n δ (1 / 8))
        ((1 / 136 : ℝ) * errorFn n δ p) δ) := by
  have := hp.isProbabilityMeasure
  have hm := main_indistinguishability_one_eighth hp hn hδ0 hδ1 hbd
  have := hm.1.isProbabilityMeasure
  refine ⟨not_achievesErrorLt_and_achievesErrorLe hm.2.1 ?_ hm.2.2.2.2.2.2.2.2.1 κ,
    not_achievesErrorLt_and_achievesErrorLe hm.2.1 ?_ hm.2.2.2.2.2.2.2.2.1 κ⟩
  · rw [abs_sub_comm, ← two_mul, show (2 : ℝ) * ((1 / (64 * Real.sqrt 4.5)) * errorFn n δ p) =
      (1 / (32 * Real.sqrt 4.5)) * errorFn n δ p by ring]; exact hm.2.2.1
  · rw [abs_sub_comm]; linarith [hm.2.2.2.1]
/-- Estimator impossibility for the literal partner `indistinguishablePartner p n δ (1 / 8)` with
strict accuracy `AchievesErrorLt` on both `p` and `q`. -/
theorem no_estimator_both_lt_one_eighth_partner {p : Measure ℝ}
    (hp : IsAtomlessFiniteMeanDist p) {n : ℕ} {δ : ℝ} (hn : 0 < n) (hδ0 : 0 < δ)
    (hδ1 : δ ≤ 1 / 16) (hbd : Real.log (1 / δ) / (n : ℝ) ≤ 1)
    (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ] :
    ¬ (AchievesErrorLt κ p ((1 / (64 * Real.sqrt 4.5)) * errorFn n δ p) δ ∧
      AchievesErrorLt κ (indistinguishablePartner p n δ (1 / 8))
        ((1 / (64 * Real.sqrt 4.5)) * errorFn n δ p) δ) ∧
    ¬ (AchievesErrorLt κ p ((1 / 136 : ℝ) * errorFn n δ p) δ ∧
      AchievesErrorLt κ (indistinguishablePartner p n δ (1 / 8))
        ((1 / 136 : ℝ) * errorFn n δ p) δ) := by
  have := (main_indistinguishability_one_eighth hp hn hδ0 hδ1 hbd).1.isProbabilityMeasure
  have h := no_estimator_lt_and_le_one_eighth_partner hp hn hδ0 hδ1 hbd κ
  exact ⟨fun ⟨h1, h2⟩ ↦ h.1 ⟨h1, h2.to_le⟩, fun ⟨h1, h2⟩ ↦ h.2 ⟨h1, h2.to_le⟩⟩

/-! ### Joint non-vacuity witness on `[0, 1]` -/

/-- Joint intended-domain non-vacuity witness instantiating the main indistinguishability theorem
and estimator impossibility corollary on `TauCeti.Probability.uniformMeasure 0 1` with strictly
positive finite variance and strictly positive `errorFn`. -/
theorem exists_main_theorem_nonvacuous_witness :
    ∃ (p : Measure ℝ) (n : ℕ) (δ : ℝ),
      p = TauCeti.Probability.uniformMeasure 0 1 ∧
      IsAtomlessFiniteMeanDist p ∧ MemLp id 2 p ∧ 0 < variance id p ∧
      0 < n ∧ 0 < δ ∧ δ ≤ 1 / 64 ∧ Real.log (1 / δ) / (n : ℝ) ≤ 1 ∧ 0 < errorFn n δ p ∧
      IsAtomlessFiniteMeanDist (indistinguishablePartner p n δ (1 / 3)) ∧
      (1 / 32 : ℝ) * errorFn n δ p ≤
        |distMean (indistinguishablePartner p n δ (1 / 3)) - distMean p| ∧
      variance id (indistinguishablePartner p n δ (1 / 3)) ≤ 2 * variance id p ∧
      (∀ (κ : Kernel (Fin n → ℝ) ℝ) [IsMarkovKernel κ],
        ¬ (AchievesErrorLt κ p ((1 / 64 : ℝ) * errorFn n δ p) δ ∧
          AchievesErrorLt κ (indistinguishablePartner p n δ (1 / 3))
            ((1 / 64 : ℝ) * errorFn n δ p) δ)) := by
  let p : Measure ℝ := TauCeti.Probability.uniformMeasure 0 1
  have hp : IsAtomlessFiniteMeanDist p := isAtomlessFiniteMeanDist_uniformMeasure_zero_one
  have := hp.isProbabilityMeasure; have := hp.nullSingletonClass
  have hmem : MemLp id 2 p := by
    refine MemLp.of_bound measurable_id.aestronglyMeasurable 1 ?_
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := 0) (b := 1)] with x hx
    rw [id_eq, Real.norm_eq_abs, abs_of_pos hx.1]; exact hx.2
  have hvar : 0 < variance id p := by
    rw [show p = TauCeti.Probability.uniformMeasure 0 1 from rfl,
      TauCeti.Probability.variance_id_uniformMeasure (by norm_num)]; norm_num
  have hbd : Real.log (1 / (1 / 64 : ℝ)) / ((10 : ℕ) : ℝ) ≤ 1 := by
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlog64 : Real.log (1 / (1 / 64 : ℝ)) ≤ 6 := by
      rw [show (1 / (1 / 64 : ℝ)) = 2 ^ 6 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith
    rw [Nat.cast_ofNat, div_le_iff₀ (by norm_num)]; linarith
  have herr : 0 < errorFn 10 (1 / 64) p :=
    errorFn_pos (by norm_num) (by norm_num) (by norm_num) (stdTrimLevel_lt_one_of_le hbd)
  have hm := main_indistinguishability hp (n := 10) (δ := 1 / 64) (by norm_num) (by norm_num)
    (by norm_num) hbd
  refine ⟨p, 10, 1 / 64, rfl, hp, hmem, hvar, by norm_num, by norm_num, le_rfl, hbd, herr,
    hm.1, hm.2.2.1, hm.2.2.2.2.2.2.2.2 hmem, fun κ _ ↦ ?_⟩
  exact no_estimator_both_lt_one_64 hp (by norm_num) (by norm_num) (by norm_num) hbd κ

end Papers.arxiv_2311_12784

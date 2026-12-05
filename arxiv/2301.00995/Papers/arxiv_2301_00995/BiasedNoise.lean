module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Bene Watts, Natalie Parham,
   "Unconditional Quantum Advantage for Sampling with Shallow Circuits", arXiv:2301.00995,
   https://arxiv.org/abs/2301.00995, DOI: https://doi.org/10.22331/q-2026-08-12-2188. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00995.ClassicalTreeBound
public import CslibFrontier.Probability.Entropy
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix C (Part 1): Binary Entropy Bounds and High-Bias Lower Bound

This module formalizes the information-theoretic foundations of Appendix C (`sec:biased-noise`)
of `arXiv:2301.00995`:
* `bernoulliEntropy`: binary Shannon entropy `H_2(1/2 + b)` of a Bernoulli bit with bias `b`.
* `claim_bernoulli_entropy_bounds` (Claim C.1):
  `1 - 4 b² ≤ H_2(1/2 + b) ≤ (1 - 4 b²)^{1 / ln 4}` for all `|b| ≤ 1/2`.
* `entropy_ge_of_tvd_uniform`: `H(p) ≥ (1 - TVD(p, U_N)) · N - 1` for every `p` on `{0, 1}^N`.
* `entropy_iidBernoulliPMF`: `H(B_b^{⊗ m}) = m · H_2(1/2 + b)`.
* `lem_high_bias_bound` (Lemma C.3): if `b² ≥ (1/4)(1 - (1/(2d))^{ln 4})`, then every `d`-local
  `f : {0, 1}^ℓ → {0, 1}^{N + 1}` has `TVD(f(B_b^{⊗ ℓ}), (X, g(X))) ≥ 1/2 - 1/N`.
* `counterexample_likely_yFixed_entropy_bound`: compiling witness showing that the preprint's
  `eq:likely_y-fixed` conditioning step in Claim C.4 does not by itself bound `Pr[D ∈ T_F']`
  (motivating our unconditional typicality-based test `testTFHeavy` in `BiasedNoiseBound.lean`).
-/

namespace Papers.arxiv_2301_00995

open Finset
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_apply)
open scoped BigOperators ENNReal

public section

/-- Binary Shannon entropy (in bits) of a Bernoulli random variable `B_b` with bias `b`
(`Pr[false] = 1/2 + b`, `Pr[true] = 1/2 - b`). -/
@[expose] noncomputable def bernoulliEntropy (b : ℝ) : ℝ :=
  Real.binEntropy (1 / 2 + b) / Real.log 2

theorem bernoulliEntropy_eq (b : ℝ) :
    bernoulliEntropy b = Real.binEntropy (1 / 2 + b) / Real.log 2 := rfl

theorem bernoulliEntropy_neg (b : ℝ) : bernoulliEntropy (-b) = bernoulliEntropy b := by
  unfold bernoulliEntropy
  have h : (1 / 2 : ℝ) + (-b) = 2⁻¹ - b := by ring
  have h' : (1 / 2 : ℝ) + b = 2⁻¹ + b := by ring
  rw [h, h', Real.binEntropy_two_inv_add]

theorem bernoulliEntropy_abs (b : ℝ) : bernoulliEntropy |b| = bernoulliEntropy b := by
  rcases le_total 0 b with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, bernoulliEntropy_neg]

theorem bernoulliEntropy_zero : bernoulliEntropy 0 = 1 := by
  unfold bernoulliEntropy
  rw [add_zero, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
    div_self (ne_of_gt (Real.log_pos (by norm_num)))]

theorem bernoulliEntropy_half : bernoulliEntropy (1 / 2) = 0 := by
  unfold bernoulliEntropy
  norm_num [Real.binEntropy_one]

theorem bernoulliEntropy_nonneg {b : ℝ} (hb : |b| ≤ 1 / 2) : 0 ≤ bernoulliEntropy b := by
  unfold bernoulliEntropy
  have h1 := abs_le.mp hb
  exact div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith))
    (Real.log_pos (by norm_num)).le

theorem bernoulliEntropy_pos {b : ℝ} (hb : |b| < 1 / 2) : 0 < bernoulliEntropy b := by
  unfold bernoulliEntropy
  have h1 := abs_lt.mp hb
  exact div_pos (Real.binEntropy_pos (by linarith) (by linarith)) (Real.log_pos (by norm_num))

theorem bernoulliEntropy_le_one (b : ℝ) : bernoulliEntropy b ≤ 1 := by
  unfold bernoulliEntropy
  exact (div_le_one (Real.log_pos (by norm_num))).mpr Real.binEntropy_le_log_two

end

/-! ### Calculus helpers for Claim C.1 -/

private theorem log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

private theorem one_lt_log_four : 1 < Real.log 4 := by
  have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
  exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he

private theorem log_four_lt_three_halves : Real.log 4 < 3 / 2 := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h4 : (4 : ℝ) < Real.exp (3 / 2) := by
    have hsq : (16 : ℝ) < Real.exp 3 := by
      have hpow : (2.7182818283 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hexp_sq : (Real.exp (3 / 2)) ^ 2 = Real.exp 3 := by
      rw [sq, ← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos (3 / 2)]
  exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr h4

private theorem hasDerivAt_H_scaled {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x => Real.binEntropy ((1 + x) / 2) / Real.log 2)
      (-(1 / Real.log 4) * (Real.log (1 + t) - Real.log (1 - t))) t := by
  have hp0 : (1 + t) / 2 ≠ 0 := by linarith
  have hp1 : (1 + t) / 2 ≠ 1 := by linarith
  have hlin : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).div_const (2 : ℝ)
  have hcomp : HasDerivAt (fun x : ℝ => Real.binEntropy ((1 + x) / 2)) _ t :=
    (Real.hasDerivAt_binEntropy hp0 hp1).comp t hlin
  have hdiv : HasDerivAt (fun x : ℝ => Real.binEntropy ((1 + x) / 2) / Real.log 2) _ t :=
    hcomp.div_const (Real.log 2)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  convert hdiv using 1
  have h1 : 1 - (1 + t) / 2 = (1 - t) / 2 := by ring
  rw [h1, Real.log_div (by linarith) (by norm_num), Real.log_div (by linarith) (by norm_num),
    log_four_eq]
  field_simp [hlog2_ne]
  ring

private theorem hasDerivAt_log_ratio {t : ℝ} (ht0 : -1 < t) (ht1 : t < 1) :
    HasDerivAt (fun x => Real.log (1 + x) - Real.log (1 - x)) (2 / (1 - t ^ 2)) t := by
  have h1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
    simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log (by dsimp; linarith)
  have h2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    simpa using ((hasDerivAt_id t).const_sub (1 : ℝ)).log (by dsimp; linarith)
  convert h1.sub h2 using 1
  have ha : 1 + t ≠ 0 := by linarith
  have hb : 1 - t ≠ 0 := by linarith
  have hc : 1 - t ^ 2 ≠ 0 := by nlinarith
  field_simp [ha, hb, hc]
  ring

private theorem bernoulliEntropy_lower_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 - t ^ 2 ≤ Real.binEntropy ((1 + t) / 2) / Real.log 2 := by
  let c : ℝ := 1 / Real.log 4
  have hc_lt1 : c < 1 := (div_lt_one (by linarith [one_lt_log_four])).mpr one_lt_log_four
  have hc_pos : 0 < c := div_pos one_pos (by linarith [one_lt_log_four])
  let f : ℝ → ℝ := fun x => Real.binEntropy ((1 + x) / 2) / Real.log 2 - (1 - x ^ 2)
  let f' : ℝ → ℝ := fun x => 2 * x - c * (Real.log (1 + x) - Real.log (1 - x))
  let f'' : ℝ → ℝ := fun x => 2 - 2 * c / (1 - x ^ 2)
  have hf0 : f 0 = 0 := by
    simp only [f]
    rw [show (1 + (0 : ℝ)) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
    ring
  have hf1 : f 1 = 0 := by
    simp only [f]
    rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.binEntropy_one]
    ring
  have hf'0 : f' 0 = 0 := by simp [f']
  have hf_cont : Continuous f :=
    ((Real.binEntropy_continuous.comp (by fun_prop)).div_const _).sub (by fun_prop)
  have hdf : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (f' x) x := by
    intro x hx
    have h1 := hasDerivAt_H_scaled (by linarith [hx.1]) hx.2
    have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    convert h1.sub h2 using 1
    simp only [f', c]; ring
  have hdf' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f' (f'' x) x := by
    intro x hx
    have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h2 := (hasDerivAt_log_ratio (by linarith [hx.1]) hx.2).const_mul c
    convert h1.sub h2 using 1
    simp only [f'']; ring
  let t₀ : ℝ := Real.sqrt (1 - c)
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.mpr (by linarith)
  have ht₀_lt1 : t₀ < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by linarith) (by linarith)
  have ht₀_sq : t₀ ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
  -- f' is monotone on [0, t₀], hence f' ≥ 0 on [0, t₀], hence f is monotone on [0, t₀]
  have hf'_mono : MonotoneOn f' (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) ?_ ?_ ?_
    · exact fun x hx => (hdf' x ⟨hx.1, lt_of_le_of_lt hx.2 ht₀_lt1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdf' x ⟨le_of_lt hx.1, lt_trans hx.2 ht₀_lt1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdf' x ⟨le_of_lt hx.1, lt_trans hx.2 ht₀_lt1⟩).deriv]
      simp only [f'']
      have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht₀_lt1]
      have hcx : c ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht₀_sq]
      rw [sub_nonneg, div_le_iff₀ hden_pos]
      linarith
  have hf_mono : MonotoneOn f (Set.Icc 0 t₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t₀) hf_cont.continuousOn ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdf x ⟨le_of_lt hx.1, lt_trans hx.2 ht₀_lt1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdf x ⟨le_of_lt hx.1, lt_trans hx.2 ht₀_lt1⟩).deriv]
      rw [← hf'0]
      exact hf'_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1.le
  -- f' is antitone on [t₀, 1)
  have hf'_anti : AntitoneOn f' (Set.Ico t₀ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico t₀ 1) ?_ ?_ ?_
    · exact fun x hx => (hdf' x ⟨le_trans ht₀_pos.le hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hdf' x ⟨le_trans ht₀_pos.le (le_of_lt hx.1),
        hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hdf' x ⟨le_trans ht₀_pos.le (le_of_lt hx.1), hx.2⟩).deriv]
      simp only [f'']
      have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2, ht₀_pos]
      have hcx : 1 - x ^ 2 ≤ c := by nlinarith [hx.1, hx.2, ht₀_pos, ht₀_sq]
      rw [sub_nonpos, le_div_iff₀ hden_pos]
      linarith
  have hgoal : 0 ≤ f t := by
    rcases le_or_gt t t₀ with hle | hgt
    · rw [← hf0]
      exact hf_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht0, hle⟩ ht0
    · rcases eq_or_lt_of_le ht1 with rfl | hlt1
      · linarith [hf1]
      · by_contra hneg
        push Not at hneg
        have hft0 : 0 ≤ f t₀ := by
          rw [← hf0]; exact hf_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
        obtain ⟨u, hu, hfu⟩ := exists_hasDerivAt_eq_slope f f' hgt
          (hf_cont.continuousOn.mono (Set.Icc_subset_Icc_left ht₀_pos.le))
          (fun x hx => hdf x ⟨le_trans ht₀_pos.le hx.1.le, lt_trans hx.2 hlt1⟩)
        obtain ⟨v, hv, hfv⟩ := exists_hasDerivAt_eq_slope f f' hlt1
          (hf_cont.continuousOn.mono (Set.Icc_subset_Icc_left ht0))
          (fun x hx => hdf x ⟨le_trans ht0 hx.1.le, hx.2⟩)
        have hfu_neg : f' u < 0 := by
          rw [hfu]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hfv_pos : 0 < f' v := by
          rw [hfv, hf1]; exact div_pos (by linarith) (by linarith)
        have hanti := hf'_anti ⟨hu.1.le, lt_trans hu.2 hlt1⟩ ⟨le_trans hgt.le hv.1.le, hv.2⟩
          (le_trans hu.2.le hv.1.le)
        linarith
  simp only [f] at hgoal
  linarith

private theorem bernoulliEntropy_upper_unit {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.binEntropy ((1 + t) / 2) / Real.log 2 ≤ (1 - t ^ 2) ^ (1 / Real.log 4) := by
  let c : ℝ := 1 / Real.log 4
  have hlog4_pos : 0 < Real.log 4 := by linarith [one_lt_log_four]
  have hc_pos : 0 < c := div_pos one_pos hlog4_pos
  have hc_lt1 : c < 1 := (div_lt_one hlog4_pos).mpr one_lt_log_four
  have h3c_gt2 : 2 < 3 * c := by
    simp only [c]; rw [mul_one_div, lt_div_iff₀ hlog4_pos]; linarith [log_four_lt_three_halves]
  rcases eq_or_lt_of_le ht1 with rfl | ht_lt1
  · rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.binEntropy_one, zero_div, one_pow, sub_self,
      Real.zero_rpow (ne_of_gt hc_pos)]
  -- Define ψ(x) = (1 - x²) (log(1+x) - log(1-x)) - 2 x H(x) and show ψ ≥ 0 on [0, 1)
  let H : ℝ → ℝ := fun x => Real.binEntropy ((1 + x) / 2) / Real.log 2
  let L : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x)
  let ψ : ℝ → ℝ := fun x => (1 - x ^ 2) * L x - 2 * x * H x
  let ψ' : ℝ → ℝ := fun x => 2 * (1 - H x) - 2 * (1 - c) * x * L x
  let ψ'' : ℝ → ℝ := fun x => (4 * c - 2) * L x - 4 * (1 - c) * x / (1 - x ^ 2)
  let ψ''' : ℝ → ℝ := fun x => 4 / (1 - x ^ 2) ^ 2 * ((3 * c - 2) - c * x ^ 2)
  have hH0 : H 0 = 1 := by
    simp only [H]
    rw [show (1 + (0 : ℝ)) / 2 = 2⁻¹ by norm_num, Real.binEntropy_two_inv,
      div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hL0 : L 0 = 0 := by simp [L]
  have hψ0 : ψ 0 = 0 := by simp [ψ, hL0]
  have hψ'0 : ψ' 0 = 0 := by simp [ψ', hH0]
  have hψ''0 : ψ'' 0 = 0 := by simp [ψ'', hL0]
  have hdψ : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (ψ' x) x := by
    intro x hx
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have h2 : HasDerivAt L (2 / (1 - x ^ 2)) x := hasDerivAt_log_ratio (by linarith [hx.1]) hx.2
    have h3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul 2
    have h4 : HasDerivAt H (-c * L x) x := hasDerivAt_H_scaled (by linarith [hx.1]) hx.2
    convert (h1.mul h2).sub (h3.mul h4) using 1
    simp only [ψ']
    field_simp [hden]
    ring
  have hdψ' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ' (ψ'' x) x := by
    intro x hx
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun y : ℝ => 2 * (1 - H y)) (2 * (c * L x)) x := by
      have hH := hasDerivAt_H_scaled (by linarith [hx.1]) hx.2
      convert (hH.const_sub (1 : ℝ)).const_mul 2 using 1
      ring
    have h2 : HasDerivAt (fun y : ℝ => 2 * (1 - c) * y) (2 * (1 - c)) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * (1 - c))
    have h3 : HasDerivAt L (2 / (1 - x ^ 2)) x := hasDerivAt_log_ratio (by linarith [hx.1]) hx.2
    convert h1.sub (h2.mul h3) using 1
    simp only [ψ'']
    field_simp [hden]
    ring
  have hdψ'' : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ'' (ψ''' x) x := by
    intro x hx
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
    have h1 : HasDerivAt (fun y : ℝ => (4 * c - 2) * L y)
        ((4 * c - 2) * (2 / (1 - x ^ 2))) x :=
      (hasDerivAt_log_ratio (by linarith [hx.1]) hx.2).const_mul (4 * c - 2)
    have hnum : HasDerivAt (fun y : ℝ => 4 * (1 - c) * y) (4 * (1 - c)) x := by
      simpa using (hasDerivAt_id x).const_mul (4 * (1 - c))
    have hden_d : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have h2 := hnum.div hden_d hden
    convert h1.sub h2 using 1
    simp only [ψ''']
    field_simp [hden]
    ring
  -- Single turning point t_* = √((3 c - 2) / c) ∈ (0, 1)
  let tstar : ℝ := Real.sqrt ((3 * c - 2) / c)
  have hts_pos : 0 < tstar := Real.sqrt_pos.mpr (div_pos (by linarith) hc_pos)
  have hts_lt1 : tstar < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    refine Real.sqrt_lt_sqrt (div_nonneg (by linarith) hc_pos.le) ?_
    rw [div_lt_one hc_pos]; linarith
  have hts_sq : tstar ^ 2 = (3 * c - 2) / c := Real.sq_sqrt (div_nonneg (by linarith) hc_pos.le)
  have hψ''_mono : MonotoneOn ψ'' (Set.Icc 0 tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar) ?_ ?_ ?_
    · exact fun x hx => (hdψ'' x ⟨hx.1,
      lt_of_le_of_lt hx.2 hts_lt1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdψ'' x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdψ'' x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).deriv]
      simp only [ψ''']
      have h1 : 0 ≤ 4 / (1 - x ^ 2) ^ 2 := by positivity
      have h2 : c * x ^ 2 ≤ 3 * c - 2 := by
        have hx2 : x ^ 2 ≤ tstar ^ 2 := by nlinarith [hx.1, hx.2]
        have := mul_le_mul_of_nonneg_left hx2 hc_pos.le
        rw [hts_sq, mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
        exact this
      exact mul_nonneg h1 (by linarith)
  have hψ''_anti : AntitoneOn ψ'' (Set.Ico tstar 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico tstar 1) ?_ ?_ ?_
    · exact fun x hx => (hdψ'' x ⟨le_trans hts_pos.le hx.1, hx.2⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hdψ'' x ⟨le_trans hts_pos.le (le_of_lt hx.1),
        hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hdψ'' x ⟨le_trans hts_pos.le (le_of_lt hx.1), hx.2⟩).deriv]
      simp only [ψ''']
      have h1 : 0 ≤ 4 / (1 - x ^ 2) ^ 2 := by positivity
      have h2 : 3 * c - 2 ≤ c * x ^ 2 := by
        have hx2 : tstar ^ 2 ≤ x ^ 2 := by nlinarith [hx.1, hx.2, hts_pos]
        have := mul_le_mul_of_nonneg_left hx2 hc_pos.le
        rw [hts_sq, mul_div_cancel₀ _ (ne_of_gt hc_pos)] at this
        exact this
      exact mul_nonpos_of_nonneg_of_nonpos h1 (by linarith)
  have hψ'_mono : MonotoneOn ψ' (Set.Icc 0 tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar) ?_ ?_ ?_
    · exact fun x hx => (hdψ' x ⟨hx.1, lt_of_le_of_lt hx.2 hts_lt1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdψ' x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdψ' x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).deriv, ← hψ''0]
      exact hψ''_mono ⟨le_rfl, hts_pos.le⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1.le
  have hψ_mono : MonotoneOn ψ (Set.Icc 0 tstar) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 tstar) ?_ ?_ ?_
    · exact fun x hx => (hdψ x ⟨hx.1, lt_of_le_of_lt hx.2 hts_lt1⟩).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hdψ x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hdψ x ⟨le_of_lt hx.1, lt_trans hx.2 hts_lt1⟩).deriv, ← hψ'0]
      exact hψ'_mono ⟨le_rfl, hts_pos.le⟩ ⟨le_of_lt hx.1, le_of_lt hx.2⟩ hx.1.le
  -- Limit of ψ(x) as x → 1⁻ is 0
  have hψ_tendsto : Filter.Tendsto ψ (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
    have hmul_log : Filter.Tendsto (fun x : ℝ => (1 - x) * Real.log (1 - x))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => (1 - x) * Real.log (1 - x)) 1 :=
        (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Filter.Tendsto (fun x : ℝ => (1 - x ^ 2) * Real.log (1 + x))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have hc : ContinuousAt (fun x : ℝ => (1 - x ^ 2) * Real.log (1 + x)) 1 :=
        (continuousAt_const.sub (continuousAt_id.pow 2)).mul
          (Real.continuousAt_log (by norm_num) |>.comp (continuousAt_const.add continuousAt_id))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hterm2 : Filter.Tendsto (fun x : ℝ => (1 + x) * ((1 - x) * Real.log (1 - x)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
      have h1 : Filter.Tendsto (fun x : ℝ => 1 + x) (nhdsWithin 1 (Set.Iio 1)) (nhds 2) := by
        have hc : ContinuousAt (fun x : ℝ => 1 + x) 1 := continuousAt_const.add continuousAt_id
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h1.mul hmul_log
    have hterm3 : Filter.Tendsto (fun x : ℝ => 2 * x * H x) (nhdsWithin 1 (Set.Iio 1)) (nhds 0)
      := by
      have hc : ContinuousAt (fun x : ℝ => 2 * x * H x) 1 :=
        (continuousAt_const.mul continuousAt_id).mul
          ((Real.binEntropy_continuous.comp (by fun_prop)).div_const _).continuousAt
      have hH1 : H 1 = 0 := by
        simp only [H]; rw [show (1 + (1 : ℝ)) / 2 = 1 by norm_num, Real.binEntropy_one, zero_div]
      simpa [hH1] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have heq : ψ = fun x => (1 - x ^ 2) * Real.log (1 + x) -
        (1 + x) * ((1 - x) * Real.log (1 - x)) - 2 * x * H x := by
      funext x; simp only [ψ, L]; ring
    rw [heq]
    simpa using (hterm1.sub hterm2).sub hterm3
  -- Prove ψ(x) ≥ 0 for all x ∈ [0, 1)
  have hψ_nonneg : ∀ x ∈ Set.Ico (0 : ℝ) 1, 0 ≤ ψ x := by
    intro x hx
    rcases le_or_gt x tstar with hle | hgt
    · rw [← hψ0]; exact hψ_mono ⟨le_rfl, hts_pos.le⟩ ⟨hx.1, hle⟩ hx.1
    · by_contra hneg
      push Not at hneg
      have hψ_ts : 0 ≤ ψ tstar := by
        rw [← hψ0]; exact hψ_mono ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩ hts_pos.le
      have hψ'_ts : 0 ≤ ψ' tstar := by
        rw [← hψ'0]; exact hψ'_mono ⟨le_rfl, hts_pos.le⟩ ⟨hts_pos.le, le_rfl⟩ hts_pos.le
      -- Pick b ∈ (x, 1) with ψ x < ψ b using hψ_tendsto
      have hev1 : ∀ᶠ y : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), ψ x < ψ y :=
        hψ_tendsto.eventually (Ioi_mem_nhds hneg)
      have hev2 : ∀ᶠ y : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), x < y :=
        eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hx.2)
      have hev3 : ∀ᶠ y : ℝ in nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ)), y < 1 := self_mem_nhdsWithin
      obtain ⟨b, hbx, hb1, hψb⟩ := (hev2.and (hev3.and hev1)).exists
      have hψ_cont_on : ∀ a d, 0 ≤ a → d < 1 → ContinuousOn ψ (Set.Icc a d) := fun a d ha hd y hy =>
        (hdψ y ⟨le_trans ha hy.1, lt_of_le_of_lt hy.2 hd⟩).continuousAt.continuousWithinAt
      have hψ'_cont_on : ∀ a d, 0 ≤ a → d < 1 → ContinuousOn ψ' (Set.Icc a d) :=
        fun a d ha hd y hy =>
        (hdψ' y ⟨le_trans ha hy.1, lt_of_le_of_lt hy.2 hd⟩).continuousAt.continuousWithinAt
      obtain ⟨u₁, hu₁, hdu₁⟩ := exists_hasDerivAt_eq_slope ψ ψ' hgt
        (hψ_cont_on tstar x hts_pos.le hx.2)
        (fun y hy => hdψ y ⟨le_trans hts_pos.le hy.1.le, lt_trans hy.2 hx.2⟩)
      obtain ⟨u₂, hu₂, hdu₂⟩ := exists_hasDerivAt_eq_slope ψ ψ' hbx
        (hψ_cont_on x b hx.1 hb1)
        (fun y hy => hdψ y ⟨le_trans hx.1 hy.1.le, lt_trans hy.2 hb1⟩)
      have hu₁_neg : ψ' u₁ < 0 := by
        rw [hdu₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
      have hu₂_pos : 0 < ψ' u₂ := by
        rw [hdu₂]; exact div_pos (by linarith) (by linarith)
      obtain ⟨v₁, hv₁, hdv₁⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' hu₁.1
        (hψ'_cont_on tstar u₁ hts_pos.le (lt_trans hu₁.2 hx.2))
        (fun y hy => hdψ' y ⟨le_trans hts_pos.le hy.1.le, lt_trans hy.2 (lt_trans hu₁.2 hx.2)⟩)
      obtain ⟨v₂, hv₂, hdv₂⟩ := exists_hasDerivAt_eq_slope ψ' ψ'' (lt_trans hu₁.2 hu₂.1)
        (hψ'_cont_on u₁ u₂ (le_trans hts_pos.le hu₁.1.le) (lt_trans hu₂.2 hb1))
        (fun y hy => hdψ' y ⟨le_trans hts_pos.le (le_trans hu₁.1.le hy.1.le),
          lt_trans hy.2 (lt_trans hu₂.2 hb1)⟩)
      have hv₁_neg : ψ'' v₁ < 0 := by
        rw [hdv₁]; exact div_neg_of_neg_of_pos (by linarith) (by linarith [hu₁.1])
      have hv₂_pos : 0 < ψ'' v₂ := by
        rw [hdv₂]; exact div_pos (by linarith) (by linarith [hu₁.2, hu₂.1])
      have hanti := hψ''_anti
        ⟨hv₁.1.le, lt_trans hv₁.2 (lt_trans hu₁.2 hx.2)⟩
        ⟨le_trans hu₁.1.le hv₂.1.le, lt_trans hv₂.2 (lt_trans hu₂.2 hb1)⟩
        (le_trans hv₁.2.le hv₂.1.le)
      linarith
  -- Finally, φ(x) = H(x) / (1 - x²)^c is antitone on [0, 1) with φ(0) = 1
  let φ : ℝ → ℝ := fun x => H x / (1 - x ^ 2) ^ c
  have hφ0 : φ 0 = 1 := by simp [φ, hH0]
  have hdφ : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt φ (-c * ψ x / (1 - x ^ 2) ^ (c + 1)) x := by
    intro x hx
    have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hpow_ne : (1 - x ^ 2) ^ c ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos c)
    have hH_d : HasDerivAt H (-c * L x) x := hasDerivAt_H_scaled (by linarith [hx.1]) hx.2
    have hbase_d : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_sub (1 : ℝ)
    have hpow_d : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ c)
        (c * (1 - x ^ 2) ^ (c - 1) * (-(2 * x))) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_rpow_const (x := 1 - x ^ 2) (p := c) (Or.inl (ne_of_gt hpos))).comp x
          hbase_d
    convert hH_d.div hpow_d hpow_ne using 1
    have h1 : (1 - x ^ 2) ^ c * (1 - x ^ 2) ^ (c - 1) = (1 - x ^ 2) ^ (2 * c - 1) := by
      rw [← Real.rpow_add hpos]; congr 1; ring
    have h2 : (1 - x ^ 2) ^ (c + 1) = (1 - x ^ 2) ^ c * (1 - x ^ 2) := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    have h3 : (1 - x ^ 2) ^ c = (1 - x ^ 2) ^ (c - 1) * (1 - x ^ 2) := by
      rw [← Real.rpow_add_one (ne_of_gt hpos)]; congr 1; ring
    have h4 : (1 - x ^ 2) ^ (c - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos _)
    simp only [ψ]
    rw [h2, h3]
    field_simp [h4, ne_of_gt hpos]
    ring
  have hφ_anti : AntitoneOn φ (Set.Ico 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ico 0 1) ?_ ?_ ?_
    · exact fun x hx => (hdφ x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hdφ x ⟨le_of_lt hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hdφ x ⟨le_of_lt hx.1, hx.2⟩).deriv]
      have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (Real.rpow_nonneg hpos.le _)
      have hψx := hψ_nonneg x ⟨le_of_lt hx.1, hx.2⟩
      nlinarith
  have hle1 : φ t ≤ 1 := by
    rw [← hφ0]
    exact hφ_anti ⟨le_rfl, by norm_num⟩ ⟨ht0, ht_lt1⟩ ht0
  have hpos : 0 < (1 - t ^ 2) ^ c := Real.rpow_pos_of_pos (by nlinarith) c
  exact (div_le_one hpos).mp hle1

public section

/-- Claim C.1: For any Bernoulli bias `b ∈ [-1/2, 1/2]`,
`1 - 4 b² ≤ H_2(1/2 + b) ≤ (1 - 4 b²)^{1 / ln 4}`. -/
theorem claim_bernoulli_entropy_bounds {b : ℝ} (hb : |b| ≤ 1 / 2) :
    1 - 4 * b ^ 2 ≤ bernoulliEntropy b ∧
      bernoulliEntropy b ≤ (1 - 4 * b ^ 2) ^ (1 / Real.log 4) := by
  rw [← bernoulliEntropy_abs b]
  have ht0 : 0 ≤ 2 * |b| := by positivity
  have ht1 : 2 * |b| ≤ 1 := by linarith
  have hsq : 4 * b ^ 2 = (2 * |b|) ^ 2 := by
    rw [mul_pow, sq_abs]; ring
  have harg : (1 + 2 * |b|) / 2 = 1 / 2 + |b| := by ring
  rw [hsq]
  unfold bernoulliEntropy
  rw [← harg]
  exact ⟨bernoulliEntropy_lower_unit ht0 ht1, bernoulliEntropy_upper_unit ht0 ht1⟩

/-! ### Entropy-TVD inequality and entropy of `iidBernoulliPMF` -/

/-- Exact entropy-TVD lower bound on `{0, 1}^N`:
`H(p) ≥ (1 - TVD(p, U_N)) · N - 1`, proved via concavity of `Real.negMulLog` on the overlap
decomposition `p(x) = min(p(x), 2⁻ᴺ) + (p(x) - 2⁻ᴺ)_+`. -/
theorem entropy_ge_of_tvd_uniform {N : ℕ} (p : PMF (Fin N → Bool)) :
    (1 - tvd p (uniformOfFintype (Fin N → Bool))) * (N : ℝ) - 1 ≤
      Cslib.Probability.PMF.entropy p := by
  classical
  let U := uniformOfFintype (Fin N → Bool)
  set Δ : ℝ := tvd p U
  have hU_apply : ∀ x : Fin N → Bool, (U x).toReal = ((2 : ℝ) ^ N)⁻¹ := fun x => by
    simp [U, uniformOfFintype_apply, ENNReal.toReal_inv]
  have hΔ_nonneg : 0 ≤ Δ := by
    simp only [Δ, tvd_eq_half_sum]
    positivity
  have hΔ_le_one : Δ ≤ 1 := Cslib.Probability.PMF.dist_le_one p U
  rcases eq_or_lt_of_le hΔ_le_one with hΔ1 | hΔ_lt1
  · rw [hΔ1]; linarith [Cslib.Probability.PMF.entropy_nonneg p]
  rcases eq_or_lt_of_le hΔ_nonneg with hΔ0 | hΔ_pos
  · -- Δ = 0 ⇒ p = U ⇒ H(p) = N
    have hpeq : ∀ x, (p x).toReal = (U x).toReal := by
      have hsum : ∑ x : Fin N → Bool, |(p x).toReal - (U x).toReal| = 0 := by
        have h := tvd_eq_half_sum p U
        linarith
      intro x
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => abs_nonneg _)).mp hsum x
        (Finset.mem_univ x)
      linarith [abs_eq_zero.mp h0]
    have hH : Cslib.Probability.PMF.entropy p = (N : ℝ) := by
      rw [Cslib.Probability.PMF.entropy_eq_sum]
      have hcongr : ∑ x : Fin N → Bool, Real.negMulLog (p x).toReal =
          ∑ x : Fin N → Bool, Real.negMulLog (U x).toReal :=
        Finset.sum_congr rfl fun x _ => by rw [hpeq x]
      rw [hcongr, ← Cslib.Probability.PMF.entropy_eq_sum,
        Cslib.Probability.PMF.entropy_uniform]
      simp [Real.logb_pow]
    rw [← hΔ0, hH]; linarith
  -- Strict interior case: 0 < Δ < 1
  have h1mΔ_pos : 0 < 1 - Δ := by linarith
  let r : (Fin N → Bool) → ℝ := fun x => min (p x).toReal ((2 : ℝ) ^ N)⁻¹
  let e : (Fin N → Bool) → ℝ := fun x => max ((p x).toReal - ((2 : ℝ) ^ N)⁻¹) 0
  have hsplit : ∀ x, (p x).toReal = r x + e x := fun x => by
    simp only [r, e]
    rcases le_total (p x).toReal ((2 : ℝ) ^ N)⁻¹ with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have hsum_e : ∑ x : Fin N → Bool, e x = Δ := by
    have hsum_p : ∑ x : Fin N → Bool, (p x).toReal = 1 := Cslib.Probability.PMF.sum_toReal p
    have hsum_U : ∑ x : Fin N → Bool, (U x).toReal = 1 := Cslib.Probability.PMF.sum_toReal U
    have hpt : ∀ x, |(p x).toReal - (U x).toReal| =
        2 * e x - ((p x).toReal - (U x).toReal) := fun x => by
      simp only [e, hU_apply]
      rcases le_total (p x).toReal ((2 : ℝ) ^ N)⁻¹ with h | h
      · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]; ring
      · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
    have htvd : Δ = (1 / 2 : ℝ) * ∑ x, |(p x).toReal - (U x).toReal| := tvd_eq_half_sum p U
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p, hsum_U] at htvd
    linarith
  have hsum_r : ∑ x : Fin N → Bool, r x = 1 - Δ := by
    have h1 : ∑ x : Fin N → Bool, (p x).toReal =
        (∑ x, r x) + ∑ x, e x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hsplit x
    rw [Cslib.Probability.PMF.sum_toReal p, hsum_e] at h1
    linarith
  let rTilde : (Fin N → Bool) → ℝ := fun x => r x / (1 - Δ)
  let eTilde : (Fin N → Bool) → ℝ := fun x => e x / Δ
  have hrT_nn : ∀ x, 0 ≤ rTilde x := fun x =>
    div_nonneg (le_min ENNReal.toReal_nonneg (by positivity)) h1mΔ_pos.le
  have heT_nn : ∀ x, 0 ≤ eTilde x := fun x => div_nonneg (le_max_right _ _) hΔ_pos.le
  have heT_le1 : ∀ x, eTilde x ≤ 1 := fun x => by
    rw [div_le_one hΔ_pos, ← hsum_e]
    exact Finset.single_le_sum (f := e) (fun y _ => le_max_right _ _) (Finset.mem_univ x)
  have hconc : ∀ x, (1 - Δ) * Real.negMulLog (rTilde x) ≤ Real.negMulLog (p x).toReal := fun x => by
    have hconv : (1 - Δ) * rTilde x + Δ * eTilde x = (p x).toReal := by
      simp only [rTilde, eTilde, mul_div_cancel₀ _ (ne_of_gt h1mΔ_pos),
        mul_div_cancel₀ _ (ne_of_gt hΔ_pos)]
      exact (hsplit x).symm
    have h := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr (hrT_nn x))
      (Set.mem_Ici.mpr (heT_nn x)) h1mΔ_pos.le hΔ_pos.le (by ring : (1 - Δ) + Δ = 1)
    simp only [smul_eq_mul, hconv] at h
    have he_nn : 0 ≤ Real.negMulLog (eTilde x) := Real.negMulLog_nonneg (heT_nn x) (heT_le1 x)
    nlinarith
  have hrT_term : ∀ x, rTilde x * ((N : ℝ) * Real.log 2 + Real.log (1 - Δ)) ≤
      Real.negMulLog (rTilde x) := fun x => by
    rcases (hrT_nn x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul, Real.negMulLog_zero]
    · have hle : rTilde x ≤ ((2 : ℝ) ^ N)⁻¹ / (1 - Δ) :=
        div_le_div_of_nonneg_right (min_le_right _ _) h1mΔ_pos.le
      have hlog : Real.log (rTilde x) ≤ -((N : ℝ) * Real.log 2 + Real.log (1 - Δ)) := by
        calc Real.log (rTilde x) ≤ Real.log (((2 : ℝ) ^ N)⁻¹ / (1 - Δ)) :=
              Real.log_le_log hpos hle
          _ = Real.log (((2 : ℝ) ^ N)⁻¹) - Real.log (1 - Δ) :=
              Real.log_div (by positivity) (ne_of_gt h1mΔ_pos)
          _ = -((N : ℝ) * Real.log 2 + Real.log (1 - Δ)) := by
              rw [Real.log_inv, Real.log_pow]; ring
      rw [Real.negMulLog]
      nlinarith
  have hsum_rT : ∑ x : Fin N → Bool, rTilde x = 1 := by
    simp only [rTilde, ← Finset.sum_div, hsum_r, div_self (ne_of_gt h1mΔ_pos)]
  have hsum_negMulLog : (1 - Δ) * ((N : ℝ) * Real.log 2 + Real.log (1 - Δ)) ≤
      ∑ x : Fin N → Bool, Real.negMulLog (p x).toReal := by
    calc (1 - Δ) * ((N : ℝ) * Real.log 2 + Real.log (1 - Δ))
        = (1 - Δ) * ∑ x : Fin N → Bool, rTilde x * ((N : ℝ) * Real.log 2 + Real.log (1 - Δ)) := by
          rw [← Finset.sum_mul, hsum_rT, one_mul]
      _ ≤ (1 - Δ) * ∑ x : Fin N → Bool, Real.negMulLog (rTilde x) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hrT_term x) h1mΔ_pos.le
      _ = ∑ x : Fin N → Bool, (1 - Δ) * Real.negMulLog (rTilde x) := Finset.mul_sum _ _ _
      _ ≤ ∑ x : Fin N → Bool, Real.negMulLog (p x).toReal :=
          Finset.sum_le_sum fun x _ => hconc x
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnegMul_le : Real.negMulLog (1 - Δ) ≤ Real.log 2 := by
    have h1 : 0 ≤ Real.negMulLog (1 - (1 - Δ)) :=
      Real.negMulLog_nonneg (by linarith) (by linarith)
    have h2 : Real.negMulLog (1 - Δ) + Real.negMulLog (1 - (1 - Δ)) = Real.binEntropy (1 - Δ) :=
      (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (1 - Δ)).symm
    linarith [Real.binEntropy_le_log_two (p := 1 - Δ)]
  rw [Cslib.Probability.PMF.entropy_eq_sum, le_div_iff₀ hlog2]
  have hneg_eq : (1 - Δ) * Real.log (1 - Δ) = -Real.negMulLog (1 - Δ) := by
    rw [Real.negMulLog]; ring
  nlinarith

/-- Pointwise probability mass of `iidBernoulliPMF`. -/
theorem iidBernoulliPMF_apply {m : ℕ} {b : ℝ} (hb : |b| ≤ 1 / 2) (u : Fin m → Bool) :
    iidBernoulliPMF m b hb u = ∏ i : Fin m, bernoulliPMF b hb (u i) :=
  Cslib.Probability.PMF.pi_apply _ u

/-- Shannon entropy of `iidBernoulliPMF m b hb` is `m · bernoulliEntropy b`. -/
theorem entropy_iidBernoulliPMF (m : ℕ) (b : ℝ) (hb : |b| ≤ 1 / 2) :
    Cslib.Probability.PMF.entropy (iidBernoulliPMF m b hb) = (m : ℝ) * bernoulliEntropy b := by
  induction m with
  | zero =>
    have hsub : (iidBernoulliPMF 0 b hb).support.Subsingleton := fun x _ y _ =>
      funext fun i => i.elim0
    rw [Cslib.Probability.PMF.entropy_eq_zero_of_subsingleton_support _ hsub]
    simp
  | succ m ih =>
    let eCons : Bool × (Fin m → Bool) ≃ (Fin (m + 1) → Bool) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun u => (u 0, Fin.tail u)
        left_inv := fun ⟨a, v⟩ => Prod.ext rfl (by funext i; rfl)
        right_inv := fun u => Fin.cons_self_tail u }
    let p1 : PMF Bool := bernoulliPMF b hb
    let joint : PMF (Bool × (Fin m → Bool)) :=
      p1.bind fun a => (iidBernoulliPMF m b hb).map (a, ·)
    have hmap : joint.map eCons = iidBernoulliPMF (m + 1) b hb := by
      ext u
      rw [PMF.map_apply]
      rw [tsum_eq_single (eCons.symm u)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte]
        simp only [joint, PMF.bind_apply, PMF.map_apply, iidBernoulliPMF_apply, eCons,
          Equiv.coe_fn_symm_mk]
        rw [tsum_eq_single (u 0)]
        · rw [tsum_eq_single (Fin.tail u)]
          · simp only [↓reduceIte, Fin.prod_univ_succ]
            rfl
          · intro v hv
            have hne : (u 0, Fin.tail u) ≠ (u 0, v) := fun h => hv (congrArg Prod.snd h).symm
            simp [hne]
        · intro a ha
          have hz : (∑' v : Fin m → Bool,
              if (u 0, Fin.tail u) = (a, v) then ∏ i : Fin m, bernoulliPMF b hb (v i) else 0) =
              0 := by
            rw [tsum_fintype]
            refine Finset.sum_eq_zero fun v _ => ?_
            have hne : (u 0, Fin.tail u) ≠ (a, v) := fun h => ha (congrArg Prod.fst h).symm
            simp [hne]
          rw [hz, mul_zero]
      · intro p hp
        have hne : u ≠ eCons p := fun h => hp (eCons.injective (by simpa using h.symm))
        simp [hne]
    rw [← hmap, Cslib.Probability.PMF.entropy_map_of_injective _ eCons.injective,
      Cslib.Probability.PMF.entropy_bind_pair, ih, ← Finset.sum_mul,
      Cslib.Probability.PMF.sum_toReal, one_mul]
    have hp1 : Cslib.Probability.PMF.entropy p1 = bernoulliEntropy b := by
      rw [Cslib.Probability.PMF.entropy_eq_sum, Fintype.sum_bool]
      have hT : (p1 true).toReal = 1 / 2 - b := by
        dsimp only [p1]; rw [bernoulliPMF_apply_toReal]; rfl
      have hF : (p1 false).toReal = 1 / 2 + b := by
        dsimp only [p1]; rw [bernoulliPMF_apply_toReal]; rfl
      rw [hT, hF]
      unfold bernoulliEntropy
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
        show 1 - (1 / 2 + b) = 1 / 2 - b by ring, add_comm]
    rw [hp1, Nat.cast_succ]; ring

/-- Data-processing inequality for `tvd` under a deterministic map. -/
theorem tvd_map_le {α β : Type*} [Fintype α] [Fintype β]
    (p q : PMF α) (g : α → β) :
    tvd (p.map g) (q.map g) ≤ tvd p q := by
  classical
  rw [tvd_eq_half_sum, tvd_eq_half_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hpt : ∀ y : β, |((p.map g) y).toReal - ((q.map g) y).toReal| ≤
      ∑ x ∈ Finset.univ.filter (fun x => g x = y), |(p x).toReal - (q x).toReal| := by
    intro y
    have hpm : ((p.map g) y).toReal =
        ∑ x ∈ Finset.univ.filter (fun x => g x = y), (p x).toReal := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
        split_ifs <;> simp [PMF.apply_ne_top])]
      have hcongr : (∑ x : α, (if y = g x then p x else 0).toReal) =
          ∑ x : α, if g x = y then (p x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : g x = y
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hcongr, ← Finset.sum_filter]
    have hqm : ((q.map g) y).toReal =
        ∑ x ∈ Finset.univ.filter (fun x => g x = y), (q x).toReal := by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ => by
        split_ifs <;> simp [PMF.apply_ne_top])]
      have hcongr : (∑ x : α, (if y = g x then q x else 0).toReal) =
          ∑ x : α, if g x = y then (q x).toReal else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases h : g x = y
        · simp [h]
        · simp [h, Ne.symm h]
      rw [hcongr, ← Finset.sum_filter]
    rw [hpm, hqm, ← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _
  calc ∑ y : β, |((p.map g) y).toReal - ((q.map g) y).toReal|
      ≤ ∑ y : β, ∑ x ∈ Finset.univ.filter (fun x => g x = y), |(p x).toReal - (q x).toReal| :=
        Finset.sum_le_sum fun y _ => hpt y
    _ = ∑ x : α, |(p x).toReal - (q x).toReal| := by
        rw [Finset.sum_fiberwise_of_maps_to (g := g) (fun _ _ => Finset.mem_univ _)]

/-! ### Lemma C.3 (`lem:high_bias_bound`) -/

/-- Lemma C.3 (`lem:high_bias_bound`): if `f : {0, 1}^ℓ → {0, 1}^{N + 1}` is `d`-local and the
Bernoulli input bias `b` satisfies `b² ≥ (1/4)(1 - (1/(2d))^{ln 4})`, then for EVERY Boolean
function `g : {0, 1}^N → {0, 1}`,
`TVD(f(B_b^{⊗ ℓ}), (X, g(X))) ≥ 1/2 - 1/N`. -/
theorem lem_high_bias_bound {ℓ N d : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (f : (Fin ℓ → Bool) → Fin (N + 1) → Bool) (hf : IsLocalFunction d f)
    {b : ℝ} (hb : |b| ≤ 1 / 2)
    (hbias : (1 / 4 : ℝ) * (1 - ((2 * (d : ℝ))⁻¹) ^ Real.log 4) ≤ b ^ 2)
    (g : (Fin N → Bool) → Bool) :
    (1 / 2 : ℝ) - 1 / (N : ℝ) ≤
      tvd ((iidBernoulliPMF ℓ b hb).map f) (targetDist g) := by
  classical
  -- Project to the first N bits: Y = Fin.init (f(B_b^{⊗ ℓ})) and X = U_N
  let Y : PMF (Fin N → Bool) := (iidBernoulliPMF ℓ b hb).map (fun u => Fin.init (f u))
  have hmarg_target : (targetDist g).map Fin.init = uniformOfFintype (Fin N → Bool) := by
    rw [targetDist_eq, PMF.map_comp]
    have hcomp : (Fin.init : (Fin (N + 1) → Bool) → (Fin N → Bool)) ∘
        (fun x : Fin N → Bool => Fin.snoc x (g x)) = id := by
      funext x; simp [Fin.init_snoc]
    rw [hcomp, PMF.map_id]
  have htvd_proj : tvd Y (uniformOfFintype (Fin N → Bool)) ≤
      tvd ((iidBernoulliPMF ℓ b hb).map f) (targetDist g) := by
    have hY_eq : Y = ((iidBernoulliPMF ℓ b hb).map f).map Fin.init := by
      simp [Y, PMF.map_comp]; rfl
    rw [hY_eq, ← hmarg_target]
    exact tvd_map_le _ _ Fin.init
  -- Collect all inputs on which Fin.init (f u) depends: S has cardinality ≤ d * N
  let S : Finset (Fin ℓ) := Finset.univ.biUnion fun j : Fin N => depInputs f j.castSucc
  have hS_card : S.card ≤ d * N := by
    calc S.card ≤ ∑ j : Fin N, (depInputs f j.castSucc).card := Finset.card_biUnion_le
      _ ≤ ∑ _j : Fin N, d := Finset.sum_le_sum fun j _ => hf j.castSucc
      _ = N * d := by simp
      _ = d * N := mul_comm N d
  -- Factor u ↦ Fin.init (f u) through restriction to S
  let eS : Fin S.card ≃ {i : Fin ℓ // i ∈ S} := (Fintype.equivFinOfCardEq (by simp)).symm
  let projS : (Fin ℓ → Bool) → (Fin S.card → Bool) := fun u k => u (eS k).1
  let extS : (Fin S.card → Bool) → (Fin ℓ → Bool) := fun v i =>
    if hi : i ∈ S then v (eS.symm ⟨i, hi⟩) else false
  let fS : (Fin S.card → Bool) → (Fin N → Bool) := fun v => Fin.init (f (extS v))
  have hfactor : ∀ u : Fin ℓ → Bool, Fin.init (f u) = fS (projS u) := fun u => by
    funext j
    simp only [fS, Fin.init]
    refine eq_of_agree_depInputs f j.castSucc fun i hi => ?_
    have hiS : i ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩
    simp [extS, projS, hiS]
  have hproj_dist : (iidBernoulliPMF ℓ b hb).map projS = iidBernoulliPMF S.card b hb := by
    let splitS := Equiv.piEquivPiSubtypeProd (fun i : Fin ℓ => i ∈ S) (fun _ => Bool)
    let eAll : (Fin S.card → Bool) × ({i : Fin ℓ // i ∉ S} → Bool) ≃ (Fin ℓ → Bool) :=
      (Equiv.prodCongr (Equiv.arrowCongr eS (Equiv.refl Bool)) (Equiv.refl _)).trans splitS.symm
    ext v
    rw [PMF.map_apply, tsum_fintype, ← Equiv.sum_comp eAll, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single v]
    · have hpt : ∀ w : {i : Fin ℓ // i ∉ S} → Bool,
          (if v = projS (eAll (v, w)) then iidBernoulliPMF ℓ b hb (eAll (v, w)) else 0) =
            iidBernoulliPMF S.card b hb v *
              ∏ i : {i : Fin ℓ // i ∉ S}, bernoulliPMF b hb (w i) := by
        intro w
        have hproj_eq : projS (eAll (v, w)) = v := by
          funext k; simp [projS, eAll, splitS, Equiv.piEquivPiSubtypeProd, (eS k).2]
        rw [hproj_eq, ite_eq_left_of_eq_true _ _ (eq_true rfl), iidBernoulliPMF_apply,
          iidBernoulliPMF_apply]
        rw [← Finset.prod_mul_prod_compl S]
        congr 1
        · rw [← Finset.prod_attach S]
          change ∏ i : {i : Fin ℓ // i ∈ S}, _ = _
          rw [← Equiv.prod_comp eS]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp [eAll, splitS, Equiv.piEquivPiSubtypeProd, (eS k).2]
        · rw [← Finset.prod_attach Sᶜ]
          refine Finset.prod_nbij (fun i => (⟨i.1, Finset.mem_compl.mp i.2⟩ :
              {i : Fin ℓ // i ∉ S})) (fun _ _ => Finset.mem_univ _)
            (fun a _ c _ h => by
              dsimp only at h
              exact Subtype.ext (congrArg (Subtype.val : {i : Fin ℓ // i ∉ S} → _) h))
            (fun ⟨i, hi⟩ _ => ⟨⟨i, Finset.mem_compl.mpr hi⟩, Finset.mem_univ _, rfl⟩)
            fun i _ => ?_
          simp [eAll, splitS, Equiv.piEquivPiSubtypeProd, Finset.mem_compl.mp i.2]
      have hsum_w : ∑ w : {i : Fin ℓ // i ∉ S} → Bool,
          ∏ i : {i : Fin ℓ // i ∉ S}, bernoulliPMF b hb (w i) = 1 := by
        rw [← Fintype.prod_sum]
        refine Finset.prod_eq_one fun _ _ => ?_
        have := PMF.tsum_coe (bernoulliPMF b hb)
        rwa [tsum_fintype] at this
      refine (Finset.sum_congr rfl fun w _ => by convert hpt w).trans ?_
      rw [← Finset.mul_sum, hsum_w, mul_one]
    · intro v' _ hv'
      refine Finset.sum_eq_zero fun w _ => ?_
      have hproj_eq : projS (eAll (v', w)) = v' := by
        funext k; simp [projS, eAll, splitS, Equiv.piEquivPiSubtypeProd, (eS k).2]
      simp [hproj_eq, hv'.symm]
    · intro h; exact absurd (Finset.mem_univ v) h
  -- Upper bound H(Y) ≤ S.card * bernoulliEntropy b ≤ (d * N) * (1 / (2 * d)) = N / 2
  have hH_le : Cslib.Probability.PMF.entropy Y ≤ (N : ℝ) / 2 := by
    have hY_eq : Y = (iidBernoulliPMF S.card b hb).map fS := by
      rw [← hproj_dist, PMF.map_comp]
      exact congrArg (PMF.map · (iidBernoulliPMF ℓ b hb)) (funext hfactor)
    have h1 : Cslib.Probability.PMF.entropy Y ≤ (S.card : ℝ) * bernoulliEntropy b := by
      rw [hY_eq]
      exact (Cslib.Probability.PMF.entropy_map_le _ fS).trans_eq
        (entropy_iidBernoulliPMF S.card b hb)
    have hHb : bernoulliEntropy b ≤ (2 * (d : ℝ))⁻¹ := by
      have hlog4_pos : 0 < Real.log 4 := by linarith [one_lt_log_four]
      have h1m : 1 - 4 * b ^ 2 ≤ ((2 * (d : ℝ))⁻¹) ^ Real.log 4 := by linarith
      have h1m_nn : 0 ≤ 1 - 4 * b ^ 2 := by
        have := abs_le.mp hb; nlinarith
      calc bernoulliEntropy b ≤ (1 - 4 * b ^ 2) ^ (1 / Real.log 4) :=
            (claim_bernoulli_entropy_bounds hb).2
        _ ≤ (((2 * (d : ℝ))⁻¹) ^ Real.log 4) ^ (1 / Real.log 4) :=
            Real.rpow_le_rpow h1m_nn h1m (by positivity)
        _ = (2 * (d : ℝ))⁻¹ := by
            rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (ne_of_gt hlog4_pos),
              Real.rpow_one]
    have hS_R : (S.card : ℝ) ≤ (d : ℝ) * (N : ℝ) := by exact_mod_cast hS_card
    calc Cslib.Probability.PMF.entropy Y ≤ (S.card : ℝ) * bernoulliEntropy b := h1
      _ ≤ ((d : ℝ) * (N : ℝ)) * (2 * (d : ℝ))⁻¹ :=
          mul_le_mul hS_R hHb (bernoulliEntropy_nonneg hb) (by positivity)
      _ = (N : ℝ) / 2 := by
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
          field_simp [ne_of_gt hd_pos]
  -- Combine with entropy_ge_of_tvd_uniform!
  have hlow := entropy_ge_of_tvd_uniform Y
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have htvd_Y : (1 / 2 : ℝ) - 1 / (N : ℝ) ≤ tvd Y (uniformOfFintype (Fin N → Bool)) := by
    rw [sub_le_iff_le_add]
    have hmul : (1 / 2 : ℝ) * (N : ℝ) ≤
        (tvd Y (uniformOfFintype (Fin N → Bool)) + 1 / (N : ℝ)) * (N : ℝ) := by
      have h1 : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel (ne_of_gt hN_pos)
      nlinarith
    exact le_of_mul_le_mul_right hmul hN_pos
  exact htvd_Y.trans htvd_proj

/-! ### Witness for the conditioning gap in Claim C.4 (`eq:likely_y-fixed`) -/

/-- Compiling witness showing that a distribution `q` on `{0, 1}^{N + 1}` with Shannon entropy
at most `γ · N + 1` (e.g. `γ = 1 / log N`, far below `N - N^{3α} / k`) can still satisfy the
`eq:likely_y-fixed` criterion `2^N · q(z) ≥ γ` on EVERY single string in the support of
`D = (X, h(X))` (giving `Pr[D ∈ T_F'] = 1` rather than `≤ 1 / (3 N)`).
This motivates replacing `T_F'` with the typical-set test `testTFHeavy` in
`BiasedNoiseBound.lean`. -/
theorem counterexample_likely_yFixed_entropy_bound {N : ℕ} (h : (Fin N → Bool) → Bool)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let z₀ : Fin (N + 1) → Bool := Fin.snoc (fun _ => false) (!h (fun _ => false))
    let q : PMF (Fin (N + 1) → Bool) :=
      (bernoulliPMF (1 / 2 - γ) (by rw [abs_le]; constructor <;> linarith)).bind fun b =>
        if b then targetDist h else PMF.pure z₀
    (∀ z ∈ (targetDist h).support, γ ≤ (2 : ℝ) ^ N * (q z).toReal) ∧
      Cslib.Probability.PMF.entropy q ≤ γ * (N : ℝ) + 1 := by
  intro z₀ q
  have hzb : |1 / 2 - γ| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  have hp_true : (bernoulliPMF (1 / 2 - γ) hzb true).toReal = γ := by
    rw [bernoulliPMF_apply_toReal]; simp
  have hp_false : (bernoulliPMF (1 / 2 - γ) hzb false).toReal = 1 - γ := by
    rw [bernoulliPMF_apply_toReal]; simp; ring
  constructor
  · intro z hz
    have hq_ge : γ * (targetDist h z).toReal ≤ (q z).toReal := by
      have h1 : (q z).toReal = γ * (targetDist h z).toReal + (1 - γ) * (PMF.pure z₀ z).toReal := by
        simp only [q, PMF.bind_apply, tsum_fintype, Fintype.sum_bool]
        rw [ENNReal.toReal_add (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
          (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul, hp_true, hp_false]
        simp
      rw [h1]
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - γ) (ENNReal.toReal_nonneg (a :=
        PMF.pure z₀ z))]
    have ht_eq : (targetDist h z).toReal = ((2 : ℝ) ^ N)⁻¹ := by
      have hne' : (targetDist h z).toReal ≠ 0 :=
        ENNReal.toReal_ne_zero.mpr ⟨hz, PMF.apply_ne_top _ _⟩
      rw [targetDist_apply] at hne' ⊢
      split_ifs at hne' ⊢
      · rw [inv_pow]
      · exact absurd rfl hne'
    have hpow_ne : (2 : ℝ) ^ N ≠ 0 := by positivity
    calc γ = (2 : ℝ) ^ N * (γ * ((2 : ℝ) ^ N)⁻¹) := by field_simp [hpow_ne]
      _ = (2 : ℝ) ^ N * (γ * (targetDist h z).toReal) := by rw [ht_eq]
      _ ≤ (2 : ℝ) ^ N * (q z).toReal := mul_le_mul_of_nonneg_left hq_ge (by positivity)
  · -- H(q) ≤ H(B, Z) = H(B) + γ H(targetDist h) + (1 - γ) H(pure z₀) = H(B) + γ N ≤ 1 + γ N
    let pB := bernoulliPMF (1 / 2 - γ) hzb
    let joint := pB.bind fun b => (if b then targetDist h else PMF.pure z₀).map (b, ·)
    have hq_snd : q = joint.map Prod.snd := by
      simp only [q, joint, PMF.map_bind, PMF.map_comp]
      congr 1; funext b
      change (if b then targetDist h else PMF.pure z₀) =
        (if b then targetDist h else PMF.pure z₀).map id
      rw [PMF.map_id]
    have hH_le : Cslib.Probability.PMF.entropy q ≤ Cslib.Probability.PMF.entropy joint := by
      rw [hq_snd]; exact Cslib.Probability.PMF.entropy_map_le joint Prod.snd
    have hH_joint : Cslib.Probability.PMF.entropy joint =
        Cslib.Probability.PMF.entropy pB +
          γ * Cslib.Probability.PMF.entropy (targetDist h) := by
      rw [Cslib.Probability.PMF.entropy_bind_pair, Fintype.sum_bool, hp_true, hp_false]
      simp [Cslib.Probability.PMF.entropy_pure]
    have hH_pB : Cslib.Probability.PMF.entropy pB ≤ 1 := by
      rw [Cslib.Probability.PMF.entropy_eq_sum, Fintype.sum_bool, hp_true, hp_false]
      rw [div_le_one (Real.log_pos (by norm_num))]
      simpa [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub] using
        Real.binEntropy_le_log_two (p := γ)
    have hH_target : Cslib.Probability.PMF.entropy (targetDist h) = (N : ℝ) := by
      let enc : (Fin N → Bool) → (Fin (N + 1) → Bool) := fun x => Fin.snoc x (h x)
      have henc_inj : Function.Injective enc := fun x y hxy => by
        have := congrArg Fin.init hxy
        simpa [enc] using this
      have ht_map : (uniformOfFintype (Fin N → Bool)).map enc = targetDist h := rfl
      rw [← ht_map, Cslib.Probability.PMF.entropy_map_of_injective _ henc_inj,
        Cslib.Probability.PMF.entropy_uniform]
      simp [Fintype.card_bool, Fintype.card_fin, Real.logb_pow]
    rw [hH_target] at hH_joint
    linarith

end

end Papers.arxiv_2301_00995

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Faulhuber, Stefan Steinerberger,
   "Maximal Polarization for Periodic Configurations on the Real Line", arXiv:2305.01532,
   https://arxiv.org/abs/2305.01532v2, DOI: https://doi.org/10.1093/imrn/rnae003. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.DirichletPoincare
public import PaperLib.Analysis.Fourier.FejerStability

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Data.Int.Interval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Papers.arxiv_2305_01532.Defs

/-!
# Trigonometric Polynomial Midpoint Bounds via Modified Poincaré

Formalization of Section 5.6 (Part 2) of Faulhuber and Steinerberger,
*Maximal polarization for periodic configurations on the real line* (IMRN 2024,
`arXiv:2305.01532v2`):

1. **Modified Poincaré inequality** (`modified_poincare_inequality`): boundary-bounded `H¹`
   estimate on `[a, b]`, re-exported from `Sobolev.modified_poincare_inequality`.
2. **Equispaced midpoint negativity** (`trigPoly_midpoint_min_le`, `trigPoly_midpoint_sInf_le`):
   every real-valued trigonometric polynomial of degree at most `(n - 1) / 2` with zero mean
   attains a value `≤ -‖f‖_{L^2([0, 1])} / (3 n ^ 2)` at some midpoint `(k + 1 / 2) / n`.
3. **Even-`n` tightness witness** (`trigPoly_midpoint_even_tightness`): for even `n > 0`,
   `f x = 2 * cos (π n x)` has frequencies `± n / 2`, vanishes at every midpoint
   `(k + 1 / 2) / n`, and satisfies `∫ x in 0..1, f x ^ 2 = 2`.
4. **Unconstrained minimum bound** (`trigPoly_min_le_neg_div_three_sqrt`): every real-valued
   mean-zero trigonometric polynomial of degree at most `n - 1` satisfies
   `min_{0 ≤ x ≤ 1} f x ≤ -‖f‖_{L^2([0, 1])} / (3 √n)`.

All results are proved unconditionally under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_01532.modified_poincare_inequality`
* `Papers.arxiv_2305_01532.trigPoly_midpoint_min_le`
* `Papers.arxiv_2305_01532.trigPoly_midpoint_sInf_le`
* `Papers.arxiv_2305_01532.trigPoly_midpoint_even_tightness`
* `Papers.arxiv_2305_01532.trigPoly_min_le_neg_div_three_sqrt`

## Source correspondence

* `polarization_final_arxiv.tex`, Section 5.6 (`polarization_final_arxiv.tex:651-781`):
  * Proposition 5.6.2 (Modified Poincaré Inequality, lines 664–670):
    `modified_poincare_inequality`.
  * Lemma 5.6.1 (lines 654–657): `trigPoly_midpoint_min_le`, `trigPoly_midpoint_sInf_le`.
  * Even-`n` tightness remark (lines 658–661): `trigPoly_midpoint_even_tightness`.
  * Lemma 5.6.3 (lines 766–769): `trigPoly_min_le_neg_div_three_sqrt`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_01532

open Complex MeasureTheory Real

/-- **Modified Poincaré inequality**: for a real function continuous on `[a, b]`,
differentiable on `(a, b)` with `L²` derivative `f'`, and bounded at the endpoints by `M ≥ 0`,
`∫ x in a..b, f x ^ 2 ≤ M ^ 2 * (b - a) + 2 * M * √(b - a) * √(((b - a) / π) ^ 2 * ∫ f'^2) +`
`((b - a) / π) ^ 2 * ∫ f'^2`. -/
theorem modified_poincare_inequality {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hff' : ∀ t ∈ Set.Ioo a b, HasDerivAt f (f' t) t)
    (hf' : MemLp f' 2 (volume.restrict (Set.Ioc a b)))
    {M : ℝ} (hM : 0 ≤ M) (hfa : |f a| ≤ M) (hfb : |f b| ≤ M) :
    ∫ x in a..b, f x ^ 2 ≤
      M ^ 2 * (b - a) +
        2 * M * Real.sqrt (b - a) *
          Real.sqrt (((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2) +
        ((b - a) / Real.pi) ^ 2 * ∫ x in a..b, f' x ^ 2 :=
  Sobolev.modified_poincare_inequality hab hf_cont hff' hf' hM hfa hfb

/-! ### Trigonometric polynomial helpers -/

private lemma continuous_finset_sum_aux {s : Finset ℤ} {g : ℤ → ℝ → ℂ}
    (hg : ∀ j ∈ s, Continuous (g j)) : Continuous (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum_aux {s : Finset ℤ} {g : ℤ → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ j ∈ s, IntervalIntegrable (g j) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ j ∈ s, g j x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact intervalIntegrable_const
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hg j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegral_finset_sum_aux {s : Finset ℤ} {g : ℤ → ℝ → ℂ} {a b : ℝ}
    (hg : ∀ j ∈ s, IntervalIntegrable (g j) volume a b) :
    ∫ x in a..b, ∑ j ∈ s, g j x = ∑ j ∈ s, ∫ x in a..b, g j x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hg j (Finset.mem_insert_self j s))
      (intervalIntegrable_finset_sum_aux fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

private lemma exp_two_pi_I_int_periodic (j : ℤ) (x : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * j * ((x + 1 : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * j * x) := by
  have h : 2 * Real.pi * Complex.I * (j : ℂ) * ((x + 1 : ℝ) : ℂ) =
      2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ) + (j : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma trigPoly_continuous {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    Continuous f := by
  have hfun : f = fun x : ℝ ↦
      (∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))).re := by
    ext x
    rw [← hf x, Complex.ofReal_re]
  rw [hfun]
  refine Complex.continuous_re.comp (continuous_finset_sum_aux fun j _ ↦ ?_)
  exact continuous_const.mul
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma trigPoly_periodic {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    Function.Periodic f 1 := by
  intro x
  apply Complex.ofReal_injective
  rw [hf (x + 1), hf x]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [exp_two_pi_I_int_periodic]

private lemma trigPoly_hasDerivAt {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∃ f' : ℝ → ℝ,
      (∀ x : ℝ, HasDerivAt f (f' x) x) ∧
      (∀ x : ℝ, (f' x : ℂ) =
        ∑ j ∈ s, (2 * Real.pi * Complex.I * j * a j) *
          Complex.exp (2 * Real.pi * Complex.I * j * x)) ∧
      Continuous f' := by
  let F : ℝ → ℂ :=
    fun x : ℝ ↦ ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))
  let F' : ℝ → ℂ :=
    fun x : ℝ ↦ ∑ j ∈ s, (2 * Real.pi * Complex.I * (j : ℂ) * a j) *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))
  have hF : ∀ x : ℝ, HasDerivAt F (F' x) x := by
    intro x
    have hterm : ∀ j ∈ s,
        HasDerivAt (fun t : ℝ ↦ a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)))
          ((2 * Real.pi * Complex.I * (j : ℂ) * a j) *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))) x := by
      intro j _
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))
          (2 * Real.pi * Complex.I * (j : ℂ)) x := by
        simpa using ((hasDerivAt_id x).ofReal_comp.const_mul
          (2 * Real.pi * Complex.I * (j : ℂ)))
      have hexp := hlin.cexp
      have hmul := hexp.const_mul (a j)
      refine hmul.congr_deriv ?_
      ring
    simpa [F, F'] using HasDerivAt.fun_sum hterm
  refine ⟨fun x ↦ (F' x).re, ?_, ?_, ?_⟩
  · intro x
    have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hF x)
    have hfun : (⇑Complex.reCLM ∘ F) = f := by
      ext t
      change (F t).re = f t
      have hFt : F t = (f t : ℂ) := (hf t).symm
      rw [hFt, Complex.ofReal_re]
    rwa [hfun] at hre
  · intro x
    have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hF x)
    have hfun : (⇑Complex.imCLM ∘ F) = fun _ ↦ (0 : ℝ) := by
      ext t
      change (F t).im = 0
      have hFt : F t = (f t : ℂ) := (hf t).symm
      rw [hFt, Complex.ofReal_im]
    rw [hfun] at him
    have him0 : (F' x).im = 0 := him.unique (hasDerivAt_const x (0 : ℝ))
    exact Complex.ext rfl him0.symm
  · refine Complex.continuous_re.comp (continuous_finset_sum_aux fun j _ ↦ ?_)
    exact continuous_const.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))

private lemma continuous_memLp_Ioc {f : ℝ → ℝ} (hf : Continuous f) (a b : ℝ) :
    MemLp f 2 (volume.restrict (Set.Ioc a b)) := by
  have : Fact (volume (Set.Ioc a b) < ⊤) := ⟨measure_Ioc_lt_top⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  exact hC x (Set.Ioc_subset_Icc_self hx)

private lemma intervalIntegral_exp_two_pi_I_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * m * x) =
      if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    let c : ℂ := 2 * Real.pi * Complex.I * m
    have hc : c ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hm)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    let G : ℝ → ℂ := fun x ↦ Complex.exp (c * x) / c
    have hG : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt G (Complex.exp (2 * Real.pi * Complex.I * m * x)) x := by
      intro x _
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
      have hexp := hlin.cexp.div_const c
      refine hexp.congr_deriv ?_
      dsimp [c]
      exact mul_div_cancel_right₀ _ hc
    have hint : IntervalIntegrable
        (fun x : ℝ ↦ Complex.exp (2 * Real.pi * Complex.I * m * x)) volume 0 1 :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint]
    have h1 : Complex.exp (c * 1) = 1 := by
      have hc' : c * 1 = (m : ℂ) * (2 * Real.pi * Complex.I) := by
        simp [c]; ring
      rw [hc', Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (c * 0) = 1 := by simp
    have hG1 : G 1 = 1 / c := by dsimp [G]; rw [h1]
    have hG0 : G 0 = 1 / c := by dsimp [G]; rw [h0]
    rw [hG1, hG0, sub_self]

private lemma trigPoly_integral_eq_zero {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (h0 : 0 ∉ s)
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∫ x in (0 : ℝ)..1, f x = 0 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_zero, ← intervalIntegral.integral_ofReal]
  have hfun : (fun x : ℝ ↦ (f x : ℂ)) =
      fun x : ℝ ↦ ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) :=
    funext hf
  rw [hfun, intervalIntegral_finset_sum_aux]
  · refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral_exp_two_pi_I_int]
    have hne : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
    simp [hne]
  · intro j _
    exact (continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1

private lemma trigPoly_parseval {s : Finset ℤ} {a : ℤ → ℂ} {f : ℝ → ℝ}
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∫ x in (0 : ℝ)..1, f x ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hsq : (fun x : ℝ ↦ ((f x ^ 2 : ℝ) : ℂ)) =
      fun x : ℝ ↦ ∑ j ∈ s, ∑ k ∈ s,
        (a j * starRingEnd ℂ (a k)) *
          Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * (x : ℂ)) := by
    ext x
    have hreal : ((f x ^ 2 : ℝ) : ℂ) = (f x : ℂ) * starRingEnd ℂ (f x : ℂ) := by
      rw [Complex.conj_ofReal, Complex.ofReal_pow, sq]
    rw [hreal, hf x, map_sum]
    have hconj : (∑ k ∈ s, starRingEnd ℂ (a k * Complex.exp (2 * Real.pi * Complex.I * k * x))) =
        ∑ k ∈ s, starRingEnd ℂ (a k) * Complex.exp (-(2 * Real.pi * Complex.I * k * x)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj]
      congr 2
      simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
      ring
    rw [hconj, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have hexp : Complex.exp (2 * Real.pi * Complex.I * j * x) *
        Complex.exp (-(2 * Real.pi * Complex.I * k * x)) =
        Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * x) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      a j * Complex.exp (2 * Real.pi * Complex.I * j * x) *
          (starRingEnd ℂ (a k) * Complex.exp (-(2 * Real.pi * Complex.I * k * x)))
        = (a j * starRingEnd ℂ (a k)) *
            (Complex.exp (2 * Real.pi * Complex.I * j * x) *
              Complex.exp (-(2 * Real.pi * Complex.I * k * x))) := by ring
      _ = (a j * starRingEnd ℂ (a k)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j - k : ℤ) : ℂ) * x) := by rw [hexp]
  rw [hsq, intervalIntegral_finset_sum_aux]
  · push_cast
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [intervalIntegral_finset_sum_aux]
    · have hterm : ∀ k ∈ s, ∫ x in (0 : ℝ)..1,
          (a j * starRingEnd ℂ (a k)) *
            Complex.exp (2 * Real.pi * Complex.I * ((j : ℂ) - (k : ℂ)) * (x : ℂ)) =
          if k = j then (‖a j‖ ^ 2 : ℂ) else 0 := by
        intro k _
        have hsub : ((j : ℂ) - (k : ℂ)) = ((j - k : ℤ) : ℂ) := by push_cast; rfl
        rw [intervalIntegral.integral_const_mul]
        simp_rw [hsub]
        rw [intervalIntegral_exp_two_pi_I_int (j - k)]
        by_cases hkj : k = j
        · subst hkj
          simp [Complex.mul_conj']
        · have hne : j - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hkj)
          simp [hkj, hne]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left_iff.mpr (fun h ↦ absurd hj h)]
    · intro k _
      exact (continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1
  · intro j _
    refine (continuous_finset_sum_aux fun k _ ↦ continuous_const.mul (Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal))).intervalIntegrable 0 1

private lemma sum_exp_midpoint_eq_zero {n : ℕ} (hn : 0 < n) {j : ℤ}
    (hj0 : j ≠ 0) (hjn : j.natAbs < n) :
    ∑ k : Fin n, Complex.exp (2 * Real.pi * Complex.I * j * (((k : ℝ) + 1 / 2) / n)) = 0 := by
  let w : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / (2 * n))
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I * j / n)
  have hterm : ∀ k : Fin n,
      Complex.exp (2 * Real.pi * Complex.I * j * (((k : ℝ) + 1 / 2) / n)) =
        w * z ^ (k : ℕ) := by
    intro k
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : 2 * Real.pi * Complex.I * j * (((k : ℝ) + 1 / 2) / n) =
        2 * Real.pi * Complex.I * (j : ℂ) / (2 * (n : ℂ)) +
          ((k : ℕ) : ℂ) * (2 * Real.pi * Complex.I * (j : ℂ) / (n : ℂ)) := by
      push_cast
      field_simp [hn0]
      ring
    rw [harg, Complex.exp_add, Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hzn : z ^ n = 1 := by
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hmul : (n : ℂ) * (2 * Real.pi * Complex.I * j / n) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hn0]
    rw [← Complex.exp_nat_mul, hmul, Complex.exp_int_mul_two_pi_mul_I]
  have hz_ne : z ≠ 1 := by
    intro hz1
    rw [Complex.exp_eq_one_iff] at hz1
    obtain ⟨m, hm⟩ := hz1
    have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hrat : (j : ℂ) = (m : ℂ) * (n : ℂ) := by
      have hm' : (2 * Real.pi * Complex.I) * ((j : ℂ) / n) =
          (2 * Real.pi * Complex.I) * (m : ℂ) := by
        calc
          (2 * Real.pi * Complex.I) * ((j : ℂ) / n)
            = 2 * Real.pi * Complex.I * j / n := by ring
          _ = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
          _ = (2 * Real.pi * Complex.I) * (m : ℂ) := by ring
      have hdiv := mul_left_cancel₀ hpi hm'
      exact (div_eq_iff hn0).mp hdiv
    have hj_eq : j = m * n := by
      exact_mod_cast hrat
    have hdvd : n ∣ j.natAbs := by
      refine ⟨m.natAbs, ?_⟩
      rw [hj_eq, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
    have hle : n ≤ j.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hj0) hdvd
    omega
  have hgeom : (z - 1) * ∑ k ∈ Finset.range n, z ^ k = 0 := by
    rw [mul_geom_sum, hzn, sub_self]
  have hsum0 : ∑ k ∈ Finset.range n, z ^ k = 0 :=
    (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hz_ne)
  rw [hsum0, mul_zero]

/-! ### Lemma 5.6.1: Equispaced midpoint negativity -/

/-- **Equispaced midpoint bound for trigonometric polynomials**: a real-valued trigonometric
polynomial `f` of degree at most `(n - 1) / 2` with zero constant term satisfies
`f ((k + 1 / 2) / n) ≤ -√(∫ x in 0..1, f x ^ 2) / (3 n ^ 2)` for some `k : Fin n`. -/
theorem trigPoly_midpoint_min_le {n : ℕ} (hn : 0 < n) (a : ℤ → ℂ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
        a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∃ k : Fin n,
      f (((k : ℝ) + 1 / 2) / n) ≤
        -Real.sqrt (∫ x in (0 : ℝ)..1, f x ^ 2) / (3 * (n : ℝ) ^ 2) := by
  let s : Finset ℤ :=
    (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0
  change ∀ x : ℝ, (f x : ℂ) = ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x) at hf
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn2
  · obtain rfl : n = 1 := h1.symm
    have hs_empty : s = ∅ := by simp [s]
    have hf0 : ∀ x : ℝ, f x = 0 := fun x ↦ by
      apply Complex.ofReal_injective
      simp [hf x, hs_empty]
    refine ⟨⟨0, Nat.one_pos⟩, ?_⟩
    simp [hf0]
  have hf_cont : Continuous f := trigPoly_continuous hf
  have hf_per : Function.Periodic f 1 := trigPoly_periodic hf
  have hmid_sum : ∑ k : Fin n, f (((k : ℝ) + 1 / 2) / n) = 0 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_zero]
    simp_rw [hf]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj0 : j ≠ 0 := (Finset.mem_erase.mp hj).1
    have hj_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
    have hjn : j.natAbs < n := by omega
    have hcoe : ∀ k : Fin n,
        ((((k : ℝ) + 1 / 2) / (n : ℝ) : ℝ) : ℂ) = ((k : ℝ) + 1 / 2) / (n : ℂ) :=
      fun k ↦ by push_cast; rfl
    rw [← Finset.mul_sum]
    simp_rw [hcoe]
    rw [sum_exp_midpoint_eq_zero hn hj0 hjn, mul_zero]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ
    (fun k : Fin n ↦ f (((k : ℝ) + 1 / 2) / n)) Finset.univ_nonempty
  let X : ℝ := f (((k_min : ℝ) + 1 / 2) / n)
  have hX_le : ∀ k : Fin n, X ≤ f (((k : ℝ) + 1 / 2) / n) :=
    fun k ↦ hk_min k (Finset.mem_univ k)
  have hX_nonpos : X ≤ 0 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsum_le : (n : ℝ) * X ≤ ∑ k : Fin n, f (((k : ℝ) + 1 / 2) / n) := by
      calc
        (n : ℝ) * X = ∑ _k : Fin n, X := by simp
        _ ≤ ∑ k : Fin n, f (((k : ℝ) + 1 / 2) / n) := Finset.sum_le_sum fun k _ ↦ hX_le k
    rw [hmid_sum] at hsum_le
    nlinarith
  have hM_bound : ∀ k : Fin n, |f (((k : ℝ) + 1 / 2) / n)| ≤ (n : ℝ) * (-X) := by
    intro k
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hlow : -((n : ℝ) * (-X)) ≤ f (((k : ℝ) + 1 / 2) / n) := by
      have h1 : (n : ℝ) * X ≤ X := by nlinarith
      linarith [hX_le k]
    have hhigh : f (((k : ℝ) + 1 / 2) / n) ≤ (n : ℝ) * (-X) := by
      have hrest : ((n - 1 : ℕ) : ℝ) * X ≤
          ∑ j ∈ Finset.univ.erase k, f (((j : ℝ) + 1 / 2) / n) := by
        calc
          ((n - 1 : ℕ) : ℝ) * X = ∑ _j ∈ Finset.univ.erase k, X := by
            simp [Finset.card_erase_of_mem (Finset.mem_univ k)]
          _ ≤ ∑ j ∈ Finset.univ.erase k, f (((j : ℝ) + 1 / 2) / n) :=
            Finset.sum_le_sum fun j _ ↦ hX_le j
      have hsplit : f (((k : ℝ) + 1 / 2) / n) +
          ∑ j ∈ Finset.univ.erase k, f (((j : ℝ) + 1 / 2) / n) = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun j : Fin n ↦ f (((j : ℝ) + 1 / 2) / n))
          (Finset.mem_univ k), hmid_sum]
      have hn_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub hn]; norm_num
      rw [hn_cast] at hrest
      nlinarith
    exact abs_le.mpr ⟨hlow, hhigh⟩
  let M : ℝ := (n : ℝ) * (-X)
  have hM_nonneg : 0 ≤ M := mul_nonneg (Nat.cast_nonneg n) (neg_nonneg.mpr hX_nonpos)
  obtain ⟨f', hff', hf'_eq, hf'_cont⟩ := trigPoly_hasDerivAt hf
  have h_pt : ∀ k : ℕ, (k : ℝ) < n →
      ∫ x in (((k : ℝ) + 1 / 2) / n)..(((k : ℝ) + 3 / 2) / n), f x ^ 2 ≤
        M ^ 2 * (1 / n) +
          2 * M * Real.sqrt (1 / n) *
            ((1 / ((n : ℝ) * Real.pi)) *
              Real.sqrt (∫ x in (((k : ℝ) + 1 / 2) / n)..(((k : ℝ) + 3 / 2) / n), f' x ^ 2)) +
          (1 / ((n : ℝ) * Real.pi)) ^ 2 *
            ∫ x in (((k : ℝ) + 1 / 2) / n)..(((k : ℝ) + 3 / 2) / n), f' x ^ 2 := by
    intro k hk
    have hk_lt : k < n := by exact_mod_cast hk
    let ak : ℝ := ((k : ℝ) + 1 / 2) / n
    let bk : ℝ := ((k : ℝ) + 3 / 2) / n
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hdiff : bk - ak = 1 / n := by
      dsimp [ak, bk]; field_simp [hn_pos.ne']; ring
    have hab : ak < bk := by
      have : 0 < bk - ak := by rw [hdiff]; positivity
      linarith
    have hfa : |f ak| ≤ M := hM_bound ⟨k, hk_lt⟩
    have hfb : |f bk| ≤ M := by
      by_cases hkn : k + 1 < n
      · have hbk : bk = (((⟨k + 1, hkn⟩ : Fin n) : ℝ) + 1 / 2) / n := by
          dsimp [bk]; push_cast; ring
        rw [hbk]
        exact hM_bound ⟨k + 1, hkn⟩
      · have hkn_eq : k + 1 = n := by omega
        have hbk : bk = (((⟨0, hn⟩ : Fin n) : ℝ) + 1 / 2) / n + 1 := by
          dsimp [bk]
          have hkn_r : (k : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hkn_eq
          simp only [Nat.cast_zero, zero_add]
          field_simp [hn_pos.ne']
          linarith [hkn_r]
        rw [hbk, hf_per]
        exact hM_bound ⟨0, hn⟩
    have hmp := Sobolev.modified_poincare_inequality hab hf_cont.continuousOn
      (fun t _ ↦ hff' t) (continuous_memLp_Ioc hf'_cont ak bk) hM_nonneg hfa hfb
    rw [hdiff] at hmp
    have hcoeff_nonneg : 0 ≤ (1 : ℝ) / ((n : ℝ) * Real.pi) := by positivity
    have hdiv : ((1 : ℝ) / n) / Real.pi = 1 / ((n : ℝ) * Real.pi) := by ring
    have hIk_nonneg : 0 ≤ ∫ x in ak..bk, f' x ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    rw [hdiv, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoeff_nonneg] at hmp
    exact hmp
  let a_pt : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1 / 2) / n
  have hf2_cont : Continuous (fun x ↦ f x ^ 2) := hf_cont.pow 2
  have hf'2_cont : Continuous (fun x ↦ f' x ^ 2) := hf'_cont.pow 2
  have hf2_per : Function.Periodic (fun x ↦ f x ^ 2) 1 := fun x ↦ by
    dsimp only; rw [hf_per x]
  have hf'2_per : Function.Periodic (fun x ↦ f' x ^ 2) 1 := fun x ↦ by
    dsimp only; rw [trigPoly_periodic hf'_eq x]
  have ha_step : ∀ k : ℕ, a_pt (k + 1) = ((k : ℝ) + 3 / 2) / n := fun k ↦ by
    dsimp [a_pt]; push_cast; ring
  have hsum_lhs : ∑ k ∈ Finset.range n, ∫ x in a_pt k..a_pt (k + 1), f x ^ 2 =
      ∫ x in (0 : ℝ)..1, f x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hf2_cont.intervalIntegrable _ _)]
    have ha0 : a_pt 0 = 1 / (2 * (n : ℝ)) := by dsimp [a_pt]; ring
    have han : a_pt n = a_pt 0 + 1 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp [a_pt]; field_simp [hn0]; ring
    rw [han]
    simpa only [zero_add] using hf2_per.intervalIntegral_add_eq (a_pt 0) 0
  have hsum_f' : ∑ k ∈ Finset.range n, ∫ x in a_pt k..a_pt (k + 1), f' x ^ 2 =
      ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
    rw [intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hf'2_cont.intervalIntegrable _ _)]
    have han : a_pt n = a_pt 0 + 1 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      dsimp [a_pt]; field_simp [hn0]; ring
    rw [han]
    simpa only [zero_add] using hf'2_per.intervalIntegral_add_eq (a_pt 0) 0
  have hsum_ineq :
      ∫ x in (0 : ℝ)..1, f x ^ 2 ≤
        M ^ 2 +
          2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) *
            ∑ k ∈ Finset.range n, Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2) +
          (1 / ((n : ℝ) * Real.pi)) ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
    have hpt' : ∀ k ∈ Finset.range n,
        ∫ x in a_pt k..a_pt (k + 1), f x ^ 2 ≤
          M ^ 2 * (1 / n) +
            2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) *
              Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2) +
            (1 / ((n : ℝ) * Real.pi)) ^ 2 *
              ∫ x in a_pt k..a_pt (k + 1), f' x ^ 2 := by
      intro k hk
      have hk' : (k : ℝ) < n := by exact_mod_cast Finset.mem_range.mp hk
      simpa only [a_pt, ha_step k, mul_assoc] using h_pt k hk'
    have hsum := Finset.sum_le_sum hpt'
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    rw [hsum_lhs, hsum_f'] at hsum
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hM2 : (n : ℝ) * (M ^ 2 * (1 / n)) = M ^ 2 := by field_simp [hn0]
    linarith
  have hcs :
      ∑ k ∈ Finset.range n, Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2) ≤
        Real.sqrt n * Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2) := by
    have hsq_le :
        (∑ k ∈ Finset.range n, Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2)) ^ 2 ≤
          (n : ℝ) * ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
        (fun _ ↦ (1 : ℝ))
        (fun k ↦ Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2))
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        at hcs0
      have hsq_id :
          (∑ k ∈ Finset.range n, (Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2)) ^ 2) =
            ∫ x in (0 : ℝ)..1, f' x ^ 2 := by
        rw [← hsum_f']
        refine Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt ?_
        have hle : a_pt k ≤ a_pt (k + 1) := by
          dsimp [a_pt]
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          gcongr
          linarith
        exact intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _
      rwa [hsq_id] at hcs0
    have hnonneg : 0 ≤ Real.sqrt n * Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2) := by positivity
    refine le_of_sq_le_sq ?_ hnonneg
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
    exact hsq_le
  have hpars_f : ∫ x in (0 : ℝ)..1, f x ^ 2 = ∑ j ∈ s, ‖a j‖ ^ 2 := trigPoly_parseval hf
  have hpars_f' :
      ∫ x in (0 : ℝ)..1, f' x ^ 2 =
        ∑ j ∈ s, (2 * Real.pi * (j : ℝ)) ^ 2 * ‖a j‖ ^ 2 := by
    rw [trigPoly_parseval hf'_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [norm_mul, mul_pow]
    congr 1
    have hnorm : ‖(2 : ℂ) * Real.pi * Complex.I * (j : ℂ)‖ =
        |2 * Real.pi * (j : ℝ)| := by
      have hsplit : (2 : ℂ) * Real.pi * Complex.I * (j : ℂ) =
          ((2 * Real.pi * (j : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hsplit, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, sq_abs]
  have hderiv_bound :
      ∫ x in (0 : ℝ)..1, f' x ^ 2 ≤ ((n - 1 : ℝ) * Real.pi) ^ 2 * ∫ x in (0 : ℝ)..1, f x ^ 2 := by
    rw [hpars_f', hpars_f, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hj_mem := Finset.mem_Icc.mp (Finset.mem_erase.mp hj).2
    have h2j_le : (2 * j.natAbs : ℕ) ≤ n - 1 := by omega
    have h2j_r : |2 * Real.pi * (j : ℝ)| ≤ (n - 1 : ℝ) * Real.pi := by
      have habs : |2 * Real.pi * (j : ℝ)| = ((2 * j.natAbs : ℕ) : ℝ) * Real.pi := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos,
          ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        push_cast; ring
      rw [habs]
      refine mul_le_mul_of_nonneg_right ?_ Real.pi_pos.le
      have : ((2 * j.natAbs : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast h2j_le
      rwa [Nat.cast_sub hn, Nat.cast_one] at this
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hrhs_nonneg : 0 ≤ ((n : ℝ) - 1) * Real.pi := by
      have : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    calc
      (2 * Real.pi * (j : ℝ)) ^ 2 = |2 * Real.pi * (j : ℝ)| ^ 2 := (sq_abs _).symm
      _ ≤ ((n - 1 : ℝ) * Real.pi) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (2 * Real.pi * (j : ℝ))]) h2j_r
  let γ : ℝ := Real.sqrt (∫ x in (0 : ℝ)..1, f x ^ 2)
  have hγ_nonneg : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ_sq : γ ^ 2 = ∫ x in (0 : ℝ)..1, f x ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have hsqrt_f' :
      Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2) ≤ ((n : ℝ) - 1) * Real.pi * γ := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hprod_nonneg : 0 ≤ ((n : ℝ) - 1) * Real.pi * γ := by
      have : 0 ≤ (n : ℝ) - 1 := by linarith
      positivity
    refine Real.sqrt_le_iff.mpr ⟨hprod_nonneg, ?_⟩
    rw [mul_pow, hγ_sq]
    exact hderiv_bound
  have hcancel : Real.sqrt (1 / (n : ℝ)) * Real.sqrt (n : ℝ) = 1 := by
    rw [← Real.sqrt_mul (by positivity), one_div_mul_cancel (Nat.cast_ne_zero.mpr hn.ne'),
      Real.sqrt_one]
  have hmid_bound :
      2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) *
          ∑ k ∈ Finset.range n, Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2) ≤
        2 * (-X) * (n : ℝ) * γ := by
    have hcoeff_nonneg : 0 ≤ 2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) := by
      positivity
    calc
      2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) *
          ∑ k ∈ Finset.range n, Real.sqrt (∫ x in a_pt k..a_pt (k + 1), f' x ^ 2)
        ≤ 2 * M * Real.sqrt (1 / n) * (1 / ((n : ℝ) * Real.pi)) *
            (Real.sqrt n * Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs hcoeff_nonneg
      _ = 2 * M * (Real.sqrt (1 / n) * Real.sqrt n) * (1 / ((n : ℝ) * Real.pi)) *
            Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2) := by ring
      _ = 2 * M * (1 / ((n : ℝ) * Real.pi)) * Real.sqrt (∫ x in (0 : ℝ)..1, f' x ^ 2) := by
          rw [hcancel, mul_one]
      _ ≤ 2 * M * (1 / ((n : ℝ) * Real.pi)) * (((n : ℝ) - 1) * Real.pi * γ) := by
          refine mul_le_mul_of_nonneg_left hsqrt_f' (by positivity)
      _ = 2 * (-X) * ((n : ℝ) - 1) * γ := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          dsimp [M]
          field_simp [hn0, Real.pi_ne_zero]
      _ ≤ 2 * (-X) * (n : ℝ) * γ := by
          have h1 : 0 ≤ 2 * (-X) := by linarith
          nlinarith
  have hlast_bound :
      (1 / ((n : ℝ) * Real.pi)) ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2 ≤
        (1 - 1 / (n : ℝ)) * γ ^ 2 := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h1 : (1 / ((n : ℝ) * Real.pi)) ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2 ≤
        (1 / ((n : ℝ) * Real.pi)) ^ 2 * (((n - 1 : ℝ) * Real.pi) ^ 2 * γ ^ 2) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [hγ_sq]
      exact hderiv_bound
    have h2 : (1 / ((n : ℝ) * Real.pi)) ^ 2 * (((n - 1 : ℝ) * Real.pi) ^ 2 * γ ^ 2) =
        (1 - 1 / (n : ℝ)) ^ 2 * γ ^ 2 := by
      field_simp [hn0, Real.pi_ne_zero]
    have h3 : (1 - 1 / (n : ℝ)) ^ 2 ≤ 1 - 1 / (n : ℝ) := by
      have h01 : 0 ≤ 1 - 1 / (n : ℝ) := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr hn)]
        exact this
      have h11 : 1 - 1 / (n : ℝ) ≤ 1 := by
        have : (0 : ℝ) ≤ 1 / n := by positivity
        linarith
      nlinarith
    calc
      (1 / ((n : ℝ) * Real.pi)) ^ 2 * ∫ x in (0 : ℝ)..1, f' x ^ 2
        ≤ (1 - 1 / (n : ℝ)) ^ 2 * γ ^ 2 := h1.trans_eq h2
      _ ≤ (1 - 1 / (n : ℝ)) * γ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  have hquad : γ ^ 2 / n ≤ (n : ℝ) ^ 2 * (-X) ^ 2 + 2 * (-X) * (n : ℝ) * γ := by
    have hM2 : M ^ 2 = (n : ℝ) ^ 2 * (-X) ^ 2 := by dsimp [M]; ring
    have hsplit : γ ^ 2 - (1 - 1 / (n : ℝ)) * γ ^ 2 = γ ^ 2 / n := by ring
    linarith [hsum_ineq, hmid_bound, hlast_bound, hγ_sq, hsplit]
  have hsq_cmp : ((n : ℝ) + 1 / 3) ^ 2 * γ ^ 2 ≤ ((n : ℝ) ^ 2 * (-X) + (n : ℝ) * γ) ^ 2 := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hmul : (n : ℝ) * γ ^ 2 ≤
        (n : ℝ) ^ 4 * (-X) ^ 2 + 2 * (n : ℝ) ^ 3 * (-X) * γ := by
      have h' := mul_le_mul_of_nonneg_left hquad (show (0 : ℝ) ≤ (n : ℝ) ^ 2 by positivity)
      have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hL : (n : ℝ) ^ 2 * (γ ^ 2 / n) = (n : ℝ) * γ ^ 2 := by field_simp [hn0]
      linarith
    have hpoly : ((n : ℝ) + 1 / 3) ^ 2 ≤ (n : ℝ) ^ 2 + n := by
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have hpolyγ : ((n : ℝ) + 1 / 3) ^ 2 * γ ^ 2 ≤ ((n : ℝ) ^ 2 + n) * γ ^ 2 :=
      mul_le_mul_of_nonneg_right hpoly (sq_nonneg _)
    linarith [show ((n : ℝ) ^ 2 * (-X) + (n : ℝ) * γ) ^ 2 =
      (n : ℝ) ^ 4 * (-X) ^ 2 + 2 * (n : ℝ) ^ 3 * (-X) * γ + (n : ℝ) ^ 2 * γ ^ 2 by ring]
  have hlin_cmp : ((n : ℝ) + 1 / 3) * γ ≤ (n : ℝ) ^ 2 * (-X) + (n : ℝ) * γ := by
    have hX_neg : 0 ≤ -X := neg_nonneg.mpr hX_nonpos
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow]
    exact hsq_cmp
  refine ⟨k_min, ?_⟩
  change X ≤ -γ / (3 * (n : ℝ) ^ 2)
  have hX_lb : γ ≤ 3 * (n : ℝ) ^ 2 * (-X) := by linarith
  have hden : 0 < 3 * (n : ℝ) ^ 2 := by positivity
  have hdiv : γ / (3 * (n : ℝ) ^ 2) ≤ -X := (div_le_iff₀ hden).mpr (by linarith)
  rw [neg_div]
  linarith

/-- **Infimum form of the equispaced midpoint bound**: under the hypotheses of
`trigPoly_midpoint_min_le`, `sInf (Set.range fun k : Fin n ↦ f (((k : ℝ) + 1 / 2) / n))`
is at most `-√(∫ x in 0..1, f x ^ 2) / (3 n ^ 2)`. -/
theorem trigPoly_midpoint_sInf_le {n : ℕ} (hn : 0 < n) (a : ℤ → ℂ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ (Finset.Icc (-(((n - 1) / 2 : ℕ) : ℤ)) (((n - 1) / 2 : ℕ) : ℤ)).erase 0,
        a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    sInf (Set.range fun k : Fin n ↦ f (((k : ℝ) + 1 / 2) / n)) ≤
      -Real.sqrt (∫ x in (0 : ℝ)..1, f x ^ 2) / (3 * (n : ℝ) ^ 2) := by
  obtain ⟨k, hk⟩ := trigPoly_midpoint_min_le hn a f hf
  have hbdd : BddBelow (Set.range fun k : Fin n ↦ f (((k : ℝ) + 1 / 2) / n)) :=
    (Set.finite_range _).bddBelow
  exact (csInf_le hbdd ⟨k, rfl⟩).trans hk

/-! ### Even-`n` tightness witness -/

/-- **Tightness of the frequency cutoff for even `n`**: when `0 < n` is even,
`f x = 2 * cos (π n x)` is a real trigonometric polynomial with frequencies `± (n / 2)` that
vanishes at every midpoint `(k + 1 / 2) / n` (`k : Fin n`) and satisfies
`∫ x in 0..1, f x ^ 2 = 2`. -/
theorem trigPoly_midpoint_even_tightness {n : ℕ} (hn : 0 < n) (heven : Even n) :
    let f : ℝ → ℝ := fun x ↦ 2 * Real.cos (Real.pi * n * x)
    (∀ x : ℝ, (f x : ℂ) =
      1 * Complex.exp (2 * Real.pi * Complex.I * (((n / 2 : ℕ) : ℤ) : ℂ) * x) +
        1 * Complex.exp (2 * Real.pi * Complex.I * (-((n / 2 : ℕ) : ℤ) : ℂ) * x)) ∧
    (∀ k : Fin n, f (((k : ℝ) + 1 / 2) / n) = 0) ∧
    ∫ x in (0 : ℝ)..1, f x ^ 2 = 2 := by
  intro f
  obtain ⟨m, hm⟩ := heven
  have hm_div : n / 2 = m := by omega
  have hm_div_z : (n : ℤ) / 2 = (m : ℤ) := by omega
  have hm_pos : 0 < m := by omega
  have hn_cast : (n : ℂ) = 2 * (m : ℂ) := by
    have : n = 2 * m := by omega
    exact_mod_cast this
  have hfourier : ∀ x : ℝ, (f x : ℂ) =
      1 * Complex.exp (2 * Real.pi * Complex.I * (((n / 2 : ℕ) : ℤ) : ℂ) * x) +
        1 * Complex.exp (2 * Real.pi * Complex.I * (-((n / 2 : ℕ) : ℤ) : ℂ) * x) := by
    intro x
    dsimp [f]
    rw [hm_div_z]
    push_cast
    rw [Complex.cos]
    have h1 : 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
        (Real.pi * (n : ℂ) * (x : ℂ)) * Complex.I := by
      rw [hn_cast]; ring
    have h2 : 2 * Real.pi * Complex.I * (-(m : ℂ)) * (x : ℂ) =
        -((Real.pi * (n : ℂ) * (x : ℂ)) * Complex.I) := by
      rw [hn_cast]; ring
    rw [h1, h2]
    ring
  refine ⟨hfourier, ?_, ?_⟩
  · intro k
    dsimp [f]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have harg : Real.pi * n * (((k : ℝ) + 1 / 2) / n) = (k : ℝ) * Real.pi + Real.pi / 2 := by
      field_simp [hn0]
    rw [harg, Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]
  · let s : Finset ℤ := {(m : ℤ), -(m : ℤ)}
    have hm_ne : (m : ℤ) ≠ -(m : ℤ) := by omega
    have hsum_rep : ∀ x : ℝ, (f x : ℂ) =
        ∑ j ∈ s, (1 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)) := by
      intro x
      rw [hfourier x, hm_div, Finset.sum_pair hm_ne, Int.cast_neg]
    rw [trigPoly_parseval hsum_rep, Finset.sum_pair hm_ne]
    norm_num

/-! ### Unlabelled Lemma: Unconstrained minimum bound on `[0, 1]` -/

/-- **Unconstrained minimum bound for trigonometric polynomials**: a real-valued trigonometric
polynomial `f` of degree at most `n - 1` with zero constant term satisfies
`f x ≤ -√(∫ t in 0..1, f t ^ 2) / (3 √n)` for some `x ∈ [0, 1]`. -/
theorem trigPoly_min_le_neg_div_three_sqrt {n : ℕ} (hn : 0 < n) (a : ℤ → ℂ) (f : ℝ → ℝ)
    (hf : ∀ x : ℝ, (f x : ℂ) =
      ∑ j ∈ (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0,
        a j * Complex.exp (2 * Real.pi * Complex.I * j * x)) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      f x ≤ -Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) / (3 * Real.sqrt n) := by
  let s : Finset ℤ := (Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1)).erase 0
  change ∀ x : ℝ, (f x : ℂ) = ∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x) at hf
  have h0_notin : (0 : ℤ) ∉ s := Finset.notMem_erase 0 _
  have hf_cont : Continuous f := trigPoly_continuous hf
  have hf_per : Function.Periodic f 1 := trigPoly_periodic hf
  let g : UnitAddCircle → ℝ := hf_per.lift
  have hg_cont : Continuous g := hf_cont.quotient_lift _
  have hg_coe : ∀ x : ℝ, g (x : UnitAddCircle) = f x := fun x ↦ hf_per.lift_coe x
  have hmean_f : ∫ x in (0 : ℝ)..1, f x = 0 := trigPoly_integral_eq_zero h0_notin hf
  have hmean_g : ∫ u : UnitAddCircle, g u = 0 := by
    rw [← AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ) g, zero_add]
    simp_rw [hg_coe]
    rwa [← intervalIntegral.integral_of_le zero_le_one]
  obtain ⟨u₀, hu₀⟩ := AddCircle.min_continuous_periodic_le_neg_half_l1 hg_cont hmean_g
  let p₀ := AddCircle.equivIco (1 : ℝ) 0 u₀
  have hp₀_mem : p₀.1 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨p₀.2.1, p₀.2.2.le.trans (by norm_num)⟩
  have hp₀_coe : (p₀.1 : UnitAddCircle) = u₀ := by
    simp [p₀]
  refine ⟨p₀.1, hp₀_mem, ?_⟩
  have hf_p₀ : f p₀.1 ≤ -(∫ x in (0 : ℝ)..1, |f x|) / 2 := by
    have hl1_eq : (∫ u : UnitAddCircle, |g u|) = ∫ x in (0 : ℝ)..1, |f x| := by
      rw [← AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ) (fun u ↦ |g u|), zero_add]
      simp_rw [hg_coe]
      rw [intervalIntegral.integral_of_le zero_le_one]
    rw [← hp₀_coe, hg_coe, hl1_eq] at hu₀
    exact hu₀
  let S : ℝ := ∑ j ∈ s, ‖a j‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun j _ ↦ norm_nonneg _
  have hlinf : ∀ x : ℝ, |f x| ≤ S := fun x ↦ by
    calc
      |f x| = ‖(f x : ℂ)‖ := (Complex.norm_real (f x)).symm
      _ = ‖∑ j ∈ s, a j * Complex.exp (2 * Real.pi * Complex.I * j * x)‖ := by rw [hf x]
      _ ≤ ∑ j ∈ s, ‖a j * Complex.exp (2 * Real.pi * Complex.I * j * x)‖ := norm_sum_le _ _
      _ = S := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hre : (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)).re = 0 := by
            simp [Complex.mul_re]
          rw [norm_mul, Complex.norm_exp, hre, Real.exp_zero, mul_one]
  have hl2_le_l1 : ∫ t in (0 : ℝ)..1, f t ^ 2 ≤ S * ∫ t in (0 : ℝ)..1, |f t| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hf_cont.pow 2).intervalIntegrable 0 1)
      ((continuous_const.mul hf_cont.abs).intervalIntegrable 0 1) ?_
    intro t _
    calc
      f t ^ 2 = |f t| * |f t| := by rw [← sq_abs, sq]
      _ ≤ S * |f t| := mul_le_mul_of_nonneg_right (hlinf t) (abs_nonneg _)
  have hcard : s.card ≤ 2 * n := by
    have hsub : s ⊆ Finset.Icc (-((n : ℤ) - 1)) ((n : ℤ) - 1) := Finset.erase_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Int.card_Icc] at hle
    omega
  have hS_cs : S ≤ Real.sqrt (2 * n) * Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2) := by
    have hsq : S ^ 2 ≤ (2 * (n : ℝ)) * ∫ t in (0 : ℝ)..1, f t ^ 2 := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun j ↦ ‖a j‖)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs0
      rw [trigPoly_parseval hf]
      have hcard_r : (s.card : ℝ) ≤ 2 * n := by exact_mod_cast hcard
      exact hcs0.trans
        (mul_le_mul_of_nonneg_right hcard_r (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)]
    exact hsq
  let γ : ℝ := Real.sqrt (∫ t in (0 : ℝ)..1, f t ^ 2)
  let L₁ : ℝ := ∫ t in (0 : ℝ)..1, |f t|
  have hγ_nonneg : 0 ≤ γ := Real.sqrt_nonneg _
  have hL₁_nonneg : 0 ≤ L₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hγ_sq : γ ^ 2 = ∫ t in (0 : ℝ)..1, f t ^ 2 :=
    Real.sq_sqrt (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)
  have h2_sqrt2 : 2 * Real.sqrt 2 ≤ 3 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hmain : 2 * γ ≤ 3 * Real.sqrt n * L₁ := by
    rcases eq_or_lt_of_le hγ_nonneg with hγ0 | hγ_pos
    · rw [← hγ0, mul_zero]
      positivity
    · have hmul : γ ^ 2 ≤ Real.sqrt (2 * n) * γ * L₁ := by
        calc
          γ ^ 2 = ∫ t in (0 : ℝ)..1, f t ^ 2 := hγ_sq
          _ ≤ S * L₁ := hl2_le_l1
          _ ≤ (Real.sqrt (2 * n) * γ) * L₁ := mul_le_mul_of_nonneg_right hS_cs hL₁_nonneg
          _ = Real.sqrt (2 * n) * γ * L₁ := by ring
      have hγ_le : γ ≤ Real.sqrt (2 * n) * L₁ := by
        have h' : γ * γ ≤ γ * (Real.sqrt (2 * n) * L₁) := by linarith
        exact le_of_mul_le_mul_left h' hγ_pos
      have hsqrt_split : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
        Real.sqrt_mul (by norm_num) n
      calc
        2 * γ ≤ 2 * (Real.sqrt (2 * n) * L₁) := by linarith
        _ = (2 * Real.sqrt 2) * (Real.sqrt n * L₁) := by rw [hsqrt_split]; ring
        _ ≤ 3 * (Real.sqrt n * L₁) := mul_le_mul_of_nonneg_right h2_sqrt2 (by positivity)
        _ = 3 * Real.sqrt n * L₁ := by ring
  have hden : 0 < 3 * Real.sqrt n := by
    have : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
    positivity
  have hbound : γ / (3 * Real.sqrt n) ≤ L₁ / 2 := by
    rw [div_le_div_iff₀ hden two_pos]
    linarith
  have hf_p₀' : f p₀.1 ≤ -(L₁ / 2) := by
    have : -(L₁) / 2 = -(L₁ / 2) := by ring
    simpa only [L₁, this] using hf_p₀
  change f p₀.1 ≤ -γ / (3 * Real.sqrt n)
  have hneg : -γ / (3 * Real.sqrt n) = -(γ / (3 * Real.sqrt n)) := by ring
  rw [hneg]
  linarith

end Papers.arxiv_2305_01532

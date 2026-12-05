module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2310_01547.InfoProjection

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Asymptotic Fixed-Sample CI Lower Bounds (arXiv:2310.01547, §4.1, §6.2, App. C.1, App. E.1)

Formalizes the method-agnostic non-asymptotic lower bounds on confidence interval width and
multivariate confidence set diameter from Shekhar and Ramdas (2023):
- The lower-bound KL threshold `lowerBoundRate n α = log ((1 - α)^(1 - α) * α^(2α - 1)) / n`
  and its comparison against `InformationTheory.binaryKLDiv (1 - α) α / n` (`newMain.tex:324`,
  `1040–1050`).
- Univariate non-asymptotic lower bound (`prop:lower-bound-1`, `newMain.tex:323–329`, proof in
  App. C.1 `newMain.tex:1013–1084`), stated both at the sharp rate `binaryKLDiv (1 - α) α / n`
  for all `α ∈ (0, 1 / 2)` and at `lowerBoundRate n α` whenever `0 < lowerBoundRate n α`.
- Multivariate information projection (`klInfMulti`, `klInfMultiInv`, `eq:klinf-multi`,
  `eq:klinf-multi-inv`) on `EuclideanSpace ℝ (Fin d)` and the multivariate lower bound
  (`prop:multivariate-lower-bound-1`, `newMain.tex:525–549`, App. E.1 `newMain.tex:1593–1620`).

## Source correspondence

* `prop:lower-bound-1` (`newMain.tex:323–329`, `1013–1084`): `lowerBoundRate`,
  `lowerBoundRate_pos_of_mem_Ioc`, `binaryKLDiv_one_sub_le_of_Icc_Ioc`,
  `log_lowerBound_le_binaryKLDiv`, `prop_lower_bound_1_binaryKL`, `prop_lower_bound_1`.
* `eq:klinf-multi`, `eq:klinf-multi-inv` (`newMain.tex:537–539`): `klInfMulti`, `klInfMultiInv`.
* `prop:multivariate-lower-bound-1` (`newMain.tex:541–548`, `1593–1620`):
  `prop_multivariate_lower_bound_1_binaryKL`, `prop_multivariate_lower_bound_1`,
  `prop_multivariate_lower_bound_1_of_forall_norm_le`.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory ProbabilityTheory Filter Set

namespace Papers.arxiv_2310_01547

/-! ### 1. Binary KL and `a(n, α)` lower-bound threshold (`newMain.tex:324`, `1040–1050`) -/

section BinaryKLRate

/-- Lower-bound KL rate `a(n, α) = log ((1 - α)^(1 - α) * α^(2α - 1)) / n`
(`prop:lower-bound-1`). -/
noncomputable def lowerBoundRate (n : ℕ) (α : ℝ) : ℝ :=
  Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) / n

lemma lowerBoundRate_def (n : ℕ) (α : ℝ) :
    lowerBoundRate n α = Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) / n := by rfl

lemma lowerBoundRate_pos_iff {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < lowerBoundRate n α ↔ 1 < (1 - α) ^ (1 - α) * α ^ (2 * α - 1) := by
  have hpos : 0 < (1 - α) ^ (1 - α) * α ^ (2 * α - 1) :=
    mul_pos (Real.rpow_pos_of_pos (sub_pos.mpr hα1) _) (Real.rpow_pos_of_pos hα0 _)
  rw [lowerBoundRate_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn),
    Real.log_pos_iff hpos.le]

/-- Sufficient positivity range: `0 < lowerBoundRate n α` whenever `n ≥ 1` and `α ∈ (0, 1 / 3]`.
-/
lemma lowerBoundRate_pos_of_mem_Ioc {n : ℕ} (hn : 0 < n) {α : ℝ}
    (hα : α ∈ Set.Ioc (0 : ℝ) (1 / 3)) : 0 < lowerBoundRate n α := by
  let f : ℝ → ℝ := fun t ↦ (1 - t) * Real.log (1 - t) + (2 * t - 1) * Real.log t
  have hderiv : ∀ t ∈ Set.Ioc (0 : ℝ) (1 / 3),
      HasDerivAt f (2 * Real.log t - Real.log (1 - t) + (1 - t⁻¹)) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 - x) * Real.log (1 - x))
        ((-1) * Real.log (1 - t) + (1 - t) * ((-1) / (1 - t))) t := by
      have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
        have h := (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        rwa [zero_sub] at h
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) ((1 - t)⁻¹ * (-1)) t :=
        (Real.hasDerivAt_log ht1).comp t hsub
      convert hsub.fun_mul hlog using 1
      ring
    have hd2 : HasDerivAt (fun x : ℝ ↦ (2 * x - 1) * Real.log x)
        (2 * Real.log t + (2 * t - 1) * t⁻¹) t := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 t := by
        have h := ((hasDerivAt_id t).const_mul 2).fun_sub (hasDerivAt_const t (1 : ℝ))
        rwa [mul_one, sub_zero] at h
      exact hlin.fun_mul (Real.hasDerivAt_log ht0)
    convert hd1.fun_add hd2 using 1
    field_simp [ht0, ht1]
    ring
  have hanti : AntitoneOn f (Set.Ioc (0 : ℝ) (1 / 3)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ 2 * Real.log t - Real.log (1 - t) + (1 - t⁻¹))
      (convex_Ioc 0 (1 / 3))
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      exact (hderiv t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have ht' := interior_subset ht
      have ht0 : 0 < t := ht'.1
      have ht13 : t ≤ 1 / 3 := ht'.2
      have h1t : 0 < 1 - t := by linarith
      have hinv : 1 - t⁻¹ ≤ 0 := by
        have h1 : 1 ≤ t⁻¹ := (one_le_inv₀ ht0).mpr (by linarith)
        linarith
      have hsq : t ^ 2 / (1 - t) ≤ 1 := by
        rw [div_le_one h1t]
        nlinarith [sq_nonneg t]
      have hlog : 2 * Real.log t - Real.log (1 - t) ≤ 0 := by
        have heq : 2 * Real.log t - Real.log (1 - t) = Real.log (t ^ 2 / (1 - t)) := by
          rw [Real.log_div (pow_ne_zero 2 ht0.ne') h1t.ne', Real.log_pow]
          norm_num
        rw [heq]
        exact Real.log_nonpos (div_nonneg (sq_nonneg t) h1t.le) hsq
      linarith
  have hf13 : 0 < f (1 / 3) := by
    have hlog43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
    have hf_eq : f (1 / 3) = (1 / 3) * Real.log (4 / 3) := by
      simp only [f]
      norm_num
      have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
      rw [Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), h4, Real.log_pow, Real.log_one]
      push_cast
      ring
    rw [hf_eq]
    positivity
  have hfα : 0 < f α := hf13.trans_le (hanti hα ⟨by norm_num, le_rfl⟩ hα.2)
  have h1α : 0 < 1 - α := by linarith [hα.2]
  have hlog_eq : Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) = f α := by
    rw [Real.log_mul (Real.rpow_pos_of_pos h1α _).ne' (Real.rpow_pos_of_pos hα.1 _).ne',
      Real.log_rpow h1α, Real.log_rpow hα.1]
  rw [lowerBoundRate_def, hlog_eq]
  exact div_pos hfα (Nat.cast_pos.mpr hn)

lemma binaryKLDiv_one_sub_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    0 < InformationTheory.binaryKLDiv (1 - α) α := by
  have hp : 1 - α ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hq : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, by linarith⟩
  exact (InformationTheory.binaryKLDiv_pos_iff hp hq).mpr (by linarith)

private lemma mul_log_div_eq_sub {x y : ℝ} (hy : y ≠ 0) :
    x * Real.log (x / y) = x * Real.log x - x * Real.log y := by
  by_cases hx : x = 0
  · simp [hx]
  · rw [Real.log_div hx hy]
    ring

private lemma binaryKLDiv_three_point_left {p r q : ℝ} (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    InformationTheory.binaryKLDiv p q =
      InformationTheory.binaryKLDiv r q + InformationTheory.binaryKLDiv p r +
        (p - r) * Real.log ((r * (1 - q)) / (q * (1 - r))) := by
  have hr1' : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
  have hq1' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  simp only [InformationTheory.binaryKLDiv_def]
  rw [mul_log_div_eq_sub hq0, mul_log_div_eq_sub hq1',
    mul_log_div_eq_sub hq0, mul_log_div_eq_sub hq1',
    mul_log_div_eq_sub hr0, mul_log_div_eq_sub hr1',
    Real.log_div (mul_ne_zero hr0 hq1') (mul_ne_zero hq0 hr1'),
    Real.log_mul hr0 hq1', Real.log_mul hq0 hr1']
  ring

private lemma binaryKLDiv_three_point_right {r q α : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1)
    (hα0 : α ≠ 0) (hα1 : α ≠ 1) :
    InformationTheory.binaryKLDiv r q =
      InformationTheory.binaryKLDiv r α + InformationTheory.binaryKLDiv α q +
        (r - α) * Real.log ((α * (1 - q)) / (q * (1 - α))) := by
  have hq1' : 1 - q ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
  have hα1' : 1 - α ≠ 0 := sub_ne_zero.mpr (Ne.symm hα1)
  simp only [InformationTheory.binaryKLDiv_def]
  rw [mul_log_div_eq_sub hq0, mul_log_div_eq_sub hq1',
    mul_log_div_eq_sub hα0, mul_log_div_eq_sub hα1',
    mul_log_div_eq_sub hq0, mul_log_div_eq_sub hq1',
    Real.log_div (mul_ne_zero hα0 hq1') (mul_ne_zero hq0 hα1'),
    Real.log_mul hα0 hq1', Real.log_mul hq0 hα1']
  ring

/-- Sharp monotonicity of `binaryKLDiv p q` in the one-sided error regime: for `α ∈ (0, 1 / 2)`,
`p ∈ [1 - α, 1]`, and `q ∈ (0, α]`, `binaryKLDiv (1 - α) α ≤ binaryKLDiv p q`. -/
theorem binaryKLDiv_one_sub_le_of_Icc_Ioc {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hp : p ∈ Set.Icc (1 - α) 1) (hq : q ∈ Set.Ioc 0 α) :
    InformationTheory.binaryKLDiv (1 - α) α ≤ InformationTheory.binaryKLDiv p q := by
  have hr0 : (1 - α) ≠ 0 := by linarith
  have hr1 : (1 - α) ≠ 1 := by linarith
  have hq0 : q ≠ 0 := hq.1.ne'
  have hq1 : q ≠ 1 := by linarith [hq.2]
  have hα1_ne : α ≠ 1 := by linarith
  have hqIoo : q ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hrIoo : (1 - α) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hαIcc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, by linarith⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hp.1], hp.2⟩
  have hstep1 : InformationTheory.binaryKLDiv (1 - α) α ≤
      InformationTheory.binaryKLDiv (1 - α) q := by
    rw [binaryKLDiv_three_point_right (r := 1 - α) hq0 hq1 hα0.ne' hα1_ne]
    have hkl : 0 ≤ InformationTheory.binaryKLDiv α q :=
      InformationTheory.binaryKLDiv_nonneg hαIcc hqIoo
    have hdiff : 0 ≤ (1 - α) - α := by linarith
    have hden : 0 < q * (1 - α) := mul_pos hq.1 (by linarith)
    have hnum : q * (1 - α) ≤ α * (1 - q) := by nlinarith [hq.2]
    have hlog : 0 ≤ Real.log ((α * (1 - q)) / (q * (1 - α))) :=
      Real.log_nonneg ((one_le_div hden).mpr hnum)
    linarith [mul_nonneg hdiff hlog]
  have hstep2 : InformationTheory.binaryKLDiv (1 - α) q ≤
      InformationTheory.binaryKLDiv p q := by
    rw [binaryKLDiv_three_point_left (p := p) hr0 hr1 hq0 hq1]
    have hkl : 0 ≤ InformationTheory.binaryKLDiv p (1 - α) :=
      InformationTheory.binaryKLDiv_nonneg hpIcc hrIoo
    have hdiff : 0 ≤ p - (1 - α) := by linarith [hp.1]
    have hden : 0 < q * (1 - (1 - α)) := mul_pos hq.1 (by linarith)
    have hnum : q * (1 - (1 - α)) ≤ (1 - α) * (1 - q) := by
      have h1 : q * α ≤ (1 - α) * (1 - q) := by nlinarith [hα1, hq.1, hq.2]
      linarith
    have hlog : 0 ≤ Real.log (((1 - α) * (1 - q)) / (q * (1 - (1 - α)))) :=
      Real.log_nonneg ((one_le_div hden).mpr hnum)
    linarith [mul_nonneg hdiff hlog]
  exact hstep1.trans hstep2

/-- Comparison between the paper's rate numerator `log ((1 - α)^(1 - α) * α^(2α - 1))` and
`binaryKLDiv (1 - α) α` for `α ∈ (0, 1)`. -/
theorem log_lowerBound_le_binaryKLDiv_one_sub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) ≤
      InformationTheory.binaryKLDiv (1 - α) α := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hpow1 : (1 - α) ^ (1 - α) ≠ 0 := (Real.rpow_pos_of_pos h1α _).ne'
  have hpow2 : α ^ (2 * α - 1) ≠ 0 := (Real.rpow_pos_of_pos hα0 _).ne'
  have hlog_lhs : Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) =
      (1 - α) * Real.log (1 - α) + (2 * α - 1) * Real.log α := by
    rw [Real.log_mul hpow1 hpow2, Real.log_rpow h1α, Real.log_rpow hα0]
  have hkl_rhs : InformationTheory.binaryKLDiv (1 - α) α =
      (1 - α) * Real.log (1 - α) + (2 * α - 1) * Real.log α - α * Real.log (1 - α) := by
    rw [InformationTheory.binaryKLDiv_def, mul_log_div_eq_sub hα0.ne',
      mul_log_div_eq_sub h1α.ne', sub_sub_cancel]
    ring
  have hlog_nonpos : Real.log (1 - α) ≤ 0 := Real.log_nonpos h1α.le (by linarith)
  have hpos : 0 ≤ -α * Real.log (1 - α) := by nlinarith
  linarith

/-- Binary KL lower bound matching `newMain.tex:1040–1050`: for `α ∈ (0, 1 / 2)`,
`p ∈ [1 - α, 1]`, and `q ∈ (0, α]`, `log ((1 - α)^(1 - α) * α^(2α - 1)) ≤ binaryKLDiv p q`. -/
theorem log_lowerBound_le_binaryKLDiv {α p q : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hp : p ∈ Set.Icc (1 - α) 1) (hq : q ∈ Set.Ioc 0 α) :
    Real.log ((1 - α) ^ (1 - α) * α ^ (2 * α - 1)) ≤
      InformationTheory.binaryKLDiv p q :=
  (log_lowerBound_le_binaryKLDiv_one_sub hα0 (by linarith)).trans
    (binaryKLDiv_one_sub_le_of_Icc_Ioc hα0 hα1 hp hq)

lemma lowerBoundRate_le_binaryKLDiv_div (n : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    lowerBoundRate n α ≤ InformationTheory.binaryKLDiv (1 - α) α / n := by
  rw [lowerBoundRate_def]
  exact div_le_div_of_nonneg_right (log_lowerBound_le_binaryKLDiv_one_sub hα0 hα1)
    (Nat.cast_nonneg n)

end BinaryKLRate

/-! ### 2. Hypothesis-Testing Data-Processing Bridge on `Measure.pi` -/

section TestingBridge

private lemma ofReal_rate_le_klDiv_of_pi_event {𝓧 : Type*} [MeasurableSpace 𝓧]
    {P Q : Measure 𝓧} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {E : Set (Fin n → 𝓧)} (hE : MeasurableSet E)
    (hEP : 1 - α ≤ (Measure.pi fun _ : Fin n ↦ P).real E)
    (hEQ : (Measure.pi fun _ : Fin n ↦ Q).real E ≤ α) :
    ENNReal.ofReal r ≤ InformationTheory.klDiv P Q := by
  let Pn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ P
  let Qn : Measure (Fin n → 𝓧) := Measure.pi fun _ : Fin n ↦ Q
  have hpi : InformationTheory.klDiv Pn Qn = (n : ℝ≥0∞) * InformationTheory.klDiv P Q := by
    simpa [Pn, Qn] using InformationTheory.klDiv_pi_const (ι := Fin n) P Q
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  by_cases hQ0 : Qn.real E = 0
  · have hPne : (⟨Pn.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ : unitInterval) ≠ 0 := by
      intro heq
      have h0 : Pn.real E = 0 := congrArg Subtype.val heq
      linarith
    have hbin : InformationTheory.binaryKL
        ⟨Pn.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩
        ⟨Qn.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ = ⊤ := by
      have hq0' : (⟨Qn.real E, ⟨measureReal_nonneg, measureReal_le_one⟩⟩ : unitInterval) = 0 :=
        Subtype.ext hQ0
      rw [hq0', InformationTheory.binaryKL_zero_right,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hPne)]
    have hkl_pi : InformationTheory.klDiv Pn Qn = ⊤ := by
      have hle := InformationTheory.binaryKL_measureReal_le_klDiv Pn Qn hE
      rw [hbin] at hle
      exact top_le_iff.mp hle
    have hkl : InformationTheory.klDiv P Q = ⊤ := by
      rw [hpi, ENNReal.mul_eq_top] at hkl_pi
      rcases hkl_pi with ⟨_, htop⟩ | ⟨htop, _⟩
      · exact htop
      · exact absurd htop hntop
    rw [hkl]
    exact le_top
  · have hQpos : 0 < Qn.real E := lt_of_le_of_ne measureReal_nonneg (Ne.symm hQ0)
    have hQ1 : Qn.real E < 1 := lt_of_le_of_lt hEQ (by linarith)
    have hdp : ENNReal.ofReal (InformationTheory.binaryKLDiv (Pn.real E) (Qn.real E)) ≤
        InformationTheory.klDiv Pn Qn :=
      InformationTheory.ofReal_binaryKLDiv_measureReal_le_klDiv hE ⟨hQpos, hQ1⟩
    have hbin_le : InformationTheory.binaryKLDiv (1 - α) α ≤
        InformationTheory.binaryKLDiv (Pn.real E) (Qn.real E) :=
      binaryKLDiv_one_sub_le_of_Icc_Ioc hα0 hα1 ⟨hEP, measureReal_le_one⟩ ⟨hQpos, hEQ⟩
    have hprod : ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) ≤
        (n : ℝ≥0∞) * InformationTheory.klDiv P Q :=
      ((ENNReal.ofReal_le_ofReal hbin_le).trans hdp).trans_eq hpi
    have hdiv_le : ENNReal.ofReal r ≤
        ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n) :=
      ENNReal.ofReal_le_ofReal hr
    refine hdiv_le.trans ?_
    have hmul : (n : ℝ≥0∞) * ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n) =
        ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α) := by
      rw [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
      congr 1
      have hn_real : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      field_simp [hn_real]
    rw [← hmul] at hprod
    exact (ENNReal.mul_le_mul_iff_right hn0 hntop).mp hprod

end TestingBridge

/-! ### 3. Univariate Non-Asymptotic CI Lower Bound (`prop:lower-bound-1`, §4.1, App. C.1) -/

section UnivariateLowerBound

private lemma lower_bound_1_of_rate {𝒫₀ : Set (Measure ℝ)}
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀) (hPint : Integrable id P)
    {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr0 : 0 < r) (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n P α) :
    let x := ENNReal.ofReal r
    max (klInfPlusInv P 𝒫₀ x - ∫ y, y ∂P) ((∫ y, y ∂P) - klInfMinusInv P 𝒫₀ x) ≤ w n P α := by
  intro x
  have hxpos : 0 < x := ENNReal.ofReal_pos.mpr hr0
  let Pn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ P
  have hsep : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      w n P α < |∫ y, y ∂Q - ∫ y, y ∂P| → x ≤ InformationTheory.klDiv P Q := by
    intro Q hQ _ hQint hdist
    let E : Set (Fin n → ℝ) := {y | (∫ z, z ∂Q) ∉ C n α y}
    have hE : MeasurableSet E := (hC_meas (∫ z, z ∂Q)).compl
    have hEP : 1 - α ≤ Pn.real E := by
      have hae : ∀ᵐ y ∂Pn, y ∈ {y | (∫ z, z ∂P) ∈ C n α y} → y ∈ E := by
        filter_upwards [hC_width] with y ⟨hlo, hhi, hw⟩ hPmem hQmem
        have hle := abs_sub_le_ciWidth hlo hhi hQmem hPmem
        linarith
      have hmono : Pn {y | (∫ z, z ∂P) ∈ C n α y} ≤ Pn E := measure_mono_ae hae
      have hreal : Pn.real {y | (∫ z, z ∂P) ∈ C n α y} ≤ Pn.real E := by
        simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top Pn E) hmono
      exact (hC_cov P hP ‹_› hPint).trans hreal
    have hEQ : (Measure.pi fun _ : Fin n ↦ Q).real E ≤ α := by
      let Qn : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ Q
      have hmeasQ : MeasurableSet {y : Fin n → ℝ | (∫ z, z ∂Q) ∈ C n α y} := hC_meas _
      have hcompl := measureReal_add_measureReal_compl (μ := Qn) hmeasQ
      rw [probReal_univ] at hcompl
      have hcovQ := hC_cov Q hQ ‹_› hQint
      change Qn.real {y | (∫ z, z ∂Q) ∈ C n α y} + Qn.real E = 1 at hcompl
      linarith
    exact ofReal_rate_le_klDiv_of_pi_event hn hα0 hα1 hr hE hEP hEQ
  have hplus : klInfPlusInv P 𝒫₀ x - ∫ y, y ∂P ≤ w n P α := by
    suffices h : klInfPlusInv P 𝒫₀ x ≤ (∫ y, y ∂P) + w n P α by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hm : x ≤ klInfPlus P ((∫ y, y ∂P) + w n P α + ε) 𝒫₀ := by
      rw [klInfPlus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
      refine hsep Q hQ hQp hQint ?_
      have hpos_diff : w n P α < (∫ y, y ∂Q) - ∫ y, y ∂P := by linarith
      exact lt_of_lt_of_le hpos_diff (le_abs_self _)
    exact klInfPlusInv_le_of_le_of_mem hP hPint hxpos hm
  have hminus : (∫ y, y ∂P) - klInfMinusInv P 𝒫₀ x ≤ w n P α := by
    suffices h : (∫ y, y ∂P) - w n P α ≤ klInfMinusInv P 𝒫₀ x by linarith
    refine sub_le_iff_le_add.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    suffices hle : (∫ y, y ∂P) - w n P α - ε ≤ klInfMinusInv P 𝒫₀ x by linarith
    have hm : x ≤ klInfMinus P ((∫ y, y ∂P) - w n P α - ε) 𝒫₀ := by
      rw [klInfMinus_def]
      refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQm ↦ ?_
      refine hsep Q hQ hQp hQint ?_
      have hpos_diff : w n P α < (∫ y, y ∂P) - ∫ y, y ∂Q := by linarith
      rw [← neg_sub (∫ y, y ∂Q) (∫ y, y ∂P)] at hpos_diff
      exact lt_of_lt_of_le hpos_diff (neg_le_abs _)
    exact le_klInfMinusInv_of_le_of_mem hP hPint hxpos hm
  exact max_le hplus hminus

/-- **Univariate non-asymptotic CI lower bound (sharp binary-KL rate)** (`prop:lower-bound-1`,
`newMain.tex:323–329`): valid for every `α ∈ (0, 1 / 2)` and `n ≥ 1`, without positivity
restrictions on `lowerBoundRate n α`. -/
theorem prop_lower_bound_1_binaryKL {𝒫₀ : Set (Measure ℝ)}
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀) (hPint : Integrable id P)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n P α) :
    let x := ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n)
    max (klInfPlusInv P 𝒫₀ x - ∫ y, y ∂P) ((∫ y, y ∂P) - klInfMinusInv P 𝒫₀ x) ≤ w n P α :=
  lower_bound_1_of_rate hP hPint hn hα0 hα1
    (div_pos (binaryKLDiv_one_sub_pos hα0 hα1) (Nat.cast_pos.mpr hn)) le_rfl
    hC_meas hC_cov hC_width

/-- **Univariate non-asymptotic CI lower bound (`prop:lower-bound-1`, `newMain.tex:323–329`)**:
for any valid level-`(1 - α)` CI method `C` over `𝒫₀` with a.s. bounded width at most `w n P α`,
`w n P α ≥ max (klInfPlusInv P 𝒫₀ (a n α) - μ_P) (μ_P - klInfMinusInv P 𝒫₀ (a n α))` whenever
`0 < lowerBoundRate n α` (ensuring `a n α` lies in the `x > 0` domain of `def:klinf`). -/
theorem prop_lower_bound_1 {𝒫₀ : Set (Measure ℝ)}
    {P : Measure ℝ} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀) (hPint : Integrable id P)
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (ha : 0 < lowerBoundRate n α)
    {C : (k : ℕ) → ℝ → (Fin k → ℝ) → Set ℝ} {w : ℕ → Measure ℝ → ℝ → ℝ}
    (hC_meas : ∀ m : ℝ, MeasurableSet {x : Fin n → ℝ | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      BddBelow (C n α x) ∧ BddAbove (C n α x) ∧ ciWidth (C n α x) ≤ w n P α) :
    let x := ENNReal.ofReal (lowerBoundRate n α)
    max (klInfPlusInv P 𝒫₀ x - ∫ y, y ∂P) ((∫ y, y ∂P) - klInfMinusInv P 𝒫₀ x) ≤ w n P α :=
  lower_bound_1_of_rate hP hPint hn hα0 hα1 ha
    (lowerBoundRate_le_binaryKLDiv_div n hα0 (by linarith)) hC_meas hC_cov hC_width

end UnivariateLowerBound

/-! ### 4. Multivariate Information Projection and Lower Bound (§6.2, App. E.1) -/

section MultivariateLowerBound

/-- Multivariate information projection
`KL_inf^(m)(P, r, 𝒫₀) = inf { D_KL(P, Q) : Q ∈ 𝒫₀, ‖μ_Q - μ_P‖₂ ≥ r }` (`eq:klinf-multi`). -/
noncomputable def klInfMulti {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) : ℝ≥0∞ :=
  ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q)
    (_ : r ≤ ‖(∫ x, x ∂Q) - ∫ x, x ∂P‖), InformationTheory.klDiv P Q

lemma klInfMulti_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) (r : ℝ)
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    klInfMulti P r 𝒫₀ =
      ⨅ Q ∈ 𝒫₀, ⨅ (_ : IsProbabilityMeasure Q) (_ : Integrable id Q)
        (_ : r ≤ ‖(∫ x, x ∂Q) - ∫ x, x ∂P‖), InformationTheory.klDiv P Q := by rfl

/-- Inverse multivariate information projection
`inf { r ≥ 0 : klInfMulti P r 𝒫₀ ≥ x }` (`eq:klinf-multi-inv`). -/
noncomputable def klInfMultiInv {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) (x : ℝ≥0∞) : ℝ :=
  sInf {r : ℝ | 0 ≤ r ∧ x ≤ klInfMulti P r 𝒫₀}

lemma klInfMultiInv_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) (x : ℝ≥0∞) :
    klInfMultiInv P 𝒫₀ x = sInf {r : ℝ | 0 ≤ r ∧ x ≤ klInfMulti P r 𝒫₀} := by rfl

lemma klInfMulti_le_klDiv {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))} (hQ : Q ∈ 𝒫₀) [IsProbabilityMeasure Q]
    (hQint : Integrable id Q) (hr : r ≤ ‖(∫ x, x ∂Q) - ∫ x, x ∂P‖) :
    klInfMulti P r 𝒫₀ ≤ InformationTheory.klDiv P Q := by
  rw [klInfMulti_def]
  exact iInf₂_le_of_le Q hQ (iInf_le_of_le ‹_› (iInf_le_of_le hQint (iInf_le_of_le hr le_rfl)))

lemma klInfMulti_mono {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) :
    Monotone (fun r ↦ klInfMulti P r 𝒫₀) := by
  intro r₁ r₂ hr
  dsimp only
  rw [klInfMulti_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf fun _ ↦ le_iInf fun hQint ↦ le_iInf fun hQr ↦ ?_
  exact klInfMulti_le_klDiv hQ hQint (hr.trans hQr)

lemma klInfMulti_eq_zero_of_mem {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] {r : ℝ} {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    (hP : P ∈ 𝒫₀) (hPint : Integrable id P) (hr : r ≤ 0) :
    klInfMulti P r 𝒫₀ = 0 := by
  have hr' : r ≤ ‖(∫ x, x ∂P) - ∫ x, x ∂P‖ := by simpa using hr
  exact le_antisymm ((klInfMulti_le_klDiv hP hPint hr').trans_eq (InformationTheory.klDiv_self P))
    zero_le

lemma klInfMultiInv_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) (x : ℝ≥0∞) :
    0 ≤ klInfMultiInv P 𝒫₀ x := by
  rw [klInfMultiInv_def]
  exact Real.sInf_nonneg fun _ hr ↦ hr.1

lemma klInfMultiInv_le_of_le {d : ℕ} {P : Measure (EuclideanSpace ℝ (Fin d))}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))} {r : ℝ} {x : ℝ≥0∞}
    (hr0 : 0 ≤ r) (hr : x ≤ klInfMulti P r 𝒫₀) :
    klInfMultiInv P 𝒫₀ x ≤ r := by
  rw [klInfMultiInv_def]
  exact csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hr0, hr⟩

lemma klInfMultiInv_mono {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))) {x₁ x₂ : ℝ≥0∞} (hx : x₁ ≤ x₂)
    (hne : {r : ℝ | 0 ≤ r ∧ x₂ ≤ klInfMulti P r 𝒫₀}.Nonempty) :
    klInfMultiInv P 𝒫₀ x₁ ≤ klInfMultiInv P 𝒫₀ x₂ :=
  csInf_le_csInf ⟨0, fun _ h ↦ h.1⟩ hne fun _ hr ↦ ⟨hr.1, hx.trans hr.2⟩

private lemma multivariate_lower_bound_1_of_rate {d : ℕ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀)
    (hPint : Integrable id P) {n : ℕ} (hn : 0 < n) {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    (hr : r ≤ InformationTheory.binaryKLDiv (1 - α) α / n)
    {C : (k : ℕ) → ℝ → (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {w : ℕ → Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ}
    (hC_meas : ∀ m : EuclideanSpace ℝ (Fin d),
      MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      Bornology.IsBounded (C n α x) ∧ Metric.diam (C n α x) ≤ w n P α) :
    klInfMultiInv P 𝒫₀ (ENNReal.ofReal r) ≤ w n P α := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P
  have hw_nonneg : 0 ≤ w n P α := by
    by_contra hlt
    push Not at hlt
    have hae_not : ∀ᵐ x ∂Pn, (∫ y, y ∂P) ∉ C n α x := by
      filter_upwards [hC_width] with x ⟨_, hw⟩ hmem
      linarith [Metric.diam_nonneg (s := C n α x)]
    have hzero : Pn {x | (∫ y, y ∂P) ∈ C n α x} = 0 := by simpa using ae_iff.mp hae_not
    have hcovP := hC_cov P hP ‹_› hPint
    change 1 - α ≤ Pn.real {x | (∫ y, y ∂P) ∈ C n α x} at hcovP
    rw [measureReal_def, hzero] at hcovP
    norm_num at hcovP
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  refine klInfMultiInv_le_of_le (by linarith) ?_
  rw [klInfMulti_def]
  refine le_iInf₂ fun Q hQ ↦ le_iInf fun hQp ↦ le_iInf fun hQint ↦ le_iInf fun hQr ↦ ?_
  let E : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | (∫ y, y ∂Q) ∉ C n α x}
  have hE : MeasurableSet E := (hC_meas (∫ y, y ∂Q)).compl
  have hEP : 1 - α ≤ Pn.real E := by
    have hae : ∀ᵐ x ∂Pn, x ∈ {x | (∫ y, y ∂P) ∈ C n α x} → x ∈ E := by
      filter_upwards [hC_width] with x ⟨hbdd, hw⟩ hPmem hQmem
      have hle : ‖(∫ y, y ∂Q) - ∫ y, y ∂P‖ ≤ w n P α := by
        simpa [dist_eq_norm] using (Metric.dist_le_diam_of_mem hbdd hQmem hPmem).trans hw
      linarith
    have hmono : Pn {x | (∫ y, y ∂P) ∈ C n α x} ≤ Pn E := measure_mono_ae hae
    have hreal : Pn.real {x | (∫ y, y ∂P) ∈ C n α x} ≤ Pn.real E := by
      simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top Pn E) hmono
    exact (hC_cov P hP ‹_› hPint).trans hreal
  have hEQ : (Measure.pi fun _ : Fin n ↦ Q).real E ≤ α := by
    let Qn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ Q
    have hmeasQ : MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | (∫ y, y ∂Q) ∈ C n α x} :=
      hC_meas _
    have hcompl := measureReal_add_measureReal_compl (μ := Qn) hmeasQ
    rw [probReal_univ] at hcompl
    have hcovQ := hC_cov Q hQ ‹_› hQint
    change Qn.real {x | (∫ y, y ∂Q) ∈ C n α x} + Qn.real E = 1 at hcompl
    linarith
  exact ofReal_rate_le_klDiv_of_pi_event hn hα0 hα1 hr hE hEP hEQ

/-- **Multivariate non-asymptotic confidence-set lower bound (sharp binary-KL rate)**
(`prop:multivariate-lower-bound-1`, `newMain.tex:541–548`): valid for every `α ∈ (0, 1 / 2)` and
`n ≥ 1`. -/
theorem prop_multivariate_lower_bound_1_binaryKL {d : ℕ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀)
    (hPint : Integrable id P) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {w : ℕ → Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ}
    (hC_meas : ∀ m : EuclideanSpace ℝ (Fin d),
      MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      Bornology.IsBounded (C n α x) ∧ Metric.diam (C n α x) ≤ w n P α) :
    klInfMultiInv P 𝒫₀ (ENNReal.ofReal (InformationTheory.binaryKLDiv (1 - α) α / n)) ≤
      w n P α :=
  multivariate_lower_bound_1_of_rate hP hPint hn hα0 hα1 le_rfl hC_meas hC_cov hC_width

/-- **Multivariate non-asymptotic confidence-set lower bound**
(`prop:multivariate-lower-bound-1`, `newMain.tex:541–548`, App. E.1 `1593–1620`): for any valid
level-`(1 - α)` confidence-set method `C` on `EuclideanSpace ℝ (Fin d)` with a.s. bounded
diameter at most `w n P α`, `klInfMultiInv P 𝒫₀ (ENNReal.ofReal (lowerBoundRate n α)) ≤ w n P α`.
Note that `klInfMultiInv` restricts the infimum to `r ≥ 0`, so the bound holds even when
`lowerBoundRate n α ≤ 0`, while `prop_multivariate_lower_bound_1_binaryKL` retains a strictly
positive threshold for all `α ∈ (0, 1 / 2)`. -/
theorem prop_multivariate_lower_bound_1 {d : ℕ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀)
    (hPint : Integrable id P) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {w : ℕ → Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ}
    (hC_meas : ∀ m : EuclideanSpace ℝ (Fin d),
      MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      Bornology.IsBounded (C n α x) ∧ Metric.diam (C n α x) ≤ w n P α) :
    klInfMultiInv P 𝒫₀ (ENNReal.ofReal (lowerBoundRate n α)) ≤ w n P α :=
  multivariate_lower_bound_1_of_rate hP hPint hn hα0 hα1
    (lowerBoundRate_le_binaryKLDiv_div n hα0 (by linarith)) hC_meas hC_cov hC_width

/-- Convenience variant of `prop_multivariate_lower_bound_1` using the pointwise pairwise-distance
condition `∀ u ∈ C n α x, ∀ v ∈ C n α x, ‖u - v‖ ≤ w n P α` directly
(`eq:mutltivariate-width-condition-1`). -/
theorem prop_multivariate_lower_bound_1_of_forall_norm_le {d : ℕ}
    {𝒫₀ : Set (Measure (EuclideanSpace ℝ (Fin d)))}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] (hP : P ∈ 𝒫₀)
    (hPint : Integrable id P) {n : ℕ} (hn : 0 < n) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2)
    {C : (k : ℕ) → ℝ → (Fin k → EuclideanSpace ℝ (Fin d)) → Set (EuclideanSpace ℝ (Fin d))}
    {w : ℕ → Measure (EuclideanSpace ℝ (Fin d)) → ℝ → ℝ}
    (hC_meas : ∀ m : EuclideanSpace ℝ (Fin d),
      MeasurableSet {x : Fin n → EuclideanSpace ℝ (Fin d) | m ∈ C n α x})
    (hC_cov : ∀ Q ∈ 𝒫₀, IsProbabilityMeasure Q → Integrable id Q →
      1 - α ≤ (Measure.pi fun _ : Fin n ↦ Q).real {x | (∫ y, y ∂Q) ∈ C n α x})
    (hC_width : ∀ᵐ x ∂(Measure.pi fun _ : Fin n ↦ P),
      ∀ u ∈ C n α x, ∀ v ∈ C n α x, ‖u - v‖ ≤ w n P α) :
    klInfMultiInv P 𝒫₀ (ENNReal.ofReal (lowerBoundRate n α)) ≤ w n P α := by
  let Pn : Measure (Fin n → EuclideanSpace ℝ (Fin d)) := Measure.pi fun _ : Fin n ↦ P
  have hw0 : 0 ≤ w n P α := by
    by_contra hlt
    push Not at hlt
    have hae_not : ∀ᵐ x ∂Pn, (∫ y, y ∂P) ∉ C n α x := by
      filter_upwards [hC_width] with x hx hmem
      have h0 := hx (∫ y, y ∂P) hmem (∫ y, y ∂P) hmem
      rw [sub_self, norm_zero] at h0
      linarith
    have hzero : Pn {x | (∫ y, y ∂P) ∈ C n α x} = 0 := by simpa using ae_iff.mp hae_not
    have hcovP := hC_cov P hP ‹_› hPint
    change 1 - α ≤ Pn.real {x | (∫ y, y ∂P) ∈ C n α x} at hcovP
    rw [measureReal_def, hzero] at hcovP
    norm_num at hcovP
    linarith
  refine prop_multivariate_lower_bound_1 hP hPint hn hα0 hα1 hC_meas hC_cov ?_
  filter_upwards [hC_width] with x hx
  refine ⟨Metric.isBounded_iff.mpr ⟨w n P α, fun u hu v hv ↦ ?_⟩,
    Metric.diam_le_of_forall_dist_le hw0 fun u hu v hv ↦ ?_⟩
  · simpa [dist_eq_norm] using hx u hu v hv
  · simpa [dist_eq_norm] using hx u hu v hv

end MultivariateLowerBound

end Papers.arxiv_2310_01547

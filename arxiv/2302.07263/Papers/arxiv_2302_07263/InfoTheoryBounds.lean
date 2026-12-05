module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naren Sarayu Manoj, Nathan Srebro,
   "Interpolation Learning With Minimum Description Length", arXiv:2302.07263 (v1),
   https://arxiv.org/abs/2302.07263v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.InformationTheory.Coding.PrefixFree
public import TauCeti.MeasureTheory.MeasurableSpace.List

import PaperLib.Computability.KolmogorovComplexity.PrefixCode
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Information-Theoretic Bounds for MDL Interpolation Learning

Base-2 binary entropy, error curves `ellAg` and `ellSamp`, agnostic uniform-convergence bound,
strong Pinsker inequality in bits, duplicate-removal entropy monotonicity, mutual-information
identities/inequalities, conditional KL bound, and Shannon's source coding lower bound.

## Main declarations
* `binEntropyBits`, `ellAg`, `ellSamp`, `lt_ellSamp_lt_ellAg_lt_half`, `ag_uc_bound`,
  `ag_uc_bound_of_le`, `binaryKLBits`, `binaryKLBitsReal`, `strong_pinsker`,
  `strong_pinsker_ennreal`, `mul_binEntropyBits_le_add_one_left`,
  `mul_binEntropyBits_le_add_one_right`, `removing_duplicates_entropy_le`, `mutual_info_chain`,
  `mutual_info_add`, `sum_mutualInfoRV_coord_le`, `kl_conditional_bound`,
  `kl_conditional_bound_toReal`, `mutualInfoRV_det_eq_shannonEntropy`,
  `shannonEntropy_le_expected_length`, `shannonEntropy_div_log_two_le_expected_length`.

## Source correspondence
Corresponds to `arXiv:2302.07263v1` (`paper_results.tex`, `paper_generalization.tex`,
`appendix.tex`): , ,
, ,
, ,
, , and source coding.

## Formalization Notes
* `appendix.tex` (, lines 134–139 of `arXiv:2302.07263v1`):
  the source writes `m - k^+` in the numerator on the left-hand side and omits `k` (`k ≤ m`)
  from the quantifiers; `removing_duplicates_entropy_le` uses the intended `k - k^+`.
-/

public section

namespace Papers.arxiv_2302_07263

open MeasureTheory ProbabilityTheory Real Set InformationTheory
open scoped ENNReal NNReal

/-! ### Binary entropy in bits and error curves -/

section BinaryEntropyBits

/-- Binary Shannon entropy measured in bits: `Real.binEntropy p / Real.log 2`. -/
noncomputable def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2
lemma binEntropyBits_def (p : ℝ) : binEntropyBits p = Real.binEntropy p / Real.log 2 := by rfl
@[simp] lemma binEntropyBits_zero : binEntropyBits 0 = 0 := by simp [binEntropyBits_def]
@[simp] lemma binEntropyBits_one : binEntropyBits 1 = 0 := by simp [binEntropyBits_def]
@[simp] lemma binEntropyBits_two_inv : binEntropyBits 2⁻¹ = 1 := by
  rw [binEntropyBits_def, Real.binEntropy_two_inv, div_self (Real.log_pos (by norm_num)).ne']
/-- Symmetry of `binEntropyBits` about `1 / 2`. -/
lemma binEntropyBits_one_sub (p : ℝ) : binEntropyBits (1 - p) = binEntropyBits p := by
  rw [binEntropyBits_def, Real.binEntropy_one_sub, binEntropyBits_def]
/-- Nonnegativity of `binEntropyBits` on `[0, 1]`. -/
lemma binEntropyBits_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : 0 ≤ binEntropyBits p :=
  div_nonneg (Real.binEntropy_nonneg hp0 hp1) (Real.log_pos (by norm_num)).le
/-- Strict positivity of `binEntropyBits` on `(0, 1)`. -/
lemma binEntropyBits_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < binEntropyBits p :=
  div_pos (Real.binEntropy_pos hp0 hp1) (Real.log_pos (by norm_num))
/-- Strict upper bound `binEntropyBits p < 1` away from `1 / 2`. -/
lemma binEntropyBits_lt_one {p : ℝ} (hp : p ≠ 2⁻¹) : binEntropyBits p < 1 :=
  (div_lt_one (Real.log_pos (by norm_num))).2 (Real.binEntropy_lt_log_two.2 hp)
/-- Global upper bound `binEntropyBits p ≤ 1`. -/
lemma binEntropyBits_le_one (p : ℝ) : binEntropyBits p ≤ 1 :=
  (div_le_one (Real.log_pos (by norm_num))).2 Real.binEntropy_le_log_two
/-- Strict concavity of `binEntropyBits` on `[0, 1]`. -/
lemma strictConcaveOn_binEntropyBits : StrictConcaveOn ℝ (Icc 0 1) binEntropyBits :=
  ⟨Real.strictConcave_binEntropy.1, fun _ hx _ hy hxy _ _ ha hb hab ↦ by
    simpa [binEntropyBits_def, smul_eq_mul, add_div, mul_div_assoc] using div_lt_div_of_pos_right
      (Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab) (Real.log_pos (by norm_num))⟩
/-- Global continuity of `binEntropyBits`. -/
lemma continuous_binEntropyBits : Continuous binEntropyBits :=
  Real.binEntropy_continuous.div_const (Real.log 2)

/-- Agnostic MDL generalization curve `1 - 2 ^ (-binEntropyBits α)`. -/
noncomputable def ellAg (α : ℝ) : ℝ := 1 - (2 : ℝ) ^ (-binEntropyBits α)
lemma ellAg_def (α : ℝ) : ellAg α = 1 - (2 : ℝ) ^ (-binEntropyBits α) := by rfl
/-- Random-label-noise MDL generalization curve `2 * α * (1 - α)`. -/
noncomputable def ellSamp (α : ℝ) : ℝ := 2 * α * (1 - α)
lemma ellSamp_def (α : ℝ) : ellSamp α = 2 * α * (1 - α) := by rfl

/-- Closed-form power expression `ellAg α = 1 - α ^ α * (1 - α) ^ (1 - α)` on `[0, 1]`. -/
theorem ellAg_eq_pow {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ellAg α = 1 - α ^ α * (1 - α) ^ (1 - α) := by
  rcases hα0.eq_or_lt with rfl | hα0'; · simp [ellAg_def]
  rcases hα1.eq_or_lt with rfl | hα1'; · simp [ellAg_def]
  rw [ellAg_def, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hα0',
    Real.rpow_def_of_pos (sub_pos.2 hα1'), ← Real.exp_add]
  congr 2; rw [binEntropyBits_def, mul_neg, mul_div_cancel₀ _ (Real.log_pos (by norm_num)).ne',
    Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only; ring

/-- Upper bound `ellAg α < 1 / 2` for `α < 1 / 2`. -/
theorem ellAg_lt_half {α : ℝ} (hα1 : α < 1 / 2) : ellAg α < 1 / 2 := by
  have hr := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2)
    (neg_lt_neg (binEntropyBits_lt_one (p := α) (by linarith)))
  rw [Real.rpow_neg (by norm_num), Real.rpow_one] at hr; rw [ellAg_def]; linarith

/-- Strict curve ordering `α < ellSamp α < ellAg α < 1 / 2` for `0 < α < 1 / 2`. -/
theorem lt_ellSamp_lt_ellAg_lt_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    α < ellSamp α ∧ ellSamp α < ellAg α ∧ ellAg α < 1 / 2 := by
  refine ⟨by rw [ellSamp_def]; nlinarith, ?_, ellAg_lt_half hα1⟩
  have h1sub : 0 < 1 - α := by linarith
  have hexp := Real.exp_lt_exp.mpr
    (strictConcaveOn_log_Ioi.2 hα0 h1sub (by linarith) hα0 h1sub (by ring))
  simp only [smul_eq_mul] at hexp; rw [Real.exp_log (by positivity), Real.exp_add] at hexp
  have hl : Real.exp (α * Real.log α) * Real.exp ((1 - α) * Real.log (1 - α)) = 1 - ellAg α := by
    rw [mul_comm α, mul_comm (1 - α), ← Real.rpow_def_of_pos hα0,
      ← Real.rpow_def_of_pos h1sub, ellAg_eq_pow hα0.le (by linarith)]; ring
  rw [hl, show α * α + (1 - α) * (1 - α) = 1 - ellSamp α by rw [ellSamp_def]; ring] at hexp
  linarith

end BinaryEntropyBits

/-! ### Agnostic uniform-convergence bound (`lemma:ag_uc_mathematica`) -/

section AgnosticUC

/-- Exponential-to-linear convergence bound `1 - 2 ^ (-binEntropyBits α - C) ≤ ellAg α + C`. -/
theorem ag_uc_bound {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C) :
    1 - (2 : ℝ) ^ (-binEntropyBits α - C) ≤ ellAg α + C := by
  have hu := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2)
    (neg_nonpos.mpr (binEntropyBits_nonneg hα0 hα1))
  have hC_le := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num : (1 : ℝ) ≤ 2) (neg_nonpos.mpr hC)
  have h2C : (2 : ℝ) ^ (-C) = Real.exp (-(C * Real.log 2)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
  have h1_sub : 1 - (2 : ℝ) ^ (-C) ≤ C := by
    nlinarith [h2C ▸ Real.add_one_le_exp (-(C * Real.log 2)),
      Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hmul := mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr hC_le)
  rw [ellAg_def, show (2 : ℝ) ^ (-binEntropyBits α - C) = (2 : ℝ) ^ (-binEntropyBits α) *
    (2 : ℝ) ^ (-C) by rw [sub_eq_add_neg, Real.rpow_add (by norm_num)]]; linarith

/-- Transitivity wrapper for `ag_uc_bound`. -/
theorem ag_uc_bound_of_le {α β C : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hC : 0 ≤ C)
    (hβ : β ≤ 1 - (2 : ℝ) ^ (-binEntropyBits α - C)) : β ≤ ellAg α + C :=
  hβ.trans (ag_uc_bound hα0 hα1 hC)

end AgnosticUC

/-! ### Strong Pinsker inequality in bits (`lemma:strong_pinsker`) -/

section StrongPinsker

/-- Binary Kullback–Leibler divergence measured in bits. -/
noncomputable def binaryKLBits (p q : unitInterval) : ℝ≥0∞ :=
  InformationTheory.binaryKL p q / ENNReal.ofReal (Real.log 2)
lemma binaryKLBits_def (p q : unitInterval) :
    binaryKLBits p q = InformationTheory.binaryKL p q / ENNReal.ofReal (Real.log 2) := by rfl
/-- Real-valued binary Kullback–Leibler divergence in bits on clamped parameters in `[0, 1]`. -/
noncomputable def binaryKLBitsReal (α β : ℝ) : ℝ :=
  (binaryKLBits (Set.projIcc 0 1 zero_le_one α) (Set.projIcc 0 1 zero_le_one β)).toReal
lemma binaryKLBitsReal_def (α β : ℝ) :
    binaryKLBitsReal α β = (binaryKLBits (Set.projIcc 0 1 zero_le_one α)
      (Set.projIcc 0 1 zero_le_one β)).toReal := by rfl
/-- Evaluation of `binaryKLBitsReal` inside `unitInterval`. -/
lemma binaryKLBitsReal_eq_of_mem {α β : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) (hβ : β ∈ Icc (0 : ℝ) 1) :
    binaryKLBitsReal α β = (binaryKLBits ⟨α, hα⟩ ⟨β, hβ⟩).toReal := by
  rw [binaryKLBitsReal_def, Set.projIcc_of_mem zero_le_one hα, Set.projIcc_of_mem zero_le_one hβ]

private lemma toReal_binaryKL_le_binaryKLBits (p q : unitInterval) :
    (InformationTheory.binaryKL p q).toReal ≤ (binaryKLBits p q).toReal := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [binaryKLBits_def, ENNReal.toReal_div, ENNReal.toReal_ofReal hlog.le]
  exact le_div_self ENNReal.toReal_nonneg hlog
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])

private noncomputable def klAux (p x : ℝ) : ℝ :=
  p * Real.log p - p * Real.log x + (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - x)

private lemma hasDerivAt_klAux {p x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (klAux p) ((x - p) / (x * (1 - x))) x := by
  have h1x : 1 - x ≠ 0 := sub_ne_zero.2 hx1.symm
  convert (((hasDerivAt_const x (p * Real.log p)).sub ((Real.hasDerivAt_log hx0).const_mul p)).add
    (hasDerivAt_const x ((1 - p) * Real.log (1 - p)))).sub
    (((Real.hasDerivAt_log h1x).comp x ((hasDerivAt_id' x).const_sub 1)).const_mul (1 - p))
    using 1 <;> [skip; (field_simp [hx0, h1x]; ring)]; rfl

private lemma klAux_le_binaryKL_toReal {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {c : ℝ} (hc : 0 ≤ c) (hle : c ≤ klAux p q) :
    c ≤ (InformationTheory.binaryKL p q).toReal := by
  have heq : klAux p q =
      (p : ℝ) * Real.log ((p : ℝ) / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    dsimp [klAux]; rw [Real.log_div hp0.ne' hq0.ne',
      Real.log_div (sub_pos.2 hp1).ne' (sub_pos.2 hq1).ne']; ring
  rwa [InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1, ← heq,
    ENNReal.toReal_ofReal (hc.trans hle)]

private lemma sq_sub_div_le_binaryKL_of_le_half {p q : unitInterval} (hq0 : 0 < (q : ℝ))
    (hqp : (q : ℝ) ≤ p) (hp : (p : ℝ) ≤ 1 / 2) :
    ((p : ℝ) - q) ^ 2 / (2 * p * (1 - p)) ≤ (InformationTheory.binaryKL p q).toReal := by
  rcases hqp.eq_or_lt with hqp' | hqp'
  · rw [← hqp', sub_self, zero_pow two_ne_zero, zero_div]; exact ENNReal.toReal_nonneg
  let f : ℝ → ℝ := fun x ↦ klAux p x - ((p : ℝ) - x) ^ 2 / (2 * p * (1 - p))
  have hp0 : (0 : ℝ) < p := hq0.trans hqp'
  have hp1 : (p : ℝ) < 1 := by linarith
  have h1p : (0 : ℝ) < 1 - p := by linarith
  have hf_d : ∀ x ∈ Icc (q : ℝ) p, HasDerivAt f ((x - p) / (x * (1 - x)) +
      ((p : ℝ) - x) / (p * (1 - p))) x := fun x hx ↦ by
    convert (hasDerivAt_klAux (p := (p : ℝ)) (hq0.trans_le hx.1).ne' (hx.2.trans_lt hp1).ne).sub
      ((((hasDerivAt_id' x).const_sub (p : ℝ)).fun_pow' 2).div_const (2 * (p : ℝ) * (1 - p)))
      using 1
    simp [Finset.sum_range_succ]; field_simp [hp0.ne', h1p.ne']; ring
  have hfp_le : f p ≤ f q := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    (fun x hx ↦ (hf_d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hf_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hf_d x (interior_subset hx)).deriv, interior_Icc, mem_Ioo] at *
      have hx0 : 0 < x := hq0.trans hx.1; have h1x : 0 < 1 - x := by linarith [hx.2]
      rw [show (x - p) / (x * (1 - x)) + ((p : ℝ) - x) / (p * (1 - p)) =
          -(((p : ℝ) - x) ^ 2 * (1 - p - x)) / (x * (1 - x) * (p * (1 - p))) by
        field_simp [hx0.ne', h1x.ne', hp0.ne', h1p.ne']; ring]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (sq_nonneg _) (by linarith [hx.2]))) (by positivity))
    ⟨le_rfl, hqp⟩ ⟨hqp, le_rfl⟩ hqp
  refine klAux_le_binaryKL_toReal hp0 hp1 hq0 (hqp'.trans hp1) (by positivity) ?_
  dsimp [f] at hfp_le; linarith [show klAux p p = 0 by dsimp [klAux]; ring,
    show ((p : ℝ) - p) ^ 2 / (2 * p * (1 - p)) = 0 by simp]

private lemma sq_sub_div_le_binaryKL_of_le_lt_one {p q : unitInterval} (hp0 : 0 < (p : ℝ))
    (hpq : (p : ℝ) ≤ q) (hq1 : (q : ℝ) < 1) :
    ((q : ℝ) - p) ^ 2 / (2 * q) ≤ (InformationTheory.binaryKL p q).toReal := by
  rcases hpq.eq_or_lt with hpq' | hpq'
  · rw [← hpq', sub_self, zero_pow two_ne_zero, zero_div]; exact ENNReal.toReal_nonneg
  let g : ℝ → ℝ := fun x ↦ klAux p x - (x - (p : ℝ)) ^ 2 / (2 * x)
  have hq0 : (0 : ℝ) < q := hp0.trans hpq'
  have hg_d : ∀ x ∈ Icc (p : ℝ) q,
      HasDerivAt g ((x - p) / (x * (1 - x)) - (x - p) * (x + p) / (2 * x ^ 2)) x := fun x hx ↦ by
    have hx0 : x ≠ 0 := (hp0.trans_le hx.1).ne'
    convert (hasDerivAt_klAux (p := (p : ℝ)) hx0 (hx.2.trans_lt hq1).ne).sub
      ((((hasDerivAt_id' x).sub_const (p : ℝ)).fun_pow' 2).fun_div
        ((hasDerivAt_id' x).const_mul (2 : ℝ)) (by positivity)) using 1
    simp [Finset.sum_range_succ]; field_simp [hx0]; ring
  have hgp_le : g p ≤ g q := monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    (fun x hx ↦ (hg_d x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hg_d x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by
      rw [(hg_d x (interior_subset hx)).deriv, interior_Icc, mem_Ioo] at *
      have h1x : 0 < 1 - x := by linarith [hx.2]
      rw [show (x - p) / (x * (1 - x)) - (x - p) * (x + p) / (2 * x ^ 2) =
          (x - p) / (1 - x) + (x - p) ^ 2 / (2 * x ^ 2) by
        field_simp [(hp0.trans hx.1).ne', h1x.ne']; ring]
      exact add_nonneg (div_nonneg (by linarith [hx.1]) h1x.le) (by positivity))
    ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ hpq
  refine klAux_le_binaryKL_toReal hp0 (hpq'.trans hq1) hq0 hq1 (by positivity) ?_
  dsimp [g] at hgp_le; linarith [show klAux p p = 0 by dsimp [klAux]; ring,
    show ((p : ℝ) - p) ^ 2 / (2 * p) = 0 by simp]

/-- **Strong Pinsker inequality** in bits for parameters `p q : unitInterval` with finite KL. -/
theorem strong_pinsker {p q : unitInterval} (hfin : InformationTheory.binaryKL p q ≠ ∞) :
    |(q : ℝ) - p| ≤
      Real.sqrt (2 * p * (binaryKLBits p q).toReal) + 2 * (binaryKLBits p q).toReal := by
  set K : ℝ := (binaryKLBits p q).toReal
  have hK_nn : 0 ≤ K := ENNReal.toReal_nonneg
  have hK_le : (InformationTheory.binaryKL p q).toReal ≤ K := toReal_binaryKL_le_binaryKLBits p q
  by_cases hp_ge : (1 / 4 : ℝ) ≤ p
  · have hnat := (ENNReal.ofReal_le_iff_le_toReal hfin).1
      (InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL p q)
    have hsq : ((q : ℝ) - p) ^ 2 ≤ 2 * p * K := by
      nlinarith [show ((q : ℝ) - p) ^ 2 = ((p : ℝ) - q) ^ 2 by ring]
    linarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq_eq_abs ((q : ℝ) - p)]
  · have hp_lt : (p : ℝ) < 1 / 4 := not_le.1 hp_ge
    rcases le_total (q : ℝ) p with hqp | hpq
    · rcases hqp.eq_or_lt with hqp' | hqp'
      · rw [hqp', sub_self, abs_zero]; positivity
      have hq0 : 0 < (q : ℝ) := (unitInterval.nonneg q).lt_of_ne' fun h0 ↦ by
        rw [show q = 0 from Subtype.ext h0, InformationTheory.binaryKL_zero_right] at hfin
        simp [show p ≠ 0 from fun hp0 ↦ by simp [hp0, h0] at hqp'] at hfin
      have hp_pos : 0 < (p : ℝ) := hq0.trans hqp'
      have h1p_pos : 0 < 1 - (p : ℝ) := by linarith
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * (p : ℝ) * (1 - p))).1
        ((sq_sub_div_le_binaryKL_of_le_half hq0 hqp (by linarith)).trans hK_le)
      have hsq : ((q : ℝ) - p) ^ 2 ≤ 2 * p * K := by
        nlinarith [show ((q : ℝ) - p) ^ 2 = ((p : ℝ) - q) ^ 2 by ring, unitInterval.nonneg p]
      linarith [Real.sqrt_le_sqrt hsq, Real.sqrt_sq_eq_abs ((q : ℝ) - p)]
    · have hq1 : (q : ℝ) < 1 := (unitInterval.le_one q).lt_of_ne fun h1 ↦ by
        rw [show q = 1 from Subtype.ext h1, InformationTheory.binaryKL_one_right] at hfin
        simp [show p ≠ 1 from fun hp1 ↦ by linarith [show (p : ℝ) = 1 by simp [hp1]]] at hfin
      rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
      · rw [show p = 0 from Subtype.ext hp0.symm, InformationTheory.binaryKL_zero_left hq1,
          ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos (by linarith)
            (by linarith [unitInterval.nonneg q])))] at hK_le
        rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
        simp only [← hp0, mul_zero, zero_mul, Real.sqrt_zero, zero_add, sub_zero]
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 - (q : ℝ))]
      · have hq0 : 0 < (q : ℝ) := hp0.trans_le hpq
        have hsq : ((q : ℝ) - p) ^ 2 ≤ 2 * q * K :=
          (div_le_iff₀ (by positivity : 0 < 2 * (q : ℝ))).1
            ((sq_sub_div_le_binaryKL_of_le_lt_one hp0 hpq hq1).trans hK_le) |>.trans_eq (by ring)
        have hsqrt_le : Real.sqrt (2 * p * K + K ^ 2) ≤ Real.sqrt (2 * p * K) + K :=
          Real.sqrt_le_iff.2 ⟨by positivity, by
            rw [add_sq, Real.sq_sqrt (by positivity)]
            linarith [mul_nonneg (Real.sqrt_nonneg (2 * (p : ℝ) * K)) hK_nn]⟩
        rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
        linarith [le_trans (le_abs_self _) (Real.abs_le_sqrt (by nlinarith :
          ((q : ℝ) - p - K) ^ 2 ≤ 2 * p * K + K ^ 2))]

/-- Extended-nonnegative strong Pinsker inequality holding unconditionally for all `p q`. -/
theorem strong_pinsker_ennreal (p q : unitInterval) :
    ENNReal.ofReal |(q : ℝ) - p| ≤
      (2 * ENNReal.ofReal (p : ℝ) * binaryKLBits p q) ^ (2⁻¹ : ℝ) + 2 * binaryKLBits p q := by
  by_cases hfin : InformationTheory.binaryKL p q = ∞
  · simp [binaryKLBits_def, hfin, ENNReal.top_div, ENNReal.ofReal_lt_top.ne]
  · have hbits_fin : binaryKLBits p q ≠ ∞ :=
      ENNReal.div_ne_top hfin (ENNReal.ofReal_pos.2 (Real.log_pos (by norm_num))).ne'
    have hp0 : 0 ≤ (p : ℝ) := unitInterval.nonneg p
    refine (ENNReal.ofReal_le_ofReal (strong_pinsker hfin)).trans_eq ?_
    rw [ENNReal.ofReal_add (Real.sqrt_nonneg _) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hbits_fin, Real.sqrt_eq_rpow, one_div,
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ENNReal.ofReal_mul
        (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal hbits_fin]

end StrongPinsker

/-! ### Removing duplicates (`lemma:removing_duplicates`, repaired) -/

section RemovingDuplicates

private lemma binEntropy_mul_add_eq {u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    Real.binEntropy (u / (u + w)) * (u + w) =
      u * Real.log ((u + w) / u) + w * Real.log ((u + w) / w) := by
  have huv : 0 < u + w := by positivity
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]; dsimp only
  rw [show 1 - u / (u + w) = w / (u + w) by field_simp [huv.ne']; ring, Real.log_div hu.ne'
    huv.ne', Real.log_div hw.ne' huv.ne', Real.log_div huv.ne' hu.ne', Real.log_div huv.ne' hw.ne']
  field_simp [huv.ne']; ring

/-- Increasing the denominator by 1 cannot decrease `b * binEntropyBits (a / b)`. -/
theorem mul_binEntropyBits_le_add_one_left (a b : ℕ) (hab : a ≤ b) (hb : 1 ≤ b) :
    (b : ℝ) * binEntropyBits ((a : ℝ) / b) ≤
      ((b + 1 : ℕ) : ℝ) * binEntropyBits ((a : ℝ) / (b + 1 : ℕ)) := by
  simp only [binEntropyBits_def, mul_div_assoc']
  refine div_le_div_of_nonneg_right ?_ (Real.log_pos (by norm_num)).le
  rcases Nat.eq_zero_or_pos a with rfl | ha; · simp
  rcases hab.eq_or_lt with rfl | hab'
  · rw [div_self (by positivity : ((a : ℝ) ≠ 0)), Real.binEntropy_one, mul_zero]
    exact mul_nonneg (by positivity) (Real.binEntropy_nonneg (by positivity)
      (div_le_one_of_le₀ (by norm_cast; omega) (by positivity)))
  · set u : ℝ := (a : ℝ); set v : ℝ := (b : ℝ); set w : ℝ := ((b - a : ℕ) : ℝ)
    have hu : 0 < u := by positivity
    have hv : 0 < v := Nat.cast_pos.mpr hb
    have hw : 0 < w := by dsimp [w]; exact_mod_cast (by omega : 0 < b - a)
    have hvw : v = u + w := by dsimp [u, v, w]; norm_cast; omega
    have h1 := binEntropy_mul_add_eq hu hw
    have h2 := binEntropy_mul_add_eq hu (by positivity : 0 < w + 1)
    rw [← hvw] at h1; rw [show u + (w + 1) = v + 1 by linarith] at h2
    rw [mul_comm v, h1, show ((b + 1 : ℕ) : ℝ) = v + 1 by dsimp [v]; push_cast; ring,
      mul_comm (v + 1), h2]
    have hm1 := mul_le_mul_of_nonneg_left
      (Real.one_sub_inv_le_log_of_pos (by positivity : 0 < (v + 1) / v)) hu.le
    rw [inv_div, show u * (1 - v / (v + 1)) = u / (v + 1) by field_simp; ring,
      show (v + 1) / v = ((v + 1) / u) / (v / u) by field_simp [hu.ne'],
      Real.log_div (by positivity) (by positivity), mul_sub] at hm1
    have hm2 := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos
      (by positivity : 0 < (v + 1) * w / (v * (w + 1)))) hw.le
    rw [inv_div, show w * (1 - v * (w + 1) / ((v + 1) * w)) = -(u / (v + 1)) by
        rw [hvw]; field_simp [hw.ne']; ring,
      show (v + 1) * w / (v * (w + 1)) = ((v + 1) / (w + 1)) / (v / w) by
        field_simp [hw.ne', hv.ne'], Real.log_div (by positivity) (by positivity), mul_sub] at hm2
    have hlog3 : 0 ≤ Real.log ((v + 1) / (w + 1)) :=
      Real.log_nonneg ((one_le_div (by positivity)).2 (by linarith))
    linarith [show (w + 1) * Real.log ((v + 1) / (w + 1)) =
      w * Real.log ((v + 1) / (w + 1)) + Real.log ((v + 1) / (w + 1)) by ring]

/-- Increasing both numerator and denominator by 1 cannot decrease `b * binEntropyBits (a / b)`. -/
theorem mul_binEntropyBits_le_add_one_right (a b : ℕ) (hab : a ≤ b) (hb : 1 ≤ b) :
    (b : ℝ) * binEntropyBits ((a : ℝ) / b) ≤
      ((b + 1 : ℕ) : ℝ) * binEntropyBits (((a + 1 : ℕ) : ℝ) / (b + 1 : ℕ)) := by
  rw [← binEntropyBits_one_sub ((a : ℝ) / b), show 1 - (a : ℝ) / b = ((b - a : ℕ) : ℝ) / b by
      rw [Nat.cast_sub hab, sub_div, div_self (by positivity)],
    ← binEntropyBits_one_sub (((a + 1 : ℕ) : ℝ) / (b + 1 : ℕ)),
    show 1 - ((a + 1 : ℕ) : ℝ) / (b + 1 : ℕ) = ((b - a : ℕ) : ℝ) / (b + 1 : ℕ) by
      rw [one_sub_div (by positivity), Nat.cast_sub hab]; push_cast; ring]
  exact mul_binEntropyBits_le_add_one_left (b - a) b (Nat.sub_le b a) hb

private lemma mul_binEntropyBits_le_add_step (d : Fin 2) : ∀ t a b : ℕ, a ≤ b → 1 ≤ b →
    (b : ℝ) * binEntropyBits ((a : ℝ) / b) ≤
      ((b + t : ℕ) : ℝ) * binEntropyBits (((a + d * t : ℕ) : ℝ) / (b + t : ℕ))
  | 0, _, _, _, _ => by simp
  | t + 1, a, b, hab, hb => (mul_binEntropyBits_le_add_step d t a b hab hb).trans (by
      fin_cases d
      · simpa [Nat.add_assoc] using
          mul_binEntropyBits_le_add_one_left a (b + t) (by omega) (by omega)
      · simpa [Nat.add_assoc, Nat.mul_add] using
          mul_binEntropyBits_le_add_one_right (a + t) (b + t) (by omega) (by omega))

/-- Repaired duplicate-removal entropy monotonicity (`appendix.tex` Lemma `removing_duplicates`). -/
theorem removing_duplicates_entropy_le {m k kPos kNeg : ℕ} (hk : k ≤ m) (hkPos : kPos ≤ k)
    (hkNeg : kNeg ≤ m - k) (hm : kPos + kNeg < m) :
    ((m - (kPos + kNeg) : ℕ) : ℝ) *
        binEntropyBits (((k - kPos : ℕ) : ℝ) / ((m - (kPos + kNeg) : ℕ) : ℝ)) ≤
      (m : ℝ) * binEntropyBits ((k : ℝ) / m) := by
  have h1 :=
    mul_binEntropyBits_le_add_step 0 kNeg (k - kPos) (m - (kPos + kNeg)) (by omega) (by omega)
  have h2 := mul_binEntropyBits_le_add_step 1 kPos (k - kPos) (m - kPos) (by omega) (by omega)
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.mod_succ, zero_mul, add_zero, one_mul] at h1 h2
  rw [show m - (kPos + kNeg) + kNeg = m - kPos by omega] at h1
  rw [show m - kPos + kPos = m by omega, show k - kPos + kPos = k by omega] at h2
  exact h1.trans h2

end RemovingDuplicates

/-! ### Mutual information and source coding bounds (`appendix.tex`, `paper_generalization.tex`) -/

section MutualInfoAndSourceCoding

private lemma mutualInfoRV_comp_equiv_left {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α₁} {Y : Ω → β} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (e : α₁ ≃ᵐ α₂) : mutualInfoRV (e ∘ X) Y P = mutualInfoRV X Y P := by
  refine le_antisymm (mutualInfoRV_comp_le hX hY e.measurable measurable_id) ?_
  nth_rw 1 [show X = e.symm ∘ (e ∘ X) by ext ω; simp]
  exact mutualInfoRV_comp_le (e.measurable.comp_aemeasurable hX) hY e.symm.measurable measurable_id

/-- **Mutual information chain rule**: `I((A₁, A₂); B) = I(A₂; B | A₁) + I(A₁; B)`. -/
theorem mutual_info_chain {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁]
    [MeasurableSpace α₂] [StandardBorelSpace α₂] [Nonempty α₂] [MeasurableSpace β]
    [StandardBorelSpace β] [Nonempty β] {P : Measure Ω} [IsProbabilityMeasure P]
    {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B : Ω → β} (hA₁ : AEMeasurable A₁ P)
    (hA₂ : AEMeasurable A₂ P) (hB : AEMeasurable B P) :
    mutualInfoRV (fun ω ↦ (A₁ ω, A₂ ω)) B P = condMutualInfoRV A₂ B A₁ P + mutualInfoRV A₁ B P := by
  rw [← mutualInfoRV_comp_equiv_left (hA₁.prodMk hA₂) hB MeasurableEquiv.prodComm]
  change mutualInfoRV (fun ω ↦ (A₂ ω, A₁ ω)) B P = _
  rw [mutualInfoRV_prod_left_eq_add hA₂ hB hA₁, add_comm]

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- **Superadditivity of mutual information under independence**: if `A₁ ⟂ᵢ[P] A₂`, then
`I(A₁; B) + I(A₂; B) ≤ I((A₁, A₂); B)`. -/
theorem mutual_info_add {Ω α₁ α₂ β : Type*} [MeasurableSpace Ω] [MeasurableSpace α₁]
    [MeasurableSpace α₂] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {A₁ : Ω → α₁} {A₂ : Ω → α₂} {B : Ω → β} (hA₁ : AEMeasurable A₁ P)
    (hA₂ : AEMeasurable A₂ P) (hB : AEMeasurable B P) (hind : A₁ ⟂ᵢ[P] A₂) :
    mutualInfoRV A₁ B P + mutualInfoRV A₂ B P ≤ mutualInfoRV (fun ω ↦ (A₁ ω, A₂ ω)) B P := by
  let e : (α₁ × α₂) × β ≃ᵐ α₁ × (α₂ × β) := MeasurableEquiv.prodAssoc
  let R : Measure (α₁ × (α₂ × β)) := P.map fun ω ↦ (A₁ ω, (A₂ ω, B ω))
  have hmap : (P.map fun ω ↦ ((A₁ ω, A₂ ω), B ω)).map e = R := by
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      ((hA₁.prodMk hA₂).prodMk hB)]; rfl
  have h2_eq : klDiv (P.map fun ω ↦ (A₂ ω, B ω)) ((P.map A₂).prod (P.map B)) =
      mutualInfoRV A₂ B P := by
    rw [← Measure.fst_map_prodMk₀ hA₂ hB, ← Measure.snd_map_prodMk₀ hA₂ hB,
      ← mutualInfo_def, ← mutualInfoRV_def]
  have h1 : mutualInfoRV (fun ω ↦ (A₁ ω, A₂ ω)) B P = mutualInfo R + mutualInfoRV A₂ B P := by
    rw [mutualInfoRV_def, mutualInfo_def, Measure.fst_map_prodMk₀ (hA₁.prodMk hA₂) hB,
      Measure.snd_map_prodMk₀ (hA₁.prodMk hA₂) hB,
      (indepFun_iff_map_prod_eq_prod_map_map hA₁ hA₂).1 hind, ← klDiv_map_measurableEquiv _ _ e,
      hmap, Measure.prodAssoc_prod, ← Measure.fst_map_prodMk₀ hA₁ (hA₂.prodMk hB),
      klDiv_fst_prod_eq_mutualInfo_add R ((P.map A₂).prod (P.map B)),
      Measure.snd_map_prodMk₀ hA₁ (hA₂.prodMk hB), h2_eq]
  rw [h1]; refine add_le_add_left ?_ _; rw [← mutualInfoRV_def]
  exact mutualInfoRV_comp_le hA₁ (hA₂.prodMk hB) measurable_id measurable_snd

/-- Sum of per-coordinate mutual informations is bounded by joint mutual information for mutually
independent coordinates. -/
theorem sum_mutualInfoRV_coord_le {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ (m : ℕ) {X : Fin m → Ω → α} {W : Ω → β},
      (∀ i, AEMeasurable (X i) P) → AEMeasurable W P → iIndepFun X P →
      ∑ i : Fin m, mutualInfoRV (X i) W P ≤ mutualInfoRV (fun ω i ↦ X i ω) W P
  | 0, _, _, _, _, _ => by simp
  | m + 1, X, W, hX, hW, hind => by
    let X' : Fin m → Ω → α := fun j ↦ X j.castSucc
    have hX' : ∀ j, AEMeasurable (X' j) P := fun j ↦ hX j.castSucc
    let S : Finset (Fin (m + 1)) := Finset.univ.image Fin.castSucc
    have hdisj : Disjoint S {Fin.last m} := Finset.disjoint_singleton_right.2 fun h ↦ by
      rcases Finset.mem_image.1 h with ⟨j, _, hj⟩; exact Fin.castSucc_ne_last j hj
    have hind_snoc : (fun ω j ↦ X' j ω) ⟂ᵢ[P] X (Fin.last m) :=
      (hind.indepFun_finset₀ S {Fin.last m} hdisj hX).comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _ :
          Measurable fun (f : S → α) (j : Fin m) ↦
            f ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
        (measurable_pi_apply _ : Measurable fun (f : ({Fin.last m} : Finset (Fin (m + 1))) → α) ↦
          f ⟨Fin.last m, Finset.mem_singleton_self _⟩)
    have hto : Measurable (fun p : (Fin m → α) × α ↦ (Fin.snoc p.1 p.2 : Fin (m + 1) → α)) :=
      measurable_pi_iff.mpr fun i ↦ by
        cases i using Fin.lastCases with
        | last => simp only [Fin.snoc_last]; exact measurable_snd
        | cast j => simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst
    let e : (Fin m → α) × α ≃ᵐ (Fin (m + 1) → α) :=
      { toFun := fun p ↦ Fin.snoc p.1 p.2, invFun := fun f ↦ (Fin.init f, f (Fin.last m))
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (by simp)
        right_inv := fun f ↦ Fin.snoc_init_self f, measurable_toFun := hto
        measurable_invFun := (measurable_pi_iff.mpr fun j ↦
          measurable_pi_apply j.castSucc).prodMk (measurable_pi_apply (Fin.last m)) }
    have heq : (e ∘ fun ω ↦ (fun j ↦ X' j ω, X (Fin.last m) ω)) = fun ω i ↦ X i ω := by
      ext ω i; exact Fin.lastCases (by simp [e]) (fun j ↦ by simp [e, X']) i
    calc ∑ i : Fin (m + 1), mutualInfoRV (X i) W P
        = ∑ j : Fin m, mutualInfoRV (X' j) W P + mutualInfoRV (X (Fin.last m)) W P :=
          Fin.sum_univ_castSucc _
      _ ≤ mutualInfoRV (fun ω j ↦ X' j ω) W P + mutualInfoRV (X (Fin.last m)) W P := by
          gcongr; exact sum_mutualInfoRV_coord_le m hX' hW (hind.precomp (Fin.castSucc_injective m))
      _ ≤ mutualInfoRV (fun ω ↦ (fun j ↦ X' j ω, X (Fin.last m) ω)) W P :=
          mutual_info_add (AEMeasurable.of_eval hX') (hX (Fin.last m)) hW hind_snoc
      _ = mutualInfoRV (fun ω i ↦ X i ω) W P := by
          rw [← heq]; exact (mutualInfoRV_comp_equiv_left
            ((AEMeasurable.of_eval hX').prodMk (hX (Fin.last m))) hW e).symm

/-- **Variational conditional KL bound** (`lemma:kl_conditional`). -/
theorem kl_conditional_bound {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] {g : α → β → ℝ≥0}
    (hg : Measurable (fun p : α × β ↦ g p.1 p.2))
    (hnorm : ∀ b : β, ∫⁻ a : α, (g a b : ℝ≥0∞) ∂P.fst ≤ 1) (hpos : ∀ᵐ x ∂P, 0 < g x.1 x.2)
    (hint : Integrable (fun x : α × β ↦ Real.log (g x.1 x.2)) P) :
    ENNReal.ofReal (∫ x : α × β, Real.log (g x.1 x.2) ∂P) ≤ InformationTheory.mutualInfo P := by
  let s : Set (α × β) := {x | 0 < g x.1 x.2}
  have hind_eq :
      (s.indicator fun y ↦ Real.exp (Real.log (g y.1 y.2))) = fun x ↦ (g x.1 x.2 : ℝ) := by
    ext x; by_cases hx : 0 < g x.1 x.2
    · simp [s, hx, Real.exp_log (NNReal.coe_pos.2 hx)]
    · simp [s, le_antisymm (not_lt.1 hx) bot_le]
  have hg_lint : ∫⁻ x, (g x.1 x.2 : ℝ≥0∞) ∂(P.fst.prod P.snd) ≤ 1 := by
    rw [lintegral_prod_symm _ hg.coe_nnreal_ennreal.aemeasurable]
    exact (lintegral_mono hnorm).trans (by simp)
  have hg_int : Integrable (fun x : α × β ↦ (g x.1 x.2 : ℝ)) (P.fst.prod P.snd) :=
    ⟨(NNReal.continuous_coe.measurable.comp hg).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm,
        show (fun x : α × β ↦ ‖(g x.1 x.2 : ℝ)‖ₑ) = fun x ↦ (g x.1 x.2 : ℝ≥0∞) by ext; simp]
      exact hg_lint.trans_lt ENNReal.one_lt_top⟩
  have hg_real_le : ∫ x : α × β, (g x.1 x.2 : ℝ) ∂(P.fst.prod P.snd) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x : α × β ↦ (g x.1 x.2).coe_nonneg)
      hg_int.aestronglyMeasurable]
    simpa [ENNReal.ofReal_coe_nnreal] using ENNReal.toReal_mono ENNReal.one_ne_top hg_lint
  have hdv := TauCeti.ofReal_integral_sub_integral_indicator_exp_sub_one_le_klDiv
    (μ := P) (ν := P.fst.prod P.snd) hpos hint (hind_eq ▸ hg_int)
  rw [hind_eq, integral_sub hg_int (integrable_const 1), integral_const, probReal_univ,
    smul_eq_mul, one_mul, ← mutualInfo_def] at hdv
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans hdv

/-- Real-valued corollary of `kl_conditional_bound` when `mutualInfo P ≠ ∞`. -/
theorem kl_conditional_bound_toReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (P : Measure (α × β)) [IsProbabilityMeasure P] {g : α → β → ℝ≥0}
    (hg : Measurable (fun p : α × β ↦ g p.1 p.2))
    (hnorm : ∀ b : β, ∫⁻ a : α, (g a b : ℝ≥0∞) ∂P.fst ≤ 1) (hpos : ∀ᵐ x ∂P, 0 < g x.1 x.2)
    (hint : Integrable (fun x : α × β ↦ Real.log (g x.1 x.2)) P)
    (hfin : InformationTheory.mutualInfo P ≠ ∞) :
    ∫ x : α × β, Real.log (g x.1 x.2) ∂P ≤ (InformationTheory.mutualInfo P).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (kl_conditional_bound P hg hnorm hpos hint)

private lemma lintegral_eq_tsum_singleton {γ : Type*} [Countable γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] (μ : Measure γ) (f : γ → ℝ≥0∞) :
    ∫⁻ y, f y ∂μ = ∑' y : γ, μ {y} * f y := by
  rw [← setLIntegral_univ, show (univ : Set γ) = ⋃ y : γ, {y} from (iUnion_of_singleton _).symm,
    lintegral_iUnion (fun _ ↦ measurableSet_singleton _) (fun _ _ h ↦ disjoint_singleton.2 h)]
  exact tsum_congr fun y ↦ by rw [lintegral_singleton, mul_comm]

/-- Mutual information between the sample space and a deterministic countable discrete map equals
the Shannon entropy of the induced pushforward distribution. -/
theorem mutualInfoRV_det_eq_shannonEntropy {Ω γ : Type*} [MeasurableSpace Ω] [Countable γ]
    [MeasurableSpace γ] [MeasurableSingletonClass γ] (A : Ω → γ) (hA : Measurable A)
    (P : Measure Ω) [IsProbabilityMeasure P] : mutualInfoRV id A P = shannonEntropy (P.map A) := by
  let μ : Measure γ := P.map A
  have hidA : Measurable (fun ω : Ω ↦ (ω, A ω)) := measurable_id.prodMk hA
  let ρ : Measure (Ω × γ) := P.map fun ω ↦ (ω, A ω); let S : Set (Ω × γ) := {p | A p.1 = p.2}
  have hS : MeasurableSet S := by
    rw [show S = (fun p : Ω × γ ↦ (A p.1, p.2)) ⁻¹' ⋃ y : γ, ({y} ×ˢ {y} : Set (γ × γ)) by
      ext ⟨ω, y⟩; simp [S, eq_comm]]
    exact ((hA.comp measurable_fst).prodMk measurable_snd)
      (MeasurableSet.iUnion fun y ↦ (measurableSet_singleton y).prod (measurableSet_singleton y))
  let d : Ω × γ → ℝ≥0∞ := S.indicator fun p ↦ (μ {p.2})⁻¹
  have hd : Measurable d :=
    ((Measurable.of_discrete : Measurable fun y : γ ↦ (μ {y})⁻¹).comp measurable_snd).indicator hS
  have hae_pos : ∀ᵐ ω ∂P, μ {A ω} ≠ 0 := ae_iff.2 <| by
    rw [show {ω | ¬μ {A ω} ≠ 0} = ⋃ y : {y : γ // μ {y} = 0}, A ⁻¹' {y.1} by ext; simp]
    exact measure_iUnion_null fun y ↦ by
      rw [← Measure.map_apply hA (measurableSet_singleton y.1)]; exact y.2
  have hρ_eq : ρ = (P.prod μ).withDensity d := by
    ext E hE
    rw [withDensity_apply _ hE, ← lintegral_indicator hE, lintegral_prod _
      (hd.indicator hE).aemeasurable, Measure.map_apply hidA hE,
      ← lintegral_indicator_one (hidA hE)]
    refine lintegral_congr_ae ?_; filter_upwards [hae_pos] with ω hω
    rw [lintegral_eq_tsum_singleton μ fun y ↦ E.indicator d (ω, y), tsum_eq_single (A ω)]
    · by_cases hmem : (ω, A ω) ∈ E <;>
        simp [d, S, hmem, ENNReal.mul_inv_cancel hω (measure_ne_top μ _)]
    · intro y hy; by_cases hmem : (ω, y) ∈ E <;> simp [d, S, hmem, Ne.symm hy]
  rw [mutualInfoRV_def, mutualInfo_def]; change klDiv ρ (ρ.fst.prod ρ.snd) = _
  rw [show ρ.fst = P by simpa [ρ] using Measure.fst_map_prodMk₀ aemeasurable_id hA.aemeasurable,
    show ρ.snd = μ from Measure.snd_map_prodMk₀ aemeasurable_id hA.aemeasurable,
    klDiv_eq_lintegral_klFun_of_ac (hρ_eq ▸ withDensity_absolutelyContinuous _ _),
    lintegral_congr_ae (g := fun p ↦ ENNReal.ofReal (klFun (d p).toReal))
      ((hρ_eq ▸ (P.prod μ).rnDeriv_withDensity hd).mono fun _ hp ↦ by simp [hp]),
    lintegral_prod_symm (fun p : Ω × γ ↦ ENNReal.ofReal (klFun (d p).toReal))
      ((measurable_klFun.comp hd.ennreal_toReal).ennreal_ofReal).aemeasurable,
    lintegral_eq_tsum_singleton μ, shannonEntropy_def]
  refine tsum_congr fun y ↦ ?_
  by_cases hy : μ {y} = 0
  · rw [show P.map A = μ from rfl]; simp [hy, Measure.real]
  · set q : ℝ := μ.real {y}; have hq_pos : 0 < q := ENNReal.toReal_pos hy (measure_ne_top μ _)
    have hq_le : q ≤ 1 := (measureReal_mono (μ := μ) (subset_univ {y})).trans_eq probReal_univ
    have hAy : MeasurableSet (A ⁻¹' {y}) := hA (measurableSet_singleton y)
    have hPAy : P (A ⁻¹' {y}) = ENNReal.ofReal q := by
      rw [← Measure.map_apply hA (measurableSet_singleton y),
        ofReal_measureReal (measure_ne_top μ _)]
    have hPAyc : P (A ⁻¹' {y})ᶜ = ENNReal.ofReal (1 - q) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def,
        probReal_compl_eq_one_sub hAy, measureReal_def,
        ← Measure.map_apply hA (measurableSet_singleton y)]; rfl
    have hklq : klFun q⁻¹ * q = -Real.log q + q - 1 := by
      rw [klFun_apply, Real.log_inv]; field_simp [hq_pos.ne']
    have hinner : ∫⁻ ω, ENNReal.ofReal (klFun (d (ω, y)).toReal) ∂P =
        ENNReal.ofReal (-Real.log q) := by
      rw [← setLIntegral_univ, ← union_compl_self (A ⁻¹' {y}),
        lintegral_union hAy.compl disjoint_compl_right,
        setLIntegral_congr_fun hAy (g := fun _ ↦ ENNReal.ofReal (klFun q⁻¹))
          (fun ω hω ↦ by simp [d, S, show A ω = y from hω, q, Measure.real]),
        setLIntegral_congr_fun hAy.compl (g := fun _ ↦ (1 : ℝ≥0∞))
          (fun ω hω ↦ by simp [d, S, show A ω ≠ y from hω, klFun_zero]),
        setLIntegral_const, setLIntegral_const, hPAy, hPAyc, one_mul,
        ← ENNReal.ofReal_mul (klFun_nonneg (inv_nonneg.2 hq_pos.le)), hklq,
        ← ENNReal.ofReal_add (hklq ▸ mul_nonneg (klFun_nonneg (inv_nonneg.2 hq_pos.le)) hq_pos.le)
          (sub_nonneg.2 hq_le)]
      congr 1; ring
    rw [hinner, ← ENNReal.ofReal_toReal (measure_ne_top μ {y}),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    congr 1; dsimp [q, Measure.real]; rw [Real.negMulLog]; ring

/-- **Shannon's source coding lower bound** in `ℝ≥0∞` for any prefix-free binary code `S` and
probability measure `μ` supported on `S`. -/
theorem shannonEntropy_le_expected_length {S : Set (List Bool)} (hS : IsPrefixFree S)
    (μ : Measure (List Bool)) [IsProbabilityMeasure μ] (hsupp : ∀ p ∉ S, μ {p} = 0) :
    shannonEntropy μ ≤
      ENNReal.ofReal (Real.log 2) * ∑' p : List Bool, μ {p} * (p.length : ℝ≥0∞) := by
  classical
  let w : List Bool → ℝ≥0∞ := S.indicator fun p ↦ (2 : ℝ≥0∞)⁻¹ ^ p.length
  have hpoint : ∀ p : List Bool, ENNReal.ofReal (Real.negMulLog (μ.real {p})) + μ {p} ≤
      ENNReal.ofReal (Real.log 2) * (μ {p} * (p.length : ℝ≥0∞)) + w p := fun p ↦ by
    by_cases hpS : p ∈ S
    · by_cases hμp : μ {p} = 0
      · simp [Measure.real, hμp]
      · have hu_pos : 0 < μ.real {p} := ENNReal.toReal_pos hμp (measure_ne_top μ _)
        have hv_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ p.length := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hv_pos hu_pos)
        rw [Real.log_div hv_pos.ne' hu_pos.ne', Real.log_pow, Real.log_inv] at hlog
        have hof := ENNReal.ofReal_le_ofReal (show Real.negMulLog (μ.real {p}) + μ.real {p} ≤
            Real.log 2 * (μ.real {p} * p.length) + (2 : ℝ)⁻¹ ^ p.length by
          rw [Real.negMulLog]; linarith [mul_le_mul_of_nonneg_left hlog hu_pos.le, show μ.real {p} *
            ((2 : ℝ)⁻¹ ^ p.length / μ.real {p} - 1) = (2 : ℝ)⁻¹ ^ p.length - μ.real {p} by
              field_simp [hu_pos.ne']])
        rw [ENNReal.ofReal_add (Real.negMulLog_nonneg measureReal_nonneg ((measureReal_mono (μ := μ)
            (subset_univ {p})).trans_eq probReal_univ)) hu_pos.le,
          ENNReal.ofReal_add (by positivity) hv_pos.le, ENNReal.ofReal_mul (Real.log_pos
            (by norm_num)).le, ENNReal.ofReal_mul hu_pos.le, ENNReal.ofReal_natCast,
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos zero_lt_two,
          ENNReal.ofReal_ofNat, ofReal_measureReal (measure_ne_top μ _)] at hof
        simpa [w, hpS] using hof
    · simp [Measure.real, hsupp p hpS]
  have hsum := tsum_le_tsum hpoint
  rw [tsum_add, tsum_add, ENNReal.tsum_mul_left, ← shannonEntropy_def] at hsum
  have hprob : ∑' p : List Bool, μ {p} = 1 := by
    simpa using (lintegral_eq_tsum_singleton μ (fun _ ↦ 1)).symm
  have hkraft : ∑' p : List Bool, w p ≤ 1 :=
    (tsum_subtype S fun p : List Bool ↦ (2 : ℝ≥0∞)⁻¹ ^ p.length) ▸
      hS.tsum_ennreal_two_inv_pow_length_le_one
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ((by rw [hprob] :
    shannonEntropy μ + 1 = shannonEntropy μ + ∑' p : List Bool, μ {p}).symm ▸
      hsum.trans (add_le_add_right hkraft _))

/-- Real-valued corollary of `shannonEntropy_le_expected_length` when expected code length is
summable. -/
theorem shannonEntropy_div_log_two_le_expected_length {S : Set (List Bool)} (hS : IsPrefixFree S)
    (μ : Measure (List Bool)) [IsProbabilityMeasure μ] (hsupp : ∀ p ∉ S, μ {p} = 0)
    (hsum : Summable (fun p : List Bool ↦ μ.real {p} * (p.length : ℝ))) :
    (shannonEntropy μ).toReal / Real.log 2 ≤ ∑' p : List Bool, μ.real {p} * (p.length : ℝ) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle := shannonEntropy_le_expected_length hS μ hsupp
  rw [show (∑' p : List Bool, μ {p} * (p.length : ℝ≥0∞)) = ENNReal.ofReal
      (∑' p : List Bool, μ.real {p} * (p.length : ℝ)) by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p ↦ mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
      hsum]
    exact tsum_congr fun p ↦ by rw [ENNReal.ofReal_mul measureReal_nonneg,
      ENNReal.ofReal_natCast, Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)],
    ← ENNReal.ofReal_mul hlog_pos.le] at hle
  exact (div_le_iff₀ hlog_pos).2
    (by rw [mul_comm]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle)

end MutualInfoAndSourceCoding

end Papers.arxiv_2302_07263

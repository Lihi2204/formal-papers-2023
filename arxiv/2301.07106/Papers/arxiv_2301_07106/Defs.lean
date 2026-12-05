module

/- Source paper attribution (adapted work): Tristram de Piro, "Non Oscillatory Functions and A
Fourier Inversion Theorem for Some Functions of Very Moderate Decrease", arXiv:2301.07106
(https://arxiv.org/abs/2301.07106), Copyright © 2023 Tristram de Piro, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5);
this Lean 4 formalization is an AI-generated adaptation without endorsement by the author. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel

/-!
# Core Definitions: Decay, Oscillation, Approximating Sequences, and Analyticity at Infinity

This module formalizes the foundational predicates and Fourier integral transforms for Tristram
de Piro's paper on non-oscillatory functions of very moderate decrease.

## Main declarations

* `IsVeryModerateDecrease`, `isVeryModerateDecrease_def`, and basic decay/integrability API
  (`IsVeryModerateDecrease.continuous`, `IsVeryModerateDecrease.exists_bound`,
  `IsVeryModerateDecrease.tendsto_zero_atTop`, `IsVeryModerateDecrease.tendsto_zero_atBot`,
  `IsVeryModerateDecrease.tendsto_zero_cocompact`, `IsVeryModerateDecrease.bounded`,
  `IsVeryModerateDecrease.memLp_two`, `IsVeryModerateDecrease.memLp_two_ofReal_complex`,
  `isVeryModerateDecrease_zero`, `IsVeryModerateDecrease.neg`, `IsVeryModerateDecrease.add`,
  `IsVeryModerateDecrease.smul`).
* `IsModerateDecrease`, `isModerateDecrease_def`, and integrability/closure API
  (`IsModerateDecrease.continuous`, `IsModerateDecrease.exists_bound`,
  `IsModerateDecrease.isVeryModerateDecrease`, `IsModerateDecrease.integrable`,
  `IsModerateDecrease.integrable_ofReal_complex`, `isModerateDecrease_zero`,
  `IsModerateDecrease.neg`, `IsModerateDecrease.add`, `IsModerateDecrease.smul`).
* `IsPiecewiseMonotoneOn`, `IsNonOscillatory`, `IsOscillatory`, and monotonicity / asymptotic
  sequence API (`isPiecewiseMonotoneOn_def`, `IsPiecewiseMonotoneOn.mono_subset`,
  `IsPiecewiseMonotoneOn.neg`, `isPiecewiseMonotoneOn_const`, `isNonOscillatory_def`,
  `IsNonOscillatory.continuous`, `IsNonOscillatory.neg`,
  `isNonOscillatory_of_isPiecewiseMonotoneOn_univ`, `isNonOscillatory_const`,
  `IsNonOscillatory.exists_tail_monotone`, `isOscillatory_def`, `IsOscillatory.continuous`,
  `strictMono_of_step_pos`, `tendsto_atTop_of_step_pos`, `tendsto_atBot_of_step_pos`).
* `symmTruncFourier`, `HasImproperFourierAt`, `improperFourier`, and their API
  (`symmTruncFourier_def`, `symmTruncFourier_apply`, `symmTruncFourier_zero_fun`,
  `symmTruncFourier_neg_fun`, `symmTruncFourier_add`, `symmTruncFourier_const_smul`,
  `continuous_symmTruncFourier`, `hasImproperFourierAt_def`,
  `HasImproperFourierAt.eq_improperFourier`, `HasImproperFourierAt.unique`,
  `hasImproperFourierAt_bochnerFourier_of_integrable`,
  `improperFourier_eq_bochnerFourier_of_integrable`).
* `IsApproxSeq`, `isApproxSeq_def`, `IsApproxSeqLiteral`, `isApproxSeqLiteral_def`,
  `IsApproxSeq.continuous`, `IsApproxSeq.integrable`, `IsApproxSeq.integrable_ofReal_complex`.
* `IsAnalyticAtInfinity`, `isAnalyticAtInfinity_def`, `IsEventuallyMonotone`,
  `isEventuallyMonotone_def`, `IsNonOscillatory.isEventuallyMonotone`.

## Source correspondence

* `main.tex` (`arXiv:2301.07106`):
  * `\label{decreasenonoscillate}`: `IsVeryModerateDecrease`, `IsModerateDecrease`,
    `IsNonOscillatory`, `IsOscillatory`.
  * `\label{approx}`: `IsApproxSeq`, `IsApproxSeqLiteral`.
  * `\label{analyticinfinity}`: `IsAnalyticAtInfinity`, `IsEventuallyMonotone`.

## Formalization Notes

In `\label{approx}` item `(iv)` (`main.tex`), the upper limit of
the first integral is misprinted as `m` instead of `-m`, and the upper bound of the second
integral repeats `D / m` instead of `E / m` (whereas the proofs in `\label{sequences}` and
`\label{approx1}` integrate over `[-m - 1 / m, -m]` with bound `D / m` and `[m, m + 1 / m]`
with bound `E / m`). Both the repaired definition `IsApproxSeq` (using `1 ≤ m`, `-m`, and
`E > 0`) and the literal definition `IsApproxSeqLiteral` (using `m` and `D`) are provided.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Topology

namespace Papers.arxiv_2301_07106

/-! ### Decay and integrability helpers -/

private lemma integrable_of_continuous_of_bound_div_sq {g : ℝ → ℝ} (hg : Continuous g)
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (hbound : ∀ x : ℝ, R < |x| → |g x| ≤ C / |x| ^ 2) :
    Integrable g := by
  have hint_Icc : IntegrableOn g (Set.Icc (-R) R) volume := hg.continuousOn.integrableOn_Icc
  have hint_compl : IntegrableOn g (Set.Icc (-R) R)ᶜ volume := by
    have hdom : IntegrableOn (fun x : ℝ ↦ (2 * C) * (1 + x ^ 2)⁻¹) (Set.Icc (-R) R)ᶜ volume :=
      (integrable_inv_one_add_sq.const_mul (2 * C)).integrableOn
    refine hdom.mono' hg.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc.compl] with x hx
    have hRx : R < |x| := by
      rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hx | hx
      · exact lt_abs.mpr (Or.inr (by linarith))
      · exact lt_abs.mpr (Or.inl hx)
    have h1x : 1 < |x| := lt_of_le_of_lt hR hRx
    have hx_sq_pos : 0 < x ^ 2 := sq_pos_iff.mpr (abs_pos.mp (zero_lt_one.trans h1x))
    have h1_lt_sq : 1 < x ^ 2 := by
      have : 1 < |x| ^ 2 := one_lt_pow₀ h1x (by norm_num)
      simpa [sq_abs] using this
    have hle : C / |x| ^ 2 ≤ (2 * C) * (1 + x ^ 2)⁻¹ := by
      rw [div_eq_mul_inv, mul_comm (2 : ℝ) C, mul_assoc, sq_abs]
      refine mul_le_mul_of_nonneg_left ?_ hC
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hx_sq_pos (by positivity)]
      linarith [h1_lt_sq]
    exact (Real.norm_eq_abs (g x)).le.trans ((hbound x hRx).trans hle)
  have hunion : Set.Icc (-R) R ∪ (Set.Icc (-R) R)ᶜ = Set.univ := Set.union_compl_self _
  rw [← integrableOn_univ, ← hunion]
  exact hint_Icc.union hint_compl

/-! ### Functions of very moderate and moderate decrease -/

/-- A continuous real function `f : ℝ → ℝ` is of *very moderate decrease* if there exists `C > 0`
such that `|f x| ≤ C / |x|` whenever `1 < |x|`. -/
def IsVeryModerateDecrease (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x|

/-- Definitional characterization of `IsVeryModerateDecrease`. -/
theorem isVeryModerateDecrease_def (f : ℝ → ℝ) :
    IsVeryModerateDecrease f ↔ Continuous f ∧ ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| :=
  Iff.rfl

/-- A function of very moderate decrease is continuous. -/
theorem IsVeryModerateDecrease.continuous {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    Continuous f :=
  hf.1

/-- Extract the asymptotic `C / |x|` decay constant for a function of very moderate decrease. -/
theorem IsVeryModerateDecrease.exists_bound {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| :=
  hf.2

/-- A function of very moderate decrease tends to `0` at `+∞`. -/
theorem IsVeryModerateDecrease.tendsto_zero_atTop {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    Tendsto f atTop (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have h1x : 1 < |x| := lt_of_lt_of_le hx (le_abs_self x)
  have hax : |x| = x := abs_of_pos (zero_lt_one.trans hx)
  simpa [Real.norm_eq_abs, hax] using hbound x h1x

/-- A function of very moderate decrease tends to `0` at `-∞`. -/
theorem IsVeryModerateDecrease.tendsto_zero_atBot {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    Tendsto f atBot (𝓝 0) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_neg_atBot_atTop)
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with x hx
  have hx_neg : x < 0 := by linarith
  have h1x : 1 < |x| := by
    rw [abs_of_neg hx_neg]
    linarith
  have hax : |x| = -x := abs_of_neg hx_neg
  simpa [Real.norm_eq_abs, hax] using hbound x h1x

/-- A function of very moderate decrease tends to `0` along `Filter.cocompact ℝ`. -/
theorem IsVeryModerateDecrease.tendsto_zero_cocompact {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) : Tendsto f (cocompact ℝ) (𝓝 0) := by
  rw [cocompact_eq_atBot_atTop]
  exact hf.tendsto_zero_atBot.sup hf.tendsto_zero_atTop

/-- A function of very moderate decrease is globally bounded on `ℝ`. -/
theorem IsVeryModerateDecrease.bounded {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    ∃ M : ℝ, ∀ x : ℝ, |f x| ≤ M := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.bddAbove_image hf.continuous.abs.continuousOn)
  refine ⟨max M₀ C, fun x ↦ ?_⟩
  by_cases hx : 1 < |x|
  · refine (hbound x hx).trans ?_
    refine le_trans ?_ (le_max_right M₀ C)
    exact div_le_self hC.le hx.le
  · push Not at hx
    have hxIcc : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hx
    exact (hM₀ ⟨x, hxIcc, rfl⟩).trans (le_max_left M₀ C)

/-- A function of very moderate decrease belongs to `L²(ℝ)`. -/
theorem IsVeryModerateDecrease.memLp_two {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    MemLp f 2 := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  have hsq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) := by
    refine integrable_of_continuous_of_bound_div_sq (hf.continuous.norm.pow 2)
      (sq_nonneg C) le_rfl fun x hx ↦ ?_
    have hf_le : |f x| ≤ C / |x| := hbound x hx
    have hsq_le : |f x| ^ 2 ≤ (C / |x|) ^ 2 := by
      gcongr
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (f x)), div_pow] using hsq_le
  exact (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).mpr hsq

/-- Complexifying a function of very moderate decrease yields a function in `L²(ℝ; ℂ)`. -/
theorem IsVeryModerateDecrease.memLp_two_ofReal_complex {f : ℝ → ℝ}
    (hf : IsVeryModerateDecrease f) : MemLp (fun x : ℝ ↦ (f x : ℂ)) 2 := by
  have hcont : Continuous (fun x : ℝ ↦ (f x : ℂ)) := Complex.continuous_ofReal.comp hf.continuous
  have hsq : Integrable (fun x : ℝ ↦ ‖(f x : ℂ)‖ ^ 2) := by
    have hmem := hf.memLp_two
    have h1 := (memLp_two_iff_integrable_sq_norm hf.continuous.aestronglyMeasurable).mp hmem
    simpa [Complex.norm_real] using h1
  exact (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).mpr hsq

/-- The zero function is of very moderate decrease. -/
theorem isVeryModerateDecrease_zero : IsVeryModerateDecrease (0 : ℝ → ℝ) :=
  ⟨continuous_zero, 1, zero_lt_one, fun x hx ↦ by
    simp only [Pi.zero_apply, abs_zero]
    positivity⟩

/-- Negation preserves very moderate decrease. -/
theorem IsVeryModerateDecrease.neg {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) :
    IsVeryModerateDecrease (-f) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  exact ⟨hf.continuous.neg, C, hC, fun x hx ↦ by simpa [abs_neg] using hbound x hx⟩

/-- Addition preserves very moderate decrease. -/
theorem IsVeryModerateDecrease.add {f g : ℝ → ℝ} (hf : IsVeryModerateDecrease f)
    (hg : IsVeryModerateDecrease g) : IsVeryModerateDecrease (f + g) := by
  obtain ⟨C₁, hC₁, hf_bound⟩ := hf.exists_bound
  obtain ⟨C₂, hC₂, hg_bound⟩ := hg.exists_bound
  refine ⟨hf.continuous.add hg.continuous, C₁ + C₂, add_pos hC₁ hC₂, fun x hx ↦ ?_⟩
  calc
    |(f + g) x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
    _ ≤ C₁ / |x| + C₂ / |x| := add_le_add (hf_bound x hx) (hg_bound x hx)
    _ = (C₁ + C₂) / |x| := (add_div C₁ C₂ |x|).symm

/-- Scalar multiplication preserves very moderate decrease. -/
theorem IsVeryModerateDecrease.smul {f : ℝ → ℝ} (hf : IsVeryModerateDecrease f) (c : ℝ) :
    IsVeryModerateDecrease (c • f) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  refine ⟨hf.continuous.const_smul c, (|c| + 1) * C, mul_pos (by positivity) hC, fun x hx ↦ ?_⟩
  have h1 : |c| * |f x| ≤ |c| * (C / |x|) := mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg c)
  have h2 : |c| * (C / |x|) ≤ ((|c| + 1) * C) / |x| := by
    rw [← mul_div_assoc]
    gcongr
    linarith
  simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using h1.trans h2

/-- A continuous real function `f : ℝ → ℝ` is of *moderate decrease* if there exists `C > 0`
such that `|f x| ≤ C / |x| ^ 2` whenever `1 < |x|`. -/
def IsModerateDecrease (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| ^ 2

/-- Definitional characterization of `IsModerateDecrease`. -/
theorem isModerateDecrease_def (f : ℝ → ℝ) :
    IsModerateDecrease f ↔ Continuous f ∧ ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| ^ 2 :=
  Iff.rfl

/-- A function of moderate decrease is continuous. -/
theorem IsModerateDecrease.continuous {f : ℝ → ℝ} (hf : IsModerateDecrease f) : Continuous f :=
  hf.1

/-- Extract the asymptotic `C / |x| ^ 2` decay constant for a function of moderate decrease. -/
theorem IsModerateDecrease.exists_bound {f : ℝ → ℝ} (hf : IsModerateDecrease f) :
    ∃ C > 0, ∀ x : ℝ, 1 < |x| → |f x| ≤ C / |x| ^ 2 :=
  hf.2

/-- Every function of moderate decrease is also of very moderate decrease. -/
theorem IsModerateDecrease.isVeryModerateDecrease {f : ℝ → ℝ} (hf : IsModerateDecrease f) :
    IsVeryModerateDecrease f := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  refine ⟨hf.continuous, C, hC, fun x hx ↦ (hbound x hx).trans ?_⟩
  have hx_pos : 0 < |x| := zero_lt_one.trans hx
  have hle : |x| ≤ |x| ^ 2 := by
    calc
      |x| = |x| * 1 := (mul_one _).symm
      _ ≤ |x| * |x| := mul_le_mul_of_nonneg_left hx.le hx_pos.le
      _ = |x| ^ 2 := (sq |x|).symm
  exact div_le_div_of_nonneg_left hC.le hx_pos hle

/-- Every function of moderate decrease is integrable on `ℝ`. -/
theorem IsModerateDecrease.integrable {f : ℝ → ℝ} (hf : IsModerateDecrease f) :
    Integrable f := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  exact integrable_of_continuous_of_bound_div_sq hf.continuous hC.le le_rfl hbound

/-- Complexifying a function of moderate decrease yields an integrable function `ℝ → ℂ`. -/
theorem IsModerateDecrease.integrable_ofReal_complex {f : ℝ → ℝ} (hf : IsModerateDecrease f) :
    Integrable (fun x : ℝ ↦ (f x : ℂ)) :=
  Complex.ofRealCLM.integrable_comp hf.integrable

/-- The zero function is of moderate decrease. -/
theorem isModerateDecrease_zero : IsModerateDecrease (0 : ℝ → ℝ) :=
  ⟨continuous_zero, 1, zero_lt_one, fun x hx ↦ by
    simp only [Pi.zero_apply, abs_zero]
    positivity⟩

/-- Negation preserves moderate decrease. -/
theorem IsModerateDecrease.neg {f : ℝ → ℝ} (hf : IsModerateDecrease f) :
    IsModerateDecrease (-f) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  exact ⟨hf.continuous.neg, C, hC, fun x hx ↦ by simpa [abs_neg] using hbound x hx⟩

/-- Addition preserves moderate decrease. -/
theorem IsModerateDecrease.add {f g : ℝ → ℝ} (hf : IsModerateDecrease f)
    (hg : IsModerateDecrease g) : IsModerateDecrease (f + g) := by
  obtain ⟨C₁, hC₁, hf_bound⟩ := hf.exists_bound
  obtain ⟨C₂, hC₂, hg_bound⟩ := hg.exists_bound
  refine ⟨hf.continuous.add hg.continuous, C₁ + C₂, add_pos hC₁ hC₂, fun x hx ↦ ?_⟩
  calc
    |(f + g) x| ≤ |f x| + |g x| := abs_add_le (f x) (g x)
    _ ≤ C₁ / |x| ^ 2 + C₂ / |x| ^ 2 := add_le_add (hf_bound x hx) (hg_bound x hx)
    _ = (C₁ + C₂) / |x| ^ 2 := (add_div C₁ C₂ (|x| ^ 2)).symm

/-- Scalar multiplication preserves moderate decrease. -/
theorem IsModerateDecrease.smul {f : ℝ → ℝ} (hf : IsModerateDecrease f) (c : ℝ) :
    IsModerateDecrease (c • f) := by
  obtain ⟨C, hC, hbound⟩ := hf.exists_bound
  refine ⟨hf.continuous.const_smul c, (|c| + 1) * C, mul_pos (by positivity) hC, fun x hx ↦ ?_⟩
  have h1 : |c| * |f x| ≤ |c| * (C / |x| ^ 2) :=
    mul_le_mul_of_nonneg_left (hbound x hx) (abs_nonneg c)
  have h2 : |c| * (C / |x| ^ 2) ≤ ((|c| + 1) * C) / |x| ^ 2 := by
    rw [← mul_div_assoc]
    gcongr
    linarith
  simpa [Pi.smul_apply, smul_eq_mul, abs_mul] using h1.trans h2

/-! ### Piecewise monotonicity, non-oscillation, and oscillation -/

/-- A function `f : ℝ → ℝ` is monotone (either nondecreasing or nonincreasing) on a set `s`. -/
def IsPiecewiseMonotoneOn (f : ℝ → ℝ) (s : Set ℝ) : Prop :=
  MonotoneOn f s ∨ AntitoneOn f s

/-- Definitional characterization of `IsPiecewiseMonotoneOn`. -/
theorem isPiecewiseMonotoneOn_def (f : ℝ → ℝ) (s : Set ℝ) :
    IsPiecewiseMonotoneOn f s ↔ MonotoneOn f s ∨ AntitoneOn f s :=
  Iff.rfl

/-- Restricting to a subset preserves piecewise monotonicity. -/
theorem IsPiecewiseMonotoneOn.mono_subset {f : ℝ → ℝ} {s t : Set ℝ}
    (hf : IsPiecewiseMonotoneOn f t) (hst : s ⊆ t) : IsPiecewiseMonotoneOn f s :=
  hf.imp (fun h ↦ h.mono hst) (fun h ↦ h.mono hst)

/-- Negation preserves piecewise monotonicity on any set. -/
theorem IsPiecewiseMonotoneOn.neg {f : ℝ → ℝ} {s : Set ℝ} (hf : IsPiecewiseMonotoneOn f s) :
    IsPiecewiseMonotoneOn (-f) s :=
  hf.symm.imp (fun h ↦ h.neg) (fun h ↦ h.neg)

/-- Constant functions are piecewise monotone on every set. -/
theorem isPiecewiseMonotoneOn_const (c : ℝ) (s : Set ℝ) :
    IsPiecewiseMonotoneOn (fun _ : ℝ ↦ c) s :=
  Or.inl fun _ _ _ _ _ ↦ le_rfl

/-- A continuous function `f : ℝ → ℝ` is *non-oscillatory* if there exist finitely many points
`y₀ < y₁ < ⋯ < yₙ` partitioning `ℝ` into `(-∞, y₀)`, `(yᵢ, yᵢ₊₁)`, and `(yₙ, ∞)` on each of
which `f` is monotone or antitone. -/
def IsNonOscillatory (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
    ∃ (n : ℕ) (y : Fin (n + 1) → ℝ), StrictMono y ∧
      IsPiecewiseMonotoneOn f (Set.Iio (y 0)) ∧
      (∀ i : Fin n, IsPiecewiseMonotoneOn f (Set.Ioo (y i.castSucc) (y i.succ))) ∧
      IsPiecewiseMonotoneOn f (Set.Ioi (y (Fin.last n)))

/-- Definitional characterization of `IsNonOscillatory`. -/
theorem isNonOscillatory_def (f : ℝ → ℝ) :
    IsNonOscillatory f ↔
      Continuous f ∧
        ∃ (n : ℕ) (y : Fin (n + 1) → ℝ), StrictMono y ∧
          IsPiecewiseMonotoneOn f (Set.Iio (y 0)) ∧
          (∀ i : Fin n, IsPiecewiseMonotoneOn f (Set.Ioo (y i.castSucc) (y i.succ))) ∧
          IsPiecewiseMonotoneOn f (Set.Ioi (y (Fin.last n))) :=
  Iff.rfl

/-- A non-oscillatory function is continuous. -/
theorem IsNonOscillatory.continuous {f : ℝ → ℝ} (hf : IsNonOscillatory f) : Continuous f :=
  hf.1

/-- Negation preserves the non-oscillatory property. -/
theorem IsNonOscillatory.neg {f : ℝ → ℝ} (hf : IsNonOscillatory f) : IsNonOscillatory (-f) := by
  rcases hf with ⟨hc, n, y, hy, h0, hi, hn⟩
  exact ⟨hc.neg, n, y, hy, h0.neg, fun i ↦ (hi i).neg, hn.neg⟩

/-- Any globally monotone or antitone continuous function is non-oscillatory. -/
theorem isNonOscillatory_of_isPiecewiseMonotoneOn_univ {f : ℝ → ℝ} (hc : Continuous f)
    (hm : IsPiecewiseMonotoneOn f Set.univ) : IsNonOscillatory f := by
  refine ⟨hc, 0, fun _ ↦ 0, fun a b hab ↦ ?_,
    hm.mono_subset (Set.subset_univ _), fun i ↦ Fin.elim0 i, hm.mono_subset (Set.subset_univ _)⟩
  rw [Fin.eq_zero a, Fin.eq_zero b] at hab
  exact absurd hab (lt_irrefl _)

/-- Every constant function is non-oscillatory. -/
theorem isNonOscillatory_const (c : ℝ) : IsNonOscillatory (fun _ : ℝ ↦ c) :=
  isNonOscillatory_of_isPiecewiseMonotoneOn_univ continuous_const
    (isPiecewiseMonotoneOn_const c Set.univ)

/-- A non-oscillatory function is monotone or antitone on `[E, ∞)` and `(-∞, -E]` for some
threshold `E ≥ 1`. -/
theorem IsNonOscillatory.exists_tail_monotone {f : ℝ → ℝ} (hf : IsNonOscillatory f) :
    ∃ E : ℝ, 1 ≤ E ∧ IsPiecewiseMonotoneOn f (Set.Ici E) ∧
      IsPiecewiseMonotoneOn f (Set.Iic (-E)) := by
  rcases hf with ⟨_, n, y, _, h0, _, hn⟩
  let E : ℝ := max 1 (max (-(y 0) + 1) (y (Fin.last n) + 1))
  refine ⟨E, le_max_left _ _, ?_, ?_⟩
  · refine hn.mono_subset fun x hx ↦ ?_
    have hyn : y (Fin.last n) < E := by
      have : y (Fin.last n) + 1 ≤ E :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
    exact hyn.trans_le hx
  · refine h0.mono_subset fun x hx ↦ ?_
    have hy0 : -E < y 0 := by
      have : -(y 0) + 1 ≤ E := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    exact lt_of_le_of_lt hx hy0

/-- A continuous function `f : ℝ → ℝ` is *oscillatory* if there is a bi-infinite sequence
`y : ℤ → ℝ` with uniform positive step `δ ≤ y (i + 1) - y i` such that `f` is monotone or
antitone on every open interval `(y i, y (i + 1))`. -/
def IsOscillatory (f : ℝ → ℝ) : Prop :=
  Continuous f ∧
    ∃ (y : ℤ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i : ℤ, δ ≤ y (i + 1) - y i) ∧
      ∀ i : ℤ, IsPiecewiseMonotoneOn f (Set.Ioo (y i) (y (i + 1)))

/-- Definitional characterization of `IsOscillatory`. -/
theorem isOscillatory_def (f : ℝ → ℝ) :
    IsOscillatory f ↔
      Continuous f ∧
        ∃ (y : ℤ → ℝ) (δ : ℝ), 0 < δ ∧ (∀ i : ℤ, δ ≤ y (i + 1) - y i) ∧
          ∀ i : ℤ, IsPiecewiseMonotoneOn f (Set.Ioo (y i) (y (i + 1))) :=
  Iff.rfl

/-- An oscillatory function is continuous. -/
theorem IsOscillatory.continuous {f : ℝ → ℝ} (hf : IsOscillatory f) : Continuous f :=
  hf.1

private lemma add_nat_mul_le_of_step_pos {y : ℤ → ℝ} {δ : ℝ}
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) (i : ℤ) :
    ∀ k : ℕ, y i + (k : ℝ) * δ ≤ y (i + k)
  | 0 => by simp
  | k + 1 => by
    have ih := add_nat_mul_le_of_step_pos hstep i k
    have hs := hstep (i + k)
    push_cast
    rw [show i + ((k : ℤ) + 1) = (i + k) + 1 by omega]
    linarith

/-- Any sequence `y : ℤ → ℝ` with uniform positive step `δ ≤ y (i + 1) - y i` is strictly
increasing. -/
theorem strictMono_of_step_pos {y : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) : StrictMono y := by
  intro i j hij
  have hk : 0 < j - i := sub_pos.mpr hij
  have hbound := add_nat_mul_le_of_step_pos hstep i (j - i).toNat
  have hcast : i + ((j - i).toNat : ℤ) = j := by omega
  have hk_pos : (0 : ℝ) < ((j - i).toNat : ℝ) := by
    exact Nat.cast_pos.mpr (by omega)
  rw [hcast] at hbound
  linarith [mul_pos hk_pos hδ]

/-- Any sequence `y : ℤ → ℝ` with uniform positive step `δ ≤ y (i + 1) - y i` tends to `+∞`
at `+∞`. -/
theorem tendsto_atTop_of_step_pos {y : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) : Tendsto y atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((B - y 0) / δ)
  refine ⟨(N : ℤ), fun i hi ↦ ?_⟩
  have hbound := add_nat_mul_le_of_step_pos hstep 0 i.toNat
  have hi_nn : 0 ≤ i := le_trans (Int.natCast_nonneg N) hi
  have hcast : (0 : ℤ) + (i.toNat : ℤ) = i := by omega
  rw [hcast] at hbound
  have hN_le_i : (N : ℝ) ≤ (i.toNat : ℝ) := by exact_mod_cast (by omega : N ≤ i.toNat)
  have hB : B - y 0 < (i.toNat : ℝ) * δ := by
    calc
      B - y 0 < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      _ ≤ (i.toNat : ℝ) * δ := mul_le_mul_of_nonneg_right hN_le_i hδ.le
  linarith

/-- Any sequence `y : ℤ → ℝ` with uniform positive step `δ ≤ y (i + 1) - y i` tends to `-∞`
at `-∞`. -/
theorem tendsto_atBot_of_step_pos {y : ℤ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hstep : ∀ i : ℤ, δ ≤ y (i + 1) - y i) : Tendsto y atBot atBot := by
  rw [tendsto_atBot_atBot]
  intro B
  obtain ⟨N, hN⟩ := exists_nat_gt ((y 0 - B) / δ)
  refine ⟨-(N : ℤ), fun i hi ↦ ?_⟩
  have hbound := add_nat_mul_le_of_step_pos hstep i (-i).toNat
  have hi_np : i ≤ 0 := le_trans hi (Int.neg_nonpos_of_nonneg (Int.natCast_nonneg N))
  have hcast : i + ((-i).toNat : ℤ) = 0 := by omega
  rw [hcast] at hbound
  have hN_le_ni : (N : ℝ) ≤ ((-i).toNat : ℝ) := by exact_mod_cast (by omega : N ≤ (-i).toNat)
  have hB : y 0 - B < ((-i).toNat : ℝ) * δ := by
    calc
      y 0 - B < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
      _ ≤ ((-i).toNat : ℝ) * δ := mul_le_mul_of_nonneg_right hN_le_ni hδ.le
  linarith

/-! ### Symmetric truncated and improper Fourier transforms -/

/-- Symmetric truncated angular-frequency Fourier integral
`(2π)^{-1/2} ∫_{-r}^{r} e^{-iyk} f(y) dy`. -/
def symmTruncFourier (f : ℝ → ℂ) (r k : ℝ) : ℂ :=
  ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
    ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y

/-- Definitional unfolding of `symmTruncFourier`. -/
theorem symmTruncFourier_def (f : ℝ → ℂ) (r k : ℝ) :
    symmTruncFourier f r k =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y :=
  rfl

/-- Evaluation formula for `symmTruncFourier`. -/
@[simp, grind =]
theorem symmTruncFourier_apply (f : ℝ → ℂ) (r k : ℝ) :
    symmTruncFourier f r k =
      ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
        ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y :=
  rfl

/-- The symmetric truncated Fourier transform of the zero function is zero. -/
@[simp]
theorem symmTruncFourier_zero_fun : symmTruncFourier (0 : ℝ → ℂ) = 0 := by
  ext r k
  simp [symmTruncFourier]

/-- The symmetric truncated Fourier transform commutes with negation of the integrand. -/
theorem symmTruncFourier_neg_fun (f : ℝ → ℂ) (r k : ℝ) :
    symmTruncFourier (-f) r k = -symmTruncFourier f r k := by
  rw [symmTruncFourier_def, symmTruncFourier_def, ← smul_neg, ← intervalIntegral.integral_neg]
  congr 2
  ext y
  simp [mul_neg]

/-- Linearity of `symmTruncFourier` with respect to addition of continuous functions. -/
theorem symmTruncFourier_add {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) (r k : ℝ) :
    symmTruncFourier (f + g) r k = symmTruncFourier f r k + symmTruncFourier g r k := by
  rw [symmTruncFourier_def, symmTruncFourier_def, symmTruncFourier_def, ← smul_add]
  congr 1
  have hfi : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * f y)
      volume (-r) r := by
    refine Continuous.intervalIntegrable ?_ (-r) r
    fun_prop
  have hgi : IntervalIntegrable (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * g y)
      volume (-r) r := by
    refine Continuous.intervalIntegrable ?_ (-r) r
    fun_prop
  rw [← intervalIntegral.integral_add hfi hgi]
  congr 1
  ext y
  simp [mul_add]

/-- Scaling invariance of `symmTruncFourier` under complex scalar multiplication. -/
theorem symmTruncFourier_const_smul (c : ℂ) (f : ℝ → ℂ) (r k : ℝ) :
    symmTruncFourier (c • f) r k = c * symmTruncFourier f r k := by
  rw [symmTruncFourier_def, symmTruncFourier_def]
  have heq : (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * (c • f) y) =
      fun y : ℝ ↦ c • (Complex.exp (-(y * k : ℂ) * Complex.I) * f y) := by
    ext y
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq, intervalIntegral.integral_smul, smul_comm, smul_eq_mul]

/-- For fixed truncation radius `r` and continuous `f : ℝ → ℂ`, `symmTruncFourier f r` is
continuous in the frequency variable `k`. -/
theorem continuous_symmTruncFourier {f : ℝ → ℂ} (hf : Continuous f) (r : ℝ) :
    Continuous (symmTruncFourier f r) := by
  have hcont_int : Continuous (fun k : ℝ ↦
      ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y) := by
    refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ (-r) r
    fun_prop
  change Continuous (fun k : ℝ ↦ ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
    ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y)
  exact hcont_int.const_smul ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)

/-- Predicate expressing that the symmetric improper Fourier integral of `f` at frequency `k`
converges to `L` as the truncation radius tends to `+∞`. -/
def HasImproperFourierAt (f : ℝ → ℂ) (k : ℝ) (L : ℂ) : Prop :=
  Tendsto (fun r : ℝ ↦ symmTruncFourier f r k) atTop (𝓝 L)

/-- Definitional characterization of `HasImproperFourierAt`. -/
theorem hasImproperFourierAt_def (f : ℝ → ℂ) (k : ℝ) (L : ℂ) :
    HasImproperFourierAt f k L ↔
      Tendsto (fun r : ℝ ↦ symmTruncFourier f r k) atTop (𝓝 L) :=
  Iff.rfl

/-- Totalized symmetric improper Fourier transform at frequency `k`. -/
def improperFourier (f : ℝ → ℂ) (k : ℝ) : ℂ :=
  limUnder atTop (fun r : ℝ ↦ symmTruncFourier f r k)

/-- If `symmTruncFourier f r k` converges to `L`, then `L = improperFourier f k`. -/
theorem HasImproperFourierAt.eq_improperFourier {f : ℝ → ℂ} {k : ℝ} {L : ℂ}
    (h : HasImproperFourierAt f k L) : L = improperFourier f k :=
  (h.limUnder_eq).symm

/-- Uniqueness of the improper Fourier limit at a given frequency. -/
theorem HasImproperFourierAt.unique {f : ℝ → ℂ} {k : ℝ} {L₁ L₂ : ℂ}
    (h₁ : HasImproperFourierAt f k L₁) (h₂ : HasImproperFourierAt f k L₂) : L₁ = L₂ :=
  tendsto_nhds_unique h₁ h₂

/-- For any integrable function `f : ℝ → ℂ`, its symmetric truncated Fourier integrals converge
everywhere to `MeasureTheory.bochnerFourier f k`. -/
theorem hasImproperFourierAt_bochnerFourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) :
    ∀ k : ℝ, HasImproperFourierAt f k (MeasureTheory.bochnerFourier f k) := by
  intro k
  have hg : Integrable (fun y : ℝ ↦ Complex.exp (-(y * k : ℂ) * Complex.I) * f y) := by
    refine hf.bdd_mul (c := 1) ?_ (.of_forall fun y ↦ ?_)
    · exact Continuous.aestronglyMeasurable (by fun_prop)
    · have hnorm : ‖Complex.exp (-(y * k : ℂ) * Complex.I)‖ = 1 := by
        rw [show -(y * k : ℂ) * Complex.I = (((-(y * k) : ℝ) : ℂ) * Complex.I) by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      exact hnorm.le
  have htend : Tendsto (fun r : ℝ ↦ ∫ y in (-r)..r, Complex.exp (-(y * k : ℂ) * Complex.I) * f y)
      atTop (𝓝 (∫ y : ℝ, Complex.exp (-(y * k : ℂ) * Complex.I) * f y)) :=
    intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id
  have hsmul := htend.const_smul ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ)
  have hboch : ((2 * Real.pi) ^ (-(1 / 2 : ℝ)) : ℝ) •
      (∫ y : ℝ, Complex.exp (-(y * k : ℂ) * Complex.I) * f y) =
      MeasureTheory.bochnerFourier f k := by
    rw [MeasureTheory.bochnerFourier_def, Module.finrank_self]
    congr 1
    · norm_num
    · refine integral_congr_ae (.of_forall fun y ↦ ?_)
      simp [RCLike.inner_apply, smul_eq_mul, mul_comm]
  simpa only [HasImproperFourierAt, symmTruncFourier_def, hboch] using hsmul

/-- For any integrable function `f : ℝ → ℂ`, `improperFourier f k` equals
`MeasureTheory.bochnerFourier f k` for every `k : ℝ`. -/
theorem improperFourier_eq_bochnerFourier_of_integrable {f : ℝ → ℂ} (hf : Integrable f) (k : ℝ) :
    improperFourier f k = MeasureTheory.bochnerFourier f k :=
  (hasImproperFourierAt_bochnerFourier_of_integrable hf k).eq_improperFourier.symm

/-! ### Approximating sequences -/

/-- Repaired definition of an *approximating sequence* `seq : ℕ → ℝ → ℝ` for `f : ℝ → ℝ`:
for every `m ≥ 1`, `seq m` is `C²`, agrees with `f` on `[-m, m]`, decays uniformly as `C / |x|²`
for `|x| > m + 1 / m`, and has transition-strip `L¹` bounds `≤ D / m` on `[-m - 1 / m, -m]` and
`≤ E / m` on `[m, m + 1 / m]`. -/
def IsApproxSeq (f : ℝ → ℝ) (seq : ℕ → ℝ → ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → ContDiff ℝ 2 (seq m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (-(m : ℝ)) m, seq m x = f x) ∧
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, (m : ℝ) + 1 / (m : ℝ) < |x| →
      |seq m x| ≤ C / |x| ^ 2) ∧
    (∃ D > 0, ∃ E > 0, ∀ m : ℕ, 1 ≤ m →
      (∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(-(m : ℝ)), |seq m x|) ≤ D / (m : ℝ) ∧
      (∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |seq m x|) ≤ E / (m : ℝ))

/-- Definitional characterization of `IsApproxSeq`. -/
theorem isApproxSeq_def (f : ℝ → ℝ) (seq : ℕ → ℝ → ℝ) :
    IsApproxSeq f seq ↔
      (∀ m : ℕ, 1 ≤ m → ContDiff ℝ 2 (seq m)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (-(m : ℝ)) m, seq m x = f x) ∧
        (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, (m : ℝ) + 1 / (m : ℝ) < |x| →
          |seq m x| ≤ C / |x| ^ 2) ∧
        (∃ D > 0, ∃ E > 0, ∀ m : ℕ, 1 ≤ m →
          (∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(-(m : ℝ)), |seq m x|) ≤ D / (m : ℝ) ∧
          (∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |seq m x|) ≤ E / (m : ℝ)) :=
  Iff.rfl

/-- Literal transcription of the approximating-sequence requirements from the source definition,
retaining the upper limit `m` on the first integral and the repeated bound `D / m` on the second
integral in item `(iv)`. -/
def IsApproxSeqLiteral (f : ℝ → ℝ) (seq : ℕ → ℝ → ℝ) : Prop :=
  (∀ m : ℕ, 1 ≤ m → ContDiff ℝ 2 (seq m)) ∧
    (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (-(m : ℝ)) m, seq m x = f x) ∧
    (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, (m : ℝ) + 1 / (m : ℝ) < |x| →
      |seq m x| ≤ C / |x| ^ 2) ∧
    (∃ D > 0, ∃ E > 0, ∀ m : ℕ, 1 ≤ m →
      (∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(m : ℝ), |seq m x|) ≤ D / (m : ℝ) ∧
      (∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |seq m x|) ≤ D / (m : ℝ))

/-- Definitional characterization of `IsApproxSeqLiteral`. -/
theorem isApproxSeqLiteral_def (f : ℝ → ℝ) (seq : ℕ → ℝ → ℝ) :
    IsApproxSeqLiteral f seq ↔
      (∀ m : ℕ, 1 ≤ m → ContDiff ℝ 2 (seq m)) ∧
        (∀ m : ℕ, 1 ≤ m → ∀ x ∈ Set.Icc (-(m : ℝ)) m, seq m x = f x) ∧
        (∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ x : ℝ, (m : ℝ) + 1 / (m : ℝ) < |x| →
          |seq m x| ≤ C / |x| ^ 2) ∧
        (∃ D > 0, ∃ E > 0, ∀ m : ℕ, 1 ≤ m →
          (∫ x in (-(m : ℝ) - 1 / (m : ℝ))..(m : ℝ), |seq m x|) ≤ D / (m : ℝ) ∧
          (∫ x in (m : ℝ)..((m : ℝ) + 1 / (m : ℝ)), |seq m x|) ≤ D / (m : ℝ)) :=
  Iff.rfl

/-- Each term `seq m` (`1 ≤ m`) of an approximating sequence is continuous. -/
theorem IsApproxSeq.continuous {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ} (h : IsApproxSeq f seq)
    {m : ℕ} (hm : 1 ≤ m) : Continuous (seq m) :=
  (h.1 m hm).continuous

/-- Each term `seq m` (`1 ≤ m`) of an approximating sequence is integrable on `ℝ`. -/
theorem IsApproxSeq.integrable {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ} (h : IsApproxSeq f seq)
    {m : ℕ} (hm : 1 ≤ m) : Integrable (seq m) := by
  obtain ⟨hcont, _, ⟨C, hC, hbound⟩, _⟩ := h
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hR : 1 ≤ (m : ℝ) + 1 / (m : ℝ) := by
    have : 0 ≤ 1 / (m : ℝ) := by positivity
    linarith
  exact integrable_of_continuous_of_bound_div_sq (hcont m hm).continuous hC.le hR (hbound m hm)

/-- Complexifying each term `seq m` (`1 ≤ m`) of an approximating sequence yields an integrable
function `ℝ → ℂ`. -/
theorem IsApproxSeq.integrable_ofReal_complex {f : ℝ → ℝ} {seq : ℕ → ℝ → ℝ}
    (h : IsApproxSeq f seq) {m : ℕ} (hm : 1 ≤ m) : Integrable (fun x : ℝ ↦ (seq m x : ℂ)) :=
  Complex.ofRealCLM.integrable_comp (h.integrable hm)

/-! ### Analyticity at infinity and eventual monotonicity -/

/-- A function `f : ℝ → ℝ` is *analytic at infinity* if `x ↦ f (x⁻¹)` agrees on a punctured
neighborhood `{0 < |x| < ε}` with a function `g` analytic on `Metric.ball 0 ε`. -/
def IsAnalyticAtInfinity (f : ℝ → ℝ) : Prop :=
  ∃ (g : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ AnalyticOnNhd ℝ g (Metric.ball 0 ε) ∧
    ∀ x : ℝ, 0 < |x| → |x| < ε → f x⁻¹ = g x

/-- Definitional characterization of `IsAnalyticAtInfinity`. -/
theorem isAnalyticAtInfinity_def (f : ℝ → ℝ) :
    IsAnalyticAtInfinity f ↔
      ∃ (g : ℝ → ℝ) (ε : ℝ), 0 < ε ∧ AnalyticOnNhd ℝ g (Metric.ball 0 ε) ∧
        ∀ x : ℝ, 0 < |x| → |x| < ε → f x⁻¹ = g x :=
  Iff.rfl

/-- A function `f : ℝ → ℝ` is *eventually monotone* if there exists `y₀ > 0` such that `f` is
monotone or antitone on both `(-∞, -y₀)` and `(y₀, ∞)`. -/
def IsEventuallyMonotone (f : ℝ → ℝ) : Prop :=
  ∃ y₀ > 0, IsPiecewiseMonotoneOn f (Set.Iio (-y₀)) ∧ IsPiecewiseMonotoneOn f (Set.Ioi y₀)

/-- Definitional characterization of `IsEventuallyMonotone`. -/
theorem isEventuallyMonotone_def (f : ℝ → ℝ) :
    IsEventuallyMonotone f ↔
      ∃ y₀ > 0, IsPiecewiseMonotoneOn f (Set.Iio (-y₀)) ∧ IsPiecewiseMonotoneOn f (Set.Ioi y₀) :=
  Iff.rfl

/-- Every non-oscillatory function is eventually monotone. -/
theorem IsNonOscillatory.isEventuallyMonotone {f : ℝ → ℝ} (hf : IsNonOscillatory f) :
    IsEventuallyMonotone f := by
  rcases hf with ⟨_, n, y, _, h0, _, hn⟩
  refine ⟨max 1 (max (-(y 0)) (y (Fin.last n))), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    ?_, ?_⟩
  · refine h0.mono_subset fun x hx ↦ ?_
    have hy0 : -(max 1 (max (-(y 0)) (y (Fin.last n)))) ≤ y 0 := by
      have : -(y 0) ≤ max 1 (max (-(y 0)) (y (Fin.last n))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      linarith
    exact lt_of_lt_of_le hx hy0
  · refine hn.mono_subset fun x hx ↦ ?_
    have hyn : y (Fin.last n) ≤ max 1 (max (-(y 0)) (y (Fin.last n))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact hyn.trans_lt hx

end Papers.arxiv_2301_07106

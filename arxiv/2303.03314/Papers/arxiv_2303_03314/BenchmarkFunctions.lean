module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Efficiency of the
   Multisection Method", arXiv:2303.03314, https://arxiv.org/abs/2303.03314v1, DOI:
   https://doi.org/10.1016/j.jcmds.2024.100106. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.Multisection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Table 1 Benchmark Functions and Convergence (`arXiv:2303.03314`)

This module formalizes the six nonlinear benchmark problems from Section 4, Table 1 of
J. S. C. Prentice, *Efficiency of the Multisection Method*
(`N_Section_efficiency_arXiv.tex`, `arXiv:2303.03314v1`,
lines 237–256) in namespace `Papers.arxiv_2303_03314`, proved under standard Lean axioms.

For each benchmark function, we establish continuity on the bracketing interval, a strict endpoint
sign change, location and uniqueness of the root, and convergence of the $N$-section midpoint
method for all integers $N \ge 2$:

* `Papers.arxiv_2303_03314.benchSinCos`, `Papers.arxiv_2303_03314.benchSinCos_spec`
  ($\sin x - \cos x$ on $[0, \pi / 2]$, unique root $\pi / 4$; lines 237–243).
* `Papers.arxiv_2303_03314.benchExpSub`, `Papers.arxiv_2303_03314.benchExpSub_spec`
  ($e^x - 2 - x$ on $[1, 4]$, strictly monotone unique root in $(1, 4)$; lines 244–245).
* `Papers.arxiv_2303_03314.benchSqSubEight`, `Papers.arxiv_2303_03314.benchSqSubEight_spec`
  ($x^2 - 8$ on $[-5, -2]$, unique root $-2 \sqrt{2}$; lines 246–247).
* `Papers.arxiv_2303_03314.benchRecipTenSub`, `Papers.arxiv_2303_03314.benchRecipTenSub_spec`
  ($\frac{1}{10 - x} - \frac{1}{4}$ on $[-2, 7]$, unique root $6$; lines 248–249).
* `Papers.arxiv_2303_03314.benchExpNegSin`, `Papers.arxiv_2303_03314.benchExpNegSin_spec`
  ($e^{-x} \sin x$ on $[-8, -5]$, unique root $-2 \pi$; lines 250–251).
* `Papers.arxiv_2303_03314.benchLogSqSubSeven`,
  `Papers.arxiv_2303_03314.benchLogSqSubSeven_spec`
  ($\ln(x^2) - 7$ on $[20, 40]$, unique root $e^{7/2}$; lines 252–256).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2303_03314

open Filter Set PaperLib
open scoped Topology

/-! ### Benchmark functions, unique roots, and N-section convergence -/

/-- First benchmark test function: $f_1(x) = \sin x - \cos x$. -/
noncomputable def benchSinCos (x : ℝ) : ℝ :=
  Real.sin x - Real.cos x

/-- Definitional unfolding of `benchSinCos`. -/
theorem benchSinCos_def : benchSinCos = fun x ↦ Real.sin x - Real.cos x := by
  rfl

/-- Pointwise evaluation of `benchSinCos`. -/
@[simp, grind =]
theorem benchSinCos_apply (x : ℝ) : benchSinCos x = Real.sin x - Real.cos x := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchSinCos` on
`[0, π / 2]` to its unique root `π / 4`. -/
theorem benchSinCos_spec :
    ContinuousOn benchSinCos (Set.Icc 0 (Real.pi / 2)) ∧
      (0 : ℝ) < Real.pi / 2 ∧
      benchSinCos 0 * benchSinCos (Real.pi / 2) < 0 ∧
      Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) ∧
      (∀ q ∈ Set.Icc 0 (Real.pi / 2), benchSinCos q = 0 ↔ q = Real.pi / 4) ∧
      (∀ N : ℕ, 2 ≤ N →
        Tendsto (NumericalAnalysis.multisectionMidpoint benchSinCos N 0 (Real.pi / 2))
          atTop (𝓝 (Real.pi / 4))) := by
  have hcont : ContinuousOn benchSinCos (Set.Icc 0 (Real.pi / 2)) :=
    (Real.continuous_sin.sub Real.continuous_cos).continuousOn
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmono : StrictMonoOn benchSinCos (Set.Icc 0 (Real.pi / 2)) := by
    intro x hx y hy hxy
    have hsub1 : Set.Icc (0 : ℝ) (Real.pi / 2) ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro t ht
      exact ⟨by linarith [ht.1], ht.2⟩
    have hsub2 : Set.Icc (0 : ℝ) (Real.pi / 2) ⊆ Set.Icc 0 Real.pi := by
      intro t ht
      exact ⟨ht.1, by linarith [ht.2]⟩
    have hsin := Real.strictMonoOn_sin (hsub1 hx) (hsub1 hy) hxy
    have hcos := Real.strictAntiOn_cos (hsub2 hx) (hsub2 hy) hxy
    rw [benchSinCos_apply, benchSinCos_apply]
    linarith
  have hsign : benchSinCos 0 * benchSinCos (Real.pi / 2) < 0 := by
    rw [benchSinCos_apply, benchSinCos_apply, Real.sin_zero, Real.cos_zero,
      Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  have hroot_mem : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith⟩
  have hroot_eq : benchSinCos (Real.pi / 4) = 0 := by
    rw [benchSinCos_apply, Real.sin_pi_div_four, Real.cos_pi_div_four, sub_self]
  have huniq : ∀ q ∈ Set.Icc 0 (Real.pi / 2), benchSinCos q = 0 ↔ q = Real.pi / 4 := by
    intro q hq
    constructor
    · intro hfq
      rcases lt_trichotomy q (Real.pi / 4) with hlt | rfl | hgt
      · have h := hmono hq ⟨hroot_mem.1.le, hroot_mem.2.le⟩ hlt
        linarith
      · rfl
      · have h := hmono ⟨hroot_mem.1.le, hroot_mem.2.le⟩ hq hgt
        linarith
    · rintro rfl
      exact hroot_eq
  refine ⟨hcont, by positivity, hsign, hroot_mem, huniq, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by positivity) hN hsign.le fun q hq hfq ↦ (huniq q hq).mp hfq

/-- Second benchmark test function: $f_2(x) = e^x - 2 - x$. -/
noncomputable def benchExpSub (x : ℝ) : ℝ :=
  Real.exp x - 2 - x

/-- Definitional unfolding of `benchExpSub`. -/
theorem benchExpSub_def : benchExpSub = fun x ↦ Real.exp x - 2 - x := by
  rfl

/-- Pointwise evaluation of `benchExpSub`. -/
@[simp, grind =]
theorem benchExpSub_apply (x : ℝ) : benchExpSub x = Real.exp x - 2 - x := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchExpSub` on `[1, 4]`
to its unique root in `(1, 4)`. -/
theorem benchExpSub_spec :
    ContinuousOn benchExpSub (Set.Icc 1 4) ∧
      StrictMonoOn benchExpSub (Set.Icc 1 4) ∧
      benchExpSub 1 * benchExpSub 4 < 0 ∧
      (∃! r ∈ Set.Icc (1 : ℝ) 4, benchExpSub r = 0) ∧
      (∀ r ∈ Set.Icc (1 : ℝ) 4, benchExpSub r = 0 →
        r ∈ Set.Ioo (1 : ℝ) 4 ∧
          ∀ N : ℕ, 2 ≤ N →
            Tendsto (NumericalAnalysis.multisectionMidpoint benchExpSub N 1 4) atTop (𝓝 r)) := by
  have hcont : ContinuousOn benchExpSub (Set.Icc 1 4) :=
    ((Real.continuous_exp.sub continuous_const).sub continuous_id).continuousOn
  have hmono : StrictMonoOn benchExpSub (Set.Icc 1 4) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 1 4) hcont fun y hy ↦ ?_
    rw [interior_Icc] at hy
    have hd : HasDerivAt benchExpSub (Real.exp y - 1) y := by
      convert ((Real.hasDerivAt_exp y).sub_const (2 : ℝ)).sub (hasDerivAt_id' y) using 1
      ext x
      simp [benchExpSub_apply]
    rw [hd.deriv]
    have hexp1 : 1 < Real.exp y := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr (by linarith [hy.1])
    linarith
  have hf1 : benchExpSub 1 < 0 := by
    rw [benchExpSub_apply]
    linarith [Real.exp_one_lt_d9]
  have hf4 : 0 < benchExpSub 4 := by
    have hexp4 : (16 : ℝ) < Real.exp 4 := by
      have h2 : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
      have hpow : (2 : ℝ) ^ (4 : ℕ) < Real.exp 1 ^ (4 : ℕ) :=
        pow_lt_pow_left₀ h2 zero_le_two (by norm_num)
      have heq : Real.exp 4 = Real.exp 1 ^ (4 : ℕ) := by
        rw [← Real.exp_nat_mul]
        ring_nf
      linarith [show (2 : ℝ) ^ (4 : ℕ) = 16 by norm_num]
    rw [benchExpSub_apply]
    linarith
  have hsign : benchExpSub 1 * benchExpSub 4 < 0 := mul_neg_of_neg_of_pos hf1 hf4
  have hex_root : ∃ r ∈ Set.Icc (1 : ℝ) 4, benchExpSub r = 0 := by
    refine intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 4) hcont ⟨hf1.le, hf4.le⟩
  obtain ⟨r0, hr0_mem, hr0_eq⟩ := hex_root
  have huniq : ∀ q ∈ Set.Icc (1 : ℝ) 4, benchExpSub q = 0 → q = r0 := by
    intro q hq hfq
    rcases lt_trichotomy q r0 with hlt | rfl | hgt
    · linarith [hmono hq hr0_mem hlt]
    · rfl
    · linarith [hmono hr0_mem hq hgt]
  refine ⟨hcont, hmono, hsign, ⟨r0, ⟨hr0_mem, hr0_eq⟩, fun q ⟨hq, hfq⟩ ↦ huniq q hq hfq⟩,
    fun r hr hfr ↦ ?_⟩
  have hr_ne1 : r ≠ 1 := fun heq ↦ by rw [heq] at hfr; exact hf1.ne hfr
  have hr_ne4 : r ≠ 4 := fun heq ↦ by rw [heq] at hfr; exact hf4.ne' hfr
  refine ⟨⟨lt_of_le_of_ne hr.1 hr_ne1.symm, lt_of_le_of_ne hr.2 hr_ne4⟩, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by norm_num) hN hsign.le fun q hq hfq ↦ by
      rw [huniq q hq hfq, huniq r hr hfr]

/-- Third benchmark test function: $f_3(x) = x^2 - 8$. -/
def benchSqSubEight (x : ℝ) : ℝ :=
  x ^ 2 - 8

/-- Definitional unfolding of `benchSqSubEight`. -/
theorem benchSqSubEight_def : benchSqSubEight = fun x ↦ x ^ 2 - 8 := by
  rfl

/-- Pointwise evaluation of `benchSqSubEight`. -/
@[simp, grind =]
theorem benchSqSubEight_apply (x : ℝ) : benchSqSubEight x = x ^ 2 - 8 := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchSqSubEight` on
`[-5, -2]` to its unique root `-2 * Real.sqrt 2`. -/
theorem benchSqSubEight_spec :
    ContinuousOn benchSqSubEight (Set.Icc (-5) (-2)) ∧
      benchSqSubEight (-5) * benchSqSubEight (-2) < 0 ∧
      -2 * Real.sqrt 2 ∈ Set.Ioo (-5) (-2) ∧
      (∀ q ∈ Set.Icc (-5) (-2), benchSqSubEight q = 0 ↔ q = -2 * Real.sqrt 2) ∧
      (∀ N : ℕ, 2 ≤ N →
        Tendsto (NumericalAnalysis.multisectionMidpoint benchSqSubEight N (-5) (-2))
          atTop (𝓝 (-2 * Real.sqrt 2))) := by
  have hcont : ContinuousOn benchSqSubEight (Set.Icc (-5) (-2)) := by
    have hc : Continuous benchSqSubEight := (continuous_pow 2).sub continuous_const
    exact hc.continuousOn
  have hsign : benchSqSubEight (-5) * benchSqSubEight (-2) < 0 := by
    rw [benchSqSubEight_apply, benchSqSubEight_apply]
    norm_num
  have hsq2 : (2 : ℝ) * Real.sqrt 2 ∈ Set.Ioo 2 5 := by
    have hlo : (1 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt zero_le_one).mpr (by norm_num)
    have hhi : Real.sqrt 2 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    exact ⟨by linarith, by linarith⟩
  have hroot_mem : -2 * Real.sqrt 2 ∈ Set.Ioo (-5 : ℝ) (-2) :=
    ⟨by linarith [hsq2.2], by linarith [hsq2.1]⟩
  have hroot_sq : (-2 * Real.sqrt 2) ^ 2 = 8 := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    nlinarith
  have huniq : ∀ q ∈ Set.Icc (-5 : ℝ) (-2), benchSqSubEight q = 0 ↔ q = -2 * Real.sqrt 2 := by
    intro q hq
    constructor
    · intro hfq
      rw [benchSqSubEight_apply] at hfq
      have hdiff : (q - (-2 * Real.sqrt 2)) * (q + (-2 * Real.sqrt 2)) = 0 := by
        linarith
      have hneg : q + (-2 * Real.sqrt 2) < 0 := by linarith [hq.2, hroot_mem.2]
      rcases mul_eq_zero.mp hdiff with h1 | h2
      · linarith
      · exact False.elim (hneg.ne h2)
    · rintro rfl
      rw [benchSqSubEight_apply, hroot_sq, sub_self]
  refine ⟨hcont, hsign, hroot_mem, huniq, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by norm_num) hN hsign.le fun q hq hfq ↦ (huniq q hq).mp hfq

/-- Fourth benchmark test function: $f_4(x) = \frac{1}{10 - x} - \frac{1}{4}$. -/
noncomputable def benchRecipTenSub (x : ℝ) : ℝ :=
  1 / (10 - x) - 1 / 4

/-- Definitional unfolding of `benchRecipTenSub`. -/
theorem benchRecipTenSub_def : benchRecipTenSub = fun x ↦ 1 / (10 - x) - 1 / 4 := by
  rfl

/-- Pointwise evaluation of `benchRecipTenSub`. -/
@[simp, grind =]
theorem benchRecipTenSub_apply (x : ℝ) : benchRecipTenSub x = 1 / (10 - x) - 1 / 4 := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchRecipTenSub` on
`[-2, 7]` to its unique root `6`. -/
theorem benchRecipTenSub_spec :
    ContinuousOn benchRecipTenSub (Set.Icc (-2) 7) ∧
      benchRecipTenSub (-2) * benchRecipTenSub 7 < 0 ∧
      (6 : ℝ) ∈ Set.Ioo (-2) 7 ∧
      (∀ q ∈ Set.Icc (-2) 7, benchRecipTenSub q = 0 ↔ q = 6) ∧
      (∀ N : ℕ, 2 ≤ N →
        Tendsto (NumericalAnalysis.multisectionMidpoint benchRecipTenSub N (-2) 7)
          atTop (𝓝 6)) := by
  have hcont : ContinuousOn benchRecipTenSub (Set.Icc (-2) 7) := by
    refine (continuousOn_const.div (continuous_const.sub continuous_id).continuousOn ?_).sub
      continuousOn_const
    intro x hx
    change (10 : ℝ) - x ≠ 0
    linarith [hx.2]
  have hsign : benchRecipTenSub (-2) * benchRecipTenSub 7 < 0 := by
    rw [benchRecipTenSub_apply, benchRecipTenSub_apply]
    norm_num
  have huniq : ∀ q ∈ Set.Icc (-2 : ℝ) 7, benchRecipTenSub q = 0 ↔ q = 6 := by
    intro q hq
    have hden : (10 - q) ≠ 0 := by linarith [hq.2]
    rw [benchRecipTenSub_apply, sub_eq_zero, div_eq_div_iff hden (by norm_num)]
    constructor <;> intro h <;> linarith
  refine ⟨hcont, hsign, by norm_num, huniq, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by norm_num) hN hsign.le fun q hq hfq ↦ (huniq q hq).mp hfq

/-- Fifth benchmark test function: $f_5(x) = e^{-x} \sin x$. -/
noncomputable def benchExpNegSin (x : ℝ) : ℝ :=
  Real.exp (-x) * Real.sin x

/-- Definitional unfolding of `benchExpNegSin`. -/
theorem benchExpNegSin_def : benchExpNegSin = fun x ↦ Real.exp (-x) * Real.sin x := by
  rfl

/-- Pointwise evaluation of `benchExpNegSin`. -/
@[simp, grind =]
theorem benchExpNegSin_apply (x : ℝ) : benchExpNegSin x = Real.exp (-x) * Real.sin x := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchExpNegSin` on
`[-8, -5]` to its unique root `-2 * Real.pi`. -/
theorem benchExpNegSin_spec :
    ContinuousOn benchExpNegSin (Set.Icc (-8) (-5)) ∧
      benchExpNegSin (-8) * benchExpNegSin (-5) < 0 ∧
      -2 * Real.pi ∈ Set.Ioo (-8) (-5) ∧
      (∀ q ∈ Set.Icc (-8) (-5), benchExpNegSin q = 0 ↔ q = -2 * Real.pi) ∧
      (∀ N : ℕ, 2 ≤ N →
        Tendsto (NumericalAnalysis.multisectionMidpoint benchExpNegSin N (-8) (-5))
          atTop (𝓝 (-2 * Real.pi))) := by
  have hcont : ContinuousOn benchExpNegSin (Set.Icc (-8) (-5)) :=
    ((Real.continuous_exp.comp continuous_neg).mul Real.continuous_sin).continuousOn
  have hpi_lo : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_hi : Real.pi < 3.15 := Real.pi_lt_d2
  have hsin_neg8 : Real.sin (-8) < 0 := by
    have hmem_pos : 0 < 8 - 2 * Real.pi := by linarith
    have hmem_lt : 8 - 2 * Real.pi < Real.pi := by linarith
    have hsin_pos : 0 < Real.sin (8 - 2 * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi hmem_pos hmem_lt
    have heq : Real.sin (8 - 2 * Real.pi) = Real.sin 8 := by
      rw [Real.sin_sub_two_pi]
    rw [Real.sin_neg, ← heq]
    linarith
  have hsin_neg5 : 0 < Real.sin (-5) := by
    have hmem_pos : 0 < 2 * Real.pi - 5 := by linarith
    have hmem_lt : 2 * Real.pi - 5 < Real.pi := by linarith
    have hsin_pos : 0 < Real.sin (2 * Real.pi - 5) :=
      Real.sin_pos_of_pos_of_lt_pi hmem_pos hmem_lt
    have heq : Real.sin (2 * Real.pi - 5) = Real.sin (-5) := by
      rw [Real.sin_two_pi_sub, Real.sin_neg]
    rwa [← heq]
  have hf_neg8 : benchExpNegSin (-8) < 0 := by
    rw [benchExpNegSin_apply]
    exact mul_neg_of_pos_of_neg (Real.exp_pos _) hsin_neg8
  have hf_neg5 : 0 < benchExpNegSin (-5) := by
    rw [benchExpNegSin_apply]
    exact mul_pos (Real.exp_pos _) hsin_neg5
  have hsign : benchExpNegSin (-8) * benchExpNegSin (-5) < 0 :=
    mul_neg_of_neg_of_pos hf_neg8 hf_neg5
  have hroot_mem : -2 * Real.pi ∈ Set.Ioo (-8 : ℝ) (-5) := ⟨by linarith, by linarith⟩
  have huniq : ∀ q ∈ Set.Icc (-8 : ℝ) (-5), benchExpNegSin q = 0 ↔ q = -2 * Real.pi := by
    intro q hq
    constructor
    · intro hfq
      rw [benchExpNegSin_apply, mul_eq_zero] at hfq
      rcases hfq with hexp | hsin
      · exact False.elim ((Real.exp_pos (-q)).ne' hexp)
      · have hper : Real.sin (q + 2 * Real.pi) = 0 := by
          rw [Real.sin_add_two_pi]
          exact hsin
        obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hper
        have hlo : -Real.pi < (k : ℝ) * Real.pi := by linarith [hq.1]
        have hhi : (k : ℝ) * Real.pi < Real.pi := by linarith [hq.2]
        have hk_lo : (-1 : ℝ) < k := by nlinarith
        have hk_hi : (k : ℝ) < 1 := by nlinarith
        have hk_int_lo : (-1 : ℤ) < k := by exact_mod_cast hk_lo
        have hk_int_hi : k < (1 : ℤ) := by exact_mod_cast hk_hi
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [Int.cast_zero, zero_mul] at hk
        linarith
    · rintro rfl
      rw [benchExpNegSin_apply, show -(-2 * Real.pi) = 2 * Real.pi by ring]
      simp [Real.sin_neg, Real.sin_two_pi]
  refine ⟨hcont, hsign, hroot_mem, huniq, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by norm_num) hN hsign.le fun q hq hfq ↦ (huniq q hq).mp hfq

/-- Sixth benchmark test function: $f_6(x) = \ln(x^2) - 7$. -/
noncomputable def benchLogSqSubSeven (x : ℝ) : ℝ :=
  Real.log (x ^ 2) - 7

/-- Definitional unfolding of `benchLogSqSubSeven`. -/
theorem benchLogSqSubSeven_def : benchLogSqSubSeven = fun x ↦ Real.log (x ^ 2) - 7 := by
  rfl

/-- Pointwise evaluation of `benchLogSqSubSeven`. -/
@[simp, grind =]
theorem benchLogSqSubSeven_apply (x : ℝ) : benchLogSqSubSeven x = Real.log (x ^ 2) - 7 := by
  rfl

/-- Analytic specification and $N$-section convergence ($N \ge 2$) for `benchLogSqSubSeven` on
`[20, 40]` to its unique root `Real.exp (7 / 2)`. -/
theorem benchLogSqSubSeven_spec :
    ContinuousOn benchLogSqSubSeven (Set.Icc 20 40) ∧
      benchLogSqSubSeven 20 * benchLogSqSubSeven 40 < 0 ∧
      Real.exp (7 / 2) ∈ Set.Ioo 20 40 ∧
      (∀ q ∈ Set.Icc 20 40, benchLogSqSubSeven q = 0 ↔ q = Real.exp (7 / 2)) ∧
      (∀ N : ℕ, 2 ≤ N →
        Tendsto (NumericalAnalysis.multisectionMidpoint benchLogSqSubSeven N 20 40)
          atTop (𝓝 (Real.exp (7 / 2)))) := by
  have hcont : ContinuousOn benchLogSqSubSeven (Set.Icc 20 40) := by
    refine ContinuousOn.sub ?_ continuousOn_const
    refine Real.continuousOn_log.comp (continuous_pow 2).continuousOn fun x hx ↦ ?_
    change x ^ 2 ≠ 0
    have hx_pos : (0 : ℝ) < x := by linarith [hx.1]
    exact (sq_pos_of_pos hx_pos).ne'
  have hlog400 : Real.log ((20 : ℝ) ^ 2) < 7 := by
    have hfac : (20 : ℝ) ^ 2 = (2 : ℝ) ^ (4 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlog1600 : 7 < Real.log ((40 : ℝ) ^ 2) := by
    have hfac : (40 : ℝ) ^ 2 = (2 : ℝ) ^ (6 : ℕ) * 5 ^ (2 : ℕ) := by norm_num
    rw [hfac, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith [Real.log_two_gt_d9, Real.log_five_gt_d9]
  have hsign : benchLogSqSubSeven 20 * benchLogSqSubSeven 40 < 0 := by
    rw [benchLogSqSubSeven_apply, benchLogSqSubSeven_apply]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hlog400) (sub_pos.mpr hlog1600)
  have hexp_sq : Real.exp (7 / 2) ^ 2 = Real.exp 7 := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have hroot_mem : Real.exp (7 / 2) ∈ Set.Ioo (20 : ℝ) 40 := by
    have h400_lt : (20 : ℝ) ^ 2 < Real.exp 7 := by
      have h := Real.exp_lt_exp.mpr hlog400
      rwa [Real.exp_log (by positivity : (0 : ℝ) < (20 : ℝ) ^ 2)] at h
    have hlt_1600 : Real.exp 7 < (40 : ℝ) ^ 2 := by
      have h := Real.exp_lt_exp.mpr hlog1600
      rwa [Real.exp_log (by positivity : (0 : ℝ) < (40 : ℝ) ^ 2)] at h
    have hexp_pos : 0 < Real.exp (7 / 2) := Real.exp_pos _
    exact ⟨by nlinarith, by nlinarith⟩
  have huniq : ∀ q ∈ Set.Icc (20 : ℝ) 40, benchLogSqSubSeven q = 0 ↔ q = Real.exp (7 / 2) := by
    intro q hq
    constructor
    · intro hfq
      rw [benchLogSqSubSeven_apply, sub_eq_zero] at hfq
      have hq_sq : q ^ 2 = Real.exp 7 := by
        have hpos : 0 < q ^ 2 := sq_pos_of_pos (by linarith [hq.1])
        have h := congrArg Real.exp hfq
        rwa [Real.exp_log hpos] at h
      have hexp_pos : 0 < Real.exp (7 / 2) := Real.exp_pos _
      have hq_pos : 0 < q := by linarith [hq.1]
      nlinarith
    · rintro rfl
      rw [benchLogSqSubSeven_apply, hexp_sq, Real.log_exp, sub_self]
  refine ⟨hcont, hsign, hroot_mem, huniq, fun N hN ↦ ?_⟩
  exact NumericalAnalysis.tendsto_multisectionMidpoint_of_unique_root
    hcont (by norm_num) hN hsign.le fun q hq hfq ↦ (huniq q hq).mp hfq

end Papers.arxiv_2303_03314

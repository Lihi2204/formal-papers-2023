module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Kuznetsov, "Series expansions for
   the Riemann zeta function", arXiv:2312.03261v1, https://arxiv.org/abs/2312.03261. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03261.IncompleteGamma.BoundsAndMellin
public import Papers.arxiv_2312_03261.Kernel
public import Papers.arxiv_2312_03261.MeijerG

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Papers.arxiv_2312_03261.ContourAndGamma

/-!
# Example 5: Kuznetsov Kernel Bridge, Reduction to Example 3, and Printed-Formula Counterexamples

Wires the Example 5 Gamma-ratio kernel `gammaRatioKernel` and repaired Meijer $G$-function
`meijerGLogAt` / canonical `Complex.meijerG` from `Papers.«arxiv-2312.03261».MeijerG` into the
`IsKuznetsovKernel` framework and Theorem 1(ii) of `Papers.«arxiv-2312.03261».Kernel`, establishes
the reduction of Example 5 at $n = 1, \alpha_1 = 1, m = 0$ to the Example 3 incomplete Gamma
kernel, and gives three explicit counterexamples refuting the printed Example 5 Meijer $G$ formula
in `arXiv:2312.03261v1`. All results are proved under standard Lean axioms.

## Main declarations

* `isKuznetsovKernel_gammaRatioKernel_of_gt`, `isKuznetsovKernel_gammaRatioKernel_exact`:
  `IsKuznetsovKernel` witnesses for `gammaRatioKernel α β` at any $b > \pi(m - n)$ and at the
  exact boundary $b = \pi(m - n)$ when the Stirling polynomial exponent is $\le 0$.
* `mellinKernelLog_gammaRatioKernel_eq`, `mellinKernel_gammaRatioKernel_eq`: identifies
  `mellinKernelLog` and `mellinKernel` with `(A / 2) * G_{n+m+1, n+m+2}^{n+2, n}` (via
  `meijerGLogAt` and canonical `Complex.meijerG`).
* `example_5_expansion_log_of_isKuznetsovKernel`, `example_5_expansion_log`,
  `example_5_expansion_log_exact`: Theorem 1(ii) series expansion for `completedRiemannZeta` with
  Example 5 Meijer $G$ summands.
* `gammaRatioKernel_one_zero_eq_cosec`, `half_mul_meijerGLogAt_one_zero_eq_incompleteGamma`:
  reduction of Example 5 at $n = 1, \alpha_1 = 1, m = 0$ to Example 3.
* `meijerGPrinted_ne_true_at_one_zero`, `meijerG_unhalved_ne_true_at_one_zero`,
  `meijerG_swapped_ab_ne_true_at_one_zero` (and principal-branch `..._meijerG` corollaries):
  counterexamples refuting the printed Eq. (20).

## Source correspondence & formalization notes

* Example 5 (`main.tex`, lines 554–586, Equations (19)–(20)) of `arXiv:2312.03261v1`.
* Lines 572–583: the printed Meijer $G$ formula omits the factor $1/2$ and swaps $0$ and $1$
  between $\mathbf{a}$ and $\mathbf{b}$; counterexamples show both discrepancies fail at
  $n = 1, \alpha_1 = 1, m = 0, s = 0$.
-/

public section

noncomputable section

open Complex Real Filter Set MeasureTheory Topology Finset
open scoped FourierTransform

namespace Papers.arxiv_2312_03261

/-! ### Section 1: Private Elementary Helpers -/

private lemma real_sinh_nonneg' {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.sinh t := by
  rw [Real.sinh_eq]; linarith [Real.exp_le_exp.mpr (show -t ≤ t by linarith)]

private lemma real_one_le_cosh (t : ℝ) : 1 ≤ Real.cosh t := by
  rw [Real.cosh_eq]
  have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith [sq_nonneg (Real.exp t - Real.exp (-t)), Real.exp_pos t, Real.exp_pos (-t)]

private lemma exists_rpow_mul_exp_neg_le_const' (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t → (1 + t) ^ p * Real.exp (-(c * t)) ≤ K := by
  have htend : Tendsto (fun t : ℝ ↦ (1 + t) ^ p * Real.exp (-(c * t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ s ^ p * Real.exp (-(c * s))) atTop (𝓝 0) := by
      simpa only [neg_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p c hc
    have h3 := (h1.comp (tendsto_const_nhds.add_atTop (C := 1) tendsto_id)).const_mul (Real.exp c)
    rw [mul_zero] at h3
    exact h3.congr fun t ↦ by
      dsimp only [Function.comp_apply, id_eq]
      rw [mul_left_comm, ← Real.exp_add, show c + -(c * (1 + t)) = -(c * t) by ring]
  obtain ⟨R, hR⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 + t) ^ p * Real.exp (-(c * t)))
      (Set.Icc 0 (max R 0)) := fun t ht ↦
    (((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (show (1 : ℝ) + t ≠ 0 by linarith [ht.1]))).mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousAt
    ).continuousWithinAt
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, le_max_right R 0⟩ hcont
  refine ⟨max ((1 + t₀) ^ p * Real.exp (-(c * t₀))) 1,
    lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases htR : t ≤ max R 0
  · exact (hmax ⟨ht, htR⟩).trans (le_max_left _ _)
  · push Not at htR
    have hdist := hR t (le_trans (le_max_left R 0) htR.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) p)
      (Real.exp_pos _).le)] at hdist
    exact hdist.le.trans (le_max_right _ _)

private lemma integrable_exp_neg_mul_abs_real {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ Real.exp (-(c * |y|))) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact ((integrableOn_exp_mul_Iic hc 0).congr_fun (fun y hy ↦ by
      rw [abs_of_nonpos hy, mul_neg, neg_neg]) measurableSet_Iic).union
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun y hy ↦ by dsimp only; rw [abs_of_pos hy, neg_mul]) measurableSet_Ioi)

private lemma integrable_rpow_mul_exp_neg_abs (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ p * Real.exp (-(c * |y|))) := by
  obtain ⟨K, _, hK⟩ := exists_rpow_mul_exp_neg_le_const' p (half_pos hc)
  have hcont : Continuous (fun y : ℝ ↦ (1 + |y|) ^ p * Real.exp (-(c * |y|))) :=
    (Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])).mul
      (by fun_prop)
  refine ((integrable_exp_neg_mul_abs_real (half_pos hc)).const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [abs_nonneg y]) p)
    (Real.exp_pos _).le),
    show Real.exp (-(c * |y|)) = Real.exp (-((c / 2) * |y|)) * Real.exp (-((c / 2) * |y|)) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hK |y| (abs_nonneg y)) (Real.exp_pos _).le

/-! ### Section 2: Kuznetsov Kernel Bridge and Example 5 Expansion -/

/-- The Example 5 Gamma-ratio kernel `gammaRatioKernel α β` is a Kuznetsov kernel on `|Re z| < a`
with rate `b` whenever `1 / 2 < a < 2 * Re(α_j)`, `0 < Re(β_j)`, and `π * (m - n) < b < π / 2`. -/
theorem isKuznetsovKernel_gammaRatioKernel_of_gt {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b : ℝ} (ha : (1 / 2 : ℝ) < a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hβ : ∀ j : Fin m, 0 < (β j).re)
    (hb_lo : Real.pi * ((m : ℝ) - (n : ℝ)) < b) (hb_hi : b < Real.pi / 2) :
    IsKuznetsovKernel a b (gammaRatioKernel α β) :=
  { ha := ha
    hb := hb_hi
    odd := fun z _ ↦ gammaRatioKernel_neg α β z
    differentiableOn := differentiableOn_gammaRatioKernel α β fun j ↦ (hα j).le
    residue_zero := tendsto_mul_gammaRatioKernel_nhdsNE_zero α β
      (fun j ↦ by linarith [hα j]) hβ
    growth := exists_norm_gammaRatioKernel_le_exp_of_gt α β (by linarith) hα hb_lo }

/-- Sharp boundary Kuznetsov kernel witness for Example 5 at `b = π * (m - n)` when `m ≤ n` and
the Stirling polynomial exponent `2 * ∑ Re(α_j) - 2 * ∑ Re(β_j) + m - n - 1 ≤ 0`. -/
theorem isKuznetsovKernel_gammaRatioKernel_exact {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a : ℝ} (ha : (1 / 2 : ℝ) < a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hβ : ∀ j : Fin m, 0 < (β j).re) (hmn : m ≤ n)
    (hpoly : 2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
      (m : ℝ) - (n : ℝ) - 1 ≤ 0) :
    IsKuznetsovKernel a (Real.pi * ((m : ℝ) - (n : ℝ))) (gammaRatioKernel α β) :=
  { ha := ha
    hb := by
      have hle : (m : ℝ) - (n : ℝ) ≤ 0 := sub_nonpos.mpr (Nat.cast_le.mpr hmn)
      nlinarith [Real.pi_pos]
    odd := fun z _ ↦ gammaRatioKernel_neg α β z
    differentiableOn := differentiableOn_gammaRatioKernel α β fun j ↦ (hα j).le
    residue_zero := tendsto_mul_gammaRatioKernel_nhdsNE_zero α β
      (fun j ↦ by linarith [hα j]) hβ
    growth := exists_norm_gammaRatioKernel_le_exp_exact α β (by linarith) hα hpoly }

/-- Identification of the logarithmic-covering Mellin-Barnes kernel `mellinKernelLog` for
`gammaRatioKernel α β` with the repaired Meijer $G$-function `(A / 2) * G_{n+m+1, n+m+2}^{n+2, n}`
along any valid contour `γ ∈ (max 0 s.re / 2, (a + s.re) / 2)`. -/
theorem mellinKernelLog_gammaRatioKernel_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b : ℝ} (hg : IsKuznetsovKernel a b (gammaRatioKernel α β))
    {s u : ℂ} (hp : (s, u) ∈ kuznetsovLogDomain a b) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) :
    mellinKernelLog a (gammaRatioKernel α β) s u =
      (gammaRatioConst α β / 2) *
        meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s) γ u := by
  rw [mellinKernelLog_eq_at hg hp hγ, mellinKernelLogAt_def]
  have hγ_s : s.re / 2 < γ := by have := le_max_right (0 : ℝ) s.re; linarith [hγ.1]
  exact mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt α β s hγ_s u

/-- Identification of the principal-branch Mellin-Barnes kernel `mellinKernel` for
`gammaRatioKernel α β` with the repaired canonical Meijer $G$-function
`(A / 2) * Complex.meijerG`. -/
theorem mellinKernel_gammaRatioKernel_eq {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b : ℝ} (hg : IsKuznetsovKernel a b (gammaRatioKernel α β))
    {s x : ℂ} (hp : (s, x) ∈ kuznetsovDomain a b) {γ : ℝ}
    (hγ : γ ∈ Set.Ioo (max 0 s.re / 2) ((a + s.re) / 2)) :
    mellinKernel a (gammaRatioKernel α β) s x =
      (gammaRatioConst α β / 2) *
        Complex.meijerG (n + m + 1) (n + m + 2) (n + 2) n
          (meijerGParamsA α β s) (meijerGParamsB α β s) (-γ) x := by
  have hp' := mem_kuznetsovDomain.mp hp
  rw [mellinKernel_def, ← meijerGLogAt_log_eq_meijerG (n + 2) n
    (meijerGParamsA α β s) (meijerGParamsB α β s) γ hp'.2.1]
  exact mellinKernelLog_gammaRatioKernel_eq α β hg (u := Complex.log x)
    (mem_kuznetsovLogDomain.mpr ⟨hp'.1, by simpa [Complex.log_im] using hp'.2.2⟩) hγ

/-- **Example 5 series expansion (logarithmic coordinates)** for any Kuznetsov parameters `(a, b)`
admitting `gammaRatioKernel α β`: applies Theorem 1(ii) and rewrites each `mellinKernelLog` term
via the repaired Meijer $G$-function identity. -/
theorem example_5_expansion_log_of_isKuznetsovKernel {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b : ℝ} (hg : IsKuznetsovKernel a b (gammaRatioKernel α β))
    {u s : ℂ} (hu : |u.im| < Real.pi / 2 - b) (hs_lo : 1 - a < s.re) (hs_hi : s.re < a)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      Complex.exp (s * u / 2) * (-gammaRatioKernel α β s + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s)
            (canonicalContour a s)
            (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-gammaRatioKernel α β (1 - s) + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β (1 - s)) (meijerGParamsB α β (1 - s))
            (canonicalContour a (1 - s))
            (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) := by
  have h1 := theorem_1_part_ii_log hg hu hs_lo hs_hi hs0 hs1
  have ha_pos : 0 < a := by linarith [hg.ha]
  have hs_mem := canonicalContour_mem_Ioo ha_pos (show -a < s.re by linarith [hg.ha])
  have h1s_mem := canonicalContour_mem_Ioo ha_pos
    (show -a < (1 - s).re by simp; linarith [hg.ha])
  have hs_gt : s.re / 2 < canonicalContour a s := by
    have := le_max_right (0 : ℝ) s.re; linarith [hs_mem.1]
  have h1s_gt : (1 - s).re / 2 < canonicalContour a (1 - s) := by
    have := le_max_right (0 : ℝ) (1 - s).re; linarith [h1s_mem.1]
  have hterm1 : ∀ k : ℕ,
      mellinKernelLog a (gammaRatioKernel α β) s
        (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((k + 1 : ℕ) : ℂ)) =
      (gammaRatioConst α β / 2) *
        meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s)
          (canonicalContour a s)
          (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((k + 1 : ℕ) : ℂ)) := fun k ↦ by
    rw [mellinKernelLog_def, mellinKernelLogAt_def]
    exact mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt α β s hs_gt _
  have hterm2 : ∀ k : ℕ,
      mellinKernelLog a (gammaRatioKernel α β) (1 - s)
        (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((k + 1 : ℕ) : ℂ)) =
      (gammaRatioConst α β / 2) *
        meijerGLogAt (n + 2) n (meijerGParamsA α β (1 - s)) (meijerGParamsB α β (1 - s))
          (canonicalContour a (1 - s))
          (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((k + 1 : ℕ) : ℂ)) := fun k ↦ by
    rw [mellinKernelLog_def, mellinKernelLogAt_def]
    exact mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt α β (1 - s) h1s_gt _
  simpa only [hterm1, hterm2] using h1

/-- **Example 5 series expansion for `completedRiemannZeta`** (`arXiv:2312.03261v1`, Example 5,
repaired with the factor `1 / 2` and corrected Meijer $G$ parameter vectors) for any
`1 / 2 < a < 2 * Re(α_j)`, `0 < Re(β_j)`, and `π * (m - n) < b < π / 2`. -/
theorem example_5_expansion_log {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a b : ℝ} (ha : (1 / 2 : ℝ) < a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hβ : ∀ j : Fin m, 0 < (β j).re)
    (hb_lo : Real.pi * ((m : ℝ) - (n : ℝ)) < b) (hb_hi : b < Real.pi / 2)
    {u s : ℂ} (hu : |u.im| < Real.pi / 2 - b) (hs_lo : 1 - a < s.re) (hs_hi : s.re < a)
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      Complex.exp (s * u / 2) * (-gammaRatioKernel α β s + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s)
            (canonicalContour a s)
            (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-gammaRatioKernel α β (1 - s) + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β (1 - s)) (meijerGParamsB α β (1 - s))
            (canonicalContour a (1 - s))
            (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) :=
  example_5_expansion_log_of_isKuznetsovKernel α β
    (isKuznetsovKernel_gammaRatioKernel_of_gt α β ha hα hβ hb_lo hb_hi) hu hs_lo hs_hi hs0 hs1

/-- **Example 5 series expansion at the exact boundary `b = π * (m - n)`** when `m ≤ n` and the
Stirling polynomial exponent `2 * ∑ Re(α_j) - 2 * ∑ Re(β_j) + m - n - 1 ≤ 0`. -/
theorem example_5_expansion_log_exact {n m : ℕ} (α : Fin n → ℂ) (β : Fin m → ℂ)
    {a : ℝ} (ha : (1 / 2 : ℝ) < a) (hα : ∀ j : Fin n, a < 2 * (α j).re)
    (hβ : ∀ j : Fin m, 0 < (β j).re) (hmn : m ≤ n)
    (hpoly : 2 * (∑ j : Fin n, (α j).re) - 2 * (∑ j : Fin m, (β j).re) +
      (m : ℝ) - (n : ℝ) - 1 ≤ 0)
    {u s : ℂ} (hu : |u.im| < Real.pi / 2 - Real.pi * ((m : ℝ) - (n : ℝ)))
    (hs_lo : 1 - a < s.re) (hs_hi : s.re < a) (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    completedRiemannZeta s =
      Complex.exp (s * u / 2) * (-gammaRatioKernel α β s + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β s) (meijerGParamsB α β s)
            (canonicalContour a s)
            (Complex.log (Real.pi : ℂ) + u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) +
      Complex.exp ((s - 1) * u / 2) * (-gammaRatioKernel α β (1 - s) + 2 * ∑' k : ℕ,
        (gammaRatioConst α β / 2) *
          meijerGLogAt (n + 2) n (meijerGParamsA α β (1 - s)) (meijerGParamsB α β (1 - s))
            (canonicalContour a (1 - s))
            (Complex.log (Real.pi : ℂ) - u + 2 * Complex.log ((k + 1 : ℕ) : ℂ))) :=
  example_5_expansion_log_of_isKuznetsovKernel α β
    (isKuznetsovKernel_gammaRatioKernel_exact α β ha hα hβ hmn hpoly) hu hs_lo hs_hi hs0 hs1

/-! ### Section 3: Specialization of Example 5 to Example 3 (`n = 1, α₁ = 1, m = 0`) -/

/-- At `n = 1, α = ![1], m = 0`, the Example 5 Gamma-ratio kernel reduces to the Example 3
cosecant kernel `(π / 2) / sin(π z / 2)` for all `z ≠ 0`. -/
theorem gammaRatioKernel_one_zero_eq_cosec {z : ℂ} (hz : z ≠ 0) :
    gammaRatioKernel ![(1 : ℂ)] Fin.elim0 z =
      ((Real.pi / 2 : ℝ) : ℂ) / Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z) := by
  rw [gammaRatioKernel_def, gammaRatioConst_def]
  simp only [Fin.prod_univ_one, Fin.prod_univ_zero, Matrix.cons_val_zero, Complex.Gamma_one,
    inv_one, one_pow, mul_one, div_one]
  rw [show (1 : ℂ) + z / 2 = z / 2 + 1 by ring,
    Complex.Gamma_add_one _ (div_ne_zero hz two_ne_zero), mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub (z / 2),
    show (Real.pi : ℂ) * (z / 2) = ((Real.pi / 2 : ℝ) : ℂ) * z by push_cast; ring]
  push_cast; field_simp [hz]

private lemma norm_sin_pi_div_two_mul_ge {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ < 2) (y : ℝ) :
    Real.exp (Real.pi * |y| / 2) / 4 * (1 - Real.exp (-(Real.pi * |y|))) ≤
      ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ∧
    Real.sin (Real.pi * σ / 2) ≤
      ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I))‖ := by
  rw [show ((Real.pi / 2 : ℝ) : ℂ) * ((σ : ℂ) + (y : ℂ) * Complex.I) =
    ((Real.pi * σ / 2 : ℝ) : ℂ) + ((Real.pi * y / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
    ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  set A := Real.sin (Real.pi * σ / 2); set B := Real.cos (Real.pi * σ / 2)
  set C := Real.cosh (Real.pi * y / 2); set S := Real.sinh (Real.pi * y / 2)
  have hA_pos : 0 < A := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hnorm_sq : ‖(A : ℂ) * (C : ℂ) + (B : ℂ) * ((S : ℂ) * Complex.I)‖ ^ 2 =
      (A * C) ^ 2 + (B * S) ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  have hS_sq : S ^ 2 ≤ ‖(A : ℂ) * (C : ℂ) + (B : ℂ) * ((S : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hnorm_sq]; nlinarith [Real.cosh_sq_sub_sinh_sq (Real.pi * y / 2),
      Real.sin_sq_add_cos_sq (Real.pi * σ / 2), sq_nonneg A, sq_nonneg B, sq_nonneg C, sq_nonneg S]
  have hA_sq : A ^ 2 ≤ ‖(A : ℂ) * (C : ℂ) + (B : ℂ) * ((S : ℂ) * Complex.I)‖ ^ 2 := by
    rw [hnorm_sq]; have := real_one_le_cosh (Real.pi * y / 2)
    have hC_sq : 1 ≤ C ^ 2 := by nlinarith
    nlinarith [sq_nonneg A, sq_nonneg (B * S)]
  constructor
  · have hS_le : |S| ≤ ‖(A : ℂ) * (C : ℂ) + (B : ℂ) * ((S : ℂ) * Complex.I)‖ := by
      have := Real.sqrt_le_sqrt hS_sq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] at this
    have hS_eq : |S| = Real.sinh (Real.pi * |y| / 2) := by
      dsimp [S]; rcases le_or_gt 0 y with hy | hy
      · rw [abs_of_nonneg hy, abs_of_nonneg (real_sinh_nonneg' (by positivity))]
      · rw [abs_of_neg hy, show Real.pi * (-y) / 2 = -(Real.pi * y / 2) by ring, Real.sinh_neg]
        have hpos : 0 ≤ -Real.sinh (Real.pi * y / 2) := by
          rw [← Real.sinh_neg]; exact real_sinh_nonneg' (by nlinarith [Real.pi_pos])
        exact abs_of_nonpos (by linarith)
    rw [hS_eq] at hS_le; refine le_trans ?_ hS_le; rw [Real.sinh_eq]
    have hexp : Real.exp (Real.pi * |y| / 2) * Real.exp (-(Real.pi * |y|)) =
        Real.exp (-(Real.pi * |y| / 2)) := by rw [← Real.exp_add]; congr 1; ring
    linarith [Real.exp_le_exp.mpr (show -(Real.pi * |y| / 2) ≤ Real.pi * |y| / 2
      by linarith [mul_nonneg Real.pi_pos.le (abs_nonneg y)])]
  · have := Real.sqrt_le_sqrt hA_sq
    rwa [Real.sqrt_sq hA_pos.le, Real.sqrt_sq (norm_nonneg _)] at this

private lemma exists_cosec_gamma_bound {s : ℂ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ_lo : s.re / 2 < γ) (hγ_hi : γ < (2 + s.re) / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ,
      ‖Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s)‖ ≤
        C * (1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(3 * Real.pi * |y| / 2)) := by
  have hsin_pos : 0 < Real.sin (Real.pi * (2 * γ - s.re) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  obtain ⟨CG, hCG, hG⟩ := exists_norm_Gamma_vertical_le_of_pos hγ0 le_rfl
  let K₁ := (Real.pi / 2) / Real.sin (Real.pi * (2 * γ - s.re) / 2) *
    Real.exp (Real.pi * (1 + |s.im| / 2))
  let K₂ := (Real.pi / 2) * 8 * Real.exp (Real.pi * |s.im| / 2)
  let K := max K₁ K₂
  refine ⟨CG * K, mul_pos hCG (lt_of_lt_of_le (by positivity) (le_max_right K₁ K₂)), fun y ↦ ?_⟩
  set z : ℂ := 2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this; linarith
  have hg_y : ‖gammaRatioKernel ![(1 : ℂ)] Fin.elim0 z‖ ≤ K * Real.exp (-(Real.pi * |y|)) := by
    rw [gammaRatioKernel_one_zero_eq_cosec hz_ne, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
    have hsin_b := norm_sin_pi_div_two_mul_ge (σ := 2 * γ - s.re) (by linarith) (by linarith)
      (2 * y - s.im)
    rw [show ((2 * γ - s.re : ℝ) : ℂ) + ((2 * y - s.im : ℝ) : ℂ) * Complex.I = z by
      apply Complex.ext <;> simp [z]] at hsin_b
    have htri : 2 * |y| - |s.im| ≤ |2 * y - s.im| := by
      simpa [abs_mul] using abs_sub_abs_le_abs_sub (2 * y) s.im
    by_cases hbig : 1 ≤ |2 * y - s.im|
    · have hexp_sub : (1 / 2 : ℝ) ≤ 1 - Real.exp (-(Real.pi * |2 * y - s.im|)) := by
        have h1 := Real.exp_le_exp.mpr (show -(Real.pi * |2 * y - s.im|) ≤ -1 by
          nlinarith [Real.two_le_pi])
        have h2 : Real.exp (-1) ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.add_one_le_exp (1 : ℝ)]
        linarith
      have hden_ge : Real.exp (Real.pi * |2 * y - s.im| / 2) / 8 ≤
          ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z)‖ :=
        le_trans (by linear_combination (Real.exp (Real.pi * |2 * y - s.im| / 2) / 4) * hexp_sub)
          hsin_b.1
      calc (Real.pi / 2) / ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z)‖
          ≤ (Real.pi / 2) / (Real.exp (Real.pi * |2 * y - s.im| / 2) / 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = (Real.pi / 2) * 8 * Real.exp (-(Real.pi * |2 * y - s.im| / 2)) := by
            rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.exp_neg]
        _ ≤ K₂ * Real.exp (-(Real.pi * |y|)) := by
            dsimp [K₂]; rw [mul_assoc (Real.pi / 2 * 8), ← Real.exp_add]; gcongr
            nlinarith [Real.pi_pos]
        _ ≤ K * Real.exp (-(Real.pi * |y|)) := by gcongr; exact le_max_right _ _
    · push Not at hbig
      calc (Real.pi / 2) / ‖Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * z)‖
          ≤ (Real.pi / 2) / Real.sin (Real.pi * (2 * γ - s.re) / 2) :=
            div_le_div_of_nonneg_left (by positivity) hsin_pos hsin_b.2
        _ ≤ K₁ * Real.exp (-(Real.pi * |y|)) := by
            dsimp [K₁]; rw [mul_assoc, ← Real.exp_add]
            have h1 := Real.one_le_exp (show 0 ≤ Real.pi * (1 + |s.im| / 2) + -(Real.pi * |y|)
              by nlinarith [Real.pi_pos])
            have : 0 ≤ (Real.pi / 2) / Real.sin (Real.pi * (2 * γ - s.re) / 2) := by positivity
            nlinarith
        _ ≤ K * Real.exp (-(Real.pi * |y|)) := by gcongr; exact le_max_left _ _
  rw [norm_mul]
  calc ‖Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I)‖ * ‖gammaRatioKernel ![(1 : ℂ)] Fin.elim0 z‖
      ≤ (CG * (1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(Real.pi * |y| / 2))) *
          (K * Real.exp (-(Real.pi * |y|))) := by gcongr; exact hG γ ⟨le_rfl, le_rfl⟩ y
    _ = CG * K * (1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(3 * Real.pi * |y| / 2)) := by
        rw [show Real.exp (-(3 * Real.pi * |y| / 2)) =
          Real.exp (-(Real.pi * |y| / 2)) * Real.exp (-(Real.pi * |y|)) by
          rw [← Real.exp_add]; congr 1; ring]; ring

private lemma continuous_cosec_gamma {s : ℂ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ_lo : s.re / 2 < γ) (hγ_hi : γ < (2 + s.re) / 2) :
    Continuous (fun y : ℝ ↦
      Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s)) := by
  refine Continuous.mul (continuous_iff_continuousAt.mpr fun y ↦ (Complex.continuousAt_Gamma _
    fun k hk ↦ by have := congrArg Complex.re hk; simp at this
                  linarith [Nat.cast_nonneg (α := ℝ) k]).comp
    (f := fun y : ℝ ↦ (γ : ℂ) + (y : ℂ) * Complex.I) (by fun_prop))
    (continuous_iff_continuousAt.mpr fun y ↦ ?_)
  have hopen : IsOpen ({z : ℂ | |z.re| < 2} \ {0}) :=
    (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).sdiff
      isClosed_singleton
  have hmem : 2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s ∈ ({z : ℂ | |z.re| < 2} \ {0}) := by
    refine ⟨?_, fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith⟩
    change |(2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s).re| < 2
    rw [show (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s).re = 2 * γ - s.re by simp,
      abs_of_pos (by linarith)]; linarith
  exact ((differentiableOn_gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (a := 2)
    (by intro j; fin_cases j; norm_num)).differentiableAt (hopen.mem_nhds hmem)).continuousAt.comp
    (f := fun y : ℝ ↦ 2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) (by fun_prop)

private lemma verticalIntegrable_cosec_gamma {s : ℂ} {γ : ℝ}
    (hγ0 : 0 < γ) (hγ_lo : s.re / 2 < γ) (hγ_hi : γ < (2 + s.re) / 2) {u : ℂ}
    (hu : |u.im| < 3 * Real.pi / 2) :
    Integrable (fun y : ℝ ↦
      Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
        gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
        Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))) := by
  obtain ⟨C, _, hbnd⟩ := exists_cosec_gamma_bound hγ0 hγ_lo hγ_hi
  let c : ℝ := 3 * Real.pi / 2 - |u.im|
  refine ((integrable_rpow_mul_exp_neg_abs (γ - 1 / 2)
    (show 0 < c by dsimp [c]; linarith)).const_mul (C * Real.exp (-(γ * u.re)))).mono'
    ((continuous_cosec_gamma hγ0 hγ_lo hγ_hi).mul (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul]
  have hexp_u : ‖Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u))‖ ≤
      Real.exp (-(γ * u.re)) * Real.exp (|u.im| * |y|) := by
    rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : (-(((γ : ℂ) + (y : ℂ) * Complex.I) * u)).re = -(γ * u.re) + y * u.im := by simp; ring
    have : y * u.im ≤ |u.im| * |y| := (le_abs_self _).trans_eq (by rw [abs_mul, mul_comm])
    linarith
  calc _ ≤ (C * (1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(3 * Real.pi * |y| / 2))) *
          (Real.exp (-(γ * u.re)) * Real.exp (|u.im| * |y|)) :=
        mul_le_mul (hbnd y) hexp_u (norm_nonneg _) (by positivity)
    _ = (C * Real.exp (-(γ * u.re))) * ((1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(c * |y|))) := by
        rw [show Real.exp (-(c * |y|)) = Real.exp (-(3 * Real.pi * |y| / 2)) *
          Real.exp (|u.im| * |y|) by rw [← Real.exp_add]; congr 1; dsimp [c]; ring]; ring

/-- **Reduction of Example 5 to Example 3 (`arXiv:2312.03261v1`, line 584)**:
at `n = 1, α = ![1], m = 0`, for `max 0 (s.re / 2) < γ < (2 + s.re) / 2` and
`|u.im| < 3π / 2`, the repaired Example 5 Meijer $G$-function equals the Example 3 incomplete
Gamma kernel:
`(A / 2) * G_{2, 3}^{3, 1}(... | e^u) = (1 / 2) * Γ(1 + s/2) * exp(exp u) * Γ(-s/2, exp u)`. -/
theorem half_mul_meijerGLogAt_one_zero_eq_incompleteGamma {s : ℂ}
    {γ : ℝ} (hγ_lo : max 0 (s.re / 2) < γ) (hγ_hi : γ < (2 + s.re) / 2)
    {u : ℂ} (hu : |u.im| < 3 * Real.pi / 2) :
    (gammaRatioConst ![(1 : ℂ)] Fin.elim0 / 2) *
        meijerGLogAt 3 1 (meijerGParamsA ![(1 : ℂ)] Fin.elim0 s)
          (meijerGParamsB ![(1 : ℂ)] Fin.elim0 s) γ u =
      (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp (Complex.exp u) *
        upperIncompleteGammaLog (-s / 2) u := by
  have hγ0 : 0 < γ := (le_max_left _ _).trans_lt hγ_lo
  have hγ_s : s.re / 2 < γ := (le_max_right _ _).trans_lt hγ_lo
  let U : Set ℂ := {w : ℂ | |w.im| < 3 * Real.pi / 2}
  have hU_open : IsOpen U := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hU_conn : IsPreconnected U := Convex.isPreconnected fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    simp only [U, Set.mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hw₁ hw₂ ⊢
    rw [abs_lt] at hw₁ hw₂ ⊢; rcases ha.eq_or_lt with rfl | ha' <;> constructor <;> nlinarith
  let L : ℂ → ℂ := fun w ↦
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ y : ℝ, Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * w))
  let R : ℂ → ℂ := fun w ↦
    (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * Complex.exp (Complex.exp w) *
      upperIncompleteGammaLog (-s / 2) w
  rw [← mellinBarnes_gammaRatioKernel_eq_half_mul_meijerGLogAt ![(1 : ℂ)] Fin.elim0 s hγ_s u]
  change L u = R u
  have hreal : ∀ r : ℝ, L (r : ℂ) = R (r : ℂ) := fun r ↦ by
    let x := Real.exp r; have hx : 0 < x := Real.exp_pos r
    have hr_log : (r : ℂ) = (Real.log x : ℂ) := by rw [Real.log_exp]
    let f : ℝ → ℂ := fun t ↦
      (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) *
        (Complex.exp (t : ℂ) * upperIncompleteGamma (-s / 2) (t : ℂ))
    have hγ_m1 : max 0 (-(-s / 2).re) < ((γ : ℂ)).re := by
      rw [show (-s / 2).re = -s.re / 2 by simp, Complex.ofReal_re, neg_div, neg_neg]
      exact hγ_lo
    have hγ_m2 : ((γ : ℂ)).re < 1 - (-s / 2).re := by
      rw [show (-s / 2).re = -s.re / 2 by simp, Complex.ofReal_re]; linarith
    have hG1s_ne : Complex.Gamma (1 + s / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]; linarith)
    have hmellin_eq : ∀ w : ℂ, w.re = γ →
        mellin f w = Complex.Gamma w * gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * w - s) := by
      intro w hw_re
      have hm := mellin_exp_mul_upperIncompleteGamma (ν := -s / 2) (z := w)
        (by rw [hw_re]; exact hγ_m1) (by rw [hw_re]; exact hγ_m2)
      have hf_eq : mellin f w = (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) *
          mellin (fun t : ℝ ↦ Complex.exp (t : ℂ) * upperIncompleteGamma (-s / 2) (t : ℂ)) w := by
        simpa [f, smul_eq_mul] using mellin_const_smul
          (fun t : ℝ ↦ Complex.exp (t : ℂ) * upperIncompleteGamma (-s / 2) (t : ℂ))
          w ((1 / 2 : ℂ) * Complex.Gamma (1 + s / 2))
      have h2ws_ne : 2 * w - s ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [hw_re]
      rw [hf_eq, hm, show (1 : ℂ) - -s / 2 = 1 + s / 2 by ring,
        gammaRatioKernel_one_zero_eq_cosec h2ws_ne,
        show (Real.pi : ℂ) * (-s / 2 + w) = ((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s) by
          push_cast; ring]
      calc (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) * ((Real.pi : ℂ) * Complex.Gamma w /
            (Complex.Gamma (1 + s / 2) * Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))))
          = (Complex.Gamma (1 + s / 2) / Complex.Gamma (1 + s / 2)) *
              (Complex.Gamma w * (((Real.pi : ℂ) / 2) /
                Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s)))) := by ring
        _ = Complex.Gamma w * (((Real.pi / 2 : ℝ) : ℂ) /
              Complex.sin (((Real.pi / 2 : ℝ) : ℂ) * (2 * w - s))) := by
            rw [div_self hG1s_ne, one_mul]; push_cast; rfl
    have hf_conv : MellinConvergent f (γ : ℂ) :=
      (hasMellin_exp_mul_upperIncompleteGamma (ν := -s / 2) (z := (γ : ℂ))
        hγ_m1 hγ_m2).1.const_smul ((1 / 2 : ℂ) * Complex.Gamma (1 + s / 2))
    have hFf : Complex.VerticalIntegrable (mellin f) γ :=
      (verticalIntegrable_cosec_gamma (u := 0) hγ0 hγ_s hγ_hi
        (by simp [Real.pi_pos])).congr (Eventually.of_forall fun y ↦ by
          simp only [mul_zero, neg_zero, Complex.exp_zero, mul_one]
          exact (hmellin_eq ((γ : ℂ) + (y : ℂ) * Complex.I) (by simp)).symm)
    have hcont_f : ContinuousAt f x := by
      have h1 : Continuous (fun w : ℂ ↦ upperIncompleteGammaLog (-s / 2) w) :=
        differentiable_upperIncompleteGammaLog.continuous.comp
          (continuous_const.prodMk continuous_id)
      have hg_cont : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℂ) * Complex.Gamma (1 + s / 2) *
          (Complex.exp (t : ℂ) * upperIncompleteGammaLog (-s / 2) (Real.log t : ℂ))) x :=
        continuousAt_const.mul ((Complex.continuous_exp.comp
          Complex.continuous_ofReal).continuousAt.mul (h1.continuousAt.comp
            (Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log hx.ne'))))
      refine hg_cont.congr ?_
      filter_upwards [eventually_gt_nhds hx] with t ht
      dsimp only [f]
      rw [upperIncompleteGamma_of_ne_zero _ (Complex.ofReal_ne_zero.mpr ht.ne'),
        Complex.ofReal_log ht.le]
    have hL_eq : L (r : ℂ) = mellinInv γ (mellin f) x := by
      rw [mellinInv, Complex.real_smul, one_div, Complex.ofReal_inv]; dsimp only [L]; congr 1
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      rw [hmellin_eq ((γ : ℂ) + (y : ℂ) * Complex.I) (by simp), smul_eq_mul, mul_comm]; congr 1
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le, ← hr_log]; congr 1; ring
    have hR_eq : f x = R (r : ℂ) := by
      dsimp only [f, R]
      rw [upperIncompleteGamma_of_ne_zero _ (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le, ← hr_log, Complex.ofReal_exp]; ring
    rw [hL_eq, mellinInv_mellin_eq γ f hx hf_conv hFf hcont_f, hR_eq]
  have hL_diff : DifferentiableOn ℂ L U := by
    obtain ⟨CG, _, hcg_bnd⟩ := exists_cosec_gamma_bound hγ0 hγ_s hγ_hi
    intro w₀ hw₀; have hw₀_im : |w₀.im| < 3 * Real.pi / 2 := hw₀
    let ε := (3 * Real.pi / 2 - |w₀.im|) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    let F : ℂ → ℝ → ℂ := fun w y ↦ Complex.Gamma ((γ : ℂ) + (y : ℂ) * Complex.I) *
      gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * ((γ : ℂ) + (y : ℂ) * Complex.I) - s) *
      Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * w))
    let F' : ℂ → ℝ → ℂ := fun w y ↦ F w y * (-((γ : ℂ) + (y : ℂ) * Complex.I))
    let B := CG * (γ + 1) * Real.exp (-(γ * (w₀.re - ε)))
    have hball : ∀ w ∈ Metric.ball w₀ ε, |w.im| ≤ |w₀.im| + ε ∧ w₀.re - ε ≤ w.re := fun w hw ↦ by
      have h2 : ‖w - w₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hw
      have hi : |w.im - w₀.im| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - w₀)
      have hr : |w.re - w₀.re| ≤ ‖w - w₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - w₀)
      exact ⟨by linarith [abs_sub_abs_le_abs_sub w.im w₀.im],
        by linarith [(abs_le.mp (hr.trans h2.le)).1]⟩
    have hmeasF : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) volume := by
      filter_upwards [Metric.ball_mem_nhds w₀ hε] with w hw
      exact (verticalIntegrable_cosec_gamma hγ0 hγ_s hγ_hi
        (by have := (hball w hw).1; dsimp [ε] at this ⊢; linarith)).aestronglyMeasurable
    have hhasDeriv : ∀ᵐ y ∂volume, ∀ w ∈ Metric.ball w₀ ε,
        HasDerivAt (fun z ↦ F z y) (F' w y) w := Eventually.of_forall fun y w _ ↦ by
      set c_y := (γ : ℂ) + (y : ℂ) * Complex.I
      have hlin : HasDerivAt (fun z : ℂ ↦ -(c_y * z)) (-c_y) w :=
        (by simpa using (hasDerivAt_id w).const_mul c_y :
          HasDerivAt (fun z : ℂ ↦ c_y * z) c_y w).neg
      simpa only [F, F', c_y, mul_assoc] using hlin.cexp.const_mul
        (Complex.Gamma c_y * gammaRatioKernel ![(1 : ℂ)] Fin.elim0 (2 * c_y - s))
    have hdom : ∀ᵐ y ∂volume, ∀ w ∈ Metric.ball w₀ ε,
        ‖F' w y‖ ≤ B * ((1 + |y|) ^ (γ + 1 / 2) * Real.exp (-(ε * |y|))) :=
      Eventually.of_forall fun y w hw ↦ by
        dsimp only [F', F]; rw [norm_mul, norm_mul, norm_neg]
        have hlin_norm : ‖(γ : ℂ) + (y : ℂ) * Complex.I‖ ≤ (γ + 1) * (1 + |y|) := by
          have : ‖(γ : ℂ) + (y : ℂ) * Complex.I‖ ≤ γ + |y| := (norm_add_le _ _).trans_eq (by
            rw [Complex.norm_real, Real.norm_of_nonneg hγ0.le, norm_mul, Complex.norm_real,
              Real.norm_eq_abs, Complex.norm_I, mul_one])
          nlinarith [abs_nonneg y]
        have hexp_w : ‖Complex.exp (-(((γ : ℂ) + (y : ℂ) * Complex.I) * w))‖ ≤
            Real.exp (-(γ * (w₀.re - ε))) * Real.exp ((|w₀.im| + ε) * |y|) := by
          rw [Complex.norm_exp, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have : (-(((γ : ℂ) + (y : ℂ) * Complex.I) * w)).re = -(γ * w.re) + y * w.im := by
            simp; ring
          have : -(γ * w.re) ≤ -(γ * (w₀.re - ε)) := by nlinarith [(hball w hw).2]
          have : y * w.im ≤ (|w₀.im| + ε) * |y| := (le_abs_self _).trans
            ((by rw [abs_mul, mul_comm] : |y * w.im| = |w.im| * |y|).trans_le
              (mul_le_mul_of_nonneg_right (hball w hw).1 (abs_nonneg y)))
          linarith
        calc _ ≤ (CG * (1 + |y|) ^ (γ - 1 / 2) * Real.exp (-(3 * Real.pi * |y| / 2))) *
                (Real.exp (-(γ * (w₀.re - ε))) * Real.exp ((|w₀.im| + ε) * |y|)) *
                ((γ + 1) * (1 + |y|)) :=
              mul_le_mul (mul_le_mul (hcg_bnd y) hexp_w (norm_nonneg _) (by positivity))
                hlin_norm (norm_nonneg _) (by positivity)
          _ = B * ((1 + |y|) ^ (γ + 1 / 2) * Real.exp (-(ε * |y|))) := by
              dsimp [B]
              rw [show (1 + |y|) ^ (γ + 1 / 2) = (1 + |y|) ^ (γ - 1 / 2) * (1 + |y|) by
                conv_rhs => arg 2; rw [← Real.rpow_one (1 + |y|)]
                rw [← Real.rpow_add (by positivity)]; congr 1; ring,
                show Real.exp (-(ε * |y|)) = Real.exp (-(3 * Real.pi * |y| / 2)) *
                  Real.exp ((|w₀.im| + ε) * |y|) by rw [← Real.exp_add]; congr 1; dsimp [ε]; ring]
              ring
    have hd_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hε)
      hmeasF (verticalIntegrable_cosec_gamma hγ0 hγ_s hγ_hi hw₀_im)
      (((continuous_cosec_gamma hγ0 hγ_s hγ_hi).mul (by fun_prop)).mul
        (by fun_prop)).aestronglyMeasurable
      hdom ((integrable_rpow_mul_exp_neg_abs (γ + 1 / 2) hε).const_mul B) hhasDeriv).2
    exact (hd_int.const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹).differentiableAt.differentiableWithinAt
  have hR_ana : AnalyticOnNhd ℂ R U :=
    (((differentiable_const _).mul (Complex.differentiable_exp.comp Complex.differentiable_exp)).mul
      (differentiable_upperIncompleteGammaLog.comp
        ((differentiable_const (-s / 2)).prodMk differentiable_id))).differentiableOn.analyticOnNhd
      hU_open
  have hfreq : ∃ᶠ w in 𝓝[≠] (0 : ℂ), L w = R w := by
    rw [Filter.frequently_iff]; intro V hV
    obtain ⟨W, hW_open, h0W, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hW_open 0 h0W
    refine ⟨((δ / 2 : ℝ) : ℂ), hWV ⟨hball ?_, Complex.ofReal_ne_zero.mpr (half_pos hδ).ne'⟩,
      hreal (δ / 2)⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hδ)]; linarith
  exact (hL_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq hR_ana hU_conn
    (by simp [U, Real.pi_pos]) hfreq hu

/-! ### Section 4: Counterexamples Refuting the Printed Example 5 Formula -/

private lemma meijerGPrintedIntegrand_one_zero_zero_of_ne_zero {w : ℂ}
    (hw : Complex.Gamma w ≠ 0) :
    Complex.meijerGKernel 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
      (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) w =
      Complex.Gamma (1 + w) ^ 2 * Complex.Gamma (1 - w) := by
  rw [Complex.meijerGKernel_def, Fin.prod_univ_three, Fin.prod_univ_two]
  simp [meijerGPrintedParamsA_def, meijerGPrintedParamsB_def]
  field_simp [hw]

private lemma mellin_eq_of_eq_mellinInv {γ : ℝ} {ψ : ℂ → ℂ} {F : ℝ → ℂ}
    (hψ_cont : Continuous (fun y : ℝ ↦ ψ ((γ : ℂ) + (y : ℂ) * Complex.I)))
    (hψ_int : Integrable (fun y : ℝ ↦ ψ ((γ : ℂ) + (y : ℂ) * Complex.I)))
    (hF_eq : ∀ x : ℝ, 0 < x → F x = mellinInv γ ψ x)
    (hF_conv : MellinConvergent F (γ : ℂ)) :
    mellin F (γ : ℂ) = ψ (γ : ℂ) := by
  let g : ℝ → ℂ := fun u ↦ Real.exp (-γ * u) • F (Real.exp (-u))
  let h : ℝ → ℂ := fun y ↦ ψ ((γ : ℂ) + (2 * Real.pi * y : ℝ) * Complex.I)
  have hh_int : Integrable h := by
    simpa [h, mul_assoc] using hψ_int.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  have hg_eq : g = 𝓕⁻ h := by
    ext u; have hp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    dsimp only [g]
    rw [hF_eq _ hp, mellinInv_eq_fourierInv γ ψ hp, Real.log_exp, neg_neg,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le,
      Real.log_exp, show ((-u : ℝ) : ℂ) * -(γ : ℂ) = ((γ * u : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.real_smul, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, show -γ * u + γ * u = 0 by ring, Real.exp_zero, Complex.ofReal_one, one_mul,
      show (fun y : ℝ ↦ ψ ((γ : ℂ) + 2 * (Real.pi : ℂ) * (y : ℂ) * Complex.I)) = h by
        ext y; dsimp only [h]; push_cast; ring_nf]
  have hg_int : Integrable g := by
    have h1 : MellinConvergent F (γ : ℂ) := hF_conv
    have hrexp : (Real.exp ∘ Neg.neg) '' univ = Set.Ioi (0 : ℝ) := by
      rw [Set.image_comp, Set.image_univ_of_surjective neg_surjective, Set.image_univ,
        Real.range_exp]
    have hderiv : ∀ x ∈ univ, HasDerivWithinAt (Real.exp ∘ Neg.neg) (-Real.exp (-x)) univ x :=
      fun x _ ↦ mul_neg_one (Real.exp (-x)) ▸
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).hasDerivWithinAt
    rw [MellinConvergent, ← hrexp, integrableOn_image_iff_integrableOn_abs_deriv_smul
      MeasurableSet.univ hderiv
      (Real.exp_injective.injOn.comp neg_injective.injOn (univ.mapsTo_univ _)),
      integrableOn_univ] at h1
    refine h1.congr (Eventually.of_forall fun u ↦ ?_)
    have hp : 0 < Real.exp (-u) := Real.exp_pos (-u)
    simp only [g, Function.comp_apply, abs_neg, abs_of_pos hp, Complex.real_smul, smul_eq_mul]
    rw [← mul_assoc]; congr 1
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne'), ← Complex.ofReal_log hp.le,
      Real.log_exp, Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add]
    push_cast; congr 1; ring
  have hFh_int : Integrable (𝓕 h) :=
    hg_int.comp_neg.congr (Eventually.of_forall fun v ↦ by
      change g (-v) = 𝓕 h v; rw [congrFun hg_eq (-v), Real.fourierInv_eq_fourier_neg, neg_neg])
  rw [show mellin F (γ : ℂ) = 𝓕 g 0 by simpa [g] using mellin_eq_fourier F (s := (γ : ℂ)), hg_eq]
  simpa [h] using hh_int.fourier_fourierInv_eq hFh_int (v := 0)
    (hψ_cont.comp (continuous_const.mul continuous_id)).continuousAt

private lemma printedIntegrand_half_integrable_and_cont :
    Continuous (fun y : ℝ ↦
      Complex.meijerGKernel 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
        (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) ∧
    Integrable (fun y : ℝ ↦
      Complex.meijerGKernel 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
        (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) := by
  rw [show (fun y : ℝ ↦
      Complex.meijerGKernel 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
        (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) =
      fun y : ℝ ↦ Complex.Gamma (1 + ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) ^ 2 *
        Complex.Gamma (1 - ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) from
    funext fun y ↦ meijerGPrintedIntegrand_one_zero_zero_of_ne_zero
      (Complex.Gamma_ne_zero_of_re_pos (by simp))]
  have hcont : Continuous (fun y : ℝ ↦
      Complex.Gamma (1 + ((1 / 2 : ℝ) + (y : ℂ) * Complex.I)) ^ 2 *
        Complex.Gamma (1 - ((1 / 2 : ℝ) + (y : ℂ) * Complex.I))) :=
    ((continuous_iff_continuousAt.mpr fun y ↦ (Complex.continuousAt_Gamma _ fun k hk ↦ by
      have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]).comp
      (f := fun y : ℝ ↦ 1 + (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (by fun_prop)).pow 2).mul
      (continuous_iff_continuousAt.mpr fun y ↦ (Complex.continuousAt_Gamma _ fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this; linarith [Nat.cast_nonneg (α := ℝ) k]).comp
        (f := fun y : ℝ ↦ 1 - (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) (by fun_prop))
  refine ⟨hcont, ?_⟩
  obtain ⟨C1, _, hG1⟩ := exists_norm_Gamma_vertical_le_of_pos (by norm_num : (0 : ℝ) < 3 / 2) le_rfl
  obtain ⟨C2, _, hG2⟩ := exists_norm_Gamma_vertical_le_of_pos (by norm_num : (0 : ℝ) < 1 / 2) le_rfl
  refine ((integrable_rpow_mul_exp_neg_abs 2
      (show (0 : ℝ) < 3 * Real.pi / 2 by positivity)).const_mul (C1 ^ 2 * C2)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
  rw [norm_mul, norm_pow,
    show 1 + (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I by push_cast; ring,
    show 1 - (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
      ((1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I by push_cast; ring]
  have h1 : ‖Complex.Gamma (((3 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤
      C1 ^ 2 * (1 + |y|) ^ (2 : ℝ) * Real.exp (-(Real.pi * |y|)) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hG1 (3 / 2) ⟨le_rfl, le_rfl⟩ y) 2).trans_eq ?_
    rw [mul_pow, mul_pow, show (3 / 2 - 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      ← Real.rpow_natCast (1 + |y|) 2, Nat.cast_ofNat, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  have h2 : ‖Complex.Gamma (((1 / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * Complex.I)‖ ≤
      C2 * Real.exp (-(Real.pi * |y| / 2)) := by
    have hb2 := hG2 (1 / 2) ⟨le_rfl, le_rfl⟩ (-y); rw [abs_neg] at hb2
    simpa [show (1 / 2 - 1 / 2 : ℝ) = 0 by norm_num] using hb2
  exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans_eq (by
    rw [show Real.exp (-(3 * Real.pi / 2 * |y|)) =
      Real.exp (-(Real.pi * |y|)) * Real.exp (-(Real.pi * |y| / 2)) by
      rw [← Real.exp_add]; congr 1; ring]; ring)

private lemma printed_mellin_contradiction {c : ℂ} (hc : c ≠ 2) :
    ¬ (∀ x : ℝ, 0 < x →
      c * meijerGLogAt 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
        (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) (1 / 2) (Real.log x : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ)) := by
  intro heq
  let F : ℝ → ℂ := fun x ↦ (1 / 2 : ℂ) * (Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ))
  let ψ : ℂ → ℂ := fun w ↦ c * Complex.meijerGKernel 3 1
    (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0) (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) w
  have hψ_ic := printedIntegrand_half_integrable_and_cont
  have hF_eq : ∀ x : ℝ, 0 < x → F x = mellinInv (1 / 2) ψ x := fun x hx ↦ by
    dsimp only [F]
    rw [← mul_assoc, (heq x hx).symm, meijerGLogAt_def, mellinInv, Complex.real_smul, ← mul_assoc,
      mul_comm c, mul_assoc, show ((1 / (2 * Real.pi) : ℝ) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by
        rw [one_div, Complex.ofReal_inv]]
    congr 1; rw [← MeasureTheory.integral_const_mul]; congr 1; ext y; dsimp only [ψ]
    rw [smul_eq_mul, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      ← Complex.ofReal_log hx.le,
      show (Real.log x : ℂ) * -(((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) =
        -((((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I) * (Real.log x : ℂ)) by ring]; ring
  have hF_mellin := hasMellin_exp_mul_upperIncompleteGamma (ν := 0) (z := ((1 / 2 : ℝ) : ℂ))
    (by norm_num) (by norm_num)
  have hM := mellin_eq_of_eq_mellinInv
    (show Continuous (fun y : ℝ ↦ ψ (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * Complex.I)) from
      continuous_const.mul hψ_ic.1)
    (hψ_ic.2.const_mul c) hF_eq (hF_mellin.1.const_smul (1 / 2 : ℂ))
  have hLHS : mellin F (((1 / 2 : ℝ) : ℂ)) =
      (1 / 2 : ℂ) * ((Real.pi : ℂ) * Complex.Gamma (1 / 2 : ℂ)) := by
    have hsmul : mellin F (((1 / 2 : ℝ) : ℂ)) =
        (1 / 2 : ℂ) * mellin (fun t : ℝ ↦ Complex.exp (t : ℂ) * upperIncompleteGamma 0 (t : ℂ))
          (((1 / 2 : ℝ) : ℂ)) := by
      simpa [F, smul_eq_mul] using mellin_const_smul
        (fun t : ℝ ↦ Complex.exp (t : ℂ) * upperIncompleteGamma 0 (t : ℂ))
        (((1 / 2 : ℝ) : ℂ)) (1 / 2 : ℂ)
    rw [hsmul, hF_mellin.2, sub_zero, Complex.Gamma_one, one_mul, zero_add,
      show (Real.pi : ℂ) * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) / 2 by push_cast; ring,
      Complex.sin_pi_div_two, div_one]; push_cast; rfl
  have hGhalf_ne : Complex.Gamma (1 / 2 : ℂ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hGhalf_sq : Complex.Gamma (1 / 2 : ℂ) ^ 2 = (Real.pi : ℂ) := by
    have h := Complex.Gamma_mul_Gamma_one_sub (1 / 2 : ℂ)
    rwa [show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num,
      show (Real.pi : ℂ) * (1 / 2 : ℂ) = (Real.pi : ℂ) / 2 by ring,
      Complex.sin_pi_div_two, div_one, ← sq] at h
  have hRHS : ψ (((1 / 2 : ℝ) : ℂ)) =
      c * (1 / 4 : ℂ) * ((Real.pi : ℂ) * Complex.Gamma (1 / 2 : ℂ)) := by
    dsimp only [ψ]
    rw [meijerGPrintedIntegrand_one_zero_zero_of_ne_zero (by push_cast; exact hGhalf_ne)]
    push_cast
    rw [show (1 : ℂ) + 1 / 2 = 1 / 2 + 1 by ring, Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num),
      show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, mul_pow, ← hGhalf_sq]; ring
  rw [hLHS, hRHS] at hM
  have hc_eq : (1 / 2 : ℂ) = c * (1 / 4 : ℂ) :=
    mul_right_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hGhalf_ne) hM
  exact hc (by linear_combination -4 * hc_eq)

/-- **Counterexample 1 to the printed Example 5 formula (`arXiv:2312.03261v1`, lines 572–583)**:
at `n = 1, α = ![1], m = 0, s = 0, γ = 1 / 2`, the paper's printed formula
`A * G_{2,3}^{3,1}(a_printed; 0, b_printed | x)` is not identically equal on `x > 0` to the true
Example 3 kernel `(1 / 2) * exp(x) * Γ(0, x)` (`π^{3/2}/4 ≠ π^{3/2}/2`). -/
theorem meijerGPrinted_ne_true_at_one_zero :
    ¬ (∀ x : ℝ, 0 < x →
      gammaRatioConst ![(1 : ℂ)] Fin.elim0 *
        meijerGLogAt 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) (1 / 2) (Real.log x : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ)) := by
  rw [show gammaRatioConst ![(1 : ℂ)] Fin.elim0 = 1 by
    simp [gammaRatioConst_def, Complex.Gamma_one]]
  exact printed_mellin_contradiction (by norm_num)

/-- Principal-branch `Complex.meijerG` form of `meijerGPrinted_ne_true_at_one_zero`. -/
theorem meijerGPrinted_ne_true_at_one_zero_meijerG :
    ¬ (∀ x : ℝ, 0 < x →
      gammaRatioConst ![(1 : ℂ)] Fin.elim0 *
        Complex.meijerG 2 3 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) (-(1 / 2)) (x : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ)) := by
  intro h; apply meijerGPrinted_ne_true_at_one_zero; intro x hx
  rw [Complex.ofReal_log hx.le,
    meijerGLogAt_log_eq_meijerG 3 1 _ _ (1 / 2) (Complex.ofReal_ne_zero.mpr hx.ne')]
  exact h x hx

/-- **Counterexample 2 (missing factor `1 / 2`)**: even after correcting the swapped `0`/`1`
parameter vectors, omitting the `1 / 2` factor in `A * G` disagrees with `h(0, 1)` at
`n = 1, α = ![1], m = 0, s = 0, x = 1`. -/
theorem meijerG_unhalved_ne_true_at_one_zero :
    gammaRatioConst ![(1 : ℂ)] Fin.elim0 *
        meijerGLogAt 3 1 (meijerGParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGParamsB ![(1 : ℂ)] Fin.elim0 0) (1 / 2) 0 ≠
      (1 / 2 : ℂ) * Complex.Gamma 1 * Complex.exp (Complex.exp 0) *
        upperIncompleteGammaLog 0 0 := by
  have htrue := half_mul_meijerGLogAt_one_zero_eq_incompleteGamma (s := 0) (γ := 1 / 2) (u := 0)
    (by norm_num) (by norm_num) (by simp [Real.pi_pos])
  simp only [neg_zero, zero_div, add_zero] at htrue
  intro hEq
  have hval_zero : (1 / 2 : ℂ) * Complex.Gamma 1 * Complex.exp (Complex.exp 0) *
      upperIncompleteGammaLog 0 0 = 0 := by
    linear_combination 2 * htrue.symm - hEq.symm
  have hG01 : upperIncompleteGammaLog 0 0 = (Real.upperIncompleteGamma 0 1 : ℂ) := by
    have h1 := upperIncompleteGamma_ofReal 0 zero_lt_one
    rwa [Complex.ofReal_zero, Complex.ofReal_one, upperIncompleteGamma_of_ne_zero _ one_ne_zero,
      Complex.log_one] at h1
  rw [Complex.Gamma_one, hG01] at hval_zero
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) one_ne_zero) (Complex.exp_ne_zero _))
    (Complex.ofReal_ne_zero.mpr Real.upperIncompleteGamma_zero_one_pos.ne') hval_zero

/-- Principal-branch `Complex.meijerG` form of `meijerG_unhalved_ne_true_at_one_zero`. -/
theorem meijerG_unhalved_ne_true_at_one_zero_meijerG :
    gammaRatioConst ![(1 : ℂ)] Fin.elim0 *
        Complex.meijerG 2 3 3 1 (meijerGParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGParamsB ![(1 : ℂ)] Fin.elim0 0) (-(1 / 2)) 1 ≠
      (1 / 2 : ℂ) * Complex.Gamma 1 * Complex.exp (Complex.exp 0) *
        upperIncompleteGammaLog 0 0 := by
  rw [← meijerGLogAt_log_eq_meijerG 3 1 _ _ (1 / 2) one_ne_zero, Complex.log_one]
  exact meijerG_unhalved_ne_true_at_one_zero

/-- **Counterexample 3 (swapped `0`/`1` entries alone)**: even after restoring the `1 / 2`
prefactor, the paper's printed swapped `0`/`1` vectors still disagree with the true Example 3
kernel on `x > 0` (Mellin transforms at `w = 1/2`: `π^{3/2}/8 ≠ π^{3/2}/2`). -/
theorem meijerG_swapped_ab_ne_true_at_one_zero :
    ¬ (∀ x : ℝ, 0 < x →
      (gammaRatioConst ![(1 : ℂ)] Fin.elim0 / 2) *
        meijerGLogAt 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) (1 / 2) (Real.log x : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ)) := by
  rw [show gammaRatioConst ![(1 : ℂ)] Fin.elim0 / 2 = 1 / 2 by
    simp [gammaRatioConst_def, Complex.Gamma_one]]
  exact printed_mellin_contradiction (by norm_num)

/-- Principal-branch `Complex.meijerG` form of `meijerG_swapped_ab_ne_true_at_one_zero`. -/
theorem meijerG_swapped_ab_ne_true_at_one_zero_meijerG :
    ¬ (∀ x : ℝ, 0 < x →
      (gammaRatioConst ![(1 : ℂ)] Fin.elim0 / 2) *
        Complex.meijerG 2 3 3 1 (meijerGPrintedParamsA ![(1 : ℂ)] Fin.elim0 0)
          (meijerGPrintedParamsB ![(1 : ℂ)] Fin.elim0 0) (-(1 / 2)) (x : ℂ) =
      (1 / 2 : ℂ) * Complex.exp (x : ℂ) * upperIncompleteGamma 0 (x : ℂ)) := by
  intro h; apply meijerG_swapped_ab_ne_true_at_one_zero; intro x hx
  rw [Complex.ofReal_log hx.le,
    meijerGLogAt_log_eq_meijerG 3 1 _ _ (1 / 2) (Complex.ofReal_ne_zero.mpr hx.ne')]
  exact h x hx

end Papers.arxiv_2312_03261

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason M. Klusowski, Jonathan W. Siegel,
   "Sharp Convergence Rates for Matching Pursuit", arXiv:2307.07679 (v3),
   https://arxiv.org/abs/2307.07679, DOI: https://doi.org/10.1109/tit.2025.3564227.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Logarithmic Riemann-Sum Estimates and Fixed-Point Iteration

Formalizes the logarithmic Riemann-sum estimate, fixed-point iteration lemma, and supporting
Riemann-sum, regularity, and asymptotic helpers in Section 3.4 of Klusowski and Siegel
(`arXiv:2307.07679v3`):
1. Regularity of `φ` and `φ(x) / x` (`phi_bounds_and_lipschitz`, `phi_div_id_lipschitz`,
   `intervalIntegrable_of_continuousOn_Icc`, `upper_log_integral_lipschitz`).
2. `phi_integral_estimates` (`Lemma phi-integral-estimates`) and `sum_Icc_succ_n_sub_integral_le`:
   uniform `O(k⁻¹)` comparison between `∑ (1 / j) φ(k / j)` and `∫ (φ(x) / x) dx`.
3. `recFuncPhi` and `recursive_function_lemma` (`Lemma recursive-function-lemma`): convergence
   `(recFuncPhi β φ)^[n] 0 → 1` via two-step contraction.
4. Riemann-sum and asymptotic limit helpers (`lt_of_ceil_add_two_le`, `cast_sub_one_real`,
   `riemann_sum_Icc_sub_integral_le`, `tendsto_riemann_sum_Icc_sub_one`,
   `tendsto_of_sub_isBigO_neg`).

Every result in this module is proved unconditionally under standard Lean axioms.

## Main declarations

* `phi_bounds_and_lipschitz`, `phi_div_id_lipschitz`, `intervalIntegrable_of_continuousOn_Icc`,
  `upper_log_integral_lipschitz`
* `phi_integral_estimates`, `sum_Icc_succ_n_sub_integral_le`
* `recFuncPhi`, `recFuncPhi_def`, `exists_phi_ne_zero_and_integral_pos`, `recFuncPhi_eq_mobius`,
  `recursive_function_lemma`
* `lt_of_ceil_add_two_le`, `cast_sub_one_real`, `riemann_sum_Icc_sub_integral_le`,
  `tendsto_riemann_sum_Icc_sub_one`, `tendsto_of_sub_isBigO_neg`

## Source correspondence

`matching-pursuit.tex` (`arXiv:2307.07679v3`):
* `phi-integral-estimates` (lines 664–696), `F-phi-s-definition-761` (line 770),
  `recursive-function-lemma` (lines 781–796).
-/

public section

noncomputable section

open scoped Topology
open Asymptotics Filter MeasureTheory Set

namespace Papers.arxiv_2307_07679

/-! ### 1. Regularity of `φ(x) / x` and Logarithmic Riemann-Sum Estimates -/

/-- Uniform sup, derivative, and Lipschitz bounds for a `C^∞` function on `[0, 1]`. -/
theorem phi_bounds_and_lipschitz {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1)) :
    ∃ M₀ ≥ 0, ∃ M₁ ≥ 0,
      (∀ x ∈ Icc 0 1, |φ x| ≤ M₀) ∧
      (∀ x ∈ Icc 0 1, |derivWithin φ (Icc 0 1) x| ≤ M₁) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |φ y - φ x| ≤ M₁ * |y - x|) := by
  have hφ_cont : ContinuousOn φ (Icc 0 1) := hφ_smooth.continuousOn
  have hφ_diff : DifferentiableOn ℝ φ (Icc 0 1) := hφ_smooth.differentiableOn (by simp)
  have hφ'_cont : ContinuousOn (derivWithin φ (Icc 0 1)) (Icc 0 1) :=
    hφ_smooth.continuousOn_derivWithin uniqueDiffOn_Icc_zero_one (by simp)
  obtain ⟨x₀, hx₀, hmax₀⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hφ_cont.norm
  obtain ⟨x₁, hx₁, hmax₁⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hφ'_cont.norm
  refine ⟨‖φ x₀‖, norm_nonneg _, ‖derivWithin φ (Icc 0 1) x₁‖, norm_nonneg _,
    fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa [Real.norm_eq_abs] using isMaxOn_iff.mp hmax₀ x hx
  · simpa [Real.norm_eq_abs] using isMaxOn_iff.mp hmax₁ x hx
  · have hmv := Convex.norm_image_sub_le_of_norm_derivWithin_le hφ_diff
      (fun z hz ↦ isMaxOn_iff.mp hmax₁ z hz) (convex_Icc 0 1) hx hy
    simpa [Real.norm_eq_abs] using hmv

/-- Positivity, upper bound, Lipschitz bound, and continuity of `φ(x) / x` on `[0, 1]`. -/
theorem phi_div_id_lipschitz {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ Mψ ≥ 0, ∃ Lψ ≥ 0,
      (∀ x ∈ Icc 0 1, 0 ≤ φ x / x ∧ φ x / x ≤ Mψ) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |φ y / y - φ x / x| ≤ Lψ * |y - x|) ∧
      ContinuousOn (fun x ↦ φ x / x) (Icc 0 1) := by
  obtain ⟨M₀, hM₀, M₁, hM₁, hb₀, _, hlip⟩ := phi_bounds_and_lipschitz hφ_smooth
  have hδ₀ : 0 < δ := hδ.1
  have hδ₁ : δ < 1 := hδ.2
  set Mψ : ℝ := M₀ / δ
  set Lψ : ℝ := M₁ / δ + 2 * M₀ / δ ^ 2
  have hbound : ∀ x ∈ Icc 0 1, 0 ≤ φ x / x ∧ φ x / x ≤ Mψ := fun x hx ↦ by
    rcases le_or_gt x δ with hxδ | hxδ
    · rw [hφ_zero x ⟨hx.1, hxδ⟩, zero_div]
      exact ⟨le_rfl, by positivity⟩
    · refine ⟨div_nonneg (hφ_nonneg x hx) (by linarith), ?_⟩
      have hφx : φ x ≤ M₀ := (le_abs_self _).trans (hb₀ x hx)
      calc φ x / x ≤ M₀ / x := div_le_div_of_nonneg_right hφx (by linarith)
        _ ≤ M₀ / δ := div_le_div_of_nonneg_left hM₀ hδ₀ hxδ.le
  have haux : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, x ≤ y → |φ y / y - φ x / x| ≤ Lψ * (y - x) := by
    intro x hx y hy hxy
    rcases le_or_gt y δ with hyδ | hyδ
    · rw [hφ_zero y ⟨hy.1, hyδ⟩, hφ_zero x ⟨hx.1, hxy.trans hyδ⟩, zero_div, zero_div, sub_self,
        abs_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hxy)
    · rcases le_or_gt (δ / 2) x with hxδ | hxδ
      · have hx_pos : 0 < x := by linarith
        have hy_pos : 0 < y := by linarith
        rw [show φ y / y - φ x / x = (φ y - φ x) / y + φ x * (x - y) / (x * y) by
          field_simp [hx_pos.ne', hy_pos.ne']; ring]
        have htri := abs_add_le ((φ y - φ x) / y) (φ x * (x - y) / (x * y))
        have ht1 : |(φ y - φ x) / y| ≤ (M₁ / δ) * (y - x) := by
          rw [abs_div, abs_of_pos hy_pos]
          calc |φ y - φ x| / y ≤ (M₁ * |y - x|) / y :=
                div_le_div_of_nonneg_right (hlip x hx y hy) hy_pos.le
            _ = (M₁ / y) * (y - x) := by rw [abs_of_nonneg (sub_nonneg.mpr hxy)]; ring
            _ ≤ (M₁ / δ) * (y - x) := mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_left hM₁ hδ₀ hyδ.le) (sub_nonneg.mpr hxy)
        have ht2 : |φ x * (x - y) / (x * y)| ≤ (2 * M₀ / δ ^ 2) * (y - x) := by
          rw [abs_div, abs_mul, abs_of_pos (mul_pos hx_pos hy_pos),
            show |x - y| = y - x by rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hxy)]]
          have hxy_lb : δ ^ 2 / 2 ≤ x * y := by nlinarith
          calc |φ x| * (y - x) / (x * y)
              ≤ (M₀ * (y - x)) / (x * y) := div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hb₀ x hx) (sub_nonneg.mpr hxy)) (by positivity)
            _ ≤ (M₀ * (y - x)) / (δ ^ 2 / 2) := div_le_div_of_nonneg_left
                (mul_nonneg hM₀ (sub_nonneg.mpr hxy)) (by positivity) hxy_lb
            _ = (2 * M₀ / δ ^ 2) * (y - x) := by ring
        dsimp [Lψ]
        linarith
      · rw [hφ_zero x ⟨hx.1, by linarith⟩, zero_div, sub_zero, abs_of_nonneg (hbound y hy).1]
        have hdiff_lb : δ / 2 ≤ y - x := by linarith
        have h1 : φ y / y ≤ M₀ / δ := (hbound y hy).2
        have h2 : M₀ / δ ≤ (2 * M₀ / δ ^ 2) * (y - x) := by
          calc M₀ / δ = (2 * M₀ / δ ^ 2) * (δ / 2) := by field_simp [hδ₀.ne']
            _ ≤ (2 * M₀ / δ ^ 2) * (y - x) := mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
        have h3 : (2 * M₀ / δ ^ 2) * (y - x) ≤ Lψ * (y - x) :=
          mul_le_mul_of_nonneg_right (by dsimp [Lψ]; linarith [div_nonneg hM₁ hδ₀.le])
            (sub_nonneg.mpr hxy)
        linarith
  have hlip_symm : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |φ y / y - φ x / x| ≤ Lψ * |y - x| := by
    intro x hx y hy
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
      exact haux x hx y hy hxy
    · rw [abs_sub_comm (φ y / y), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
      exact haux y hy x hx hyx
  have hcont : ContinuousOn (fun x ↦ φ x / x) (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Lψ + 1), by positivity, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip_symm x hx y hy
    have h2 : Lψ * |y - x| < (Lψ + 1) * (ε / (Lψ + 1)) := by
      have hL_pos : 0 < Lψ + 1 := by positivity
      nlinarith [abs_nonneg (y - x)]
    have h3 : (Lψ + 1) * (ε / (Lψ + 1)) = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  exact ⟨Mψ, by positivity, Lψ, by positivity, hbound, hlip_symm, hcont⟩

private lemma uIcc_subset_Icc_zero_one {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : uIcc a b ⊆ Icc 0 1 := fun _ hz ↦
  ⟨(le_min ha.1 hb.1).trans hz.1, hz.2.trans (max_le ha.2 hb.2)⟩

/-- Interval integrability on `[a, b] ⊆ [0, 1]` from continuity on `[0, 1]`. -/
theorem intervalIntegrable_of_continuousOn_Icc {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 1)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : IntervalIntegrable g volume a b :=
  (hg.mono (uIcc_subset_Icc_zero_one ha hb)).intervalIntegrable

private lemma sum_Ico_sub_telescope (f : ℕ → ℝ) {l n : ℕ} (hln : l ≤ n) :
    ∑ j ∈ Finset.Ico l n, (f j - f (j + 1)) = f l - f n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show l + (d + 1) = (l + d) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right l d),
      ih (Nat.le_add_right l d)]
    ring

private lemma integral_split_harmonic_grid {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {k l d : ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ l) :
    ∫ x in ((k : ℝ) / ((l + d : ℕ) : ℝ))..((k : ℝ) / (l : ℝ)), g x =
      ∑ j ∈ Finset.Ico l (l + d),
        ∫ x in ((k : ℝ) / ((j + 1 : ℕ) : ℝ))..((k : ℝ) / (j : ℝ)), g x := by
  have hmem : ∀ m : ℕ, k ≤ m → (k : ℝ) / (m : ℝ) ∈ Icc (0 : ℝ) 1 := fun m hkm ↦ by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    exact ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hkm)⟩
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show l + (d + 1) = (l + d) + 1 by omega, Finset.sum_Ico_succ_top (Nat.le_add_right l d),
      ← ih, add_comm (∫ _ in _.._, _)]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hg (hmem ((l + d) + 1) (by omega))
        (hmem (l + d) (by omega)))
      (intervalIntegrable_of_continuousOn_Icc hg (hmem (l + d) (by omega)) (hmem l hkl))).symm

/-- Logarithmic Riemann-sum estimate (`Lemma phi-integral-estimates`): if `φ : ℝ → ℝ` is `C^∞` and
nonnegative on `[0, 1]` and vanishes on `[0, δ]` for some `δ ∈ (0, 1)`, there exists `C ≥ 0`
depending only on `φ` such that for all `1 ≤ k ≤ l ≤ n`,
`|∑_{j=l}^{n-1} (1 / j) φ(k / j) - ∫_{k/n}^{k/l} (φ(x) / x) dx| ≤ C * k⁻¹`. -/
theorem phi_integral_estimates {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ C ≥ 0, ∀ ⦃k l n : ℕ⦄, 1 ≤ k → k ≤ l → l ≤ n →
      |(∑ j ∈ Finset.Icc l (n - 1), (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
        ∫ x in ((k : ℝ) / (n : ℝ))..((k : ℝ) / (l : ℝ)), φ x / x| ≤ C * (k : ℝ)⁻¹ := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨M₀, hM₀, _, _, hb₀, _, _⟩ := phi_bounds_and_lipschitz hφ_smooth
  obtain ⟨_, _, Lψ, hLψ, _, hlipψ, hcontψ⟩ :=
    phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  refine ⟨M₀ + Lψ, by positivity, fun k l n hk1 hkl hln ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hIcc_eq : Finset.Icc l (n - 1) = Finset.Ico l n := by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln
  rw [hIcc_eq, integral_split_harmonic_grid hcontψ hk1 hkl, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j ∈ Finset.Ico l (l + d),
      |(1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) -
        ∫ x in ((k : ℝ) / ((j + 1 : ℕ) : ℝ))..((k : ℝ) / (j : ℝ)), φ x / x| ≤
      M₀ * ((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) +
        (Lψ * (k : ℝ)⁻¹) * (((k : ℝ) / (j : ℝ)) - ((k : ℝ) / ((j + 1 : ℕ) : ℝ))) := by
    intro j hj
    rw [Finset.mem_Ico] at hj
    have hj_ge_k : k ≤ j := hkl.trans hj.1
    have hj_pos : (0 : ℝ) < j := by exact_mod_cast (by omega : 0 < j)
    have hjp1_pos : (0 : ℝ) < (j + 1 : ℕ) := by positivity
    set a : ℝ := (k : ℝ) / ((j + 1 : ℕ) : ℝ)
    set b : ℝ := (k : ℝ) / (j : ℝ)
    have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hjp1_pos).mpr (by exact_mod_cast (by omega : k ≤ j + 1))⟩
    have hb_mem : b ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hj_pos).mpr (by exact_mod_cast hj_ge_k)⟩
    have hab : a ≤ b := div_le_div_of_nonneg_left hk_pos.le hj_pos (by exact_mod_cast Nat.le_succ j)
    have hba_eq : b - a = (k : ℝ) / ((j : ℝ) * ((j + 1 : ℕ) : ℝ)) := by
      dsimp [a, b]; push_cast; field_simp [hj_pos.ne', (show (j : ℝ) + 1 ≠ 0 by positivity)]; ring
    have hba_le : b - a ≤ (k : ℝ)⁻¹ := by
      rw [hba_eq, inv_eq_one_div, div_le_div_iff₀ (mul_pos hj_pos hjp1_pos) hk_pos]
      have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj_ge_k
      have hkj1 : (k : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ j + 1)
      nlinarith
    have hconst_int : ∫ _x in a..b, (φ b / b) = (1 / ((j + 1 : ℕ) : ℝ)) * φ b := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hba_eq]
      dsimp [b]
      field_simp [hk_pos.ne', hj_pos.ne', hjp1_pos.ne']
    have hint_diff :
        (∫ _x in a..b, (φ b / b)) - (∫ x in a..b, φ x / x) =
          ∫ x in a..b, (φ b / b - φ x / x) :=
      (intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_of_continuousOn_Icc hcontψ ha_mem hb_mem)).symm
    rw [show (1 / (j : ℝ)) * φ b - (∫ x in a..b, φ x / x) =
        ((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) * φ b +
          ((∫ _x in a..b, (φ b / b)) - (∫ x in a..b, φ x / x)) by rw [hconst_int]; ring,
      hint_diff]
    have htri := abs_add_le (((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) * φ b)
      (∫ x in a..b, (φ b / b - φ x / x))
    have ht1 : |((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) * φ b| ≤
        M₀ * ((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) := by
      have hdiff_nonneg : 0 ≤ (1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ)) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hj_pos (by exact_mod_cast Nat.le_succ j))
      rw [abs_mul, abs_of_nonneg hdiff_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb₀ b hb_mem) hdiff_nonneg
    have ht2 : |∫ x in a..b, (φ b / b - φ x / x)| ≤ (Lψ * (k : ℝ)⁻¹) * (b - a) := by
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := Lψ * (k : ℝ)⁻¹) (f := fun x ↦ φ b / b - φ x / x) fun x hx ↦ by
          rw [uIoc_of_le hab] at hx
          have hx_mem : x ∈ Icc (0 : ℝ) 1 := ⟨ha_mem.1.trans hx.1.le, hx.2.trans hb_mem.2⟩
          rw [Real.norm_eq_abs, abs_sub_comm]
          calc |φ x / x - φ b / b| ≤ Lψ * |x - b| := hlipψ b hb_mem x hx_mem
            _ = Lψ * (b - x) := by
                rw [← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hx.2)]
            _ ≤ Lψ * (b - a) := mul_le_mul_of_nonneg_left (by linarith [hx.1]) hLψ
            _ ≤ Lψ * (k : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hba_le hLψ
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hnorm
    linarith
  calc ∑ j ∈ Finset.Ico l (l + d),
          |(1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ)) -
            ∫ x in ((k : ℝ) / ((j + 1 : ℕ) : ℝ))..((k : ℝ) / (j : ℝ)), φ x / x|
      ≤ ∑ j ∈ Finset.Ico l (l + d),
          (M₀ * ((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ))) +
            (Lψ * (k : ℝ)⁻¹) * (((k : ℝ) / (j : ℝ)) - ((k : ℝ) / ((j + 1 : ℕ) : ℝ)))) :=
        Finset.sum_le_sum hterm
    _ = M₀ * (∑ j ∈ Finset.Ico l (l + d), ((1 / (j : ℝ)) - (1 / ((j + 1 : ℕ) : ℝ)))) +
          (Lψ * (k : ℝ)⁻¹) *
            (∑ j ∈ Finset.Ico l (l + d),
              (((k : ℝ) / (j : ℝ)) - ((k : ℝ) / ((j + 1 : ℕ) : ℝ)))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = M₀ * ((1 / (l : ℝ)) - (1 / ((l + d : ℕ) : ℝ))) +
          (Lψ * (k : ℝ)⁻¹) * (((k : ℝ) / (l : ℝ)) - ((k : ℝ) / ((l + d : ℕ) : ℝ))) := by
        rw [sum_Ico_sub_telescope (fun m : ℕ ↦ 1 / (m : ℝ)) (Nat.le_add_right l d),
          sum_Ico_sub_telescope (fun m : ℕ ↦ (k : ℝ) / (m : ℝ)) (Nat.le_add_right l d)]
    _ ≤ M₀ * (k : ℝ)⁻¹ + (Lψ * (k : ℝ)⁻¹) * 1 := by
        have hl_pos : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
        have h1 : (1 / (l : ℝ)) - (1 / ((l + d : ℕ) : ℝ)) ≤ (k : ℝ)⁻¹ := by
          have hnonneg : 0 ≤ 1 / ((l + d : ℕ) : ℝ) := by positivity
          have hkl' : 1 / (l : ℝ) ≤ (k : ℝ)⁻¹ := by
            rw [inv_eq_one_div]
            exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast hkl)
          linarith
        have h2 : ((k : ℝ) / (l : ℝ)) - ((k : ℝ) / ((l + d : ℕ) : ℝ)) ≤ 1 := by
          have hnonneg : 0 ≤ (k : ℝ) / ((l + d : ℕ) : ℝ) := by positivity
          have hkl' : (k : ℝ) / (l : ℝ) ≤ 1 := (div_le_one hl_pos).mpr (by exact_mod_cast hkl)
          linarith
        exact add_le_add (mul_le_mul_of_nonneg_left h1 hM₀)
          (mul_le_mul_of_nonneg_left h2 (by positivity))
    _ = (M₀ + Lψ) * (k : ℝ)⁻¹ := by ring

/-! ### 2. Fixed-Point Iteration `F_{φ, s}` (`Lemma recursive-function-lemma`) -/

/-- The fixed-point iteration function `F_{φ, s}(α)` from `\eqref{F-phi-s-definition-761}`:
`recFuncPhi β φ α = (β / (1 - 2β)) * (∫_0^1 φ(x) (1 + α ∫_x^1 (φ(z) / z) dz) dx)⁻¹`. -/
def recFuncPhi (β : ℝ) (φ : ℝ → ℝ) (α : ℝ) : ℝ :=
  (β / (1 - 2 * β)) * (∫ x in (0 : ℝ)..1, φ x * (1 + α * ∫ z in x..1, φ z / z))⁻¹

/-- Definitional equation for `recFuncPhi`. -/
theorem recFuncPhi_def (β : ℝ) (φ : ℝ → ℝ) (α : ℝ) :
    recFuncPhi β φ α =
      (β / (1 - 2 * β)) * (∫ x in (0 : ℝ)..1, φ x * (1 + α * ∫ z in x..1, φ z / z))⁻¹ := by
  simp only [recFuncPhi]

/-- Nonnegativity, bound, Lipschitz bound, and continuity of `x ↦ ∫ z in x..1, φ z / z`. -/
theorem upper_log_integral_lipschitz {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ Mψ ≥ 0,
      (∀ x ∈ Icc 0 1, 0 ≤ ∫ z in x..1, φ z / z) ∧
      (∀ x ∈ Icc 0 1, (∫ z in x..1, φ z / z) ≤ Mψ) ∧
      (∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
        |(∫ z in x..1, φ z / z) - (∫ z in y..1, φ z / z)| ≤ Mψ * |y - x|) ∧
      ContinuousOn (fun x ↦ ∫ z in x..1, φ z / z) (Icc 0 1) := by
  obtain ⟨Mψ, hMψ, _, _, hbound, _, hcontψ⟩ :=
    phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hnonneg : ∀ x ∈ Icc 0 1, 0 ≤ ∫ z in x..1, φ z / z := fun x hx ↦
    intervalIntegral.integral_nonneg hx.2 fun z hz ↦ (hbound z ⟨hx.1.trans hz.1, hz.2⟩).1
  have hlip : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1,
      |(∫ z in x..1, φ z / z) - (∫ z in y..1, φ z / z)| ≤ Mψ * |y - x| := by
    intro x hx y hy
    have hsplit : (∫ z in x..y, φ z / z) + (∫ z in y..1, φ z / z) = ∫ z in x..1, φ z / z :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Icc hcontψ hx hy)
        (intervalIntegrable_of_continuousOn_Icc hcontψ hy ⟨zero_le_one, le_rfl⟩)
    rw [show (∫ z in x..1, φ z / z) - (∫ z in y..1, φ z / z) = ∫ z in x..y, φ z / z by
      linarith]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (C := Mψ)
      (f := fun z ↦ φ z / z) fun z hz ↦ by
        have hz_mem : z ∈ Icc (0 : ℝ) 1 :=
          uIcc_subset_Icc_zero_one hx hy (uIoc_subset_uIcc hz)
        rw [Real.norm_eq_abs, abs_of_nonneg (hbound z hz_mem).1]
        exact (hbound z hz_mem).2
    simpa [Real.norm_eq_abs] using hnorm
  have hub : ∀ x ∈ Icc 0 1, (∫ z in x..1, φ z / z) ≤ Mψ := fun x hx ↦ by
    have h := hlip x hx 1 ⟨zero_le_one, le_rfl⟩
    simp only [intervalIntegral.integral_same, sub_zero] at h
    have hle : |1 - x| ≤ 1 := by rw [abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1]
    calc (∫ z in x..1, φ z / z) ≤ |∫ z in x..1, φ z / z| := le_abs_self _
      _ ≤ Mψ * |1 - x| := h
      _ ≤ Mψ * 1 := mul_le_mul_of_nonneg_left hle hMψ
      _ = Mψ := mul_one Mψ
  have hcont : ContinuousOn (fun x ↦ ∫ z in x..1, φ z / z) (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro x hx ε hε
    refine ⟨ε / (Mψ + 1), by positivity, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have h1 := hlip y hy x hx
    have h2 : Mψ * |x - y| < (Mψ + 1) * (ε / (Mψ + 1)) := by
      rw [abs_sub_comm]
      nlinarith [abs_nonneg (y - x)]
    have h3 : (Mψ + 1) * (ε / (Mψ + 1)) = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  exact ⟨Mψ, hMψ, hnonneg, hub, hlip, hcont⟩

/-- Nonvanishing and strict integral positivity from the `φ` normalization equation. -/
theorem exists_phi_ne_zero_and_integral_pos {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    {φ : ℝ → ℝ} (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β)) :
    (∃ x ∈ Icc 0 1, φ x ≠ 0) ∧ 0 < ∫ x in (0 : ℝ)..1, φ x := by
  have hA_pos : 0 < β / (1 - 2 * β) := div_pos hβ₀ (by linarith)
  have hex : ∃ x ∈ Icc 0 1, φ x ≠ 0 := by
    by_contra hzero
    push Not at hzero
    have hint0 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = 0 := by
      have hcongr : EqOn (fun x ↦ φ x * (1 + ∫ z in x..1, φ z / z)) (fun _ ↦ 0)
          (uIcc (0 : ℝ) 1) := fun x hx ↦ by
        rw [uIcc_of_le zero_le_one] at hx
        dsimp only
        rw [hzero x hx, zero_mul]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
    linarith
  have ⟨x₀, hx₀, hne⟩ := hex
  have hpos₀ : 0 < φ x₀ := lt_of_le_of_ne (hφ_nonneg x₀ hx₀) hne.symm
  have hB_pos : 0 < ∫ x in (0 : ℝ)..1, φ x :=
    intervalIntegral.integral_pos zero_lt_one hφ_smooth.continuousOn
      (fun x hx ↦ hφ_nonneg x ⟨hx.1.le, hx.2⟩) ⟨x₀, hx₀, hpos₀⟩
  exact ⟨hex, hB_pos⟩

/-- Möbius fractional representation of `recFuncPhi β φ α`. -/
theorem recFuncPhi_eq_mobius {β : ℝ} {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0) (α : ℝ) :
    recFuncPhi β φ α =
      (β / (1 - 2 * β)) /
        ((∫ x in (0 : ℝ)..1, φ x) +
          (∫ x in (0 : ℝ)..1, φ x * ∫ z in x..1, φ z / z) * α) := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨_, _, _, _, _, hJ_cont⟩ := upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  have hφ_cont : ContinuousOn φ (Icc 0 1) := hφ_smooth.continuousOn
  have h1 : IntervalIntegrable φ volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc hφ_cont ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have h2 : IntervalIntegrable (fun x ↦ φ x * ∫ z in x..1, φ z / z) volume 0 1 :=
    intervalIntegrable_of_continuousOn_Icc (hφ_cont.mul hJ_cont)
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hlin : (∫ x in (0 : ℝ)..1, φ x * (1 + α * ∫ z in x..1, φ z / z)) =
      (∫ x in (0 : ℝ)..1, φ x) +
        (∫ x in (0 : ℝ)..1, φ x * ∫ z in x..1, φ z / z) * α := by
    have heq : (fun x ↦ φ x * (1 + α * ∫ z in x..1, φ z / z)) =
        fun x ↦ φ x + α * (φ x * ∫ z in x..1, φ z / z) := by ext x; ring
    rw [heq, intervalIntegral.integral_add h1 (h2.const_mul α),
      intervalIntegral.integral_const_mul]
    ring
  rw [recFuncPhi_def, hlin, ← div_eq_mul_inv]

/-- Convergence of the fixed-point iteration `F_{φ, s}^n(0) → 1` (`Lemma recursive-function-lemma`)
under the normalization condition `\eqref{phi-integral-condition-1}`. -/
theorem recursive_function_lemma {β : ℝ} (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2) {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    (hφ_vanish : ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Icc 0 δ, φ x = 0)
    (hφ_eq1 : (∫ x in (0 : ℝ)..1, φ x * (1 + ∫ z in x..1, φ z / z)) = β / (1 - 2 * β)) :
    Tendsto (fun n : ℕ ↦ (recFuncPhi β φ)^[n] 0) atTop (𝓝 1) := by
  obtain ⟨δ, hδ, hφ_zero⟩ := hφ_vanish
  obtain ⟨_, _, hJ_nonneg, _, _, _⟩ := upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨_, hB_pos⟩ := exists_phi_ne_zero_and_integral_pos hβ₀ hβ₁ hφ_smooth hφ_nonneg hφ_eq1
  set B : ℝ := ∫ x in (0 : ℝ)..1, φ x
  set C : ℝ := ∫ x in (0 : ℝ)..1, φ x * ∫ z in x..1, φ z / z
  have hC_nonneg : 0 ≤ C := intervalIntegral.integral_nonneg zero_le_one fun x hx ↦
    mul_nonneg (hφ_nonneg x hx) (hJ_nonneg x hx)
  have hAB : B + C = β / (1 - 2 * β) := by
    have hm := recFuncPhi_eq_mobius (β := β) hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ 1
    rw [recFuncPhi_def] at hm
    simp only [one_mul, mul_one] at hm
    rw [hφ_eq1] at hm
    have hA_pos : 0 < β / (1 - 2 * β) := div_pos hβ₀ (by linarith)
    have hinv : (β / (1 - 2 * β)) * (β / (1 - 2 * β))⁻¹ = 1 := mul_inv_cancel₀ hA_pos.ne'
    rw [hinv] at hm
    exact (div_eq_one_iff_eq (by linarith)).mp hm.symm |>.symm
  have hF_form : ∀ α : ℝ, recFuncPhi β φ α = (B + C) / (B + C * α) := fun α ↦ by
    rw [recFuncPhi_eq_mobius hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩ α, ← hAB]
  have hF_nonneg : ∀ α ≥ 0, 0 ≤ recFuncPhi β φ α := fun α hα ↦ by
    rw [hF_form α]
    exact div_nonneg (by linarith) (by nlinarith)
  set r : ℝ := C ^ 2 / (C ^ 2 + B ^ 2)
  have hr_nonneg : 0 ≤ r := by positivity
  have hr_lt_one : r < 1 := (div_lt_one (by positivity)).mpr (by nlinarith)
  have hcontract : ∀ α ≥ 0, |recFuncPhi β φ (recFuncPhi β φ α) - 1| ≤ r * |α - 1| := by
    intro α hα
    have hden1 : 0 < B + C * α := by nlinarith
    have hBC_nonneg : 0 ≤ B * C * α + B * C := by positivity
    have hden2 : 0 < C ^ 2 + B ^ 2 + B * C * α + B * C := by positivity
    have hid : recFuncPhi β φ (recFuncPhi β φ α) - 1 =
        (C ^ 2 * (α - 1)) / (C ^ 2 + B ^ 2 + B * C * α + B * C) := by
      rw [hF_form (recFuncPhi β φ α), hF_form α]
      have hden_inner : B + C * ((B + C) / (B + C * α)) ≠ 0 := by positivity
      field_simp [hden1.ne', hden_inner, hden2.ne']
      ring
    rw [hid, abs_div, abs_mul, abs_of_nonneg (sq_nonneg C), abs_of_pos hden2, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg (α - 1))
    exact div_le_div_of_nonneg_left (sq_nonneg C) (by positivity) (by linarith)
  have hiter_nonneg : ∀ n : ℕ, 0 ≤ (recFuncPhi β φ)^[n] 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hF_nonneg _ ih
  have heven : ∀ m : ℕ, |(recFuncPhi β φ)^[2 * m] 0 - 1| ≤ r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply', Function.iterate_one, pow_succ']
      exact (hcontract _ (hiter_nonneg (2 * m))).trans (mul_le_mul_of_nonneg_left ih hr_nonneg)
  have hodd : ∀ m : ℕ, |(recFuncPhi β φ)^[2 * m + 1] 0 - 1| ≤ r ^ m * |recFuncPhi β φ 0 - 1| := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, Function.iterate_add_apply,
        Function.iterate_succ_apply', Function.iterate_one, pow_succ', mul_assoc]
      exact (hcontract _ (hiter_nonneg (2 * m + 1))).trans
        (mul_le_mul_of_nonneg_left ih hr_nonneg)
  set M_init : ℝ := max 1 |recFuncPhi β φ 0 - 1|
  have hpow : Tendsto (fun n : ℕ ↦ M_init * r ^ (n / 2)) atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one).comp
        (tendsto_atTop_atTop_of_monotone (fun a b hab ↦ Nat.div_le_div_right hab)
          fun b ↦ ⟨2 * b, by omega⟩))
  rw [Metric.tendsto_atTop] at hpow ⊢
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := hpow ε hε
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hb := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hb
  rw [Real.dist_eq]
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : (2 * m) / 2 = m := by omega
    rw [hm] at hb
    calc |(recFuncPhi β φ)^[2 * m] 0 - 1| ≤ 1 * r ^ m := by simpa using heven m
      _ ≤ M_init * r ^ m := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr_nonneg m)
      _ < ε := hb
  · have hm : (2 * m + 1) / 2 = m := by omega
    rw [hm] at hb
    calc |(recFuncPhi β φ)^[2 * m + 1] 0 - 1|
        ≤ r ^ m * |recFuncPhi β φ 0 - 1| := hodd m
      _ = |recFuncPhi β φ 0 - 1| * r ^ m := mul_comm _ _
      _ ≤ M_init * r ^ m := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hr_nonneg m)
      _ < ε := hb

/-! ### 3. Riemann-Sum and Asymptotic Helpers -/

/-- Real upper bound `x < n` from `Nat.ceil x + 2 ≤ n`. -/
theorem lt_of_ceil_add_two_le {x : ℝ} {n : ℕ} (h : Nat.ceil x + 2 ≤ n) : x < (n : ℝ) :=
  (Nat.le_ceil x).trans_lt (by exact_mod_cast (by omega : Nat.ceil x < n))

/-- Real cast identity `((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1` for `1 ≤ n`. -/
theorem cast_sub_one_real {n : ℕ} (hn : 1 ≤ n) : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
  rw [Nat.cast_sub hn, Nat.cast_one]

/-- Riemann-sum error bound on `1..m` from a uniform modulus of continuity on `[0, 1]`. -/
theorem riemann_sum_Icc_sub_integral_le {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    {n m : ℕ} (hn1 : 1 ≤ n) (hmn : m ≤ n) {η : ℝ} (hη : 0 ≤ η)
    (hmod : ∀ x ∈ Icc 0 1, ∀ y ∈ Icc 0 1, |x - y| ≤ 1 / (n : ℝ) → |g x - g y| ≤ η) :
    |(1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 m, g ((k : ℝ) / (n : ℝ))) -
      ∫ x in (0 : ℝ)..((m : ℝ) / (n : ℝ)), g x| ≤ η := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hmem : ∀ j : ℕ, j ≤ n → (j : ℝ) / (n : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hj)⟩
  suffices hstrong : ∀ j : ℕ, j ≤ n →
      |(1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 j, g ((k : ℝ) / (n : ℝ))) -
        ∫ x in (0 : ℝ)..((j : ℝ) / (n : ℝ)), g x| ≤ ((j : ℝ) / (n : ℝ)) * η by
    exact (hstrong m hmn).trans (mul_le_of_le_one_left hη (hmem m hmn).2)
  intro j hj
  induction j with
  | zero => simp
  | succ j ih =>
    have hj_le : j ≤ n := by omega
    have hsplit : (∫ x in (0 : ℝ)..((j : ℝ) / (n : ℝ)), g x) +
        (∫ x in ((j : ℝ) / (n : ℝ))..(((j + 1 : ℕ) : ℝ) / (n : ℝ)), g x) =
        ∫ x in (0 : ℝ)..(((j + 1 : ℕ) : ℝ) / (n : ℝ)), g x :=
      intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_continuousOn_Icc hg ⟨le_rfl, zero_le_one⟩ (hmem j hj_le))
        (intervalIntegrable_of_continuousOn_Icc hg (hmem j hj_le) (hmem (j + 1) hj))
    set a : ℝ := (j : ℝ) / (n : ℝ)
    set b : ℝ := ((j + 1 : ℕ) : ℝ) / (n : ℝ)
    have hab_eq : b - a = 1 / (n : ℝ) := by
      dsimp [a, b]; push_cast; field_simp [hn_pos.ne']; ring
    have hab : a ≤ b := by linarith [one_div_pos.mpr hn_pos]
    have hconst : (1 / (n : ℝ)) * g b = ∫ _x in a..b, g b := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hab_eq]
    have hstep_int :
        |(1 / (n : ℝ)) * g b - ∫ x in a..b, g x| ≤ (1 / (n : ℝ)) * η := by
      rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_of_continuousOn_Icc hg (hmem j hj_le) (hmem (j + 1) hj))]
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
        (C := η) (f := fun x ↦ g b - g x) fun x hx ↦ by
          rw [uIoc_of_le hab] at hx
          rw [Real.norm_eq_abs]
          refine hmod b (hmem (j + 1) hj) x
            ⟨(hmem j hj_le).1.trans hx.1.le, hx.2.trans (hmem (j + 1) hj).2⟩ ?_
          rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]; linarith [hx.1]
      rw [Real.norm_eq_abs, hab_eq, abs_of_pos (one_div_pos.mpr hn_pos), mul_comm] at hnorm
      exact hnorm
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1), mul_add, ← hsplit,
      show (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 j, g ((k : ℝ) / (n : ℝ))) +
          (1 / (n : ℝ)) * g b - ((∫ x in (0 : ℝ)..a, g x) + ∫ x in a..b, g x) =
        ((1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 j, g ((k : ℝ) / (n : ℝ))) -
          ∫ x in (0 : ℝ)..a, g x) +
        ((1 / (n : ℝ)) * g b - ∫ x in a..b, g x) by ring]
    have htri := abs_add_le
      ((1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 j, g ((k : ℝ) / (n : ℝ))) - ∫ x in (0 : ℝ)..a, g x)
      ((1 / (n : ℝ)) * g b - ∫ x in a..b, g x)
    have hih := ih hj_le
    have hsum_rhs : ((j : ℝ) / (n : ℝ)) * η + (1 / (n : ℝ)) * η =
        (((j + 1 : ℕ) : ℝ) / (n : ℝ)) * η := by push_cast; ring
    linarith

/-- Convergence of Riemann sums `(1 / n) ∑_{k=1}^{n-1} g(k / n)` to `∫_0^1 g(x) dx`. -/
theorem tendsto_riemann_sum_Icc_sub_one {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ)))
      atTop (𝓝 (∫ x in (0 : ℝ)..1, g x)) := by
  obtain ⟨x₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) hg.norm
  set Mg : ℝ := ‖g x₀‖
  have hMg : 0 ≤ Mg := norm_nonneg _
  have hu := Metric.uniformContinuousOn_iff.mp (isCompact_Icc.uniformContinuousOn_of_continuous hg)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ_u, hδ_u, hmod_u⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨max 2 (max (Nat.ceil (2 / δ_u) + 2) (Nat.ceil (3 * (Mg + 1) / ε) + 2)),
    fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn_pos : (0 : ℝ) < n := by positivity
  have h1n_lt : 1 / (n : ℝ) < δ_u := by
    have := (div_lt_iff₀ hδ_u).mp
      (lt_of_ceil_add_two_le ((le_max_left _ _).trans ((le_max_right _ _).trans hn)))
    rw [div_lt_iff₀ hn_pos]; linarith
  have hriem := riemann_sum_Icc_sub_integral_le hg (by omega) (by omega : n - 1 ≤ n)
    (half_pos hε).le fun x hx y hy hxy ↦ by
      have hd := hmod_u x hx y hy (by rw [Real.dist_eq]; exact hxy.trans_lt h1n_lt)
      rw [Real.dist_eq] at hd; exact hd.le
  set a : ℝ := ((n - 1 : ℕ) : ℝ) / (n : ℝ)
  have ha_mem : a ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : n - 1 ≤ n))⟩
  have h1a : 1 - a = 1 / (n : ℝ) := by
    dsimp [a]; rw [cast_sub_one_real (by omega)]; field_simp [hn_pos.ne']; ring
  have hsplit : (∫ x in (0 : ℝ)..a, g x) + (∫ x in a..1, g x) = ∫ x in (0 : ℝ)..1, g x :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hg ⟨le_rfl, zero_le_one⟩ ha_mem)
      (intervalIntegrable_of_continuousOn_Icc hg ha_mem ⟨zero_le_one, le_rfl⟩)
  have htail : |∫ x in a..1, g x| < ε / 2 := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := 1)
      (C := Mg) (f := g) fun x hx ↦ by
        rw [uIoc_of_le ha_mem.2] at hx
        exact isMaxOn_iff.mp hmax x ⟨ha_mem.1.trans hx.1.le, hx.2⟩
    rw [Real.norm_eq_abs, h1a, abs_of_pos (one_div_pos.mpr hn_pos)] at hnorm
    have := (div_lt_iff₀ hε).mp
      (lt_of_ceil_add_two_le ((le_max_right _ _).trans ((le_max_right _ _).trans hn)))
    have hMg_lt : Mg * (1 / (n : ℝ)) < ε / 2 := by
      rw [mul_one_div, div_lt_iff₀ hn_pos]; linarith
    linarith
  rw [Real.dist_eq, ← hsplit,
    show (1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))) -
        ((∫ x in (0 : ℝ)..a, g x) + ∫ x in a..1, g x) =
      ((1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))) -
        ∫ x in (0 : ℝ)..a, g x) +
      (-(∫ x in a..1, g x)) by ring]
  have htri := abs_add_le
    ((1 / (n : ℝ)) * (∑ k ∈ Finset.Icc 1 (n - 1), g ((k : ℝ) / (n : ℝ))) -
      ∫ x in (0 : ℝ)..a, g x) (-(∫ x in a..1, g x))
  rw [abs_neg] at htri
  linarith

/-- Limit `f n / n ^ p → L` from `f n - L * n ^ p = O(n ^ q)` with `q < p`. -/
theorem tendsto_of_sub_isBigO_neg {f : ℕ → ℝ} {L p q : ℝ} (hpq : q < p)
    (hO : (fun n : ℕ ↦ f n - L * (n : ℝ) ^ p) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ q)) :
    Tendsto (fun n : ℕ ↦ f n / (n : ℝ) ^ p) atTop (𝓝 L) := by
  have h1 : (fun n : ℕ ↦ f n / (n : ℝ) ^ p - L) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (q - p)) := by
    obtain ⟨M, hM⟩ := hO.bound
    rw [isBigO_iff]
    refine ⟨max M 0, ?_⟩
    filter_upwards [hM, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (Real.rpow_pos_of_pos hn_pos _)] at hn ⊢
    rw [show f n / (n : ℝ) ^ p - L = (f n - L * (n : ℝ) ^ p) / (n : ℝ) ^ p by
      field_simp [(Real.rpow_pos_of_pos hn_pos p).ne'],
      abs_div, abs_of_pos (Real.rpow_pos_of_pos hn_pos p), Real.rpow_sub hn_pos]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (hn.trans (mul_le_mul_of_nonneg_right (le_max_left M 0)
        (Real.rpow_pos_of_pos hn_pos q).le))
      (Real.rpow_pos_of_pos hn_pos p).le
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (q - p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (show 0 < p - q by linarith)).comp tendsto_natCast_atTop_atTop
      |>.congr fun n ↦ by dsimp; rw [show -(p - q) = q - p by ring]
  simpa using (h1.trans_tendsto h0).add (tendsto_const_nhds (x := L))

/-- `O(k⁻¹)` estimate comparing `∑_{j=k+1}^n (1 / j) φ(k / j)` with `∫_{k/n}^1 (φ z / z) dz`. -/
theorem sum_Icc_succ_n_sub_integral_le {φ : ℝ → ℝ}
    (hφ_smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ (Icc 0 1))
    (hφ_nonneg : ∀ x ∈ Icc 0 1, 0 ≤ φ x)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) 1) (hφ_zero : ∀ x ∈ Icc 0 δ, φ x = 0) :
    ∃ C₁ ≥ 0, ∀ ⦃k n : ℕ⦄, 1 ≤ k → k ≤ n →
      |(∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))) -
        ∫ z in ((k : ℝ) / (n : ℝ))..1, φ z / z| ≤ C₁ * (k : ℝ)⁻¹ := by
  obtain ⟨C₀, hC₀, hest⟩ := phi_integral_estimates hφ_smooth hφ_nonneg ⟨δ, hδ, hφ_zero⟩
  obtain ⟨Mψ, hMψ, _, _, hlipJ, _⟩ := upper_log_integral_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  obtain ⟨_, _, _, _, _, _, hcontψ⟩ := phi_div_id_lipschitz hφ_smooth hφ_nonneg hδ hφ_zero
  refine ⟨C₀ + 2 * Mψ, by positivity, fun k n hk1 hkn ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by positivity
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnp1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hkp1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  have h1 := hest hk1 (Nat.le_succ k) (Nat.succ_le_succ hkn)
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at h1
  set a₁ : ℝ := (k : ℝ) / ((n + 1 : ℕ) : ℝ)
  set a₂ : ℝ := (k : ℝ) / (n : ℝ)
  set b₁ : ℝ := (k : ℝ) / ((k + 1 : ℕ) : ℝ)
  have ha₁_mem : a₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hnp1_pos).mpr (by exact_mod_cast (by omega : k ≤ n + 1))⟩
  have ha₂_mem : a₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hn_pos).mpr (by exact_mod_cast hkn)⟩
  have hb₁_mem : b₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hkp1_pos).mpr (by exact_mod_cast Nat.le_succ k)⟩
  have hsplit1 : (∫ z in a₁..b₁, φ z / z) + (∫ z in b₁..1, φ z / z) = ∫ z in a₁..1, φ z / z :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_of_continuousOn_Icc hcontψ ha₁_mem hb₁_mem)
      (intervalIntegrable_of_continuousOn_Icc hcontψ hb₁_mem ⟨zero_le_one, le_rfl⟩)
  have herr_a : |(∫ z in a₁..1, φ z / z) - (∫ z in a₂..1, φ z / z)| ≤ Mψ * (k : ℝ)⁻¹ := by
    refine (hlipJ a₁ ha₁_mem a₂ ha₂_mem).trans (mul_le_mul_of_nonneg_left ?_ hMψ)
    have heq : a₂ - a₁ = (k : ℝ) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      dsimp [a₁, a₂]; push_cast; field_simp [hn_pos.ne', (show (n : ℝ) + 1 ≠ 0 by positivity)]; ring
    rw [heq, abs_of_pos (by positivity), inv_eq_one_div,
      div_le_div_iff₀ (mul_pos hn_pos hnp1_pos) hk_pos]
    have hkn' : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
    have hkn1 : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k ≤ n + 1)
    nlinarith
  have herr_b : |∫ z in b₁..1, φ z / z| ≤ Mψ * (k : ℝ)⁻¹ := by
    have hl := hlipJ b₁ hb₁_mem 1 ⟨zero_le_one, le_rfl⟩
    simp only [intervalIntegral.integral_same, sub_zero] at hl
    refine hl.trans (mul_le_mul_of_nonneg_left ?_ hMψ)
    have heq : 1 - b₁ = 1 / ((k + 1 : ℕ) : ℝ) := by
      dsimp [b₁]; push_cast; field_simp [(show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
    rw [heq, abs_of_pos (by positivity), inv_eq_one_div]
    exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast Nat.le_succ k)
  set S : ℝ := ∑ j ∈ Finset.Icc (k + 1) n, (1 / (j : ℝ)) * φ ((k : ℝ) / (j : ℝ))
  rw [show S - (∫ z in a₂..1, φ z / z) =
      (S - ∫ z in a₁..b₁, φ z / z) +
        ((∫ z in a₁..1, φ z / z) - (∫ z in a₂..1, φ z / z)) +
        (-(∫ z in b₁..1, φ z / z)) by linarith]
  have htri1 := abs_add_le
    ((S - ∫ z in a₁..b₁, φ z / z) + ((∫ z in a₁..1, φ z / z) - (∫ z in a₂..1, φ z / z)))
    (-(∫ z in b₁..1, φ z / z))
  rw [abs_neg] at htri1
  have htri2 := abs_add_le (S - ∫ z in a₁..b₁, φ z / z)
    ((∫ z in a₁..1, φ z / z) - (∫ z in a₂..1, φ z / z))
  linarith

end Papers.arxiv_2307_07679

end

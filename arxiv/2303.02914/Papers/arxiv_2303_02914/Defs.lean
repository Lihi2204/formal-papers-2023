/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bharadwaj B V K, Pallav Kumar Baruah,
   "Oscillation criteria for higher order coupled systems", arXiv:2303.02914,
   https://arxiv.org/abs/2303.02914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.KiguradzeMonotonicity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import PaperLib.MeasureTheory.Integral.WeakStarLp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Higher-Order Coupled Nonlinear ODE Systems

Core definitions and foundational properties for the higher-order two-dimensional coupled system
$$x_1^{(n_1)} = f_1(t, x_2), \qquad x_2^{(n_2)} = f_2(t, x_1)$$
on the half-line domain $D = [0, \infty) \times \mathbb{R}$, covering Carathéodory conditions,
solutions and proper solutions on $[t_0, \infty)$, oscillating, non-oscillating, and weakly
oscillating solutions, sign-power growth conditions, and integral divergence/convergence criteria.

## Main declarations

* `Papers.«arxiv-2303.02914».domainD`: half-line domain $D = [0, \infty) \times \mathbb{R}$.
* `Papers.«arxiv-2303.02914».IsCaratheodoryOn`: Carathéodory conditions on finite parallelepipeds
  $[a, b] \times [-R, R] \subseteq [t_0, \infty) \times \mathbb{R}$, with composition
  interval-integrability `IsCaratheodoryOn.intervalIntegrable_comp` and power-sign constructor
  `IsCaratheodoryOn.of_mul_rpow_sign`.
* `Papers.«arxiv-2303.02914».IsSolution`: Carathéodory solution pair $(x_1, x_2)$ on
  $[t_0, \infty)$.
* `Papers.«arxiv-2303.02914».IsProperSolution`: non-trivial proper solution pair on
  $[t_0, \infty)$.
* `Papers.«arxiv-2303.02914».IsOscillatingOn`, `Papers.«arxiv-2303.02914».IsNonOscillatingOn`,
  `Papers.«arxiv-2303.02914».IsWeaklyOscillatingOn`: oscillatory classification on $[t_0, \infty)$.
* `Papers.«arxiv-2303.02914».SatisfiesSignLowerBound`,
  `Papers.«arxiv-2303.02914».SatisfiesSignBounds`: two-sided and one-sided sign-power growth
  conditions on $f_1, f_2$.
* `Papers.«arxiv-2303.02914».DivergesMomentIntegral`,
  `Papers.«arxiv-2303.02914».ConvergesMomentIntegral`,
  `Papers.«arxiv-2303.02914».DivergesNestedMomentIntegral`,
  `Papers.«arxiv-2303.02914».ConvergesNestedMomentIntegral`: moment and nested moment integral
  criteria.
* `Papers.«arxiv-2303.02914».swapSolution`: index-swapping involution
  $(x_1, x_2) \mapsto (x_2, -x_1)$ reducing $k = 2$ to $k = 1$.

## Source correspondence

* B. V. K. Bharadwaj and P. K. Baruah, *Oscillation Criteria for Higher Order Coupled Systems*,
  `arXiv:2303.02914v1` (`main.tex`):
  - System (1.4) (`\label{simp osc system}`),
    domain $D$ (1.5) (`\label{domainD for simp osc system}`): `domainD`, `IsCaratheodoryOn`.
  - Definition 2.1 (`main.tex:88-90`): `IsSolution`.
  - Definition 2.2 (`main.tex:91-98`, `\label{propersolution}`): `IsProperSolution`.
  - Definition 2.3 (`main.tex:99-101`): `IsOscillatingOn`, `IsNonOscillatingOn`,
    `IsWeaklyOscillatingOn`.
  - Inequality (3.1) (`\label{condition1 for simp osc system}`): `SatisfiesSignLowerBound`.
  - Conditions (3.2)–(3.5) (`\label{condition3 for simp osc system}`,
    `\label{condition4 for simp osc system}`, `\label{condition5 for simp osc system}`,
    `\label{condition6 for simp osc system}`): `DivergesMomentIntegral`,
    `ConvergesMomentIntegral`, `DivergesNestedMomentIntegral`.
  - Inequality (3.14) (`\label{condition1.1 for simp osc system}`) and condition (3.16)
    (`\label{finiteness2 for simp osc system}`): `SatisfiesSignBounds`,
    `ConvergesNestedMomentIntegral`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2303_02914

/-! ### 1. Domain and Carathéodory Conditions -/

/-- The half-line state-time domain `D = [0, ∞) × ℝ` of system (1.4). -/
@[expose] def domainD : Set (ℝ × ℝ) := Set.Ici (0 : ℝ) ×ˢ Set.univ

/-- Definitional unfolding lemma for `domainD`. -/
theorem domainD_def : domainD = Set.Ici (0 : ℝ) ×ˢ Set.univ := rfl

@[simp, grind =]
theorem mem_domainD_iff {p : ℝ × ℝ} : p ∈ domainD ↔ 0 ≤ p.1 := by
  simp [domainD]

/-- A function `f : ℝ → ℝ → ℝ` satisfies the Carathéodory conditions on `[t₀, ∞) × ℝ` if:
1. `t ↦ f t x` is measurable for every `x : ℝ`;
2. `x ↦ f t x` is continuous for almost every `t ≥ t₀`;
3. on every finite parallelepiped `[a, b] × [-R, R]` (`t₀ ≤ a ≤ b`, `0 ≤ R`), `|f t x|` is
   dominated almost everywhere on `[a, b]` by an interval-integrable function `m : ℝ → ℝ`. -/
@[expose] def IsCaratheodoryOn (f : ℝ → ℝ → ℝ) (t₀ : ℝ) : Prop :=
  (∀ x : ℝ, Measurable (fun t ↦ f t x)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ici t₀), Continuous (fun x ↦ f t x)) ∧
    ∀ a b R : ℝ, t₀ ≤ a → a ≤ b → 0 ≤ R →
      ∃ m : ℝ → ℝ, IntervalIntegrable m volume a b ∧
        ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ x : ℝ, |x| ≤ R → |f t x| ≤ m t

/-- Definitional unfolding lemma for `IsCaratheodoryOn`. -/
theorem isCaratheodoryOn_def (f : ℝ → ℝ → ℝ) (t₀ : ℝ) :
    IsCaratheodoryOn f t₀ =
      ((∀ x : ℝ, Measurable (fun t ↦ f t x)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ici t₀), Continuous (fun x ↦ f t x)) ∧
        ∀ a b R : ℝ, t₀ ≤ a → a ≤ b → 0 ≤ R →
          ∃ m : ℝ → ℝ, IntervalIntegrable m volume a b ∧
            ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ x : ℝ, |x| ≤ R → |f t x| ≤ m t) := rfl

@[simp, grind =]
theorem isCaratheodoryOn_iff {f : ℝ → ℝ → ℝ} {t₀ : ℝ} :
    IsCaratheodoryOn f t₀ ↔
      (∀ x : ℝ, Measurable (fun t ↦ f t x)) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ici t₀), Continuous (fun x ↦ f t x)) ∧
        ∀ a b R : ℝ, t₀ ≤ a → a ≤ b → 0 ≤ R →
          ∃ m : ℝ → ℝ, IntervalIntegrable m volume a b ∧
            ∀ᵐ t ∂volume.restrict (Set.Icc a b), ∀ x : ℝ, |x| ≤ R → |f t x| ≤ m t := Iff.rfl

/-- Restriction of Carathéodory conditions from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsCaratheodoryOn.mono_t₀ {f : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ}
    (hf : IsCaratheodoryOn f t₀) (ht : t₀ ≤ t₁) : IsCaratheodoryOn f t₁ := by
  rcases hf with ⟨hm, hc, hb⟩
  exact ⟨hm, ae_restrict_of_ae_restrict_of_subset (Set.Ici_subset_Ici.mpr ht) hc,
    fun a b R ha hab hR ↦ hb a b R (le_trans ht ha) hab hR⟩

private lemma abs_real_sign_le_one (x : ℝ) : |Real.sign x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [Real.sign_of_neg h]
  · simp
  · simp [Real.sign_of_pos h]

/-- A function of the form `f(t, x) = c * a(t) * |x|^lam * Real.sign x` with `a` locally
integrable on `[t₀, ∞)` and `0 < lam` satisfies `IsCaratheodoryOn f t₀`. -/
theorem IsCaratheodoryOn.of_mul_rpow_sign {c lam t₀ : ℝ} {a : ℝ → ℝ}
    (ha_meas : Measurable a) (ha_loc : LocallyIntegrableOn a (Set.Ici t₀)) (hlam : 0 < lam) :
    IsCaratheodoryOn (fun t x ↦ c * a t * |x| ^ lam * Real.sign x) t₀ := by
  refine ⟨fun x ↦ by fun_prop, Filter.Eventually.of_forall fun t ↦ ?_,
    fun b₁ b₂ R hb₁ hb₁₂ hR ↦ ?_⟩
  · have h_cont : Continuous (fun x : ℝ ↦ |x| ^ lam * Real.sign x) := by
      rw [continuous_iff_continuousAt]
      intro x
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · have hev : (fun y : ℝ ↦ |y| ^ lam * Real.sign y) =ᶠ[𝓝 x] fun y ↦ -(|y| ^ lam) := by
          filter_upwards [gt_mem_nhds hx] with y hy
          simp [Real.sign_of_neg hy]
        rw [continuousAt_congr hev]
        exact ((continuous_abs.rpow_const (fun _ ↦ Or.inr (le_of_lt hlam))).neg).continuousAt
      · rw [ContinuousAt, Real.sign_zero, mul_zero, Metric.tendsto_nhds]
        intro ε hε
        have h_lim : Tendsto (fun y : ℝ ↦ |y| ^ lam) (𝓝 0) (𝓝 0) := by
          have hc0 := (continuous_abs.rpow_const
            (fun _ ↦ Or.inr (le_of_lt hlam))).continuousAt (x := (0 : ℝ))
          simpa [Real.zero_rpow (ne_of_gt hlam)] using hc0.tendsto
        filter_upwards [Metric.tendsto_nhds.mp h_lim ε hε] with y hy
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        calc |y| ^ lam * |Real.sign y| ≤ |y| ^ lam * 1 :=
              mul_le_mul_of_nonneg_left (abs_real_sign_le_one y) (Real.rpow_nonneg (abs_nonneg _) _)
          _ = |y| ^ lam := mul_one _
          _ < ε := by
              simpa [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)] using hy
      · have hev : (fun y : ℝ ↦ |y| ^ lam * Real.sign y) =ᶠ[𝓝 x] fun y ↦ |y| ^ lam := by
          filter_upwards [lt_mem_nhds hx] with y hy
          simp [Real.sign_of_pos hy]
        rw [continuousAt_congr hev]
        exact (continuous_abs.rpow_const (fun _ ↦ Or.inr (le_of_lt hlam))).continuousAt
    have h_eq_mul : (fun x : ℝ ↦ c * a t * |x| ^ lam * Real.sign x) =
        fun x ↦ (c * a t) * (|x| ^ lam * Real.sign x) := by
      ext x; ring
    rw [h_eq_mul]
    exact continuous_const.mul h_cont
  · refine ⟨fun t ↦ |c| * |a t| * R ^ lam, ?_, ?_⟩
    · have hsub : Set.Icc b₁ b₂ ⊆ Set.Ici t₀ := fun _ hx ↦ le_trans hb₁ hx.1
      have h_int : IntegrableOn (fun t ↦ |a t|) (Set.Icc b₁ b₂) :=
        ((ha_loc.mono_set hsub).integrableOn_isCompact isCompact_Icc).norm
      have h_int' : IntegrableOn (fun t ↦ |c| * |a t| * R ^ lam) (Set.Icc b₁ b₂) :=
        (h_int.const_mul |c|).mul_const (R ^ lam)
      exact ⟨h_int'.mono_set Set.Ioc_subset_Icc_self,
        by rw [Set.Ioc_eq_empty_of_le hb₁₂]; exact integrableOn_empty⟩
    · refine Filter.Eventually.of_forall fun t x hx ↦ ?_
      calc |c * a t * |x| ^ lam * Real.sign x|
          = |c| * |a t| * |x| ^ lam * |Real.sign x| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        _ ≤ |c| * |a t| * R ^ lam * 1 := by
              have hrpow : |x| ^ lam ≤ R ^ lam :=
                Real.rpow_le_rpow (abs_nonneg _) hx (le_of_lt hlam)
              have hsign := abs_real_sign_le_one x
              gcongr
        _ = |c| * |a t| * R ^ lam := mul_one _

/-- Composition of a Carathéodory function `f` with a continuous function `u` on `[t₀, ∞)` is
interval-integrable on every `[a, b]` with `t₀ ≤ a ≤ b`. -/
theorem IsCaratheodoryOn.intervalIntegrable_comp {f : ℝ → ℝ → ℝ} {u : ℝ → ℝ} {t₀ a b : ℝ}
    (hf : IsCaratheodoryOn f t₀) (hu : ContinuousOn u (Set.Ici t₀))
    (ha : t₀ ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ f t (u t)) volume a b := by
  have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun _ hx ↦ le_trans ha hx.1
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn (hu.mono hsub)
  set R' : ℝ := max R 0
  obtain ⟨m, hm_int, hm_bound⟩ := hf.2.2 a b R' ha hab (le_max_right R 0)
  have hu_meas : AEStronglyMeasurable u (volume.restrict (Set.Icc a b)) :=
    (hu.mono hsub).aestronglyMeasurable measurableSet_Icc
  have hcomp_meas : AEStronglyMeasurable (fun t ↦ f t (u t)) (volume.restrict (Set.Icc a b)) := by
    have hc_icc : ∀ᵐ t ∂volume.restrict (Set.Icc a b), Continuous (fun x ↦ f t x) :=
      ae_restrict_of_ae_restrict_of_subset hsub hf.2.1
    obtain ⟨u_seq, hu_lim⟩ := MeasureTheory.exists_seq_simpleFunc_tendsto_ae hu_meas
    refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
      (f := fun k t ↦ f t (u_seq k t)) ?_ ?_
    · intro k
      have h_eq : (fun t ↦ f t (u_seq k t)) =
          fun t ↦ ∑ x ∈ (u_seq k).range, ((u_seq k) ⁻¹' {x}).indicator (fun s ↦ f s x) t := by
        ext t
        rw [Finset.sum_eq_single (u_seq k t)]
        · simp [Set.indicator_of_mem]
        · intro x _ hxne
          simp [Set.indicator_of_notMem, Ne.symm hxne]
        · intro hnotmem
          exact absurd ((u_seq k).mem_range_self t) hnotmem
      rw [h_eq]
      exact (Finset.measurable_sum _ fun x _ ↦
        (hf.1 x).indicator ((u_seq k).measurableSet_fiber x)).aestronglyMeasurable
    · filter_upwards [hc_icc, hu_lim] with t hct hut
      exact (hct.tendsto (u t)).comp hut
  have h_int_icc : IntegrableOn (fun t ↦ f t (u t)) (Set.Icc a b) := by
    refine Integrable.mono' (hm_int.1.congr_set_ae Ioc_ae_eq_Icc.symm) hcomp_meas ?_
    filter_upwards [hm_bound, ae_restrict_mem measurableSet_Icc] with t hmt ht_mem
    rw [Real.norm_eq_abs]
    exact hmt (u t) (le_trans (by simpa [Real.norm_eq_abs] using hR t ht_mem) (le_max_left R 0))
  exact ⟨h_int_icc.mono_set Set.Ioc_subset_Icc_self,
    by rw [Set.Ioc_eq_empty_of_le hab]; exact integrableOn_empty⟩

/-! ### 2. Solutions, Proper Solutions, and Oscillation Definitions -/

/-- Definition 2.1: a pair `(x₁, x₂)` is a solution of system (1.4) on `[t₀, ∞)` if `x₁` has
Carathéodory `n₁`-th derivative `t ↦ f₁ t (x₂ t)` and `x₂` has Carathéodory `n₂`-th derivative
`t ↦ f₂ t (x₁ t)` on `[t₀, ∞)`. -/
@[expose] def IsSolution (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ → ℝ) (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ODE.HasCaratheodoryDerivOn n₁ x₁ (fun t ↦ f₁ t (x₂ t)) t₀ ∧
    ODE.HasCaratheodoryDerivOn n₂ x₂ (fun t ↦ f₂ t (x₁ t)) t₀

/-- Definitional unfolding lemma for `IsSolution`. -/
theorem isSolution_def (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ → ℝ) (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ =
      (ODE.HasCaratheodoryDerivOn n₁ x₁ (fun t ↦ f₁ t (x₂ t)) t₀ ∧
        ODE.HasCaratheodoryDerivOn n₂ x₂ (fun t ↦ f₂ t (x₁ t)) t₀) := rfl

@[simp, grind =]
theorem isSolution_iff {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ ↔
      ODE.HasCaratheodoryDerivOn n₁ x₁ (fun t ↦ f₁ t (x₂ t)) t₀ ∧
        ODE.HasCaratheodoryDerivOn n₂ x₂ (fun t ↦ f₂ t (x₁ t)) t₀ := Iff.rfl

/-- Restriction of a solution from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsSolution.mono_t₀ {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) (ht : t₀ ≤ t₁) :
    IsSolution n₁ n₂ f₁ f₂ t₁ x₁ x₂ :=
  ⟨h.1.mono_t₀ ht, h.2.mono_t₀ ht⟩

/-- Continuity of the first component `x₁` of a solution on `[t₀, ∞)`. -/
theorem IsSolution.continuousOn_fst {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) : ContinuousOn x₁ (Set.Ici t₀) :=
  h.1.2.1.continuousOn

/-- Continuity of the second component `x₂` of a solution on `[t₀, ∞)`. -/
theorem IsSolution.continuousOn_snd {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) : ContinuousOn x₂ (Set.Ici t₀) :=
  h.2.2.1.continuousOn

/-- Definition 2.2: a solution `(x₁, x₂)` on `[t₀, ∞)` is **proper** if for every `t ≥ t₀` there
exists `τ ≥ t` with `|x₁ τ| + |x₂ τ| > 0`, i.e., `sup { |x₁ τ| + |x₂ τ| : τ ≥ t } > 0`. -/
@[expose] def IsProperSolution (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ → ℝ) (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ ∧ ∀ t ≥ t₀, ∃ τ ≥ t, 0 < |x₁ τ| + |x₂ τ|

/-- Definitional unfolding lemma for `IsProperSolution`. -/
theorem isProperSolution_def (n₁ n₂ : ℕ) (f₁ f₂ : ℝ → ℝ → ℝ) (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ =
      (IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ ∧ ∀ t ≥ t₀, ∃ τ ≥ t, 0 < |x₁ τ| + |x₂ τ|) := rfl

@[simp, grind =]
theorem isProperSolution_iff {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ ↔
      IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ ∧ ∀ t ≥ t₀, ∃ τ ≥ t, 0 < |x₁ τ| + |x₂ τ| := Iff.rfl

/-- Restriction of a proper solution from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem IsProperSolution.mono_t₀ {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ t₁ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) (ht : t₀ ≤ t₁) :
    IsProperSolution n₁ n₂ f₁ f₂ t₁ x₁ x₂ :=
  ⟨h.1.mono_t₀ ht, fun t ht' ↦ h.2 t (le_trans ht ht')⟩

/-- Any non-oscillating solution on `[t₀, ∞)` is automatically proper. -/
theorem IsProperSolution.of_nonOscillating {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (hsol : IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂)
    (hno : ∃ T ≥ t₀, ∀ t ≥ T, x₁ t ≠ 0 ∧ x₂ t ≠ 0) :
    IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂ := by
  refine ⟨hsol, fun t _ ↦ ?_⟩
  obtain ⟨T, _, hT⟩ := hno
  refine ⟨max t T, le_max_left t T, ?_⟩
  have h1 : 0 < |x₁ (max t T)| := abs_pos.mpr (hT (max t T) (le_max_right t T)).1
  linarith [abs_nonneg (x₂ (max t T))]

/-- Definition 2.3 (oscillating): both `x₁` and `x₂` have arbitrarily large zeros on `[t₀, ∞)`. -/
@[expose] def IsOscillatingOn (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  (∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∧ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0)

/-- Definition 2.3 (non-oscillating): there exists `T ≥ t₀` such that both `x₁(t) ≠ 0` and
`x₂(t) ≠ 0` for all `t ≥ T`. -/
@[expose] def IsNonOscillatingOn (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  ∃ T ≥ t₀, ∀ t ≥ T, x₁ t ≠ 0 ∧ x₂ t ≠ 0

/-- Definition 2.3 (weakly oscillating): at least one of `x₁` or `x₂` has arbitrarily large zeros
on `[t₀, ∞)`. -/
@[expose] def IsWeaklyOscillatingOn (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) : Prop :=
  (∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∨ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0)

/-- Definitional unfolding lemma for `IsOscillatingOn`. -/
theorem isOscillatingOn_def (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsOscillatingOn t₀ x₁ x₂ =
      ((∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∧ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0)) := rfl

@[simp, grind =]
theorem isOscillatingOn_iff {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsOscillatingOn t₀ x₁ x₂ ↔
      (∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∧ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0) := Iff.rfl

/-- Definitional unfolding lemma for `IsNonOscillatingOn`. -/
theorem isNonOscillatingOn_def (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsNonOscillatingOn t₀ x₁ x₂ = (∃ T ≥ t₀, ∀ t ≥ T, x₁ t ≠ 0 ∧ x₂ t ≠ 0) := rfl

@[simp, grind =]
theorem isNonOscillatingOn_iff {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsNonOscillatingOn t₀ x₁ x₂ ↔ ∃ T ≥ t₀, ∀ t ≥ T, x₁ t ≠ 0 ∧ x₂ t ≠ 0 := Iff.rfl

/-- Definitional unfolding lemma for `IsWeaklyOscillatingOn`. -/
theorem isWeaklyOscillatingOn_def (t₀ : ℝ) (x₁ x₂ : ℝ → ℝ) :
    IsWeaklyOscillatingOn t₀ x₁ x₂ =
      ((∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∨ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0)) := rfl

@[simp, grind =]
theorem isWeaklyOscillatingOn_iff {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsWeaklyOscillatingOn t₀ x₁ x₂ ↔
      (∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0) ∨ (∀ T ≥ t₀, ∃ t ≥ T, x₂ t = 0) := Iff.rfl

/-- Logical equivalence between `IsOscillatingOn` and `Filter.frequently` at `+∞`. -/
theorem isOscillatingOn_iff_frequently {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsOscillatingOn t₀ x₁ x₂ ↔
      (∃ᶠ t in atTop, x₁ t = 0) ∧ (∃ᶠ t in atTop, x₂ t = 0) := by
  simp only [isOscillatingOn_iff, Filter.frequently_atTop]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun T ↦ ?_, fun T ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun T _ ↦ h1 T, fun T _ ↦ h2 T⟩⟩
  · obtain ⟨t, ht, hxt⟩ := h1 (max T t₀) (le_max_right T t₀)
    exact ⟨t, le_trans (le_max_left T t₀) ht, hxt⟩
  · obtain ⟨t, ht, hxt⟩ := h2 (max T t₀) (le_max_right T t₀)
    exact ⟨t, le_trans (le_max_left T t₀) ht, hxt⟩

/-- A pair `(x₁, x₂)` fails to be non-oscillating on `[t₀, ∞)` if and only if it is weakly
oscillating on `[t₀, ∞)`. -/
theorem not_isNonOscillatingOn_iff {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    ¬ IsNonOscillatingOn t₀ x₁ x₂ ↔ IsWeaklyOscillatingOn t₀ x₁ x₂ := by
  classical
  simp only [isNonOscillatingOn_iff, isWeaklyOscillatingOn_iff, not_exists, not_and,
    not_forall, Classical.not_not]
  refine ⟨fun h ↦ ?_, fun h T hT ↦ ?_⟩
  · by_cases h1 : ∀ T ≥ t₀, ∃ t ≥ T, x₁ t = 0
    · exact Or.inl h1
    · push Not at h1
      obtain ⟨T₁, hT₁, hne₁⟩ := h1
      refine Or.inr fun T hT ↦ ?_
      obtain ⟨t, ht, h0⟩ := h (max T T₁) (le_trans hT (le_max_left T T₁))
      by_cases hx1 : x₁ t = 0
      · exact absurd hx1 (hne₁ t (le_trans (le_max_right T T₁) ht))
      · exact ⟨t, le_trans (le_max_left T T₁) ht, h0 hx1⟩
  · rcases h with h1 | h2
    · obtain ⟨t, ht, hx1⟩ := h1 T hT
      exact ⟨t, ht, fun hne ↦ absurd hx1 hne⟩
    · obtain ⟨t, ht, hx2⟩ := h2 T hT
      exact ⟨t, ht, fun _ ↦ hx2⟩

/-- Every oscillating pair is weakly oscillating. -/
theorem IsOscillatingOn.isWeaklyOscillatingOn {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsOscillatingOn t₀ x₁ x₂) : IsWeaklyOscillatingOn t₀ x₁ x₂ :=
  Or.inl h.1

/-- No oscillating pair is non-oscillating. -/
theorem IsOscillatingOn.not_isNonOscillatingOn {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsOscillatingOn t₀ x₁ x₂) : ¬ IsNonOscillatingOn t₀ x₁ x₂ :=
  not_isNonOscillatingOn_iff.mpr h.isWeaklyOscillatingOn

/-! ### 3. Sign-Power Growth Bounds and Moment Integral Conditions -/

/-- One-sided sign-power lower bound (3.1):
`f₁(t, x) * sign x ≥ a₁(t) * |x|^lam₁` and `-f₂(t, x) * sign x ≥ a₂(t) * |x|^lam₂` on `D`. -/
@[expose] def SatisfiesSignLowerBound (f₁ f₂ : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ)
    (lam₁ lam₂ : ℝ) : Prop :=
  ∀ t ≥ 0, ∀ x : ℝ,
    a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
      a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x

/-- Definitional unfolding lemma for `SatisfiesSignLowerBound`. -/
theorem satisfiesSignLowerBound_def (f₁ f₂ : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (lam₁ lam₂ : ℝ) :
    SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂ =
      (∀ t ≥ 0, ∀ x : ℝ,
        a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
          a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x) := rfl

@[simp, grind =]
theorem satisfiesSignLowerBound_iff {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ} :
    SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂ ↔
      ∀ t ≥ 0, ∀ x : ℝ,
        a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
          a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x := Iff.rfl

/-- Two-sided sign-power growth condition (3.14) with constant `M ≥ 1`:
`a_i(t) |x|^{lam_i} ≤ (-1)^{i-1} f_i(t, x) sign x ≤ M a_i(t) |x|^{lam_i}` on `D`. -/
@[expose] def SatisfiesSignBounds (f₁ f₂ : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ)
    (lam₁ lam₂ M : ℝ) : Prop :=
  ∀ t ≥ 0, ∀ x : ℝ,
    (a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
        f₁ t x * Real.sign x ≤ M * a₁ t * |x| ^ lam₁) ∧
      (a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x ∧
        -f₂ t x * Real.sign x ≤ M * a₂ t * |x| ^ lam₂)

/-- Definitional unfolding lemma for `SatisfiesSignBounds`. -/
theorem satisfiesSignBounds_def (f₁ f₂ : ℝ → ℝ → ℝ) (a₁ a₂ : ℝ → ℝ) (lam₁ lam₂ M : ℝ) :
    SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M =
      (∀ t ≥ 0, ∀ x : ℝ,
        (a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
            f₁ t x * Real.sign x ≤ M * a₁ t * |x| ^ lam₁) ∧
          (a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x ∧
            -f₂ t x * Real.sign x ≤ M * a₂ t * |x| ^ lam₂)) := rfl

@[simp, grind =]
theorem satisfiesSignBounds_iff {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ} :
    SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M ↔
      ∀ t ≥ 0, ∀ x : ℝ,
        (a₁ t * |x| ^ lam₁ ≤ f₁ t x * Real.sign x ∧
            f₁ t x * Real.sign x ≤ M * a₁ t * |x| ^ lam₁) ∧
          (a₂ t * |x| ^ lam₂ ≤ -f₂ t x * Real.sign x ∧
            -f₂ t x * Real.sign x ≤ M * a₂ t * |x| ^ lam₂) := Iff.rfl

/-- Two-sided sign-power bounds imply one-sided sign-power lower bounds. -/
theorem SatisfiesSignBounds.toLowerBound {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (h : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M) :
    SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂ :=
  fun t ht x ↦ ⟨(h t ht x).1.1, (h t ht x).2.1⟩

/-- Divergence condition (3.2)–(3.3): `∫_0^∞ (t^{n-1} / (n-1)!) a(t) dt = ∞` for `a ≥ 0`. -/
@[expose] def DivergesMomentIntegral (n : ℕ) (a : ℝ → ℝ) : Prop :=
  ¬ IntegrableOn (fun t ↦ (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (Set.Ioi 0)

/-- Convergence condition (3.4): `∫_0^∞ (t^{n-1} / (n-1)!) a(t) dt < ∞`. -/
@[expose] def ConvergesMomentIntegral (n : ℕ) (a : ℝ → ℝ) : Prop :=
  IntegrableOn (fun t ↦ (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (Set.Ioi 0)

/-- Nested divergence condition (3.5):
`∫_0^∞ (t^{n₁-1} / (n₁-1)!) a₁(t) [J_{n₂-1}[a₂](t)]^{lam₁} dt = ∞`. -/
@[expose] def DivergesNestedMomentIntegral (n₁ n₂ : ℕ) (a₁ a₂ : ℝ → ℝ) (lam₁ : ℝ) : Prop :=
  ¬ IntegrableOn
      (fun t ↦ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
        (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
      (Set.Ioi 0)

/-- Nested convergence condition (3.16):
`∫_0^∞ (t^{n₁-1} / (n₁-1)!) a₁(t) [J_{n₂-1}[a₂](t)]^{lam₁} dt < ∞`. -/
@[expose] def ConvergesNestedMomentIntegral (n₁ n₂ : ℕ) (a₁ a₂ : ℝ → ℝ) (lam₁ : ℝ) : Prop :=
  IntegrableOn
    (fun t ↦ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
      (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
    (Set.Ioi 0)

/-- Definitional unfolding lemma for `DivergesMomentIntegral`. -/
theorem divergesMomentIntegral_def (n : ℕ) (a : ℝ → ℝ) :
    DivergesMomentIntegral n a =
      ¬ IntegrableOn (fun t ↦ (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (Set.Ioi 0) := rfl

@[simp, grind =]
theorem divergesMomentIntegral_iff {n : ℕ} {a : ℝ → ℝ} :
    DivergesMomentIntegral n a ↔ ¬ ConvergesMomentIntegral n a := Iff.rfl

/-- Definitional unfolding lemma for `ConvergesMomentIntegral`. -/
theorem convergesMomentIntegral_def (n : ℕ) (a : ℝ → ℝ) :
    ConvergesMomentIntegral n a =
      IntegrableOn (fun t ↦ (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * a t) (Set.Ioi 0) := rfl

/-- Definitional unfolding lemma for `DivergesNestedMomentIntegral`. -/
theorem divergesNestedMomentIntegral_def (n₁ n₂ : ℕ) (a₁ a₂ : ℝ → ℝ) (lam₁ : ℝ) :
    DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁ =
      ¬ IntegrableOn
          (fun t ↦ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
            (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
          (Set.Ioi 0) := rfl

@[simp, grind =]
theorem divergesNestedMomentIntegral_iff {n₁ n₂ : ℕ} {a₁ a₂ : ℝ → ℝ} {lam₁ : ℝ} :
    DivergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁ ↔
      ¬ ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁ := Iff.rfl

/-- Definitional unfolding lemma for `ConvergesNestedMomentIntegral`. -/
theorem convergesNestedMomentIntegral_def (n₁ n₂ : ℕ) (a₁ a₂ : ℝ → ℝ) (lam₁ : ℝ) :
    ConvergesNestedMomentIntegral n₁ n₂ a₁ a₂ lam₁ =
      IntegrableOn
        (fun t ↦ (t ^ (n₁ - 1) / ((n₁ - 1).factorial : ℝ)) * a₁ t *
          (ODE.tailPolyIntegral (n₂ - 1) a₂ t) ^ lam₁)
        (Set.Ioi 0) := rfl

/-! ### 4. Symmetry Transformation Swapping Component Indices -/

/-- Index-swapping involution `(x₁, x₂) ↦ (x₂, -x₁)` used to deduce the `k = 2` case of
Theorems 3.1 and 3.2 from the `k = 1` case. -/
@[expose] def swapSolution (x₁ x₂ : ℝ → ℝ) : (ℝ → ℝ) × (ℝ → ℝ) :=
  (x₂, fun t ↦ -x₁ t)

/-- Definitional unfolding lemma for `swapSolution`. -/
theorem swapSolution_def (x₁ x₂ : ℝ → ℝ) :
    swapSolution x₁ x₂ = (x₂, fun t ↦ -x₁ t) := rfl

@[simp, grind =]
theorem swapSolution_fst (x₁ x₂ : ℝ → ℝ) : (swapSolution x₁ x₂).1 = x₂ := rfl

@[simp, grind =]
theorem swapSolution_snd (x₁ x₂ : ℝ → ℝ) : (swapSolution x₁ x₂).2 = fun t ↦ -x₁ t := rfl

private lemma iteratedDerivWithin_neg {k : ℕ} {u : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (hs : UniqueDiffOn ℝ s) (ht : t ∈ s) :
    iteratedDerivWithin k (fun r ↦ -u r) s t = -iteratedDerivWithin k u s t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ,
      derivWithin_congr (fun r hr ↦ ih hr) (ih ht)]
    by_cases hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin k u s) s t
    · have hneg : HasDerivWithinAt (fun r ↦ -iteratedDerivWithin k u s r)
          (-derivWithin (iteratedDerivWithin k u s) s t) s t := by
        unfold HasDerivWithinAt HasDerivAtFilter
        convert (hdiff.hasDerivWithinAt.const_smul (-1 : ℝ)) using 2
        · simp
        · ext; simp
      exact hneg.derivWithin (hs t ht)
    · have hndiff : ¬ DifferentiableWithinAt ℝ (fun r ↦ -iteratedDerivWithin k u s r) s t := by
        intro hneg
        exact hdiff (by simpa using hneg.neg)
      rw [derivWithin_zero_of_not_differentiableWithinAt hdiff,
        derivWithin_zero_of_not_differentiableWithinAt hndiff, neg_zero]

private lemma real_sign_neg_eq (y : ℝ) : Real.sign (-y) = -Real.sign y := by
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [Real.sign_of_neg hy, Real.sign_of_pos (neg_pos.mpr hy)]
  · simp
  · simp [Real.sign_of_pos hy, Real.sign_of_neg (neg_neg_of_pos hy)]

/-- Swapping `(1, 2)` maps solutions of `(n₁, n₂, f₁, f₂)` to solutions of
`(n₂, n₁, fun t y ↦ f₂ t (-y), fun t y ↦ -f₁ t y)`. -/
theorem IsSolution.swap {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) :
    IsSolution n₂ n₁ (fun t y ↦ f₂ t (-y)) (fun t y ↦ -f₁ t y) t₀ x₂ (fun t ↦ -x₁ t) := by
  refine ⟨?_, ?_⟩
  · simpa [neg_neg] using h.2
  · rcases h.1 with ⟨hn₁, hc₁, hint₁⟩
    refine ⟨hn₁, hc₁.neg, fun a b ha hab ↦ ?_⟩
    rcases hint₁ a b ha hab with ⟨hi, heq⟩
    refine ⟨hi.neg, ?_⟩
    rw [iteratedDerivWithin_neg (uniqueDiffOn_Ici t₀) (le_trans ha hab),
      iteratedDerivWithin_neg (uniqueDiffOn_Ici t₀) ha,
      intervalIntegral.integral_neg]
    linarith

/-- Swapping `(1, 2)` preserves properness of solutions. -/
theorem IsProperSolution.swap {n₁ n₂ : ℕ} {f₁ f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ}
    (h : IsProperSolution n₁ n₂ f₁ f₂ t₀ x₁ x₂) :
    IsProperSolution n₂ n₁ (fun t y ↦ f₂ t (-y)) (fun t y ↦ -f₁ t y) t₀ x₂ (fun t ↦ -x₁ t) := by
  refine ⟨h.1.swap, fun t ht ↦ ?_⟩
  obtain ⟨τ, hτ, hpos⟩ := h.2 t ht
  exact ⟨τ, hτ, by simpa [abs_neg, add_comm] using hpos⟩

/-- Swapping `(1, 2)` preserves `SatisfiesSignLowerBound`. -/
theorem SatisfiesSignLowerBound.swap {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ : ℝ}
    (h : SatisfiesSignLowerBound f₁ f₂ a₁ a₂ lam₁ lam₂) :
    SatisfiesSignLowerBound (fun t y ↦ f₂ t (-y)) (fun t y ↦ -f₁ t y) a₂ a₁ lam₂ lam₁ := by
  intro t ht y
  rcases h t ht (-y) with ⟨_, h2⟩
  rcases h t ht y with ⟨h1, _⟩
  refine ⟨?_, ?_⟩
  · rw [abs_neg, real_sign_neg_eq] at h2
    linarith [show -f₂ t (-y) * -Real.sign y = f₂ t (-y) * Real.sign y by ring]
  · simpa [neg_neg] using h1

/-- Swapping `(1, 2)` preserves `SatisfiesSignBounds`. -/
theorem SatisfiesSignBounds.swap {f₁ f₂ : ℝ → ℝ → ℝ} {a₁ a₂ : ℝ → ℝ} {lam₁ lam₂ M : ℝ}
    (h : SatisfiesSignBounds f₁ f₂ a₁ a₂ lam₁ lam₂ M) :
    SatisfiesSignBounds (fun t y ↦ f₂ t (-y)) (fun t y ↦ -f₁ t y) a₂ a₁ lam₂ lam₁ M := by
  intro t ht y
  rcases h t ht (-y) with ⟨_, h2⟩
  rcases h t ht y with ⟨h1, _⟩
  rw [abs_neg, real_sign_neg_eq] at h2
  have heq : -f₂ t (-y) * -Real.sign y = f₂ t (-y) * Real.sign y := by ring
  rw [heq] at h2
  exact ⟨h2, by simpa [neg_neg] using h1⟩

/-- Swapping `(1, 2)` preserves `IsCaratheodoryOn`. -/
theorem IsCaratheodoryOn.swap_fst {f₂ : ℝ → ℝ → ℝ} {t₀ : ℝ} (hf₂ : IsCaratheodoryOn f₂ t₀) :
    IsCaratheodoryOn (fun t y ↦ f₂ t (-y)) t₀ := by
  rcases hf₂ with ⟨hm, hc, hb⟩
  refine ⟨fun y ↦ hm (-y), ?_, fun a b R ha hab hR ↦ ?_⟩
  · filter_upwards [hc] with t hct
    exact hct.comp continuous_neg
  · obtain ⟨m, hm_int, hm_b⟩ := hb a b R ha hab hR
    refine ⟨m, hm_int, ?_⟩
    filter_upwards [hm_b] with t hmt x hx
    exact hmt (-x) (by simpa [abs_neg] using hx)

/-- Swapping `(1, 2)` preserves `IsCaratheodoryOn` in the second component. -/
theorem IsCaratheodoryOn.swap_snd {f₁ : ℝ → ℝ → ℝ} {t₀ : ℝ} (hf₁ : IsCaratheodoryOn f₁ t₀) :
    IsCaratheodoryOn (fun t y ↦ -f₁ t y) t₀ := by
  rcases hf₁ with ⟨hm, hc, hb⟩
  refine ⟨fun y ↦ (hm y).neg, ?_, fun a b R ha hab hR ↦ ?_⟩
  · filter_upwards [hc] with t hct
    exact hct.neg
  · obtain ⟨m, hm_int, hm_b⟩ := hb a b R ha hab hR
    refine ⟨m, hm_int, ?_⟩
    filter_upwards [hm_b] with t hmt x hx
    simpa [abs_neg] using hmt x hx

/-- Swapping `(1, 2)` preserves oscillation on `[t₀, ∞)`. -/
theorem isOscillatingOn_swap_iff {t₀ : ℝ} {x₁ x₂ : ℝ → ℝ} :
    IsOscillatingOn t₀ x₂ (fun t ↦ -x₁ t) ↔ IsOscillatingOn t₀ x₁ x₂ := by
  simp only [isOscillatingOn_iff, neg_eq_zero]
  exact and_comm

end Papers.arxiv_2303_02914

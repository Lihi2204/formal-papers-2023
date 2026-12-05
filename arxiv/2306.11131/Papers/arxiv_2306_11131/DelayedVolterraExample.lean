module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javad A. Asadzade, Jasarat J. Gasimov, and
   Nazim I. Mahmudov, "Delayed Gronwall inequality with weakly singular kernel",
   arXiv:2306.11131 (v1), https://arxiv.org/abs/2306.11131. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2306_11131.DelayedVolterraWellPosed

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Example 4.1: Singular Delayed Volterra Equation with Discontinuous Solution at $t = 1$

This module formalizes Example 4.1 (Eq. `(4.14)`, `main.tex:449-512`)
of Javad A. Asadzade, Jasarat J. Gasimov, and Nazim I. Mahmudov, *Delayed Gronwall inequality with
weakly singular kernel* (`arXiv:2306.11131v1`).

## Main declarations

* `exampleVolterraKernel`, `exampleDriftWeight`, `exampleLipschitzWeight`, `exampleForcing`:
  the explicit singular generator $\kappa$, drift weight $L_0(s) = |s - 1|^{-(2 - \nu - \delta)}$,
  Lipschitz weight $L(s) = |s - 1|^{-(1 - \nu)}$, and forcing $\zeta(t) = |t - 1|^{-(1 - \sigma)}$
  from Example 4.1 (Eq. `(4.14)`).
* `example_isDelayedVolterraKernelLp`, `example_isDelayedVolterraGenerator`,
  `example_isDelayedVolterraGenerator_general`, `example_forcing_memLp`: verification of the
  $L^p$-regime kernel, generator, and forcing hypotheses for $\nu, \beta \in (0, 1)$,
  $\sigma, \delta \in (0, 1]$, $\gamma \in \mathbb{R}$, $T > 0$, $\nu + \beta > 1$,
  $\nu + \delta > 1$, and $p \in (1 / \nu, 1 / \max(1 - \sigma, 2 - \nu - \beta - \delta)_+)$.
* `example_exists_unique_solution`: existence and almost-everywhere uniqueness of the $L^p$
  solution to Eq. `(4.14)` for arbitrary $T > 0$ and $\gamma \in \mathbb{R}$.
* `example_solution_blowup_and_discontinuous_at_one`, `example_solution_witness`: for
  $\nu = 2/3$, $\beta = 1/2$, $\delta = 1/2$, $\sigma = 1$, arbitrary $\gamma \in \mathbb{R}$,
  $T > 1$, and $p \in (3/2, 3)$, the unique $L^p$ solution $\xi$ satisfies
  $\xi(t) \ge 1 + \int_0^t (1 - s)^{-5/6} (t - s)^{-1/2}\,ds \to +\infty$ as $t \to 1^-$ and
  admits no representative continuous at $t = 1$ despite the continuity of $\zeta \equiv 1$,
  with an unconditional witness at $(\gamma, h, p, T) = (2, 1, 2, 2)$.
* `not_example_isDelayedVolterraGenerator_gamma_gt_one`,
  `not_example_isDelayedVolterraGenerator_gamma_lt_one`,
  `not_example_isSmoothDelayedVolterraGenerator`, `not_example_driftWeight_memLp_inv_beta`:
  counterexamples refuting `(4.4)` with unscaled $L(s) = |s - 1|^{-(1 - \nu)}$ in both
  $\gamma > 1$ and $\gamma < 1, T > 2$ regimes, refuting literal Assumption `(H)`
  (`IsSmoothDelayedVolterraGenerator`) across all parameters, and showing
  $L_0 \notin L^{1/\beta}(0, 1) = L^2(0, 1)$ at $\nu = 2/3, \beta = \delta = 1/2$.

## Source correspondence

* Section 4, Example 4.1 (Eq. `(4.14)`, `main.tex:449-512`):
  `exampleVolterraKernel`, `exampleDriftWeight`, `exampleLipschitzWeight`, `exampleForcing`,
  `example_isDelayedVolterraKernelLp`, `example_isDelayedVolterraGenerator`,
  `example_isDelayedVolterraGenerator_general`, `example_forcing_memLp`,
  `example_exists_unique_solution`, `example_solution_blowup_and_discontinuous_at_one`,
  `example_solution_witness`, `not_example_isDelayedVolterraGenerator_gamma_gt_one`,
  `not_example_isDelayedVolterraGenerator_gamma_lt_one`,
  `not_example_isSmoothDelayedVolterraGenerator`, and `not_example_driftWeight_memLp_inv_beta`.

## Formalization notes

* In Example 4.1 (`main.tex:449-512`), `main.tex:453` states $\gamma < 1$ whereas `main.tex:459`
  states $\gamma > 1$, and `main.tex:461` chooses unscaled $L(s) = |s - 1|^{-(1 - \nu)}$. Since
  the exact Lipschitz modulus on $\Delta_T$ carries the factor
  $\frac{1}{2} |s - 1|^{1 - \delta} |t + 1|^{2\gamma - 2}$, unscaled `exampleLipschitzWeight ν`
  fails `(4.4)` whenever $\gamma > 1$ (e.g. $\gamma = 2, T = 1$) and whenever $\gamma \le 1$,
  $T > 2$, and $2\gamma > 1 + \delta$ (e.g. $\gamma = 7/8, T = 18$). Both regimes are refuted
  under all remaining Example 4.1 hypotheses in
  `not_example_isDelayedVolterraGenerator_gamma_gt_one` and
  `not_example_isDelayedVolterraGenerator_gamma_lt_one`, while
  `example_isDelayedVolterraGenerator` restricts unscaled `L` to $\gamma \le 1, T \le 2$ and
  `example_isDelayedVolterraGenerator_general` scales `L` by
  $(\max(1, T))^{1 - \delta} \max(1, (T + 1)^{2\gamma - 2})$ for arbitrary $\gamma, T > 0$.
* `exampleVolterraKernel` is not $C^1$ where $x = 0$ or $y = 0$ due to $|x| + |y|$ (refuted for
  all parameters in `not_example_isSmoothDelayedVolterraGenerator`), and for $\nu = 2/3,
  \beta = \delta = 1/2$ (`main.tex:508`), $L_0(s) = |s - 1|^{-5/6} \notin L^{1/\beta}(0, 1)$
  (proved in `not_example_driftWeight_memLp_inv_beta`), so well-posedness relies on
  `IsDelayedVolterraGenerator` rather than literal `(H)`.
* Printed typos also appear at `main.tex:473` ($\nu + \beta > 1$ for $\nu + \delta > 1$),
  `main.tex:477` ($L \in L^{(1/\beta \vee 1)+}$), `main.tex:497` (referring to Eq. `(4.14)` as
  `(4.10)`), and `main.tex:500` (missing $1 +$).
-/

public section

namespace Papers.arxiv_2306_11131

open MeasureTheory
open scoped ENNReal

section ExampleDefinitions

/-- Singular generator $\kappa$ from Example 4.1 (`main.tex:451-454`):
$$\kappa(t, s, x, y, u) =
  \frac{\sqrt{|s - 1|^{2\delta - 2} |t + 1|^{2 - 2\gamma} + |x| + |y|}}
       {|s - 1|^{1 - \nu} |t + 1|^{1 - \gamma}}.$$ -/
noncomputable def exampleVolterraKernel {U : Type*} (ν δ γ : ℝ)
    (t s x y : ℝ) (_u : U) : ℝ :=
  Real.sqrt (|s - 1| ^ (2 * δ - 2) * |t + 1| ^ (2 - 2 * γ) + |x| + |y|) /
    (|s - 1| ^ (1 - ν) * |t + 1| ^ (1 - γ))

theorem exampleVolterraKernel_def {U : Type*} (ν δ γ t s x y : ℝ) (u : U) :
    exampleVolterraKernel ν δ γ t s x y u =
      Real.sqrt (|s - 1| ^ (2 * δ - 2) * |t + 1| ^ (2 - 2 * γ) + |x| + |y|) /
        (|s - 1| ^ (1 - ν) * |t + 1| ^ (1 - γ)) := by rfl

/-- Singular drift weight $L_0(s) = |s - 1|^{-(2 - \nu - \delta)}$ from Example 4.1
(`main.tex:461`). -/
noncomputable def exampleDriftWeight (ν δ s : ℝ) : ℝ :=
  1 / |s - 1| ^ (2 - ν - δ)

theorem exampleDriftWeight_def (ν δ s : ℝ) :
    exampleDriftWeight ν δ s = 1 / |s - 1| ^ (2 - ν - δ) := by rfl

/-- Singular Lipschitz weight $L(s) = |s - 1|^{-(1 - \nu)}$ from Example 4.1 (`main.tex:461`). -/
noncomputable def exampleLipschitzWeight (ν s : ℝ) : ℝ :=
  1 / |s - 1| ^ (1 - ν)

theorem exampleLipschitzWeight_def (ν s : ℝ) :
    exampleLipschitzWeight ν s = 1 / |s - 1| ^ (1 - ν) := by rfl

/-- Singular forcing function $\zeta(t) = |t - 1|^{-(1 - \sigma)}$ from Example 4.1
(`main.tex:461`). -/
noncomputable def exampleForcing (σ t : ℝ) : ℝ :=
  1 / |t - 1| ^ (1 - σ)

theorem exampleForcing_def (σ t : ℝ) :
    exampleForcing σ t = 1 / |t - 1| ^ (1 - σ) := by rfl

@[simp, grind =]
theorem exampleForcing_one (t : ℝ) : exampleForcing 1 t = 1 := by
  simp [exampleForcing_def]

end ExampleDefinitions

section IntegrabilityHelpers

private lemma integrableOn_abs_sub_one_rpow_Ioo {T α : ℝ} (_hT : 0 < T) (hα : α < 1) :
    IntegrableOn (fun s : ℝ ↦ |s - 1| ^ (-α)) (Set.Ioo 0 T) volume := by
  have hexp : -1 < -α := by linarith
  have hint_unit : IntegrableOn (fun u : ℝ ↦ u ^ (-α)) (Set.Ioo (0 : ℝ) 1) volume :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp
  have hint_left : IntegrableOn (fun s : ℝ ↦ |s - 1| ^ (-α)) (Set.Ioo (0 : ℝ) 1) volume := by
    have hmp : MeasurePreserving (fun s : ℝ ↦ 1 - s) volume volume := by
      have hfn : (fun s : ℝ ↦ (1 : ℝ) - s) = (fun s : ℝ ↦ 1 + s) ∘ (fun s : ℝ ↦ -s) := by
        ext s; simp [sub_eq_add_neg]
      rw [hfn]
      exact (measurePreserving_add_left volume 1).comp (Measure.measurePreserving_neg volume)
    have hcomp : Integrable (fun s : ℝ ↦ ((Set.Ioo (0 : ℝ) 1).indicator
        (fun u : ℝ ↦ u ^ (-α))) (1 - s)) volume :=
      (hmp.integrable_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_Ioo).mpr hint_unit)
    rw [← integrable_indicator_iff measurableSet_Ioo]
    refine hcomp.congr (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only
    by_cases hs : s ∈ Set.Ioo (0 : ℝ) 1
    · have h1s : 1 - s ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hs.2, by linarith [hs.1]⟩
      rw [Set.indicator_of_mem hs, Set.indicator_of_mem h1s, abs_of_neg (sub_neg.mpr hs.2),
        neg_sub]
    · have h1s : 1 - s ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hs ⟨by linarith [hm.2], sub_pos.mp hm.1⟩
      rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem h1s]
  rcases le_or_gt T 1 with hT1 | hT1
  · exact hint_left.mono_set (Set.Ioo_subset_Ioo_right hT1)
  · have hT_sub : 0 < T - 1 := sub_pos.mpr hT1
    have hint_shift : IntegrableOn (fun u : ℝ ↦ u ^ (-α)) (Set.Ioo 0 (T - 1)) volume :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff hT_sub).mpr hexp
    have hint_right : IntegrableOn (fun s : ℝ ↦ |s - 1| ^ (-α)) (Set.Ioo 1 T) volume := by
      have hmp : MeasurePreserving (fun s : ℝ ↦ s - 1) volume volume :=
        measurePreserving_sub_right volume 1
      have hcomp : Integrable (fun s : ℝ ↦ ((Set.Ioo 0 (T - 1)).indicator
          (fun u : ℝ ↦ u ^ (-α))) (s - 1)) volume :=
        (hmp.integrable_comp_emb (Homeomorph.subRight (1 : ℝ)).measurableEmbedding).mpr
          ((integrable_indicator_iff measurableSet_Ioo).mpr hint_shift)
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine hcomp.congr (Filter.Eventually.of_forall fun s ↦ ?_)
      dsimp only
      by_cases hs : s ∈ Set.Ioo 1 T
      · have hs1 : s - 1 ∈ Set.Ioo 0 (T - 1) := ⟨sub_pos.mpr hs.1, sub_lt_sub_right hs.2 1⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs1, abs_of_pos (sub_pos.mpr hs.1)]
      · have hs1 : s - 1 ∉ Set.Ioo 0 (T - 1) := fun hm ↦
          hs ⟨by linarith [hm.1], by linarith [hm.2]⟩
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs1]
    have hunion_ae : (Set.Ioo (0 : ℝ) 1 ∪ Set.Ioo 1 T : Set ℝ) =ᵐ[volume] Set.Ioo 0 T := by
      rw [← Set.Ioo_union_Ico_eq_Ioo zero_lt_one hT1.le]
      refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ico
      rfl
    rw [IntegrableOn, ← Measure.restrict_congr_set hunion_ae]
    exact hint_left.union hint_right

private lemma memLp_one_div_abs_sub_one_rpow {T α r : ℝ} (hT : 0 < T) (hr : 0 < r)
    (hαr : α * r < 1) :
    MemLp (fun s : ℝ ↦ 1 / |s - 1| ^ α) (ENNReal.ofReal r) (volume.restrict (Set.Ioo 0 T)) := by
  have hr_ne0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr).ne'
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦ 1 / |s - 1| ^ α)
      (volume.restrict (Set.Ioo 0 T)) :=
    (measurable_const.div
      ((measurable_id.sub measurable_const).norm.pow_const α)).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas hr_ne0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]
  have hint : IntegrableOn (fun s : ℝ ↦ |s - 1| ^ (-(α * r))) (Set.Ioo 0 T) volume :=
    integrableOn_abs_sub_one_rpow_Ioo hT hαr
  have hae : ∀ᵐ s ∂volume.restrict (Set.Ioo 0 T),
      |s - 1| ^ (-(α * r)) = ‖1 / |s - 1| ^ α‖ ^ r := by
    have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by simp [ae_iff]
    filter_upwards [ae_restrict_of_ae hne1] with s hs
    have hs1 : 0 < |s - 1| := abs_pos.mpr (sub_ne_zero.mpr hs)
    have hpow_pos : 0 < |s - 1| ^ α := Real.rpow_pos_of_pos hs1 α
    rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hpow_pos), one_div,
      ← Real.rpow_neg hs1.le, ← Real.rpow_mul hs1.le]
    ring_nf
  exact hint.congr_fun_ae hae

private lemma memLpPlus_one_div_abs_sub_one_rpow {T α p₀ : ℝ} (hT : 0 < T) (hp₀ : 1 ≤ p₀)
    (hα : α * p₀ < 1) :
    MemLpPlus (fun s : ℝ ↦ 1 / |s - 1| ^ α) p₀ (volume.restrict (Set.Ioo 0 T)) := by
  rw [memLpPlus_iff]
  rcases le_or_gt α 0 with hα0 | hα0
  · refine ⟨p₀ + 1, by linarith, memLp_one_div_abs_sub_one_rpow hT (by linarith) ?_⟩
    nlinarith
  · have hp₀_lt : p₀ < 1 / α := by rw [lt_div_iff₀ hα0, mul_comm]; exact hα
    let r : ℝ := (p₀ + 1 / α) / 2
    have hr_gt : p₀ < r := by dsimp [r]; linarith
    have hr_lt : r < 1 / α := by dsimp [r]; linarith
    exact ⟨r, hr_gt, memLp_one_div_abs_sub_one_rpow hT (by linarith)
      (by rw [mul_comm, ← lt_div_iff₀ hα0]; exact hr_lt)⟩

end IntegrabilityHelpers

section ExampleWellPosedness

/-- Verification of `IsDelayedVolterraKernelLp` for Example 4.1 (`main.tex:467-496`). -/
theorem example_isDelayedVolterraKernelLp {ν β δ p T : ℝ}
    (hν : ν ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1)
    (hT : 0 < T) (hνβ : 1 < ν + β) (hνδ : 1 < ν + δ)
    (hp_low : 1 / ν < p) (hp_high : (2 - ν - β - δ) * p < 1) :
    IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ) (exampleLipschitzWeight ν) := by
  have h1ν : 1 < 1 / ν := one_lt_one_div hν.1 hν.2
  have hp1 : 1 < p := h1ν.trans hp_low
  have hβ0 : 0 < β := hβ.1
  have h1β : 1 < 1 / β := one_lt_one_div hβ0 hβ.2
  have hL₀_nn : ∀ s, 0 ≤ exampleDriftWeight ν δ s := fun s ↦ by
    rw [exampleDriftWeight_def]
    exact one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hL_nn : ∀ s, 0 ≤ exampleLipschitzWeight ν s := fun s ↦ by
    rw [exampleLipschitzWeight_def]
    exact one_div_nonneg.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hα₀_lt1 : 2 - ν - δ < 1 := by linarith
  have hα₀_prod : (2 - ν - δ) * max (p / (1 + β * p)) 1 < 1 := by
    rcases le_total (p / (1 + β * p)) 1 with hm | hm
    · rw [max_eq_right hm, mul_one]; exact hα₀_lt1
    · rw [max_eq_left hm]
      have hden : 0 < 1 + β * p := by positivity
      rw [← mul_div_assoc, div_lt_one hden]
      linarith
  have hα_prod : (1 - ν) * max (1 / β) (p / (p - 1)) < 1 := by
    rcases le_total (1 / β) (p / (p - 1)) with hm | hm
    · rw [max_eq_right hm]
      have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
      rw [← mul_div_assoc, div_lt_one hp_sub]
      have h1 : 1 < ν * p := by rw [mul_comm]; exact (div_lt_iff₀ hν.1).mp hp_low
      linarith
    · rw [max_eq_left hm, ← mul_div_assoc, div_lt_one hβ0]
      linarith
  rw [isDelayedVolterraKernelLp_of_ne_one_iff hp1.ne']
  refine ⟨hL₀_nn, hL_nn, ?_, ?_⟩
  · change MemLpPlus (fun s : ℝ ↦ 1 / |s - 1| ^ (2 - ν - δ)) _ _
    exact memLpPlus_one_div_abs_sub_one_rpow hT (le_max_right _ _) hα₀_prod
  · change MemLpPlus (fun s : ℝ ↦ 1 / |s - 1| ^ (1 - ν)) _ _
    exact memLpPlus_one_div_abs_sub_one_rpow hT (h1β.le.trans (le_max_left _ _)) hα_prod

private lemma example_isDelayedVolterraGenerator_scaled {U : Type*} [MetricSpace U]
    {ν β δ γ p T C : ℝ} (u₀ : U)
    (hν : ν ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hT0 : 0 < T) (hνβ : 1 < ν + β) (hνδ : 1 < ν + δ)
    (hp_low : 1 / ν < p) (hp_high : (2 - ν - β - δ) * p < 1)
    (hC1 : 1 ≤ C)
    (hC_bd : ∀ q ∈ volterraSimplex T, q.2 ≠ 1 →
      1 ≤ C * (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (2 - 2 * γ))) :
    IsDelayedVolterraGenerator β p T u₀ (exampleDriftWeight ν δ)
      (fun s ↦ C * exampleLipschitzWeight ν s) (exampleVolterraKernel ν δ γ) := by
  have h1ν : 1 < 1 / ν := one_lt_one_div hν.1 hν.2
  have hp1 : 1 < p := h1ν.trans hp_low
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hK0 := example_isDelayedVolterraKernelLp hν hβ hT0 hνβ hνδ hp_low hp_high
  rw [isDelayedVolterraKernelLp_of_ne_one_iff hp1.ne'] at hK0
  have hK_scaled : IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ)
      (fun s ↦ C * exampleLipschitzWeight ν s) := by
    rw [isDelayedVolterraKernelLp_of_ne_one_iff hp1.ne']
    refine ⟨hK0.1, fun s ↦ mul_nonneg hC0 (hK0.2.1 s), hK0.2.2.1, ?_⟩
    obtain ⟨r, hr_gt, hL_r⟩ := memLpPlus_iff.mp hK0.2.2.2
    exact memLpPlus_iff.mpr ⟨r, hr_gt, hL_r.const_mul C⟩
  rw [isDelayedVolterraGenerator_iff]
  refine ⟨?_, ?_, ?_, hK_scaled⟩
  · intro x y u
    have hmeas : Measurable (fun q : ℝ × ℝ ↦ exampleVolterraKernel ν δ γ q.1 q.2 x y u) := by
      simp only [exampleVolterraKernel_def]
      have h1 : Measurable (fun q : ℝ × ℝ ↦ |q.2 - 1| ^ (2 * δ - 2)) :=
        (measurable_snd.sub measurable_const).norm.pow_const _
      have h2 : Measurable (fun q : ℝ × ℝ ↦ |q.1 + 1| ^ (2 - 2 * γ)) :=
        (measurable_fst.add measurable_const).norm.pow_const _
      have hnum : Measurable (fun q : ℝ × ℝ ↦
          Real.sqrt (|q.2 - 1| ^ (2 * δ - 2) * |q.1 + 1| ^ (2 - 2 * γ) + |x| + |y|)) :=
        (((h1.mul h2).add measurable_const).add measurable_const).sqrt
      have hden : Measurable (fun q : ℝ × ℝ ↦ |q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ)) :=
        ((measurable_snd.sub measurable_const).norm.pow_const _).mul
          ((measurable_fst.add measurable_const).norm.pow_const _)
      exact hnum.div hden
    exact hmeas.aestronglyMeasurable
  · intro q hq
    rw [mem_volterraSimplex_iff] at hq
    rw [exampleVolterraKernel_def, exampleDriftWeight_def, Real.norm_eq_abs]
    by_cases hs1 : q.2 = 1
    · have h1ν' : 0 < 1 - ν := sub_pos.mpr hν.2
      have h2νδ : 0 < 2 - ν - δ := by linarith [hδ.2]
      simp [hs1, Real.zero_rpow h1ν'.ne', Real.zero_rpow h2νδ.ne']
    · have hs_pos : 0 < |q.2 - 1| := abs_pos.mpr (sub_ne_zero.mpr hs1)
      have ht_gt1 : 1 < |q.1 + 1| := by
        rw [abs_of_pos (by linarith [hq.1, hq.2.1])]
        linarith [hq.1, hq.2.1]
      have ht_pos : 0 < |q.1 + 1| := zero_lt_one.trans ht_gt1
      have hsq : |q.2 - 1| ^ (2 * δ - 2) * |q.1 + 1| ^ (2 - 2 * γ) + |0| + |0| =
          (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ)) ^ 2 := by
        simp only [abs_zero, add_zero]
        rw [mul_pow, ← Real.rpow_natCast (|q.2 - 1| ^ (δ - 1)),
          ← Real.rpow_natCast (|q.1 + 1| ^ (1 - γ)),
          ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul ht_pos.le]
        push_cast
        ring_nf
      rw [hsq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
        (Real.rpow_nonneg ht_pos.le _))]
      have hden_pos : 0 < |q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ) :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos ht_pos _)
      rw [abs_of_pos (div_pos (mul_pos (Real.rpow_pos_of_pos hs_pos _)
        (Real.rpow_pos_of_pos ht_pos _)) hden_pos)]
      have hcancel : |q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ) /
          (|q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ)) =
          1 / |q.2 - 1| ^ (2 - ν - δ) := by
        rw [mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht_pos _).ne',
          ← Real.rpow_sub hs_pos, one_div, ← Real.rpow_neg hs_pos.le]
        congr 1; ring
      rw [hcancel]
  · intro q hq x x' y y' u u'
    have hq_mem := hq
    rw [mem_volterraSimplex_iff] at hq
    rw [exampleVolterraKernel_def, exampleVolterraKernel_def, exampleLipschitzWeight_def,
      Real.norm_eq_abs]
    by_cases hs1 : q.2 = 1
    · have h1ν' : 0 < 1 - ν := sub_pos.mpr hν.2
      simp [hs1, Real.zero_rpow h1ν'.ne']
    · have hs_pos : 0 < |q.2 - 1| := abs_pos.mpr (sub_ne_zero.mpr hs1)
      have ht_gt1 : 1 < |q.1 + 1| := by
        rw [abs_of_pos (by linarith [hq.1, hq.2.1])]
        linarith [hq.1, hq.2.1]
      have ht_pos : 0 < |q.1 + 1| := zero_lt_one.trans ht_gt1
      let A : ℝ := |q.2 - 1| ^ (2 * δ - 2) * |q.1 + 1| ^ (2 - 2 * γ)
      have hA_pos : 0 < A :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos ht_pos _)
      let B₁ : ℝ := A + |x| + |y|
      let B₂ : ℝ := A + |x'| + |y'|
      have hB₁_ge : A ≤ B₁ := by dsimp [B₁]; linarith [abs_nonneg x, abs_nonneg y]
      have hB₂_ge : A ≤ B₂ := by dsimp [B₂]; linarith [abs_nonneg x', abs_nonneg y']
      have hB₁_pos : 0 < B₁ := hA_pos.trans_le hB₁_ge
      have hB₂_pos : 0 < B₂ := hA_pos.trans_le hB₂_ge
      have hsum_sqrt_pos : 0 < Real.sqrt B₁ + Real.sqrt B₂ :=
        add_pos (Real.sqrt_pos.mpr hB₁_pos) (Real.sqrt_pos.mpr hB₂_pos)
      have hsqrt_diff : |Real.sqrt B₁ - Real.sqrt B₂| ≤
          (|x - x'| + |y - y'|) / (2 * Real.sqrt A) := by
        have hmul_id : (Real.sqrt B₁ - Real.sqrt B₂) * (Real.sqrt B₁ + Real.sqrt B₂) =
            B₁ - B₂ := by
          have := Real.sq_sqrt hB₁_pos.le
          have := Real.sq_sqrt hB₂_pos.le
          nlinarith
        have habs_eq : |Real.sqrt B₁ - Real.sqrt B₂| =
            |B₁ - B₂| / (Real.sqrt B₁ + Real.sqrt B₂) := by
          rw [eq_div_iff hsum_sqrt_pos.ne', ← abs_of_pos hsum_sqrt_pos, ← abs_mul, hmul_id]
        have hB_diff : |B₁ - B₂| ≤ |x - x'| + |y - y'| := by
          have heq : B₁ - B₂ = (|x| - |x'|) + (|y| - |y'|) := by dsimp [B₁, B₂]; ring
          have hx_abs : |(|x| - |x'|)| ≤ |x - x'| := abs_le.mpr
            ⟨by linarith [abs_sub_abs_le_abs_sub x' x, abs_sub_comm x x'],
              abs_sub_abs_le_abs_sub x x'⟩
          have hy_abs : |(|y| - |y'|)| ≤ |y - y'| := abs_le.mpr
            ⟨by linarith [abs_sub_abs_le_abs_sub y' y, abs_sub_comm y y'],
              abs_sub_abs_le_abs_sub y y'⟩
          rw [heq]
          exact (abs_add_le _ _).trans (add_le_add hx_abs hy_abs)
        have hden_ge : 2 * Real.sqrt A ≤ Real.sqrt B₁ + Real.sqrt B₂ := by
          linarith [Real.sqrt_le_sqrt hB₁_ge, Real.sqrt_le_sqrt hB₂_ge]
        rw [habs_eq]
        exact (div_le_div_of_nonneg_right hB_diff hsum_sqrt_pos.le).trans
          (div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
            (by positivity) hden_ge)
      have hsqrtA_eq : Real.sqrt A = |q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ) := by
        have hsq : A = (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ)) ^ 2 := by
          dsimp [A]
          rw [mul_pow, ← Real.rpow_natCast (|q.2 - 1| ^ (δ - 1)),
            ← Real.rpow_natCast (|q.1 + 1| ^ (1 - γ)),
            ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul ht_pos.le]
          push_cast; ring_nf
        rw [hsq, Real.sqrt_sq (mul_nonneg (Real.rpow_nonneg hs_pos.le _)
          (Real.rpow_nonneg ht_pos.le _))]
      let D : ℝ := |q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ)
      have hD_pos : 0 < D :=
        mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos ht_pos _)
      rw [← sub_div, abs_div, abs_of_pos hD_pos]
      change |Real.sqrt B₁ - Real.sqrt B₂| / D ≤ _
      have hstep1 : |Real.sqrt B₁ - Real.sqrt B₂| / D ≤
          (|x - x'| + |y - y'|) / (2 * Real.sqrt A * D) :=
        (div_le_div_of_nonneg_right hsqrt_diff hD_pos.le).trans_eq (div_div _ _ _)
      have hC_pos : 0 < C := zero_lt_one.trans_le hC1
      have h2AD_ge : |q.2 - 1| ^ (1 - ν) / C ≤ 2 * Real.sqrt A * D := by
        rw [hsqrtA_eq]
        dsimp [D]
        have hpow_prod : (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ)) *
            (|q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ)) =
            |q.2 - 1| ^ (1 - ν) * (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (2 - 2 * γ)) := by
          have ht_mul : |q.1 + 1| ^ (1 - γ) * |q.1 + 1| ^ (1 - γ) =
              |q.1 + 1| ^ (2 - 2 * γ) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          calc (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (1 - γ)) *
                (|q.2 - 1| ^ (1 - ν) * |q.1 + 1| ^ (1 - γ))
              = |q.2 - 1| ^ (1 - ν) * (|q.2 - 1| ^ (δ - 1) *
                  (|q.1 + 1| ^ (1 - γ) * |q.1 + 1| ^ (1 - γ))) := by ring
            _ = |q.2 - 1| ^ (1 - ν) * (|q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (2 - 2 * γ)) := by
                rw [ht_mul]
        rw [mul_assoc, hpow_prod]
        have hprod_ge : C⁻¹ ≤ |q.2 - 1| ^ (δ - 1) * |q.1 + 1| ^ (2 - 2 * γ) := by
          rw [← one_div, div_le_iff₀ hC_pos]
          simpa only [mul_comm] using hC_bd q hq_mem hs1
        have hL_pos : 0 < |q.2 - 1| ^ (1 - ν) := Real.rpow_pos_of_pos hs_pos _
        rw [div_eq_mul_inv]
        nlinarith [mul_le_mul_of_nonneg_left hprod_ge hL_pos.le,
          mul_nonneg hL_pos.le (inv_nonneg.mpr hC0)]
      refine hstep1.trans ?_
      have hdiv_le : (|x - x'| + |y - y'|) / (2 * Real.sqrt A * D) ≤
          (|x - x'| + |y - y'|) / (|q.2 - 1| ^ (1 - ν) / C) :=
        div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _))
          (div_pos (Real.rpow_pos_of_pos hs_pos _) hC_pos) h2AD_ge
      rw [div_div_eq_mul_div] at hdiv_le
      have hrhs_eq : C * (1 / |q.2 - 1| ^ (1 - ν)) * (‖x - x'‖ + ‖y - y'‖ + dist u u') =
          (‖x - x'‖ + ‖y - y'‖ + dist u u') * C / |q.2 - 1| ^ (1 - ν) := by ring
      rw [hrhs_eq]
      simp only [Real.norm_eq_abs] at hdiv_le ⊢
      refine hdiv_le.trans ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dist_nonneg) hC0)
        (Real.rpow_nonneg hs_pos.le _)

/-- Verification of `IsDelayedVolterraGenerator` for Example 4.1 (`main.tex:451-496`) with
unscaled Lipschitz weight $L(s) = |s - 1|^{-(1 - \nu)}$ on the valid sub-regime $\gamma \le 1$
and $T \in (0, 2]$ (outside this sub-regime unscaled `exampleLipschitzWeight` fails `(4.4)`;
see `example_isDelayedVolterraGenerator_general` and `ExampleDiscrepancies`). -/
theorem example_isDelayedVolterraGenerator {U : Type*} [MetricSpace U]
    {ν β δ γ p T : ℝ} (u₀ : U)
    (hν : ν ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hγ : γ ≤ 1) (hT0 : 0 < T) (hT2 : T ≤ 2)
    (hνβ : 1 < ν + β) (hνδ : 1 < ν + δ)
    (hp_low : 1 / ν < p) (hp_high : (2 - ν - β - δ) * p < 1) :
    IsDelayedVolterraGenerator β p T u₀ (exampleDriftWeight ν δ) (exampleLipschitzWeight ν)
      (exampleVolterraKernel ν δ γ) := by
  have hgen := example_isDelayedVolterraGenerator_scaled u₀ hν hβ hδ hT0 hνβ hνδ hp_low hp_high
    le_rfl fun q hq hs1 ↦ by
      rw [mem_volterraSimplex_iff] at hq
      have hs_pos : 0 < |q.2 - 1| := abs_pos.mpr (sub_ne_zero.mpr hs1)
      have hs_le1 : |q.2 - 1| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hq.1, hq.2.1, hq.2.2, hT2]
      have ht_gt1 : 1 ≤ |q.1 + 1| := by
        rw [abs_of_pos (by linarith [hq.1, hq.2.1])]
        linarith [hq.1, hq.2.1]
      have hs_ge1 : 1 ≤ |q.2 - 1| ^ (δ - 1) := by
        have h1 : |q.2 - 1| ^ (1 - δ) ≤ 1 :=
          Real.rpow_le_one hs_pos.le hs_le1 (sub_nonneg.mpr hδ.2)
        rw [show δ - 1 = -(1 - δ) by ring, Real.rpow_neg hs_pos.le]
        exact one_le_inv₀ (Real.rpow_pos_of_pos hs_pos _) |>.mpr h1
      have ht_pow2 : 1 ≤ |q.1 + 1| ^ (2 - 2 * γ) :=
        Real.one_le_rpow ht_gt1 (by linarith)
      rw [one_mul]
      exact one_le_mul_of_one_le_of_one_le hs_ge1 ht_pow2
  simpa only [one_mul] using hgen

/-- Repaired verification of `IsDelayedVolterraGenerator` for Example 4.1 (`main.tex:451-496`)
across arbitrary horizons $T > 0$ and $\gamma \in \mathbb{R}$, multiplying the printed weight
`exampleLipschitzWeight ν` by $C = (\max(1, T))^{1 - \delta} \max(1, (T + 1)^{2\gamma - 2})$
to repair the missing scaling factor in `(4.4)`. -/
theorem example_isDelayedVolterraGenerator_general {U : Type*} [MetricSpace U]
    {ν β δ γ p T : ℝ} (u₀ : U)
    (hν : ν ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hT0 : 0 < T) (hνβ : 1 < ν + β) (hνδ : 1 < ν + δ)
    (hp_low : 1 / ν < p) (hp_high : (2 - ν - β - δ) * p < 1) :
    let C : ℝ := (max 1 T) ^ (1 - δ) * max 1 ((T + 1) ^ (2 * γ - 2))
    IsDelayedVolterraGenerator β p T u₀ (exampleDriftWeight ν δ)
      (fun s ↦ C * exampleLipschitzWeight ν s) (exampleVolterraKernel ν δ γ) := by
  intro C
  have h1_le_m : 1 ≤ max 1 T := le_max_left _ _
  have h1_le_pow : 1 ≤ (max 1 T) ^ (1 - δ) := Real.one_le_rpow h1_le_m (sub_nonneg.mpr hδ.2)
  have h1_le_g : 1 ≤ max 1 ((T + 1) ^ (2 * γ - 2)) := le_max_left _ _
  have hC1 : 1 ≤ C := by dsimp [C]; nlinarith
  refine example_isDelayedVolterraGenerator_scaled u₀ hν hβ hδ hT0 hνβ hνδ hp_low hp_high
    hC1 fun q hq hs1 ↦ ?_
  rw [mem_volterraSimplex_iff] at hq
  have hs_pos : 0 < |q.2 - 1| := abs_pos.mpr (sub_ne_zero.mpr hs1)
  have hs_le : |q.2 - 1| ≤ max 1 T := by
    rw [abs_le]
    have hm : T ≤ max 1 T := le_max_right _ _
    constructor <;> linarith [hq.1, hq.2.1, hq.2.2, h1_le_m, hm]
  have hs_pow_le : |q.2 - 1| ^ (1 - δ) ≤ (max 1 T) ^ (1 - δ) :=
    Real.rpow_le_rpow hs_pos.le hs_le (sub_nonneg.mpr hδ.2)
  have ht_ge1 : 1 ≤ |q.1 + 1| := by
    rw [abs_of_pos (by linarith [hq.1, hq.2.1])]
    linarith [hq.1, hq.2.1]
  have ht_le : |q.1 + 1| ≤ T + 1 := by
    rw [abs_of_pos (by linarith [hq.1, hq.2.1])]
    linarith [hq.2.2]
  have ht_pow_le : |q.1 + 1| ^ (2 * γ - 2) ≤ max 1 ((T + 1) ^ (2 * γ - 2)) := by
    rcases le_or_gt (2 * γ - 2) 0 with hneg | hpos
    · exact (Real.rpow_le_one_of_one_le_of_nonpos ht_ge1 hneg).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by positivity) ht_le hpos.le).trans (le_max_right _ _)
  have hprod_le : |q.2 - 1| ^ (1 - δ) * |q.1 + 1| ^ (2 * γ - 2) ≤ C :=
    mul_le_mul hs_pow_le ht_pow_le (Real.rpow_nonneg (abs_nonneg _) _) (by positivity)
  have hs_inv : |q.2 - 1| ^ (δ - 1) = (|q.2 - 1| ^ (1 - δ))⁻¹ := by
    rw [show δ - 1 = -(1 - δ) by ring, Real.rpow_neg hs_pos.le]
  have ht_inv : |q.1 + 1| ^ (2 - 2 * γ) = (|q.1 + 1| ^ (2 * γ - 2))⁻¹ := by
    rw [show 2 - 2 * γ = -(2 * γ - 2) by ring, Real.rpow_neg (by positivity)]
  rw [hs_inv, ht_inv, ← mul_inv]
  have hden_pos : 0 < |q.2 - 1| ^ (1 - δ) * |q.1 + 1| ^ (2 * γ - 2) := by positivity
  exact (le_mul_inv_iff₀ hden_pos).mpr (by simpa [one_mul] using hprod_le)

/-- Membership of the forcing function $\zeta(t) = |t - 1|^{-(1 - \sigma)}$ in
$L^p([-h, T]; \mathbb{R})$ when $\sigma \in (0, 1]$ and $(1 - \sigma) p < 1$
(`main.tex:465`). -/
theorem example_forcing_memLp {h T σ p : ℝ} (hh : 0 ≤ h) (hT : 0 < T)
    (hσ : σ ∈ Set.Ioc 0 1) (hp1 : 1 ≤ p) (hpσ : (1 - σ) * p < 1) :
    MemLp (exampleForcing σ) (ENNReal.ofReal p) (volume.restrict (Set.Icc (-h) T)) := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp1
  have h0T : MemLp (exampleForcing σ) (ENNReal.ofReal p) (volume.restrict (Set.Ioo 0 T)) := by
    change MemLp (fun s : ℝ ↦ 1 / |s - 1| ^ (1 - σ)) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo 0 T))
    exact memLp_one_div_abs_sub_one_rpow hT hp0 hpσ
  have hneg_h0 : MemLp (exampleForcing σ) (ENNReal.ofReal p)
      (volume.restrict (Set.Ioo (-h) 0)) := by
    have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (-h) 0)) :=
      ⟨by simp [Real.volume_Ioo]⟩
    have hmeas : AEStronglyMeasurable (exampleForcing σ) (volume.restrict (Set.Ioo (-h) 0)) :=
      (measurable_const.div
        ((measurable_id.sub measurable_const).norm.pow_const _)).aestronglyMeasurable
    refine MemLp.of_bound hmeas 1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [exampleForcing_def, Real.norm_eq_abs]
    have ht1 : 1 < |t - 1| := by
      rw [abs_of_neg (by linarith [ht.2])]; linarith [ht.2]
    have hpow : 1 ≤ |t - 1| ^ (1 - σ) := Real.one_le_rpow ht1.le (sub_nonneg.mpr hσ.2)
    rw [abs_of_pos (one_div_pos.mpr (zero_lt_one.trans_le hpow))]
    exact div_le_one_of_le₀ hpow (zero_le_one.trans hpow)
  have hunion_ae : (Set.Ioo (-h) 0 ∪ Set.Ioo 0 T : Set ℝ) =ᵐ[volume] Set.Icc (-h) T := by
    rcases hh.eq_or_lt with rfl | hh0
    · simp only [neg_zero, Set.Ioo_self, Set.empty_union]
      exact Ioo_ae_eq_Icc
    · have h1 : (Set.Ioo (-h) 0 ∪ Set.Ioo 0 T : Set ℝ) =ᵐ[volume] Set.Ioo (-h) T := by
        rw [← Set.Ioo_union_Ico_eq_Ioo (by linarith : -h < 0) hT.le]
        refine Filter.EventuallyEqSet.union ?_ Ioo_ae_eq_Ico
        rfl
      exact h1.trans Ioo_ae_eq_Icc
  let f₁ : ℝ → ℝ := (Set.Ioo (-h) 0).indicator (exampleForcing σ)
  let f₂ : ℝ → ℝ := (Set.Ioo 0 T).indicator (exampleForcing σ)
  have hf₁ : MemLp f₁ (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr hneg_h0
  have hf₂ : MemLp f₂ (ENNReal.ofReal p) volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).mpr h0T
  have hae_sum : f₁ + f₂ =ᵐ[volume.restrict (Set.Icc (-h) T)] exampleForcing σ := by
    rw [← Measure.restrict_congr_set hunion_ae, Filter.EventuallyEq,
      ae_restrict_iff' (measurableSet_Ioo.union measurableSet_Ioo)]
    filter_upwards with t ht
    rcases ht with ht1 | ht2
    · have hnot : t ∉ Set.Ioo 0 T := fun hm ↦ ht1.2.not_gt hm.1
      simp [f₁, f₂, ht1, hnot]
    · have hnot : t ∉ Set.Ioo (-h) 0 := fun hm ↦ ht2.1.not_gt hm.2
      simp [f₁, f₂, ht2, hnot]
  exact ((hf₁.add hf₂).mono_measure Measure.restrict_le_self).ae_eq hae_sum

/-- **Example 4.1 (Eq. `(4.14)`, `main.tex:489-496`), Existence and Uniqueness.**
For $\nu, \beta \in (0, 1)$, $\sigma, \delta \in (0, 1]$, $\gamma \in \mathbb{R}$, $h \ge 0$,
$T > 0$, $\nu + \beta > 1$, $\nu + \delta > 1$, and $p > 1 / \nu$ with $(1 - \sigma) p < 1$ and
$(2 - \nu - \beta - \delta) p < 1$, Eq. `(4.14)` admits a unique strong
$L^p([-h, T]; \mathbb{R})$ solution up to almost-everywhere equality (proved via
`example_isDelayedVolterraGenerator_general` since `(H)` fails for `exampleVolterraKernel`). -/
theorem example_exists_unique_solution {U : Type*} [MetricSpace U] [MeasurableSpace U]
    [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]
    {ν β σ δ γ h p T : ℝ} (u₀ : U)
    (hν : ν ∈ Set.Ioo 0 1) (hβ : β ∈ Set.Ioo 0 1) (hσ : σ ∈ Set.Ioc 0 1) (hδ : δ ∈ Set.Ioc 0 1)
    (hh : 0 ≤ h) (hT0 : 0 < T) (hνβ : 1 < ν + β) (hνδ : 1 < ν + δ)
    (hp_low : 1 / ν < p) (hp_σ : (1 - σ) * p < 1) (hp_high : (2 - ν - β - δ) * p < 1) :
    (∃ ξ : ℝ → ℝ, IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
      (exampleForcing σ) (fun _ ↦ u₀) ξ) ∧
    ∀ ⦃ξ₁ ξ₂ : ℝ → ℝ⦄,
      IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
        (exampleForcing σ) (fun _ ↦ u₀) ξ₁ →
      IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
        (exampleForcing σ) (fun _ ↦ u₀) ξ₂ →
      ξ₁ =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ₂ := by
  have hp1 : 1 ≤ p := ((one_lt_one_div hν.1 hν.2).trans hp_low).le
  exact exists_unique_delayedVolterraSolution_of_generator hβ hp1 hh hT0
    (example_isDelayedVolterraGenerator_general u₀ hν hβ hδ hT0 hνβ hνδ hp_low hp_high)
    (example_forcing_memLp hh hT0 hσ hp1 hp_σ)
    (memControlLp_const u₀ p T)

end ExampleWellPosedness

section DiscontinuityAtOne

private lemma exampleVolterraKernel_ge_drift {U : Type*} {ν δ γ t s x y : ℝ} {u : U}
    (hs0 : 0 ≤ s) (hst : s < t) (hs1 : s ≠ 1) :
    1 / |s - 1| ^ (2 - ν - δ) ≤ exampleVolterraKernel ν δ γ t s x y u := by
  rw [exampleVolterraKernel_def]
  have hs_pos : 0 < |s - 1| := abs_pos.mpr (sub_ne_zero.mpr hs1)
  have ht_pos : 0 < |t + 1| := abs_pos.mpr (by linarith)
  have hA_le : (|s - 1| ^ (δ - 1) * |t + 1| ^ (1 - γ)) ^ 2 ≤
      |s - 1| ^ (2 * δ - 2) * |t + 1| ^ (2 - 2 * γ) + |x| + |y| := by
    have hsq : (|s - 1| ^ (δ - 1) * |t + 1| ^ (1 - γ)) ^ 2 =
        |s - 1| ^ (2 * δ - 2) * |t + 1| ^ (2 - 2 * γ) := by
      rw [mul_pow, ← Real.rpow_natCast (|s - 1| ^ (δ - 1)),
        ← Real.rpow_natCast (|t + 1| ^ (1 - γ)),
        ← Real.rpow_mul hs_pos.le, ← Real.rpow_mul ht_pos.le]
      push_cast; ring_nf
    rw [hsq]
    linarith [abs_nonneg x, abs_nonneg y]
  have hsqrt_ge : |s - 1| ^ (δ - 1) * |t + 1| ^ (1 - γ) ≤
      Real.sqrt (|s - 1| ^ (2 * δ - 2) * |t + 1| ^ (2 - 2 * γ) + |x| + |y|) := by
    have hnonneg : 0 ≤ |s - 1| ^ (δ - 1) * |t + 1| ^ (1 - γ) :=
      mul_nonneg (Real.rpow_nonneg hs_pos.le _) (Real.rpow_nonneg ht_pos.le _)
    simpa only [Real.sqrt_sq hnonneg] using Real.sqrt_le_sqrt hA_le
  have hden_pos : 0 < |s - 1| ^ (1 - ν) * |t + 1| ^ (1 - γ) :=
    mul_pos (Real.rpow_pos_of_pos hs_pos _) (Real.rpow_pos_of_pos ht_pos _)
  have hcancel : |s - 1| ^ (δ - 1) * |t + 1| ^ (1 - γ) /
      (|s - 1| ^ (1 - ν) * |t + 1| ^ (1 - γ)) = 1 / |s - 1| ^ (2 - ν - δ) := by
    rw [mul_div_mul_right _ _ (Real.rpow_pos_of_pos ht_pos _).ne',
      ← Real.rpow_sub hs_pos, one_div, ← Real.rpow_neg hs_pos.le]
    congr 1; ring
  rw [← hcancel]
  exact div_le_div_of_nonneg_right hsqrt_ge hden_pos.le

private lemma setIntegral_singular_lower_ge {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) ≤
      ∫ s in Set.Ioo 0 t, (1 - s) ^ (-(5 / 6 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)) := by
  have hvol : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hint_right : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (-(4 / 3 : ℝ))) (Set.Ioo 0 t) volume := by
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-(4 / 3 : ℝ))) (Set.Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
        simp only [Set.mem_Icc] at hs
        change (1 - s) ≠ 0 ∨ _
        exact Or.inl (sub_ne_zero.mpr (by linarith [hs.2, ht1]))
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_left : IntegrableOn
      (fun s : ℝ ↦ (1 - s) ^ (-(5 / 6 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)))
      (Set.Ioo 0 t) volume := by
    have hts_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 t) volume := by
      rw [IntegrableOn, hvol]
      have hint_iv :
          IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume (t - t) (t - 0) :=
        (intervalIntegral.intervalIntegrable_rpow'
          (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
      rw [sub_self, sub_zero] at hint_iv
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht0.le).mp hint_iv
    have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-(5 / 6 : ℝ))) (Set.Icc 0 t) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
        simp only [Set.mem_Icc] at hs
        change (1 - s) ≠ 0 ∨ _
        exact Or.inl (sub_ne_zero.mpr (by linarith [hs.2, ht1]))
    have hprod := (hts_int.congr_set_ae Ioo_ae_eq_Icc.symm).continuousOn_mul hcont isCompact_Icc
    exact hprod.mono_set Set.Ioo_subset_Icc_self
  have hmono : (∫ s in Set.Ioo 0 t, (1 - s) ^ (-(4 / 3 : ℝ))) ≤
      ∫ s in Set.Ioo 0 t, (1 - s) ^ (-(5 / 6 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)) := by
    refine setIntegral_mono_on hint_right hint_left measurableSet_Ioo fun s hs ↦ ?_
    have h1s : 0 < 1 - s := by linarith [hs.2]
    have hts : 0 < t - s := sub_pos.mpr hs.2
    have hts_le : t - s ≤ 1 - s := by linarith
    have hpow_le : (1 - s) ^ (-(1 / 2 : ℝ)) ≤ (t - s) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hts hts_le (by norm_num)
    have hadd : (1 - s) ^ (-(4 / 3 : ℝ)) =
        (1 - s) ^ (-(5 / 6 : ℝ)) * (1 - s) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add h1s]; congr 1; norm_num
    rw [hadd]
    exact mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg h1s.le _)
  have heval : (∫ s in Set.Ioo 0 t, (1 - s) ^ (-(4 / 3 : ℝ))) =
      ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) := by
    have h0_notMem : (0 : ℝ) ∉ Set.uIcc (1 - t) 1 := by
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc]
      exact fun h ↦ by linarith [h.1, ht1]
    rw [hvol, ← intervalIntegral.integral_of_le ht0.le,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-(4 / 3 : ℝ))) (1 : ℝ),
      sub_zero,
      integral_rpow (Or.inr ⟨by norm_num, h0_notMem⟩)]
    have hexp : -(4 / 3 : ℝ) + 1 = -(1 / 3 : ℝ) := by norm_num
    rw [hexp, Real.one_rpow]
    ring
  rwa [heval] at hmono

/-- **Example 4.1 (Eq. `(4.14)`, `main.tex:498-511`), Blow-up and Discontinuity at $t = 1$.**
With $\nu = 2/3$, $\beta = 1/2$, $\delta = 1/2$, $\sigma = 1$, arbitrary $\gamma \in \mathbb{R}$,
$h \ge 0$, $T > 1$, and $p \in (3/2, 3)$:
1. Eq. `(4.14)` admits a unique strong $L^p([-h, T]; \mathbb{R})$ solution $\xi$;
2. For almost every $t \in (0, 1)$, $\xi(t) \ge 1 + ((1 - t)^{-1/3} - 1) / (1/3)$;
3. Even though $\zeta(t) = 1$ is continuous on $\mathbb{R}$, no function
   $\tilde{\xi} : \mathbb{R} \to \mathbb{R}$ equal to $\xi$ almost everywhere on $[-h, T]$ is
   continuous at $t = 1$. -/
theorem example_solution_blowup_and_discontinuous_at_one {U : Type*} [MetricSpace U]
    [MeasurableSpace U] [OpensMeasurableSpace U] [TopologicalSpace.SeparableSpace U]
    {γ h p T : ℝ} (u₀ : U) (hh : 0 ≤ h) (hT1 : 1 < T)
    (hp_low : 3 / 2 < p) (hp_high : p < 3) :
    let ν : ℝ := 2 / 3
    let β : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let σ : ℝ := 1
    (∃ ξ : ℝ → ℝ, IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
      (exampleForcing σ) (fun _ ↦ u₀) ξ) ∧
    ∀ ⦃ξ : ℝ → ℝ⦄,
      IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
        (exampleForcing σ) (fun _ ↦ u₀) ξ →
      (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        1 + ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) ≤ ξ t) ∧
      ∀ (ξ_rep : ℝ → ℝ),
        ξ_rep =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ →
        ¬ ContinuousAt ξ_rep 1 := by
  intro ν β δ σ
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hβ : β ∈ Set.Ioo 0 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hσ : σ ∈ Set.Ioc 0 1 := ⟨by norm_num [σ], by norm_num [σ]⟩
  have hδ : δ ∈ Set.Ioc 0 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  have hT0 : 0 < T := zero_lt_one.trans hT1
  have hνβ : 1 < ν + β := by norm_num [ν, β]
  have hνδ : 1 < ν + δ := by norm_num [ν, δ]
  have hp_l : 1 / ν < p := by norm_num [ν]; linarith
  have hp_s : (1 - σ) * p < 1 := by norm_num [σ]
  have hp_h : (2 - ν - β - δ) * p < 1 := by norm_num [ν, β, δ]; linarith
  obtain ⟨hex, -⟩ := example_exists_unique_solution (γ := γ) u₀ hν hβ hσ hδ hh hT0 hνβ hνδ
    hp_l hp_s hp_h
  refine ⟨hex, fun {ξ} hξ ↦ ?_⟩
  have hp1 : 1 ≤ p := by linarith
  have hG := example_isDelayedVolterraGenerator_general (γ := γ) u₀ hν hβ hδ hT0 hνβ hνδ
    hp_l hp_h
  obtain ⟨q, hq1, r, hr1, C_L, hCL0, hr2, hpqr, hL₀_q, hL_mul⟩ :=
    hG.kernelLp.exists_volterra_exponents hβ hp1
  obtain ⟨hae_int, -, -⟩ := delayedVolterraIntegral_memLp_and_bound hβ hr1 hr2 hp1 hq1 hpqr hh
    hT0 le_rfl hCL0 hG hL₀_q hL_mul (memControlLp_const u₀ p T) hξ.memLp
  have hsub_01 : Set.Ioo (0 : ℝ) 1 ⊆ Set.Icc 0 T := fun t ht ↦ ⟨ht.1.le, ht.2.le.trans hT1.le⟩
  have hsub_01_T : Set.Ioo (0 : ℝ) 1 ⊆ Set.Ioo 0 T := Set.Ioo_subset_Ioo_right hT1.le
  have hblowup : ∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
      1 + ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) ≤ ξ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_mono (Measure.restrict_mono hsub_01 le_rfl) hξ.ae_eq_nonneg,
      ae_mono (Measure.restrict_mono hsub_01_T le_rfl) hae_int] with t ht hξt hint_t
    rw [hξt, exampleForcing_one, delayedVolterraIntegral_def]
    refine add_le_add_right ((setIntegral_singular_lower_ge ht.1 ht.2).trans ?_) 1
    have hint_lower : IntegrableOn
        (fun s : ℝ ↦ (1 - s) ^ (-(5 / 6 : ℝ)) * (t - s) ^ (-(1 / 2 : ℝ)))
        (Set.Ioo 0 t) volume := by
      have hvol : volume.restrict (Set.Ioo 0 t) = volume.restrict (Set.Ioc 0 t) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc
      have hts_int : IntegrableOn (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) (Set.Ioo 0 t) volume := by
        rw [IntegrableOn, hvol]
        have hint_iv :
            IntervalIntegrable (fun s : ℝ ↦ (t - s) ^ (-(1 / 2 : ℝ))) volume (t - t) (t - 0) :=
          (intervalIntegral.intervalIntegrable_rpow'
            (by norm_num : (-1 : ℝ) < -(1 / 2))).comp_sub_left t
        rw [sub_self, sub_zero] at hint_iv
        exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).mp hint_iv
      have hcont : ContinuousOn (fun s : ℝ ↦ (1 - s) ^ (-(5 / 6 : ℝ))) (Set.Icc 0 t) :=
        (continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ by
          simp only [Set.mem_Icc] at hs
          change (1 - s) ≠ 0 ∨ _
          exact Or.inl (sub_ne_zero.mpr (by linarith [hs.2, ht.2]))
      have hprod := (hts_int.congr_set_ae Ioo_ae_eq_Icc.symm).continuousOn_mul hcont isCompact_Icc
      exact hprod.mono_set Set.Ioo_subset_Icc_self
    refine setIntegral_mono_on hint_lower hint_t measurableSet_Ioo fun s hs ↦ ?_
    have hs1 : s ≠ 1 := (hs.2.trans ht.2).ne
    have hker := exampleVolterraKernel_ge_drift (ν := ν) (δ := δ) (γ := γ) (u := u₀)
      (x := ξ s) (y := ξ (s - h)) hs.1.le hs.2 hs1
    have hker' : (1 - s) ^ (-(5 / 6 : ℝ)) ≤
        exampleVolterraKernel ν δ γ t s (ξ s) (ξ (s - h)) u₀ := by
      have habs : |s - 1| = 1 - s :=
        (abs_of_neg (sub_neg.mpr (hs.2.trans ht.2))).trans (neg_sub s 1)
      have hexp_eq : (2 : ℝ) - ν - δ = 5 / 6 := by norm_num [ν, δ]
      rw [habs, hexp_eq, one_div, ← Real.rpow_neg (by linarith [hs.2, ht.2])] at hker
      exact hker
    have hpow_eq : (t - s) ^ (-(1 - β)) = (t - s) ^ (-(1 / 2 : ℝ)) := by norm_num [β]
    rw [smul_eq_mul, hpow_eq]
    exact (mul_le_mul_of_nonneg_right hker'
      (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)).trans_eq (mul_comm _ _)
  refine ⟨hblowup, fun ξ_rep hrep hcont ↦ ?_⟩
  obtain ⟨d, hd_pos, hd⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let B : ℝ := max 1 (ξ_rep 1 + 2)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := 1 / (1 + B / 3) ^ (3 : ℝ)
  have hc_pos : 0 < c := by positivity
  have hc_lt1 : c < 1 := by
    dsimp [c]
    rw [div_lt_one (by positivity)]
    have h1 : 1 < 1 + B / 3 := by linarith
    exact Real.one_lt_rpow h1 (by norm_num)
  let η : ℝ := min (min (1 / 2) (d / 2)) (c / 2)
  have hη_pos : 0 < η := by
    dsimp [η]
    exact lt_min (lt_min (by norm_num) (by linarith)) (by linarith)
  have hη_lt1 : η < 1 := (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hsub_η : Set.Ioo (1 - η) 1 ⊆ Set.Icc (-h) T := fun t ht ↦
    ⟨by linarith [ht.1, hη_lt1, hh], ht.2.le.trans hT1.le⟩
  have hsub_η_01 : Set.Ioo (1 - η) 1 ⊆ Set.Ioo (0 : ℝ) 1 := fun t ht ↦
    ⟨by linarith [ht.1, hη_lt1], ht.2⟩
  have hae_both : ∀ᵐ t ∂volume.restrict (Set.Ioo (1 - η) 1),
      ξ_rep t = ξ t ∧ 1 + ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) ≤ ξ t :=
    Filter.Eventually.and
      (ae_mono (Measure.restrict_mono hsub_η le_rfl) hrep)
      (ae_mono (Measure.restrict_mono hsub_η_01 le_rfl) hblowup)
  have : (ae (volume.restrict (Set.Ioo (1 - η) 1))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Ioo, sub_sub_cancel,
      ENNReal.ofReal_eq_zero]
    linarith
  obtain ⟨t, ht_mem, ht_rep, ht_low⟩ :=
    ((ae_restrict_mem measurableSet_Ioo).and hae_both).exists
  have hdist : dist t 1 < d := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_mem.2)]
    have hη_le_d : η ≤ d / 2 :=
      (min_le_left _ _).trans (min_le_right _ _)
    linarith [ht_mem.1]
  have hclose : |ξ_rep t - ξ_rep 1| < 1 := by
    simpa only [Real.dist_eq] using hd hdist
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht_mem.2
  have h1t_lt_c : 1 - t < c := by
    have hη_le_c : η ≤ c / 2 := min_le_right _ _
    linarith [ht_mem.1]
  have hpow_gt : 1 + B / 3 < (1 - t) ^ (-(1 / 3 : ℝ)) := by
    have h1 : (1 - t) ^ (1 / 3 : ℝ) < c ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow h1t_pos.le h1t_lt_c (by norm_num)
    have hc_rpow : c ^ (1 / 3 : ℝ) = 1 / (1 + B / 3) := by
      dsimp [c]
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hc_rpow] at h1
    have hinv : 1 + B / 3 < ((1 - t) ^ (1 / 3 : ℝ))⁻¹ := by
      have hlt := one_div_lt_one_div_of_lt (Real.rpow_pos_of_pos h1t_pos _) h1
      rwa [one_div_one_div, one_div] at hlt
    rwa [← Real.rpow_neg h1t_pos.le] at hinv
  have hval_gt : ξ_rep 1 + 2 < ξ t := by
    have hB_ge : ξ_rep 1 + 2 ≤ B := le_max_right _ _
    linarith
  linarith [(abs_lt.mp hclose).2]

/-- Unconditional non-degenerate joint-hypothesis witness for Example 4.1 (Eq. `(4.14)`) at
$\nu = 2/3, \beta = 1/2, \delta = 1/2, \sigma = 1, \gamma = 2, h = 1, p = 2, T = 2$. -/
theorem example_solution_witness :
    let ν : ℝ := 2 / 3
    let β : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let σ : ℝ := 1
    let γ : ℝ := 2
    let h : ℝ := 1
    let p : ℝ := 2
    let T : ℝ := 2
    (∃ ξ : ℝ → ℝ, IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
      (exampleForcing σ) (fun _ : ℝ ↦ (0 : ℝ)) ξ) ∧
    ∀ ⦃ξ : ℝ → ℝ⦄,
      IsDelayedVolterraSolution β p h T (exampleVolterraKernel ν δ γ)
        (exampleForcing σ) (fun _ : ℝ ↦ (0 : ℝ)) ξ →
      (∀ᵐ t ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        1 + ((1 - t) ^ (-(1 / 3 : ℝ)) - 1) / (1 / 3 : ℝ) ≤ ξ t) ∧
      ∀ (ξ_rep : ℝ → ℝ),
        ξ_rep =ᵐ[volume.restrict (Set.Icc (-h) T)] ξ →
        ¬ ContinuousAt ξ_rep 1 :=
  example_solution_blowup_and_discontinuous_at_one (0 : ℝ) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

end DiscontinuityAtOne

/-! ### Section 4: Counterexamples for Unscaled `(4.4)` and Assumption `(H)` in Example 4.1 -/

section ExampleDiscrepancies

/-- **Counterexample for Example 4.1 (`main.tex:459,461`) when $\gamma > 1$.**
With $\nu = 2/3$, $\beta = 1/2$, $\delta = 1/2$, $\gamma = 2 > 1$, $T = 1$, and $p = 2$, all
parameter and `IsDelayedVolterraKernelLp` conditions hold, yet the unscaled weight
$L(s) = |s - 1|^{-(1 - \nu)}$ fails `(4.4)` at $(t, s) = (1, 0) \in \Delta_1$, $(x, x') = (3/4, 0)$,
$y = y' = 0$, $u = u' = u_0$ ($1 > 3/4$), refuting `IsDelayedVolterraGenerator`. -/
theorem not_example_isDelayedVolterraGenerator_gamma_gt_one {U : Type*} [MetricSpace U] (u₀ : U) :
    let ν : ℝ := 2 / 3
    let β : ℝ := 1 / 2
    let δ : ℝ := 1 / 2
    let γ : ℝ := 2
    let T : ℝ := 1
    let p : ℝ := 2
    ν ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioc 0 1 ∧
      1 < γ ∧ 0 < T ∧ 1 < ν + β ∧ 1 < ν + δ ∧
      1 / ν < p ∧ (2 - ν - β - δ) * p < 1 ∧
      IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ) (exampleLipschitzWeight ν) ∧
      ¬ IsDelayedVolterraGenerator β p T u₀ (exampleDriftWeight ν δ) (exampleLipschitzWeight ν)
        (exampleVolterraKernel ν δ γ) := by
  intro ν β δ γ T p
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hβ : β ∈ Set.Ioo 0 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hδ : δ ∈ Set.Ioc 0 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  have hγ : 1 < γ := by norm_num [γ]
  have hT : 0 < T := by norm_num [T]
  have hνβ : 1 < ν + β := by norm_num [ν, β]
  have hνδ : 1 < ν + δ := by norm_num [ν, δ]
  have hp_low : 1 / ν < p := by norm_num [ν, p]
  have hp_high : (2 - ν - β - δ) * p < 1 := by norm_num [ν, β, δ, p]
  have hK : IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ)
      (exampleLipschitzWeight ν) :=
    example_isDelayedVolterraKernelLp hν hβ hT hνβ hνδ hp_low hp_high
  refine ⟨hν, hβ, hδ, hγ, hT, hνβ, hνδ, hp_low, hp_high, hK, fun hG ↦ ?_⟩
  have hq : ((1 : ℝ), (0 : ℝ)) ∈ volterraSimplex T := by
    rw [mem_volterraSimplex_iff]
    norm_num [T]
  have hlip := hG.norm_sub_le hq (3 / 4) 0 0 0 u₀ u₀
  rw [exampleVolterraKernel_def, exampleVolterraKernel_def, exampleLipschitzWeight_def] at hlip
  have h01 : |(0 : ℝ) - 1| = 1 := by norm_num
  have h11 : |(1 : ℝ) + 1| = 2 := by norm_num
  have he1 : 2 * δ - 2 = -1 := by norm_num [δ]
  have he2 : 2 - 2 * γ = -2 := by norm_num [γ]
  have he3 : 1 - ν = 1 / 3 := by norm_num [ν]
  have he4 : 1 - γ = -1 := by norm_num [γ]
  have hp2 : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hp1 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
    rw [show (-1 : ℝ) = -((1 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
      Real.rpow_natCast]
    norm_num
  rw [h01, h11, he1, he2, he3, he4, Real.one_rpow, Real.one_rpow, hp2, hp1] at hlip
  have hs1 : Real.sqrt (1 * (1 / 4 : ℝ) + |3 / 4| + |0|) = 1 := by
    norm_num
  have hs2 : Real.sqrt (1 * (1 / 4 : ℝ) + |0| + |0|) = 1 / 2 := by
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [hs1, hs2] at hlip
  simp only [Real.norm_eq_abs, dist_self] at hlip
  norm_num at hlip

/-- **Counterexample for Example 4.1 (`main.tex:453,461`) when $\gamma < 1$ and $T > 2$.**
With $\nu = 4/5$, $\beta = 1/2$, $\delta = 1/4$, $\gamma = 7/8 < 1$, $T = 18 > 2$, and $p = 2$,
all parameter and `IsDelayedVolterraKernelLp` conditions hold, yet the unscaled weight
$L(s) = |s - 1|^{-(1 - \nu)}$ fails `(4.4)` at $(t, s) = (18, 17) \in \Delta_{18}$,
$(x, x') = (3 \cdot 16^{-3/2} \cdot 19^{1/4}, 0)$, $y = y' = 0$, $u = u' = u_0$, refuting
`IsDelayedVolterraGenerator`. -/
theorem not_example_isDelayedVolterraGenerator_gamma_lt_one {U : Type*} [MetricSpace U] (u₀ : U) :
    let ν : ℝ := 4 / 5
    let β : ℝ := 1 / 2
    let δ : ℝ := 1 / 4
    let γ : ℝ := 7 / 8
    let T : ℝ := 18
    let p : ℝ := 2
    ν ∈ Set.Ioo 0 1 ∧ β ∈ Set.Ioo 0 1 ∧ δ ∈ Set.Ioc 0 1 ∧
      γ < 1 ∧ 2 < T ∧ 1 < ν + β ∧ 1 < ν + δ ∧
      1 / ν < p ∧ (2 - ν - β - δ) * p < 1 ∧
      IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ) (exampleLipschitzWeight ν) ∧
      ¬ IsDelayedVolterraGenerator β p T u₀ (exampleDriftWeight ν δ) (exampleLipschitzWeight ν)
        (exampleVolterraKernel ν δ γ) := by
  intro ν β δ γ T p
  have hν : ν ∈ Set.Ioo 0 1 := ⟨by norm_num [ν], by norm_num [ν]⟩
  have hβ : β ∈ Set.Ioo 0 1 := ⟨by norm_num [β], by norm_num [β]⟩
  have hδ : δ ∈ Set.Ioc 0 1 := ⟨by norm_num [δ], by norm_num [δ]⟩
  have hγ : γ < 1 := by norm_num [γ]
  have hT2 : 2 < T := by norm_num [T]
  have hT0 : 0 < T := by norm_num [T]
  have hνβ : 1 < ν + β := by norm_num [ν, β]
  have hνδ : 1 < ν + δ := by norm_num [ν, δ]
  have hp_low : 1 / ν < p := by norm_num [ν, p]
  have hp_high : (2 - ν - β - δ) * p < 1 := by norm_num [ν, β, δ, p]
  have hK : IsDelayedVolterraKernelLp β p T (exampleDriftWeight ν δ)
      (exampleLipschitzWeight ν) :=
    example_isDelayedVolterraKernelLp hν hβ hT0 hνβ hνδ hp_low hp_high
  refine ⟨hν, hβ, hδ, hγ, hT2, hνβ, hνδ, hp_low, hp_high, hK, fun hG ↦ ?_⟩
  have hq : ((18 : ℝ), (17 : ℝ)) ∈ volterraSimplex T := by
    rw [mem_volterraSimplex_iff]
    norm_num [T]
  let A : ℝ := (1 / 64 : ℝ) * (19 : ℝ) ^ (1 / 4 : ℝ)
  have hA_pos : 0 < A := by positivity
  let x : ℝ := 3 * A
  have hx_pos : 0 < x := by positivity
  have hlip := hG.norm_sub_le hq x 0 0 0 u₀ u₀
  rw [exampleVolterraKernel_def, exampleVolterraKernel_def, exampleLipschitzWeight_def] at hlip
  have h17 : |(17 : ℝ) - 1| = 16 := by norm_num
  have h18 : |(18 : ℝ) + 1| = 19 := by norm_num
  have he1 : 2 * δ - 2 = -(3 / 2 : ℝ) := by norm_num [δ]
  have he2 : 2 - 2 * γ = 1 / 4 := by norm_num [γ]
  have he4 : 1 - γ = 1 / 8 := by norm_num [γ]
  have h16_pow : (16 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 64 := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
      ← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)]
    rw [show ((4 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -((6 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  rw [h17, h18, he1, he2, he4, h16_pow] at hlip
  have hsqrtA : Real.sqrt A = (1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ) := by
    have hsq : ((1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ)) ^ 2 = A := by
      dsimp [A]
      rw [mul_pow, ← Real.rpow_natCast ((19 : ℝ) ^ (1 / 8 : ℝ)) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hterm1 : (1 / 64 : ℝ) * (19 : ℝ) ^ (1 / 4 : ℝ) + |x| + |0| = 4 * A := by
    dsimp [x, A]
    rw [abs_of_pos hx_pos, abs_zero]
    ring
  have hterm2 : (1 / 64 : ℝ) * (19 : ℝ) ^ (1 / 4 : ℝ) + |0| + |0| = A := by
    dsimp [A]; simp
  have hsqrt4A : Real.sqrt (4 * A) = 2 * Real.sqrt A := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hterm1, hterm2, hsqrt4A, hsqrtA] at hlip
  let k : ℝ := (16 : ℝ) ^ (1 - ν)
  have hk_pos : 0 < k := Real.rpow_pos_of_pos (by norm_num) _
  have h19_ne : (19 : ℝ) ^ (1 / 8 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
  have hnum1 : 2 * ((1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ)) /
      (k * (19 : ℝ) ^ (1 / 8 : ℝ)) = (1 / 4 : ℝ) / k := by
    calc 2 * ((1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ)) / (k * (19 : ℝ) ^ (1 / 8 : ℝ))
        = ((1 / 4 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ)) / (k * (19 : ℝ) ^ (1 / 8 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) / k := mul_div_mul_right _ _ h19_ne
  have hnum2 : (1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ) /
      (k * (19 : ℝ) ^ (1 / 8 : ℝ)) = (1 / 8 : ℝ) / k :=
    mul_div_mul_right _ _ h19_ne
  change ‖2 * ((1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ)) / (k * (19 : ℝ) ^ (1 / 8 : ℝ)) -
      (1 / 8 : ℝ) * (19 : ℝ) ^ (1 / 8 : ℝ) / (k * (19 : ℝ) ^ (1 / 8 : ℝ))‖ ≤
    (1 / k) * (‖x - 0‖ + ‖(0 : ℝ) - 0‖ + dist u₀ u₀) at hlip
  rw [hnum1, hnum2] at hlip
  have hdiff : ‖(1 / 4 : ℝ) / k - (1 / 8 : ℝ) / k‖ = (1 / 8 : ℝ) / k := by
    rw [show (1 / 4 : ℝ) / k - (1 / 8 : ℝ) / k = (1 / 8 : ℝ) / k by ring,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
  rw [hdiff] at hlip
  simp only [sub_zero, norm_zero, dist_self, add_zero, Real.norm_eq_abs,
    abs_of_pos hx_pos] at hlip
  have hmul := mul_le_mul_of_nonneg_left hlip hk_pos.le
  rw [mul_div_cancel₀ _ hk_pos.ne', ← mul_assoc, mul_one_div_cancel hk_pos.ne', one_mul] at hmul
  have h19_lt : (19 : ℝ) ^ (1 / 4 : ℝ) < 8 / 3 := by
    have hlt : (19 : ℝ) < (8 / 3 : ℝ) ^ (4 : ℝ) := by norm_num
    have h1 := Real.rpow_lt_rpow (by norm_num) hlt (by norm_num : (0 : ℝ) < 1 / 4)
    have h2 : ((8 / 3 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) = 8 / 3 := by
      rw [← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  dsimp [x, A] at hmul
  linarith

/-- **Counterexample for literal Assumption `(H)` in Example 4.1 (`main.tex:451-496`).**
Because `exampleVolterraKernel` contains $|x| + |y|$, `(x, y) ↦ κ(T, 0, x, y, u₀)` is not
differentiable at $(0, 0)$ (so `ContDiff ℝ 1` fails), refuting `IsSmoothDelayedVolterraGenerator`
for every $(\nu, \delta, \gamma, p)$, $T > 0$, and weight pair $(L_0, L)$. -/
theorem not_example_isSmoothDelayedVolterraGenerator {U : Type*} [MetricSpace U] (u₀ : U)
    {ν δ γ p T : ℝ} (hT : 0 < T) (L₀ L : ℝ → ℝ) :
    ¬ IsSmoothDelayedVolterraGenerator ν p T u₀ L₀ L (exampleVolterraKernel ν δ γ) := by
  intro hH
  rw [isSmoothDelayedVolterraGenerator_iff] at hH
  have hq : (T, (0 : ℝ)) ∈ volterraSimplex T := by
    rw [mem_volterraSimplex_iff]
    exact ⟨le_rfl, hT, le_rfl⟩
  have hcd := hH.2.2.2.2.1 (T, (0 : ℝ)) hq u₀
  have hdiff_xy : Differentiable ℝ
      (fun xy : ℝ × ℝ ↦ exampleVolterraKernel ν δ γ T 0 xy.1 xy.2 u₀) :=
    hcd.differentiable (by simp)
  have hdiff_line : DifferentiableAt ℝ (fun x : ℝ ↦ (x, (0 : ℝ))) (0 : ℝ) :=
    (differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const (0 : ℝ))
  have hdiff_x : DifferentiableAt ℝ
      (fun x : ℝ ↦ exampleVolterraKernel ν δ γ T 0 x 0 u₀) 0 :=
    DifferentiableAt.comp (0 : ℝ) (f := fun x : ℝ ↦ (x, (0 : ℝ)))
      (hdiff_xy ((0 : ℝ), (0 : ℝ))) hdiff_line
  let A : ℝ := |(0 : ℝ) - 1| ^ (2 * δ - 2) * |T + 1| ^ (2 - 2 * γ)
  let D : ℝ := |(0 : ℝ) - 1| ^ (1 - ν) * |T + 1| ^ (1 - γ)
  have hA_nn : 0 ≤ A := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)
  have hD_ne : D ≠ 0 := by
    dsimp [D]
    exact (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr (by linarith)) _)).ne'
  have hdiff_sq : DifferentiableAt ℝ
      (fun x : ℝ ↦ (D * exampleVolterraKernel ν δ γ T 0 x 0 u₀) ^ 2 - A) 0 :=
    ((hdiff_x.const_mul D).pow 2).sub_const A
  have habs_eq : (fun x : ℝ ↦ (D * exampleVolterraKernel ν δ γ T 0 x 0 u₀) ^ 2 - A) =
      fun x : ℝ ↦ |x| := by
    ext x
    rw [exampleVolterraKernel_def]
    change (D * (Real.sqrt (A + |x| + |0|) / D)) ^ 2 - A = |x|
    rw [mul_div_cancel₀ _ hD_ne, abs_zero, add_zero,
      Real.sq_sqrt (add_nonneg hA_nn (abs_nonneg x))]
    ring
  rw [habs_eq] at hdiff_sq
  have hpos := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv (Set.Ici 0)
    hdiff_sq.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_id (0 : ℝ) (Set.Ici 0)).congr (fun x hx ↦ abs_of_nonneg hx) abs_zero)
  have hneg := (uniqueDiffWithinAt_Iic (0 : ℝ)).eq_deriv (Set.Iic 0)
    hdiff_sq.hasDerivAt.hasDerivWithinAt
    ((hasDerivWithinAt_id (0 : ℝ) (Set.Iic 0)).neg.congr (fun x hx ↦ abs_of_nonpos hx) (by simp))
  linarith

/-- At the Example 4.1 parameter tuple $\nu = 2/3, \beta = 1/2, \delta = 1/2$
(`main.tex:508`), $L_0(s) = |s - 1|^{-5/6} \notin L^{1/\beta}(0, 1) = L^2(0, 1)$ and hence
`¬ MemLpPlus (exampleDriftWeight (2 / 3) (1 / 2)) (1 / (1 / 2 : ℝ))
  (volume.restrict (Set.Ioo 0 1))`. -/
theorem not_example_driftWeight_memLp_inv_beta :
    ¬ MemLp (exampleDriftWeight (2 / 3) (1 / 2)) (ENNReal.ofReal (1 / (1 / 2 : ℝ)))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) ∧
    ¬ MemLpPlus (exampleDriftWeight (2 / 3) (1 / 2)) (1 / (1 / 2 : ℝ))
        (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
  have hnot : ¬ MemLp (exampleDriftWeight (2 / 3) (1 / 2)) (ENNReal.ofReal (1 / (1 / 2 : ℝ)))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) := by
    intro hmem
    have h2 : (1 / (1 / 2 : ℝ) : ℝ) = 2 := by norm_num
    rw [h2] at hmem
    have hint_norm : IntegrableOn (fun s : ℝ ↦ ‖exampleDriftWeight (2 / 3) (1 / 2) s‖ ^ (2 : ℝ))
        (Set.Ioo (0 : ℝ) 1) volume := by
      have h := (integrable_norm_rpow_iff hmem.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr two_pos).ne' ENNReal.ofReal_ne_top).mpr hmem
      simpa only [IntegrableOn, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)] using h
    have hint_pow : IntegrableOn (fun s : ℝ ↦ (1 - s) ^ (-(5 / 3 : ℝ)))
        (Set.Ioo (0 : ℝ) 1) volume := by
      refine hint_norm.congr_fun (fun s hs ↦ ?_) measurableSet_Ioo
      have h1s : 0 < 1 - s := sub_pos.mpr hs.2
      dsimp only
      rw [exampleDriftWeight_def, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        abs_of_neg (sub_neg.mpr hs.2), neg_sub]
      rw [show (2 : ℝ) - 2 / 3 - 1 / 2 = 5 / 6 by norm_num, one_div,
        ← Real.rpow_neg h1s.le, ← Real.rpow_mul h1s.le]
      congr 1
      norm_num
    have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
      have hfn : (fun u : ℝ ↦ (1 : ℝ) - u) = (fun u : ℝ ↦ 1 + u) ∘ (fun u : ℝ ↦ -u) := by
        ext u; simp [sub_eq_add_neg]
      rw [hfn]
      exact (measurePreserving_add_left volume 1).comp (Measure.measurePreserving_neg volume)
    have hcomp : Integrable (fun u : ℝ ↦ ((Set.Ioo (0 : ℝ) 1).indicator
        (fun s : ℝ ↦ (1 - s) ^ (-(5 / 3 : ℝ)))) (1 - u)) volume :=
      (hmp.integrable_comp_emb (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding).mpr
        ((integrable_indicator_iff measurableSet_Ioo).mpr hint_pow)
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (-(5 / 3 : ℝ))) (Set.Ioo (0 : ℝ) 1) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioo]
      refine hcomp.congr (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
      · have h1u : 1 - u ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hu.2, by linarith [hu.1]⟩
        rw [Set.indicator_of_mem hu, Set.indicator_of_mem h1u, sub_sub_cancel]
      · have h1u : 1 - u ∉ Set.Ioo (0 : ℝ) 1 := fun hm ↦ hu ⟨by linarith [hm.2], sub_pos.mp hm.1⟩
        rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem h1u]
    have hexp : (-1 : ℝ) < -(5 / 3 : ℝ) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mp hint_u
    linarith
  refine ⟨hnot, fun hplus ↦ hnot ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  exact hplus.memLp

end ExampleDiscrepancies

end Papers.arxiv_2306_11131

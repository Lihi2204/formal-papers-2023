module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2310_03058.Defs

import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Papers.arxiv_2310_03058.AppendixODE

/-!
# Non-Autonomous Variable-Fitness Model (`am1`, Section 4)

This module formalizes Section 4 ("Non-autonomous variable fitness Model") of
`arXiv:2310.03058v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `nonautonomous_no_periodic_sol`: Lemma `lem:tp1` (`sn-article.tex:696-716`) and Remark
  (`L718-721`), ruling out positive $T$-periodic whole-line solutions of `am1`.
* `nonautonomous_global_existence_unique`: global classical existence, uniqueness, positivity
  of $x$, and strict monotonicity of $h$ on $[0, \infty)$ for continuous positive $T$-periodic
  coefficients $a, r$.
* `nonautonomous_eventual_extinction`: unconditional convergence $h(t) \to H_\infty > \bar{r}$,
  exponential decay of $x(t)$, and $x(t) \to 0$ as $t \to \infty$.
* `nonautonomous_exceeds_sup_r_false`, `nonautonomous_eventually_neg_deriv_false`: formal
  disproofs of the literal Section 4 Lemma `transient_proof` (ii) (`sn-article.tex:724-750`)
  claiming $h(t) > \sup r$ and $(r(t) - h(t)) x(t) < 0$ for all sufficiently large $t$.
* `nonautonomous_monotone_decay_of_gt_sup_r`, `nonautonomous_exceeds_sup_r_of_large_init`,
  `nonautonomous_transient_oscillations`, `nonautonomous_no_oscillations_of_ge_sup_r`,
  `nonautonomous_no_oscillations_of_const_r`, `nonautonomous_standing_nonvacuity`: sharp repairs
  characterizing eventual monotone decay, large-initial-data dominance over $\sup r$, finite
  transient oscillations, constant/large-$h_0$ non-oscillation, and joint non-vacuity.

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 4:
  model `am1` (`L687-693`), Lemma `lem:tp1` (`L696-716`), Remark (`L718-721`), and
  Lemma `transient_proof` (`L724-750`).
-/

public section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2310_03058

/-! ### Non-Existence of $T$-Periodic Solutions (`lem:tp1`) -/

/-- **Lemma `lem:tp1`** (`sn-article.tex:696-721`): the non-autonomous system `am1` has no
positive $T$-periodic whole-line solution on $\mathbb{R}$ (whether $a, r$ are constant or
periodic), because $h'(t) = a(t) x(t) > 0$ forces $h$ to be strictly increasing. -/
theorem nonautonomous_no_periodic_sol {a r h x : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (ha : ∀ t, 0 < a t) (hsol : IsWholeLineNonAutonomousSol a r h x)
    (hx_pos : ∀ t, 0 < x t) (hh_per : Function.Periodic h T) : False := by
  obtain ⟨_, _, hderiv⟩ := (isWholeLineNonAutonomousSol_def a r h x).mp hsol
  have hmono : StrictMono h := by
    refine strictMono_of_deriv_pos fun t ↦ ?_
    rw [(hderiv t).1.deriv]
    exact mul_pos (ha t) (hx_pos t)
  have hlt : h 0 < h (0 + T) := hmono (by linarith)
  rw [hh_per 0] at hlt
  exact lt_irrefl _ hlt

/-! ### Periodic Bounds, Exponential Formula, and Global Well-Posedness -/

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id t).const_mul c).exp

private lemma periodic_continuous_bounds {f : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hf_cont : Continuous f) (hf_per : Function.Periodic f T) :
    ∃ fmin fmax : ℝ, (∀ t : ℝ, fmin ≤ f t ∧ f t ≤ fmax) ∧
      ((∀ t : ℝ, 0 < f t) → 0 < fmin) ∧ BddAbove (Set.range f) := by
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, left_mem_Icc.mpr (le_of_lt hT)⟩
  obtain ⟨tmin, _, htmin⟩ := isCompact_Icc.exists_isMinOn hne hf_cont.continuousOn
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn hne hf_cont.continuousOn
  refine ⟨f tmin, f tmax, fun t ↦ ?_, fun hf_pos ↦ hf_pos tmin, ⟨f tmax, ?_⟩⟩
  · obtain ⟨s, hs, hfs⟩ := hf_per.exists_mem_Ico₀ hT t
    rw [hfs]
    exact ⟨htmin (Ico_subset_Icc_self hs), htmax (Ico_subset_Icc_self hs)⟩
  · rintro y ⟨t, rfl⟩
    obtain ⟨s, hs, hfs⟩ := hf_per.exists_mem_Ico₀ hT t
    rw [hfs]
    exact htmax (Ico_subset_Icc_self hs)

private def nonautRhs (a r : ℝ → ℝ) (t : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (a t * u.2, (r t - u.1) * u.2)

private lemma nonautRhs_lipschitzOnWith {a r : ℝ → ℝ} {amax rmax R : ℝ} (K : ℝ≥0)
    (ha_le : ∀ t, |a t| ≤ amax) (hr_le : ∀ t, |r t| ≤ rmax) (hR : 0 ≤ R)
    (hKa : amax ≤ K) (hKr : rmax + 2 * R ≤ K) (t : ℝ) :
    LipschitzOnWith K (nonautRhs a r t) (closedBall (0 : ℝ × ℝ) R) := by
  have hamax : 0 ≤ amax := le_trans (abs_nonneg (a 0)) (ha_le 0)
  have hrmax : 0 ≤ rmax := le_trans (abs_nonneg (r 0)) (hr_le 0)
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro u₁ hu₁ u₂ hu₂
  rw [mem_closedBall, dist_zero_right] at hu₁ hu₂
  have hu1_1 : |u₁.1| ≤ R := le_trans (le_max_left _ _) hu₁
  have hu2_2 : |u₂.2| ≤ R := le_trans (le_max_right _ _) hu₂
  have hdu1 : |u₁.1 - u₂.1| ≤ dist u₁ u₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
  have hdu2 : |u₁.2 - u₂.2| ≤ dist u₁ u₂ := by
    rw [Prod.dist_eq, Real.dist_eq]; exact le_max_right _ _
  have h1 : dist (a t * u₁.2) (a t * u₂.2) ≤ (K : ℝ) * dist u₁ u₂ := by
    rw [Real.dist_eq, ← mul_sub, abs_mul]
    calc |a t| * |u₁.2 - u₂.2| ≤ amax * dist u₁ u₂ :=
          mul_le_mul (ha_le t) hdu2 (abs_nonneg _) hamax
      _ ≤ (K : ℝ) * dist u₁ u₂ := by gcongr
  have h2 : dist ((r t - u₁.1) * u₁.2) ((r t - u₂.1) * u₂.2) ≤ (K : ℝ) * dist u₁ u₂ := by
    rw [Real.dist_eq, show (r t - u₁.1) * u₁.2 - (r t - u₂.1) * u₂.2 =
        (r t - u₁.1) * (u₁.2 - u₂.2) - (u₁.1 - u₂.1) * u₂.2 by ring]
    have hrt : |r t - u₁.1| ≤ rmax + R :=
      le_trans (abs_sub _ _) (add_le_add (hr_le t) hu1_1)
    calc |(r t - u₁.1) * (u₁.2 - u₂.2) - (u₁.1 - u₂.1) * u₂.2|
        ≤ |r t - u₁.1| * |u₁.2 - u₂.2| + |u₁.1 - u₂.1| * |u₂.2| := by
          simpa [abs_mul] using abs_sub ((r t - u₁.1) * (u₁.2 - u₂.2)) ((u₁.1 - u₂.1) * u₂.2)
      _ ≤ (rmax + R) * dist u₁ u₂ + dist u₁ u₂ * R :=
          add_le_add (mul_le_mul hrt hdu2 (abs_nonneg _) (add_nonneg hrmax hR))
            (mul_le_mul hdu1 hu2_2 (abs_nonneg _) dist_nonneg)
      _ = (rmax + 2 * R) * dist u₁ u₂ := by ring
      _ ≤ (K : ℝ) * dist u₁ u₂ := by gcongr
  rw [Prod.dist_eq]
  exact max_le h1 h2

private lemma isNonAutonomousSol_iff_isODESolOn (a r : ℝ → ℝ) (h0 x0 : ℝ)
    (h x : ℝ → ℝ) (T₁ : ℝ) :
    IsNonAutonomousSol a r h0 x0 h x T₁ ↔
      IsODESolOn (nonautRhs a r) 0 (h0, x0) (fun t ↦ (h t, x t)) T₁ := by
  rw [isNonAutonomousSol_def, isODESolOn_def]
  constructor
  · rintro ⟨hT₁, hh0, hx0, hch, hcx, hderiv⟩
    refine ⟨hT₁, Prod.ext hh0 hx0, hch.prodMk hcx, fun t ht ↦ ?_⟩
    simpa [nonautRhs] using (hderiv t ht).1.prodMk (hderiv t ht).2
  · rintro ⟨hT₁, h0_eq, hc, hderiv⟩
    have h0' := Prod.ext_iff.mp h0_eq
    refine ⟨hT₁, h0'.1, h0'.2, continuous_fst.comp_continuousOn hc,
      continuous_snd.comp_continuousOn hc, fun t ht ↦ ?_⟩
    have hd := hderiv t ht
    rw [nonautRhs] at hd
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

private lemma isGlobalNonAutonomousSol_iff_isGlobalODESolOn (a r : ℝ → ℝ) (h0 x0 : ℝ)
    (h x : ℝ → ℝ) :
    IsGlobalNonAutonomousSol a r h0 x0 h x ↔
      IsGlobalODESolOn (nonautRhs a r) 0 (h0, x0) (fun t ↦ (h t, x t)) := by
  rw [isGlobalNonAutonomousSol_def, isGlobalODESolOn_def]
  constructor
  · rintro ⟨hh0, hx0, hch, hcx, hderiv⟩
    refine ⟨Prod.ext hh0 hx0, hch.prodMk hcx, fun t ht ↦ ?_⟩
    simpa [nonautRhs] using (hderiv t ht).1.prodMk (hderiv t ht).2
  · rintro ⟨h0_eq, hc, hderiv⟩
    have h0' := Prod.ext_iff.mp h0_eq
    refine ⟨h0'.1, h0'.2, continuous_fst.comp_continuousOn hc,
      continuous_snd.comp_continuousOn hc, fun t ht ↦ ?_⟩
    have hd := hderiv t ht
    rw [nonautRhs] at hd
    exact ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd,
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivWithinAt t hd⟩

private lemma nonaut_exp_repr {a r : ℝ → ℝ} {h0 x0 T₁ : ℝ} {h x : ℝ → ℝ}
    (hr_cont : Continuous r) (hsol : IsNonAutonomousSol a r h0 x0 h x T₁)
    {t : ℝ} (ht : t ∈ Ico 0 T₁) :
    x t = x0 * Real.exp (∫ s in (0 : ℝ)..t, (r s - h s)) := by
  obtain ⟨_, _, hx0_eq, hch, hcx, hderiv⟩ :=
    (isNonAutonomousSol_def a r h0 x0 h x T₁).mp hsol
  rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
  · simp [hx0_eq]
  have hsub : Icc 0 t ⊆ Ico 0 T₁ := Icc_subset_Ico_right ht.2
  have hcont_rh : ContinuousOn (fun s ↦ r s - h s) (Icc 0 t) :=
    hr_cont.continuousOn.sub (hch.mono hsub)
  let φ : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, (r u - h u)
  have hφ_cont : ContinuousOn φ (Icc 0 t) := by
    have hint : IntegrableOn (fun u ↦ r u - h u) (uIcc 0 t) volume :=
      (hcont_rh.mono (by rw [uIcc_of_le (le_of_lt ht_pos)])).integrableOn_uIcc
    simpa only [uIcc_of_le (le_of_lt ht_pos)] using
      intervalIntegral.continuousOn_primitive_interval hint
  let ψ : ℝ → ℝ := fun s ↦ x s * Real.exp (-φ s)
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := (hcx.mono hsub).mul hφ_cont.neg.rexp
  have hψ_deriv : ∀ s ∈ interior (Icc 0 t), HasDerivWithinAt ψ 0 (interior (Icc 0 t)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs_mem : s ∈ Ico 0 T₁ := ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩
    have dx : HasDerivAt x ((r s - h s) * x s) s :=
      (hderiv s hs_mem).2.hasDerivAt (Ici_mem_nhds hs.1)
    have hcont_at : ContinuousAt (fun u ↦ r u - h u) s :=
      (hcont_rh s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
    have hsm : StronglyMeasurableAtFilter (fun u ↦ r u - h u) (𝓝 s) volume :=
      (hcont_rh.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs
    have hint_s : IntervalIntegrable (fun u ↦ r u - h u) volume 0 s := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (le_of_lt hs.1)]
      exact hcont_rh.mono (Icc_subset_Icc_right (le_of_lt hs.2))
    have dφ : HasDerivAt φ (r s - h s) s :=
      intervalIntegral.integral_hasDerivAt_right hint_s hsm hcont_at
    have dexp : HasDerivAt (fun u ↦ Real.exp (-φ u)) (-(r s - h s) * Real.exp (-φ s)) s := by
      simpa [mul_comm] using (dφ.neg).exp
    have dprod := dx.mul dexp
    rw [show (r s - h s) * x s * Real.exp (-φ s) +
        x s * (-(r s - h s) * Real.exp (-φ s)) = 0 by ring] at dprod
    exact dprod.hasDerivWithinAt
  have hmono : MonotoneOn ψ (Icc 0 t) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hψ_cont hψ_deriv (fun _ _ ↦ le_rfl)
  have hanti : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hψ_cont hψ_deriv (fun _ _ ↦ le_rfl)
  have heq : ψ t = ψ 0 := le_antisymm
    (hanti (left_mem_Icc.mpr (le_of_lt ht_pos)) (right_mem_Icc.mpr (le_of_lt ht_pos))
      (le_of_lt ht_pos))
    (hmono (left_mem_Icc.mpr (le_of_lt ht_pos)) (right_mem_Icc.mpr (le_of_lt ht_pos))
      (le_of_lt ht_pos))
  dsimp only [ψ] at heq
  rw [show φ 0 = 0 from intervalIntegral.integral_same, neg_zero, Real.exp_zero, mul_one,
    hx0_eq] at heq
  calc x t = x t * Real.exp (-φ t) * Real.exp (φ t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ = x0 * Real.exp (φ t) := by rw [heq]

private lemma nonaut_sol_pos_mono_bounds {a r : ℝ → ℝ} {h0 x0 T₁ amax rmax : ℝ}
    {h x : ℝ → ℝ} (ha_pos : ∀ t, 0 < a t) (ha_le : ∀ t, a t ≤ amax)
    (hr_cont : Continuous r) (hr_le : ∀ t, r t ≤ rmax)
    (hh0 : 0 ≤ h0) (hx0 : 0 < x0) (hsol : IsNonAutonomousSol a r h0 x0 h x T₁) :
    (∀ t ∈ Ico 0 T₁, 0 < x t) ∧ StrictMonoOn h (Ico 0 T₁) ∧
      (∀ t ∈ Ico 0 T₁, h0 ≤ h t ∧ x t ≤ x0 * Real.exp (rmax * t) ∧
        h t ≤ h0 + amax * x0 * Real.exp (max rmax 0 * t) * t) := by
  obtain ⟨hT₁, hh0_eq, _, hch, _, hderiv⟩ :=
    (isNonAutonomousSol_def a r h0 x0 h x T₁).mp hsol
  have hx_pos : ∀ t ∈ Ico 0 T₁, 0 < x t := fun t ht ↦ by
    rw [nonaut_exp_repr hr_cont hsol ht]; exact mul_pos hx0 (Real.exp_pos _)
  have hh_smono : StrictMonoOn h (Ico 0 T₁) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 T₁) (f' := fun t ↦ a t * x t) hch
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ico] at ht
      exact (hderiv t (Ioo_subset_Ico_self ht)).1.hasDerivAt (Ici_mem_nhds ht.1) |>.hasDerivWithinAt
    · rw [interior_Ico] at ht
      exact mul_pos (ha_pos t) (hx_pos t (Ioo_subset_Ico_self ht))
  have hh_ge : ∀ t ∈ Ico 0 T₁, h0 ≤ h t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact le_of_eq hh0_eq.symm
    · rw [← hh0_eq]; exact le_of_lt (hh_smono ⟨le_rfl, hT₁⟩ ht hlt)
  have hx_le : ∀ t ∈ Ico 0 T₁, x t ≤ x0 * Real.exp (rmax * t) := fun t ht ↦ by
    rw [nonaut_exp_repr hr_cont hsol ht]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hx0)
    have hsub : Icc 0 t ⊆ Ico 0 T₁ := Icc_subset_Ico_right ht.2
    have hint1 : IntervalIntegrable (fun s ↦ r s - h s) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      exact hr_cont.continuousOn.sub (hch.mono hsub)
    have hle_int : ∫ s in (0 : ℝ)..t, (r s - h s) ≤ ∫ _ in (0 : ℝ)..t, rmax := by
      refine intervalIntegral.integral_mono_on ht.1 hint1 intervalIntegrable_const fun s hs ↦ ?_
      linarith [hr_le s, hh_ge s (hsub hs)]
    simpa [sub_zero, smul_eq_mul, mul_comm] using hle_int
  refine ⟨hx_pos, hh_smono, fun t ht ↦ ⟨hh_ge t ht, hx_le t ht, ?_⟩⟩
  let M : ℝ := max rmax 0
  have hM : 0 ≤ M := le_max_right _ _
  let C : ℝ := amax * x0 * Real.exp (M * t)
  have hlin_anti : AntitoneOn (fun s ↦ h s - C * s) (Icc 0 t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) (f' := fun s ↦ a s * x s - C)
      ((hch.mono (Icc_subset_Ico_right ht.2)).sub (continuousOn_const.mul continuousOn_id))
      (fun s hs ↦ ?_) (fun s hs ↦ ?_)
    · rw [interior_Icc] at hs
      have dh := (hderiv s ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩).1.hasDerivAt (Ici_mem_nhds hs.1)
      have dlin : HasDerivAt (fun y : ℝ ↦ C * y) C s := by
        simpa using (hasDerivAt_id s).const_mul C
      exact (dh.fun_sub dlin).hasDerivWithinAt
    · rw [interior_Icc] at hs
      have hs_mem : s ∈ Ico 0 T₁ := ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩
      have hx_s : x s ≤ x0 * Real.exp (M * t) := by
        refine le_trans (hx_le s hs_mem) (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
          (le_of_lt hx0))
        calc rmax * s ≤ M * s := mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hs.1)
          _ ≤ M * t := mul_le_mul_of_nonneg_left (le_of_lt hs.2) hM
      have hax : a s * x s ≤ C := by
        calc a s * x s ≤ amax * (x0 * Real.exp (M * t)) :=
              mul_le_mul (ha_le s) hx_s (le_of_lt (hx_pos s hs_mem))
                (le_trans (le_of_lt (ha_pos 0)) (ha_le 0))
          _ = C := by dsimp [C]; ring
      linarith
  have h0t := hlin_anti (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp only at h0t
  rw [hh0_eq, mul_zero, sub_zero] at h0t
  linarith

private lemma nonaut_ode_unique_on {a r : ℝ → ℝ} {t₀ T₁ amax rmax : ℝ} {u₀ : ℝ × ℝ}
    {X₁ X₂ : ℝ → ℝ × ℝ} (ha_le : ∀ t, |a t| ≤ amax) (hr_le : ∀ t, |r t| ≤ rmax)
    (h₁ : IsODESolOn (nonautRhs a r) t₀ u₀ X₁ T₁)
    (h₂ : IsODESolOn (nonautRhs a r) t₀ u₀ X₂ T₁) :
    EqOn X₁ X₂ (Ico t₀ T₁) := by
  obtain ⟨_, hX₁0, hc₁_all, hd₁⟩ := (isODESolOn_def (nonautRhs a r) t₀ u₀ X₁ T₁).mp h₁
  obtain ⟨_, hX₂0, hc₂_all, hd₂⟩ := (isODESolOn_def (nonautRhs a r) t₀ u₀ X₂ T₁).mp h₂
  intro t₁ ht₁
  rcases eq_or_lt_of_le ht₁.1 with rfl | ht₀_lt
  · rw [hX₁0, hX₂0]
  have hsub : Icc t₀ t₁ ⊆ Ico t₀ T₁ := Icc_subset_Ico_right ht₁.2
  have hc₁ : ContinuousOn X₁ (Icc t₀ t₁) := hc₁_all.mono hsub
  have hc₂ : ContinuousOn X₂ (Icc t₀ t₁) := hc₂_all.mono hsub
  have hcomp : IsCompact (X₁ '' Icc t₀ t₁ ∪ X₂ '' Icc t₀ t₁) :=
    (isCompact_Icc.image_of_continuousOn hc₁).union (isCompact_Icc.image_of_continuousOn hc₂)
  obtain ⟨R₀, hR₀⟩ := hcomp.isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hamax : 0 ≤ amax := le_trans (abs_nonneg (a 0)) (ha_le 0)
  let K : ℝ≥0 := ⟨max amax (rmax + 2 * R), le_max_of_le_left hamax⟩
  have heq := ODE_solution_unique_of_mem_Icc_right
    (fun t _ ↦ nonautRhs_lipschitzOnWith K ha_le hr_le (le_max_right R₀ 0)
      (le_max_left _ _) (le_max_right _ _) t) hc₁
    (fun t ht ↦ (hd₁ t (hsub (Ico_subset_Icc_self ht))).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₀ (X₁ t) (Or.inl ⟨t, Ico_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _))
    hc₂
    (fun t ht ↦ (hd₂ t (hsub (Ico_subset_Icc_self ht))).mono (Ici_subset_Ici.mpr ht.1))
    (fun t ht ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact (hR₀ (X₂ t) (Or.inr ⟨t, Ico_subset_Icc_self ht, rfl⟩)).trans (le_max_left _ _))
    (by rw [hX₁0, hX₂0])
  exact heq (right_mem_Icc.mpr (le_of_lt ht₀_lt))

private lemma nonaut_local_picard {a r : ℝ → ℝ} {amax rmax B : ℝ}
    (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_le : ∀ t, |a t| ≤ amax) (hr_le : ∀ t, |r t| ≤ rmax) (hB : 0 ≤ B) :
    ∃ δ > 0, ∀ t₀ : ℝ, ∀ u₀ ∈ closedBall (0 : ℝ × ℝ) B,
      ∃ Y : ℝ → ℝ × ℝ, IsODESolOn (nonautRhs a r) t₀ u₀ Y (t₀ + δ) := by
  have hamax : 0 ≤ amax := le_trans (abs_nonneg (a 0)) (ha_le 0)
  have hrmax : 0 ≤ rmax := le_trans (abs_nonneg (r 0)) (hr_le 0)
  let R : ℝ := B + 1
  have hR : 0 ≤ R := by linarith
  let L : ℝ≥0 := ⟨max (amax * R) ((rmax + R) * R), le_max_of_le_left (mul_nonneg hamax hR)⟩
  let K : ℝ≥0 := ⟨max amax (rmax + 2 * R), le_max_of_le_left hamax⟩
  let δ : ℝ := 1 / ((L : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun t₀ u₀ hu₀ ↦ ?_⟩
  have hball : closedBall u₀ 1 ⊆ closedBall (0 : ℝ × ℝ) R := fun y hy ↦ by
    rw [mem_closedBall, dist_zero_right] at hu₀ ⊢
    rw [mem_closedBall, dist_eq_norm] at hy
    calc ‖y‖ ≤ ‖y - u₀‖ + ‖u₀‖ := norm_le_norm_sub_add y u₀
      _ ≤ 1 + B := add_le_add hy hu₀
      _ = R := by ring
  have hpl : IsPicardLindelof (nonautRhs a r) (tmin := t₀ - δ) (tmax := t₀ + δ)
      ⟨t₀, by simp [le_of_lt hδ]⟩ u₀ 1 0 L K := by
    refine
      { lipschitzOnWith := fun t _ ↦
          (nonautRhs_lipschitzOnWith K ha_le hr_le hR
            (le_max_left _ _) (le_max_right _ _) t).mono hball
        continuousOn := fun x _ ↦
          ((ha_cont.mul continuous_const).prodMk
            ((hr_cont.sub continuous_const).mul continuous_const)).continuousOn
        norm_le := fun t _ x hx ↦ ?_
        mul_max_le := ?_ }
    · have hx' := hball hx
      rw [mem_closedBall, dist_zero_right] at hx'
      have hx1 : |x.1| ≤ R := le_trans (le_max_left _ _) hx'
      have hx2 : |x.2| ≤ R := le_trans (le_max_right _ _) hx'
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · simp only [nonautRhs, Real.norm_eq_abs, abs_mul]
        exact le_trans (mul_le_mul (ha_le t) hx2 (abs_nonneg _) hamax) (le_max_left _ _)
      · simp only [nonautRhs, Real.norm_eq_abs, abs_mul]
        exact le_trans (mul_le_mul (le_trans (abs_sub _ _) (add_le_add (hr_le t) hx1))
          hx2 (abs_nonneg _) (by linarith)) (le_max_right _ _)
    · simp only [add_sub_cancel_left, sub_sub_cancel, max_self, NNReal.coe_one, NNReal.coe_zero,
        sub_zero]
      calc (L : ℝ) * δ = (L : ℝ) / ((L : ℝ) + 1) := by dsimp [δ]; ring
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  obtain ⟨Y, hY0, hYd⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hY_cont : ContinuousOn Y (Ico t₀ (t₀ + δ)) :=
    (HasDerivWithinAt.continuousOn hYd).mono fun t ht ↦ ⟨by linarith [ht.1], le_of_lt ht.2⟩
  refine ⟨Y, (isODESolOn_def (nonautRhs a r) t₀ u₀ Y (t₀ + δ)).mpr
    ⟨by linarith, hY0, hY_cont, fun t ht ↦ ?_⟩⟩
  have hnhds : Icc (t₀ - δ) (t₀ + δ) ∈ nhdsWithin t (Ici t₀) := by
    rw [mem_nhdsWithin]
    exact ⟨Ioo (t₀ - δ) (t₀ + δ), isOpen_Ioo, ⟨by linarith [ht.1], ht.2⟩,
      fun _ hs ↦ ⟨le_of_lt hs.1.1, le_of_lt hs.1.2⟩⟩
  exact (hYd t ⟨by linarith [ht.1], le_of_lt ht.2⟩).mono_of_mem_nhdsWithin hnhds

private lemma nonaut_exists_on_N {a r : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hh0 : 0 ≤ h0) (hx0 : 0 < x0) (n : ℕ) :
    ∃ Y : ℝ → ℝ × ℝ, IsODESolOn (nonautRhs a r) 0 (h0, x0) Y ((n : ℝ) + 1) := by
  obtain ⟨amin, amax, ha_bnd, ha_min_pos, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  obtain ⟨rmin, rmax, hr_bnd, _, _⟩ := periodic_continuous_bounds hT hr_cont hr_per
  have hamax_nn : 0 ≤ amax := le_trans (le_of_lt (ha_pos 0)) (ha_bnd 0).2
  have ha_abs : ∀ t, |a t| ≤ max amax 0 := fun t ↦
    abs_le.mpr ⟨by linarith [ha_pos t, le_max_right amax 0],
      le_trans (ha_bnd t).2 (le_max_left _ _)⟩
  have hr_abs : ∀ t, |r t| ≤ max |rmin| |rmax| := fun t ↦
    abs_le.mpr ⟨by linarith [neg_abs_le rmin, le_max_left |rmin| |rmax|, (hr_bnd t).1],
      le_trans (hr_bnd t).2 (le_trans (le_abs_self rmax) (le_max_right _ _))⟩
  let N : ℝ := (n : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let M : ℝ := max rmax 0
  have hM : 0 ≤ M := le_max_right _ _
  let B : ℝ := max (h0 + amax * x0 * Real.exp (M * N) * N) (x0 * Real.exp (M * N)) + 1
  have hB : 0 ≤ B := by
    have : 0 ≤ x0 * Real.exp (M * N) := by positivity
    exact le_trans this (le_trans (le_max_right _ _) (by linarith))
  have h0_mem : (h0, x0) ∈ closedBall (0 : ℝ × ℝ) B := by
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    refine max_le ?_ ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg hh0]
      have h1 : 0 ≤ amax * x0 * Real.exp (M * N) * N := by positivity
      have h2 : h0 ≤ h0 + amax * x0 * Real.exp (M * N) * N := by linarith
      exact le_trans h2 (le_trans (le_max_left _ _) (by linarith))
    · rw [Real.norm_eq_abs, abs_of_pos hx0]
      have h1 : x0 ≤ x0 * Real.exp (M * N) := by
        simpa using mul_le_mul_of_nonneg_left
          (Real.one_le_exp (mul_nonneg hM (le_of_lt hN_pos))) (le_of_lt hx0)
      exact le_trans h1 (le_trans (le_max_right _ _) (by linarith))
  obtain ⟨δ, hδ, hstep⟩ := nonaut_local_picard ha_cont hr_cont ha_abs hr_abs hB
  have hstep_bnd : ∀ k : ℕ, ∃ T₁ : ℝ, min N ((k + 1 : ℝ) * (δ / 2)) < T₁ ∧
      ∃ Y : ℝ → ℝ × ℝ, IsODESolOn (nonautRhs a r) 0 (h0, x0) Y T₁ := by
    intro k
    induction k with
    | zero =>
      obtain ⟨Y, hY⟩ := hstep 0 (h0, x0) h0_mem
      refine ⟨δ, ?_, Y, by simpa using hY⟩
      have : min N ((0 + 1 : ℝ) * (δ / 2)) ≤ δ / 2 := by simp
      linarith
    | succ k ih =>
      obtain ⟨T₁, hT₁, Y, hY⟩ := ih
      rcases lt_or_ge N T₁ with hNT₁ | hT₁N
      · exact ⟨T₁, lt_of_le_of_lt (min_le_left _ _) hNT₁, Y, hY⟩
      · have hmin_eq : min N (((k : ℝ) + 1) * (δ / 2)) = ((k : ℝ) + 1) * (δ / 2) := by
          refine min_eq_right ?_
          by_contra hlt; push Not at hlt
          rw [min_eq_left (le_of_lt hlt)] at hT₁; linarith
        let s : ℝ := ((k : ℝ) + 1) * (δ / 2)
        have hs_pos : 0 < s := by positivity
        have hs_lt : s < T₁ := by dsimp [s]; rw [← hmin_eq]; exact hT₁
        have hYs_mem : Y s ∈ closedBall (0 : ℝ × ℝ) B := by
          have hY' : IsODESolOn (nonautRhs a r) 0 (h0, x0) (fun t ↦ ((Y t).1, (Y t).2)) T₁ := by
            convert hY
          have hnonaut := (isNonAutonomousSol_iff_isODESolOn a r h0 x0 _ _ T₁).mpr hY'
          obtain ⟨hx_p, _, hbnd⟩ := nonaut_sol_pos_mono_bounds ha_pos (fun t ↦ (ha_bnd t).2)
            hr_cont (fun t ↦ (hr_bnd t).2) hh0 hx0 hnonaut
          have hs_mem : s ∈ Ico 0 T₁ := ⟨le_of_lt hs_pos, hs_lt⟩
          obtain ⟨hh_ge, hx_le, hh_le⟩ := hbnd s hs_mem
          have hs_N : s ≤ N := le_trans (le_of_lt hs_lt) hT₁N
          rw [mem_closedBall, dist_zero_right, Prod.norm_def]
          refine max_le ?_ ?_
          · rw [Real.norm_eq_abs, abs_of_nonneg (le_trans hh0 hh_ge)]
            have hax_nn : 0 ≤ amax * x0 := mul_nonneg hamax_nn (le_of_lt hx0)
            have hmul : amax * x0 * Real.exp (M * s) * s ≤ amax * x0 * Real.exp (M * N) * N :=
              mul_le_mul (mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_N hM)) hax_nn)
                hs_N (le_of_lt hs_pos) (by positivity)
            have h1 : (Y s).1 ≤ h0 + amax * x0 * Real.exp (M * N) * N := by linarith
            exact le_trans h1 (le_trans (le_max_left _ _) (by linarith))
          · rw [Real.norm_eq_abs, abs_of_pos (hx_p s hs_mem)]
            have h1 : x0 * Real.exp (rmax * s) ≤ x0 * Real.exp (M * N) := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (le_of_lt hx0)
              calc rmax * s ≤ M * s :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (le_of_lt hs_pos)
                _ ≤ M * N := mul_le_mul_of_nonneg_left hs_N hM
            exact le_trans (le_trans hx_le h1) (le_trans (le_max_right _ _) (by linarith))
        obtain ⟨Y₂, hY₂⟩ := hstep s (Y s) hYs_mem
        refine ⟨s + δ, ?_, _, ode_glue_sol hs_pos hs_lt (by linarith) hY hY₂⟩
        have hmin_le : min N (((k + 1 : ℕ) + 1 : ℝ) * (δ / 2)) ≤ ((k + 1 : ℕ) + 1 : ℝ) * (δ / 2) :=
          min_le_right _ _
        have hs_eq : s + δ = ((k + 1 : ℕ) + 1 : ℝ) * (δ / 2) + δ / 2 := by
          dsimp [s]; push_cast; ring
        linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (N / (δ / 2))
  have hk_mul : N < ((k : ℝ) + 1) * (δ / 2) := by
    have hk' : N < (k : ℝ) * (δ / 2) := (div_lt_iff₀ (half_pos hδ)).mp hk
    linarith [half_pos hδ]
  obtain ⟨T₁, hT₁, Y, hY⟩ := hstep_bnd k
  rw [min_eq_left (le_of_lt hk_mul)] at hT₁
  exact ⟨Y, hY.mono hN_pos (le_of_lt hT₁)⟩

private lemma nonaut_global_pos_mono {a r h x : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hh0 : 0 ≤ h0) (hx0 : 0 < x0)
    (hsol : IsGlobalNonAutonomousSol a r h0 x0 h x) :
    (∀ t ≥ 0, 0 < x t ∧ h0 ≤ h t) ∧ StrictMonoOn h (Ici 0) := by
  obtain ⟨_, amax, ha_bnd, _, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  obtain ⟨_, rmax, hr_bnd, _, _⟩ := periodic_continuous_bounds hT hr_cont hr_per
  obtain ⟨_, _, hch, _, _⟩ := (isGlobalNonAutonomousSol_def a r h0 x0 h x).mp hsol
  have hpos : ∀ t ≥ 0, 0 < x t ∧ h0 ≤ h t := fun t ht ↦ by
    obtain ⟨hx_p, _, hbnd⟩ := nonaut_sol_pos_mono_bounds ha_pos (fun s ↦ (ha_bnd s).2)
      hr_cont (fun s ↦ (hr_bnd s).2) hh0 hx0 (hsol.toIsNonAutonomousSol (T := t + 1) (by linarith))
    exact ⟨hx_p t ⟨ht, by linarith⟩, (hbnd t ⟨ht, by linarith⟩).1⟩
  have hsmono : StrictMonoOn h (Ici 0) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0) (f' := fun t ↦ a t * x t) hch
      (fun t ht ↦ ?_) (fun t ht ↦ ?_)
    · rw [interior_Ici] at ht; exact (hsol.hasDerivAt_of_pos ht).1.hasDerivWithinAt
    · rw [interior_Ici] at ht; exact mul_pos (ha_pos t) (hpos t (le_of_lt ht)).1
  exact ⟨hpos, hsmono⟩

/-- Global classical existence, uniqueness, strict positivity of $x(t)$, and strict monotonicity
of $h(t)$ on $[0, \infty)$ for the non-autonomous system `am1` with continuous $T$-periodic
$a, r$ and strictly positive $a$. -/
theorem nonautonomous_global_existence_unique {a r : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t)
    (hh0 : 0 ≤ h0) (hx0 : 0 < x0) :
    ∃ h x : ℝ → ℝ, IsGlobalNonAutonomousSol a r h0 x0 h x ∧
      (∀ t ≥ 0, 0 < x t ∧ h0 ≤ h t) ∧
      StrictMonoOn h (Ici 0) ∧
      ∀ h' x', IsGlobalNonAutonomousSol a r h0 x0 h' x' →
        ∀ t ≥ 0, h' t = h t ∧ x' t = x t := by
  obtain ⟨_, amax, ha_bnd, _, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  obtain ⟨rmin, rmax, hr_bnd, _, _⟩ := periodic_continuous_bounds hT hr_cont hr_per
  have ha_abs : ∀ t, |a t| ≤ max amax 0 := fun t ↦
    abs_le.mpr ⟨by linarith [ha_pos t, le_max_right amax 0],
      le_trans (ha_bnd t).2 (le_max_left _ _)⟩
  have hr_abs : ∀ t, |r t| ≤ max |rmin| |rmax| := fun t ↦
    abs_le.mpr ⟨by linarith [neg_abs_le rmin, le_max_left |rmin| |rmax|, (hr_bnd t).1],
      le_trans (hr_bnd t).2 (le_trans (le_abs_self rmax) (le_max_right _ _))⟩
  choose Y hY using fun n : ℕ ↦ nonaut_exists_on_N hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 n
  let Y_glob : ℝ → ℝ × ℝ := fun t ↦ Y ⌊max 0 t⌋₊ t
  have h_agree : ∀ n : ℕ, EqOn Y_glob (Y n) (Ico 0 ((n : ℝ) + 1)) := fun n t ht ↦ by
    let k : ℕ := ⌊max 0 t⌋₊
    have hk_lt : t < (k : ℝ) + 1 := by
      have hfl := Nat.lt_floor_add_one (max 0 t); linarith [le_max_right 0 t]
    rcases le_or_gt k n with hkn | hnk
    · exact nonaut_ode_unique_on ha_abs hr_abs (hY k) ((hY n).mono (by positivity) (by gcongr))
        ⟨ht.1, hk_lt⟩
    · exact (nonaut_ode_unique_on ha_abs hr_abs (hY n)
        ((hY k).mono (by positivity) (by gcongr)) ht).symm
  have hglob_ode : IsGlobalODESolOn (nonautRhs a r) 0 (h0, x0) Y_glob := by
    rw [isGlobalODESolOn_def]
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨_, hY0, _, _⟩ := (isODESolOn_def (nonautRhs a r) 0 (h0, x0) (Y 0) ((0 : ℕ) + 1)).mp
        (hY 0)
      rw [h_agree 0 ⟨le_rfl, by simp⟩, hY0]
    · intro t ht
      let n : ℕ := ⌊max 0 t⌋₊
      have hn : t < (n : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one (max 0 t); linarith [le_max_right 0 t]
      obtain ⟨_, _, hc_n, _⟩ := (isODESolOn_def (nonautRhs a r) 0 (h0, x0) (Y n) ((n : ℝ) + 1)).mp
        (hY n)
      have hnhds : Ico 0 ((n : ℝ) + 1) ∈ nhdsWithin t (Ici 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio ((n : ℝ) + 1), isOpen_Iio, hn, fun _ hu ↦ ⟨hu.2, hu.1⟩⟩
      have hev : Y_glob =ᶠ[nhdsWithin t (Ici 0)] Y n := by
        rw [EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨Ico 0 ((n : ℝ) + 1), hnhds, h_agree n⟩
      exact ((hc_n t ⟨ht, hn⟩).mono_of_mem_nhdsWithin hnhds).congr_of_eventuallyEq hev
        (h_agree n ⟨ht, hn⟩)
    · intro t ht
      let n : ℕ := ⌊max 0 t⌋₊
      have hn : t < (n : ℝ) + 1 := by
        have hfl := Nat.lt_floor_add_one (max 0 t); linarith [le_max_right 0 t]
      obtain ⟨_, _, _, hd_n⟩ := (isODESolOn_def (nonautRhs a r) 0 (h0, x0) (Y n) ((n : ℝ) + 1)).mp
        (hY n)
      have hnhds : Ico 0 ((n : ℝ) + 1) ∈ nhdsWithin t (Ici 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio ((n : ℝ) + 1), isOpen_Iio, hn, fun _ hu ↦ ⟨hu.2, hu.1⟩⟩
      have hev : Y_glob =ᶠ[nhdsWithin t (Ici 0)] Y n := by
        rw [EventuallyEq, Filter.eventually_iff_exists_mem]
        exact ⟨Ico 0 ((n : ℝ) + 1), hnhds, h_agree n⟩
      have hd := (hd_n t ⟨ht, hn⟩).congr_of_eventuallyEq hev (h_agree n ⟨ht, hn⟩)
      rwa [← h_agree n ⟨ht, hn⟩] at hd
  let h : ℝ → ℝ := fun t ↦ (Y_glob t).1
  let x : ℝ → ℝ := fun t ↦ (Y_glob t).2
  have hY_eq : (fun t ↦ (h t, x t)) = Y_glob := funext fun t ↦ Prod.eta (Y_glob t)
  have hglob : IsGlobalNonAutonomousSol a r h0 x0 h x :=
    (isGlobalNonAutonomousSol_iff_isGlobalODESolOn a r h0 x0 h x).mpr (hY_eq ▸ hglob_ode)
  obtain ⟨hpos_ge, hh_smono⟩ := nonaut_global_pos_mono hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hglob
  refine ⟨h, x, hglob, hpos_ge, hh_smono, fun h' x' hsol' t ht ↦ ?_⟩
  have h1 := (isNonAutonomousSol_iff_isODESolOn a r h0 x0 h' x' (t + 1)).mp
    (hsol'.toIsNonAutonomousSol (by linarith))
  have h2 := (isNonAutonomousSol_iff_isODESolOn a r h0 x0 h x (t + 1)).mp
    (hglob.toIsNonAutonomousSol (by linarith))
  exact Prod.ext_iff.mp (nonaut_ode_unique_on ha_abs hr_abs h1 h2 ⟨ht, by linarith⟩)

/-! ### Unconditional Extinction and Cumulative Limit Above $\bar{r}$ -/

/-- Unconditional asymptotic behavior of global solutions to `am1` (`sn-article.tex:724-750`):
for every continuous $T$-periodic pair $(a, r)$ with strictly positive $a$, $h_0 \ge 0$, and
$x_0 > 0$, $h(t)$ converges monotonically to a finite limit $H_\infty > \bar{r} =
\frac{1}{T}\int_0^T r(s)\,ds$, and $x(t)$ decays exponentially to $0$ as $t \to \infty$. -/
theorem nonautonomous_eventual_extinction {a r h x : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t)
    (hh0 : 0 ≤ h0) (hx0 : 0 < x0)
    (hsol : IsGlobalNonAutonomousSol a r h0 x0 h x) :
    let rbar := (1 / T) * ∫ s in (0 : ℝ)..T, r s
    (∃ Hinf : ℝ, rbar < Hinf ∧ Tendsto h atTop (𝓝 Hinf)) ∧
    (∃ Tstar > 0, ∃ η > 0, ∀ t ≥ Tstar, rbar + η ≤ h t) ∧
    (∃ C > 0, ∃ η > 0, ∀ t ≥ 0, x t ≤ C * Real.exp (-η * t)) ∧
    Tendsto x atTop (𝓝 0) := by
  let rbar : ℝ := (1 / T) * ∫ s in (0 : ℝ)..T, r s
  change (∃ Hinf : ℝ, rbar < Hinf ∧ Tendsto h atTop (𝓝 Hinf)) ∧
    (∃ Tstar > 0, ∃ η > 0, ∀ t ≥ Tstar, rbar + η ≤ h t) ∧
    (∃ C > 0, ∃ η > 0, ∀ t ≥ 0, x t ≤ C * Real.exp (-η * t)) ∧
    Tendsto x atTop (𝓝 0)
  obtain ⟨hh0_eq, hx0_eq, hch, hcx, _⟩ := (isGlobalNonAutonomousSol_def a r h0 x0 h x).mp hsol
  obtain ⟨amin, amax, ha_bnd, ha_min_pos, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  have hamin_pos : 0 < amin := ha_min_pos ha_pos
  have hamax_nn : 0 ≤ amax := le_trans (le_of_lt (ha_pos 0)) (ha_bnd 0).2
  obtain ⟨hpos, hsmono⟩ := nonaut_global_pos_mono hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hsol
  let R : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, (r s - rbar)
  have hR_zero : R 0 = 0 := intervalIntegral.integral_same
  have hR_deriv : ∀ t : ℝ, HasDerivAt R (r t - rbar) t := fun t ↦
    let hc : Continuous (fun s ↦ r s - rbar) := hr_cont.sub continuous_const
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (𝓝 t)) hc.continuousAt
  have hR_cont : Continuous R := continuous_iff_continuousAt.mpr fun t ↦ (hR_deriv t).continuousAt
  have hR_per : Function.Periodic R T := fun t ↦ by
    have hc : Continuous (fun s ↦ r s - rbar) := hr_cont.sub continuous_const
    have hper_diff : Function.Periodic (fun s ↦ r s - rbar) T := fun s ↦ by simp [hr_per s]
    have hsplit : R (t + T) - R t = ∫ s in t..t + T, (r s - rbar) := by
      dsimp only [R]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable (μ := volume) 0 t)
        (hc.intervalIntegrable (μ := volume) t (t + T))]
    have hint0 : ∫ s in t..t + T, (r s - rbar) = 0 := by
      rw [hper_diff.intervalIntegral_add_eq t 0, zero_add,
        intervalIntegral.integral_sub (hr_cont.intervalIntegrable 0 T) intervalIntegrable_const]
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      dsimp only [rbar]; field_simp [ne_of_gt hT]; ring
    linarith
  obtain ⟨Rmin, Rmax, hR_bnd, _, _⟩ := periodic_continuous_bounds hT hR_cont hR_per
  let M_R : ℝ := max (-Rmin) Rmax
  have hR_abs : ∀ t : ℝ, -M_R ≤ R t ∧ R t ≤ M_R := fun t ↦
    ⟨by linarith [(hR_bnd t).1, le_max_left (-Rmin) Rmax], le_trans (hR_bnd t).2 (le_max_right _ _)⟩
  let u : ℝ → ℝ := fun t ↦ x t * Real.exp (-R t)
  have hu_pos : ∀ t ≥ 0, 0 < u t := fun t ht ↦ mul_pos (hpos t ht).1 (Real.exp_pos _)
  have hu_cont : ContinuousOn u (Ici 0) := hcx.mul hR_cont.neg.rexp.continuousOn
  have hu_deriv : ∀ t > 0, HasDerivAt u ((rbar - h t) * u t) t := fun t ht ↦ by
    have dexp : HasDerivAt (fun s ↦ Real.exp (-R s)) (-(r t - rbar) * Real.exp (-R t)) t := by
      simpa [mul_comm] using (hR_deriv t).neg.exp
    convert (hsol.hasDerivAt_of_pos ht).2.mul dexp using 1
    dsimp only [u]; ring
  have hex_gt : ∃ Tstar > 0, rbar < h Tstar := by
    by_contra hle; push Not at hle
    have hu_mono : MonotoneOn u (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t ↦ (rbar - h t) * u t)
        hu_cont (fun t ht ↦ by rw [interior_Ici] at ht; exact (hu_deriv t ht).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact mul_nonneg (sub_nonneg.mpr (hle t ht)) (le_of_lt (hu_pos t (le_of_lt ht))))
    have hx_lb : ∀ t ≥ 0, x0 * Real.exp (-M_R) ≤ x t := fun t ht ↦ by
      have h0t := hu_mono self_mem_Ici ht ht
      dsimp only [u] at h0t
      rw [hR_zero, neg_zero, Real.exp_zero, mul_one, hx0_eq] at h0t
      calc x0 * Real.exp (-M_R) ≤ x0 * Real.exp (R t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hR_abs t).1) (le_of_lt hx0)
        _ ≤ x t * Real.exp (-R t) * Real.exp (R t) :=
            mul_le_mul_of_nonneg_right h0t (le_of_lt (Real.exp_pos _))
        _ = x t := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    let c₀ : ℝ := amin * (x0 * Real.exp (-M_R))
    have hc₀ : 0 < c₀ := mul_pos hamin_pos (mul_pos hx0 (Real.exp_pos _))
    have hh_lin : MonotoneOn (fun t ↦ h t - c₀ * t) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun t ↦ a t * x t - c₀)
        (hch.sub (continuousOn_const.mul continuousOn_id))
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          have dlin : HasDerivAt (fun y : ℝ ↦ c₀ * y) c₀ t := by
            simpa using (hasDerivAt_id t).const_mul c₀
          exact ((hsol.hasDerivAt_of_pos ht).1.fun_sub dlin).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          have := mul_le_mul (ha_bnd t).1 (hx_lb t (le_of_lt ht)) (by positivity)
            (le_of_lt (ha_pos t))
          linarith)
    let t_big : ℝ := max (rbar - h0 + 1) 1 / c₀
    have ht_big : 0 < t_big := by
      have : 0 < max (rbar - h0 + 1) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
      positivity
    have h0t := hh_lin self_mem_Ici (le_of_lt ht_big) (le_of_lt ht_big)
    dsimp only at h0t
    rw [mul_zero, sub_zero, hh0_eq] at h0t
    have hmul_eq : c₀ * t_big = max (rbar - h0 + 1) 1 := by
      dsimp [t_big]; field_simp [ne_of_gt hc₀]
    exact absurd (by linarith [le_max_left (rbar - h0 + 1) 1] : rbar < h t_big)
      (not_lt_of_ge (hle t_big ht_big))
  obtain ⟨Tstar, hTstar, hTstar_gt⟩ := hex_gt
  let η : ℝ := h Tstar - rbar
  have hη : 0 < η := sub_pos.mpr hTstar_gt
  have hh_lower : ∀ t ≥ Tstar, rbar + η ≤ h t := fun t ht ↦ by
    have := hsmono.monotoneOn (le_of_lt hTstar) (le_trans (le_of_lt hTstar) ht) ht
    dsimp [η]; linarith
  let w : ℝ → ℝ := fun t ↦ u t * Real.exp (η * t)
  have hw_anti : AntitoneOn w (Ici Tstar) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici Tstar)
      (f' := fun t ↦ (rbar - h t + η) * u t * Real.exp (η * t))
      ((hu_cont.mono (Ici_subset_Ici.mpr (le_of_lt hTstar))).mul
        (continuous_const.mul continuous_id).rexp.continuousOn)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        convert ((hu_deriv t (lt_trans hTstar ht)).mul (hasDerivAt_exp_mul η t)).hasDerivWithinAt
          using 1
        ring)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hfac : rbar - h t + η ≤ 0 := by linarith [hh_lower t (le_of_lt ht)]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hfac
          (le_of_lt (hu_pos t (le_trans (le_of_lt hTstar) (le_of_lt ht)))))
          (le_of_lt (Real.exp_pos _)))
  obtain ⟨t_c, _, ht_c_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr (le_of_lt hTstar)⟩
    ((hcx.mono Icc_subset_Ici_self).mul (continuous_const.mul continuous_id).rexp.continuousOn)
  let C : ℝ := max (max (x t_c * Real.exp (η * t_c)) (w Tstar * Real.exp M_R)) 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hx_exp : ∀ t ≥ 0, x t ≤ C * Real.exp (-η * t) := fun t ht ↦ by
    have hmul : x t * Real.exp (η * t) ≤ C := by
      rcases le_or_gt t Tstar with hle | hlt
      · exact le_trans (ht_c_max ⟨ht, hle⟩) (le_trans (le_max_left _ _) (le_max_left _ _))
      · have hwt : w t ≤ w Tstar := hw_anti self_mem_Ici (le_of_lt hlt) (le_of_lt hlt)
        have hxt_eq : x t * Real.exp (η * t) = w t * Real.exp (R t) := by
          dsimp [w, u]
          calc x t * Real.exp (η * t)
              = x t * (Real.exp (-R t) * Real.exp (R t)) * Real.exp (η * t) := by
                rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ = x t * Real.exp (-R t) * Real.exp (η * t) * Real.exp (R t) := by ring
        rw [hxt_eq]
        have hwt_nn : 0 ≤ w t :=
          mul_nonneg (le_of_lt (hu_pos t ht)) (le_of_lt (Real.exp_pos _))
        exact le_trans (mul_le_mul hwt (Real.exp_le_exp.mpr (hR_abs t).2)
          (le_of_lt (Real.exp_pos _)) (le_trans hwt_nn hwt))
          (le_trans (le_max_right _ _) (le_max_left _ _))
    calc x t = (x t * Real.exp (η * t)) * Real.exp (-η * t) := by
          rw [mul_assoc, ← Real.exp_add, show η * t + -η * t = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ C * Real.exp (-η * t) := mul_le_mul_of_nonneg_right hmul (le_of_lt (Real.exp_pos _))
  have hx_tend : Tendsto x atTop (𝓝 0) := by
    have hzero : Tendsto (fun t : ℝ ↦ C * Real.exp (-η * t)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hη))).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact le_of_lt (hpos t ht).1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hx_exp t ht
  let K_h : ℝ := amax * C / η
  have hv_anti : AntitoneOn (fun t ↦ h t + K_h * Real.exp (-η * t)) (Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun t ↦ a t * x t + K_h * (-η * Real.exp (-η * t)))
      (hch.add (continuousOn_const.mul (continuous_const.mul continuous_id).rexp.continuousOn))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact ((hsol.hasDerivAt_of_pos ht).1.add
          ((hasDerivAt_exp_mul (-η) t).const_mul K_h)).hasDerivWithinAt)
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        have hax := mul_le_mul (ha_bnd t).2 (hx_exp t (le_of_lt ht))
          (le_of_lt (hpos t (le_of_lt ht)).1) hamax_nn
        have hK_eq : K_h * (-η * Real.exp (-η * t)) = -(amax * (C * Real.exp (-η * t))) := by
          dsimp [K_h]; field_simp [ne_of_gt hη]
        linarith)
  have hh_bdd : BddAbove (h '' Ici 0) := ⟨h0 + K_h, by
    rintro y ⟨t, ht, rfl⟩
    have hvt := hv_anti self_mem_Ici ht ht
    dsimp only at hvt
    rw [hh0_eq, mul_zero, Real.exp_zero, mul_one] at hvt
    have hK_nn : 0 ≤ K_h := by positivity
    linarith [mul_nonneg hK_nn (le_of_lt (Real.exp_pos (-η * t)))]⟩
  let Hinf : ℝ := sSup (h '' Ici 0)
  have hHinf_gt : rbar < Hinf := by
    have hT1_mem : Tstar + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [hTstar])
    have hh_lt : h Tstar < h (Tstar + 1) := hsmono (le_of_lt hTstar) hT1_mem (by linarith)
    exact lt_of_lt_of_le (lt_trans hTstar_gt hh_lt) (le_csSup hh_bdd ⟨Tstar + 1, hT1_mem, rfl⟩)
  have hh_tend : Tendsto h atTop (𝓝 Hinf) := by
    rw [tendsto_order]
    refine ⟨fun b hb ↦ ?_, fun c hc ↦ ?_⟩
    · have hne : (h '' Ici 0).Nonempty := ⟨h 0, 0, self_mem_Ici, rfl⟩
      obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hbt₀⟩ := exists_lt_of_lt_csSup hne hb
      filter_upwards [eventually_ge_atTop t₀] with t ht
      exact lt_of_lt_of_le hbt₀ (hsmono.monotoneOn ht₀ (le_trans ht₀ ht) ht)
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact lt_of_le_of_lt (le_csSup hh_bdd ⟨t, ht, rfl⟩) hc
  exact ⟨⟨Hinf, hHinf_gt, hh_tend⟩, ⟨Tstar, hTstar, η, hη, hh_lower⟩, ⟨C, hC, η, hη, hx_exp⟩,
    hx_tend⟩

/-! ### Formal Disproof of Literal Lemma `transient_proof` (ii) -/

private noncomputable def ceA (t : ℝ) : ℝ := 1 + (1 / 100) * Real.cos (100 * t)
private noncomputable def ceR (t : ℝ) : ℝ := 7 / 2 + 4 * Real.cos (100 * t) + Real.cos (200 * t)
private noncomputable def ceRInt (t : ℝ) : ℝ :=
  (4 / 100) * Real.sin (100 * t) + (1 / 200) * Real.sin (200 * t)

private lemma ceA_props :
    ContDiff ℝ ⊤ ceA ∧ Function.Periodic ceA (Real.pi / 50) ∧
      (∃ t₁ t₂, ceA t₁ ≠ ceA t₂) ∧
      (∀ t, 99 / 100 ≤ ceA t ∧ ceA t ≤ 101 / 100) := by
  refine ⟨contDiff_const.add (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))), fun t ↦ ?_, ⟨0, Real.pi / 100,
        ?_⟩,
    fun t ↦ ?_⟩
  · dsimp [ceA]
    rw [show 100 * (t + Real.pi / 50) = 100 * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · dsimp [ceA]
    rw [show (100 : ℝ) * 0 = 0 by ring, Real.cos_zero,
      show 100 * (Real.pi / 100) = Real.pi by ring, Real.cos_pi]
    norm_num
  · dsimp [ceA]
    constructor <;> linarith [Real.neg_one_le_cos (100 * t), Real.cos_le_one (100 * t)]

private lemma ceR_props :
    ContDiff ℝ ⊤ ceR ∧ Function.Periodic ceR (Real.pi / 50) ∧
      (∃ t₁ t₂, ceR t₁ ≠ ceR t₂) ∧
      (∀ t, 1 / 2 ≤ ceR t ∧ ceR t ≤ 17 / 2) ∧ ceR 0 = 17 / 2 := by
  have h1 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (100 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.cos (200 * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  refine ⟨(contDiff_const.add (contDiff_const.mul h1)).add h2, fun t ↦ ?_, ⟨0, Real.pi / 100, ?_⟩,
    fun t ↦ ?_, ?_⟩
  · dsimp [ceR]
    rw [show 100 * (t + Real.pi / 50) = 100 * t + 2 * Real.pi by ring, Real.cos_add_two_pi,
      show 200 * (t + Real.pi / 50) = (200 * t + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_two_pi]
  · dsimp [ceR]
    rw [show (100 : ℝ) * 0 = 0 by ring, show (200 : ℝ) * 0 = 0 by ring, Real.cos_zero,
      show 100 * (Real.pi / 100) = Real.pi by ring,
      show 200 * (Real.pi / 100) = 2 * Real.pi by ring, Real.cos_pi, Real.cos_two_pi]
    norm_num
  · dsimp [ceR]
    have hdbl : Real.cos (200 * t) = 2 * Real.cos (100 * t) ^ 2 - 1 := by
      rw [show 200 * t = 2 * (100 * t) by ring, Real.cos_two_mul]
    have hsq : 0 ≤ (Real.cos (100 * t) + 1) ^ 2 := sq_nonneg _
    constructor <;> nlinarith [Real.cos_le_one (100 * t), Real.cos_le_one (200 * t)]
  · dsimp [ceR]; simp only [mul_zero, Real.cos_zero]; norm_num

private lemma ceRInt_props :
    ceRInt 0 = 0 ∧ (∀ t, HasDerivAt ceRInt (ceR t - 7 / 2) t) ∧
      (∀ t, 10 / 11 ≤ Real.exp (ceRInt t) ∧ Real.exp (ceRInt t) ≤ 11 / 10) := by
  have hd : ∀ t, HasDerivAt ceRInt (ceR t - 7 / 2) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ (4 / 100) * Real.sin (100 * s))
        ((4 / 100) * (Real.cos (100 * t) * 100)) t :=
      ((Real.hasDerivAt_sin (100 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (100 : ℝ))).const_mul (4 / 100)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 200) * Real.sin (200 * s))
        ((1 / 200) * (Real.cos (200 * t) * 200)) t :=
      ((Real.hasDerivAt_sin (200 * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (200 : ℝ))).const_mul (1 / 200)
    change HasDerivAt (fun s : ℝ ↦ (4 / 100) * Real.sin (100 * s) +
      (1 / 200) * Real.sin (200 * s)) (ceR t - 7 / 2) t
    convert h1.add h2 using 1
    dsimp [ceR]; ring
  have hexp_le : ∀ y : ℝ, |y| ≤ 9 / 200 → Real.exp y ≤ 11 / 10 := fun y hy ↦ by
    rcases le_or_gt y 0 with hyn | hyp
    · exact le_trans (Real.exp_le_one_iff.mpr hyn) (by norm_num)
    · have hy1 : y < 1 := by linarith [le_abs_self y]
      have h1 := Real.exp_bound_div_one_sub_of_interval (le_of_lt hyp) hy1
      have h2 : 1 / (1 - y) ≤ 11 / 10 := by
        rw [div_le_div_iff₀ (sub_pos.mpr hy1) (by norm_num)]
        linarith [le_abs_self y]
      exact le_trans h1 h2
  refine ⟨by simp [ceRInt], hd, fun t ↦ ?_⟩
  have habs : |ceRInt t| ≤ 9 / 200 := by
    dsimp [ceRInt]
    have hs1 := Real.abs_sin_le_one (100 * t)
    have hs2 := Real.abs_sin_le_one (200 * t)
    have h4 : |(4 / 100 : ℝ)| = 4 / 100 := abs_of_pos (by norm_num)
    have h200 : |(1 / 200 : ℝ)| = 1 / 200 := abs_of_pos (by norm_num)
    calc |(4 / 100) * Real.sin (100 * t) + (1 / 200) * Real.sin (200 * t)|
        ≤ |(4 / 100) * Real.sin (100 * t)| + |(1 / 200) * Real.sin (200 * t)| := abs_add_le _ _
      _ = (4 / 100) * |Real.sin (100 * t)| + (1 / 200) * |Real.sin (200 * t)| := by
          rw [abs_mul, abs_mul, h4, h200]
      _ ≤ (4 / 100) * 1 + (1 / 200) * 1 := by gcongr
      _ = 9 / 200 := by norm_num
  have hneg_upper := hexp_le (-ceRInt t) (by rwa [abs_neg])
  rw [Real.exp_neg] at hneg_upper
  exact ⟨by simpa using inv_anti₀ (inv_pos.mpr (Real.exp_pos (ceRInt t))) hneg_upper,
    hexp_le (ceRInt t) habs⟩

private lemma ce_sol_h_lt_eight :
    ∃ h x : ℝ → ℝ, IsGlobalNonAutonomousSol ceA ceR 0 (1 / 2) h x ∧
      (∀ t ≥ 0, 0 < x t ∧ h t < 8) := by
  obtain ⟨ha_cd, ha_per, _, ha_bnd⟩ := ceA_props
  obtain ⟨hr_cd, hr_per, _, hr_bnd, _⟩ := ceR_props
  obtain ⟨hR0, hR_deriv, hR_exp⟩ := ceRInt_props
  obtain ⟨h, x, hglob, hpos_ge, hh_smono, _⟩ := nonautonomous_global_existence_unique
    (T := Real.pi / 50) (h0 := 0) (x0 := 1 / 2) (by positivity)
    ha_cd.continuous hr_cd.continuous ha_per hr_per
    (fun t ↦ by linarith [(ha_bnd t).1]) le_rfl (by norm_num)
  obtain ⟨hh0_eq, hx0_eq, hch, hcx, _⟩ :=
    (isGlobalNonAutonomousSol_def ceA ceR 0 (1 / 2) h x).mp hglob
  refine ⟨h, x, hglob, fun t ht ↦ ⟨(hpos_ge t ht).1, ?_⟩⟩
  rcases le_or_gt (h t) (7 / 2) with hle | hgt
  · linarith
  · let u : ℝ → ℝ := fun s ↦ x s * Real.exp (-ceRInt s)
    have hu_pos : ∀ s ≥ 0, 0 < u s := fun s hs ↦ mul_pos (hpos_ge s hs).1 (Real.exp_pos _)
    have hR_cont : Continuous ceRInt :=
      continuous_iff_continuousAt.mpr fun s ↦ (hR_deriv s).continuousAt
    have hu_cont : ContinuousOn u (Ici 0) := hcx.mul hR_cont.neg.rexp.continuousOn
    have hu_deriv : ∀ s > 0, HasDerivAt u ((7 / 2 - h s) * u s) s := fun s hs ↦ by
      have dexp : HasDerivAt (fun z ↦ Real.exp (-ceRInt z))
          (-(ceR s - 7 / 2) * Real.exp (-ceRInt s)) s := by
        simpa [mul_comm] using (hR_deriv s).neg.exp
      convert (hglob.hasDerivAt_of_pos hs).2.mul dexp using 1
      dsimp only [u]; ring
    have hg_bnd : ∀ s, 9 / 10 ≤ ceA s * Real.exp (ceRInt s) ∧
        ceA s * Real.exp (ceRInt s) ≤ 6 / 5 := fun s ↦
      ⟨by calc (9 / 10 : ℝ) = (99 / 100) * (10 / 11) := by norm_num
          _ ≤ ceA s * Real.exp (ceRInt s) :=
            mul_le_mul (ha_bnd s).1 (hR_exp s).1 (by norm_num) (by linarith [(ha_bnd s).1]),
       by calc ceA s * Real.exp (ceRInt s) ≤ (101 / 100) * (11 / 10) :=
            mul_le_mul (ha_bnd s).2 (hR_exp s).2 (le_of_lt (Real.exp_pos _)) (by norm_num)
          _ ≤ 6 / 5 := by norm_num⟩
    let S : Set ℝ := {s ∈ Icc 0 t | 7 / 2 ≤ h s}
    have hS_closed : IsClosed S :=
      (hch.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ : ℝ := sInf S
    have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem ⟨t, ⟨⟨ht, le_rfl⟩, le_of_lt hgt⟩⟩ hS_bdd
    have ht₁_pos : 0 < t₁ := by
      rcases eq_or_lt_of_le ht₁_mem.1.1 with heq | hlt
      · exfalso; have h0 := heq ▸ ht₁_mem.2; rw [hh0_eq] at h0; linarith
      · exact hlt
    have ht₁_eq : h t₁ = 7 / 2 := by
      have hcont_t : ContinuousWithinAt h (Iio t₁) t₁ :=
        (hch t₁ ht₁_mem.1.1).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, ht₁_pos, fun _ hs ↦ le_of_lt hs.1⟩)
      have hle_t₁ : h t₁ ≤ 7 / 2 := by
        have : (nhdsWithin t₁ (Iio t₁)).NeBot := nhdsWithin_Iio_neBot (le_rfl : t₁ ≤ t₁)
        refine le_of_tendsto hcont_t ?_
        filter_upwards [Ioo_mem_nhdsLT ht₁_pos] with s hs
        by_contra hnot; push Not at hnot
        exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨le_of_lt hs.1,
          le_trans (le_of_lt hs.2) ht₁_mem.1.2⟩, le_of_lt hnot⟩) hs.2
      exact le_antisymm hle_t₁ ht₁_mem.2
    have ht₁_lt : t₁ < t := by
      rcases eq_or_lt_of_le ht₁_mem.1.2 with heq | hlt
      · exfalso; rw [← heq] at hgt; linarith
      · exact hlt
    let E₁ : ℝ → ℝ := fun s ↦ u s + (5 / 9) * (7 / 2 - h s) ^ 2
    have hE₁_anti : AntitoneOn E₁ (Icc 0 t₁) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t₁)
        (f' := fun s ↦ (7 / 2 - h s) * u s * (1 - (10 / 9) * (ceA s * Real.exp (ceRInt s))))
        ((hu_cont.mono Icc_subset_Ici_self).add
          (continuousOn_const.mul ((continuousOn_const.sub (hch.mono Icc_subset_Ici_self)).pow 2)))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have dh := (hglob.hasDerivAt_of_pos hs.1).1
          have dsub1 : HasDerivAt (fun z ↦ 7 / 2 - h z) (-(ceA s * x s)) s := by
            simpa using (hasDerivAt_const s (7 / 2 : ℝ)).fun_sub dh
          have dsub : HasDerivAt (fun z ↦ (7 / 2 - h z) ^ 2)
              (2 * (7 / 2 - h s) * (-(ceA s * x s))) s := by
            convert dsub1.fun_mul dsub1 using 1
            · ext z; exact sq _
            · ring
          have hx_eq : x s = u s * Real.exp (ceRInt s) := by
            dsimp [u]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          convert ((hu_deriv s hs.1).fun_add (dsub.const_mul (5 / 9))).hasDerivWithinAt using 1
          rw [hx_eq]; ring)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_le : h s ≤ 7 / 2 := by
            linarith [hh_smono.monotoneOn (le_of_lt hs.1) ht₁_mem.1.1 (le_of_lt hs.2), ht₁_eq]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sub_nonneg.mpr hs_le) (le_of_lt (hu_pos s (le_of_lt hs.1))))
            (by linarith [(hg_bnd s).1]))
    have hu_t₁ : u t₁ < 8 := by
      have h0t₁ := hE₁_anti (left_mem_Icc.mpr (le_of_lt ht₁_pos))
        (right_mem_Icc.mpr (le_of_lt ht₁_pos)) (le_of_lt ht₁_pos)
      dsimp only [E₁] at h0t₁
      rw [ht₁_eq, sub_self, zero_pow two_ne_zero, mul_zero, add_zero, hh0_eq] at h0t₁
      have hu0 : u 0 = 1 / 2 := by
        dsimp [u]; rw [hx0_eq, hR0, neg_zero, Real.exp_zero, mul_one]
      rw [hu0] at h0t₁
      linarith
    let E₂ : ℝ → ℝ := fun s ↦ u s + (5 / 12) * (h s - 7 / 2) ^ 2
    have hE₂_anti : AntitoneOn E₂ (Icc t₁ t) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₁ t)
        (f' := fun s ↦ (h s - 7 / 2) * u s * ((5 / 6) * (ceA s * Real.exp (ceRInt s)) - 1))
        ((hu_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (le_of_lt ht₁_pos)))).add
          (continuousOn_const.mul (((hch.mono (Icc_subset_Ici_self.trans
            (Ici_subset_Ici.mpr (le_of_lt ht₁_pos)))).sub continuousOn_const).pow 2)))
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_pos : 0 < s := lt_trans ht₁_pos hs.1
          have dh := (hglob.hasDerivAt_of_pos hs_pos).1
          have dsub1 : HasDerivAt (fun z ↦ h z - 7 / 2) (ceA s * x s) s := by
            simpa using dh.fun_sub (hasDerivAt_const s (7 / 2 : ℝ))
          have dsub : HasDerivAt (fun z ↦ (h z - 7 / 2) ^ 2)
              (2 * (h s - 7 / 2) * (ceA s * x s)) s := by
            convert dsub1.fun_mul dsub1 using 1
            · ext z; exact sq _
            · ring
          have hx_eq : x s = u s * Real.exp (ceRInt s) := by
            dsimp [u]; rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
          convert ((hu_deriv s hs_pos).fun_add (dsub.const_mul (5 / 12))).hasDerivWithinAt using 1
          rw [hx_eq]; ring)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hs_pos : 0 < s := lt_trans ht₁_pos hs.1
          have hs_ge : 7 / 2 ≤ h s := by
            linarith [hh_smono.monotoneOn ht₁_mem.1.1 (le_of_lt hs_pos) (le_of_lt hs.1), ht₁_eq]
          exact mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (sub_nonneg.mpr hs_ge) (le_of_lt (hu_pos s (le_of_lt hs_pos))))
            (by linarith [(hg_bnd s).2]))
    have hE₂_le := hE₂_anti (left_mem_Icc.mpr (le_of_lt ht₁_lt))
      (right_mem_Icc.mpr (le_of_lt ht₁_lt)) (le_of_lt ht₁_lt)
    dsimp only [E₂] at hE₂_le
    rw [ht₁_eq, sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at hE₂_le
    have hsq_lt : (h t - 7 / 2) ^ 2 < (9 / 2) ^ 2 := by nlinarith [hu_pos t ht]
    have hdiff_lt : h t - 7 / 2 < 9 / 2 := by nlinarith
    linarith

/-- **Formal disproof of literal Lemma `transient_proof` (ii) (`sn-article.tex:724-750`)**:
even when $a, r \in C^\infty$ are strictly positive, non-constant, and $T$-periodic and
$h(0) = 0$, $x(0) > 0$, it is false in general that $h(t) > \sup r$ for all sufficiently large
$t$. -/
theorem nonautonomous_exceeds_sup_r_false :
    ¬ (∀ (a r : ℝ → ℝ) (T x0 : ℝ),
      0 < T → ContDiff ℝ ⊤ a → ContDiff ℝ ⊤ r →
      Function.Periodic a T → Function.Periodic r T →
      (∃ t₁ t₂, a t₁ ≠ a t₂) → (∃ t₁ t₂, r t₁ ≠ r t₂) →
      (∀ t, 0 < a t) → (∀ t, 0 < r t) → 0 < x0 →
      ∀ h x : ℝ → ℝ, IsGlobalNonAutonomousSol a r 0 x0 h x →
        ∃ Tstar > 0, ∀ t > Tstar, sSup (Set.range r) < h t) := by
  intro hclaim
  obtain ⟨ha_cd, ha_per, ha_nc, ha_bnd⟩ := ceA_props
  obtain ⟨hr_cd, hr_per, hr_nc, hr_bnd, hr0⟩ := ceR_props
  obtain ⟨h, x, hglob, hbnd⟩ := ce_sol_h_lt_eight
  obtain ⟨Tstar, hTstar, hgt⟩ := hclaim ceA ceR (Real.pi / 50) (1 / 2) (by positivity)
    ha_cd hr_cd ha_per hr_per ha_nc hr_nc (fun t ↦ by linarith [(ha_bnd t).1])
    (fun t ↦ by linarith [(hr_bnd t).1]) (by norm_num) h x hglob
  have hsup : 17 / 2 ≤ sSup (Set.range ceR) := by
    rw [← hr0]
    exact le_csSup ⟨17 / 2, by rintro _ ⟨s, rfl⟩; exact (hr_bnd s).2⟩ ⟨0, rfl⟩
  linarith [hgt (Tstar + 1) (by linarith), (hbnd (Tstar + 1) (by linarith)).2]

/-- **Formal disproof of literal Lemma `transient_proof` (ii) derivative sign claim
(`sn-article.tex:728-731`)**: under the exact same smooth, strictly positive, non-constant
$T$-periodic hypotheses with $h(0) = 0$ and $x(0) > 0$, it is false in general that
$(r(t) - h(t)) x(t) < 0$ for all sufficiently large $t$. -/
theorem nonautonomous_eventually_neg_deriv_false :
    ¬ (∀ (a r : ℝ → ℝ) (T x0 : ℝ),
      0 < T → ContDiff ℝ ⊤ a → ContDiff ℝ ⊤ r →
      Function.Periodic a T → Function.Periodic r T →
      (∃ t₁ t₂, a t₁ ≠ a t₂) → (∃ t₁ t₂, r t₁ ≠ r t₂) →
      (∀ t, 0 < a t) → (∀ t, 0 < r t) → 0 < x0 →
      ∀ h x : ℝ → ℝ, IsGlobalNonAutonomousSol a r 0 x0 h x →
        ∃ Tstar > 0, ∀ t > Tstar, (r t - h t) * x t < 0) := by
  intro hclaim
  obtain ⟨ha_cd, ha_per, ha_nc, ha_bnd⟩ := ceA_props
  obtain ⟨hr_cd, hr_per, hr_nc, hr_bnd, hr0⟩ := ceR_props
  obtain ⟨h, x, hglob, hbnd⟩ := ce_sol_h_lt_eight
  obtain ⟨Tstar, hTstar, hneg⟩ := hclaim ceA ceR (Real.pi / 50) (1 / 2) (by positivity)
    ha_cd hr_cd ha_per hr_per ha_nc hr_nc (fun t ↦ by linarith [(ha_bnd t).1])
    (fun t ↦ by linarith [(hr_bnd t).1]) (by norm_num) h x hglob
  obtain ⟨k, hk⟩ := exists_nat_gt (Tstar / (Real.pi / 50))
  let t_k : ℝ := (k : ℝ) * (Real.pi / 50)
  have htk_gt : Tstar < t_k := (div_lt_iff₀ (by positivity : (0 : ℝ) < Real.pi / 50)).mp hk
  have htk_nn : 0 ≤ t_k := le_of_lt (lt_trans hTstar htk_gt)
  have hr_tk : ceR t_k = 17 / 2 := by
    have hper_k := hr_per.nat_mul k 0
    rw [show 0 + (k : ℝ) * (Real.pi / 50) = t_k by ring] at hper_k
    exact hper_k.trans hr0
  have hpos_prod : 0 < (ceR t_k - h t_k) * x t_k :=
    mul_pos (by linarith [(hbnd t_k htk_nn).2]) (hbnd t_k htk_nn).1
  linarith [hneg t_k htk_gt]

/-! ### Sharp Repairs of Lemma `transient_proof` -/

/-- **Sharp repair 1 (Eventual monotone decay once $h(T^*) > \sup r$)**: whenever a global
solution of `am1` satisfies $h(T^*) > \sup_{t} r(t)$ at some $T^* \ge 0$, it remains strictly
above $\sup r$ for all $t \ge T^*$, $x$ is strictly decreasing on $[T^*, \infty)$, and
$x(t) \to 0$ as $t \to \infty$. -/
theorem nonautonomous_monotone_decay_of_gt_sup_r {a r h x : ℝ → ℝ} {T h0 x0 Tstar : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t)
    (hh0 : 0 ≤ h0) (hx0 : 0 < x0)
    (hsol : IsGlobalNonAutonomousSol a r h0 x0 h x)
    (hTstar : 0 ≤ Tstar) (hgt : sSup (Set.range r) < h Tstar) :
    (∀ t ≥ Tstar, sSup (Set.range r) < h t ∧ (r t - h t) * x t < 0) ∧
      StrictAntiOn x (Ici Tstar) ∧ Tendsto x atTop (𝓝 0) := by
  obtain ⟨_, _, _, _, hr_bdd⟩ := periodic_continuous_bounds hT hr_cont hr_per
  obtain ⟨_, _, _, hcx, _⟩ := (isGlobalNonAutonomousSol_def a r h0 x0 h x).mp hsol
  obtain ⟨hpos, hsmono⟩ := nonaut_global_pos_mono hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hsol
  have hall : ∀ t ≥ Tstar, sSup (Set.range r) < h t ∧ (r t - h t) * x t < 0 := fun t ht ↦ by
    have hh_t : sSup (Set.range r) < h t :=
      lt_of_lt_of_le hgt (hsmono.monotoneOn hTstar (le_trans hTstar ht) ht)
    have hr_le : r t ≤ sSup (Set.range r) := le_csSup hr_bdd ⟨t, rfl⟩
    exact ⟨hh_t, mul_neg_of_neg_of_pos (by linarith) (hpos t (le_trans hTstar ht)).1⟩
  have hanti : StrictAntiOn x (Ici Tstar) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici Tstar) (f' := fun t ↦ (r t - h t) * x t)
      (hcx.mono (Ici_subset_Ici.mpr hTstar))
      (fun t ht ↦ by
        rw [interior_Ici] at ht
        exact (hsol.hasDerivAt_of_pos (lt_of_le_of_lt hTstar ht)).2.hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hall t (le_of_lt ht)).2)
  exact ⟨hall, hanti, (nonautonomous_eventual_extinction hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hsol).2.2.2⟩

/-- **Sharp repair 2 (Large initial population forces $h(t) > \sup r$)**: for any continuous
strictly positive $T$-periodic parameters $a, r$, there exists $X_0 > 0$ such that for all
$h_0 \ge 0$ and $x_0 \ge X_0$, $h(t)$ strictly exceeds $\sup r$ for all $t \ge T^*$ and
$(r(t) - h(t)) x(t) < 0$ for all $t \ge T^*$. -/
theorem nonautonomous_exceeds_sup_r_of_large_init {a r : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hr_pos : ∀ t, 0 < r t) :
    ∃ X0 > 0, ∀ h0 x0, 0 ≤ h0 → X0 ≤ x0 →
      ∀ h x : ℝ → ℝ, IsGlobalNonAutonomousSol a r h0 x0 h x →
        ∃ Tstar > 0, ∀ t ≥ Tstar, sSup (Set.range r) < h t ∧ (r t - h t) * x t < 0 := by
  obtain ⟨amin, _, ha_bnd, ha_min_pos, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  obtain ⟨_, rmax, hr_bnd, _, _⟩ := periodic_continuous_bounds hT hr_cont hr_per
  have hamin_pos : 0 < amin := ha_min_pos ha_pos
  have hrmax_pos : 0 < rmax := lt_of_lt_of_le (hr_pos 0) (hr_bnd 0).2
  let X0 : ℝ := (rmax + 1) * Real.exp rmax / amin
  have hX0 : 0 < X0 := by positivity
  refine ⟨X0, hX0, fun h0 x0 hh0 hx0_ge h x hsol ↦ ?_⟩
  have hx0 : 0 < x0 := lt_of_lt_of_le hX0 hx0_ge
  obtain ⟨hh0_eq, hx0_eq, hch, hcx, _⟩ := (isGlobalNonAutonomousSol_def a r h0 x0 h x).mp hsol
  obtain ⟨hpos, hsmono⟩ := nonaut_global_pos_mono hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hsol
  have hsup_le : sSup (Set.range r) ≤ rmax :=
    csSup_le ⟨r 0, 0, rfl⟩ (by rintro _ ⟨t, rfl⟩; exact (hr_bnd t).2)
  have hh1_gt : rmax < h 1 := by
    by_contra hle; push Not at hle
    let w : ℝ → ℝ := fun t ↦ x t * Real.exp (rmax * t)
    have hw_mono : MonotoneOn w (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (f' := fun t ↦ (r t - h t + rmax) * x t * Real.exp (rmax * t))
        ((hcx.mono Icc_subset_Ici_self).mul (continuous_const.mul continuous_id).rexp.continuousOn)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          convert ((hsol.hasDerivAt_of_pos ht.1).2.mul (hasDerivAt_exp_mul rmax t)).hasDerivWithinAt
            using 1
          ring)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have hh_t : h t ≤ rmax :=
            le_trans (hsmono.monotoneOn (le_of_lt ht.1) zero_le_one (le_of_lt ht.2)) hle
          exact mul_nonneg (mul_nonneg (by linarith [hr_pos t])
            (le_of_lt (hpos t (le_of_lt ht.1)).1)) (le_of_lt (Real.exp_pos _)))
    have hx_lb : ∀ t ∈ Icc (0 : ℝ) 1, x0 * Real.exp (-rmax) ≤ x t := fun t ht ↦ by
      have h0t := hw_mono (left_mem_Icc.mpr zero_le_one) ht ht.1
      dsimp only [w] at h0t
      rw [mul_zero, Real.exp_zero, mul_one, hx0_eq] at h0t
      calc x0 * Real.exp (-rmax) ≤ x0 * Real.exp (-rmax * t) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [ht.2, hrmax_pos]))
              (le_of_lt hx0)
        _ ≤ (x t * Real.exp (rmax * t)) * Real.exp (-rmax * t) :=
            mul_le_mul_of_nonneg_right h0t (le_of_lt (Real.exp_pos _))
        _ = x t := by
            rw [mul_assoc, ← Real.exp_add, show rmax * t + -rmax * t = 0 by ring,
              Real.exp_zero, mul_one]
    let c₀ : ℝ := amin * (x0 * Real.exp (-rmax))
    have hh_lin : MonotoneOn (fun t ↦ h t - c₀ * t) (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) (f' := fun t ↦ a t * x t - c₀)
        ((hch.mono Icc_subset_Ici_self).sub (continuousOn_const.mul continuousOn_id))
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have dlin : HasDerivAt (fun y : ℝ ↦ c₀ * y) c₀ t := by
            simpa using (hasDerivAt_id t).const_mul c₀
          exact ((hsol.hasDerivAt_of_pos ht.1).1.fun_sub dlin).hasDerivWithinAt)
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          have := mul_le_mul (ha_bnd t).1 (hx_lb t (Ioo_subset_Icc_self ht))
            (by positivity) (le_of_lt (ha_pos t))
          linarith)
    have h01 := hh_lin (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    dsimp only at h01
    rw [mul_zero, sub_zero, mul_one, hh0_eq] at h01
    have h_eq : amin * (X0 * Real.exp (-rmax)) = rmax + 1 := by
      dsimp [X0]
      calc amin * ((rmax + 1) * Real.exp rmax / amin * Real.exp (-rmax))
          = (rmax + 1) * (Real.exp rmax * Real.exp (-rmax)) := by field_simp [ne_of_gt hamin_pos]
        _ = rmax + 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h_mono : amin * (X0 * Real.exp (-rmax)) ≤ c₀ := by dsimp [c₀]; gcongr
    linarith
  obtain ⟨hall, _, _⟩ := nonautonomous_monotone_decay_of_gt_sup_r hT ha_cont hr_cont
    ha_per hr_per ha_pos hh0 hx0 hsol zero_le_one (lt_of_le_of_lt hsup_le hh1_gt)
  exact ⟨1, zero_lt_one, hall⟩

private lemma exists_Ioo_lt_of_nonconst_periodic {r : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hr_cont : Continuous r) (hr_per : Function.Periodic r T)
    (hr_nc : ∃ t₁ t₂, r t₁ < r t₂) :
    ∃ u_lo u_hi : ℝ, u_lo ∈ Ioo 0 T ∧ u_hi ∈ Ioo 0 T ∧ r u_lo < r u_hi := by
  obtain ⟨t₁, t₂, hlt⟩ := hr_nc
  obtain ⟨s₁, hs₁, hrs₁⟩ := hr_per.exists_mem_Ico₀ hT t₁
  obtain ⟨s₂, hs₂, hrs₂⟩ := hr_per.exists_mem_Ico₀ hT t₂
  let ε : ℝ := (r s₂ - r s₁) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have approx : ∀ s ∈ Ico 0 T, ∃ u ∈ Ioo 0 T, |r u - r s| < ε := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hr_cont.continuousAt ε hε
      let u : ℝ := min (T / 2) (δ / 2)
      have hu_mem : u ∈ Ioo 0 T := ⟨lt_min (half_pos hT) (half_pos hδ),
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hT)⟩
      refine ⟨u, hu_mem, ?_⟩
      rw [← Real.dist_eq]
      have hu_dist : dist u 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hu_mem.1]
        exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ)
      exact hball hu_dist
    · exact ⟨s, ⟨hs_pos, hs.2⟩, by simp [hε]⟩
  obtain ⟨u_lo, hu_lo, hlo⟩ := approx s₁ hs₁
  obtain ⟨u_hi, hu_hi, hhi⟩ := approx s₂ hs₂
  exact ⟨u_lo, u_hi, hu_lo, hu_hi, by
    have := (abs_lt.mp hlo).2; have := (abs_lt.mp hhi).1; dsimp [ε] at *; linarith⟩

/-- **Sharp repair 3 (Arbitrarily many transient sign-switching oscillations)**: for any
continuous strictly positive $T$-periodic parameters $a, r$ with non-constant $r$ and any
$N \in \mathbb{N}$, choosing $h_0 > 0$ inside $(\inf r, \sup r)$ and $x_0 > 0$ sufficiently small
yields a global solution exhibiting both $(r - h)x > 0$ and $(r - h)x < 0$ inside every period
$(kT, (k+1)T) \subseteq [0, T^*]$ for $k < N$, while $x(t) \to 0$ as $t \to \infty$. -/
theorem nonautonomous_transient_oscillations {a r : ℝ → ℝ} {T : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hr_pos : ∀ t, 0 < r t)
    (hr_nonconst : ∃ t₁ t₂, r t₁ < r t₂) (N : ℕ) :
    ∃ h0 > 0, ∃ x0 > 0, ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
      IsGlobalNonAutonomousSol a r h0 x0 h x ∧
      (∀ k < N, ((k : ℝ) + 1) * T ≤ Tstar ∧
        (∃ t_pos ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T), 0 < (r t_pos - h t_pos) * x t_pos) ∧
        (∃ t_neg ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T), (r t_neg - h t_neg) * x t_neg < 0)) ∧
      Tendsto x atTop (𝓝 0) := by
  obtain ⟨u_lo, u_hi, hu_lo, hu_hi, h_ulohi⟩ :=
    exists_Ioo_lt_of_nonconst_periodic hT hr_cont hr_per hr_nonconst
  obtain ⟨_, amax, ha_bnd, _, _⟩ := periodic_continuous_bounds hT ha_cont ha_per
  obtain ⟨_, rmax, hr_bnd, _, _⟩ := periodic_continuous_bounds hT hr_cont hr_per
  have hamax_nn : 0 ≤ amax := le_trans (le_of_lt (ha_pos 0)) (ha_bnd 0).2
  let h0 : ℝ := (r u_lo + r u_hi) / 2
  have hh0 : 0 < h0 := by dsimp [h0]; linarith [hr_pos u_lo, hr_pos u_hi]
  let ε : ℝ := (r u_hi - r u_lo) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let Tstar : ℝ := max ((N : ℝ) * T) 1
  have hTstar : 0 < Tstar := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let M : ℝ := max rmax 0
  let C_star : ℝ := amax * Real.exp (M * Tstar) * Tstar
  have hC_nn : 0 ≤ C_star := by positivity
  let x0 : ℝ := ε / (2 * (C_star + 1))
  have hx0 : 0 < x0 := by positivity
  obtain ⟨h, x, hglob, hpos_ge, _, _⟩ := nonautonomous_global_existence_unique
    hT ha_cont hr_cont ha_per hr_per ha_pos (le_of_lt hh0) hx0
  have hh_upper : ∀ t ∈ Icc 0 Tstar, h t < r u_hi := fun t ht ↦ by
    obtain ⟨_, _, hbnd⟩ := nonaut_sol_pos_mono_bounds ha_pos (fun s ↦ (ha_bnd s).2)
      hr_cont (fun s ↦ (hr_bnd s).2) (le_of_lt hh0) hx0
      (hglob.toIsNonAutonomousSol (by linarith : 0 < Tstar + 1))
    obtain ⟨_, _, hh_le⟩ := hbnd t ⟨ht.1, by linarith [ht.2]⟩
    have hM_nn : 0 ≤ M := le_max_right _ _
    have h_diff_le : amax * x0 * Real.exp (M * t) * t ≤ C_star * x0 := by
      calc amax * x0 * Real.exp (M * t) * t
          ≤ amax * x0 * Real.exp (M * Tstar) * Tstar :=
            mul_le_mul (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hM_nn))
              (mul_nonneg hamax_nn (le_of_lt hx0))) ht.2 ht.1 (by positivity)
        _ = C_star * x0 := by dsimp [C_star]; ring
    have hpos1 : 0 < C_star + 1 := by linarith
    have h_eps : C_star * x0 < ε := by
      have hratio : C_star / (C_star + 1) < 1 := (div_lt_one hpos1).mpr (by linarith)
      have hcalc : C_star * x0 = (C_star / (C_star + 1)) * (ε / 2) := by
        dsimp [x0]; field_simp [ne_of_gt hpos1]
      rw [hcalc]; nlinarith
    have h_eq : h0 + ε = r u_hi := by dsimp [h0, ε]; ring
    linarith
  refine ⟨h0, hh0, x0, hx0, Tstar, hTstar, h, x, hglob, fun k hk ↦ ?_,
    (nonautonomous_eventual_extinction hT ha_cont hr_cont ha_per hr_per
      ha_pos (le_of_lt hh0) hx0 hglob).2.2.2⟩
  have hk_le : ((k : ℝ) + 1) * T ≤ Tstar :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (le_of_lt hT)) (le_max_left _ _)
  refine ⟨hk_le, ?_, ?_⟩
  · let t_pos : ℝ := (k : ℝ) * T + u_hi
    have ht_Ioo : t_pos ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
      ⟨by dsimp [t_pos]; linarith [hu_hi.1], by dsimp [t_pos]; linarith [hu_hi.2]⟩
    have ht_Icc : t_pos ∈ Icc 0 Tstar :=
      ⟨by dsimp [t_pos]; have := hu_hi.1; positivity, le_trans (le_of_lt ht_Ioo.2) hk_le⟩
    have hr_eq : r t_pos = r u_hi := by
      have hper := hr_per.nat_mul k u_hi
      rwa [show u_hi + (k : ℝ) * T = t_pos by dsimp [t_pos]; ring] at hper
    exact ⟨t_pos, ht_Ioo,
      mul_pos (by linarith [hh_upper t_pos ht_Icc]) (hpos_ge t_pos ht_Icc.1).1⟩
  · let t_neg : ℝ := (k : ℝ) * T + u_lo
    have ht_Ioo : t_neg ∈ Ioo ((k : ℝ) * T) (((k : ℝ) + 1) * T) :=
      ⟨by dsimp [t_neg]; linarith [hu_lo.1], by dsimp [t_neg]; linarith [hu_lo.2]⟩
    have ht_Icc : t_neg ∈ Icc 0 Tstar :=
      ⟨by dsimp [t_neg]; have := hu_lo.1; positivity, le_trans (le_of_lt ht_Ioo.2) hk_le⟩
    have hr_eq : r t_neg = r u_lo := by
      have hper := hr_per.nat_mul k u_lo
      rwa [show u_lo + (k : ℝ) * T = t_neg by dsimp [t_neg]; ring] at hper
    exact ⟨t_neg, ht_Ioo,
      mul_neg_of_neg_of_pos (by dsimp [h0] at *; linarith [(hpos_ge t_neg ht_Icc.1).2])
        (hpos_ge t_neg ht_Icc.1).1⟩

/-- **Sharp repair 4a (Zero oscillations when $h_0 \ge \sup r$)**: if $h_0 \ge \sup_t r(t)$,
then $(r(t) - h(t)) x(t) < 0$ for all $t > 0$ and $x$ is strictly decreasing on $[0, \infty)$. -/
theorem nonautonomous_no_oscillations_of_ge_sup_r {a r h x : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hr_pos : ∀ t, 0 < r t) (hx0 : 0 < x0)
    (hge : sSup (Set.range r) ≤ h0)
    (hsol : IsGlobalNonAutonomousSol a r h0 x0 h x) :
    StrictAntiOn x (Ici 0) ∧ ∀ t > 0, (r t - h t) * x t < 0 := by
  obtain ⟨_, _, _, _, hr_bdd⟩ := periodic_continuous_bounds hT hr_cont hr_per
  have hh0 : 0 ≤ h0 := le_trans (le_of_lt (hr_pos 0)) (le_trans (le_csSup hr_bdd ⟨0, rfl⟩) hge)
  obtain ⟨hh0_eq, _, _, hcx, _⟩ := (isGlobalNonAutonomousSol_def a r h0 x0 h x).mp hsol
  obtain ⟨hpos, hsmono⟩ := nonaut_global_pos_mono hT ha_cont hr_cont ha_per hr_per
    ha_pos hh0 hx0 hsol
  have hneg : ∀ t > 0, (r t - h t) * x t < 0 := fun t ht ↦ by
    have hh_gt : h0 < h t := by rw [← hh0_eq]; exact hsmono self_mem_Ici (le_of_lt ht) ht
    exact mul_neg_of_neg_of_pos (by linarith [le_csSup hr_bdd ⟨t, rfl⟩]) (hpos t (le_of_lt ht)).1
  have hanti : StrictAntiOn x (Ici 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0) (f' := fun t ↦ (r t - h t) * x t) hcx
      (fun t ht ↦ by rw [interior_Ici] at ht; exact (hsol.hasDerivAt_of_pos ht).2.hasDerivWithinAt)
      (fun t ht ↦ by rw [interior_Ici] at ht; exact hneg t ht)
  exact ⟨hanti, hneg⟩

/-- **Sharp repair 4b (Zero oscillations for constant $r$ and $h_0 \ge r(0)$)**: when $r$ is
constant and $h_0 \ge r(0)$, $x$ is strictly decreasing on $[0, \infty)$ and $(r(t) - h(t)) x(t) <
0$ for all $t > 0$. -/
theorem nonautonomous_no_oscillations_of_const_r {a r h x : ℝ → ℝ} {T h0 x0 : ℝ}
    (hT : 0 < T) (ha_cont : Continuous a) (hr_cont : Continuous r)
    (ha_per : Function.Periodic a T) (hr_per : Function.Periodic r T)
    (ha_pos : ∀ t, 0 < a t) (hr_pos : ∀ t, 0 < r t) (hx0 : 0 < x0)
    (hr_const : ∀ t, r t = r 0) (hge : r 0 ≤ h0)
    (hsol : IsGlobalNonAutonomousSol a r h0 x0 h x) :
    StrictAntiOn x (Ici 0) ∧ ∀ t > 0, (r t - h t) * x t < 0 := by
  have hsup : sSup (Set.range r) = r 0 := by
    have hrange : Set.range r = {r 0} := by
      ext y; simp only [mem_range, mem_singleton_iff]
      exact ⟨by rintro ⟨t, rfl⟩; exact hr_const t, by rintro rfl; exact ⟨0, rfl⟩⟩
    rw [hrange, csSup_singleton]
  exact nonautonomous_no_oscillations_of_ge_sup_r hT ha_cont hr_cont ha_per hr_per
    ha_pos hr_pos hx0 (by linarith) hsol

/-- **Standing-hypothesis non-vacuity witness** for the non-autonomous variable-fitness model
`am1`: exhibits concrete smooth, non-constant, strictly positive, $(\pi/50)$-periodic
parameters `(ceA, ceR)` with initial data `(h0, x0) = (0, 1/2)` and a global classical solution
on $[0, \infty)$. -/
theorem nonautonomous_standing_nonvacuity :
    ∃ (a r : ℝ → ℝ) (T h0 x0 : ℝ) (h x : ℝ → ℝ),
      0 < T ∧ Continuous a ∧ Continuous r ∧
      Function.Periodic a T ∧ Function.Periodic r T ∧
      (∃ t₁ t₂, a t₁ ≠ a t₂) ∧ (∃ t₁ t₂, r t₁ ≠ r t₂) ∧
      (∀ t, 0 < a t) ∧ (∀ t, 0 < r t) ∧ 0 ≤ h0 ∧ 0 < x0 ∧
      IsGlobalNonAutonomousSol a r h0 x0 h x := by
  obtain ⟨ha_cd, ha_per, ha_nc, ha_bnd⟩ := ceA_props
  obtain ⟨hr_cd, hr_per, hr_nc, hr_bnd, _⟩ := ceR_props
  obtain ⟨h, x, hglob, _⟩ := ce_sol_h_lt_eight
  exact ⟨ceA, ceR, Real.pi / 50, 0, 1 / 2, h, x, by positivity, ha_cd.continuous,
    hr_cd.continuous, ha_per, hr_per, ha_nc, hr_nc, fun t ↦ by linarith [(ha_bnd t).1],
    fun t ↦ by linarith [(hr_bnd t).1], le_rfl, by norm_num, hglob⟩

end Papers.arxiv_2310_03058

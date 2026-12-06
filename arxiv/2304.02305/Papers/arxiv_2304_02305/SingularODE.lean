module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Berti, Andrea Corli, Luisa Malaguti,
   "The role of convection in the existence of wavefronts for biased movements",
   arXiv:2304.02305, https://arxiv.org/abs/2304.02305. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.ODE.PeanoDissipative
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# Singular First-Order ODE Subproblem: Existence, Uniqueness, and Comparison

This file develops the core existence, uniqueness, comparison, and regularity theory for the
singular first-order ODE `z'(φ) = h(φ) - c - Q(φ) / z(φ)` with `z < 0` on `(σ₁, σ₂)` for
continuous `h, Q` on `[σ₁, σ₂]` (`Q > 0` on `(σ₁, σ₂)`, `Q(σ₂) = 0`).

## Main declarations

- `IsSingularSubSol`, `IsSingularSubSol_def`, `IsSingularSubSol_iff`:
  continuous negative solutions of the singular ODE on `[σ₁, σ₂]`.
- `IsSingularSubSol.continuousOn`, `IsSingularSubSol.mem_spec`, `IsSingularSubSol.mono_right`,
  `IsSingularSubSol.nonpos_on_Icc`, `IsSingularSubSol.intervalIntegrable_div`,
  `IsSingularSubSol.integral_eq`, `IsSingularSubSol.hasDerivWithinAt_right_of_neg`:
  accessors, regularity, global integrability of `Q / z`, integral equation, and `C¹`
  right-endpoint extension.
- `IsSingularSubSol.le_of_le_right`, `IsSingularSubSol.eqOn_of_eq_right`,
  `IsSingularSubSol.sub_le_mul_of_le_c`, `IsSingularSubSol.sub_le_sub_right`,
  `IsSingularSubSol.le_of_lower_barrier`:
  backward comparison, uniqueness, Lipschitz dependence on `(c, s)`, and lower-barrier comparison.
- `existsUnique_singularSubSol_right`, `singularSubSolRight`, `existsUnique_singularSubSol_zero`,
  `singularSubSol`, `singularSubSol_mono_c`, `continuous_singularSubSol_c`:
  existence, uniqueness, monotonicity, and continuity of solutions attaining `s < 0` or `0` at `σ₂`.

## Source correspondence

- `BCM5-arxiv-april2023.tex` (`arXiv:2304.02305v1`):
  - Eq. (3.14): `IsSingularSubSol`.
  - Lemma 3.1(a): `singularSubSol`, `isSingularSubSol_singularSubSol`,
    `singularSubSol_right`, `eqOn_singularSubSol`.
  - Lemma 3.1(b) regularity & uniqueness: `singularSubSolRight`,
    `isSingularSubSol_singularSubSolRight`, `singularSubSolRight_right`,
    `eqOn_singularSubSolRight`, `IsSingularSubSol.hasDerivWithinAt_right_of_neg`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter Function intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2304_02305

/-! ## Private Analytical Helpers -/

private lemma nonneg_of_nonneg_right_of_deriv_nonpos {a b : ℝ} {w w' : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Icc a b)) (hright : 0 ≤ w b)
    (hw_deriv : ∀ t ∈ Ioo a b, HasDerivAt w (w' t) t)
    (hstep : ∀ t ∈ Ioo a b, w t < 0 → w' t ≤ 0) :
    ∀ φ ∈ Icc a b, 0 ≤ w φ := fun φ₀ hφ₀ ↦ by
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {t ∈ Icc φ₀ b | 0 ≤ w t}
  have hS_bdd : BddBelow S := ⟨φ₀, fun t ht ↦ ht.1.1⟩
  have hs_mem : sInf S ∈ S :=
    ((hw_cont.mono (Icc_subset_Icc_left hφ₀.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).csInf_mem ⟨b, ⟨hφ₀.2, le_rfl⟩, hright⟩ hS_bdd
  have hφ₀_lt : φ₀ < sInf S := lt_of_le_of_ne hs_mem.1.1 fun h ↦ by linarith [h ▸ hs_mem.2]
  have hw_neg : ∀ t ∈ Ioo φ₀ (sInf S), w t < 0 := fun t ht ↦ by
    by_contra hge; push Not at hge
    exact (csInf_le hS_bdd ⟨⟨ht.1.le, ht.2.le.trans hs_mem.1.2⟩, hge⟩).not_gt ht.2
  have hanti : AntitoneOn w (Icc φ₀ (sInf S)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc φ₀ (sInf S))
      (hw_cont.mono (Icc_subset_Icc hφ₀.1 hs_mem.1.2))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hw_deriv t ⟨hφ₀.1.trans_lt ht.1, ht.2.trans_le hs_mem.1.2⟩).differentiableAt
          |>.differentiableWithinAt)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        have ht' : t ∈ Ioo a b := ⟨hφ₀.1.trans_lt ht.1, ht.2.trans_le hs_mem.1.2⟩
        rw [(hw_deriv t ht').deriv]; exact hstep t ht' (hw_neg t ht))
  linarith [hanti (left_mem_Icc.mpr hφ₀_lt.le) (right_mem_Icc.mpr hφ₀_lt.le) hφ₀_lt.le, hs_mem.2]

private lemma antitoneOn_of_hasDerivAt_nonpos {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hf_deriv : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hf'_le : ∀ x ∈ interior D, f' x ≤ 0) : AntitoneOn f D :=
  antitoneOn_of_deriv_nonpos hD hf_cont
    (fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf_deriv x hx).deriv]; exact hf'_le x hx)

private lemma monotoneOn_of_hasDerivAt_nonneg {D : Set ℝ} (hD : Convex ℝ D) {f f' : ℝ → ℝ}
    (hf_cont : ContinuousOn f D) (hf_deriv : ∀ x ∈ interior D, HasDerivAt f (f' x) x)
    (hf'_ge : ∀ x ∈ interior D, 0 ≤ f' x) : MonotoneOn f D :=
  monotoneOn_of_deriv_nonneg hD hf_cont
    (fun x hx ↦ (hf_deriv x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by rw [(hf_deriv x hx).deriv]; exact hf'_ge x hx)

private lemma intervalIntegral_nonpos_of_nonpos {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : ∀ t ∈ Icc a b, f t ≤ 0) : ∫ t in a..b, f t ≤ 0 := by
  have h := intervalIntegral.integral_nonneg (μ := volume) hab fun t ht ↦ neg_nonneg.mpr (hf t ht)
  rw [intervalIntegral.integral_neg] at h; linarith

private lemma nonneg_left_of_continuousOn_pos {σ₁ σ₂ : ℝ} {Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) : 0 ≤ Q σ₁ := by
  have hne : (𝓝[Ioo σ₁ σ₂] σ₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ.ne]; exact left_mem_Icc.mpr hσ.le)
  exact ge_of_tendsto ((hQ σ₁ (left_mem_Icc.mpr hσ.le)).mono Ioo_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hQ_pos x hx).le)

private lemma integral_hasDerivAt_right_of_continuousOn {a b φ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hφ : φ ∈ Ioo a b) :
    HasDerivAt (fun x ↦ ∫ t in a..x, f t) (f φ) φ :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.intervalIntegrable_of_Icc (hφ.1.trans hφ.2).le).mono_set
      (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (hφ.1.trans hφ.2).le]; exact Ioo_subset_Icc_self hφ)))
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo φ hφ)
    (hf.continuousAt (Icc_mem_nhds hφ.1 hφ.2))

private lemma continuousOn_primitive_Icc {a b : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    ContinuousOn (fun x ↦ ∫ t in a..x, f t) (Icc a b) := by
  have h1 := intervalIntegral.continuousOn_primitive_interval' hf
    (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  rwa [uIcc_of_le hab] at h1

private lemma hasDerivAt_sub_const_linear {c σ φ : ℝ} :
    HasDerivAt (fun x ↦ c * (x - σ)) c φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).const_mul c

private lemma hasDerivAt_neg_mul_const_sub {r φ₁ t : ℝ} :
    HasDerivAt (fun x ↦ -r * (φ₁ - x)) r t := by
  have h1 := ((hasDerivAt_id t).const_sub φ₁).const_mul (-r)
  have hm : -r * -1 = r := by ring
  rwa [hm] at h1

private lemma hasDerivAt_log_sub_const {σ φ : ℝ} (hφ : σ < φ) :
    HasDerivAt (fun x ↦ Real.log (x - σ)) (1 / (φ - σ)) φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).log (sub_pos.mpr hφ).ne'

private lemma hasDerivAt_sqrt_sub_const {σ φ : ℝ} (hφ : σ < φ) :
    HasDerivAt (fun x ↦ Real.sqrt (x - σ)) (1 / (2 * Real.sqrt (φ - σ))) φ := by
  simpa using ((hasDerivAt_id φ).sub_const σ).sqrt (sub_pos.mpr hφ).ne'

/-! ## Section 1: Solution Predicate, Integrability, and Regularity -/

/-- A function `z : ℝ → ℝ` is a solution of the singular ODE
`z'(φ) = h(φ) - c - Q(φ) / z(φ)` on `(σ₁, σ₂)` if `z` is continuous on `[σ₁, σ₂]` and
strictly negative with the prescribed derivative at every interior point `φ ∈ (σ₁, σ₂)`. -/
@[nolint defsWithUnderscore]
def IsSingularSubSol (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) : Prop :=
  ContinuousOn z (Icc σ₁ σ₂) ∧
    ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0 ∧ HasDerivAt z (h φ - c - Q φ / z φ) φ

/-- Definitional unfolding of `IsSingularSubSol`. -/
theorem IsSingularSubSol_def (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) :
    IsSingularSubSol σ₁ σ₂ h Q c z =
      (ContinuousOn z (Icc σ₁ σ₂) ∧
        ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0 ∧ HasDerivAt z (h φ - c - Q φ / z φ) φ) := by rfl

@[simp, grind =]
theorem IsSingularSubSol_iff (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) (c : ℝ) (z : ℝ → ℝ) :
    IsSingularSubSol σ₁ σ₂ h Q c z ↔
      ContinuousOn z (Icc σ₁ σ₂) ∧
        ∀ φ ∈ Ioo σ₁ σ₂, z φ < 0 ∧ HasDerivAt z (h φ - c - Q φ / z φ) φ := Iff.rfl

/-- A solution of the singular ODE is continuous on `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.continuousOn {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) : ContinuousOn z (Icc σ₁ σ₂) := hz.1

/-- At every interior point `φ ∈ (σ₁, σ₂)`, a solution is strictly negative and satisfies the
singular ODE. -/
theorem IsSingularSubSol.mem_spec {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (φ : ℝ) (hφ : φ ∈ Ioo σ₁ σ₂) :
    z φ < 0 ∧ HasDerivAt z (h φ - c - Q φ / z φ) φ := hz.2 φ hφ

/-- Restricting a solution of the singular ODE to a subinterval `[σ₁, m]` with `m ≤ σ₂`. -/
theorem IsSingularSubSol.mono_right {σ₁ σ₂ m c : ℝ} {h Q z : ℝ → ℝ}
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hm : m ≤ σ₂) :
    IsSingularSubSol σ₁ m h Q c z :=
  ⟨hz.1.mono (Icc_subset_Icc_right hm), fun φ hφ ↦ hz.2 φ (Ioo_subset_Ioo_right hm hφ)⟩

/-- Any solution of the singular ODE is nonpositive on the closed interval `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.nonpos_on_Icc {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hz : IsSingularSubSol σ₁ σ₂ h Q c z) :
    ∀ φ ∈ Icc σ₁ σ₂, z φ ≤ 0 := fun φ hφ ↦ by
  have hne : (𝓝[Ioo σ₁ σ₂] φ).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hσ.ne]; exact hφ)
  exact le_of_tendsto ((hz.1 φ hφ).mono Ioo_subset_Icc_self).tendsto
    (eventually_nhdsWithin_of_forall fun x hx ↦ (hz.2 x hx).1.le)

private lemma IsSingularSubSol.integral_eq_interior {σ₁ σ₂ c a b : ℝ} {h Q z : ℝ → ℝ}
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (ha : a ∈ Ioo σ₁ σ₂) (hb : b ∈ Ioo σ₁ σ₂) :
    z b - z a = (∫ t in a..b, h t) - c * (b - a) - ∫ t in a..b, Q t / z t := by
  have hsub : uIcc a b ⊆ Ioo σ₁ σ₂ := fun t ht ↦ by
    rw [mem_uIcc] at ht
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨ha.1.trans_le h1, h2.trans_lt hb.2⟩
    · exact ⟨hb.1.trans_le h1, h2.trans_lt ha.2⟩
  have hsub_icc := hsub.trans Ioo_subset_Icc_self
  have hdiv : ContinuousOn (fun t ↦ Q t / z t) (uIcc a b) :=
    (hQ.mono hsub_icc).div (hz.1.mono hsub_icc) fun t ht ↦ (hz.2 t (hsub ht)).1.ne
  have hftc : ∫ t in a..b, (h t - c - Q t / z t) = z b - z a :=
    integral_eq_sub_of_hasDerivAt (fun t ht ↦ (hz.2 t (hsub ht)).2)
      (((hh.mono hsub_icc).sub continuousOn_const).sub hdiv).intervalIntegrable
  have h1 : IntervalIntegrable h volume a b := (hh.mono hsub_icc).intervalIntegrable
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have h3 : IntervalIntegrable (fun t ↦ Q t / z t) volume a b := hdiv.intervalIntegrable
  rw [← hftc, integral_sub (h1.sub h2) h3, integral_sub h1 h2,
    intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- For a solution `z` of the singular ODE, the singular quotient `Q / z` is interval-integrable
on the entire closed interval `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.intervalIntegrable_div {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hz : IsSingularSubSol σ₁ σ₂ h Q c z) :
    IntervalIntegrable (fun φ ↦ Q φ / z φ) volume σ₁ σ₂ := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hσ.le]
  let a : ℕ → ℝ := fun n ↦ σ₁ + (σ₂ - σ₁) / (4 * ((n : ℝ) + 1))
  let b : ℕ → ℝ := fun n ↦ σ₂ - (σ₂ - σ₁) / (4 * ((n : ℝ) + 1))
  have hstep_pos : ∀ n : ℕ, 0 < (σ₂ - σ₁) / (4 * ((n : ℝ) + 1)) := fun n ↦
    div_pos (sub_pos.mpr hσ) (by positivity)
  have hstep_lt : ∀ n : ℕ, (σ₂ - σ₁) / (4 * ((n : ℝ) + 1)) < (σ₂ - σ₁) / 2 := fun n ↦
    div_lt_div_of_pos_left (sub_pos.mpr hσ) (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have ha_mem : ∀ n, a n ∈ Ioo σ₁ σ₂ := fun n ↦
    ⟨by dsimp [a]; linarith [hstep_pos n], by dsimp [a]; linarith [hstep_lt n]⟩
  have hb_mem : ∀ n, b n ∈ Ioo σ₁ σ₂ := fun n ↦
    ⟨by dsimp [b]; linarith [hstep_lt n], by dsimp [b]; linarith [hstep_pos n]⟩
  have hab : ∀ n, a n ≤ b n := fun n ↦ by dsimp [a, b]; linarith [hstep_lt n]
  have hsub_n : ∀ n, Icc (a n) (b n) ⊆ Ioo σ₁ σ₂ := fun n t ht ↦
    ⟨(ha_mem n).1.trans_le ht.1, ht.2.trans_lt (hb_mem n).2⟩
  have hfi : ∀ n, IntegrableOn (fun φ ↦ Q φ / z φ) (Ioc (a n) (b n)) := fun n ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab n)).mp
      (((hQ.mono ((hsub_n n).trans Ioo_subset_Icc_self)).div
        (hz.1.mono ((hsub_n n).trans Ioo_subset_Icc_self))
        fun t ht ↦ (hz.2 t (hsub_n n ht)).1.ne).intervalIntegrable_of_Icc (hab n))
  have hzero : Tendsto (fun n : ℕ ↦ (σ₂ - σ₁) / (4 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun n : ℕ ↦ ((σ₂ - σ₁) / 4) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul ((σ₂ - σ₁) / 4)
    exact hmul.congr fun n ↦ by rw [div_eq_mul_inv, mul_assoc, ← mul_inv, ← div_eq_mul_inv]
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz.1
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (I := 2 * Mz + (Mh + |c|) * (σ₂ - σ₁))
    hfi (by simpa using (tendsto_const_nhds (x := σ₁)).add hzero)
    (by simpa using (tendsto_const_nhds (x := σ₂)).sub hzero) ?_
  filter_upwards with n
  have hnorm_eq : ∀ t ∈ Ioc (a n) (b n), ‖Q t / z t‖ = -(Q t / z t) := fun t ht ↦ by
    have ht' := hsub_n n (Ioc_subset_Icc_self ht)
    rw [Real.norm_eq_abs, abs_of_neg (div_neg_of_pos_of_neg (hQ_pos t ht') (hz.2 t ht').1)]
  rw [setIntegral_congr_fun measurableSet_Ioc hnorm_eq, MeasureTheory.integral_neg,
    ← intervalIntegral.integral_of_le (hab n)]
  have hid := hz.integral_eq_interior hh hQ (ha_mem n) (hb_mem n)
  have hzb : |z (b n)| ≤ Mz := by
    simpa [Real.norm_eq_abs] using hMz (b n) (Ioo_subset_Icc_self (hb_mem n))
  have hza : |z (a n)| ≤ Mz := by
    simpa [Real.norm_eq_abs] using hMz (a n) (Ioo_subset_Icc_self (ha_mem n))
  have hba_le : b n - a n ≤ σ₂ - σ₁ := by linarith [(ha_mem n).1, (hb_mem n).2]
  have hba_nn : 0 ≤ b n - a n := sub_nonneg.mpr (hab n)
  have hint_h : |∫ t in a n..b n, h t| ≤ Mh * (σ₂ - σ₁) := by
    have hbnd : ‖∫ t in a n..b n, h t‖ ≤ Mh * |b n - a n| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ by
        rw [uIoc_of_le (hab n)] at ht
        exact hMh t (Ioo_subset_Icc_self (hsub_n n (Ioc_subset_Icc_self ht)))
    rw [Real.norm_eq_abs, abs_of_nonneg hba_nn] at hbnd
    exact hbnd.trans (mul_le_mul_of_nonneg_left hba_le
      ((norm_nonneg _).trans (hMh (a n) (Ioo_subset_Icc_self (ha_mem n)))))
  have hc_b : c * (b n - a n) ≤ |c| * (σ₂ - σ₁) :=
    (mul_le_mul_of_nonneg_right (le_abs_self c) hba_nn).trans
      (mul_le_mul_of_nonneg_left hba_le (abs_nonneg c))
  linarith [le_abs_self (z (b n)), neg_le_abs (z (a n)), neg_le_abs (∫ t in a n..b n, h t)]

/-- Global integral equation satisfied by any solution of the singular ODE for all
`a, b ∈ [σ₁, σ₂]`. -/
theorem IsSingularSubSol.integral_eq {σ₁ σ₂ c a b : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hz : IsSingularSubSol σ₁ σ₂ h Q c z)
    (ha : a ∈ Icc σ₁ σ₂) (hb : b ∈ Icc σ₁ σ₂) :
    z b - z a = (∫ t in a..b, h t) - c * (b - a) - ∫ t in a..b, Q t / z t := by
  have hsub : uIcc a b ⊆ uIcc σ₁ σ₂ := by rw [uIcc_of_le hσ.le]; exact uIcc_subset_Icc ha hb
  have h1 : IntervalIntegrable h volume a b := (hh.intervalIntegrable_of_Icc hσ.le).mono_set hsub
  have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a b := intervalIntegrable_const
  have h3 := (hz.intervalIntegrable_div hσ hh hQ hQ_pos).mono_set hsub
  have hftc : ∫ t in a..b, (h t - c - Q t / z t) = z b - z a := by
    rcases le_total a b with hab | hba
    · exact integral_eq_sub_of_hasDerivAt_of_le hab (hz.1.mono (Icc_subset_Icc ha.1 hb.2))
        (fun t ht ↦ (hz.2 t ⟨ha.1.trans_lt ht.1, ht.2.trans_le hb.2⟩).2) ((h1.sub h2).sub h3)
    · rw [integral_symm, integral_eq_sub_of_hasDerivAt_of_le hba
        (hz.1.mono (Icc_subset_Icc hb.1 ha.2))
        (fun t ht ↦ (hz.2 t ⟨hb.1.trans_lt ht.1, ht.2.trans_le ha.2⟩).2)
        ((h1.sub h2).sub h3).symm, neg_sub]
  rw [← hftc, integral_sub (h1.sub h2) h3, integral_sub h1 h2, intervalIntegral.integral_const,
    smul_eq_mul, mul_comm]

/-- If a solution `z` of the singular ODE satisfies `z σ₂ < 0`, then `z` is left-differentiable
at `σ₂` (within `[σ₁, σ₂]`) with derivative `h σ₂ - c - Q σ₂ / z σ₂`. -/
theorem IsSingularSubSol.hasDerivWithinAt_right_of_neg {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hz : IsSingularSubSol σ₁ σ₂ h Q c z)
    (hz2 : z σ₂ < 0) :
    HasDerivWithinAt z (h σ₂ - c - Q σ₂ / z σ₂) (Icc σ₁ σ₂) σ₂ := by
  have hint_div := hz.intervalIntegrable_div hσ hh hQ hQ_pos
  have hint_h : IntervalIntegrable h volume σ₁ σ₂ := hh.intervalIntegrable_of_Icc hσ.le
  have hint_rhs : IntervalIntegrable (fun t ↦ h t - c - Q t / z t) volume σ₁ σ₂ :=
    (hint_h.sub intervalIntegrable_const).sub hint_div
  have hF_eq : EqOn z (fun x ↦ z σ₁ + ∫ t in σ₁..x, (h t - c - Q t / z t)) (Icc σ₁ σ₂) := by
    intro x hx; dsimp only
    have hsub : uIcc σ₁ x ⊆ uIcc σ₁ σ₂ :=
      uIcc_subset_uIcc_left (by rw [uIcc_of_le hσ.le]; exact hx)
    have h1 := hint_h.mono_set hsub
    have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume σ₁ x := intervalIntegrable_const
    have h3 := hint_div.mono_set hsub
    have hid := hz.integral_eq hσ hh hQ hQ_pos (left_mem_Icc.mpr hσ.le) hx
    rw [integral_sub (h1.sub h2) h3, integral_sub h1 h2, intervalIntegral.integral_const,
      smul_eq_mul, mul_comm]; linarith
  have hcont_on : ContinuousOn (fun t ↦ h t - c - Q t / z t) (Ioc σ₁ σ₂) :=
    ((hh.mono Ioc_subset_Icc_self).sub continuousOn_const).sub
      ((hQ.mono Ioc_subset_Icc_self).div (hz.1.mono Ioc_subset_Icc_self) fun t ht ↦ by
        rcases eq_or_lt_of_le ht.2 with rfl | hlt
        · exact hz2.ne
        · exact (hz.2 t ⟨ht.1, hlt⟩).1.ne)
  have hnhds_eq : 𝓝[Icc σ₁ σ₂] σ₂ = 𝓝[Ioc σ₁ σ₂] σ₂ :=
    nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
      Filter.eventually_of_mem (Ioi_mem_nhds hσ) fun t ht ↦
        ⟨fun h ↦ ⟨ht, h.2⟩, fun h ↦ ⟨h.1.le, h.2⟩⟩
  have hmeas : StronglyMeasurableAtFilter (fun t ↦ h t - c - Q t / z t) (𝓝[Icc σ₁ σ₂] σ₂) volume :=
    hnhds_eq ▸ hcont_on.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioc σ₂
  have hcont_rhs : ContinuousWithinAt (fun t ↦ h t - c - Q t / z t) (Icc σ₁ σ₂) σ₂ :=
    ((hh σ₂ (right_mem_Icc.mpr hσ.le)).sub continuousWithinAt_const).sub
      ((hQ σ₂ (right_mem_Icc.mpr hσ.le)).div (hz.1 σ₂ (right_mem_Icc.mpr hσ.le)) hz2.ne)
  have hfact : Fact (σ₂ ∈ Icc σ₁ σ₂) := ⟨right_mem_Icc.mpr hσ.le⟩
  have hderiv_add :
      HasDerivWithinAt (fun x ↦ z σ₁ + ∫ t in σ₁..x, (h t - c - Q t / z t))
        (h σ₂ - c - Q σ₂ / z σ₂) (Icc σ₁ σ₂) σ₂ := by
    simpa [zero_add] using
      (integral_hasDerivWithinAt_right hint_rhs hmeas hcont_rhs).const_add (z σ₁)
  exact hderiv_add.congr hF_eq (hF_eq (right_mem_Icc.mpr hσ.le))

/-! ## Section 2: Backward Comparison, Uniqueness, and Global Lipschitz Estimates -/

/-- Backward comparison principle: if `c₁ ≤ c₂` and `z₁ σ₂ ≤ z₂ σ₂`, then `z₁ ≤ z₂` throughout
`[σ₁, σ₂]`. -/
theorem IsSingularSubSol.le_of_le_right {σ₁ σ₂ c₁ c₂ : ℝ} {h Q z₁ z₂ : ℝ → ℝ}
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ)
    (hz₁ : IsSingularSubSol σ₁ σ₂ h Q c₁ z₁) (hz₂ : IsSingularSubSol σ₁ σ₂ h Q c₂ z₂)
    (hc : c₁ ≤ c₂) (hright : z₁ σ₂ ≤ z₂ σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, z₁ φ ≤ z₂ φ := fun φ hφ ↦ by
  suffices 0 ≤ z₂ φ - z₁ φ by linarith
  refine nonneg_of_nonneg_right_of_deriv_nonpos (hz₂.1.sub hz₁.1) (sub_nonneg.mpr hright)
    (fun t ht ↦ (hz₂.2 t ht).2.sub (hz₁.2 t ht).2) (fun t ht hneg ↦ ?_) φ hφ
  have h1 := (hz₁.2 t ht).1; have h2 := (hz₂.2 t ht).1
  have heq : (h t - c₂ - Q t / z₂ t) - (h t - c₁ - Q t / z₁ t) =
      (c₁ - c₂) + Q t * (z₂ t - z₁ t) / (z₁ t * z₂ t) := by field_simp [h1.ne, h2.ne]; ring
  rw [heq]
  have hterm : Q t * (z₂ t - z₁ t) / (z₁ t * z₂ t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hQ_pos t ht).le (show z₂ t - z₁ t < 0 from hneg).le)
      (mul_pos_of_neg_of_neg h1 h2).le
  linarith

/-- Backward uniqueness: two solutions with the same speed `c` and the same right boundary value
at `σ₂` coincide on `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.eqOn_of_eq_right {σ₁ σ₂ c : ℝ} {h Q z₁ z₂ : ℝ → ℝ}
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ)
    (hz₁ : IsSingularSubSol σ₁ σ₂ h Q c z₁) (hz₂ : IsSingularSubSol σ₁ σ₂ h Q c z₂)
    (hright : z₁ σ₂ = z₂ σ₂) :
    EqOn z₁ z₂ (Icc σ₁ σ₂) := fun φ hφ ↦
  le_antisymm (hz₁.le_of_le_right hQ_pos hz₂ le_rfl hright.le φ hφ)
    (hz₂.le_of_le_right hQ_pos hz₁ le_rfl hright.ge φ hφ)

/-- Lipschitz dependence in the speed parameter `c`: for `c₁ ≤ c₂` and equal right boundary values,
`z₂ φ - z₁ φ ≤ (c₂ - c₁) * (σ₂ - φ)` on `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.sub_le_mul_of_le_c {σ₁ σ₂ c₁ c₂ : ℝ} {h Q z₁ z₂ : ℝ → ℝ}
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ)
    (hz₁ : IsSingularSubSol σ₁ σ₂ h Q c₁ z₁) (hz₂ : IsSingularSubSol σ₁ σ₂ h Q c₂ z₂)
    (hc : c₁ ≤ c₂) (hright : z₁ σ₂ = z₂ σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, z₂ φ - z₁ φ ≤ (c₂ - c₁) * (σ₂ - φ) := by
  have hle := hz₁.le_of_le_right hQ_pos hz₂ hc hright.le
  have hg_mono : MonotoneOn (fun φ ↦ (z₂ φ - z₁ φ) + (c₂ - c₁) * φ) (Icc σ₁ σ₂) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc σ₁ σ₂)
      ((hz₂.1.sub hz₁.1).add (continuousOn_const.mul continuousOn_id))
      (fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        exact ((hz₂.2 φ hφ).2.sub (hz₁.2 φ hφ).2).add ((hasDerivAt_id φ).const_mul (c₂ - c₁)))
      (fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        have h1 := (hz₁.2 φ hφ).1; have h2 := (hz₂.2 φ hφ).1
        have heq : (h φ - c₂ - Q φ / z₂ φ) - (h φ - c₁ - Q φ / z₁ φ) + (c₂ - c₁) * 1 =
            Q φ * (z₂ φ - z₁ φ) / (z₁ φ * z₂ φ) := by field_simp [h1.ne, h2.ne]; ring
        rw [heq]
        exact div_nonneg (mul_nonneg (hQ_pos φ hφ).le
          (sub_nonneg.mpr (hle φ (Ioo_subset_Icc_self hφ)))) (mul_pos_of_neg_of_neg h1 h2).le)
  intro φ hφ
  have := hg_mono hφ (right_mem_Icc.mpr (hφ.1.trans hφ.2)) hφ.2
  dsimp only at this; linarith [hright]

/-- Contraction in the right boundary value: for equal speed `c` and `z₁ σ₂ ≤ z₂ σ₂`,
`z₂ φ - z₁ φ ≤ z₂ σ₂ - z₁ σ₂` throughout `[σ₁, σ₂]`. -/
theorem IsSingularSubSol.sub_le_sub_right {σ₁ σ₂ c : ℝ} {h Q z₁ z₂ : ℝ → ℝ}
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ)
    (hz₁ : IsSingularSubSol σ₁ σ₂ h Q c z₁) (hz₂ : IsSingularSubSol σ₁ σ₂ h Q c z₂)
    (hright : z₁ σ₂ ≤ z₂ σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, z₂ φ - z₁ φ ≤ z₂ σ₂ - z₁ σ₂ := by
  have hle := hz₁.le_of_le_right hQ_pos hz₂ le_rfl hright
  have hw_mono : MonotoneOn (fun φ ↦ z₂ φ - z₁ φ) (Icc σ₁ σ₂) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Icc σ₁ σ₂) (hz₂.1.sub hz₁.1)
      (fun φ hφ ↦ by rw [interior_Icc] at hφ; exact (hz₂.2 φ hφ).2.sub (hz₁.2 φ hφ).2)
      (fun φ hφ ↦ by
        rw [interior_Icc] at hφ
        have h1 := (hz₁.2 φ hφ).1; have h2 := (hz₂.2 φ hφ).1
        have heq : (h φ - c - Q φ / z₂ φ) - (h φ - c - Q φ / z₁ φ) =
            Q φ * (z₂ φ - z₁ φ) / (z₁ φ * z₂ φ) := by field_simp [h1.ne, h2.ne]; ring
        rw [heq]
        exact div_nonneg (mul_nonneg (hQ_pos φ hφ).le
          (sub_nonneg.mpr (hle φ (Ioo_subset_Icc_self hφ)))) (mul_pos_of_neg_of_neg h1 h2).le)
  intro φ hφ; exact hw_mono hφ (right_mem_Icc.mpr (hφ.1.trans hφ.2)) hφ.2

/-- Lower-barrier comparison principle: if `v` is continuous on `[σ₁, σ₂]`, strictly negative on
`(σ₁, σ₂)` with derivative `v' φ ≥ h φ - c - Q φ / v φ`, and `v σ₂ ≤ z σ₂`, then `v ≤ z` on
`[σ₁, σ₂]`. -/
theorem IsSingularSubSol.le_of_lower_barrier {σ₁ σ₂ c : ℝ} {h Q z v v' : ℝ → ℝ}
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hz : IsSingularSubSol σ₁ σ₂ h Q c z)
    (hv_cont : ContinuousOn v (Icc σ₁ σ₂))
    (hv_diff : ∀ φ ∈ Ioo σ₁ σ₂, v φ < 0 ∧ HasDerivAt v (v' φ) φ ∧ h φ - c - Q φ / v φ ≤ v' φ)
    (hright : v σ₂ ≤ z σ₂) :
    ∀ φ ∈ Icc σ₁ σ₂, v φ ≤ z φ := fun φ hφ ↦ by
  suffices 0 ≤ z φ - v φ by linarith
  refine nonneg_of_nonneg_right_of_deriv_nonpos (hz.1.sub hv_cont) (sub_nonneg.mpr hright)
    (fun t ht ↦ (hz.2 t ht).2.sub (hv_diff t ht).2.1) (fun t ht hneg ↦ ?_) φ hφ
  have hz_neg := (hz.2 t ht).1; have hv_neg := (hv_diff t ht).1
  have hstep : (h t - c - Q t / z t) - (h t - c - Q t / v t) =
      Q t * (z t - v t) / (v t * z t) := by field_simp [hv_neg.ne, hz_neg.ne]; ring
  have hterm : Q t * (z t - v t) / (v t * z t) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (hQ_pos t ht).le (show z t - v t < 0 from hneg).le)
      (mul_pos_of_neg_of_neg hv_neg hz_neg).le
  linarith [(hv_diff t ht).2.2]

/-! ## Section 3: Existence and Uniqueness for `s < 0` and `s = 0` -/

private lemma exists_singularSubSol_subinterval {σ₁ σ₂ a c s : ℝ} {h Q : ℝ → ℝ}
    (hσa : σ₁ < a) (ha2 : a < σ₂)
    (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hs : s < 0) :
    ∃ z : ℝ → ℝ, ContinuousOn z (Icc a σ₂) ∧ z σ₂ = s ∧
      (∀ φ ∈ Icc a σ₂, z φ < 0) ∧
      (∀ φ ∈ Ioo a σ₂, HasDerivAt z (h φ - c - Q φ / z φ) φ) := by
  have hσ := hσa.trans ha2; let T : ℝ := σ₂ - a; have hT : 0 < T := sub_pos.mpr ha2
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  have hMh_nn : 0 ≤ Mh := (norm_nonneg _).trans (hMh σ₂ (right_mem_Icc.mpr hσ.le))
  have hMQ_nn : 0 ≤ MQ := (norm_nonneg _).trans (hMQ σ₂ (right_mem_Icc.mpr hσ.le))
  let M : ℝ := |c| + Mh + 1; have hM_pos : 0 < M := by positivity
  let ε : ℝ := min (T / 2) ((-s) / (2 * M))
  have hε_pos : 0 < ε := lt_min (half_pos hT) (div_pos (neg_pos.mpr hs) (by positivity))
  have hI_sub : Icc a (σ₂ - ε) ⊆ Ioo σ₁ σ₂ := fun φ hφ ↦ ⟨hσa.trans_le hφ.1, by linarith [hφ.2]⟩
  obtain ⟨φ_min, hφ_min_mem, hφ_min_le⟩ := isCompact_Icc.exists_isMinOn
    ⟨a, le_rfl, by dsimp [T, ε]; linarith [min_le_left ((σ₂ - a) / 2) ((-s) / (2 * M))]⟩
    (hQ.mono (hI_sub.trans Ioo_subset_Icc_self))
  let q_min : ℝ := Q φ_min; have hq_min_pos : 0 < q_min := hQ_pos φ_min (hI_sub hφ_min_mem)
  let δ : ℝ := min ((-s) / 2) (q_min / (2 * M))
  have hδ_pos : 0 < δ := lt_min (half_pos (neg_pos.mpr hs)) (div_pos hq_min_pos (by positivity))
  let F : ℝ → ℝ → ℝ := fun t u ↦ (c - h (σ₂ - t)) + Q (σ₂ - t) / min u (-δ)
  have hmin_neg : ∀ u, min u (-δ) < 0 := fun u ↦ (min_le_right u (-δ)).trans_lt (by linarith)
  let L : ℝ := M + MQ / δ; let R : ℝ := L * T + 1
  have hmap : ∀ t ∈ Icc 0 T, σ₂ - t ∈ Icc σ₁ σ₂ := fun t ht ↦
    ⟨by dsimp [T] at ht; linarith [ht.2, hσa], by linarith [ht.1]⟩
  have hF_cont : ContinuousOn (uncurry F) (Icc 0 T ×ˢ closedBall s R) := by
    have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ σ₂ - p.1) (Icc 0 T ×ˢ closedBall s R) :=
      (continuous_const.sub continuous_fst).continuousOn
    exact (continuousOn_const.sub (hh.comp hfst fun p hp ↦ hmap p.1 hp.1)).add
      ((hQ.comp hfst fun p hp ↦ hmap p.1 hp.1).div
        (continuous_snd.min continuous_const).continuousOn
        fun p _ ↦ (hmin_neg p.2).ne)
  have hF_bound : ∀ t ∈ Icc 0 T, ∀ u ∈ closedBall s R, ‖F t u‖ ≤ L := fun t ht u _ ↦ by
    have hφ := hmap t ht
    have hch : |c - h (σ₂ - t)| ≤ M := by
      have hb : |h (σ₂ - t)| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh (σ₂ - t) hφ
      have htri := abs_sub c (h (σ₂ - t)); dsimp [M]; linarith
    have hdiv : |Q (σ₂ - t) / min u (-δ)| ≤ MQ / δ := by
      rw [abs_div]
      refine div_le_div₀ hMQ_nn (by simpa [Real.norm_eq_abs] using hMQ (σ₂ - t) hφ) hδ_pos ?_
      rw [abs_of_neg (hmin_neg u)]; linarith [min_le_right u (-δ)]
    rw [Real.norm_eq_abs]; exact (abs_add_le _ _).trans (add_le_add hch hdiv)
  obtain ⟨u, hu_cont, hu0, _, hu_deriv⟩ :=
    ODE.exists_eq_forall_mem_Icc_hasDerivWithinAt_of_continuousOn
      (left_mem_Icc.mpr hT.le) (by positivity : 0 ≤ R) (by positivity : 0 ≤ L)
      (by rw [sub_zero, sub_self, max_eq_left hT.le]; dsimp [R]; linarith) hF_cont hF_bound
  have hQ_nn : ∀ t ∈ Icc 0 T, 0 ≤ Q (σ₂ - t) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht.1 with rfl | hpos
    · simp [hQ2]
    · exact (hQ_pos (σ₂ - t) ⟨by dsimp [T] at ht; linarith [ht.2, hσa], by linarith⟩).le
  have hch_le : ∀ t ∈ Icc 0 T, c - h (σ₂ - t) ≤ M := fun t ht ↦ by
    have hb : |h (σ₂ - t)| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh (σ₂ - t) (hmap t ht)
    dsimp [M]; linarith [le_abs_self c, neg_le_abs (h (σ₂ - t))]
  have hε_le_T : ε ≤ T := (min_le_left _ _).trans (by linarith)
  have hu_le_eps : ∀ t ∈ Icc 0 ε, u t ≤ -δ := fun t ht ↦ by
    have hanti : AntitoneOn (fun τ ↦ u τ - M * τ) (Icc 0 ε) :=
      antitoneOn_of_hasDerivAt_nonpos (convex_Icc 0 ε)
        (hu_cont.sub (continuous_const.mul continuous_id)).continuousOn
        (fun τ hτ ↦ by
          rw [interior_Icc] at hτ
          exact ((hu_deriv τ ⟨hτ.1.le, hτ.2.le.trans hε_le_T⟩).hasDerivAt
            (Icc_mem_nhds hτ.1 (hτ.2.trans_le hε_le_T))).sub ((hasDerivAt_id τ).const_mul M))
        (fun τ hτ ↦ by
          rw [interior_Icc] at hτ
          have hτT : τ ∈ Icc 0 T := ⟨hτ.1.le, hτ.2.le.trans hε_le_T⟩
          have hdiv := div_nonpos_of_nonneg_of_nonpos (hQ_nn τ hτT) (hmin_neg (u τ)).le
          dsimp [F]; linarith [hch_le τ hτT])
    have hle0 := hanti (left_mem_Icc.mpr hε_pos.le) ht ht.1
    simp only [hu0, mul_zero, sub_zero] at hle0
    have hMε : M * ε ≤ (-s) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le).trans_eq
        (by field_simp [hM_pos.ne'])
    linarith [mul_le_mul_of_nonneg_left ht.2 hM_pos.le, min_le_left ((-s) / 2) (q_min / (2 * M))]
  have hu_le_all : ∀ t ∈ Icc 0 T, u t ≤ -δ := fun t ht ↦ by
    by_cases hte : t ≤ ε
    · exact hu_le_eps t ⟨ht.1, hte⟩
    · push Not at hte; by_contra hgt; push Not at hgt
      let S : Set ℝ := {τ ∈ Icc ε t | u τ ≤ -δ}
      have hS_bdd : BddAbove S := ⟨t, fun τ hτ ↦ hτ.1.2⟩
      have hτ₀_mem : sSup S ∈ S :=
        (hu_cont.continuousOn.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic).csSup_mem
          ⟨ε, ⟨le_rfl, hte.le⟩, hu_le_eps ε (right_mem_Icc.mpr hε_pos.le)⟩ hS_bdd
      have hτ₀_lt : sSup S < t := lt_of_le_of_ne hτ₀_mem.1.2 fun h ↦ by linarith [h ▸ hτ₀_mem.2]
      have hu_gt : ∀ τ ∈ Ioo (sSup S) t, -δ < u τ := fun τ hτ ↦ by
        by_contra hle; push Not at hle
        exact (le_csSup hS_bdd ⟨⟨hτ₀_mem.1.1.trans hτ.1.le, hτ.2.le⟩, hle⟩).not_gt hτ.1
      have hanti : AntitoneOn u (Icc (sSup S) t) :=
        antitoneOn_of_hasDerivAt_nonpos (convex_Icc (sSup S) t) hu_cont.continuousOn
          (fun τ hτ ↦ by
            rw [interior_Icc] at hτ
            have hτT : τ ∈ Ioo 0 T :=
              ⟨hε_pos.trans_le (hτ₀_mem.1.1.trans hτ.1.le), hτ.2.trans_le ht.2⟩
            exact (hu_deriv τ (Ioo_subset_Icc_self hτT)).hasDerivAt (Icc_mem_nhds hτT.1 hτT.2))
          (fun τ hτ ↦ by
            rw [interior_Icc] at hτ
            have hτT : τ ∈ Ioo 0 T :=
              ⟨hε_pos.trans_le (hτ₀_mem.1.1.trans hτ.1.le), hτ.2.trans_le ht.2⟩
            have hmem : σ₂ - τ ∈ Icc a (σ₂ - ε) :=
              ⟨by dsimp [T] at ht; linarith [hτ.2, ht.2], by linarith [hτ₀_mem.1.1, hτ.1]⟩
            have hQ_ge := hφ_min_le hmem
            have hq_div : 2 * M ≤ q_min / δ := (le_div_iff₀ hδ_pos).mpr <|
              (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
                (mul_div_cancel₀ q_min (by positivity))
            dsimp [F]; rw [min_eq_right (hu_gt τ hτ).le, div_neg]
            linarith [hch_le τ (Ioo_subset_Icc_self hτT),
              div_le_div_of_nonneg_right hQ_ge hδ_pos.le])
      linarith [hanti (left_mem_Icc.mpr hτ₀_lt.le) (right_mem_Icc.mpr hτ₀_lt.le) hτ₀_lt.le,
        hτ₀_mem.2]
  refine ⟨fun φ ↦ u (σ₂ - φ), (hu_cont.comp (continuous_const.sub continuous_id)).continuousOn,
    by simpa using hu0, fun φ hφ ↦ (hu_le_all (σ₂ - φ)
      ⟨by linarith [hφ.2], by dsimp [T]; linarith [hφ.1]⟩).trans_lt (neg_lt_zero.mpr hδ_pos),
    fun φ hφ ↦ ?_⟩
  have htT : σ₂ - φ ∈ Ioo 0 T := ⟨by linarith [hφ.2], by dsimp [T]; linarith [hφ.1]⟩
  have hcomp := ((hu_deriv (σ₂ - φ) (Ioo_subset_Icc_self htT)).hasDerivAt
    (Icc_mem_nhds htT.1 htT.2)).comp φ ((hasDerivAt_id φ).const_sub σ₂)
  have hval : F (σ₂ - φ) (u (σ₂ - φ)) * (-1) = h φ - c - Q φ / u (σ₂ - φ) := by
    dsimp [F]; rw [min_eq_left (hu_le_all (σ₂ - φ) (Ioo_subset_Icc_self htT)), sub_sub_cancel]; ring
  rwa [hval] at hcomp

private lemma singularSubSol_subinterval_lower_bound {σ₁ σ₂ a c s Mh MQ : ℝ} {h Q z : ℝ → ℝ}
    (hσa : σ₁ < a) (ha2 : a < σ₂)
    (hMh : ∀ φ ∈ Icc σ₁ σ₂, |h φ| ≤ Mh) (hMQ : ∀ φ ∈ Icc σ₁ σ₂, |Q φ| ≤ MQ)
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ)
    (hz_cont : ContinuousOn z (Icc a σ₂)) (hz2 : z σ₂ = s)
    (hz_deriv : ∀ φ ∈ Ioo a σ₂, HasDerivAt z (h φ - c - Q φ / z φ) φ) :
    ∀ φ ∈ Icc a σ₂, min s (-1) - (Mh + |c| + MQ) * (σ₂ - φ) ≤ z φ := by
  have hσ := hσa.trans ha2
  have hMh_nn : 0 ≤ Mh := (abs_nonneg _).trans (hMh σ₂ (right_mem_Icc.mpr hσ.le))
  have hMQ_nn : 0 ≤ MQ := (abs_nonneg _).trans (hMQ σ₂ (right_mem_Icc.mpr hσ.le))
  let K : ℝ := Mh + |c| + MQ; let B : ℝ → ℝ := fun φ ↦ min s (-1) - K * (σ₂ - φ)
  have hB_cont : ContinuousOn B (Icc a σ₂) :=
    continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
  have hB_deriv : ∀ φ, HasDerivAt B K φ := fun φ ↦ by
    simpa [B] using (((hasDerivAt_id φ).const_sub σ₂).const_mul K).const_sub (min s (-1))
  intro φ hφ; suffices 0 ≤ z φ - B φ by linarith
  refine nonneg_of_nonneg_right_of_deriv_nonpos (hz_cont.sub hB_cont)
    (by dsimp [B]; rw [hz2, sub_self, mul_zero, sub_zero]; linarith [min_le_left s (-1)])
    (fun t ht ↦ (hz_deriv t ht).sub (hB_deriv t)) (fun t ht hneg ↦ ?_) φ hφ
  have ht_icc : t ∈ Icc σ₁ σ₂ := ⟨hσa.le.trans ht.1.le, ht.2.le⟩
  have hB_le : B t ≤ -1 := by
    dsimp [B]
    linarith [mul_nonneg (by positivity : 0 ≤ K) (sub_nonneg.mpr ht.2.le), min_le_right s (-1)]
  have hzt_lt : z t < B t := sub_neg.mp hneg
  have hQ_div : -(Q t / z t) ≤ MQ := by
    rw [← div_neg]
    have h1 := div_le_div_of_nonneg_left (hQ_pos t ⟨hσa.trans ht.1, ht.2⟩).le zero_lt_one
      (show 1 ≤ -z t by linarith)
    rw [div_one] at h1; exact h1.trans ((le_abs_self _).trans (hMQ t ht_icc))
  dsimp [K]; linarith [(le_abs_self _).trans (hMh t ht_icc), neg_le_abs c]

/-- Existence and uniqueness of a solution of the singular ODE attaining a negative right value
`s < 0` at `σ₂`. -/
theorem existsUnique_singularSubSol_right {σ₁ σ₂ c s : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hs : s < 0) :
    ∃ z : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c z ∧ z σ₂ = s ∧
      ∀ z' : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c z' → z' σ₂ = s →
        EqOn z' z (Icc σ₁ σ₂) := by
  let a : ℕ → ℝ := fun n ↦ σ₁ + (σ₂ - σ₁) / ((n : ℝ) + 2)
  have ha_gt : ∀ n, σ₁ < a n := fun n ↦ by
    dsimp [a]; linarith [div_pos (sub_pos.mpr hσ) (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
  have ha_lt : ∀ n, a n < σ₂ := fun n ↦ by
    dsimp [a]
    have h2 : (σ₂ - σ₁) / ((n : ℝ) + 2) < σ₂ - σ₁ := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hσ, Nat.cast_nonneg (α := ℝ) n]
    linarith
  have ha_anti : Antitone a := fun m n hmn ↦ by
    dsimp [a]
    have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
    linarith [div_le_div_of_nonneg_left (sub_pos.mpr hσ).le (by positivity) hle]
  have ha_lim : Tendsto a atTop (𝓝 σ₁) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [a, div_eq_mul_inv] using (tendsto_const_nhds (x := σ₁)).add (hinv.const_mul (σ₂ - σ₁))
  choose zn hzn_cont hzn2 hzn_neg hzn_deriv using fun n ↦
    exists_singularSubSol_subinterval (c := c) (ha_gt n) (ha_lt n) hh hQ hQ_pos hQ2 hs
  have hzn_agree : ∀ {m n : ℕ}, m ≤ n → EqOn (zn n) (zn m) (Icc (a m) σ₂) := fun {m n} hmn ↦
    IsSingularSubSol.eqOn_of_eq_right
      (hz₁ := ⟨(hzn_cont n).mono (Icc_subset_Icc_left (ha_anti hmn)), fun φ hφ ↦
        ⟨hzn_neg n φ (Icc_subset_Icc_left (ha_anti hmn) (Ioo_subset_Icc_self hφ)),
          hzn_deriv n φ (Ioo_subset_Ioo_left (ha_anti hmn) hφ)⟩⟩)
      (hz₂ := ⟨hzn_cont m, fun φ hφ ↦ ⟨hzn_neg m φ (Ioo_subset_Icc_self hφ), hzn_deriv m φ hφ⟩⟩)
      (fun φ hφ ↦ hQ_pos φ ⟨(ha_gt m).trans hφ.1, hφ.2⟩) (by rw [hzn2 n, hzn2 m])
  have hex_idx : ∀ φ ∈ Ioc σ₁ σ₂, ∃ n : ℕ, a n < φ := fun φ hφ ↦
    (ha_lim.eventually (gt_mem_nhds hφ.1)).exists
  classical
  let z₀ : ℝ → ℝ := fun φ ↦
    if hφ : φ ∈ Ioc σ₁ σ₂ then zn (hex_idx φ hφ).choose φ else 0
  have hz₀_eq : ∀ n, EqOn z₀ (zn n) (Ioc (a n) σ₂) := fun n φ hφ ↦ by
    have hφ_ioc : φ ∈ Ioc σ₁ σ₂ := ⟨(ha_gt n).trans hφ.1, hφ.2⟩
    dsimp [z₀]; rw [dite_eq_left_of_eq_true (eq_true hφ_ioc)]
    rcases le_total n (hex_idx φ hφ_ioc).choose with hnk | hkn
    · exact hzn_agree hnk ⟨hφ.1.le, hφ.2⟩
    · exact (hzn_agree hkn ⟨(hex_idx φ hφ_ioc).choose_spec.le, hφ.2⟩).symm
  have hz₀_cont_ioc : ContinuousOn z₀ (Ioc σ₁ σ₂) := fun φ hφ ↦ by
    obtain ⟨n, hn⟩ := hex_idx φ hφ
    have hnhds : Ioc (a n) σ₂ ∈ 𝓝[Ioc σ₁ σ₂] φ :=
      mem_nhdsWithin.mpr ⟨Ioi (a n), isOpen_Ioi, hn, fun x hx ↦ ⟨hx.1, hx.2.2⟩⟩
    have hc_n : ContinuousWithinAt (zn n) (Ioc σ₁ σ₂) φ := by
      have h1 := (hzn_cont n φ ⟨hn.le, hφ.2⟩).mono (Ioc_subset_Icc_self (a := a n) (b := σ₂))
      have heq_f : 𝓝[Ioc σ₁ σ₂] φ = 𝓝[Ioc (a n) σ₂] φ :=
        nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
          Filter.eventually_of_mem (Ioi_mem_nhds hn) fun x hx ↦
            ⟨fun h ↦ ⟨hx, h.2⟩, fun h ↦ ⟨(ha_gt n).trans h.1, h.2⟩⟩
      rwa [ContinuousWithinAt, heq_f]
    exact hc_n.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hnhds (hz₀_eq n))
      (hz₀_eq n ⟨hn, hφ.2⟩)
  have hz₀_neg : ∀ φ ∈ Ioc σ₁ σ₂, z₀ φ < 0 := fun φ hφ ↦ by
    obtain ⟨n, hn⟩ := hex_idx φ hφ; rw [hz₀_eq n ⟨hn, hφ.2⟩]; exact hzn_neg n φ ⟨hn.le, hφ.2⟩
  have hz₀_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt z₀ (h φ - c - Q φ / z₀ φ) φ := fun φ hφ ↦ by
    obtain ⟨n, hn⟩ := hex_idx φ (Ioo_subset_Ioc_self hφ)
    have hd := (hzn_deriv n φ ⟨hn, hφ.2⟩).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hn hφ.2) fun x hx ↦
        hz₀_eq n (Ioo_subset_Ioc_self hx))
    rwa [← hz₀_eq n ⟨hn, hφ.2.le⟩] at hd
  obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
  have hMh' : ∀ φ ∈ Icc σ₁ σ₂, |h φ| ≤ Mh := fun φ hφ ↦ by simpa [Real.norm_eq_abs] using hMh φ hφ
  have hMQ' : ∀ φ ∈ Icc σ₁ σ₂, |Q φ| ≤ MQ := fun φ hφ ↦ by simpa [Real.norm_eq_abs] using hMQ φ hφ
  have hz₀_bdd : ∀ φ ∈ Ioc σ₁ σ₂, min s (-1) - (Mh + |c| + MQ) * (σ₂ - σ₁) ≤ z₀ φ := fun φ hφ ↦ by
    obtain ⟨n, hn⟩ := hex_idx φ hφ; rw [hz₀_eq n ⟨hn, hφ.2⟩]
    have hlb := singularSubSol_subinterval_lower_bound (ha_gt n) (ha_lt n) hMh' hMQ' hQ_pos
      (hzn_cont n) (hzn2 n) (hzn_deriv n) φ ⟨hn.le, hφ.2⟩
    have hK_nn : 0 ≤ Mh + |c| + MQ := by
      have := (abs_nonneg _).trans (hMh' σ₂ (right_mem_Icc.mpr hσ.le))
      have := (abs_nonneg _).trans (hMQ' σ₂ (right_mem_Icc.mpr hσ.le)); positivity
    linarith [mul_le_mul_of_nonneg_left (show σ₂ - φ ≤ σ₂ - σ₁ by linarith [hφ.1]) hK_nn]
  let G : ℝ → ℝ := fun φ ↦ ∫ t in σ₁..φ, (h t - c)
  have hG_cont : ContinuousOn G (Icc σ₁ σ₂) :=
    continuousOn_primitive_Icc hσ.le ((hh.sub continuousOn_const).intervalIntegrable_of_Icc hσ.le)
  let ψ : ℝ → ℝ := fun φ ↦ z₀ φ - G φ
  have hψ_mono : MonotoneOn ψ (Ioo σ₁ σ₂) :=
    monotoneOn_of_hasDerivAt_nonneg (convex_Ioo σ₁ σ₂)
      ((hz₀_cont_ioc.mono Ioo_subset_Ioc_self).sub (hG_cont.mono Ioo_subset_Icc_self))
      (fun φ hφ ↦ by
        rw [interior_Ioo] at hφ
        exact (hz₀_deriv φ hφ).sub
          (integral_hasDerivAt_right_of_continuousOn (hh.sub continuousOn_const) hφ))
      (fun φ hφ ↦ by
        rw [interior_Ioo] at hφ
        linarith [div_neg_of_pos_of_neg (hQ_pos φ hφ) (hz₀_neg φ (Ioo_subset_Ioc_self hφ))])
  obtain ⟨MG, hMG⟩ := isCompact_Icc.exists_bound_of_continuousOn hG_cont
  have hψ_bdd : BddBelow (ψ '' Ioo σ₁ σ₂) := by
    refine ⟨min s (-1) - (Mh + |c| + MQ) * (σ₂ - σ₁) - MG, ?_⟩
    rintro _ ⟨φ, hφ, rfl⟩
    have h2 : G φ ≤ MG := (le_abs_self _).trans (by
      simpa [Real.norm_eq_abs] using hMG φ (Ioo_subset_Icc_self hφ))
    dsimp [ψ]; linarith [hz₀_bdd φ (Ioo_subset_Ioc_self hφ)]
  have hG_lim : Tendsto G (𝓝[>] σ₁) (𝓝 0) := by
    have h1 := ((hG_cont σ₁ (left_mem_Icc.mpr hσ.le)).mono Ioo_subset_Icc_self).tendsto
    rw [show G σ₁ = 0 by dsimp [G]; simp] at h1
    have heq_f : 𝓝[>] σ₁ = 𝓝[Ioo σ₁ σ₂] σ₁ :=
      nhdsWithin_eq_iff_eventuallyEqSet.mpr <|
        Filter.eventually_of_mem (Iio_mem_nhds hσ) fun x hx ↦
          ⟨fun h ↦ ⟨h, hx⟩, fun h ↦ h.1⟩
    rwa [heq_f]
  let L₁ : ℝ := sInf (ψ '' Ioo σ₁ σ₂)
  have hz₀_lim : Tendsto z₀ (𝓝[>] σ₁) (𝓝 L₁) := by
    have hadd := (hψ_mono.tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hσ) hψ_bdd).add hG_lim
    simp only [add_zero] at hadd; exact hadd.congr fun φ ↦ by dsimp [ψ]; ring
  let z : ℝ → ℝ := update z₀ σ₁ L₁
  have hz_cont : ContinuousOn z (Icc σ₁ σ₂) := by
    rw [continuousOn_update_iff, Icc_sdiff_left]
    exact ⟨hz₀_cont_ioc, fun _ ↦ hz₀_lim.mono_left (nhdsWithin_mono σ₁ fun _ h ↦ h.1)⟩
  have hz_sol : IsSingularSubSol σ₁ σ₂ h Q c z := ⟨hz_cont, fun φ hφ ↦ by
    have hval : z φ = z₀ φ := update_of_ne hφ.1.ne' L₁ z₀
    exact ⟨hval ▸ hz₀_neg φ (Ioo_subset_Ioc_self hφ), hval ▸ (hz₀_deriv φ hφ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hφ.1) fun x hx ↦ update_of_ne hx.ne' L₁ z₀)⟩⟩
  have hz2 : z σ₂ = s := by
    dsimp [z]; rw [update_of_ne hσ.ne', hz₀_eq 0 ⟨ha_lt 0, le_rfl⟩, hzn2 0]
  exact ⟨z, hz_sol, hz2, fun z' hz' hz'2 ↦ hz'.eqOn_of_eq_right hQ_pos hz_sol (by rw [hz'2, hz2])⟩

/-- Canonical solution of the singular ODE attaining a negative value `s < 0` at `σ₂`.
Outside the standing hypotheses, defaults to `0`. -/
@[nolint defsWithUnderscore]
def singularSubSolRight (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) (c s : ℝ) : ℝ → ℝ :=
  @dite _ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0 ∧ s < 0) (Classical.propDecidable _)
    (fun H ↦ (existsUnique_singularSubSol_right (c := c) H.1 H.2.1 H.2.2.1 H.2.2.2.1
      H.2.2.2.2.1 H.2.2.2.2.2).choose)
    (fun _ ↦ 0)

/-- `singularSubSolRight` solves the singular ODE under the standing hypotheses. -/
theorem isSingularSubSol_singularSubSolRight {σ₁ σ₂ c s : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hs : s < 0) :
    IsSingularSubSol σ₁ σ₂ h Q c (singularSubSolRight σ₁ σ₂ h Q c s) := by
  have H : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0 ∧ s < 0 := ⟨hσ, hh, hQ, hQ_pos, hQ2, hs⟩
  rw [singularSubSolRight, dite_eq_left_of_eq_true (eq_true H)]
  exact (existsUnique_singularSubSol_right (c := c) hσ hh hQ hQ_pos hQ2 hs).choose_spec.1

/-- `singularSubSolRight` attains the prescribed right boundary value `s` at `σ₂`. -/
theorem singularSubSolRight_right {σ₁ σ₂ c s : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hs : s < 0) :
    singularSubSolRight σ₁ σ₂ h Q c s σ₂ = s := by
  have H : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0 ∧ s < 0 := ⟨hσ, hh, hQ, hQ_pos, hQ2, hs⟩
  rw [singularSubSolRight, dite_eq_left_of_eq_true (eq_true H)]
  exact (existsUnique_singularSubSol_right (c := c) hσ hh hQ hQ_pos hQ2 hs).choose_spec.2.1

/-- Any solution attaining `s < 0` at `σ₂` agrees with `singularSubSolRight` on `[σ₁, σ₂]`. -/
theorem eqOn_singularSubSolRight {σ₁ σ₂ c s : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hs : s < 0)
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hz2 : z σ₂ = s) :
    EqOn z (singularSubSolRight σ₁ σ₂ h Q c s) (Icc σ₁ σ₂) :=
  hz.eqOn_of_eq_right hQ_pos (isSingularSubSol_singularSubSolRight hσ hh hQ hQ_pos hQ2 hs)
    (by rw [hz2, singularSubSolRight_right hσ hh hQ hQ_pos hQ2 hs])

/-- Existence and uniqueness of a solution of the singular ODE vanishing at the right endpoint
`σ₂`. -/
theorem existsUnique_singularSubSol_zero {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) :
    ∃ ζ : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c ζ ∧ ζ σ₂ = 0 ∧
      ∀ ζ' : ℝ → ℝ, IsSingularSubSol σ₁ σ₂ h Q c ζ' → ζ' σ₂ = 0 →
        EqOn ζ' ζ (Icc σ₁ σ₂) := by
  let s : ℕ → ℝ := fun n ↦ -1 / ((n : ℝ) + 1)
  have hs_neg : ∀ n, s n < 0 := fun n ↦ div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have hs_mono : Monotone s := fun m n hmn ↦ by
    dsimp [s]
    have hle : (m : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hmn 1
    have hdiv := div_le_div_of_nonneg_left zero_le_one (by positivity) hle
    linarith [neg_div ((m : ℝ) + 1) (1 : ℝ), neg_div ((n : ℝ) + 1) (1 : ℝ)]
  have hs_lim : Tendsto s atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [s, div_eq_mul_inv] using hinv.neg
  let zn : ℕ → ℝ → ℝ := fun n ↦ singularSubSolRight σ₁ σ₂ h Q c (s n)
  have hzn_sol : ∀ n, IsSingularSubSol σ₁ σ₂ h Q c (zn n) := fun n ↦
    isSingularSubSol_singularSubSolRight hσ hh hQ hQ_pos hQ2 (hs_neg n)
  have hzn2 : ∀ n, zn n σ₂ = s n := fun n ↦
    singularSubSolRight_right hσ hh hQ hQ_pos hQ2 (hs_neg n)
  have hzn_mono : ∀ {m n}, m ≤ n → ∀ φ ∈ Icc σ₁ σ₂, zn m φ ≤ zn n φ := fun {m n} hmn φ hφ ↦
    (hzn_sol m).le_of_le_right hQ_pos (hzn_sol n) le_rfl
      (by rw [hzn2 m, hzn2 n]; exact hs_mono hmn) φ hφ
  have hzn_diff : ∀ {m n}, m ≤ n → ∀ φ ∈ Icc σ₁ σ₂, zn n φ - zn m φ ≤ s n - s m :=
    fun {m n} hmn φ hφ ↦ by
      have h := (hzn_sol m).sub_le_sub_right hQ_pos (hzn_sol n)
        (by rw [hzn2 m, hzn2 n]; exact hs_mono hmn) φ hφ
      rwa [hzn2 m, hzn2 n] at h
  let ζ : ℝ → ℝ := fun φ ↦ sSup (range fun n ↦ zn n φ)
  have hzn_le_ζ : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, zn n φ ≤ ζ φ := fun n φ hφ ↦
    le_csSup ⟨0, by rintro _ ⟨k, rfl⟩; exact (hzn_sol k).nonpos_on_Icc hσ φ hφ⟩ ⟨n, rfl⟩
  have hζ_sub_zn : ∀ n, ∀ φ ∈ Icc σ₁ σ₂, ζ φ - zn n φ ≤ -s n := fun n φ hφ ↦ by
    have hsup_le : ζ φ ≤ zn n φ - s n := csSup_le (range_nonempty _) <| by
      rintro _ ⟨m, rfl⟩
      rcases le_total n m with hnm | hmn
      · linarith [hzn_diff hnm φ hφ, hs_neg m]
      · linarith [hzn_mono hmn φ hφ, hs_neg n]
    linarith
  have h_unif : TendstoUniformlyOn zn ζ atTop (Icc σ₁ σ₂) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    have hneg_lim : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs_lim.neg
    filter_upwards [hneg_lim.eventually (gt_mem_nhds hε)] with n hn φ hφ
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hzn_le_ζ n φ hφ))]
    exact (hζ_sub_zn n φ hφ).trans_lt hn
  have hζ_cont : ContinuousOn ζ (Icc σ₁ σ₂) :=
    h_unif.continuousOn (Frequently.of_forall fun n ↦ (hzn_sol n).1)
  have hζ2 : ζ σ₂ = 0 :=
    tendsto_nhds_unique (h_unif.tendsto_at (right_mem_Icc.mpr hσ.le)) (by simpa [hzn2] using hs_lim)
  have hζ_neg : ∀ φ ∈ Ioo σ₁ σ₂, ζ φ < 0 := fun φ₀ hφ₀ ↦ by
    let φ₁ : ℝ := (φ₀ + σ₂) / 2
    have hφ₀_lt : φ₀ < φ₁ := by dsimp [φ₁]; linarith [hφ₀.2]
    have hφ₁_lt : φ₁ < σ₂ := by dsimp [φ₁]; linarith [hφ₀.2]
    have hI_sub : Icc φ₀ φ₁ ⊆ Ioo σ₁ σ₂ := fun x hx ↦
      ⟨hφ₀.1.trans_le hx.1, hx.2.trans_lt hφ₁_lt⟩
    obtain ⟨x_min, hx_min_mem, hx_min_le⟩ := isCompact_Icc.exists_isMinOn
      ⟨φ₀, le_rfl, hφ₀_lt.le⟩ (hQ.mono (hI_sub.trans Ioo_subset_Icc_self))
    let q₀ : ℝ := Q x_min; have hq₀_pos : 0 < q₀ := hQ_pos x_min (hI_sub hx_min_mem)
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hMh_nn : 0 ≤ Mh := (norm_nonneg _).trans (hMh σ₂ (right_mem_Icc.mpr hσ.le))
    let M : ℝ := Mh + |c| + 1; let r : ℝ := min 1 (q₀ / ((M + 2) * (φ₁ - φ₀)))
    have hr_pos : 0 < r := lt_min zero_lt_one (div_pos hq₀_pos (mul_pos (by positivity)
      (sub_pos.mpr hφ₀_lt)))
    let b : ℝ → ℝ := fun x ↦ -r * (φ₁ - x)
    have hzn_le_b : ∀ n, zn n φ₀ ≤ b φ₀ := fun n ↦ by
      suffices 0 ≤ b φ₀ - zn n φ₀ by linarith
      refine nonneg_of_nonneg_right_of_deriv_nonpos
        ((continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).sub
          ((hzn_sol n).1.mono (hI_sub.trans Ioo_subset_Icc_self)))
        (by dsimp [b]; rw [sub_self, mul_zero, zero_sub]
            exact neg_nonneg.mpr ((hzn_sol n).2 φ₁ ⟨hφ₀.1.trans hφ₀_lt, hφ₁_lt⟩).1.le)
        (fun t ht ↦ hasDerivAt_neg_mul_const_sub.sub
          ((hzn_sol n).2 t (hI_sub (Ioo_subset_Icc_self ht))).2)
        (fun t ht hneg ↦ ?_) φ₀ (left_mem_Icc.mpr hφ₀_lt.le)
      have ht' := hI_sub (Ioo_subset_Icc_self ht)
      have hzt_neg := ((hzn_sol n).2 t ht').1; have hbt_lt : b t < zn n t := sub_neg.mp hneg
      have hneg_zt_le : -zn n t ≤ r * (φ₁ - φ₀) := by
        have h2 : -b t = r * (φ₁ - t) := by dsimp [b]; ring
        linarith [mul_le_mul_of_nonneg_left (show φ₁ - t ≤ φ₁ - φ₀ by linarith [ht.1]) hr_pos.le]
      have hdiv_ge : M + 2 ≤ Q t / (-zn n t) := by
        have h1 : (M + 2) * (r * (φ₁ - φ₀)) ≤ q₀ := by
          have := (le_div_iff₀ (mul_pos (by positivity : 0 < M + 2) (sub_pos.mpr hφ₀_lt))).mp
            (min_le_right 1 (q₀ / ((M + 2) * (φ₁ - φ₀))))
          linarith
        calc M + 2 ≤ q₀ / (r * (φ₁ - φ₀)) :=
              (le_div_iff₀ (mul_pos hr_pos (sub_pos.mpr hφ₀_lt))).mpr h1
          _ ≤ q₀ / (-zn n t) :=
              div_le_div_of_nonneg_left hq₀_pos.le (neg_pos.mpr hzt_neg) hneg_zt_le
          _ ≤ Q t / (-zn n t) := div_le_div_of_nonneg_right
              (hx_min_le (Ioo_subset_Icc_self ht)) (neg_pos.mpr hzt_neg).le
      have hht_ge : -M ≤ h t - c := by
        have h1 : |h t| ≤ Mh := by simpa [Real.norm_eq_abs] using hMh t (Ioo_subset_Icc_self ht')
        dsimp [M]; linarith [neg_le_abs (h t), le_abs_self c]
      have hneg_div : -(Q t / zn n t) = Q t / (-zn n t) := by rw [div_neg]
      have hr_le1 : r ≤ 1 := min_le_left _ _
      linarith
    exact (csSup_le (range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact hzn_le_b n)).trans_lt
      (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hr_pos) (sub_pos.mpr hφ₀_lt))
  have hζ_deriv : ∀ φ ∈ Ioo σ₁ σ₂, HasDerivAt ζ (h φ - c - Q φ / ζ φ) φ := fun φ hφ ↦ by
    let a : ℝ := (σ₁ + φ) / 2; let b : ℝ := (φ + σ₂) / 2
    have ha_gt : σ₁ < a := by dsimp [a]; linarith [hφ.1]
    have ha_lt : a < φ := by dsimp [a]; linarith [hφ.1]
    have hb_gt : φ < b := by dsimp [b]; linarith [hφ.2]
    have hb_lt : b < σ₂ := by dsimp [b]; linarith [hφ.2]
    have hI_sub : Icc a b ⊆ Ioo σ₁ σ₂ := fun x hx ↦ ⟨ha_gt.trans_le hx.1, hx.2.trans_lt hb_lt⟩
    have hI_icc := hI_sub.trans Ioo_subset_Icc_self
    obtain ⟨x_max, hx_max_mem, hx_max_ge⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨a, le_rfl, (ha_lt.trans hb_gt).le⟩ (hζ_cont.mono hI_icc)
    let η : ℝ := -ζ x_max; have hη_pos : 0 < η := neg_pos.mpr (hζ_neg x_max (hI_sub hx_max_mem))
    obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn hQ
    have hMQ_nn : 0 ≤ MQ := (norm_nonneg _).trans (hMQ σ₂ (right_mem_Icc.mpr hσ.le))
    have hint_rhs : ContinuousOn (fun t ↦ h t - c - Q t / ζ t) (Icc a b) :=
      ((hh.mono hI_icc).sub continuousOn_const).sub
        ((hQ.mono hI_icc).div (hζ_cont.mono hI_icc) fun t ht ↦ (hζ_neg t (hI_sub ht)).ne)
    have hζ_int : ∀ x ∈ Icc a b, ζ x = ζ a + ∫ t in a..x, (h t - c - Q t / ζ t) := fun x hx ↦ by
      have hsub_ax : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
      have h1 : IntervalIntegrable h volume a x :=
        (hh.mono (hsub_ax.trans hI_icc)).intervalIntegrable_of_Icc hx.1
      have h2 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a x := intervalIntegrable_const
      have h3 : IntervalIntegrable (fun t ↦ Q t / ζ t) volume a x :=
        ((hQ.mono (hsub_ax.trans hI_icc)).div (hζ_cont.mono (hsub_ax.trans hI_icc))
          fun t ht ↦ (hζ_neg t (hI_sub (hsub_ax ht))).ne).intervalIntegrable_of_Icc hx.1
      have hlim_div : Tendsto (fun n ↦ ∫ t in a..x, Q t / zn n t) atTop
          (𝓝 (∫ t in a..x, Q t / ζ t)) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        have hneg_lim : Tendsto (fun n ↦ -s n) atTop (𝓝 0) := by simpa using hs_lim.neg
        have hlim0 : Tendsto (fun n ↦ MQ * (-s n) * (x - a) / η ^ 2) atTop (𝓝 0) := by
          simpa using ((hneg_lim.const_mul MQ).mul_const (x - a)).div_const (η ^ 2)
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds hε))
        refine ⟨N, fun n hn ↦ ?_⟩
        have h3n : IntervalIntegrable (fun t ↦ Q t / zn n t) volume a x :=
          ((hQ.mono (hsub_ax.trans hI_icc)).div ((hzn_sol n).1.mono (hsub_ax.trans hI_icc))
            fun t ht ↦ ((hzn_sol n).2 t (hI_sub (hsub_ax ht))).1.ne).intervalIntegrable_of_Icc hx.1
        rw [Real.dist_eq, ← integral_sub h3n h3]
        have hbnd : ‖∫ t in a..x, (Q t / zn n t - Q t / ζ t)‖ ≤
            (MQ * (-s n) / η ^ 2) * |x - a| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
          rw [uIoc_of_le hx.1] at ht
          have ht_ab : t ∈ Icc a b := hsub_ax (Ioc_subset_Icc_self ht)
          have hzt_neg := ((hzn_sol n).2 t (hI_sub ht_ab)).1
          have hζt_neg := hζ_neg t (hI_sub ht_ab)
          have hd_eq : Q t / zn n t - Q t / ζ t = Q t * (ζ t - zn n t) / (zn n t * ζ t) := by
            field_simp [hzt_neg.ne, hζt_neg.ne]
          rw [hd_eq, Real.norm_eq_abs, abs_div, abs_mul]
          have hsub_le : |ζ t - zn n t| ≤ -s n := by
            rw [abs_of_nonneg (sub_nonneg.mpr (hzn_le_ζ n t (hI_icc ht_ab)))]
            exact hζ_sub_zn n t (hI_icc ht_ab)
          have hprod_ge : η ^ 2 ≤ |zn n t * ζ t| := by
            rw [abs_mul, abs_of_neg hzt_neg, abs_of_neg hζt_neg, sq]
            have hmax : ζ t ≤ ζ x_max := hx_max_ge ht_ab
            have hζ_le : ζ t ≤ -η := by dsimp [η]; linarith
            have hzn_le : zn n t ≤ -η := (hzn_le_ζ n t (hI_icc ht_ab)).trans hζ_le
            exact mul_le_mul (by linarith) (by linarith) hη_pos.le (by linarith)
          exact div_le_div₀ (mul_nonneg hMQ_nn (neg_nonneg.mpr (hs_neg n).le))
            (mul_le_mul (by simpa [Real.norm_eq_abs] using hMQ t (hI_icc ht_ab)) hsub_le
              (abs_nonneg _) hMQ_nn) (sq_pos_of_pos hη_pos) hprod_ge
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hbnd
        exact hbnd.trans_lt ((show MQ * (-s n) / η ^ 2 * (x - a) =
          MQ * (-s n) * (x - a) / η ^ 2 by ring) ▸ hN n hn)
      have heq_n : (fun n ↦ zn n x - zn n a) =
          fun n ↦ (∫ t in a..x, h t) - c * (x - a) - ∫ t in a..x, Q t / zn n t := funext fun n ↦
        (hzn_sol n).integral_eq hσ hh hQ hQ_pos
          (hI_icc (left_mem_Icc.mpr (ha_lt.trans hb_gt).le)) (hI_icc hx)
      have hlimit_eq := tendsto_nhds_unique
        (heq_n ▸ ((h_unif.tendsto_at (hI_icc hx)).sub
          (h_unif.tendsto_at (hI_icc (left_mem_Icc.mpr (ha_lt.trans hb_gt).le)))))
        (tendsto_const_nhds.sub hlim_div)
      rw [integral_sub (h1.sub h2) h3, integral_sub h1 h2, intervalIntegral.integral_const,
        smul_eq_mul, mul_comm]; linarith
    have hderiv_int := integral_hasDerivAt_right_of_continuousOn hint_rhs ⟨ha_lt, hb_gt⟩
    exact (by simpa using hderiv_int.const_add (ζ a) :
      HasDerivAt (fun x ↦ ζ a + ∫ t in a..x, (h t - c - Q t / ζ t)) _ φ).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds ha_lt hb_gt) hζ_int)
  have hζ_sol : IsSingularSubSol σ₁ σ₂ h Q c ζ := ⟨hζ_cont, fun φ hφ ↦ ⟨hζ_neg φ hφ, hζ_deriv φ hφ⟩⟩
  exact ⟨ζ, hζ_sol, hζ2, fun ζ' hζ' hζ'2 ↦ hζ'.eqOn_of_eq_right hQ_pos hζ_sol (by rw [hζ'2, hζ2])⟩

/-- Canonical solution `ζ_c` of the singular ODE vanishing at `σ₂`. Outside the standing
hypotheses, defaults to `0`. -/
@[nolint defsWithUnderscore]
def singularSubSol (σ₁ σ₂ : ℝ) (h Q : ℝ → ℝ) (c : ℝ) : ℝ → ℝ :=
  @dite _ (σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0) (Classical.propDecidable _)
    (fun H ↦ (existsUnique_singularSubSol_zero (c := c) H.1 H.2.1 H.2.2.1 H.2.2.2.1
      H.2.2.2.2).choose)
    (fun _ ↦ 0)

/-- `singularSubSol` solves the singular ODE under the standing hypotheses. -/
theorem isSingularSubSol_singularSubSol {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) :
    IsSingularSubSol σ₁ σ₂ h Q c (singularSubSol σ₁ σ₂ h Q c) := by
  have H : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0 := ⟨hσ, hh, hQ, hQ_pos, hQ2⟩
  rw [singularSubSol, dite_eq_left_of_eq_true (eq_true H)]
  exact (existsUnique_singularSubSol_zero (c := c) hσ hh hQ hQ_pos hQ2).choose_spec.1

/-- `singularSubSol` vanishes at the right endpoint `σ₂`. -/
theorem singularSubSol_right {σ₁ σ₂ c : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) :
    singularSubSol σ₁ σ₂ h Q c σ₂ = 0 := by
  have H : σ₁ < σ₂ ∧ ContinuousOn h (Icc σ₁ σ₂) ∧ ContinuousOn Q (Icc σ₁ σ₂) ∧
      (∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) ∧ Q σ₂ = 0 := ⟨hσ, hh, hQ, hQ_pos, hQ2⟩
  rw [singularSubSol, dite_eq_left_of_eq_true (eq_true H)]
  exact (existsUnique_singularSubSol_zero (c := c) hσ hh hQ hQ_pos hQ2).choose_spec.2.1

/-- Any solution vanishing at `σ₂` agrees with `singularSubSol` on `[σ₁, σ₂]`. -/
theorem eqOn_singularSubSol {σ₁ σ₂ c : ℝ} {h Q z : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0)
    (hz : IsSingularSubSol σ₁ σ₂ h Q c z) (hz2 : z σ₂ = 0) :
    EqOn z (singularSubSol σ₁ σ₂ h Q c) (Icc σ₁ σ₂) :=
  hz.eqOn_of_eq_right hQ_pos (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2)
    (by rw [hz2, singularSubSol_right hσ hh hQ hQ_pos hQ2])

/-- Monotonicity of `singularSubSol` in the speed parameter `c`. -/
theorem singularSubSol_mono_c {σ₁ σ₂ c₁ c₂ : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ φ ∈ Ioo σ₁ σ₂, 0 < Q φ) (hQ2 : Q σ₂ = 0) (hc : c₁ ≤ c₂) :
    ∀ φ ∈ Icc σ₁ σ₂, singularSubSol σ₁ σ₂ h Q c₁ φ ≤ singularSubSol σ₁ σ₂ h Q c₂ φ :=
  (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2).le_of_le_right hQ_pos
    (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2) hc
    (by rw [singularSubSol_right hσ hh hQ hQ_pos hQ2, singularSubSol_right hσ hh hQ hQ_pos hQ2])

/-- Continuity of `c ↦ singularSubSol σ₁ σ₂ h Q c φ` for any `φ ∈ [σ₁, σ₂]`. -/
theorem continuous_singularSubSol_c {σ₁ σ₂ φ : ℝ} {h Q : ℝ → ℝ}
    (hσ : σ₁ < σ₂) (hh : ContinuousOn h (Icc σ₁ σ₂)) (hQ : ContinuousOn Q (Icc σ₁ σ₂))
    (hQ_pos : ∀ ψ ∈ Ioo σ₁ σ₂, 0 < Q ψ) (hQ2 : Q σ₂ = 0) (hφ : φ ∈ Icc σ₁ σ₂) :
    Continuous (fun c ↦ singularSubSol σ₁ σ₂ h Q c φ) := by
  rw [Metric.continuous_iff]; intro c ε hε
  refine ⟨ε / (σ₂ - σ₁ + 1), div_pos hε (by linarith), fun c' hc' ↦ ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  have hbound : |singularSubSol σ₁ σ₂ h Q c' φ - singularSubSol σ₁ σ₂ h Q c φ| ≤
      |c' - c| * (σ₂ - φ) := by
    rcases le_total c c' with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr (singularSubSol_mono_c hσ hh hQ hQ_pos hQ2 hle φ hφ)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2).sub_le_mul_of_le_c hQ_pos
        (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2) hle
        (by rw [singularSubSol_right hσ hh hQ hQ_pos hQ2, singularSubSol_right hσ hh hQ hQ_pos hQ2])
        φ hφ
    · rw [abs_sub_comm, abs_sub_comm c' c,
        abs_of_nonneg (sub_nonneg.mpr (singularSubSol_mono_c hσ hh hQ hQ_pos hQ2 hle φ hφ)),
        abs_of_nonneg (sub_nonneg.mpr hle)]
      exact (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2).sub_le_mul_of_le_c hQ_pos
        (isSingularSubSol_singularSubSol hσ hh hQ hQ_pos hQ2) hle
        (by rw [singularSubSol_right hσ hh hQ hQ_pos hQ2, singularSubSol_right hσ hh hQ hQ_pos hQ2])
        φ hφ
  have h1 := mul_le_mul_of_nonneg_left (show σ₂ - φ ≤ σ₂ - σ₁ + 1 by linarith [hφ.1])
    (abs_nonneg (c' - c))
  have h2 : |c' - c| * (σ₂ - σ₁ + 1) < ε :=
    (mul_lt_mul_of_pos_right hc' (by linarith)).trans_eq (div_mul_cancel₀ ε (by linarith))
  linarith


end Papers.arxiv_2304_02305

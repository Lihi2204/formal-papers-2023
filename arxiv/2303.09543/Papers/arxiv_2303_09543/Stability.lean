module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajakta Rajmane, Jayvant Patade, M. T.
   Gophane, "Existence and Uniqueness Theorems for Differential Equations with Proportional
   Delay", arXiv:2303.09543, https://arxiv.org/abs/2303.09543. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DelayStability
public import PaperLib.Analysis.ODE.ScalarDelayFundamental

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Gronwall.Interior

/-!
# Stability Analysis for Proportional and Time-Dependent Delay Differential Equations

This module formalizes Section 5 of Prajakta Rajmane, Jayvant Patade, and M. T. Gophane,
*"Existence and Uniqueness Theorems for Differential Equations with Proportional Delay"*
(`arXiv:2303.09543v1`), establishing finite-time Lyapunov stability and linearized spectral
stability criteria for scalar delay differential equations with time-dependent and proportional
delays.

## Main declarations

* Proportional delay embedding and stability definitions:
  `Papers.«arxiv-2303.09543».propDelayTau`, `Papers.«arxiv-2303.09543».sub_propDelayTau`,
  `Papers.«arxiv-2303.09543».IsDdeEquilibrium`, `Papers.«arxiv-2303.09543».IsLocalLipschitzAt`,
  `Papers.«arxiv-2303.09543».IsTimeDepDdeSolOn`,
  `Papers.«arxiv-2303.09543».IsGlobalTimeDepDdeSol`,
  `Papers.«arxiv-2303.09543».IsFiniteTimeDdeStableOn`,
  `Papers.«arxiv-2303.09543».IsDdeLyapunovStable`,
  `Papers.«arxiv-2303.09543».IsDdeAsympStable`.
* Finite-time Lyapunov stability under time-dependent delay perturbation:
  `Papers.«arxiv-2303.09543».isFiniteTimeDdeStableOn_of_local_lipschitz`,
  `Papers.«arxiv-2303.09543».isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var`.
* Linearized characteristic quasi-polynomial criterion:
  `Papers.«arxiv-2303.09543».scalarDelayCharPoly`,
  `Papers.«arxiv-2303.09543».scalarDelayCharPoly_eq_neg_delayCharQuasipoly`,
  `Papers.«arxiv-2303.09543».exists_globalFrozenSol_zero_of_charRoot_re_neg`,
  `Papers.«arxiv-2303.09543».isDdeLyapunovStable_zero_of_charRoot_re_neg`,
  `Papers.«arxiv-2303.09543».isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg_of_lip`,
  `Papers.«arxiv-2303.09543».isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg`.
* Concrete non-vacuity stability witnesses and Corollary 5 instantiation:
  `Papers.«arxiv-2303.09543».isDdeLyapunovStable_linear_frozen`,
  `Papers.«arxiv-2303.09543».propDelay_half_satisfies_thm4_hypotheses`,
  `Papers.«arxiv-2303.09543».delayDepPropDelay_satisfies_cor5_hypotheses`,
  `Papers.«arxiv-2303.09543».linearPropDelay_satisfies_cor5_hypotheses`,
  `Papers.«arxiv-2303.09543».propDelay_cor5_instantiation`.

## Source correspondence

- Specification file: `Manuscript.tex`, Section 5
  (`Stability Analysis`).

## Implementation notes

- Local Lipschitz continuity of $f$ near $(y^*, y^*)$ and nonnegativity of $\tau(t)$ on
  $[t_0, \infty)$ are standard tacit regularity conditions for Theorem 4 (`Manuscript.tex:308-318`).
- In Definition 5.1 (`Manuscript.tex:296-305`), `Manuscript.tex` overloads $t_0$ for the constant
  initial value and takes initial time $0$; `IsDdeLyapunovStable` separates the initial value $y_0$
  from the initial time $t_0$ and includes local existence of global constant-initial-history
  solutions matching the flow $\phi_t(y_0)$.
-/

public section

open Filter MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2303_09543

section Definitions

/-- The **proportional-delay function** $\tau(t) = (1 - q) t$ realizing $q t$ as $t - \tau(t)$. -/
@[expose, nolint defsWithUnderscore]
def propDelayTau (q t : ℝ) : ℝ := (1 - q) * t
lemma propDelayTau_def (q t : ℝ) : propDelayTau q t = (1 - q) * t := rfl
@[simp, grind =] lemma propDelayTau_apply (q t : ℝ) : propDelayTau q t = (1 - q) * t := rfl

/-- Identity $t - \tau(t) = q t$ for the proportional-delay function $\tau(t) = (1 - q) t$. -/
theorem sub_propDelayTau (q t : ℝ) : t - propDelayTau q t = q * t := by
  simp only [propDelayTau]; ring

/-- Nonnegativity of $\tau(t) = (1 - q) t$ for $q \le 1$ and $t \ge 0$. -/
theorem propDelayTau_nonneg {q t : ℝ} (hq : q ≤ 1) (ht : 0 ≤ t) : 0 ≤ propDelayTau q t :=
  mul_nonneg (sub_nonneg.mpr hq) ht

/-- At $t = 0$, the proportional delay $\tau(0) = (1 - q) \cdot 0$ vanishes. -/
theorem propDelayTau_zero (q : ℝ) : propDelayTau q 0 = 0 := by simp [propDelayTau]

/-- An **equilibrium point** $y^*$ of $y'(t) = f(y(t), y(t - \tau(t)))$, defined by
$f(y^*, y^*) = 0$. -/
@[expose, nolint defsWithUnderscore]
def IsDdeEquilibrium (f : ℝ → ℝ → ℝ) (yStar : ℝ) : Prop := f yStar yStar = 0
lemma isDdeEquilibrium_def (f : ℝ → ℝ → ℝ) (yStar : ℝ) :
    IsDdeEquilibrium f yStar = (f yStar yStar = 0) := rfl
@[simp, grind =] lemma isDdeEquilibrium_iff (f : ℝ → ℝ → ℝ) (yStar : ℝ) :
    IsDdeEquilibrium f yStar ↔ f yStar yStar = 0 := Iff.rfl

/-- Local Lipschitz continuity of $f(u, v)$ on the closed square
$\{(u, v) : |u - y^*| \le r_0,\; |v - y^*| \le r_0\}$ with constant $L \ge 0$. -/
@[expose, nolint defsWithUnderscore]
def IsLocalLipschitzAt (f : ℝ → ℝ → ℝ) (yStar r₀ L : ℝ) : Prop :=
  0 < r₀ ∧ 0 ≤ L ∧ ∀ u₁ v₁ u₂ v₂,
    |u₁ - yStar| ≤ r₀ → |v₁ - yStar| ≤ r₀ → |u₂ - yStar| ≤ r₀ → |v₂ - yStar| ≤ r₀ →
      |f u₁ v₁ - f u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|)
lemma isLocalLipschitzAt_def (f : ℝ → ℝ → ℝ) (yStar r₀ L : ℝ) :
    IsLocalLipschitzAt f yStar r₀ L = (0 < r₀ ∧ 0 ≤ L ∧ ∀ u₁ v₁ u₂ v₂,
      |u₁ - yStar| ≤ r₀ → |v₁ - yStar| ≤ r₀ → |u₂ - yStar| ≤ r₀ → |v₂ - yStar| ≤ r₀ →
        |f u₁ v₁ - f u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|)) := rfl
@[simp, grind =] lemma isLocalLipschitzAt_iff (f : ℝ → ℝ → ℝ) (yStar r₀ L : ℝ) :
    IsLocalLipschitzAt f yStar r₀ L ↔ 0 < r₀ ∧ 0 ≤ L ∧ ∀ u₁ v₁ u₂ v₂,
      |u₁ - yStar| ≤ r₀ → |v₁ - yStar| ≤ r₀ → |u₂ - yStar| ≤ r₀ → |v₂ - yStar| ≤ r₀ →
        |f u₁ v₁ - f u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|) := Iff.rfl

/-- A trajectory $y \colon \mathbb{R} \to \mathbb{R}$ is a **solution on $[t_0, t_1)$** of
$y'(t) = f(y(t), y(t - \tau(t)))$ if $y$ is continuous on $(-\infty, t_0] \cup (t_0, t_1)$ and
satisfies $y'(t) = f(y(t), y(t - \tau(t)))$ on $(t_0, t_1)$. -/
@[expose, nolint defsWithUnderscore]
def IsTimeDepDdeSolOn (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ t₁ : ℝ) (y : ℝ → ℝ) : Prop :=
  ContinuousOn y (Iic t₀ ∪ Ioo t₀ t₁) ∧
    ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (f (y t) (y (t - τ t))) t
lemma isTimeDepDdeSolOn_def (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ t₁ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDdeSolOn f τ t₀ t₁ y = (ContinuousOn y (Iic t₀ ∪ Ioo t₀ t₁) ∧
      ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (f (y t) (y (t - τ t))) t) := rfl
@[simp, grind =] lemma isTimeDepDdeSolOn_iff (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ t₁ : ℝ) (y : ℝ → ℝ) :
    IsTimeDepDdeSolOn f τ t₀ t₁ y ↔ ContinuousOn y (Iic t₀ ∪ Ioo t₀ t₁) ∧
      ∀ t ∈ Ioo t₀ t₁, HasDerivAt y (f (y t) (y (t - τ t))) t := Iff.rfl

/-- A constant trajectory at an equilibrium $y^*$ is a solution on every interval $[t_0, t_1)$. -/
theorem isTimeDepDdeSolOn_const_of_isDdeEquilibrium {f : ℝ → ℝ → ℝ} {yStar : ℝ}
    (heq : IsDdeEquilibrium f yStar) (τ : ℝ → ℝ) (t₀ t₁ : ℝ) :
    IsTimeDepDdeSolOn f τ t₀ t₁ (fun _ ↦ yStar) := by
  refine ⟨continuousOn_const, fun t _ ↦ ?_⟩; rw [heq]; exact hasDerivAt_const t yStar

/-- A trajectory $y \colon \mathbb{R} \to \mathbb{R}$ is a **global solution on $[t_0, \infty)$**
of $y'(t) = f(y(t), y(t - \tau(t)))$ if $y$ is continuous on $\mathbb{R}$ and satisfies
$y'(t) = f(y(t), y(t - \tau(t)))$ for every $t > t_0$. -/
@[expose, nolint defsWithUnderscore]
def IsGlobalTimeDepDdeSol (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ) : Prop :=
  Continuous y ∧ ∀ t ∈ Ioi t₀, HasDerivAt y (f (y t) (y (t - τ t))) t
lemma isGlobalTimeDepDdeSol_def (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ) :
    IsGlobalTimeDepDdeSol f τ t₀ y = (Continuous y ∧
      ∀ t ∈ Ioi t₀, HasDerivAt y (f (y t) (y (t - τ t))) t) := rfl
@[simp, grind =] lemma isGlobalTimeDepDdeSol_iff (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (t₀ : ℝ) (y : ℝ → ℝ) :
    IsGlobalTimeDepDdeSol f τ t₀ y ↔ Continuous y ∧
      ∀ t ∈ Ioi t₀, HasDerivAt y (f (y t) (y (t - τ t))) t := Iff.rfl

/-- Every global solution on $[t_0, \infty)$ restricts to a solution on $[t_0, t_1)$. -/
theorem IsGlobalTimeDepDdeSol.isTimeDepDdeSolOn {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {t₀ : ℝ} {y : ℝ → ℝ}
    (hy : IsGlobalTimeDepDdeSol f τ t₀ y) (t₁ : ℝ) : IsTimeDepDdeSolOn f τ t₀ t₁ y :=
  ⟨hy.1.continuousOn, fun t ht ↦ hy.2 t ht.1⟩

/-- **Finite-time Lyapunov stability on $[t_0, \bar{t})$**: for every $\varepsilon > 0$, there
exists $\delta > 0$ such that every solution $y$ on $[t_0, \bar{t})$ with
$|y(s) - y^*| < \delta$ for $s \le t_0$ satisfies $|y(t) - y^*| < \varepsilon$ on
$[t_0, \bar{t})$. -/
@[expose, nolint defsWithUnderscore]
def IsFiniteTimeDdeStableOn (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ tBar : ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, IsTimeDepDdeSolOn f τ t₀ tBar y →
    (∀ s ≤ t₀, |y s - yStar| < δ) → ∀ t ∈ Ico t₀ tBar, |y t - yStar| < ε
lemma isFiniteTimeDdeStableOn_def (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ tBar : ℝ) :
    IsFiniteTimeDdeStableOn f τ yStar t₀ tBar = (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ,
      IsTimeDepDdeSolOn f τ t₀ tBar y → (∀ s ≤ t₀, |y s - yStar| < δ) →
        ∀ t ∈ Ico t₀ tBar, |y t - yStar| < ε) := rfl
@[simp, grind =] lemma isFiniteTimeDdeStableOn_iff (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ)
    (yStar t₀ tBar : ℝ) :
    IsFiniteTimeDdeStableOn f τ yStar t₀ tBar ↔ ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ,
      IsTimeDepDdeSolOn f τ t₀ tBar y → (∀ s ≤ t₀, |y s - yStar| < δ) →
        ∀ t ∈ Ico t₀ tBar, |y t - yStar| < ε := Iff.rfl

/-- **Global Lyapunov stability** of an equilibrium $y^*$ at initial time $t_0$: nearby constant
initial histories admit global solutions on $[t_0, \infty)$ (matching the flow $\phi_t(y_0)$ of
Definition 5.1), and every global solution starting near $y^*$ remains near $y^*$ for all
$t \ge t_0$. -/
@[expose, nolint defsWithUnderscore]
def IsDdeLyapunovStable (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) : Prop :=
  (∃ δ_ex > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ_ex →
    ∃ z : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ z ∧ ∀ s ≤ t₀, z s = y₀) ∧
  (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
    (∀ s ≤ t₀, |y s - yStar| < δ) → ∀ t ≥ t₀, |y t - yStar| < ε)
lemma isDdeLyapunovStable_def (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) :
    IsDdeLyapunovStable f τ yStar t₀ =
      ((∃ δ_ex > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ_ex →
        ∃ z : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ z ∧ ∀ s ≤ t₀, z s = y₀) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
        (∀ s ≤ t₀, |y s - yStar| < δ) → ∀ t ≥ t₀, |y t - yStar| < ε)) := rfl
@[simp, grind =] lemma isDdeLyapunovStable_iff (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) :
    IsDdeLyapunovStable f τ yStar t₀ ↔
      (∃ δ_ex > 0, ∀ y₀ : ℝ, |y₀ - yStar| < δ_ex →
        ∃ z : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ z ∧ ∀ s ≤ t₀, z s = y₀) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
        (∀ s ≤ t₀, |y s - yStar| < δ) → ∀ t ≥ t₀, |y t - yStar| < ε) := Iff.rfl

/-- **Asymptotic stability** of an equilibrium $y^*$ at initial time $t_0$. -/
@[expose, nolint defsWithUnderscore]
def IsDdeAsympStable (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) : Prop :=
  IsDdeLyapunovStable f τ yStar t₀ ∧
    ∃ δ₀ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
      (∀ s ≤ t₀, |y s - yStar| < δ₀) → Tendsto (fun t ↦ |y t - yStar|) atTop (nhds 0)
lemma isDdeAsympStable_def (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) :
    IsDdeAsympStable f τ yStar t₀ = (IsDdeLyapunovStable f τ yStar t₀ ∧
      ∃ δ₀ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
        (∀ s ≤ t₀, |y s - yStar| < δ₀) → Tendsto (fun t ↦ |y t - yStar|) atTop (nhds 0)) := rfl
@[simp, grind =] lemma isDdeAsympStable_iff (f : ℝ → ℝ → ℝ) (τ : ℝ → ℝ) (yStar t₀ : ℝ) :
    IsDdeAsympStable f τ yStar t₀ ↔ IsDdeLyapunovStable f τ yStar t₀ ∧
      ∃ δ₀ > 0, ∀ y : ℝ → ℝ, IsGlobalTimeDepDdeSol f τ t₀ y →
        (∀ s ≤ t₀, |y s - yStar| < δ₀) → Tendsto (fun t ↦ |y t - yStar|) atTop (nhds 0) :=
  Iff.rfl

end Definitions

section FiniteTimeStability

private lemma hasDerivAt_nonneg_of_le_on_Icc {g : ℝ → ℝ} {g' a b : ℝ} (hab : a < b)
    (hg_le : ∀ x ∈ Icc a b, g x ≤ g b) (hg' : HasDerivAt g g' b) : 0 ≤ g' := by
  have hslope : ∀ᶠ x in 𝓝[<] b, 0 ≤ (x - b)⁻¹ * (g x - g b) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsLT hab) fun x hx ↦
      mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr hx.2.le))
        (sub_nonpos.mpr (hg_le x ⟨hx.1.le, hx.2.le⟩))
  have hsub : Iio b ⊆ ({b} : Set ℝ)ᶜ := fun _ hx ↦ hx.ne
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hg').mono_left
    (nhdsWithin_mono b hsub)) hslope

private lemma exists_first_ge_on_Icc {φ : ℝ → ℝ} {t₀ t₁ c : ℝ} (ht₁ : t₀ ≤ t₁)
    (hφ : ContinuousOn φ (Icc t₀ t₁)) (h0 : φ t₀ < c) (h1 : c ≤ φ t₁) :
    ∃ tStar ∈ Icc t₀ t₁, t₀ < tStar ∧ φ tStar = c ∧ ∀ u ∈ Ico t₀ tStar, φ u < c := by
  let S : Set ℝ := {s ∈ Icc t₀ t₁ | c ≤ φ s}
  have hS_ne : S.Nonempty := ⟨t₁, ⟨ht₁, le_rfl⟩, h1⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S :=
    (hφ.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem hS_ne hS_bdd
  have ht₀_lt : t₀ < tStar := by
    by_contra hle
    have hge := htStar_mem.2; rw [le_antisymm (not_lt.mp hle) htStar_mem.1.1] at hge; linarith
  have hlt_before : ∀ u ∈ Ico t₀ tStar, φ u < c := fun u hu ↦ by
    by_contra hge; push Not at hge
    exact not_le.mpr hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩, hge⟩)
  have hle_at : φ tStar ≤ c :=
    ((hφ tStar htStar_mem.1).mono (Ioo_subset_Icc_self.trans
      (Icc_subset_Icc_right htStar_mem.1.2))).closure_le
      (by rw [closure_Ioo ht₀_lt.ne]; exact ⟨ht₀_lt.le, le_rfl⟩)
      continuousWithinAt_const fun u hu ↦ (hlt_before u ⟨hu.1.le, hu.2⟩).le
  exact ⟨tStar, htStar_mem.1, ht₀_lt, le_antisymm hle_at htStar_mem.2, hlt_before⟩

private lemma exitTime_barrier_bound {y z : ℝ → ℝ} {L_hist : ℝ → Prop} {t₀ tBar K A C : ℝ}
    (hK : 0 < K) (hA : 0 < A) (hC : 0 ≤ C)
    (hy_cont : ContinuousOn y (Iic t₀ ∪ Ioo t₀ tBar)) (hz_cont : Continuous z)
    (hinit_le : ∀ s ≤ t₀, L_hist s → |y s - z s| ≤ A) (hinit_lt : |y t₀ - z t₀| < A)
    (hderiv_step : ∀ s ∈ Ioo t₀ tBar,
      |y s - z s| = (A + C * (s - t₀)) * Real.exp (K * (s - t₀)) →
      (∀ u ≤ s, L_hist u → |y u - z u| ≤ (A + C * (s - t₀)) * Real.exp (K * (s - t₀))) →
      ∃ dy dz : ℝ, HasDerivAt y dy s ∧ HasDerivAt z dz s ∧
        |dy - dz| ≤ (K - 1) * ((A + C * (s - t₀)) * Real.exp (K * (s - t₀))) + C) :
    ∀ t ∈ Ico t₀ tBar, |y t - z t| < (A + C * (t - t₀)) * Real.exp (K * (t - t₀)) := by
  let B : ℝ → ℝ := fun s ↦ (A + C * (s - t₀)) * Real.exp (K * (s - t₀))
  have hB_pos : ∀ s ≥ t₀, 0 < B s := fun s hs ↦
    mul_pos (by nlinarith [sub_nonneg.mpr hs]) (Real.exp_pos _)
  have hB_mono : ∀ {a b : ℝ}, t₀ ≤ a → a ≤ b → B a ≤ B b := fun ha hab ↦
    mul_le_mul (by nlinarith) (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (by linarith) hK.le)) (Real.exp_pos _).le (by nlinarith [sub_nonneg.mpr ha])
  intro t ht; by_contra hnot; push Not at hnot
  have ht₀_lt_t : t₀ < t := (eq_or_lt_of_le ht.1).elim
    (fun h ↦ by subst h; simp at hnot; linarith) id
  have hsub : Icc t₀ t ⊆ Iic t₀ ∪ Ioo t₀ tBar := fun s hs ↦
    (eq_or_lt_of_le hs.1).elim (fun h ↦ Or.inl h.symm.le) fun h ↦ Or.inr ⟨h, hs.2.trans_lt ht.2⟩
  let g : ℝ → ℝ := fun s ↦ (y s - z s) ^ 2 - B s ^ 2
  have hg_cont : ContinuousOn g (Icc t₀ t) :=
    ((hy_cont.mono hsub).sub hz_cont.continuousOn).pow 2 |>.sub (by fun_prop)
  have hg_t₀ : g t₀ < 0 := by
    have hBt₀ : B t₀ = A := by simp [B]
    dsimp only [g]; rw [hBt₀]; nlinarith [abs_nonneg (y t₀ - z t₀), sq_abs (y t₀ - z t₀)]
  have hg_t : 0 ≤ g t := by dsimp only [g]; nlinarith [hB_pos t ht.1, sq_abs (y t - z t)]
  obtain ⟨sStar, hsStar_Icc, ht₀_lt_sStar, hg_sStar_eq, hg_neg_before⟩ :=
    exists_first_ge_on_Icc ht₀_lt_t.le hg_cont hg_t₀ hg_t
  have hy_sStar_abs : |y sStar - z sStar| = B sStar := by
    have hsq : (y sStar - z sStar) ^ 2 = B sStar ^ 2 := sub_eq_zero.mp hg_sStar_eq
    rw [← sq_abs] at hsq; nlinarith [abs_nonneg (y sStar - z sStar), hB_pos sStar hsStar_Icc.1]
  have hdiff_le_upto : ∀ u ≤ sStar, L_hist u → |y u - z u| ≤ B sStar := fun u hu hLu ↦ by
    rcases le_or_gt u t₀ with hut₀ | hut₀
    · exact (hinit_le u hut₀ hLu).trans ((show B t₀ = A by simp [B]) ▸ hB_mono le_rfl hsStar_Icc.1)
    · rcases eq_or_lt_of_le hu with rfl | hlt
      · exact hy_sStar_abs.le
      · have hgu : g u < 0 := hg_neg_before u ⟨hut₀.le, hlt⟩
        have hsq : |y u - z u| ^ 2 < B u ^ 2 := by dsimp only [g] at hgu; rw [sq_abs]; linarith
        have hlt_u : |y u - z u| < B u := by nlinarith [abs_nonneg (y u - z u), hB_pos u hut₀.le]
        exact hlt_u.le.trans (hB_mono hut₀.le hu)
  obtain ⟨dy, dz, hdy, hdz, hderiv_le⟩ :=
    hderiv_step sStar ⟨ht₀_lt_sStar, hsStar_Icc.2.trans_lt ht.2⟩ hy_sStar_abs hdiff_le_upto
  let B' : ℝ := (C + K * (A + C * (sStar - t₀))) * Real.exp (K * (sStar - t₀))
  have hB_deriv : HasDerivAt B B' sStar := by
    have hlin : HasDerivAt (fun s ↦ A + C * (s - t₀)) C sStar :=
      (((hasDerivAt_id sStar).sub_const t₀).const_mul C).const_add A |>.congr_deriv (by ring)
    have harg : HasDerivAt (fun s ↦ K * (s - t₀)) K sStar :=
      ((hasDerivAt_id sStar).sub_const t₀).const_mul K |>.congr_deriv (by ring)
    exact (hlin.fun_mul harg.exp).congr_deriv (by dsimp only [B']; ring)
  have hg_deriv : HasDerivAt g (2 * (y sStar - z sStar) * (dy - dz) - 2 * B sStar * B') sStar := by
    have h1 := ((hdy.fun_sub hdz).fun_mul (hdy.fun_sub hdz)).fun_sub (hB_deriv.fun_mul hB_deriv)
    convert h1 using 1
    · ext s; simp only [g, sq]
    · ring
  have hg_deriv_nonneg : 0 ≤ 2 * (y sStar - z sStar) * (dy - dz) - 2 * B sStar * B' := by
    refine hasDerivAt_nonneg_of_le_on_Icc ht₀_lt_sStar (fun u hu ↦ ?_) hg_deriv
    rw [hg_sStar_eq]
    exact (eq_or_lt_of_le hu.2).elim (fun h ↦ h ▸ hg_sStar_eq.le)
      fun h ↦ (hg_neg_before u ⟨hu.1, h⟩).le
  have hB'_eq : B' = C * Real.exp (K * (sStar - t₀)) + K * B sStar := by
    dsimp only [B', B]; ring
  have hBp : 0 < B sStar := hB_pos sStar hsStar_Icc.1
  have hB'_gt : (K - 1) * B sStar + C < B' := by
    have h1 : C ≤ C * Real.exp (K * (sStar - t₀)) := le_mul_of_one_le_right hC
      (Real.one_le_exp (mul_nonneg hK.le (sub_nonneg.mpr ht₀_lt_sStar.le)))
    linarith
  have hcross : 2 * (y sStar - z sStar) * (dy - dz) ≤ 2 * B sStar * ((K - 1) * B sStar + C) := by
    have h1 : (y sStar - z sStar) * (dy - dz) ≤ |y sStar - z sStar| * |dy - dz| := by
      rw [← abs_mul]; exact le_abs_self _
    have h2 := mul_le_mul_of_nonneg_left hderiv_le (abs_nonneg (y sStar - z sStar))
    rw [hy_sStar_abs] at h1 h2; linarith
  nlinarith

/-- **Finite-time Lyapunov stability under local Lipschitz continuity**: if $y^*$ is an
equilibrium of $y'(t) = f(y(t), y(t - \tau(t)))$, $f$ is locally Lipschitz near $(y^*, y^*)$,
and $\tau(t) \ge 0$ for all $t \ge t_0$, then $y^*$ is Lyapunov stable on $[t_0, \bar{t})$ for every
$\bar{t} > t_0$. -/
theorem isFiniteTimeDdeStableOn_of_local_lipschitz {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {yStar t₀ tBar : ℝ}
    (heq : IsDdeEquilibrium f yStar)
    (hlip : ∃ r₀ > 0, ∃ L ≥ 0, ∀ u₁ v₁ u₂ v₂,
      |u₁ - yStar| ≤ r₀ → |v₁ - yStar| ≤ r₀ → |u₂ - yStar| ≤ r₀ → |v₂ - yStar| ≤ r₀ →
        |f u₁ v₁ - f u₂ v₂| ≤ L * (|u₁ - u₂| + |v₁ - v₂|))
    (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t) (htBar : t₀ < tBar) :
    IsFiniteTimeDdeStableOn f τ yStar t₀ tBar := by
  intro ε hε
  rcases hlip with ⟨r₀, hr₀, L, hL, hlip_bound⟩
  let η : ℝ := min ε r₀
  have hη : 0 < η := lt_min hε hr₀
  let K : ℝ := 2 * L + 1
  have hK : 0 < K := by positivity
  let T : ℝ := tBar - t₀
  have hT : 0 < T := sub_pos.mpr htBar
  have hexp_pos : 0 < Real.exp (-K * T) := Real.exp_pos _
  let δ : ℝ := η * Real.exp (-K * T) / 2
  have hexp_le_one : Real.exp (-K * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  let δ' : ℝ := η * Real.exp (-K * T) * (3 / 4)
  have hδ' : 0 < δ' := by positivity
  have hδ_lt_δ' : δ < δ' := by dsimp only [δ, δ']; nlinarith
  have hδ'_mul_lt : δ' * Real.exp (K * T) < η := by
    have hprod : δ' * Real.exp (K * T) = η * (3 / 4) := by
      calc δ' * Real.exp (K * T) = η * (3 / 4) * (Real.exp (-K * T) * Real.exp (K * T)) := by
            dsimp only [δ']; ring
        _ = η * (3 / 4) := by rw [← Real.exp_add]; simp
    linarith
  refine ⟨δ, by positivity, fun y hy hinit t ht ↦ ?_⟩
  have hbar := exitTime_barrier_bound (y := y) (z := fun _ ↦ yStar) (L_hist := fun _ ↦ True)
    (t₀ := t₀) (tBar := tBar) hK hδ' le_rfl hy.1 continuous_const
    (fun s hs _ ↦ (hinit s hs).le.trans hδ_lt_δ'.le) ((hinit t₀ le_rfl).trans hδ_lt_δ')
    (fun s hs hseq hupto ↦ ?_) t ht
  · simp only [zero_mul, add_zero] at hbar
    have hexp_le : δ' * Real.exp (K * (t - t₀)) ≤ δ' * Real.exp (K * T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (by dsimp only [T]; linarith [ht.2]) hK.le)) hδ'.le
    exact (hbar.trans_le (hexp_le.trans hδ'_mul_lt.le)).trans_le (min_le_left ε r₀)
  · simp only [zero_mul, add_zero] at hseq hupto ⊢
    set M := δ' * Real.exp (K * (s - t₀))
    have hM_le_r₀ : M ≤ r₀ :=
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (by dsimp only [T]; linarith [hs.2]) hK.le)) hδ'.le).trans hδ'_mul_lt.le).trans
        (min_le_right ε r₀)
    have hlag_le : s - τ s ≤ s := sub_le_self s (hτ_nonneg s hs.1.le)
    have hf1 := hlip_bound (y s) (y (s - τ s)) yStar yStar (hseq.le.trans hM_le_r₀)
      ((hupto (s - τ s) hlag_le trivial).trans hM_le_r₀) (by simp [hr₀.le]) (by simp [hr₀.le])
    rw [heq, sub_zero] at hf1
    refine ⟨f (y s) (y (s - τ s)), 0, hy.2 s hs, hasDerivAt_const s yStar, ?_⟩
    rw [sub_zero]
    have hsum : |y s - yStar| + |y (s - τ s) - yStar| ≤ 2 * M := by
      linarith [hseq, hupto (s - τ s) hlag_le trivial]
    exact hf1.trans (mul_le_mul_of_nonneg_left hsum hL) |>.trans_eq (by dsimp only [K]; ring)

private lemma globalFrozenSol_lipschitz {f : ℝ → ℝ → ℝ} {yStar t₀ r₀ L τStar y₀ ρ : ℝ}
    {z : ℝ → ℝ} (heq : IsDdeEquilibrium f yStar) (hlip : IsLocalLipschitzAt f yStar r₀ L)
    (hz_sol : IsGlobalTimeDepDdeSol f (fun _ ↦ τStar) t₀ z)
    (hz_init : ∀ s ≤ t₀, z s = y₀) (hρ_le : ρ ≤ r₀) (hz_ball : ∀ s : ℝ, |z s - yStar| ≤ ρ) :
    ∀ s₁ s₂ : ℝ, |z s₁ - z s₂| ≤ (2 * L * ρ) * |s₁ - s₂| := by
  have hK_nn : 0 ≤ 2 * L * ρ :=
    mul_nonneg (mul_nonneg zero_le_two hlip.2.1) ((abs_nonneg (z t₀ - yStar)).trans (hz_ball t₀))
  have hderiv_bound : ∀ s > t₀, |f (z s) (z (s - τStar))| ≤ 2 * L * ρ := fun s _ ↦ by
    have h1 := hlip.2.2 (z s) (z (s - τStar)) yStar yStar
      ((hz_ball s).trans hρ_le) ((hz_ball (s - τStar)).trans hρ_le)
      (by simp [hlip.1.le]) (by simp [hlip.1.le])
    rw [heq, sub_zero] at h1; exact h1.trans (by nlinarith [hz_ball s, hz_ball (s -
      τStar), hlip.2.1])
  have hIoo_le : ∀ a b : ℝ, t₀ < a → a ≤ b → |z b - z a| ≤ (2 * L * ρ) * (b - a) :=
    fun a b ha hab ↦ by
    simpa [Real.norm_eq_abs] using norm_image_sub_le_of_norm_deriv_right_le_segment
      hz_sol.1.continuousOn (fun s hs ↦ (hz_sol.2 s (ha.trans_le hs.1)).hasDerivWithinAt)
      (fun s hs ↦ by simpa [Real.norm_eq_abs] using hderiv_bound s (ha.trans_le hs.1))
      b (right_mem_Icc.mpr hab)
  have hIci_le : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → |z b - z a| ≤ (2 * L * ρ) * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le ha with rfl | hlt
    · rcases eq_or_lt_of_le hab with rfl | htb
      · simp
      · have h_ev : ∀ᶠ u in 𝓝[>] t₀, |z b - z u| ≤ (2 * L * ρ) * (b - t₀) :=
          Filter.eventually_of_mem (Ioo_mem_nhdsGT htb) fun u hu ↦
            (hIoo_le u b hu.1 hu.2.le).trans (mul_le_mul_of_nonneg_left (by linarith [hu.1]) hK_nn)
        exact le_of_tendsto (continuous_abs.comp (continuous_const.sub hz_sol.1)).continuousWithinAt
          h_ev
    · exact hIoo_le a b hlt hab
  have hclamp : ∀ s : ℝ, z s = z (max t₀ s) := fun s ↦
    (le_total t₀ s).elim (fun h ↦ by rw [max_eq_right h])
      fun h ↦ by rw [max_eq_left h, hz_init s h, hz_init t₀ le_rfl]
  intro s₁ s₂; rw [hclamp s₁, hclamp s₂]
  have hmax_dist : |max t₀ s₁ - max t₀ s₂| ≤ |s₁ - s₂| := by
    rcases le_total t₀ s₁ with h1 | h1 <;> rcases le_total t₀ s₂ with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, abs_of_nonneg (sub_nonneg.mpr h1),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_right h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h2),
        abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]; exact abs_nonneg _
  rcases le_total (max t₀ s₁) (max t₀ s₂) with h12 | h21
  · calc |z (max t₀ s₁) - z (max t₀ s₂)| = |z (max t₀ s₂) - z (max t₀ s₁)| := abs_sub_comm _ _
      _ ≤ (2 * L * ρ) * (max t₀ s₂ - max t₀ s₁) := hIci_le _ _ (le_max_left _ _) h12
      _ = (2 * L * ρ) * |max t₀ s₁ - max t₀ s₂| := by
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h12)]
      _ ≤ (2 * L * ρ) * |s₁ - s₂| := mul_le_mul_of_nonneg_left hmax_dist hK_nn
  · calc |z (max t₀ s₁) - z (max t₀ s₂)| ≤ (2 * L * ρ) * (max t₀ s₁ - max t₀ s₂) :=
          hIci_le _ _ (le_max_left _ _) h21
      _ = (2 * L * ρ) * |max t₀ s₁ - max t₀ s₂| := by rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      _ ≤ (2 * L * ρ) * |s₁ - s₂| := mul_le_mul_of_nonneg_left hmax_dist hK_nn

private lemma isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var_on
    {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {yStar t₀ r₀ L c ε₁ : ℝ}
    (heq : IsDdeEquilibrium f yStar) (hlip : IsLocalLipschitzAt f yStar r₀ L)
    (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t)
    (hfrozen : IsDdeLyapunovStable f (fun _ ↦ τ t₀) yStar t₀)
    (hc : 0 < c) (hε₁ : 0 < ε₁)
    (hvar_bound : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ w : ℝ → ℝ,
      (∀ s < t₀ + c, |w s - yStar| ≤ ρ) →
      (∀ s₁ < t₀ + c, ∀ s₂ < t₀ + c, |w s₁ - w s₂| ≤ (2 * L * ρ) * |s₁ - s₂|) →
      ∀ t t₁ : ℝ, t ∈ Ico t₀ (t₀ + c) → t₁ ∈ Ico t₀ (t₀ + c) →
        |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))| ≤ ε₁ * ρ * |t - t₁|) :
    let tBar := t₀ + min c (min 1 (1 / (4 * ε₁ * Real.exp (2 * L + 1) + 1)))
    t₀ < tBar ∧ IsFiniteTimeDdeStableOn f τ yStar t₀ tBar := by
  rcases hlip with ⟨hr₀, hL, hlip_bound⟩
  rcases hfrozen.1 with ⟨δ_ex, hδ_ex, hfrozen_sol⟩
  let K : ℝ := 2 * L + 1
  have hK : 0 < K := by positivity
  let T : ℝ := min c (min 1 (1 / (4 * ε₁ * Real.exp K + 1)))
  have hT_pos : 0 < T := by positivity
  have hT_le_c : T ≤ c := min_le_left _ _
  have hT_le_one : T ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁_T_lt : ε₁ * T * Real.exp K < 1 / 4 := by
    have h1 : (4 * ε₁ * Real.exp K + 1) * T ≤ 1 :=
      (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
    linarith
  let tBar : ℝ := t₀ + T
  refine ⟨lt_add_of_pos_right t₀ hT_pos, fun ε hε ↦ ?_⟩
  let ε₀ : ℝ := min (ε / 2) (r₀ / 2)
  have hε₀ : 0 < ε₀ := lt_min (half_pos hε) (half_pos hr₀)
  have hε₀_le_half_r₀ : ε₀ ≤ r₀ / 2 := min_le_right _ _
  have hε₀_le_r₀ : ε₀ ≤ r₀ := hε₀_le_half_r₀.trans (half_le_self hr₀.le)
  obtain ⟨δ_f, hδ_f, hfrozen_bound⟩ := hfrozen.2 ε₀ hε₀
  let δ : ℝ := min (δ_f / 2) (min (δ_ex / 2) (ε₀ / (8 * Real.exp K)))
  have hδ : 0 < δ := by positivity
  have hδ_lt_ε₀ : δ < ε₀ := by
    have h1 : δ ≤ ε₀ / (8 * Real.exp K) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : ε₀ / (8 * Real.exp K) ≤ ε₀ / 8 :=
      div_le_div_of_nonneg_left hε₀.le (by norm_num) (by linarith [Real.one_le_exp hK.le])
    linarith
  refine ⟨δ, hδ, fun y hy hinit t ht ↦ ?_⟩
  have hy_t₀_lt_δex : |y t₀ - yStar| < δ_ex := (hinit t₀ le_rfl).trans_le
    (((min_le_right (δ_f / 2) _).trans (min_le_left (δ_ex / 2) _)).trans (half_le_self hδ_ex.le))
  obtain ⟨z, hz_sol, hz_init⟩ := hfrozen_sol (y t₀) hy_t₀_lt_δex
  have hz_init_lt_δf : ∀ s ≤ t₀, |z s - yStar| < δ_f := fun s hs ↦ by
    rw [hz_init s hs]
    exact (hinit t₀ le_rfl).trans_le ((min_le_left _ _).trans (half_le_self hδ_f.le))
  have hz_lt_ε₀ : ∀ s : ℝ, |z s - yStar| < ε₀ := fun s ↦
    (le_total t₀ s).elim (hfrozen_bound z hz_sol hz_init_lt_δf s)
      fun hs ↦ by rw [hz_init s hs]; exact (hinit t₀ le_rfl).trans hδ_lt_ε₀
  have hz_lip : ∀ s₁ s₂ : ℝ, |z s₁ - z s₂| ≤ (2 * L * ε₀) * |s₁ - s₂| :=
    globalFrozenSol_lipschitz heq ⟨hr₀, hL, hlip_bound⟩ hz_sol hz_init hε₀_le_r₀
      fun s ↦ (hz_lt_ε₀ s).le
  have hB_lt_half : ∀ s ∈ Ico t₀ tBar,
      (2 * δ + ε₁ * ε₀ * (s - t₀)) * Real.exp (K * (s - t₀)) < ε₀ / 2 := fun s hs ↦ by
    have hsT : s - t₀ ≤ T := by have := hs.2; dsimp only [tBar] at this; linarith
    have hexp_le : Real.exp (K * (s - t₀)) ≤ Real.exp K := Real.exp_le_exp.mpr
      (by simpa using mul_le_mul_of_nonneg_left (hsT.trans hT_le_one) hK.le)
    have h1 : (2 * δ + ε₁ * ε₀ * (s - t₀)) * Real.exp (K * (s - t₀)) ≤
        (2 * δ + ε₁ * ε₀ * T) * Real.exp K := by
      have hlin : 2 * δ + ε₁ * ε₀ * (s - t₀) ≤ 2 * δ + ε₁ * ε₀ * T := by gcongr
      exact mul_le_mul hlin hexp_le (Real.exp_pos _).le (by positivity)
    have h2 : 2 * δ * Real.exp K ≤ ε₀ / 4 := by
      have hδ_le : δ ≤ ε₀ / (8 * Real.exp K) := (min_le_right _ _).trans (min_le_right _ _)
      calc 2 * δ * Real.exp K ≤ 2 * (ε₀ / (8 * Real.exp K)) * Real.exp K := by gcongr
        _ = ε₀ / 4 := by field_simp; ring
    have h3 : ε₁ * ε₀ * T * Real.exp K < ε₀ / 4 := by
      calc ε₁ * ε₀ * T * Real.exp K = ε₀ * (ε₁ * T * Real.exp K) := by ring
        _ < ε₀ * (1 / 4) := mul_lt_mul_of_pos_left hε₁_T_lt hε₀
        _ = ε₀ / 4 := by ring
    linarith
  have hinit_le : ∀ s ≤ t₀, True → |y s - z s| ≤ 2 * δ := fun s hs _ ↦ by
    rw [hz_init s hs]
    have htri : |y s - y t₀| ≤ |y s - yStar| + |y t₀ - yStar| := by
      simpa [abs_sub_comm yStar (y t₀)] using abs_sub_le (y s) yStar (y t₀)
    linarith [hinit s hs, hinit t₀ le_rfl]
  have hinit_lt : |y t₀ - z t₀| < 2 * δ := by
    rw [hz_init t₀ le_rfl, sub_self, abs_zero]; positivity
  have hbar := exitTime_barrier_bound (L_hist := fun _ ↦ True) hK
    (by positivity : 0 < 2 * δ) (by positivity : 0 ≤ ε₁ * ε₀)
    hy.1 hz_sol.1 hinit_le hinit_lt (fun s hs hseq hupto ↦ ?_) t ht
  · have htri : |y t - yStar| ≤ |y t - z t| + |z t - yStar| := by
      simpa using abs_sub_le (y t) (z t) yStar
    have hε₀_le_half : ε₀ ≤ ε / 2 := min_le_left _ _
    linarith [hbar, hB_lt_half t ht, hz_lt_ε₀ t]
  · set Bs := (2 * δ + ε₁ * ε₀ * (s - t₀)) * Real.exp (K * (s - t₀))
    have hBs_lt : Bs < ε₀ / 2 := hB_lt_half s ⟨hs.1.le, hs.2⟩
    have hy_r₀ : |y s - yStar| ≤ r₀ := by
      have htri : |y s - yStar| ≤ |y s - z s| + |z s - yStar| := by
        simpa using abs_sub_le (y s) (z s) yStar
      linarith [hseq, hBs_lt, hz_lt_ε₀ s, hε₀_le_half_r₀]
    have hlag_le : s - τ s ≤ s := sub_le_self s (hτ_nonneg s hs.1.le)
    have hylag_r₀ : |y (s - τ s) - yStar| ≤ r₀ := by
      have htri : |y (s - τ s) - yStar| ≤ |y (s - τ s) - z (s - τ s)| + |z (s - τ s) - yStar| := by
        simpa using abs_sub_le (y (s - τ s)) (z (s - τ s)) yStar
      linarith [hupto (s - τ s) hlag_le trivial, hBs_lt, hz_lt_ε₀ (s - τ s), hε₀_le_half_r₀]
    have hlip_term : |f (y s) (y (s - τ s)) - f (z s) (z (s - τ s))| ≤ 2 * L * Bs := by
      have h1 := hlip_bound (y s) (y (s - τ s)) (z s) (z (s - τ s)) hy_r₀ hylag_r₀
        ((hz_lt_ε₀ s).le.trans hε₀_le_r₀) ((hz_lt_ε₀ (s - τ s)).le.trans hε₀_le_r₀)
      have h2 : |y s - z s| + |y (s - τ s) - z (s - τ s)| ≤ 2 * Bs := by
        linarith [hseq, hupto (s - τ s) hlag_le trivial]
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hL) |>.trans_eq (by ring)
    have hvar_term : |f (z s) (z (s - τ s)) - f (z s) (z (s - τ t₀))| ≤ ε₁ * ε₀ * (s - t₀) := by
      have hv := hvar_bound ε₀ hε₀ hε₀_le_r₀ z (fun u _ ↦ (hz_lt_ε₀ u).le)
        (fun u₁ _ u₂ _ ↦ hz_lip u₁ u₂) s t₀ ⟨hs.1.le, by linarith [hs.2, hT_le_c]⟩
        ⟨le_rfl, lt_add_of_pos_right t₀ hc⟩
      rwa [abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hv
    refine ⟨f (y s) (y (s - τ s)), f (z s) (z (s - τ t₀)), hy.2 s hs, hz_sol.2 s hs.1, ?_⟩
    have htri : |f (y s) (y (s - τ s)) - f (z s) (z (s - τ t₀))| ≤
        |f (y s) (y (s - τ s)) - f (z s) (z (s - τ s))| +
          |f (z s) (z (s - τ s)) - f (z s) (z (s - τ t₀))| := by
      simpa using abs_sub_le (f (y s) (y (s - τ s)))
        (f (z s) (z (s - τ s))) (f (z s) (z (s - τ t₀)))
    have hK_eq : K - 1 = 2 * L := by dsimp only [K]; ring
    have hs_sub : s - t₀ ≤ 1 := by linarith [hs.2, hT_le_one]
    rw [hK_eq]; nlinarith [mul_nonneg hε₁.le hε₀.le]

/-- **Finite-time Lyapunov stability under time-dependent delay perturbation**: if $y^*$ is a
Lyapunov-stable equilibrium of the frozen-delay equation $y'(t) = f(y(t), y(t - \tau(t_0)))$
where $f$ is locally Lipschitz near $(y^*, y^*)$, $\tau(t) \ge 0$ for all $t \ge t_0$, and the delay
perturbation satisfies
$|f(w(t), w(t - \tau(t))) - f(w(t), w(t - \tau(t_1)))| \le \varepsilon_1 \rho |t - t_1|$ on
$(2 L \rho)$-Lipschitz trajectories in the $\rho$-ball on $[t_0, t_0 + c)$, then there exists
$\bar{t} > t_0$ such that $y^*$ is Lyapunov stable on $[t_0, \bar{t})$ for
$y'(t) = f(y(t), y(t - \tau(t)))$. -/
theorem isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var
    {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {yStar t₀ r₀ L : ℝ}
    (heq : IsDdeEquilibrium f yStar)
    (hlip : IsLocalLipschitzAt f yStar r₀ L)
    (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t)
    (hfrozen : IsDdeLyapunovStable f (fun _ ↦ τ t₀) yStar t₀)
    (hvar : ∃ c > 0, ∃ ε₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ w : ℝ → ℝ,
      (∀ s < t₀ + c, |w s - yStar| ≤ ρ) →
      (∀ s₁ < t₀ + c, ∀ s₂ < t₀ + c, |w s₁ - w s₂| ≤ (2 * L * ρ) * |s₁ - s₂|) →
      ∀ t t₁ : ℝ, t ∈ Ico t₀ (t₀ + c) → t₁ ∈ Ico t₀ (t₀ + c) →
        |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))| ≤ ε₁ * ρ * |t - t₁|) :
    ∃ tBar > t₀, IsFiniteTimeDdeStableOn f τ yStar t₀ tBar := by
  rcases hvar with ⟨c, hc, ε₁, hε₁, hvar_bound⟩
  have hres := isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var_on
    heq hlip hτ_nonneg hfrozen hc hε₁ hvar_bound
  exact ⟨_, hres.1, hres.2⟩

end FiniteTimeStability

section CharacteristicRoots

/-- The **scalar delay characteristic quasi-polynomial**
$\Delta(\lambda) = \lambda - a - b e^{-\lambda \tau^*}$ for $y'(t) = a y(t) + b y(t - \tau^*)$,
defined directly as `ODE.hayesCharFun`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev scalarDelayCharPoly (a b τStar : ℝ) (lam : ℂ) : ℂ :=
  ODE.hayesCharFun a b τStar lam

lemma scalarDelayCharPoly_def (a b τStar : ℝ) (lam : ℂ) :
    scalarDelayCharPoly a b τStar lam =
      lam - (a : ℂ) - (b : ℂ) * Complex.exp (-(τStar : ℂ) * lam) := rfl

lemma scalarDelayCharPoly_apply (a b τStar : ℝ) (lam : ℂ) :
    scalarDelayCharPoly a b τStar lam =
      lam - (a : ℂ) - (b : ℂ) * Complex.exp (-(τStar : ℂ) * lam) := rfl

/-- Equality between `scalarDelayCharPoly` and `ODE.hayesCharFun`. -/
theorem scalarDelayCharPoly_eq_hayesCharFun (a b τStar : ℝ) (lam : ℂ) :
    scalarDelayCharPoly a b τStar lam = ODE.hayesCharFun a b τStar lam := rfl

/-- Connection to `ODE.delayCharQuasipoly`. -/
theorem scalarDelayCharPoly_eq_neg_delayCharQuasipoly (a b τStar : ℝ) (lam : ℂ) :
    scalarDelayCharPoly a b τStar lam =
      -ODE.delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b)
        τStar lam := by
  simp only [scalarDelayCharPoly_def, ODE.delayCharQuasipoly_def, ODE.delayCharMatrix_def,
    Matrix.det_fin_one, Matrix.sub_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply, ↓reduceIte, mul_one, Matrix.of_apply, Complex.coe_algebraMap]
  ring

/-- Vanishing of `scalarDelayCharPoly` is equivalent to vanishing of the $1 \times 1$
`ODE.delayCharQuasipoly`. -/
theorem scalarDelayCharPoly_eq_zero_iff_delayCharQuasipoly (a b τStar : ℝ) (lam : ℂ) :
    scalarDelayCharPoly a b τStar lam = 0 ↔
      ODE.delayCharQuasipoly (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b)
        τStar lam = 0 := by
  rw [scalarDelayCharPoly_eq_neg_delayCharQuasipoly, neg_eq_zero]

/-- Equivalence between `ODE.IsDelayAsympStable` for $1 \times 1$ matrices and negative real part
of all roots of `scalarDelayCharPoly`. -/
theorem isDelayAsympStable_fin_one_iff_scalarDelayCharPoly (a b τStar : ℝ) :
    ODE.IsDelayAsympStable (Matrix.of fun _ _ : Fin 1 ↦ a) (Matrix.of fun _ _ : Fin 1 ↦ b) τStar ↔
      ∀ lam : ℂ, scalarDelayCharPoly a b τStar lam = 0 → lam.re < 0 := by
  simp only [ODE.isDelayAsympStable_iff, scalarDelayCharPoly_eq_zero_iff_delayCharQuasipoly]

private lemma exists_local_lipschitz_of_contDiffAt {f : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) : ∃ r₀ L : ℝ,
      IsLocalLipschitzAt f 0 r₀ L := by
  have hf1 : ContDiffAt ℝ ((0 : ℕ) + 1) (Function.uncurry f) (0, 0) := by simpa using hf
  rw [contDiffAt_succ_iff_hasFDerivAt] at hf1
  rcases hf1 with ⟨f', ⟨U, hU, hfU⟩, hf'cont⟩
  rcases Metric.mem_nhds_iff.mp hU with ⟨ρ₁, hρ₁, hball₁⟩
  rcases Metric.mem_nhds_iff.mp
    (hf'cont.continuousAt (Metric.ball_mem_nhds (f' (0, 0)) zero_lt_one)) with ⟨ρ₂, hρ₂, hball₂⟩
  let ρ : ℝ := min ρ₁ ρ₂; have hρ : 0 < ρ := lt_min hρ₁ hρ₂
  refine ⟨ρ / 2, ‖f' (0, 0)‖ + 1, half_pos hρ, by positivity, fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ ↦ ?_⟩
  simp only [sub_zero] at hu₁ hv₁ hu₂ hv₂
  have hmem : ∀ {u v : ℝ}, |u| ≤ ρ / 2 → |v| ≤ ρ / 2 → (u, v) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ :=
    fun hu hv ↦ by
      rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simpa only [sub_zero] using (max_le hu hv).trans_lt (half_lt_self hρ)
  have hbound : ∀ p ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ρ, ‖f' p‖ ≤ ‖f' (0, 0)‖ + 1 := fun p hp ↦ by
    have hdiff : ‖f' p - f' (0, 0)‖ ≤ 1 := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp (hball₂ (Metric.ball_subset_ball (min_le_right ρ₁ ρ₂) hp))).le
    linarith [norm_add_le (f' p - f' (0, 0)) (f' (0, 0)),
      show ‖(f' p - f' (0, 0)) + f' (0, 0)‖ = ‖f' p‖ by simp]
  have hmvt := (convex_ball ((0 : ℝ), (0 : ℝ)) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun p hp ↦ (hfU p (hball₁ (Metric.ball_subset_ball (min_le_left ρ₁ ρ₂) hp))).hasFDerivWithinAt)
    hbound (hmem hu₂ hv₂) (hmem hu₁ hv₁)
  have hnorm_diff : ‖(u₁, v₁) - (u₂, v₂)‖ ≤ |u₁ - u₂| + |v₁ - v₂| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  simpa only [Function.uncurry_apply_pair, Real.norm_eq_abs] using
    hmvt.trans (mul_le_mul_of_nonneg_left hnorm_diff (by positivity))

/-- **Global Frozen-Delay Solution Existence near Linearized-Stable Equilibria**: if $f$ is $C^1$
near $(0, 0)$ with $f(0, 0) = 0$, $\tau^* \ge 0$, and every root $\lambda \in \mathbb{C}$ of
$\lambda - a - b e^{-\lambda \tau^*} = 0$ ($a = \partial_1 f(0, 0)$, $b = \partial_2 f(0, 0)$)
satisfies $\mathrm{Re}(\lambda) < 0$, then there exists $\delta_{\mathrm{ex}} > 0$ such that every
constant initial history $y_0$ with $|y_0| < \delta_{\mathrm{ex}}$ admits a global solution $z$ on
$[t_0, \infty)$ of $z'(t) = f(z(t), z(t - \tau^*))$ with $z(s) = y_0$ for all $s \le t_0$. -/
theorem exists_globalFrozenSol_zero_of_charRoot_re_neg {f : ℝ → ℝ → ℝ} {τStar : ℝ} (t₀ : ℝ)
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : IsDdeEquilibrium f 0)
    (hτStar : 0 ≤ τStar) (hroots : ∀ lam : ℂ,
      scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τStar lam = 0 →
        lam.re < 0) :
    ∃ δ_ex > 0, ∀ y₀ : ℝ, |y₀ - 0| < δ_ex →
      ∃ z : ℝ → ℝ, IsGlobalTimeDepDdeSol f (fun _ ↦ τStar) t₀ z ∧ ∀ s ≤ t₀, z s = y₀ := by
  obtain ⟨r₀, L, hr₀, hL, hlip_bound⟩ := exists_local_lipschitz_of_contDiffAt hf_smooth
  have hr₀_neg : -r₀ ≤ r₀ := by linarith
  let clamp : ℝ → ℝ := fun u ↦ (projIcc (-r₀) r₀ hr₀_neg u : ℝ)
  let fCut : ℝ → ℝ → ℝ := fun u v ↦ f (clamp u) (clamp v)
  have hclamp_eq : ∀ {u : ℝ}, |u| ≤ r₀ → clamp u = u := fun {u} hu ↦ by
    dsimp only [clamp]; rw [projIcc_of_mem hr₀_neg (abs_le.mp hu)]
  have hev_pair : Function.uncurry fCut =ᶠ[𝓝 ((0 : ℝ), (0 : ℝ))] Function.uncurry f := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds ((0 : ℝ), (0 : ℝ)) hr₀) fun p hp ↦ ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff]
      at hp
    exact congrArg₂ f (hclamp_eq hp.1.le) (hclamp_eq hp.2.le)
  have hfCut_smooth : ContDiffAt ℝ 1 (Function.uncurry fCut) (0, 0) :=
    hf_smooth.congr_of_eventuallyEq hev_pair
  have hfCut0 : fCut 0 0 = 0 := by
    have h0 : fCut 0 0 = f 0 0 := hev_pair.eq_of_nhds; rwa [hf0] at h0
  have ha_eq : deriv (fun u ↦ fCut u 0) 0 = deriv (fun u ↦ f u 0) 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₀)
      fun u hu ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
        exact congrArg₂ f (hclamp_eq hu.le) (hclamp_eq (by simp [hr₀.le])))
  have hb_eq : deriv (fun v ↦ fCut 0 v) 0 = deriv (fun v ↦ f 0 v) 0 :=
    Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds (0 : ℝ) hr₀)
      fun v hv ↦ by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hv
        exact congrArg₂ f (hclamp_eq (by simp [hr₀.le])) (hclamp_eq hv.le))
  have hroots_cut : ∀ z : ℂ,
      ODE.hayesCharFun (deriv (fun u ↦ fCut u 0) 0) (deriv (fun v ↦ fCut 0 v) 0) τStar z = 0 →
        z.re < 0 := fun z hz ↦ by
    rw [ha_eq, hb_eq, ← scalarDelayCharPoly_eq_hayesCharFun] at hz; exact hroots z hz
  obtain ⟨δ_stab, hδ_stab, hstab_cut⟩ := ODE.nonlinearScalarDelay_lyapunovStable_zero
    (t₀ := t₀) hτStar hfCut_smooth hfCut0 hroots_cut (r₀ / 2) (half_pos hr₀)
  refine ⟨min δ_stab (r₀ / 2), lt_min hδ_stab (half_pos hr₀), fun y₀ hy₀ ↦ ?_⟩
  rw [sub_zero] at hy₀
  let F : (ℝ → ℝ) → ℝ := fun ψ ↦ fCut (ψ 0) (ψ (-τStar))
  have hF_lip : ODE.IsRetardedLipschitz F τStar (2 * L) := by
    refine ⟨by positivity, fun φ₁ φ₂ hφ₁ hφ₂ ↦ ?_⟩
    rw [Real.norm_eq_abs]
    have hclamp_abs : ∀ u : ℝ, |clamp u - 0| ≤ r₀ := fun u ↦ by
      rw [sub_zero]; exact abs_le.mpr (projIcc (-r₀) r₀ hr₀_neg u).2
    have hclamp_lip : ∀ u₁ u₂ : ℝ, |clamp u₁ - clamp u₂| ≤ |u₁ - u₂| := fun u₁ u₂ ↦ by
      simpa [Subtype.dist_eq, Real.dist_eq] using (LipschitzWith.projIcc hr₀_neg).dist_le_mul u₁ u₂
    have h1 := hlip_bound (clamp (φ₁ 0)) (clamp (φ₁ (-τStar)))
      (clamp (φ₂ 0)) (clamp (φ₂ (-τStar))) (hclamp_abs _) (hclamp_abs _) (hclamp_abs _)
        (hclamp_abs _)
    have h2 : |clamp (φ₁ 0) - clamp (φ₂ 0)| + |clamp (φ₁ (-τStar)) - clamp (φ₂ (-τStar))| ≤
        |φ₁ 0 - φ₂ 0| + |φ₁ (-τStar) - φ₂ (-τStar)| := add_le_add (hclamp_lip _ _) (hclamp_lip _ _)
    have h3 : |φ₁ 0 - φ₂ 0| ≤ ODE.historySupNorm τStar (φ₁ - φ₂) := by
      simpa [Real.norm_eq_abs] using
        ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨neg_nonpos.mpr hτStar, le_rfl⟩
    have h4 : |φ₁ (-τStar) - φ₂ (-τStar)| ≤ ODE.historySupNorm τStar (φ₁ - φ₂) := by
      simpa [Real.norm_eq_abs] using
        ODE.norm_apply_le_historySupNorm (hφ₁.sub hφ₂) ⟨le_rfl, neg_nonpos.mpr hτStar⟩
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans (add_le_add h3 h4)) hL)
      |>.trans_eq (by ring)
  obtain ⟨x, hx⟩ := ODE.exists_isGlobalRetardedSol_of_isRetardedLipschitz hτStar hF_lip
    (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ y₀) (Icc (-τStar) 0))
  let z : ℝ → ℝ := fun t ↦ if t ≤ t₀ then y₀ else x (t - t₀)
  have hz_init : ∀ s ≤ t₀, z s = y₀ := fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd hs h
  have hz_cont : Continuous z := by
    rw [← continuousOn_univ, ← Iic_union_Ici (a := t₀)]
    refine ContinuousOn.union_of_isClosed
      ((continuousOn_const (c := y₀)).congr fun s hs ↦ hz_init s hs) ?_ isClosed_Iic isClosed_Ici
    refine (hx.continuousOn.comp (continuous_sub_right t₀).continuousOn
      fun s hs ↦ by simp only [mem_Ici] at hs ⊢; linarith [hτStar]).congr fun s hs ↦ ?_
    rcases eq_or_lt_of_le (hs : t₀ ≤ s) with rfl | hlt
    · simp only [z, le_rfl, ↓reduceIte, Function.comp_apply, sub_self]
      exact (hx.apply_zero hτStar).symm
    · simp only [z, not_le.mpr hlt, ↓reduceIte, Function.comp_apply]
  have hz_deriv_cut : ∀ t > t₀, HasDerivAt z (fCut (z t) (z (t - τStar))) t := fun t ht ↦ by
    have hd_shift : HasDerivAt (fun s ↦ x (s - t₀)) (F (ODE.historySegment x (t - t₀))) t := by
      simpa [Function.comp_def] using
        (hx.hasDerivAt (sub_pos.mpr ht)).comp t ((hasDerivAt_id t).sub_const t₀)
    have hd_z : HasDerivAt z (F (ODE.historySegment x (t - t₀))) t :=
      hd_shift.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht)
        fun s hs ↦ by simp only [z, ite_eq_right (not_le.mpr (mem_Ioi.mp hs))])
    have hzt : x (t - t₀) = z t := by simp only [z, not_le.mpr ht, ↓reduceIte]
    have hzlag : x (t - t₀ - τStar) = z (t - τStar) := by
      by_cases hlag : t - τStar ≤ t₀
      · rw [hz_init (t - τStar) hlag]; exact hx.eqOn ⟨by linarith, by linarith⟩
      · simp only [z, not_le.mpr (not_le.mp hlag), ↓reduceIte]; ring_nf
    have hval : F (ODE.historySegment x (t - t₀)) = fCut (z t) (z (t - τStar)) := by
      simp only [F, ODE.historySegment_apply, ← hzt, ← hzlag]; ring_nf
    exact hval ▸ hd_z
  have hz_bound : ∀ t : ℝ, |z t| ≤ r₀ := fun t ↦ by
    rcases le_total t t₀ with ht0 | ht0
    · rw [hz_init t ht0]; exact (hy₀.trans_le (min_le_right _ _)).le.trans (half_le_self hr₀.le)
    · exact (hstab_cut z hz_cont hz_deriv_cut
        (fun s hs ↦ by rw [hz_init s hs]; exact hy₀.trans_le (min_le_left _ _)) t ht0).le.trans
        (half_le_self hr₀.le)
  refine ⟨z, ⟨hz_cont, fun t ht ↦ ?_⟩, hz_init⟩
  have hcut_eq : fCut (z t) (z (t - τStar)) = f (z t) (z (t - τStar)) :=
    congrArg₂ f (hclamp_eq (hz_bound t)) (hclamp_eq (hz_bound (t - τStar)))
  exact hcut_eq ▸ hz_deriv_cut t ht

/-- **Principle of Linearized Stability for Frozen-Delay Equations**: if $f$ is $C^1$ near
$(0, 0)$ with $f(0, 0) = 0$, $\tau^* \ge 0$, and every root $\lambda \in \mathbb{C}$ of
$\lambda - a - b e^{-\lambda \tau^*} = 0$ ($a = \partial_1 f(0, 0)$, $b = \partial_2 f(0, 0)$)
satisfies $\mathrm{Re}(\lambda) < 0$, then $y^* = 0$ is Lyapunov stable at $t_0$ for the
frozen-delay equation $y'(t) = f(y(t), y(t - \tau^*))$. -/
theorem isDdeLyapunovStable_zero_of_charRoot_re_neg {f : ℝ → ℝ → ℝ} {τStar : ℝ} (t₀ : ℝ)
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : IsDdeEquilibrium f 0)
    (hτStar : 0 ≤ τStar) (hroots : ∀ lam : ℂ,
      scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τStar lam = 0 →
        lam.re < 0) :
    IsDdeLyapunovStable f (fun _ ↦ τStar) 0 t₀ := by
  refine ⟨exists_globalFrozenSol_zero_of_charRoot_re_neg t₀ hf_smooth hf0 hτStar hroots,
    fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hstab⟩ := ODE.nonlinearScalarDelay_lyapunovStable_zero hτStar hf_smooth hf0
    (fun z hz ↦ hroots z (by rwa [scalarDelayCharPoly_eq_hayesCharFun])) ε hε
  refine ⟨δ, hδ, fun y hy hinit t ht ↦ ?_⟩
  simpa only [sub_zero] using
    hstab y hy.1 hy.2 (fun s hs ↦ by simpa only [sub_zero] using hinit s hs) t ht

private lemma delayVar_of_lip {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {t₀ r₀ L c Kτ : ℝ}
    (hlip : IsLocalLipschitzAt f 0 r₀ L) (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t)
    (hτ_lip : ∀ t ∈ Ico t₀ (t₀ + c), ∀ t₁ ∈ Ico t₀ (t₀ + c), |τ t - τ t₁| ≤ Kτ * |t - t₁|) :
    ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ w : ℝ → ℝ, (∀ s < t₀ + c, |w s - 0| ≤ ρ) →
      (∀ s₁ < t₀ + c, ∀ s₂ < t₀ + c, |w s₁ - w s₂| ≤ (2 * L * ρ) * |s₁ - s₂|) →
      ∀ t t₁ : ℝ, t ∈ Ico t₀ (t₀ + c) → t₁ ∈ Ico t₀ (t₀ + c) →
        |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))| ≤ (2 * L ^ 2 * Kτ + 1) * ρ * |t - t₁| := by
  intro ρ hρ hρ_le w hw_ball hw_lip t t₁ ht ht₁
  have hlag1 : t - τ t < t₀ + c := by linarith [ht.2, hτ_nonneg t ht.1]
  have hlag2 : t - τ t₁ < t₀ + c := by linarith [ht.2, hτ_nonneg t₁ ht₁.1]
  have h1 := hlip.2.2 (w t) (w (t - τ t)) (w t) (w (t - τ t₁))
    ((hw_ball t ht.2).trans hρ_le) ((hw_ball _ hlag1).trans hρ_le)
    ((hw_ball t ht.2).trans hρ_le) ((hw_ball _ hlag2).trans hρ_le)
  rw [sub_self, abs_zero, zero_add] at h1
  have h2 : |w (t - τ t) - w (t - τ t₁)| ≤ (2 * L * ρ) * |τ t - τ t₁| := by
    have hdiff : |(t - τ t) - (t - τ t₁)| = |τ t - τ t₁| := by
      rw [show (t - τ t) - (t - τ t₁) = -(τ t - τ t₁) by ring, abs_neg]
    exact (hw_lip _ hlag1 _ hlag2).trans_eq (by rw [hdiff])
  have hL : 0 ≤ L := hlip.2.1
  calc |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))|
        ≤ L * |w (t - τ t) - w (t - τ t₁)| := h1
    _ ≤ L * ((2 * L * ρ) * |τ t - τ t₁|) := mul_le_mul_of_nonneg_left h2 hL
    _ ≤ L * ((2 * L * ρ) * (Kτ * |t - t₁|)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hτ_lip t ht t₁ ht₁) (by positivity)) hL
    _ = (2 * L ^ 2 * Kτ) * ρ * |t - t₁| := by ring
    _ ≤ (2 * L ^ 2 * Kτ + 1) * ρ * |t - t₁| := by nlinarith [mul_nonneg hρ.le (abs_nonneg (t - t₁))]

/-- **Linearized characteristic root criterion for finite-time stability (Lipschitz delay form)**:
if $f$ is $C^1$ near $(0, 0)$ with $f(0, 0) = 0$, $\tau(t) \ge 0$ for $t \ge t_0$ and $\tau$ is
locally Lipschitz on $[t_0, t_0 + c)$, and all characteristic roots at $\tau(t_0)$ satisfy
$\mathrm{Re}(\lambda) < 0$, then $y^* = 0$ is Lyapunov stable on $[t_0, \bar{t})$ for some
$\bar{t} > t_0$. -/
theorem isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg_of_lip
    {f : ℝ → ℝ → ℝ} {τ : ℝ → ℝ} {t₀ : ℝ}
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : IsDdeEquilibrium f 0)
    (hτ_nonneg : ∀ t ≥ t₀, 0 ≤ τ t)
    (hτ_lip : ∃ c > 0, ∃ Lτ ≥ 0,
      ∀ t ∈ Ico t₀ (t₀ + c), ∀ t₁ ∈ Ico t₀ (t₀ + c), |τ t - τ t₁| ≤ Lτ * |t - t₁|)
    (hroots : ∀ lam : ℂ,
      scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) (τ t₀) lam = 0 →
        lam.re < 0) :
    ∃ tBar > t₀, IsFiniteTimeDdeStableOn f τ 0 t₀ tBar := by
  obtain ⟨r₀, L, hlip⟩ := exists_local_lipschitz_of_contDiffAt hf_smooth
  rcases hτ_lip with ⟨c, hc, Lτ, hLτ, hτ_lip_bound⟩
  exact isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var hf0 hlip hτ_nonneg
    (isDdeLyapunovStable_zero_of_charRoot_re_neg t₀ hf_smooth hf0 (hτ_nonneg t₀ le_rfl) hroots)
    ⟨c, hc, 2 * L ^ 2 * Lτ + 1, by positivity [hlip.2.1],
      delayVar_of_lip hlip hτ_nonneg hτ_lip_bound⟩

/-- **Linearized characteristic root criterion for finite-time stability**: if $f$ is $C^1$ near
$(0, 0)$ with $f(0, 0) = 0$, $\tau^* \ge 0$, and all roots $\lambda \in \mathbb{C}$ of
$\lambda - a - b e^{-\lambda \tau^*} = 0$ with $a = \partial_1 f(0, 0)$ and
$b = \partial_2 f(0, 0)$ satisfy $\mathrm{Re}(\lambda) < 0$, then there exist $c > 0$,
$\varepsilon_c > 0$, and $\bar{t} > t_0$ (depending only on $f$, $t_0$, and $\tau^*$) such that for
every delay function $\tau : \mathbb{R} \to \mathbb{R}$ with $\tau(t) \ge 0$ on $[t_0, \infty)$,
$\tau(t_0) = \tau^*$, and $|\tau(t) - \tau(t_1)| \le \varepsilon_1 |t - t_1|$ on $[t_0, t_0 + c)$
for some $0 < \varepsilon_1 < \varepsilon_c$, the equilibrium $y^* = 0$ is Lyapunov stable on
$[t_0, \bar{t})$. -/
theorem isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg
    {f : ℝ → ℝ → ℝ} {t₀ τStar : ℝ}
    (hf_smooth : ContDiffAt ℝ 1 (Function.uncurry f) (0, 0)) (hf0 : IsDdeEquilibrium f 0)
    (hτStar : 0 ≤ τStar)
    (hroots : ∀ lam : ℂ,
      scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) τStar lam = 0 →
        lam.re < 0) :
    ∃ c > 0, ∃ εc > 0, ∃ tBar > t₀, ∀ (τ : ℝ → ℝ),
      (∀ t ≥ t₀, 0 ≤ τ t) → τ t₀ = τStar →
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ < εc →
        (∀ t ∈ Ico t₀ (t₀ + c), ∀ t₁ ∈ Ico t₀ (t₀ + c), |τ t - τ t₁| ≤ ε₁ * |t - t₁|) →
        IsFiniteTimeDdeStableOn f τ 0 t₀ tBar := by
  obtain ⟨r₀, L, hlip⟩ := exists_local_lipschitz_of_contDiffAt hf_smooth
  have hfrozen := isDdeLyapunovStable_zero_of_charRoot_re_neg t₀ hf_smooth hf0 hτStar hroots
  let c : ℝ := 1
  have hc : 0 < c := zero_lt_one
  let εc : ℝ := 1
  let ε_var_max : ℝ := 2 * L ^ 2 * εc + 1
  have hε_var_max : 0 < ε_var_max := by positivity [hlip.2.1]
  let tBar : ℝ := t₀ + min c (min 1 (1 / (4 * ε_var_max * Real.exp (2 * L + 1) + 1)))
  refine ⟨c, hc, εc, zero_lt_one, tBar, lt_add_of_pos_right t₀ (by positivity),
      fun τ hτ_nonneg hτ_eq ε₁ _ hε₁_lt hτ_ε₁ ↦ ?_⟩
  have hvar_max : ∀ ρ : ℝ, 0 < ρ → ρ ≤ r₀ → ∀ w : ℝ → ℝ, (∀ s < t₀ + c, |w s - 0| ≤ ρ) →
      (∀ s₁ < t₀ + c, ∀ s₂ < t₀ + c, |w s₁ - w s₂| ≤ (2 * L * ρ) * |s₁ - s₂|) →
      ∀ t t₁ : ℝ, t ∈ Ico t₀ (t₀ + c) → t₁ ∈ Ico t₀ (t₀ + c) →
        |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))| ≤ ε_var_max * ρ * |t - t₁| := by
    intro ρ hρ hρ_le w hw_ball hw_lip t t₁ ht ht₁
    have hstep := delayVar_of_lip hlip hτ_nonneg hτ_ε₁ ρ hρ hρ_le w hw_ball hw_lip t t₁ ht ht₁
    have hcoef : 2 * L ^ 2 * ε₁ + 1 ≤ ε_var_max := by
      dsimp only [ε_var_max]; nlinarith [sq_nonneg L]
    exact hstep.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hρ.le)
      (abs_nonneg _))
  exact (isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var_on hf0 hlip hτ_nonneg
    (hτ_eq.symm ▸ hfrozen) hc hε_var_max hvar_max).2

end CharacteristicRoots

section NonVacuityWitnesses

private lemma linear_damped_charRoot_re_neg {τStar : ℝ} (hτStar : 0 ≤ τStar) {lam : ℂ}
    (hlam : scalarDelayCharPoly (deriv (fun u : ℝ ↦ -2 * u + 0) 0)
      (deriv (fun v : ℝ ↦ -2 * 0 + v) 0) τStar lam = 0) : lam.re < 0 := by
  have ha : deriv (fun u : ℝ ↦ -2 * u + 0) 0 = -2 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).add_const (0 : ℝ) :
      HasDerivAt (fun u : ℝ ↦ -2 * u + 0) (-2) 0).deriv
  have hb : deriv (fun v : ℝ ↦ -2 * 0 + v) 0 = 1 :=
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_add (-2 * (0 : ℝ)) :
      HasDerivAt (fun v : ℝ ↦ -2 * 0 + v) 1 0).deriv
  rw [ha, hb, scalarDelayCharPoly_eq_zero_iff_delayCharQuasipoly] at hlam
  exact ODE.isDelayIndepStable_scalar_witness τStar hτStar lam hlam

private lemma linear_damped_contDiffAt :
    ContDiffAt ℝ 1 (Function.uncurry (fun u v : ℝ ↦ -2 * u + v)) (0, 0) := by
  rw [show Function.uncurry (fun u v : ℝ ↦ -2 * u + v) = fun p : ℝ × ℝ ↦ -2 * p.1 + p.2 from rfl]
  fun_prop

/-- Global Lyapunov stability of the equilibrium $y^* = 0$ for the prototype linear frozen-delay
equation $y'(t) = -2 y(t) + y(t - \tau^*)$ at any delay $\tau^* \ge 0$ and initial time
$t_0 \in \mathbb{R}$. -/
theorem isDdeLyapunovStable_linear_frozen {τStar : ℝ} (hτStar : 0 ≤ τStar) (t₀ : ℝ) :
    IsDdeLyapunovStable (fun u v ↦ -2 * u + v) (fun _ ↦ τStar) 0 t₀ :=
  isDdeLyapunovStable_zero_of_charRoot_re_neg t₀ linear_damped_contDiffAt
    (by norm_num [IsDdeEquilibrium]) hτStar fun _ hlam ↦ linear_damped_charRoot_re_neg hτStar hlam

private lemma propDelay_half_lip_on_nonneg {t t₁ : ℝ} (ht : 0 ≤ t) (ht₁ : 0 ≤ t₁) :
    |propDelayTau (1 / 2) (max t 0) - propDelayTau (1 / 2) (max t₁ 0)| ≤ (1 / 2) * |t - t₁| := by
  rw [max_eq_left ht, max_eq_left ht₁]; simp only [propDelayTau]
  rw [show (1 - 1 / 2) * t - (1 - 1 / 2) * t₁ = (1 / 2) * (t - t₁) by ring, abs_mul]; norm_num

/-- **Non-vacuity witness for finite-time stability**: on the genuine proportional-delay equation
$y'(t) = -2 y(t) + y(t - \tau(t))$ with $q = 1/2$, $\tau(t) = (1 - 1/2) \max(t, 0)$, $y^* = 0$,
and $t_0 = 1$ (so $\tau(1) = 1/2 > 0$ and $\tau$ is non-constant), every hypothesis of
`isFiniteTimeDdeStableOn_of_frozen_stable_and_delay_var` holds simultaneously. -/
theorem propDelay_half_satisfies_thm4_hypotheses :
    let f : ℝ → ℝ → ℝ := fun u v ↦ -2 * u + v
    let τ : ℝ → ℝ := fun t ↦ propDelayTau (1 / 2) (max t 0)
    IsDdeEquilibrium f 0 ∧ IsLocalLipschitzAt f 0 1 2 ∧ (∀ t, 0 ≤ τ t) ∧
      IsDdeLyapunovStable f (fun _ ↦ τ 1) 0 1 ∧
      (∃ δ_ex > 0, ∀ y₀ : ℝ, |y₀ - 0| < δ_ex →
        ∃ z : ℝ → ℝ, IsGlobalTimeDepDdeSol f (fun _ ↦ τ 1) 1 z ∧ ∀ s ≤ 1, z s = y₀) ∧
      (∃ c > 0, ∃ ε₁ > 0, ∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → ∀ w : ℝ → ℝ,
        (∀ s < 1 + c, |w s - 0| ≤ ρ) →
        (∀ s₁ < 1 + c, ∀ s₂ < 1 + c, |w s₁ - w s₂| ≤ (2 * 2 * ρ) * |s₁ - s₂|) →
        ∀ t t₁ : ℝ, t ∈ Ico (1 : ℝ) (1 + c) → t₁ ∈ Ico (1 : ℝ) (1 + c) →
          |f (w t) (w (t - τ t)) - f (w t) (w (t - τ t₁))| ≤ ε₁ * ρ * |t - t₁|) := by
  dsimp only
  have hτ_nn : ∀ t, 0 ≤ propDelayTau (1 / 2) (max t 0) :=
    fun t ↦ propDelayTau_nonneg (by norm_num) (le_max_right t 0)
  have hτ1 : propDelayTau (1 / 2) (max (1 : ℝ) 0) = 1 / 2 := by norm_num [propDelayTau]
  refine ⟨by norm_num [IsDdeEquilibrium], ?_, hτ_nn, ?_, ?_, ?_⟩
  · refine ⟨zero_lt_one, by norm_num, fun u₁ v₁ u₂ v₂ _ _ _ _ ↦ ?_⟩
    rw [show (-2 * u₁ + v₁) - (-2 * u₂ + v₂) = -2 * (u₁ - u₂) + (v₁ - v₂) by ring]
    have h1 : |-2 * (u₁ - u₂) + (v₁ - v₂)| ≤ 2 * |u₁ - u₂| + |v₁ - v₂| := by
      simpa [abs_mul] using abs_add_le (-2 * (u₁ - u₂)) (v₁ - v₂)
    linarith [abs_nonneg (v₁ - v₂)]
  · rw [hτ1]; exact isDdeLyapunovStable_linear_frozen (by norm_num) 1
  · exact exists_globalFrozenSol_zero_of_charRoot_re_neg 1 linear_damped_contDiffAt
      (by norm_num [IsDdeEquilibrium]) (hτ_nn 1) fun _ hlam ↦
        linear_damped_charRoot_re_neg (hτ_nn 1) (hτ1 ▸ hlam)
  · refine ⟨1, zero_lt_one, 2, by norm_num, fun ρ hρ _ w _ hw_lip t t₁ ht ht₁ ↦ ?_⟩
    rw [show (-2 * w t + w (t - propDelayTau (1 / 2) (max t 0))) -
        (-2 * w t + w (t - propDelayTau (1 / 2) (max t₁ 0))) =
        w (t - propDelayTau (1 / 2) (max t 0)) - w (t - propDelayTau (1 / 2) (max t₁ 0)) by ring]
    have hstep := hw_lip (t - propDelayTau (1 / 2) (max t 0)) (by linarith [ht.2, hτ_nn t])
      (t - propDelayTau (1 / 2) (max t₁ 0)) (by linarith [ht.2, hτ_nn t₁])
    have harg : |(t - propDelayTau (1 / 2) (max t 0)) -
        (t - propDelayTau (1 / 2) (max t₁ 0))| ≤ (1 / 2) * |t - t₁| := by
      rw [show (t - propDelayTau (1 / 2) (max t 0)) - (t - propDelayTau (1 / 2) (max t₁ 0)) =
        -(propDelayTau (1 / 2) (max t 0) - propDelayTau (1 / 2) (max t₁ 0)) by ring, abs_neg]
      exact propDelay_half_lip_on_nonneg (by linarith [ht.1]) (by linarith [ht₁.1])
    nlinarith

/-- **Delay-dependent Hayes stability witness**: on the proportional-delay equation
$y'(t) = -y(t - \tau(t))$ with $(a, b) = (0, -1)$, $q = 1/2$, $\tau(t) = (1 - q) \max(t, 0)$,
and $t_0 = 2$ (so $\tau(2) = 1$), every hypothesis of
`isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg_of_lip` and
`isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg` holds simultaneously via
`ODE.re_neg_of_hayesUnitCharFun_zero_neg_one`. -/
theorem delayDepPropDelay_satisfies_cor5_hypotheses :
    let f : ℝ → ℝ → ℝ := fun _ v ↦ -v
    let τ : ℝ → ℝ := fun t ↦ propDelayTau (1 / 2) (max t 0)
    ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧ IsDdeEquilibrium f 0 ∧ (∀ t, 0 ≤ τ t) ∧
      (∃ c > 0, ∃ Lτ ≥ 0,
        ∀ t ∈ Ico (2 : ℝ) (2 + c), ∀ t₁ ∈ Ico (2 : ℝ) (2 + c), |τ t - τ t₁| ≤ Lτ * |t - t₁|) ∧
      (∀ lam : ℂ,
        scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) (τ 2) lam = 0 →
          lam.re < 0) := by
  dsimp only
  refine ⟨?_, by norm_num [IsDdeEquilibrium],
    fun t ↦ propDelayTau_nonneg (by norm_num) (le_max_right t 0), ?_, ?_⟩
  · rw [show Function.uncurry (fun _ v : ℝ ↦ -v) = fun p : ℝ × ℝ ↦ -p.2 from rfl]; fun_prop
  · exact ⟨1, zero_lt_one, 1 / 2, by norm_num,
      fun t ht t₁ ht₁ ↦ propDelay_half_lip_on_nonneg (by linarith [ht.1]) (by linarith [ht₁.1])⟩
  · intro lam hlam
    have ha : deriv (fun _ : ℝ ↦ (-0 : ℝ)) 0 = 0 := (hasDerivAt_const (0 : ℝ) (-0 : ℝ)).deriv
    have hb : deriv (fun v : ℝ ↦ -v) 0 = -1 := (hasDerivAt_id (0 : ℝ)).neg.deriv
    have hτ2 : propDelayTau (1 / 2) (max (2 : ℝ) 0) = 1 := by norm_num [propDelayTau]
    rw [hτ2, ha, hb, scalarDelayCharPoly_eq_hayesCharFun, ODE.hayesCharFun_one] at hlam
    exact ODE.re_neg_of_hayesUnitCharFun_zero_neg_one hlam

/-- **Non-vacuity witness for the linearized characteristic root criterion**: on the concrete
proportional-delay equation $y'(t) = -2 y(t) + y(q t)$ with $q = 1/2$,
$\tau(t) = (1 - q) \max(t, 0)$ (so $\tau(t) = (1 - q) t$ for all $t \ge 0$), and $t_0 = 0$, every
hypothesis of `isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg_of_lip` and
`isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg` holds simultaneously. -/
theorem linearPropDelay_satisfies_cor5_hypotheses :
    let f : ℝ → ℝ → ℝ := fun u v ↦ -2 * u + v
    let τ : ℝ → ℝ := fun t ↦ propDelayTau (1 / 2) (max t 0)
    ContDiffAt ℝ 1 (Function.uncurry f) (0, 0) ∧ IsDdeEquilibrium f 0 ∧ (∀ t, 0 ≤ τ t) ∧
      (∃ c > 0, ∃ Lτ ≥ 0,
        ∀ t ∈ Ico (0 : ℝ) (0 + c), ∀ t₁ ∈ Ico (0 : ℝ) (0 + c), |τ t - τ t₁| ≤ Lτ * |t - t₁|) ∧
      (∀ lam : ℂ,
        scalarDelayCharPoly (deriv (fun u ↦ f u 0) 0) (deriv (fun v ↦ f 0 v) 0) (τ 0) lam = 0 →
          lam.re < 0) := by
  dsimp only
  refine ⟨linear_damped_contDiffAt, by norm_num [IsDdeEquilibrium],
    fun t ↦ propDelayTau_nonneg (by norm_num) (le_max_right t 0), ?_, ?_⟩
  · exact ⟨1, zero_lt_one, 1 / 2, by norm_num,
      fun t ht t₁ ht₁ ↦ propDelay_half_lip_on_nonneg (by linarith [ht.1]) (by linarith [ht₁.1])⟩
  · intro lam hlam
    have hτ0 : propDelayTau (1 / 2) (max (0 : ℝ) 0) = 0 := by simp [propDelayTau]
    rw [hτ0] at hlam; exact linear_damped_charRoot_re_neg le_rfl hlam

/-- **Concrete instantiation of Corollary 5 on a non-constant proportional delay**: instantiating
`isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg` on $y'(t) = -2 y(t) + y(qt)$ at $t_0 = 0$ yields
explicit $0 < q < 1$ and $\bar{t} > 0$ such that the proportional delay
$\tau(t) = (1 - q)\max(t, 0)$ (which is strictly increasing and non-constant on $[0, \infty)$)
has Lyapunov-stable equilibrium $y^* = 0$ on $[0, \bar{t})$. -/
theorem propDelay_cor5_instantiation :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ ∃ tBar > (0 : ℝ),
      IsFiniteTimeDdeStableOn (fun u v ↦ -2 * u + v) (fun t ↦ propDelayTau q (max t 0))
        0 0 tBar := by
  obtain ⟨c, hc, εc, hεc, tBar, htBar, hstab⟩ :=
    isFiniteTimeDdeStableOn_zero_of_charRoot_re_neg (t₀ := 0) (τStar := 0)
      linear_damped_contDiffAt (by norm_num [IsDdeEquilibrium]) le_rfl
      fun _ hlam ↦ linear_damped_charRoot_re_neg le_rfl hlam
  let ε₁ : ℝ := min (εc / 2) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (half_pos hεc) (by norm_num)
  have hε₁_lt : ε₁ < εc := (min_le_left _ _).trans_lt (half_lt_self hεc)
  have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  let q : ℝ := 1 - ε₁
  refine ⟨q, by linarith, by linarith, tBar, htBar, hstab (fun t ↦ propDelayTau q (max t 0))
    (fun t _ ↦ propDelayTau_nonneg (by linarith) (le_max_right t 0))
    (by simp [propDelayTau]) ε₁ hε₁_pos hε₁_lt fun t ht t₁ ht₁ ↦ ?_⟩
  rw [max_eq_left ht.1, max_eq_left ht₁.1]
  simp only [propDelayTau]
  rw [show (1 - q) * t - (1 - q) * t₁ = ε₁ * (t - t₁) by dsimp only [q]; ring, abs_mul,
    abs_of_pos hε₁_pos]

end NonVacuityWitnesses

end Papers.arxiv_2303_09543

end

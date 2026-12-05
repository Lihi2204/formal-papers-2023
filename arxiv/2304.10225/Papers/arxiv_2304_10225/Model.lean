module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo,
   Seok-Bae Yun, "Mathematical modeling of trend cycle: Fad, Fashion and Classic",
   arXiv:2304.10225 (v1), https://arxiv.org/abs/2304.10225. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2304_10225.Horizons

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Rescaled, Unscaled, and Time-Dependent Recurring Trend-Cycle ODE Systems

This module formalizes the unscaled population-$N$ trend-cycle ODE system, the normalized rescaled
system, and the time-dependent recurring-cycle extension from Section 2 and Section 4.3 of
Hyeong-Ohk Bae, Seung Yeon Cho, Jane Yoo, and Seok-Bae Yun, *"Mathematical modeling of trend cycle:
Fad, Fashion and Classic"* (`arXiv:2304.10225v1`), together with total-population conservation,
post-transition power-law ODE reduction, and the exact equivalence between unscaled and rescaled
solutions for $N > 0$.

## Main declarations

- `Papers.arxiv_2304_10225.rescaledSDrift`, `Papers.arxiv_2304_10225.rescaledIDrift`,
  `Papers.arxiv_2304_10225.rescaledRDrift`: right-hand sides of the normalized compartmental ODE
  system.
- `Papers.arxiv_2304_10225.IsRescaledTrendSolOn`,
  `Papers.arxiv_2304_10225.IsRescaledTrendSol`: local and full active-horizon solution
  predicates for the rescaled system.
- `Papers.arxiv_2304_10225.unscaledSDrift`, `Papers.arxiv_2304_10225.unscaledIDrift`,
  `Papers.arxiv_2304_10225.unscaledRDrift`, `Papers.arxiv_2304_10225.IsUnscaledTrendSolOn`,
  `Papers.arxiv_2304_10225.IsUnscaledTrendSol`: unscaled population-$N$ system and exact
  equivalence `isUnscaledTrendSol_iff_isRescaledTrendSol`.
- `Papers.arxiv_2304_10225.IsRecurringTrendSolOn`,
  `Papers.arxiv_2304_10225.sinusoidalRecurrenceRate`: time-dependent recurrence extension
  $\delta(t) = 0.4 + 0.5 \sin((\pi / 2) t - 1)$ and mass conservation.

## Source correspondence

- Source file: `fashion_modelling_mono_-_20230201.tex`
  (`arXiv:2304.10225v1`), Section 2 and Section 4.3:
  - `\label{conservation}`: `unscaled_total_population_eq`,
    `IsRescaledTrendSol.total_population_eq`, `recurring_total_population_eq`.
  - `\label{mono model I}` and `\label{mono fashion model}`: `unscaledSDrift`, `unscaledIDrift`,
    `unscaledRDrift`, `IsUnscaledTrendSolOn`, `IsUnscaledTrendSol`.
  - `\label{main model scale}` and `\label{main model scale 2}`:
    `rescaledSDrift`, `rescaledIDrift`, `rescaledRDrift`,
    `IsRescaledTrendSolOn`, `IsRescaledTrendSol`,
    `IsRescaledTrendSol.hasDerivAt_I_postTransition`,
    `IsRescaledTrendSol.hasDerivAt_R_postTransition`,
    `isUnscaledTrendSolOn_iff_isRescaledTrendSolOn`,
    `isUnscaledTrendSol_iff_isRescaledTrendSol`.
  - Section 4.3: `IsRecurringTrendSolOn`, `sinusoidalRecurrenceRate`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2304_10225

/-- Rescaled potential-adopter drift $-\alpha(i) i s + \delta r$. -/
def rescaledSDrift (m₁ m₂ ℓα δ s i r : ℝ) : ℝ :=
  -adoptionRate m₁ m₂ ℓα i * i * s + δ * r

theorem rescaledSDrift_def (m₁ m₂ ℓα δ : ℝ) :
    rescaledSDrift m₁ m₂ ℓα δ = fun s i r ↦ -adoptionRate m₁ m₂ ℓα i * i * s + δ * r := rfl

@[grind =] theorem rescaledSDrift_apply (m₁ m₂ ℓα δ s i r : ℝ) :
    rescaledSDrift m₁ m₂ ℓα δ s i r = -adoptionRate m₁ m₂ ℓα i * i * s + δ * r := rfl

/-- Rescaled active-adopter drift $\alpha(i) i s - \beta i$. -/
def rescaledIDrift (m₁ m₂ ℓα βVal s i : ℝ) : ℝ :=
  adoptionRate m₁ m₂ ℓα i * i * s - βVal * i

theorem rescaledIDrift_def (m₁ m₂ ℓα : ℝ) :
    rescaledIDrift m₁ m₂ ℓα = fun βVal s i ↦ adoptionRate m₁ m₂ ℓα i * i * s - βVal * i := rfl

@[grind =] theorem rescaledIDrift_apply (m₁ m₂ ℓα βVal s i : ℝ) :
    rescaledIDrift m₁ m₂ ℓα βVal s i = adoptionRate m₁ m₂ ℓα i * i * s - βVal * i := rfl

/-- Rescaled trend-leaver drift $\beta i - \delta r$. -/
def rescaledRDrift (δ βVal i r : ℝ) : ℝ :=
  βVal * i - δ * r

theorem rescaledRDrift_def (δ : ℝ) :
    rescaledRDrift δ = fun βVal i r ↦ βVal * i - δ * r := rfl

@[grind =] theorem rescaledRDrift_apply (δ βVal i r : ℝ) :
    rescaledRDrift δ βVal i r = βVal * i - δ * r := rfl

/-- Exact pointwise cancellation of the three rescaled compartmental drifts. -/
@[simp, grind =] theorem rescaledDrift_sum_eq_zero (m₁ m₂ ℓα δ βVal s i r : ℝ) :
    rescaledSDrift m₁ m₂ ℓα δ s i r +
      rescaledIDrift m₁ m₂ ℓα βVal s i +
      rescaledRDrift δ βVal i r = 0 := by
  rw [rescaledSDrift_apply, rescaledIDrift_apply, rescaledRDrift_apply]
  ring

/-- Set-localized solution predicate for the rescaled trend-cycle ODE system on $U \subseteq
\mathbb{R}$. -/
def IsRescaledTrendSolOn (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ t ∈ U,
    HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt I
      (rescaledIDrift m₁ m₂ ℓα
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (S t) (I t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt R
      (rescaledRDrift δ
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (I t) (R t)) U t)

theorem isRescaledTrendSolOn_def (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsRescaledTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U =
      ((∀ t ∈ U,
        HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (rescaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t)) := rfl

@[simp, grind =] theorem isRescaledTrendSolOn_iff
    (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsRescaledTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U ↔
      (∀ t ∈ U,
        HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (rescaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t) := Iff.rfl

/-- Full active-horizon solution predicate for the rescaled trend-cycle ODE system on
`horizonSet (extinctionTimeEReal I)`, including right-continuity at $t = 0$ and continuous
extinction extension to $[0, T]$ whenever $T_* = T \in (0, \infty)$. -/
def IsRescaledTrendSol (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) : Prop :=
  (ContinuousWithinAt S (Set.Ici 0) 0 ∧
    ContinuousWithinAt I (Set.Ici 0) 0 ∧
    ContinuousWithinAt R (Set.Ici 0) 0) ∧
  (∀ t ∈ horizonSet (extinctionTimeEReal I),
    HasDerivWithinAt S
      (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t))
      (horizonSet (extinctionTimeEReal I)) t) ∧
  (∀ t ∈ horizonSet (extinctionTimeEReal I),
    HasDerivWithinAt I
      (rescaledIDrift m₁ m₂ ℓα
        (rejectionRate m₃ m₄ ℓβ p I
          (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (S t) (I t))
      (horizonSet (extinctionTimeEReal I)) t) ∧
  (∀ t ∈ horizonSet (extinctionTimeEReal I),
    HasDerivWithinAt R
      (rescaledRDrift δ
        (rejectionRate m₃ m₄ ℓβ p I
          (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (I t) (R t))
      (horizonSet (extinctionTimeEReal I)) t) ∧
  (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
    ContinuousOn S (Set.Icc 0 T) ∧
      ContinuousOn I (Set.Icc 0 T) ∧
      ContinuousOn R (Set.Icc 0 T) ∧
      I T = 0)

theorem isRescaledTrendSol_def (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) :
    IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R =
      ((ContinuousWithinAt S (Set.Ici 0) 0 ∧
        ContinuousWithinAt I (Set.Ici 0) 0 ∧
        ContinuousWithinAt R (Set.Ici 0) 0) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt S
          (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt R
          (rescaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p I
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
        ContinuousOn S (Set.Icc 0 T) ∧
          ContinuousOn I (Set.Icc 0 T) ∧
          ContinuousOn R (Set.Icc 0 T) ∧
          I T = 0)) := rfl

@[simp, grind =] theorem isRescaledTrendSol_iff (m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) :
    IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R ↔
      (ContinuousWithinAt S (Set.Ici 0) 0 ∧
        ContinuousWithinAt I (Set.Ici 0) 0 ∧
        ContinuousWithinAt R (Set.Ici 0) 0) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt S
          (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ t ∈ horizonSet (extinctionTimeEReal I),
        HasDerivWithinAt R
          (rescaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p I
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t))
          (horizonSet (extinctionTimeEReal I)) t) ∧
      (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
        ContinuousOn S (Set.Icc 0 T) ∧
          ContinuousOn I (Set.Icc 0 T) ∧
          ContinuousOn R (Set.Icc 0 T) ∧
          I T = 0) := Iff.rfl

/-- Constructor for `IsRescaledTrendSol`. -/
theorem IsRescaledTrendSol.mk {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (hzero : ContinuousWithinAt S (Set.Ici 0) 0 ∧
      ContinuousWithinAt I (Set.Ici 0) 0 ∧
      ContinuousWithinAt R (Set.Ici 0) 0)
    (hS : ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt S
        (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t))
        (horizonSet (extinctionTimeEReal I)) t)
    (hI : ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt I
        (rescaledIDrift m₁ m₂ ℓα
          (rejectionRate m₃ m₄ ℓβ p I
            (transitionTimeEReal I (extinctionTimeEReal I)) t)
          (S t) (I t))
        (horizonSet (extinctionTimeEReal I)) t)
    (hR : ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt R
        (rescaledRDrift δ
          (rejectionRate m₃ m₄ ℓβ p I
            (transitionTimeEReal I (extinctionTimeEReal I)) t)
          (I t) (R t))
        (horizonSet (extinctionTimeEReal I)) t)
    (hterm : ∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
      ContinuousOn S (Set.Icc 0 T) ∧
        ContinuousOn I (Set.Icc 0 T) ∧
        ContinuousOn R (Set.Icc 0 T) ∧
        I T = 0) :
    IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R :=
  ⟨hzero, hS, hI, hR, hterm⟩

theorem IsRescaledTrendSol.continuousWithinAt_zero {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    ContinuousWithinAt S (Set.Ici 0) 0 ∧
      ContinuousWithinAt I (Set.Ici 0) 0 ∧
      ContinuousWithinAt R (Set.Ici 0) 0 := h.1

theorem IsRescaledTrendSol.hasDerivS {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt S
        (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t))
        (horizonSet (extinctionTimeEReal I)) t := h.2.1

theorem IsRescaledTrendSol.hasDerivI {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt I
        (rescaledIDrift m₁ m₂ ℓα
          (rejectionRate m₃ m₄ ℓβ p I
            (transitionTimeEReal I (extinctionTimeEReal I)) t)
          (S t) (I t))
        (horizonSet (extinctionTimeEReal I)) t := h.2.2.1

theorem IsRescaledTrendSol.hasDerivR {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    ∀ t ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt R
        (rescaledRDrift δ
          (rejectionRate m₃ m₄ ℓβ p I
            (transitionTimeEReal I (extinctionTimeEReal I)) t)
          (I t) (R t))
        (horizonSet (extinctionTimeEReal I)) t := h.2.2.2.1

theorem IsRescaledTrendSol.terminal_extinction {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    ∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
      ContinuousOn S (Set.Icc 0 T) ∧
        ContinuousOn I (Set.Icc 0 T) ∧
        ContinuousOn R (Set.Icc 0 T) ∧
        I T = 0 := h.2.2.2.2

/-- Every `IsRescaledTrendSol` restricts to `IsRescaledTrendSolOn` on
`horizonSet (extinctionTimeEReal I)`. -/
theorem IsRescaledTrendSol.on_horizonSet {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) :
    IsRescaledTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (horizonSet (extinctionTimeEReal I)) :=
  ⟨h.hasDerivS, h.hasDerivI, h.hasDerivR⟩

/-- Interior two-sided derivative of $S$ at any $0 < t < T_*$. -/
theorem IsRescaledTrendSol.hasDerivAt_S {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {t : ℝ}
    (ht0 : 0 < t) (htT : (t : EReal) < extinctionTimeEReal I) :
    HasDerivAt S (rescaledSDrift m₁ m₂ ℓα δ (S t) (I t) (R t)) t :=
  (h.hasDerivS t ⟨ht0.le, htT⟩).hasDerivAt (horizonSet_mem_nhds ht0 htT)

/-- Interior two-sided derivative of $I$ at any $0 < t < T_*$. -/
theorem IsRescaledTrendSol.hasDerivAt_I {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {t : ℝ}
    (ht0 : 0 < t) (htT : (t : EReal) < extinctionTimeEReal I) :
    HasDerivAt I
      (rescaledIDrift m₁ m₂ ℓα
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (S t) (I t)) t :=
  (h.hasDerivI t ⟨ht0.le, htT⟩).hasDerivAt (horizonSet_mem_nhds ht0 htT)

/-- Interior two-sided derivative of $R$ at any $0 < t < T_*$. -/
theorem IsRescaledTrendSol.hasDerivAt_R {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {t : ℝ}
    (ht0 : 0 < t) (htT : (t : EReal) < extinctionTimeEReal I) :
    HasDerivAt R
      (rescaledRDrift δ
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (I t) (R t)) t :=
  (h.hasDerivR t ⟨ht0.le, htT⟩).hasDerivAt (horizonSet_mem_nhds ht0 htT)

/-- Post-transition interior derivative of $I$ ($I' = \alpha(I) I S - C_* I^{p + 1}$) when
$t_* = \mathrm{ts} < t < T_*$ and $0 < I(t)$. -/
theorem IsRescaledTrendSol.hasDerivAt_I_postTransition {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {ts t : ℝ}
    (hts : transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal))
    (ht : ts < t) (htT : (t : EReal) < extinctionTimeEReal I) (hIt : 0 < I t) :
    HasDerivAt I
      (adoptionRate m₁ m₂ ℓα (I t) * I t * S t -
        transitionConst m₃ m₄ ℓβ p (I ts) * (I t) ^ (p + 1)) t := by
  have hts_nonneg : 0 ≤ ts := by
    apply EReal.coe_nonneg.mp
    rw [← hts]
    exact nonneg_transitionTimeEReal I (extinctionTimeEReal I)
  have hd := h.hasDerivAt_I (hts_nonneg.trans_lt ht) htT
  rw [hts, rescaledIDrift_apply, rejectionRate_mul_of_gt_coe ht hIt] at hd
  exact hd

/-- Post-transition interior derivative of $R$ ($R' = C_* I^{p + 1} - \delta R$) when
$t_* = \mathrm{ts} < t < T_*$ and $0 < I(t)$. -/
theorem IsRescaledTrendSol.hasDerivAt_R_postTransition {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ}
    {S I R : ℝ → ℝ} (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {ts t : ℝ}
    (hts : transitionTimeEReal I (extinctionTimeEReal I) = (ts : EReal))
    (ht : ts < t) (htT : (t : EReal) < extinctionTimeEReal I) (hIt : 0 < I t) :
    HasDerivAt R
      (transitionConst m₃ m₄ ℓβ p (I ts) * (I t) ^ (p + 1) - δ * R t) t := by
  have hts_nonneg : 0 ≤ ts := by
    apply EReal.coe_nonneg.mp
    rw [← hts]
    exact nonneg_transitionTimeEReal I (extinctionTimeEReal I)
  have hd := h.hasDerivAt_R (hts_nonneg.trans_lt ht) htT
  rw [hts, rescaledRDrift_apply, rejectionRate_mul_of_gt_coe ht hIt] at hd
  exact hd

/-- Continuity of $(S, I, R)$ on every compact subinterval $[0, T]$ with $(T : \mathrm{EReal}) \le
T_*$. -/
theorem IsRescaledTrendSol.continuousOn_Icc {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R) {T : ℝ}
    (hT : (T : EReal) ≤ extinctionTimeEReal I) :
    ContinuousOn S (Set.Icc 0 T) ∧
      ContinuousOn I (Set.Icc 0 T) ∧
      ContinuousOn R (Set.Icc 0 T) := by
  rcases lt_or_ge T 0 with hneg | h0
  · rw [Set.Icc_eq_empty (not_le.mpr hneg)]
    exact ⟨continuousOn_empty _, continuousOn_empty _, continuousOn_empty _⟩
  rcases eq_or_lt_of_le h0 with rfl | hpos
  · rw [Set.Icc_self]
    exact ⟨continuousOn_singleton _ _, continuousOn_singleton _ _, continuousOn_singleton _ _⟩
  rcases lt_or_eq_of_le hT with hlt | heq
  · have hsub : Set.Icc 0 T ⊆ horizonSet (extinctionTimeEReal I) := fun t ht ↦
      ⟨ht.1, (EReal.coe_le_coe_iff.mpr ht.2).trans_lt hlt⟩
    have hcS : ContinuousOn S (horizonSet (extinctionTimeEReal I)) :=
      fun t ht ↦ (h.hasDerivS t ht).continuousWithinAt
    have hcI : ContinuousOn I (horizonSet (extinctionTimeEReal I)) :=
      fun t ht ↦ (h.hasDerivI t ht).continuousWithinAt
    have hcR : ContinuousOn R (horizonSet (extinctionTimeEReal I)) :=
      fun t ht ↦ (h.hasDerivR t ht).continuousWithinAt
    exact ⟨hcS.mono hsub, hcI.mono hsub, hcR.mono hsub⟩
  · obtain ⟨hS, hI, hR, _⟩ := h.terminal_extinction T hpos heq.symm
    exact ⟨hS, hI, hR⟩

private lemma eq_const_of_hasDerivWithinAt_zero_convex {U : Set ℝ} {f : ℝ → ℝ}
    (hconv : Convex ℝ U) (huniq : UniqueDiffOn ℝ U)
    (hd : ∀ t ∈ U, HasDerivWithinAt f 0 U t) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) :
    f t₁ = f t₂ := by
  have hdiff : DifferentiableOn ℝ f U := fun t ht ↦ (hd t ht).differentiableWithinAt
  have hfderiv : ∀ t ∈ U, fderivWithin ℝ f U t = 0 := by
    intro t ht
    simp [(hd t ht).hasFDerivWithinAt.fderivWithin (huniq t ht)]
  exact Convex.is_const_of_fderivWithin_eq_zero hconv hdiff hfderiv ht₁ ht₂

private lemma eq_at_zero_of_hasDerivWithinAt_zero_Icc {T : ℝ} {f : ℝ → ℝ}
    (hd : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f 0 (Set.Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    f t = f 0 := by
  have h0T : 0 ≤ T := ht.1.trans ht.2
  rcases eq_or_lt_of_le h0T with rfl | hpos
  · have ht0 : t = 0 := le_antisymm ht.2 ht.1
    rw [ht0]
  · exact eq_const_of_hasDerivWithinAt_zero_convex (convex_Icc 0 T) (uniqueDiffOn_Icc hpos) hd ht
      ⟨le_rfl, hpos.le⟩

/-- Conservation of total rescaled mass $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ on the active
horizon `horizonSet (extinctionTimeEReal I)`. -/
theorem IsRescaledTrendSol.total_population_eq {m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ}
    (h : IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R)
    {t : ℝ} (ht : t ∈ horizonSet (extinctionTimeEReal I)) :
    S t + I t + R t = S 0 + I 0 + R 0 := by
  have h0 : (0 : ℝ) ∈ horizonSet (extinctionTimeEReal I) :=
    ⟨le_rfl, (EReal.coe_le_coe_iff.mpr ht.1).trans_lt ht.2⟩
  have hsum : ∀ τ ∈ horizonSet (extinctionTimeEReal I),
      HasDerivWithinAt (fun u ↦ S u + I u + R u) 0 (horizonSet (extinctionTimeEReal I)) τ := by
    intro τ hτ
    have h12 := (h.hasDerivS τ hτ).add (h.hasDerivI τ hτ)
    have h123 := h12.add (h.hasDerivR τ hτ)
    rw [rescaledDrift_sum_eq_zero] at h123
    exact h123
  exact eq_const_of_hasDerivWithinAt_zero_convex
    (convex_horizonSet _) (uniqueDiffOn_horizonSet _) hsum ht h0

/-- Unscaled potential-adopter drift $-(\alpha(I/N)/N) I S + \delta R$ for total population $N$. -/
def unscaledSDrift (N m₁ m₂ ℓα δ SVal IVal RVal : ℝ) : ℝ :=
  -(adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal + δ * RVal

theorem unscaledSDrift_def (N m₁ m₂ ℓα δ : ℝ) :
    unscaledSDrift N m₁ m₂ ℓα δ =
      fun SVal IVal RVal ↦ -(adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal + δ * RVal := rfl

@[grind =] theorem unscaledSDrift_apply (N m₁ m₂ ℓα δ SVal IVal RVal : ℝ) :
    unscaledSDrift N m₁ m₂ ℓα δ SVal IVal RVal =
      -(adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal + δ * RVal := rfl

/-- Unscaled active-adopter drift $(\alpha(I/N)/N) I S - \beta I$ for total population $N$. -/
def unscaledIDrift (N m₁ m₂ ℓα βVal SVal IVal : ℝ) : ℝ :=
  (adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal - βVal * IVal

theorem unscaledIDrift_def (N m₁ m₂ ℓα : ℝ) :
    unscaledIDrift N m₁ m₂ ℓα =
      fun βVal SVal IVal ↦ (adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal - βVal * IVal :=
  rfl

@[grind =] theorem unscaledIDrift_apply (N m₁ m₂ ℓα βVal SVal IVal : ℝ) :
    unscaledIDrift N m₁ m₂ ℓα βVal SVal IVal =
      (adoptionRate m₁ m₂ ℓα (IVal / N) / N) * IVal * SVal - βVal * IVal := rfl

/-- Unscaled trend-leaver drift $\beta I - \delta R$. -/
def unscaledRDrift (δ βVal IVal RVal : ℝ) : ℝ :=
  βVal * IVal - δ * RVal

theorem unscaledRDrift_def (δ : ℝ) :
    unscaledRDrift δ = fun βVal IVal RVal ↦ βVal * IVal - δ * RVal := rfl

@[grind =] theorem unscaledRDrift_apply (δ βVal IVal RVal : ℝ) :
    unscaledRDrift δ βVal IVal RVal = βVal * IVal - δ * RVal := rfl

/-- Exact pointwise cancellation of the three unscaled compartmental drifts. -/
@[simp, grind =] theorem unscaledDrift_sum_eq_zero (N m₁ m₂ ℓα δ βVal SVal IVal RVal : ℝ) :
    unscaledSDrift N m₁ m₂ ℓα δ SVal IVal RVal +
      unscaledIDrift N m₁ m₂ ℓα βVal SVal IVal +
      unscaledRDrift δ βVal IVal RVal = 0 := by
  rw [unscaledSDrift_apply, unscaledIDrift_apply, unscaledRDrift_apply]
  ring

/-- Set-localized solution predicate for the unscaled population-$N$ trend-cycle ODE system on
$U \subseteq \mathbb{R}$. -/
def IsUnscaledTrendSolOn (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ t ∈ U,
    HasDerivWithinAt S (unscaledSDrift N m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt I
      (unscaledIDrift N m₁ m₂ ℓα
        (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
          (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (S t) (I t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt R
      (unscaledRDrift δ
        (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
          (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (I t) (R t)) U t)

theorem isUnscaledTrendSolOn_def
    (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U =
      ((∀ t ∈ U,
        HasDerivWithinAt S (unscaledSDrift N m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (unscaledIDrift N m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (unscaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t)) := rfl

@[simp, grind =] theorem isUnscaledTrendSolOn_iff
    (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U ↔
      (∀ t ∈ U,
        HasDerivWithinAt S (unscaledSDrift N m₁ m₂ ℓα δ (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (unscaledIDrift N m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (unscaledRDrift δ
            (rejectionRate m₃ m₄ ℓβ p (fun τ ↦ I τ / N)
              (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t) := Iff.rfl

/-- Full active-horizon solution predicate for the unscaled population-$N$ trend-cycle ODE system
on `horizonSet (extinctionTimeEReal I)`. -/
def IsUnscaledTrendSol (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) : Prop :=
  (ContinuousWithinAt S (Set.Ici 0) 0 ∧
    ContinuousWithinAt I (Set.Ici 0) 0 ∧
    ContinuousWithinAt R (Set.Ici 0) 0) ∧
  IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (horizonSet (extinctionTimeEReal I)) ∧
  (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
    ContinuousOn S (Set.Icc 0 T) ∧
      ContinuousOn I (Set.Icc 0 T) ∧
      ContinuousOn R (Set.Icc 0 T) ∧
      I T = 0)

theorem isUnscaledTrendSol_def (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) :
    IsUnscaledTrendSol N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R =
      ((ContinuousWithinAt S (Set.Ici 0) 0 ∧
        ContinuousWithinAt I (Set.Ici 0) 0 ∧
        ContinuousWithinAt R (Set.Ici 0) 0) ∧
      IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (horizonSet (extinctionTimeEReal I)) ∧
      (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
        ContinuousOn S (Set.Icc 0 T) ∧
          ContinuousOn I (Set.Icc 0 T) ∧
          ContinuousOn R (Set.Icc 0 T) ∧
          I T = 0)) := rfl

@[simp, grind =] theorem isUnscaledTrendSol_iff (N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ) (S I R : ℝ → ℝ) :
    IsUnscaledTrendSol N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R ↔
      (ContinuousWithinAt S (Set.Ici 0) 0 ∧
        ContinuousWithinAt I (Set.Ici 0) 0 ∧
        ContinuousWithinAt R (Set.Ici 0) 0) ∧
      IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (horizonSet (extinctionTimeEReal I)) ∧
      (∀ T : ℝ, 0 < T → extinctionTimeEReal I = (T : EReal) →
        ContinuousOn S (Set.Icc 0 T) ∧
          ContinuousOn I (Set.Icc 0 T) ∧
          ContinuousOn R (Set.Icc 0 T) ∧
          I T = 0) := Iff.rfl

/-- Population conservation $S(t) + I(t) + R(t) = N$ on $[0, T]$ for any solution of the unscaled
trend-cycle system with initial total population $S(0) + I(0) + R(0) = N$. -/
theorem unscaled_total_population_eq {N m₁ m₂ m₃ m₄ ℓα ℓβ p δ T : ℝ} {S I R : ℝ → ℝ}
    (hsol : IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (Set.Icc 0 T))
    (hinit : S 0 + I 0 + R 0 = N) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S t + I t + R t = N := by
  have hd : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ S u + I u + R u) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have h12 := (hsol.1 τ hτ).add (hsol.2.1 τ hτ)
    have h123 := h12.add (hsol.2.2 τ hτ)
    rw [unscaledDrift_sum_eq_zero] at h123
    exact h123
  rw [eq_at_zero_of_hasDerivWithinAt_zero_Icc hd ht, hinit]

/-- Invariance of `extinctionSet` under division by a nonzero population scale $N \ne 0$. -/
theorem extinctionSet_div_const {I : ℝ → ℝ} {N : ℝ} (hN : N ≠ 0) :
    extinctionSet (fun t ↦ I t / N) = extinctionSet I := by
  ext t
  simp [div_eq_zero_iff, hN]

/-- Invariance of `extinctionTimeEReal` under division by $N \ne 0$. -/
theorem extinctionTimeEReal_div_const {I : ℝ → ℝ} {N : ℝ} (hN : N ≠ 0) :
    extinctionTimeEReal (fun t ↦ I t / N) = extinctionTimeEReal I := by
  rw [extinctionTimeEReal_def, extinctionTimeEReal_def, extinctionSet_div_const hN]

/-- Invariance of `transitionSetOn` under division by $N \ne 0$. -/
theorem transitionSetOn_div_const {I : ℝ → ℝ} {TStar : EReal} {N : ℝ} (hN : N ≠ 0) :
    transitionSetOn (fun t ↦ I t / N) TStar = transitionSetOn I TStar := by
  ext t
  simp [deriv_div_const, div_eq_zero_iff, hN]

/-- Invariance of `transitionTimeEReal` under division by $N \ne 0$. -/
theorem transitionTimeEReal_div_const {I : ℝ → ℝ} {TStar : EReal} {N : ℝ} (hN : N ≠ 0) :
    transitionTimeEReal (fun t ↦ I t / N) TStar = transitionTimeEReal I TStar := by
  rw [transitionTimeEReal_def, transitionTimeEReal_def, transitionSetOn_div_const hN]

private lemma hasDerivWithinAt_div_const_iff {f : ℝ → ℝ} {U : Set ℝ} {t d N : ℝ} (hN : N ≠ 0) :
    HasDerivWithinAt (fun τ ↦ f τ / N) (d / N) U t ↔ HasDerivWithinAt f d U t := by
  constructor
  · intro h
    have hmul := h.mul_const N
    have hfun : (fun τ ↦ f τ / N * N) = f := by
      ext τ
      exact div_mul_cancel₀ (f τ) hN
    rw [hfun, div_mul_cancel₀ d hN] at hmul
    exact hmul
  · intro h
    exact h.div_const N

/-- Exact rescaling equivalence on any subset $U \subseteq \mathbb{R}$ for $0 < N$: $(S, I, R)$
solves the unscaled system `IsUnscaledTrendSolOn` if and only if $(S / N, I / N, R / N)$ solves
`IsRescaledTrendSolOn`. -/
theorem isUnscaledTrendSolOn_iff_isRescaledTrendSolOn
    {N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ} {U : Set ℝ} (hN : 0 < N) :
    IsUnscaledTrendSolOn N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U ↔
      IsRescaledTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ
        (fun t ↦ S t / N) (fun t ↦ I t / N) (fun t ↦ R t / N) U := by
  have hN0 : N ≠ 0 := hN.ne'
  rw [isUnscaledTrendSolOn_iff, isRescaledTrendSolOn_iff]
  rw [extinctionTimeEReal_div_const hN0, transitionTimeEReal_div_const hN0]
  have hS_eq : ∀ t,
      rescaledSDrift m₁ m₂ ℓα δ (S t / N) (I t / N) (R t / N) =
        unscaledSDrift N m₁ m₂ ℓα δ (S t) (I t) (R t) / N := by
    intro t
    rw [rescaledSDrift_apply, unscaledSDrift_apply]
    field_simp
  have hI_eq : ∀ (βVal t : ℝ),
      rescaledIDrift m₁ m₂ ℓα βVal (S t / N) (I t / N) =
        unscaledIDrift N m₁ m₂ ℓα βVal (S t) (I t) / N := by
    intro βVal t
    rw [rescaledIDrift_apply, unscaledIDrift_apply]
    field_simp
  have hR_eq : ∀ (βVal t : ℝ),
      rescaledRDrift δ βVal (I t / N) (R t / N) =
        unscaledRDrift δ βVal (I t) (R t) / N := by
    intro βVal t
    rw [rescaledRDrift_apply, unscaledRDrift_apply]
    field_simp
  refine and_congr ?_ (and_congr ?_ ?_)
  · refine forall₂_congr fun t _ ↦ ?_
    rw [hS_eq t, hasDerivWithinAt_div_const_iff hN0]
  · refine forall₂_congr fun t _ ↦ ?_
    rw [hI_eq _ t, hasDerivWithinAt_div_const_iff hN0]
  · refine forall₂_congr fun t _ ↦ ?_
    rw [hR_eq _ t, hasDerivWithinAt_div_const_iff hN0]

private lemma continuousWithinAt_div_const_iff {f : ℝ → ℝ} {U : Set ℝ} {t N : ℝ} (hN : N ≠ 0) :
    ContinuousWithinAt (fun τ ↦ f τ / N) U t ↔ ContinuousWithinAt f U t := by
  constructor
  · intro h
    have hmul := h.mul (continuousWithinAt_const (b := N))
    have hfun : ((fun τ ↦ f τ / N) * fun _ ↦ N) = f := by
      ext τ
      exact div_mul_cancel₀ (f τ) hN
    rwa [hfun] at hmul
  · intro h
    exact h.div_const N

private lemma continuousOn_div_const_iff {f : ℝ → ℝ} {U : Set ℝ} {N : ℝ} (hN : N ≠ 0) :
    ContinuousOn (fun τ ↦ f τ / N) U ↔ ContinuousOn f U :=
  forall₂_congr fun _ _ ↦ continuousWithinAt_div_const_iff hN

/-- Exact active-horizon rescaling equivalence for $0 < N$: $(S, I, R)$ solves `IsUnscaledTrendSol`
if and only if $(S / N, I / N, R / N)$ solves `IsRescaledTrendSol`. -/
theorem isUnscaledTrendSol_iff_isRescaledTrendSol
    {N m₁ m₂ m₃ m₄ ℓα ℓβ p δ : ℝ} {S I R : ℝ → ℝ} (hN : 0 < N) :
    IsUnscaledTrendSol N m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R ↔
      IsRescaledTrendSol m₁ m₂ m₃ m₄ ℓα ℓβ p δ
        (fun t ↦ S t / N) (fun t ↦ I t / N) (fun t ↦ R t / N) := by
  have hN0 : N ≠ 0 := hN.ne'
  rw [isUnscaledTrendSol_iff, isRescaledTrendSol_iff]
  rw [isUnscaledTrendSolOn_iff_isRescaledTrendSolOn hN, isRescaledTrendSolOn_iff]
  rw [extinctionTimeEReal_div_const hN0]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨hS0, hI0, hR0⟩, ⟨hS, hI, hR⟩, hterm⟩
    refine ⟨⟨hS0.div_const N, hI0.div_const N, hR0.div_const N⟩, hS, hI, hR, ?_⟩
    intro T hT heq
    obtain ⟨hcS, hcI, hcR, hIT⟩ := hterm T hT heq
    exact ⟨(continuousOn_div_const_iff hN0).mpr hcS,
      (continuousOn_div_const_iff hN0).mpr hcI,
      (continuousOn_div_const_iff hN0).mpr hcR,
      by simp [hIT]⟩
  · rintro ⟨⟨hS0, hI0, hR0⟩, hS, hI, hR, hterm⟩
    refine ⟨⟨(continuousWithinAt_div_const_iff hN0).mp hS0,
      (continuousWithinAt_div_const_iff hN0).mp hI0,
      (continuousWithinAt_div_const_iff hN0).mp hR0⟩, ⟨hS, hI, hR⟩, ?_⟩
    intro T hT heq
    obtain ⟨hcS, hcI, hcR, hIT⟩ := hterm T hT heq
    exact ⟨(continuousOn_div_const_iff hN0).mp hcS,
      (continuousOn_div_const_iff hN0).mp hcI,
      (continuousOn_div_const_iff hN0).mp hcR,
      (div_eq_zero_iff.mp hIT).resolve_right hN0⟩

/-- Solution predicate for the recurring trend-cycle ODE system with a time-dependent recurrence
rate $\delta : \mathbb{R} \to \mathbb{R}$ on $U \subseteq \mathbb{R}$. -/
def IsRecurringTrendSolOn
    (m₁ m₂ m₃ m₄ ℓα ℓβ p : ℝ) (δ : ℝ → ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) : Prop :=
  (∀ t ∈ U,
    HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα (δ t) (S t) (I t) (R t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt I
      (rescaledIDrift m₁ m₂ ℓα
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (S t) (I t)) U t) ∧
  (∀ t ∈ U,
    HasDerivWithinAt R
      (rescaledRDrift (δ t)
        (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
        (I t) (R t)) U t)

theorem isRecurringTrendSolOn_def
    (m₁ m₂ m₃ m₄ ℓα ℓβ p : ℝ) (δ : ℝ → ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsRecurringTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U =
      ((∀ t ∈ U,
        HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα (δ t) (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (rescaledRDrift (δ t)
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t)) := rfl

@[simp, grind =] theorem isRecurringTrendSolOn_iff
    (m₁ m₂ m₃ m₄ ℓα ℓβ p : ℝ) (δ : ℝ → ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsRecurringTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R U ↔
      (∀ t ∈ U,
        HasDerivWithinAt S (rescaledSDrift m₁ m₂ ℓα (δ t) (S t) (I t) (R t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt I
          (rescaledIDrift m₁ m₂ ℓα
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (S t) (I t)) U t) ∧
      (∀ t ∈ U,
        HasDerivWithinAt R
          (rescaledRDrift (δ t)
            (rejectionRate m₃ m₄ ℓβ p I (transitionTimeEReal I (extinctionTimeEReal I)) t)
            (I t) (R t)) U t) := Iff.rfl

/-- For a constant recurrence rate $\delta(t) = \delta_0$, `IsRecurringTrendSolOn` agrees with
`IsRescaledTrendSolOn`. -/
theorem isRecurringTrendSolOn_const_iff
    (m₁ m₂ m₃ m₄ ℓα ℓβ p δ₀ : ℝ) (S I R : ℝ → ℝ) (U : Set ℝ) :
    IsRecurringTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p (fun _ ↦ δ₀) S I R U ↔
      IsRescaledTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ₀ S I R U := Iff.rfl

/-- Conservation of total mass $S(t) + I(t) + R(t) = S(0) + I(0) + R(0)$ on $[0, T]$ for any
solution of the time-dependent recurring trend-cycle system. -/
theorem recurring_total_population_eq {m₁ m₂ m₃ m₄ ℓα ℓβ p T : ℝ} {δ S I R : ℝ → ℝ}
    (hsol : IsRecurringTrendSolOn m₁ m₂ m₃ m₄ ℓα ℓβ p δ S I R (Set.Icc 0 T))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    S t + I t + R t = S 0 + I 0 + R 0 := by
  have hd : ∀ τ ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun u ↦ S u + I u + R u) 0 (Set.Icc 0 T) τ := by
    intro τ hτ
    have h12 := (hsol.1 τ hτ).add (hsol.2.1 τ hτ)
    have h123 := h12.add (hsol.2.2 τ hτ)
    rw [rescaledDrift_sum_eq_zero] at h123
    exact h123
  exact eq_at_zero_of_hasDerivWithinAt_zero_Icc hd ht

/-- Concrete sinusoidal time-dependent recurrence rate
$\delta(t) = 0.4 + 0.5 \sin((\pi / 2) t - 1)$ used for recurring trend-cycle modulation. -/
def sinusoidalRecurrenceRate (t : ℝ) : ℝ :=
  0.4 + 0.5 * Real.sin (Real.pi / 2 * t - 1)

theorem sinusoidalRecurrenceRate_def :
    sinusoidalRecurrenceRate = fun t ↦ 0.4 + 0.5 * Real.sin (Real.pi / 2 * t - 1) := rfl

@[grind =] theorem sinusoidalRecurrenceRate_apply (t : ℝ) :
    sinusoidalRecurrenceRate t = 0.4 + 0.5 * Real.sin (Real.pi / 2 * t - 1) := rfl

/-- Smoothness ($C^\infty$) of `sinusoidalRecurrenceRate` on $\mathbb{R}$. -/
theorem contDiff_sinusoidalRecurrenceRate : ContDiff ℝ ⊤ sinusoidalRecurrenceRate := by
  rw [sinusoidalRecurrenceRate_def]
  exact contDiff_const.add
    (contDiff_const.mul (Real.contDiff_sin.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)))

/-- Periodicity of `sinusoidalRecurrenceRate` with period $4$. -/
theorem periodic_sinusoidalRecurrenceRate : Function.Periodic sinusoidalRecurrenceRate 4 := by
  intro t
  rw [sinusoidalRecurrenceRate_apply, sinusoidalRecurrenceRate_apply]
  have harg : Real.pi / 2 * (t + 4) - 1 = (Real.pi / 2 * t - 1) + 2 * Real.pi := by ring
  rw [harg, Real.sin_add_two_pi]

end Papers.arxiv_2304_10225

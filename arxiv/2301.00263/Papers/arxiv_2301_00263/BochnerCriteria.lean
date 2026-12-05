/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Cieutat, "On Bochner's
   Almost-periodicity criterion", arXiv:2301.00263, https://arxiv.org/abs/2301.00263v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.AlmostPeriodic.Basic
public import PaperLib.Analysis.AlmostPeriodic.BochnerCriterion

/-!
# Bochner, Haraux, and Ruess–Summers Almost-Periodicity Criteria (`arXiv:2301.00263v1`)

Formalization of the function-space compactness and relative compactness characterizations of Bohr
almost periodic functions, asymptotically almost periodic functions, and periodic or eventually
periodic functions in Sections 2–5 of Philippe Cieutat, *On Bochner's almost-periodicity
criterion* (`arXiv:2301.00263v1`).

## Main declarations

* **Section 2 (Classical criteria)**: `theorem_2_1`, `theorem_2_2`, `theorem_2_3`, `theorem_2_4`.
* **Section 3 (Improvement of Bochner's criterion)**: `theorem_3_1`, `theorem_3_1_iff_nonneg`,
  `theorem_3_1_iff_restrictNonneg`, `lemma_3_2_relCompact`, `lemma_3_2_compact`.
* **Section 4 (Improvement of Haraux's criterion)**: `corollary_4_1`, `corollary_4_3`.
* **Section 5 (Periodic and eventually periodic Bochner criteria)**: `corollary_5_1`,
  `IsEventuallyPeriodicOn`, `isEventuallyPeriodicOn_def`, `isEventuallyPeriodicOn_iff`,
  `corollary_5_2`, `remark_5_3_unique_extension`, `remark_5_3_unique_extension_formula`,
  `remark_5_3_asymptoticallyAlmostPeriodic`.

## Source correspondence

* Source: `main.tex` (`arXiv:2301.00263v1`):
  - Section 2: Theorem 2.1 (`theorem_2_1`), Theorem 2.2
    (`theorem_2_2`), Theorem 2.3  (`theorem_2_3`), Theorem 2.4
    (`theorem_2_4`).
  - Section 3: Theorem 3.1  (`theorem_3_1`, `theorem_3_1_iff_nonneg`,
    `theorem_3_1_iff_restrictNonneg`), Lemma 3.2  (`lemma_3_2_relCompact`,
    `lemma_3_2_compact`).
  - Section 4: Corollary 4.1  (`corollary_4_1`), Corollary 4.3
     (`corollary_4_3`).
  - Section 5: Corollary 5.1  (`corollary_5_1`), eventual
    periodicity (`IsEventuallyPeriodicOn`), Corollary 5.2  (`corollary_5_2`),
    Remark 5.3  (`remark_5_3_unique_extension`,
    `remark_5_3_unique_extension_formula`, `remark_5_3_asymptoticallyAlmostPeriodic`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_00263

open Filter Metric Set Topology

open scoped BoundedContinuousFunction NNReal

/-! ### Section 2: Classical Bochner, Haraux, and Ruess–Summers Criteria -/

section ClassicalCriteria

/-- **Bochner's criterion**: a bounded continuous function `u : ℝ →ᵇ X` taking values in a complete
metric space `X` is Bohr almost periodic if and only if `{shift τ u | τ ∈ ℝ}` is relatively
compact in `ℝ →ᵇ X`. -/
theorem theorem_2_1 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u)) :=
  bochner_almostPeriodic_iff u

/-- **Haraux's criterion**: if `D ⊆ ℝ` is relatively dense in `ℝ`, then `u : ℝ →ᵇ X` is Bohr
almost periodic if and only if `{shift τ u | τ ∈ D}` is relatively compact in `ℝ →ᵇ X`. -/
theorem theorem_2_2 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X)
    {D : Set ℝ} (hD : IsRelativelyDense D) :
    IsAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' D)) :=
  haraux_almostPeriodic_iff u hD

/-- **Haraux's periodic compactness criterion**: `u : ℝ →ᵇ X` admits a positive period `ω > 0` if
and only if `{shift τ u | τ ∈ ℝ}` is compact in `ℝ →ᵇ X`. -/
theorem theorem_2_3 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    (∃ ω > 0, Function.Periodic u ω) ↔
      IsCompact (Set.range fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) :=
  haraux_periodic_iff u

/-- **Ruess–Summers' criterion**: `u : ℝ≥0 →ᵇ X` is asymptotically almost periodic if and only if
`{shiftNonneg τ u | τ ≥ 0}` is relatively compact in `ℝ≥0 →ᵇ X`. -/
theorem theorem_2_4 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ≥0 →ᵇ X) :
    IsAsymptoticallyAlmostPeriodic u ↔
      IsCompact (closure (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u)) :=
  ruessSummers_asymptoticallyAlmostPeriodic_iff u

end ClassicalCriteria

/-! ### Section 3: Improvement of Bochner's Criterion -/

section BochnerImprovement

/-- **Main theorem (half-line and restriction Bochner criteria)**: for a bounded continuous
function `u : ℝ →ᵇ X` taking values in a complete metric space `X`, the following are equivalent:
(i) `u` is Bohr almost periodic;
(ii) `{shift τ u | τ ≥ 0}` is relatively compact in `ℝ →ᵇ X`;
(iii) `{restrictNonneg (shift τ u) | τ ∈ ℝ}` is relatively compact in `ℝ≥0 →ᵇ X`. -/
theorem theorem_3_1 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    List.TFAE [
      IsAlmostPeriodic u,
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0)),
      IsCompact (closure
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg))
    ] :=
  bochner_almostPeriodic_tfae u

/-- Equivalence `(i) ↔ (ii)` of `theorem_3_1`: Bohr almost periodicity is equivalent to relative
compactness of the forward translation orbit `{shift τ u | τ ≥ 0}` in `ℝ →ᵇ X`. -/
theorem theorem_3_1_iff_nonneg {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0)) :=
  bochner_almostPeriodic_iff_nonneg u

/-- Equivalence `(i) ↔ (iii)` of `theorem_3_1`: Bohr almost periodicity is equivalent to relative
compactness of `{restrictNonneg (shift τ u) | τ ∈ ℝ}` in `ℝ≥0 →ᵇ X`. -/
theorem theorem_3_1_iff_restrictNonneg {X : Type*} [MetricSpace X] [CompleteSpace X]
    (u : ℝ →ᵇ X) :
    IsAlmostPeriodic u ↔
      IsCompact (closure
        (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)) :=
  bochner_almostPeriodic_iff_restrictNonneg u

/-- **Lipschitz domination relative compactness lemma (part (i))**: if `G₁` is complete,
`dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂)` for some `M : ℝ` (in particular for `M > 0`), and
`v(E)` is relatively compact in `G₂`, then `u(E)` is relatively compact in `G₁`. -/
theorem lemma_3_2_relCompact {E G₁ G₂ : Type*}
    [MetricSpace G₁] [CompleteSpace G₁] [MetricSpace G₂]
    {u : E → G₁} {v : E → G₂} {M : ℝ}
    (hdist : ∀ x₁ x₂ : E, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (closure (Set.range v))) :
    IsCompact (closure (Set.range u)) :=
  isCompact_closure_range_of_dist_le M hdist hv

/-- **Lipschitz domination compactness lemma (part (ii))**: if
`dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂)` for some `M : ℝ` (in particular for `M > 0`) and
`v(E)` is compact in `G₂`, then `u(E)` is compact in `G₁`. -/
theorem lemma_3_2_compact {E G₁ G₂ : Type*}
    [MetricSpace G₁] [MetricSpace G₂]
    {u : E → G₁} {v : E → G₂} {M : ℝ}
    (hdist : ∀ x₁ x₂ : E, dist (u x₁) (u x₂) ≤ M * dist (v x₁) (v x₂))
    (hv : IsCompact (Set.range v)) :
    IsCompact (Set.range u) :=
  isCompact_range_of_dist_le M hdist hv

end BochnerImprovement

/-! ### Section 4: Improvement of Haraux's Criterion -/

section HarauxImprovement

/-- **Extension of Haraux's criterion**: for `u : ℝ →ᵇ X` taking values in a complete metric space
`X`, `D₁ ⊆ ℝ≥0` relatively dense in `ℝ≥0`, and `D₂ ⊆ ℝ` relatively dense in `ℝ`, the following
are equivalent:
(i) `u` is Bohr almost periodic;
(ii) `{shift τ u | τ ∈ D₁}` is relatively compact in `ℝ →ᵇ X`;
(iii) `{restrictNonneg (shift τ u) | τ ∈ D₂}` is relatively compact in `ℝ≥0 →ᵇ X`. -/
theorem corollary_4_1 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X)
    {D₁ : Set ℝ≥0} (hD₁ : IsRelativelyDenseNonneg D₁)
    {D₂ : Set ℝ} (hD₂ : IsRelativelyDense D₂) :
    List.TFAE [
      IsAlmostPeriodic u,
      IsCompact (closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shift (τ : ℝ) u) '' D₁)),
      IsCompact (closure
        ((fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg) '' D₂))
    ] :=
  haraux_almostPeriodic_tfae u hD₁ hD₂

/-- **Extension of the Ruess–Summers criterion to relatively dense subsets**: if `D ⊆ ℝ≥0` is
relatively dense in `ℝ≥0`, then `u : ℝ≥0 →ᵇ X` is asymptotically almost periodic if and only if
`{shiftNonneg τ u | τ ∈ D}` is relatively compact in `ℝ≥0 →ᵇ X`. -/
theorem corollary_4_3 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ≥0 →ᵇ X)
    {D : Set ℝ≥0} (hD : IsRelativelyDenseNonneg D) :
    IsAsymptoticallyAlmostPeriodic u ↔
      IsCompact (closure ((fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) '' D)) :=
  haraux_asymptoticallyAlmostPeriodic_iff u hD

end HarauxImprovement

/-! ### Section 5: Bochner's Criterion in the Periodic Case -/

section PeriodicBochner

/-- **Half-line and restriction compactness criteria for periodicity**: for `u : ℝ →ᵇ X` taking
values in a complete metric space `X`, the following are equivalent:
(i) `u` is `ω`-periodic for some `ω > 0`;
(ii) `{shift τ u | τ ≥ 0}` is compact in `ℝ →ᵇ X`;
(iii) `{restrictNonneg (shift τ u) | τ ∈ ℝ}` is compact in `ℝ≥0 →ᵇ X`. -/
theorem corollary_5_1 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ →ᵇ X) :
    List.TFAE [
      ∃ ω > 0, Function.Periodic u ω,
      IsCompact ((fun τ : ℝ ↦ BoundedContinuousFunction.shift τ u) '' Set.Ici 0),
      IsCompact (Set.range fun τ : ℝ ↦ (BoundedContinuousFunction.shift τ u).restrictNonneg)
    ] :=
  bochner_periodic_tfae u

/-- A function `u : ℝ≥0 → X` is **`ω`-periodic on `[t₀, ∞)`** if `u (t + ω) = u t` for all
`t ≥ t₀`. -/
def IsEventuallyPeriodicOn {X : Type*} (u : ℝ≥0 → X) (ω t₀ : ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t

/-- Definitional unfolding of `IsEventuallyPeriodicOn`. -/
theorem isEventuallyPeriodicOn_def {X : Type*} (u : ℝ≥0 → X) (ω t₀ : ℝ≥0) :
    IsEventuallyPeriodicOn u ω t₀ = (∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t) := by
  rfl

/-- Characterization of `IsEventuallyPeriodicOn`. -/
@[simp, grind =]
theorem isEventuallyPeriodicOn_iff {X : Type*} {u : ℝ≥0 → X} {ω t₀ : ℝ≥0} :
    IsEventuallyPeriodicOn u ω t₀ ↔ ∀ t : ℝ≥0, t₀ ≤ t → u (t + ω) = u t := by
  rfl

/-- **Compactness characterization of eventual periodicity**: `u : ℝ≥0 →ᵇ X` is `ω`-periodic on
`[t₀, ∞)` for some `ω > 0` and `t₀ ≥ 0` if and only if `{shiftNonneg τ u | τ ≥ 0}` is compact in
`ℝ≥0 →ᵇ X`. -/
theorem corollary_5_2 {X : Type*} [MetricSpace X] [CompleteSpace X] (u : ℝ≥0 →ᵇ X) :
    (∃ ω > 0, ∃ t₀ : ℝ≥0, IsEventuallyPeriodicOn u ω t₀) ↔
      IsCompact (Set.range fun τ : ℝ≥0 ↦ BoundedContinuousFunction.shiftNonneg τ u) := by
  simpa only [isEventuallyPeriodicOn_iff] using bochner_eventuallyPeriodic_iff u

/-- **Unique periodic extension of an eventually periodic function (part (i))**: if
`u : ℝ≥0 → X` is continuous and `ω`-periodic on `[t₀, ∞)` (`ω > 0`), then there exists a unique
continuous `(ω : ℝ)`-periodic function `v : ℝ → X` satisfying `v (t : ℝ) = u t` for all `t ≥ t₀`,
given explicitly by `periodicExtension u t₀ ω hω`. -/
theorem remark_5_3_unique_extension {X : Type*} [TopologicalSpace X]
    {u : ℝ≥0 → X} {ω t₀ : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hper : IsEventuallyPeriodicOn u ω t₀) :
    ∃! v : ℝ → X, Continuous v ∧ Function.Periodic v (ω : ℝ) ∧
      ∀ t : ℝ≥0, t₀ ≤ t → v (t : ℝ) = u t := by
  refine ⟨periodicExtension u t₀ ω hω,
    ⟨periodicExtension_continuous hω hu (hper t₀ le_rfl),
      periodicExtension_periodic u t₀ hω,
      fun t ht ↦ periodicExtension_eq_of_le hω hper ht⟩, ?_⟩
  rintro v ⟨_, hv_per, hv_eq⟩
  exact periodicExtension_unique hω hv_per hv_eq

/-- **Explicit formula for the unique periodic extension (Remark 5.3(i))**: any `(ω : ℝ)`-periodic
function `v : ℝ → X` agreeing with `u : ℝ≥0 → X` on `[t₀, ∞)` satisfies
`v t = u (t - ⌊(t - t₀) / ω⌋ * ω)` for all `t : ℝ`. -/
theorem remark_5_3_unique_extension_formula {X : Type*}
    {u : ℝ≥0 → X} {ω t₀ : ℝ≥0} (hω : 0 < ω) {v : ℝ → X}
    (hv_per : Function.Periodic v (ω : ℝ)) (hv_eq : ∀ t : ℝ≥0, t₀ ≤ t → v (t : ℝ) = u t)
    (t : ℝ) :
    v t = u (NNReal.mk (t - (⌊(t - (t₀ : ℝ)) / (ω : ℝ)⌋ : ℝ) * (ω : ℝ))
      (periodicExtension_arg_nonneg t₀ hω t)) := by
  rw [periodicExtension_unique hω hv_per hv_eq, periodicExtension_apply]

/-- **Asymptotic almost periodicity of an eventually periodic function (part (ii))**: if
`u : ℝ≥0 → X` is continuous and `ω`-periodic on `[t₀, ∞)` (`ω > 0`), then `u` is asymptotically
almost periodic with periodic limit `v := periodicExtension u t₀ ω hω` satisfying
`dist (u t) (v (t : ℝ)) = 0` for all `t ≥ t₀`. -/
theorem remark_5_3_asymptoticallyAlmostPeriodic {X : Type*} [PseudoMetricSpace X]
    {u : ℝ≥0 → X} {ω t₀ : ℝ≥0} (hω : 0 < ω) (hu : Continuous u)
    (hper : IsEventuallyPeriodicOn u ω t₀) :
    IsAsymptoticallyAlmostPeriodic u ∧
      ∃ v : ℝ → X, Function.Periodic v (ω : ℝ) ∧ IsAlmostPeriodic v ∧
        ∀ t : ℝ≥0, t₀ ≤ t → dist (u t) (v (t : ℝ)) = 0 :=
  ⟨isAsymptoticallyAlmostPeriodic_of_eventually_periodic hω hu hper,
    periodicExtension u t₀ ω hω,
    periodicExtension_periodic u t₀ hω,
    periodicExtension_isAlmostPeriodic hω hu (hper t₀ le_rfl),
    fun t ht ↦ by rw [periodicExtension_eq_of_le hω hper ht, dist_self]⟩

end PeriodicBochner

end Papers.arxiv_2301_00263

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Ivkovic, Serap Oztop, Seyyed
   Mohammad Tabatabaie, "Dynamical properties and some classes of non-porous subsets",
   arXiv:2301.02908, https://arxiv.org/abs/2301.02908, DOI: https://doi.org/10.11650/tjm/231204.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.LinearDynamics.Defs
public import PaperLib.Topology.MetricSpace.Porosity
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Topology.MetricSpace.Cauchy

/-!
# Metric $\lambda$-Porosity, $\sigma$-Porosity, and the Zajíček–Bayart Criterion

This module formalizes the foundational metric porosity definitions and the Zajíček–Bayart
criterion for non-$\sigma$-$\lambda$-porosity from Section 2 of Ivković, Öztop, and Tabatabaie,
*Dynamical Properties and Some Classes of Non-porous Subsets of Lebesgue Spaces*
(`arXiv:2301.02908v1`).

## Main declarations

* `Papers.arxiv_2301_02908.IsLambdaPorousAt`: Definition 2.1 (pointwise $\lambda$-porosity of a
  subset $E \subseteq X$ at $x$).
* `Papers.arxiv_2301_02908.IsLambdaPorous`: Definition 2.1 ($\lambda$-porosity of $E$ at every
  point $x \in E$).
* `Papers.arxiv_2301_02908.IsSigmaLambdaPorous`: Definition 2.1 ($\sigma$-$\lambda$-porosity as
  a countable union of $\lambda$-porous subsets of $X$).
* `Papers.arxiv_2301_02908.IsSigmaPorous`: standard $\sigma$-porosity of $E \subseteq X$ (a
  countable union $E = \bigcup_{n \in \mathbb{N}} F_n$ where each $F_n$ is $\lambda_n$-porous for
  some $\lambda_n \in (0, 1)$).
* `Papers.arxiv_2301_02908.not_isSigmaLambdaPorous_of_family`: Lemma 2.2, the
  Zajíček–Bayart criterion showing that every member of a non-empty family $\mathcal{F}$ of
  non-empty closed subsets of a complete metric space $X$ with the local non-porosity refinement
  property is not $\sigma$-$\lambda$-porous.
* `Papers.arxiv_2301_02908.not_isSigmaPorous_of_family_le_half`: consequence of Lemma 2.2 used
  throughout Section 2: if the local non-porosity refinement property holds for every
  $\lambda \in (0, 1/2]$, then every $F \in \mathcal{F}$ is not $\sigma$-$\lambda$-porous for any
  $\lambda > 0$ and is not $\sigma$-porous.

## Source correspondence

* `main.tex`:
  * Definition 2.1 (lines 84–88): `IsLambdaPorousAt`, `IsLambdaPorous`, `IsSigmaLambdaPorous`,
    `IsSigmaPorous`.
  * Lemma 2.2 (lines 92–96): `not_isSigmaLambdaPorous_of_family`,
    `not_isSigmaPorous_of_family_le_half`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02908

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Definition 2.1: $\lambda$-porosity and $\sigma$-$\lambda$-porosity -/

section Definitions

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset `E` of a metric space `X` is *`λ`-porous at `x`* if for every `δ > 0` there exists
`y ∈ Metric.ball x δ \ {x}` such that `Metric.ball y (λ * dist x y) ∩ E = ∅`. -/
@[expose] def IsLambdaPorousAt (lam : ℝ) (E : Set X) (x : X) : Prop :=
  ∀ δ > 0, ∃ y ∈ ball x δ \ ({x} : Set X), ball y (lam * dist x y) ∩ E = ∅

/-- Defining formula for `IsLambdaPorousAt`. -/
theorem isLambdaPorousAt_def (lam : ℝ) (E : Set X) (x : X) :
    IsLambdaPorousAt lam E x =
      (∀ δ > 0, ∃ y ∈ ball x δ \ ({x} : Set X), ball y (lam * dist x y) ∩ E = ∅) :=
  rfl

/-- Unpacking equivalence for `IsLambdaPorousAt`. -/
@[simp, grind =]
theorem isLambdaPorousAt_iff {lam : ℝ} {E : Set X} {x : X} :
    IsLambdaPorousAt lam E x ↔
      ∀ δ > 0, ∃ y ∈ ball x δ \ ({x} : Set X), ball y (lam * dist x y) ∩ E = ∅ :=
  Iff.rfl

/-- Negation characterization of `IsLambdaPorousAt`: `E` is not `λ`-porous at `x` if and only if
there exists `δ > 0` such that for every `y ∈ ball x δ \ {x}`, the ball `ball y (λ * dist x y)`
meets `E`. -/
theorem not_isLambdaPorousAt_iff {lam : ℝ} {E : Set X} {x : X} :
    ¬ IsLambdaPorousAt lam E x ↔
      ∃ δ > 0, ∀ y ∈ ball x δ \ ({x} : Set X), (ball y (lam * dist x y) ∩ E).Nonempty := by
  rw [isLambdaPorousAt_iff]
  push Not
  rfl

/-- Sufficient condition for non-`λ`-porosity at `x` without excluding `y = x`: if there exists
`δ > 0` such that `ball y (λ * dist x y) ∩ E` is nonempty for all `y ∈ ball x δ \ {x}`, then `E`
is not `λ`-porous at `x`. -/
theorem not_isLambdaPorousAt_of_exists_pos {lam : ℝ} {E : Set X} {x : X}
    (h : ∃ δ > 0, ∀ y ∈ ball x δ, y ≠ x → (ball y (lam * dist x y) ∩ E).Nonempty) :
    ¬ IsLambdaPorousAt lam E x := by
  rw [not_isLambdaPorousAt_iff]
  rcases h with ⟨δ, hδ, h⟩
  exact ⟨δ, hδ, fun y hy ↦ h y hy.1 hy.2⟩

/-- Pointwise `λ`-porosity is anti-monotone with respect to set inclusion. -/
theorem IsLambdaPorousAt.subset {lam : ℝ} {E F : Set X} {x : X}
    (hF : IsLambdaPorousAt lam F x) (hEF : E ⊆ F) :
    IsLambdaPorousAt lam E x := by
  intro δ hδ
  rcases hF δ hδ with ⟨y, hy, hdisj⟩
  exact ⟨y, hy, eq_empty_of_subset (inter_subset_inter_right _ hEF) hdisj⟩

/-- Pointwise `λ`-porosity is anti-monotone in the parameter `λ`: if `λ₁ ≤ λ₂`, then
`λ₂`-porosity at `x` implies `λ₁`-porosity at `x`. -/
theorem IsLambdaPorousAt.mono_left {lam₁ lam₂ : ℝ} {E : Set X} {x : X}
    (h : IsLambdaPorousAt lam₂ E x) (hlam : lam₁ ≤ lam₂) :
    IsLambdaPorousAt lam₁ E x := by
  intro δ hδ
  rcases h δ hδ with ⟨y, hy, hdisj⟩
  refine ⟨y, hy, eq_empty_of_subset (inter_subset_inter_left _ (ball_subset_ball ?_)) hdisj⟩
  exact mul_le_mul_of_nonneg_right hlam dist_nonneg

/-- A subset `E` of a metric space `X` is *`λ`-porous* if it is `λ`-porous at every point of `E`. -/
@[expose] def IsLambdaPorous (lam : ℝ) (E : Set X) : Prop :=
  ∀ x ∈ E, IsLambdaPorousAt lam E x

/-- Defining formula for `IsLambdaPorous`. -/
theorem isLambdaPorous_def (lam : ℝ) (E : Set X) :
    IsLambdaPorous lam E = (∀ x ∈ E, IsLambdaPorousAt lam E x) :=
  rfl

/-- Unpacking equivalence for `IsLambdaPorous`. -/
@[simp, grind =]
theorem isLambdaPorous_iff {lam : ℝ} {E : Set X} :
    IsLambdaPorous lam E ↔ ∀ x ∈ E, IsLambdaPorousAt lam E x :=
  Iff.rfl

/-- The empty set is `λ`-porous for every `λ : ℝ`. -/
theorem IsLambdaPorous.empty (lam : ℝ) : IsLambdaPorous lam (∅ : Set X) := by
  intro x hx
  exact False.elim hx

/-- Any subset of a `λ`-porous set is `λ`-porous. -/
theorem IsLambdaPorous.subset {lam : ℝ} {E F : Set X}
    (hF : IsLambdaPorous lam F) (hEF : E ⊆ F) :
    IsLambdaPorous lam E :=
  fun x hx ↦ (hF x (hEF hx)).subset hEF

/-- If `λ₁ ≤ λ₂`, any `λ₂`-porous set is `λ₁`-porous. -/
theorem IsLambdaPorous.mono_left {lam₁ lam₂ : ℝ} {E : Set X}
    (h : IsLambdaPorous lam₂ E) (hlam : lam₁ ≤ lam₂) :
    IsLambdaPorous lam₁ E :=
  fun x hx ↦ (h x hx).mono_left hlam

/-- A subset `E` of a metric space `X` is *`σ`-`λ`-porous* if it is a countable union of
`λ`-porous subsets of `X`. -/
@[expose] def IsSigmaLambdaPorous (lam : ℝ) (E : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n : ℕ, IsLambdaPorous lam (F n)) ∧ E = ⋃ n : ℕ, F n

/-- Defining formula for `IsSigmaLambdaPorous`. -/
theorem isSigmaLambdaPorous_def (lam : ℝ) (E : Set X) :
    IsSigmaLambdaPorous lam E =
      (∃ F : ℕ → Set X, (∀ n : ℕ, IsLambdaPorous lam (F n)) ∧ E = ⋃ n : ℕ, F n) :=
  rfl

/-- Unpacking equivalence for `IsSigmaLambdaPorous`. -/
@[simp, grind =]
theorem isSigmaLambdaPorous_iff {lam : ℝ} {E : Set X} :
    IsSigmaLambdaPorous lam E ↔
      ∃ F : ℕ → Set X, (∀ n : ℕ, IsLambdaPorous lam (F n)) ∧ E = ⋃ n : ℕ, F n :=
  Iff.rfl

/-- Characterization of `IsSigmaLambdaPorous` by countable covering: `E` is `σ`-`λ`-porous if and
only if `E` is contained in a countable union of `λ`-porous subsets of `X`. -/
theorem isSigmaLambdaPorous_iff_subset_iUnion {lam : ℝ} {E : Set X} :
    IsSigmaLambdaPorous lam E ↔
      ∃ F : ℕ → Set X, (∀ n : ℕ, IsLambdaPorous lam (F n)) ∧ E ⊆ ⋃ n : ℕ, F n := by
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact ⟨F, hF, Subset.rfl⟩
  · rintro ⟨F, hF, hsub⟩
    refine ⟨fun n ↦ E ∩ F n, fun n ↦ (hF n).subset inter_subset_right, ?_⟩
    rw [← inter_iUnion, inter_eq_left.mpr hsub]

/-- The empty set is `σ`-`λ`-porous for every `λ : ℝ`. -/
theorem IsSigmaLambdaPorous.empty (lam : ℝ) : IsSigmaLambdaPorous lam (∅ : Set X) :=
  ⟨fun _ ↦ ∅, fun _ ↦ IsLambdaPorous.empty lam, by simp⟩

/-- Any `λ`-porous set is `σ`-`λ`-porous. -/
theorem IsLambdaPorous.isSigmaLambdaPorous {lam : ℝ} {E : Set X} (h : IsLambdaPorous lam E) :
    IsSigmaLambdaPorous lam E :=
  ⟨fun _ ↦ E, fun _ ↦ h, (iUnion_const E).symm⟩

/-- Any subset of a `σ`-`λ`-porous set is `σ`-`λ`-porous. -/
theorem IsSigmaLambdaPorous.subset {lam : ℝ} {E F : Set X}
    (hF : IsSigmaLambdaPorous lam F) (hEF : E ⊆ F) :
    IsSigmaLambdaPorous lam E := by
  rw [isSigmaLambdaPorous_iff_subset_iUnion] at hF ⊢
  rcases hF with ⟨G, hG, hFG⟩
  exact ⟨G, hG, hEF.trans hFG⟩

/-- Contrapositive subset property for non-`σ`-`λ`-porosity: if `E ⊆ F` and `E` is not
`σ`-`λ`-porous, then `F` is not `σ`-`λ`-porous. -/
theorem not_isSigmaLambdaPorous_of_subset {lam : ℝ} {E F : Set X}
    (hEF : E ⊆ F) (hE : ¬ IsSigmaLambdaPorous lam E) :
    ¬ IsSigmaLambdaPorous lam F :=
  fun hF ↦ hE (hF.subset hEF)

/-- If `λ₁ ≤ λ₂`, any `σ`-`λ₂`-porous set is `σ`-`λ₁`-porous. -/
theorem IsSigmaLambdaPorous.mono_left {lam₁ lam₂ : ℝ} {E : Set X}
    (h : IsSigmaLambdaPorous lam₂ E) (hlam : lam₁ ≤ lam₂) :
    IsSigmaLambdaPorous lam₁ E := by
  rcases h with ⟨F, hF, hE⟩
  exact ⟨F, fun n ↦ (hF n).mono_left hlam, hE⟩

/-- A subset `E` of a metric space `X` is *`σ`-porous* if it is a countable union
`E = ⋃ n : ℕ, F n` of subsets `F n ⊆ X` such that each `F n` is `λ_n`-porous for some parameter
`λ_n ∈ (0, 1)`. -/
@[expose] def IsSigmaPorous (E : Set X) : Prop :=
  ∃ F : ℕ → Set X, (∀ n : ℕ, ∃ lam ∈ Ioo (0 : ℝ) 1, IsLambdaPorous lam (F n)) ∧ E = ⋃ n, F n

/-- Defining formula for `IsSigmaPorous`. -/
theorem isSigmaPorous_def (E : Set X) :
    IsSigmaPorous E =
      (∃ F : ℕ → Set X,
        (∀ n : ℕ, ∃ lam ∈ Ioo (0 : ℝ) 1, IsLambdaPorous lam (F n)) ∧ E = ⋃ n, F n) :=
  rfl

/-- Unpacking equivalence for `IsSigmaPorous`. -/
@[simp, grind =]
theorem isSigmaPorous_iff {E : Set X} :
    IsSigmaPorous E ↔
      ∃ F : ℕ → Set X,
        (∀ n : ℕ, ∃ lam ∈ Ioo (0 : ℝ) 1, IsLambdaPorous lam (F n)) ∧ E = ⋃ n, F n :=
  Iff.rfl

/-- Every `σ`-`λ`-porous set (with `λ ∈ (0, 1)`) is `σ`-porous. -/
theorem IsSigmaLambdaPorous.isSigmaPorous {lam : ℝ} (hlam : lam ∈ Ioo (0 : ℝ) 1) {E : Set X}
    (h : IsSigmaLambdaPorous lam E) :
    IsSigmaPorous E := by
  rcases h with ⟨F, hF, hE⟩
  exact ⟨F, fun n ↦ ⟨lam, hlam, hF n⟩, hE⟩

/-- Any subset of a `σ`-porous set is `σ`-porous. -/
theorem IsSigmaPorous.subset {E F : Set X} (hF : IsSigmaPorous F) (hEF : E ⊆ F) :
    IsSigmaPorous E := by
  rcases hF with ⟨A, hA, hFeq⟩
  refine ⟨fun n ↦ E ∩ A n, fun n ↦ ?_, ?_⟩
  · rcases hA n with ⟨lam, hlam, hAn⟩
    exact ⟨lam, hlam, hAn.subset inter_subset_right⟩
  · rw [← inter_iUnion, ← hFeq, inter_eq_left.mpr hEF]

/-- Contrapositive subset property for non-`σ`-porosity: if `E ⊆ F` and `E` is not `σ`-porous,
then `F` is not `σ`-porous. -/
theorem not_isSigmaPorous_of_subset {E F : Set X}
    (hEF : E ⊆ F) (hE : ¬ IsSigmaPorous E) :
    ¬ IsSigmaPorous F :=
  fun hF ↦ hE (hF.subset hEF)

/-- To show that `E` is not `σ`-`λ`-porous for any `λ > 0`, it suffices to show that `E` is not
`σ`-`λ`-porous for every `λ ∈ (0, 1/2]`. -/
theorem not_isSigmaLambdaPorous_of_forall_le_half {E : Set X}
    (h : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 → ¬ IsSigmaLambdaPorous lam E)
    {lam : ℝ} (hlam0 : 0 < lam) :
    ¬ IsSigmaLambdaPorous lam E := by
  intro hpor
  have hmin_pos : 0 < min lam (1 / 2) := lt_min hlam0 (by norm_num)
  have hmin_le : min lam (1 / 2) ≤ 1 / 2 := min_le_right _ _
  exact h (min lam (1 / 2)) hmin_pos hmin_le (hpor.mono_left (min_le_left _ _))

/-- In a subsingleton metric space, no set is `λ`-porous at any point, because punctured open balls
`ball x δ \ {x}` are empty. -/
theorem not_isLambdaPorousAt_of_subsingleton [Subsingleton X] (lam : ℝ) (E : Set X) (x : X) :
    ¬ IsLambdaPorousAt lam E x := by
  intro h
  rcases h 1 zero_lt_one with ⟨y, hy, _⟩
  exact hy.2 (Subsingleton.elim y x)

/-- In a subsingleton metric space, every nonempty subset is not `σ`-`λ`-porous. -/
theorem not_isSigmaLambdaPorous_of_subsingleton [Subsingleton X] (lam : ℝ) {E : Set X}
    (hE : E.Nonempty) :
    ¬ IsSigmaLambdaPorous lam E := by
  rintro ⟨F, hF, hEq⟩
  rcases hE with ⟨x, hx⟩
  rw [hEq, mem_iUnion] at hx
  rcases hx with ⟨n, hxn⟩
  exact not_isLambdaPorousAt_of_subsingleton lam (F n) x (hF n x hxn)

/-- In a subsingleton metric space, every nonempty subset is not `σ`-porous. -/
theorem not_isSigmaPorous_of_subsingleton [Subsingleton X] {E : Set X} (hE : E.Nonempty) :
    ¬ IsSigmaPorous E := by
  rintro ⟨F, hF, hEq⟩
  rcases hE with ⟨x, hx⟩
  rw [hEq, mem_iUnion] at hx
  rcases hx with ⟨n, hxn⟩
  rcases hF n with ⟨lam, _, hFn⟩
  exact not_isLambdaPorousAt_of_subsingleton lam (F n) x (hFn x hxn)

end Definitions

/-! ### Bridge to `Metric.porosityRadius` and `Metric.porosityAt` -/

section HorizonBridge

variable {X : Type*} [MetricSpace X]

/-- If `E` is `λ`-porous at `x` with `0 < λ < 1`, then for every scale `ε > 0` there is an open
ball `ball y r ⊆ ball x ε \ E` of positive radius `r = λ * dist x y` with `y ∈ ball x (ε / 2)`,
yielding a positive `Metric.porosityRadius`. -/
theorem exists_ball_subset_sdiff_of_isLambdaPorousAt {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {E : Set X} {x : X} (h : IsLambdaPorousAt lam E x) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : X, 0 < lam * dist x y ∧ ball y (lam * dist x y) ⊆ ball x ε \ E := by
  have hδ : 0 < ε / (1 + lam) := div_pos hε (by linarith)
  rcases h (ε / (1 + lam)) hδ with ⟨y, ⟨hy_ball, hy_ne⟩, hdisj⟩
  have hxy_pos : 0 < dist x y := dist_pos.mpr (Ne.symm hy_ne)
  refine ⟨y, mul_pos hlam0 hxy_pos, fun z hz ↦ ⟨?_, fun hzE ↦ ?_⟩⟩
  · rw [mem_ball] at hy_ball hz ⊢
    rw [dist_comm] at hy_ball
    have h1 : dist z x ≤ dist z y + dist x y := by
      simpa [dist_comm] using dist_triangle z y x
    have h2 : dist z y + dist x y < (1 + lam) * dist x y := by linarith
    have h3 : (1 + lam) * dist x y < ε := by
      have hpos : 0 < 1 + lam := by linarith
      exact (lt_div_iff₀' hpos).mp hy_ball
    linarith
  · exact Set.eq_empty_iff_forall_notMem.mp hdisj z ⟨hz, hzE⟩

/-- Bridge to `Metric.porosityRadius`: if `E` is `λ`-porous at `x` with `0 < λ < 1`, then for every
scale `ε > 0` there exists `y : X` with `0 < λ * dist x y` and
`ENNReal.ofReal (λ * dist x y) ≤ Metric.porosityRadius E x (ENNReal.ofReal ε)`, so that
`0 < Metric.porosityRadius E x (ENNReal.ofReal ε)`. -/
theorem porosityRadius_pos_of_isLambdaPorousAt {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {E : Set X} {x : X} (h : IsLambdaPorousAt lam E x) {ε : ℝ} (hε : 0 < ε) :
    (∃ y : X, 0 < lam * dist x y ∧
      ENNReal.ofReal (lam * dist x y) ≤ Metric.porosityRadius E x (ENNReal.ofReal ε)) ∧
      0 < Metric.porosityRadius E x (ENNReal.ofReal ε) := by
  obtain ⟨y, hr_pos, hsub⟩ := exists_ball_subset_sdiff_of_isLambdaPorousAt hlam0 hlam1 h hε
  let r : ℝ≥0 := ⟨lam * dist x y, hr_pos.le⟩
  have hle : ENNReal.ofReal (lam * dist x y) ≤ Metric.porosityRadius E x (ENNReal.ofReal ε) := by
    rw [Metric.porosityRadius_ofReal_eq E x hε, ENNReal.ofReal_eq_coe_nnreal hr_pos.le]
    exact le_iSup₂_of_le r ⟨y, hsub⟩ le_rfl
  exact ⟨⟨y, hr_pos, hle⟩, (ENNReal.ofReal_pos.mpr hr_pos).trans_le hle⟩

end HorizonBridge

/-! ### Lemma 2.2: The Zajíček–Bayart Criterion -/

section ZajicekBayartLemma

variable {X : Type*} [MetricSpace X]

/-- Single inductive step for the Zajíček–Bayart Lemma 2.2. Given `F ∈ ℱ`, a ball
`ball x r` intersecting `F`, and a `λ`-porous set `E`, there exist `F' ∈ ℱ`, a center `x' : X`,
and a radius `0 < r' ≤ r / 2` such that `closedBall x' r' ⊆ ball x r`,
`(F' ∩ ball x' r').Nonempty`, `F' ∩ ball x' r' ⊆ F ∩ ball x r`, and
`(F' ∩ ball x' r') ∩ E = ∅`. -/
private lemma zajicek_bayart_step {lam : ℝ} (hlam1 : lam < 1)
    {ℱ : Set (Set X)}
    (hstep : ∀ F ∈ ℱ, ∀ x : X, ∀ r > 0, (ball x r ∩ F).Nonempty →
      ∃ J ∈ ℱ, (J ∩ ball x r).Nonempty ∧ J ∩ ball x r ⊆ F ∩ ball x r ∧
        ∀ u ∈ J ∩ ball x r, ¬ IsLambdaPorousAt lam (F ∩ ball x r) u)
    {F : Set X} (hF : F ∈ ℱ) {x : X} {r : ℝ} (hr : 0 < r) (hne : (ball x r ∩ F).Nonempty)
    {E : Set X} (hE : IsLambdaPorous lam E) :
    ∃ F' ∈ ℱ, ∃ x' : X, ∃ r' : ℝ,
      0 < r' ∧ r' ≤ r / 2 ∧
      closedBall x' r' ⊆ ball x r ∧
      (ball x' r' ∩ F').Nonempty ∧
      F' ∩ ball x' r' ⊆ F ∩ ball x r ∧
      (F' ∩ ball x' r') ∩ E = ∅ := by
  rcases hstep F hF x r hr hne with ⟨J, hJ, hJne, hJsub, hJnotpor⟩
  by_cases hJE : ((J ∩ ball x r) ∩ E).Nonempty
  · -- Case B: some point `u ∈ J ∩ ball x r` belongs to `E`.
    rcases hJE with ⟨u, ⟨huJ, hux⟩, huE⟩
    have hnot : ¬ IsLambdaPorousAt lam (F ∩ ball x r) u := hJnotpor u ⟨huJ, hux⟩
    rw [not_isLambdaPorousAt_iff] at hnot
    rcases hnot with ⟨δ₁, hδ₁, hδ₁_spec⟩
    have hgap : 0 < r - dist u x := sub_pos.mpr (mem_ball.mp hux)
    let δ : ℝ := min δ₁ (min (r / 4) ((r - dist u x) / 4))
    have hδ_pos : 0 < δ := lt_min hδ₁ (lt_min (by linarith) (by linarith))
    have hδ_le_δ₁ : δ ≤ δ₁ := min_le_left _ _
    have hδ_le_r4 : δ ≤ r / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_le_gap4 : δ ≤ (r - dist u x) / 4 := (min_le_right _ _).trans (min_le_right _ _)
    rcases hE u huE δ hδ_pos with ⟨y, ⟨hy_ball, hy_ne⟩, hy_disj⟩
    have hy_δ₁ : y ∈ ball u δ₁ \ ({u} : Set X) :=
      ⟨ball_subset_ball hδ_le_δ₁ hy_ball, hy_ne⟩
    rcases hδ₁_spec y hy_δ₁ with ⟨w, hw_y, hwF, _⟩
    have hwy_lt : dist w y < lam * dist u y := mem_ball.mp hw_y
    have hlam_dist_pos : 0 < lam * dist u y := lt_of_le_of_lt dist_nonneg hwy_lt
    have hdist_uy_nonneg : 0 ≤ dist u y := dist_nonneg
    have hlam_pos : 0 < lam := by nlinarith
    let r' : ℝ := (dist w y + lam * dist u y) / 2
    have hr'_pos : 0 < r' := by
      dsimp only [r']
      have : 0 ≤ dist w y := dist_nonneg
      linarith
    have hr'_lt : r' < lam * dist u y := by
      dsimp only [r']
      linarith
    have hw_r' : w ∈ ball y r' := by
      rw [mem_ball]
      dsimp only [r']
      linarith
    have huy_lt : dist u y < δ := by
      simpa [mem_ball, dist_comm] using hy_ball
    have hr'_le_half : r' ≤ r / 2 := by
      have h1 : lam * dist u y < 1 * δ := by nlinarith
      linarith
    have hcb_sub : closedBall y r' ⊆ ball x r := by
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball]
      have h1 : dist z x ≤ dist z y + dist y u + dist u x := dist_triangle4 z y u x
      have h2 : dist y u < δ := by simpa [dist_comm] using huy_lt
      have h3 : r' < δ := by
        have : lam * dist u y < 1 * δ := by nlinarith
        linarith
      linarith
    refine ⟨F, hF, y, r', hr'_pos, hr'_le_half, hcb_sub, ⟨w, hw_r', hwF⟩, ?_, ?_⟩
    · intro z ⟨hzF, hzy⟩
      exact ⟨hzF, hcb_sub (ball_subset_closedBall hzy)⟩
    · refine eq_empty_of_subset ?_ hy_disj
      intro z ⟨⟨_, hzy⟩, hzE⟩
      exact ⟨ball_subset_ball hr'_lt.le hzy, hzE⟩
  · -- Case A: `(J ∩ ball x r) ∩ E = ∅`.
    rw [not_nonempty_iff_eq_empty] at hJE
    rcases hJne with ⟨u, huJ, hux⟩
    have hgap : 0 < r - dist u x := sub_pos.mpr (mem_ball.mp hux)
    let r' : ℝ := min (r / 2) ((r - dist u x) / 2)
    have hr'_pos : 0 < r' := lt_min (by linarith) (by linarith)
    have hr'_le_half : r' ≤ r / 2 := min_le_left _ _
    have hr'_le_gap : r' ≤ (r - dist u x) / 2 := min_le_right _ _
    have hcb_sub : closedBall u r' ⊆ ball x r := by
      intro z hz
      rw [mem_closedBall] at hz
      rw [mem_ball]
      have h1 : dist z x ≤ dist z u + dist u x := dist_triangle z u x
      linarith
    refine ⟨J, hJ, u, r', hr'_pos, hr'_le_half, hcb_sub,
      ⟨u, mem_ball_self hr'_pos, huJ⟩, ?_, ?_⟩
    · intro z ⟨hzJ, hzu⟩
      exact hJsub ⟨hzJ, hcb_sub (ball_subset_closedBall hzu)⟩
    · refine eq_empty_of_subset ?_ hJE
      intro z ⟨⟨hzJ, hzu⟩, hzE⟩
      exact ⟨⟨hzJ, hcb_sub (ball_subset_closedBall hzu)⟩, hzE⟩

private structure ZajicekState (ℱ : Set (Set X)) where
  set : Set X
  center : X
  radius : ℝ
  mem_family : set ∈ ℱ
  radius_pos : 0 < radius
  inter_nonempty : (ball center radius ∩ set).Nonempty

variable [CompleteSpace X]

/-- Varying-parameter core of **Lemma 2.2**: if the local non-porosity refinement holds at stage
`n` for parameter `lam n < 1`, then `F₀ ∈ ℱ` cannot be written as `⋃ n, E n` with each `E n`
`(lam n)`-porous. -/
private theorem not_eq_iUnion_of_family_varying
    {lam : ℕ → ℝ} (hlam1 : ∀ n : ℕ, lam n < 1)
    {ℱ : Set (Set X)}
    (hne_set : ∀ F ∈ ℱ, F.Nonempty)
    (hclosed : ∀ F ∈ ℱ, IsClosed F)
    (hstep : ∀ n : ℕ, ∀ F ∈ ℱ, ∀ x : X, ∀ r > 0, (ball x r ∩ F).Nonempty →
      ∃ J ∈ ℱ, (J ∩ ball x r).Nonempty ∧ J ∩ ball x r ⊆ F ∩ ball x r ∧
        ∀ u ∈ J ∩ ball x r, ¬ IsLambdaPorousAt (lam n) (F ∩ ball x r) u)
    {F₀ : Set X} (hF₀ : F₀ ∈ ℱ)
    {E : ℕ → Set X} (hEpor : ∀ n : ℕ, IsLambdaPorous (lam n) (E n))
    (hF₀_eq : F₀ = ⋃ n : ℕ, E n) :
    False := by
  classical
  rcases hne_set F₀ hF₀ with ⟨x₀, hx₀⟩
  have h0_ne : (ball x₀ 1 ∩ F₀).Nonempty := ⟨x₀, mem_ball_self zero_lt_one, hx₀⟩
  let s₀ : ZajicekState ℱ := ⟨F₀, x₀, 1, hF₀, zero_lt_one, h0_ne⟩
  have hnext : ∀ (n : ℕ) (s : ZajicekState ℱ),
      ∃ s' : ZajicekState ℱ,
        s'.radius ≤ s.radius / 2 ∧
        closedBall s'.center s'.radius ⊆ ball s.center s.radius ∧
        s'.set ∩ ball s'.center s'.radius ⊆ s.set ∩ ball s.center s.radius ∧
        (s'.set ∩ ball s'.center s'.radius) ∩ E n = ∅ := by
    intro n s
    rcases zajicek_bayart_step (hlam1 n) (hstep n) s.mem_family s.radius_pos s.inter_nonempty
        (hEpor n) with
      ⟨F', hF', x', r', hr'0, hr'half, hcb, hne', hsub', hdisj'⟩
    exact ⟨⟨F', x', r', hF', hr'0, hne'⟩, hr'half, hcb, hsub', hdisj'⟩
  choose next hnext_rad hnext_cb hnext_sub hnext_disj using hnext
  let seq : ℕ → ZajicekState ℱ := fun n ↦ Nat.recOn n s₀ next
  have hseq_zero : seq 0 = s₀ := rfl
  have hseq_succ (n : ℕ) : seq (n + 1) = next n (seq n) := rfl
  have hrad_le (n : ℕ) : (seq n).radius ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      simp [hseq_zero, s₀]
    | succ n ih =>
      rw [hseq_succ, pow_succ]
      have h1 : (next n (seq n)).radius ≤ (seq n).radius / 2 := hnext_rad n (seq n)
      linarith
  have hcb_nest {n m : ℕ} (hnm : n ≤ m) :
      closedBall (seq m).center (seq m).radius ⊆ closedBall (seq n).center (seq n).radius := by
    induction hnm with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      exact ((hnext_cb m (seq m)).trans ball_subset_closedBall).trans ih
  have hsub_nest {n m : ℕ} (hnm : n ≤ m) :
      (seq m).set ∩ ball (seq m).center (seq m).radius ⊆
        (seq n).set ∩ ball (seq n).center (seq n).radius := by
    induction hnm with
    | refl => exact Subset.rfl
    | @step m _ ih =>
      exact (hnext_sub m (seq m)).trans ih
  have hcenter_mem_cb {n m : ℕ} (hnm : n ≤ m) :
      (seq m).center ∈ closedBall (seq n).center (seq n).radius :=
    hcb_nest hnm (mem_closedBall_self (seq m).radius_pos.le)
  have hcauchy : CauchySeq (fun n ↦ (seq n).center) := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmem : (seq n).center ∈ closedBall (seq N).center (seq N).radius := hcenter_mem_cb hn
    rw [mem_closedBall] at hmem
    have hradN : (seq N).radius ≤ (1 / 2 : ℝ) ^ N := hrad_le N
    linarith
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x_lim, hx_lim⟩
  have hlim_mem_cb (n : ℕ) : x_lim ∈ closedBall (seq n).center (seq n).radius := by
    refine isClosed_closedBall.mem_of_tendsto hx_lim ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hcenter_mem_cb hm
  have hlim_mem_ball (n : ℕ) : x_lim ∈ ball (seq n).center (seq n).radius :=
    hnext_cb n (seq n) (hlim_mem_cb (n + 1))
  choose z hz_ball hz_set using fun n ↦ (seq n).inter_nonempty
  have hz_tendsto : Tendsto z atTop (𝓝 x_lim) := by
    rw [Metric.tendsto_atTop] at hx_lim ⊢
    intro ε hε
    rcases hx_lim (ε / 2) (half_pos hε) with ⟨N₁, hN₁⟩
    obtain ⟨N₂, hN₂⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hzn : dist (z n) (seq n).center < (seq n).radius := mem_ball.mp (hz_ball n)
    have hrad_n : (seq n).radius ≤ (1 / 2 : ℝ) ^ N₂ :=
      (hrad_le n).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn2)
    have htri : dist (z n) x_lim ≤ dist (z n) (seq n).center + dist (seq n).center x_lim :=
      dist_triangle (z n) (seq n).center x_lim
    have h1 := hN₁ n hn1
    linarith
  have hlim_mem_set (n : ℕ) : x_lim ∈ (seq n).set := by
    refine (hclosed (seq n).set (seq n).mem_family).mem_of_tendsto hz_tendsto ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    exact (hsub_nest hm ⟨hz_set m, hz_ball m⟩).1
  have hlim_mem_F₀ : x_lim ∈ F₀ := hlim_mem_set 0
  rw [hF₀_eq, mem_iUnion] at hlim_mem_F₀
  rcases hlim_mem_F₀ with ⟨n, hlim_En⟩
  have hlim_inter :
      x_lim ∈ ((seq (n + 1)).set ∩ ball (seq (n + 1)).center (seq (n + 1)).radius) ∩ E n :=
    ⟨⟨hlim_mem_set (n + 1), hlim_mem_ball (n + 1)⟩, hlim_En⟩
  rw [hseq_succ, hnext_disj n (seq n)] at hlim_inter
  exact hlim_inter

/-- **Lemma 2.2** (Zajíček–Bayart criterion): Let `ℱ` be a family of non-empty
closed subsets of a complete metric space `X` such that for each `F ∈ ℱ`, `x : X`, and `r > 0`
with `B(x; r) ∩ F ≠ ∅`, there exists `J ∈ ℱ` such that `∅ ≠ J ∩ B(x; r) ⊆ F ∩ B(x; r)` and
`F ∩ B(x; r)` is not `λ`-porous at any point of `J ∩ B(x; r)` (where `0 < λ < 1`). Then every
set `F₀ ∈ ℱ` is not `σ`-`λ`-porous. -/
theorem not_isSigmaLambdaPorous_of_family {lam : ℝ} (hlam1 : lam < 1)
    {ℱ : Set (Set X)}
    (hne_set : ∀ F ∈ ℱ, F.Nonempty)
    (hclosed : ∀ F ∈ ℱ, IsClosed F)
    (hstep : ∀ F ∈ ℱ, ∀ x : X, ∀ r > 0, (ball x r ∩ F).Nonempty →
      ∃ J ∈ ℱ, (J ∩ ball x r).Nonempty ∧ J ∩ ball x r ⊆ F ∩ ball x r ∧
        ∀ u ∈ J ∩ ball x r, ¬ IsLambdaPorousAt lam (F ∩ ball x r) u)
    {F₀ : Set X} (hF₀ : F₀ ∈ ℱ) :
    ¬ IsSigmaLambdaPorous lam F₀ := by
  rintro ⟨E, hEpor, hF₀_eq⟩
  exact not_eq_iUnion_of_family_varying (fun _ ↦ hlam1) hne_set hclosed (fun _ ↦ hstep) hF₀
    hEpor hF₀_eq

/-- Consequence of **Lemma 2.2** when the local non-porosity refinement condition
holds for every parameter `λ ∈ (0, 1/2]`: every set `F₀ ∈ ℱ` is not `σ`-`λ`-porous for any
`λ > 0`, and is not `σ`-porous (even for countable unions with varying porosity parameters
`λ_n ∈ (0, 1)`). -/
theorem not_isSigmaPorous_of_family_le_half
    {ℱ : Set (Set X)}
    (hne_set : ∀ F ∈ ℱ, F.Nonempty)
    (hclosed : ∀ F ∈ ℱ, IsClosed F)
    (hstep : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 →
      ∀ F ∈ ℱ, ∀ x : X, ∀ r > 0, (ball x r ∩ F).Nonempty →
        ∃ J ∈ ℱ, (J ∩ ball x r).Nonempty ∧ J ∩ ball x r ⊆ F ∩ ball x r ∧
          ∀ u ∈ J ∩ ball x r, ¬ IsLambdaPorousAt lam (F ∩ ball x r) u)
    {F₀ : Set X} (hF₀ : F₀ ∈ ℱ) :
    (∀ lam : ℝ, 0 < lam → ¬ IsSigmaLambdaPorous lam F₀) ∧ ¬ IsSigmaPorous F₀ := by
  have hall : ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 2 → ¬ IsSigmaLambdaPorous lam F₀ :=
    fun lam hlam0 hlam_half ↦
      not_isSigmaLambdaPorous_of_family (by linarith) hne_set hclosed
        (hstep lam hlam0 hlam_half) hF₀
  refine ⟨fun lam hlam0 ↦ not_isSigmaLambdaPorous_of_forall_le_half hall hlam0, ?_⟩
  rintro ⟨E, hEpor, hF₀_eq⟩
  choose lam hlam_mem hE_lam using hEpor
  let lam' : ℕ → ℝ := fun n ↦ min (lam n) (1 / 2)
  have hlam'_pos (n : ℕ) : 0 < lam' n := lt_min (hlam_mem n).1 (by norm_num)
  have hlam'_half (n : ℕ) : lam' n ≤ 1 / 2 := min_le_right _ _
  have hlam'_lt_one (n : ℕ) : lam' n < 1 := by linarith [hlam'_half n]
  have hE_lam' (n : ℕ) : IsLambdaPorous (lam' n) (E n) :=
    (hE_lam n).mono_left (min_le_left _ _)
  exact not_eq_iUnion_of_family_varying hlam'_lt_one hne_set hclosed
    (fun n ↦ hstep (lam' n) (hlam'_pos n) (hlam'_half n)) hF₀ hE_lam' hF₀_eq

end ZajicekBayartLemma

/-! ### Definition 3.1: Hypercyclic Operator Sequences and Hypercyclic Vectors -/

section HypercyclicSequences

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- **Definition 3.1**: An element `x : X` is a *hypercyclic vector* for a sequence of continuous
linear operators `T : ℕ → X →L[𝕜] X` if its orbit `{T n x | n : ℕ}` is dense in `X`. -/
@[expose] def IsHypercyclicVectorSeq (T : ℕ → X →L[𝕜] X) (x : X) : Prop :=
  Dense (Set.range fun n : ℕ ↦ T n x)

/-- Defining formula for `IsHypercyclicVectorSeq`. -/
theorem isHypercyclicVectorSeq_def (T : ℕ → X →L[𝕜] X) (x : X) :
    IsHypercyclicVectorSeq T x = Dense (Set.range fun n : ℕ ↦ T n x) :=
  rfl

/-- Unpacking equivalence for `IsHypercyclicVectorSeq`. -/
@[simp, grind =]
theorem isHypercyclicVectorSeq_iff {T : ℕ → X →L[𝕜] X} {x : X} :
    IsHypercyclicVectorSeq T x ↔ Dense (Set.range fun n : ℕ ↦ T n x) :=
  Iff.rfl

/-- **Definition 3.1**: The set `HC((T_n)_{n ∈ ℕ₀})` of all hypercyclic vectors of an operator
sequence `T : ℕ → X →L[𝕜] X`. -/
@[expose] def hypercyclicVectors (T : ℕ → X →L[𝕜] X) : Set X :=
  {x : X | IsHypercyclicVectorSeq T x}

/-- Defining formula for `hypercyclicVectors`. -/
theorem hypercyclicVectors_def (T : ℕ → X →L[𝕜] X) :
    hypercyclicVectors T = {x : X | IsHypercyclicVectorSeq T x} :=
  rfl

/-- Membership characterization for `hypercyclicVectors`. -/
@[simp, grind =]
theorem mem_hypercyclicVectors_iff {T : ℕ → X →L[𝕜] X} {x : X} :
    x ∈ hypercyclicVectors T ↔ IsHypercyclicVectorSeq T x :=
  Iff.rfl

/-- The set `[HC((T_n)_{n ∈ ℕ₀})]ᶜ` of all non-hypercyclic vectors of an operator sequence
`T : ℕ → X →L[𝕜] X`. -/
@[expose] def nonHypercyclicVectors (T : ℕ → X →L[𝕜] X) : Set X :=
  (hypercyclicVectors T)ᶜ

/-- Defining formula for `nonHypercyclicVectors`. -/
theorem nonHypercyclicVectors_def (T : ℕ → X →L[𝕜] X) :
    nonHypercyclicVectors T = (hypercyclicVectors T)ᶜ :=
  rfl

/-- Membership characterization for `nonHypercyclicVectors`. -/
@[simp, grind =]
theorem mem_nonHypercyclicVectors_iff {T : ℕ → X →L[𝕜] X} {x : X} :
    x ∈ nonHypercyclicVectors T ↔ ¬ IsHypercyclicVectorSeq T x :=
  Iff.rfl

/-- **Definition 3.1**: A sequence of continuous linear operators `T : ℕ → X →L[𝕜] X` is
*hypercyclic* if it admits at least one hypercyclic vector. -/
@[expose] def IsHypercyclicSeq (T : ℕ → X →L[𝕜] X) : Prop :=
  ∃ x : X, IsHypercyclicVectorSeq T x

/-- Defining formula for `IsHypercyclicSeq`. -/
theorem isHypercyclicSeq_def (T : ℕ → X →L[𝕜] X) :
    IsHypercyclicSeq T = (∃ x : X, IsHypercyclicVectorSeq T x) :=
  rfl

/-- Unpacking equivalence for `IsHypercyclicSeq`. -/
@[simp, grind =]
theorem isHypercyclicSeq_iff {T : ℕ → X →L[𝕜] X} :
    IsHypercyclicSeq T ↔ ∃ x : X, IsHypercyclicVectorSeq T x :=
  Iff.rfl

/-- Bridge to `Dynamics.IsHypercyclicVector`: a vector `x` is hypercyclic for the power sequence
`n ↦ T ^ n` if and only if `Dynamics.IsHypercyclicVector T x`. -/
theorem isHypercyclicVectorSeq_pow_iff (T : X →L[𝕜] X) (x : X) :
    IsHypercyclicVectorSeq (fun n : ℕ ↦ T ^ n) x ↔ Dynamics.IsHypercyclicVector T x :=
  Iff.rfl

/-- Bridge to `Dynamics.IsHypercyclic`: the power sequence `n ↦ T ^ n` is hypercyclic if and only
if `Dynamics.IsHypercyclic T`. -/
theorem isHypercyclicSeq_pow_iff (T : X →L[𝕜] X) :
    IsHypercyclicSeq (fun n : ℕ ↦ T ^ n) ↔ Dynamics.IsHypercyclic T :=
  Iff.rfl

end HypercyclicSequences

section NonHypercyclicCriterion

variable {𝕜 X : Type*} [SeminormedRing 𝕜] [SeminormedAddCommGroup X] [Module 𝕜 X]

/-- If the orbit `{T n x | n : ℕ}` stays at distance at least `c > 0` from a target vector `y : X`
for every `n : ℕ`, then `x` is not a hypercyclic vector for `T`. -/
theorem mem_nonHypercyclicVectors_of_dist_ge {T : ℕ → X →L[𝕜] X} {x : X} (y : X) {c : ℝ}
    (hc : 0 < c) (h : ∀ n : ℕ, c ≤ ‖T n x - y‖) :
    x ∈ nonHypercyclicVectors T := by
  rw [mem_nonHypercyclicVectors_iff, isHypercyclicVectorSeq_iff]
  intro hdense
  rcases Metric.mem_closure_iff.mp (hdense y) c hc with ⟨_, ⟨n, rfl⟩, hlt⟩
  rw [dist_comm, dist_eq_norm] at hlt
  exact not_le_of_gt hlt (h n)

/-- Special case `y = 0`: if `‖T n x‖ ≥ c > 0` for all `n : ℕ`, then
`x ∈ nonHypercyclicVectors T`. -/
theorem mem_nonHypercyclicVectors_of_norm_ge {T : ℕ → X →L[𝕜] X} {x : X} {c : ℝ}
    (hc : 0 < c) (h : ∀ n : ℕ, c ≤ ‖T n x‖) :
    x ∈ nonHypercyclicVectors T := by
  refine mem_nonHypercyclicVectors_of_dist_ge 0 hc ?_
  intro n
  simpa using h n

end NonHypercyclicCriterion

end Papers.arxiv_2301_02908

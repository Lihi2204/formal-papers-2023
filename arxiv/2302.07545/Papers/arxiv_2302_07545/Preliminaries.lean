/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Bonettini, Peter Ochs, Marco Prato,
   Simone Rebegoldi, "An abstract convergence framework with application to inertial inexact
   forward--backward methods", arXiv:2302.07545 (v1), https://arxiv.org/abs/2302.07545v1, DOI:
   https://doi.org/10.1007/s10589-022-00441-4. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.LojasiewiczExponent
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Variational Preliminaries, Stationary Points, and Lazy Slope

This module formalizes the variational-analytic preliminaries in Section 2 (`Preliminaries`) of
Silvia Bonettini, Peter Ochs, Marco Prato, and Simone Rebegoldi, *An abstract convergence framework
with application to inertial inexact forward--backward methods*, Computational Optimization and
Applications **84** (2023), 319--361 (`arXiv:2302.07545v1`), under standard Lean axioms:

1. **Effective domain and properness**: `effectiveDomain` for extended-real functionals
   $F : E \to \overline{\mathbb{R}}$ and exact equivalences with
   `VariationalAnalysis.IsProperPotential`.
2. **Product Euclidean distance**: `prodWithLp` on `WithLp 2 (E₁ × E₂)`, compactness
   preservation, the Pythagorean infimal-distance identity `infDist_withLp_prod_eq_sqrt`, and
   coordinatewise convergence to zero `tendsto_infDist_withLp_prod_zero_iff`.
3. **Stationary points, lazy slope, and sequential stationarity criterion**:
   `IsStationaryPoint`, Hilbert convex subdifferential coincidence, `lazySlope` in `ℝ≥0∞`, real
   `Metric.infDist` bridges, the sequential stationarity criterion
   `zero_mem_limitingSubdiff_of_tendsto_lazySlope`, and a genuine smooth-domain counterexample at
   infinite value `exists_counterexample_suff_criterion_at_top`.

## Main declarations

- `Papers.arxiv_2302_07545.effectiveDomain`,
  `Papers.arxiv_2302_07545.isProperPotential_iff_effectiveDomain_nonempty`,
  `Papers.arxiv_2302_07545.isProperPotential_iff_finite_on_effectiveDomain`.
- `Papers.arxiv_2302_07545.prodWithLp`, `Papers.arxiv_2302_07545.isCompact_prodWithLp`,
  `Papers.arxiv_2302_07545.infDist_withLp_prod_eq_sqrt`,
  `Papers.arxiv_2302_07545.tendsto_infDist_withLp_prod_zero_iff`.
- `Papers.arxiv_2302_07545.IsStationaryPoint`,
  `Papers.arxiv_2302_07545.isStationaryPoint_iff_zero_mem_subdifferential`,
  `Papers.arxiv_2302_07545.lazySlope`, `Papers.arxiv_2302_07545.toReal_lazySlope_eq_infDist`,
  `Papers.arxiv_2302_07545.ofReal_infDist_eq_lazySlope`,
  `Papers.arxiv_2302_07545.zero_mem_limitingSubdiff_of_tendsto_toReal_lazySlope`,
  `Papers.arxiv_2302_07545.zero_mem_limitingSubdiff_of_tendsto_lazySlope`,
  `Papers.arxiv_2302_07545.isStationaryPoint_of_tendsto_lazySlope`,
  `Papers.arxiv_2302_07545.exists_counterexample_suff_criterion_at_top`.

## Source correspondence

Anchored to `paper.tex` (`arXiv:2302.07545v1`, Section 2,
lines 119–163):

- `paper.tex:130` (effective domain and properness): `effectiveDomain`, `effectiveDomain_def`,
  `mem_effectiveDomain_iff`, `mem_effectiveDomain_iff_lt_top`,
  `isProperPotential_iff_effectiveDomain_nonempty`,
  `isProperPotential_iff_finite_on_effectiveDomain`.
- `paper.tex:134–138` (`\eqref{eq:cartesian}`): `prodWithLp`, `prodWithLp_def`,
  `mem_prodWithLp_iff`, `prodWithLp_nonempty_iff`, `isCompact_prodWithLp`,
  `infDist_withLp_prod_eq_sqrt`, `tendsto_infDist_withLp_prod_zero_iff`.
- `paper.tex:139–148`: `VariationalAnalysis.frechetSubdiff` and
  `VariationalAnalysis.limitingSubdiff` (reused from
  `PaperLib.Optimization.VariationalAnalysis.LimitingSubdiff`), together with
  `mem_effectiveDomain_of_mem_limitingSubdiff`.
- `paper.tex:150–157` ( and lazy slope
  $\|\partial \mathcal{F}(\overline{z})\|_-$):
  `IsStationaryPoint`, `isStationaryPoint_def`, `isStationaryPoint_iff`,
  `isStationaryPoint_of_isLocalMin`, `isStationaryPoint_iff_zero_mem_subdifferential`,
  `lazySlope`, `lazySlope_def`, `lazySlope_eq_top_iff`, `lazySlope_ne_top_iff`,
  `lazySlope_eq_zero_iff`, `lazySlope_le_coe_of_mem`, `lazySlope_le_ofReal_of_mem`,
  `lazySlope_eq_infEDist`, `toReal_lazySlope_eq_infDist`, `ofReal_infDist_eq_lazySlope`.
- `paper.tex:160–162`:
  `zero_mem_limitingSubdiff_of_tendsto_toReal_lazySlope`,
  `zero_mem_limitingSubdiff_of_tendsto_lazySlope`, `isStationaryPoint_of_tendsto_lazySlope`,
  `exists_counterexample_suff_criterion_at_top`.

## Formalization Notes

In `paper.tex:160–162` (, `arXiv:2302.07545v1`), the limit point
$\overline{z}$ is quantified over $\mathbb{R}^n$ rather than $\mathrm{dom}(\mathcal{F})$. Under
extended-real convergence $\mathcal{F}(z^{(k)}) \to \mathcal{F}(\overline{z}) = +\infty$, a
proper continuous extended-real function can admit stationary points $z^{(k)} \to \overline{z}$
with $\mathcal{F}(z^{(k)}) \to +\infty = \mathcal{F}(\overline{z})$ while
$\partial \mathcal{F}(\overline{z}) = \emptyset$
(`exists_counterexample_suff_criterion_at_top`). Making `F z_bar ≠ ⊤` explicit in
`zero_mem_limitingSubdiff_of_tendsto_lazySlope` restores the criterion; at its sole application
in `Section_abstract.tex:213`, finiteness holds automatically from `Section_abstract.tex:78`.
-/

@[expose] public section

namespace Papers.arxiv_2302_07545

open Filter Set Topology VariationalAnalysis
open scoped ENNReal NNReal

/-! ### Effective Domain and Properness -/

section EffectiveDomain

variable {E : Type*}

/-- The *effective domain* $\mathrm{dom}(F) = \{x \in E : F(x) < +\infty\}$ of an extended-real
functional $F : E \to \overline{\mathbb{R}}$. -/
def effectiveDomain (F : E → EReal) : Set E :=
  {x | F x ≠ ⊤}

/-- Definitional unfolding of `effectiveDomain`. -/
theorem effectiveDomain_def (F : E → EReal) :
    effectiveDomain F = {x | F x ≠ ⊤} := rfl

@[simp, grind =]
theorem mem_effectiveDomain_iff {F : E → EReal} {x : E} :
    x ∈ effectiveDomain F ↔ F x ≠ ⊤ := Iff.rfl

/-- Strict-inequality characterization $x \in \mathrm{dom}(F) \iff F(x) < \top$. -/
theorem mem_effectiveDomain_iff_lt_top {F : E → EReal} {x : E} :
    x ∈ effectiveDomain F ↔ F x < ⊤ := by
  simp [lt_top_iff_ne_top]

/-- An extended-real functional `F` satisfies `IsProperPotential F` if and only if it never takes
`⊥` and `effectiveDomain F` is nonempty. -/
theorem isProperPotential_iff_effectiveDomain_nonempty {F : E → EReal} :
    IsProperPotential F ↔ (∀ x, F x ≠ ⊥) ∧ (effectiveDomain F).Nonempty := by
  rw [isProperPotential_iff]
  rfl

/-- Equivalence with the domain-finiteness formulation of properness: `effectiveDomain F` is
nonempty and `F` never takes `⊥` on `effectiveDomain F`. -/
theorem isProperPotential_iff_finite_on_effectiveDomain {F : E → EReal} :
    IsProperPotential F ↔
      (effectiveDomain F).Nonempty ∧ ∀ x ∈ effectiveDomain F, F x ≠ ⊥ := by
  rw [isProperPotential_iff_effectiveDomain_nonempty]
  refine ⟨fun ⟨hbot, hne⟩ ↦ ⟨hne, fun x _ ↦ hbot x⟩, fun ⟨hne, hfin⟩ ↦ ⟨fun x ↦ ?_, hne⟩⟩
  intro hx_bot
  exact hfin x (by simp [hx_bot]) hx_bot

end EffectiveDomain

/-! ### Product Euclidean Distance on `WithLp 2` -/

section ProdWithLp

/-- The Cartesian product $\Omega_1 \times \Omega_2$ viewed as a subset of the $\ell_2$ product
space `WithLp 2 (E₁ × E₂)`. -/
def prodWithLp {E₁ E₂ : Type*} (Ω₁ : Set E₁) (Ω₂ : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  {z | z.fst ∈ Ω₁ ∧ z.snd ∈ Ω₂}

/-- Definitional unfolding of `prodWithLp`. -/
theorem prodWithLp_def {E₁ E₂ : Type*} (Ω₁ : Set E₁) (Ω₂ : Set E₂) :
    prodWithLp Ω₁ Ω₂ = {z | z.fst ∈ Ω₁ ∧ z.snd ∈ Ω₂} := rfl

@[simp, grind =]
theorem mem_prodWithLp_iff {E₁ E₂ : Type*} {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    {z : WithLp 2 (E₁ × E₂)} :
    z ∈ prodWithLp Ω₁ Ω₂ ↔ z.fst ∈ Ω₁ ∧ z.snd ∈ Ω₂ := Iff.rfl

/-- `prodWithLp Ω₁ Ω₂` is nonempty if and only if both `Ω₁` and `Ω₂` are nonempty. -/
theorem prodWithLp_nonempty_iff {E₁ E₂ : Type*} {Ω₁ : Set E₁} {Ω₂ : Set E₂} :
    (prodWithLp Ω₁ Ω₂).Nonempty ↔ Ω₁.Nonempty ∧ Ω₂.Nonempty :=
  ⟨fun ⟨z, hz₁, hz₂⟩ ↦ ⟨⟨z.fst, hz₁⟩, ⟨z.snd, hz₂⟩⟩,
    fun ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ ↦ ⟨WithLp.toLp 2 (x₁, x₂), hx₁, hx₂⟩⟩

/-- If `Ω₁` and `Ω₂` are compact, then `prodWithLp Ω₁ Ω₂` is compact in `WithLp 2 (E₁ × E₂)`. -/
theorem isCompact_prodWithLp {E₁ E₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    {Ω₁ : Set E₁} {Ω₂ : Set E₂} (h₁ : IsCompact Ω₁) (h₂ : IsCompact Ω₂) :
    IsCompact (prodWithLp Ω₁ Ω₂) := by
  have heq : prodWithLp Ω₁ Ω₂ = (WithLp.homeomorphProd 2 E₁ E₂).symm '' (Ω₁ ×ˢ Ω₂) := by
    ext z
    refine ⟨fun hz ↦ ⟨(z.fst, z.snd), hz, rfl⟩, ?_⟩
    rintro ⟨⟨x₁, x₂⟩, hx, rfl⟩
    exact hx
  rw [heq]
  exact (h₁.prod h₂).image (WithLp.homeomorphProd 2 E₁ E₂).symm.continuous

/-- **Pythagorean infimal distance on `WithLp 2 (E₁ × E₂)`**: for nonempty sets `Ω₁ ⊆ E₁` and
`Ω₂ ⊆ E₂` (guarding `Metric.infDist` on the empty set), the Euclidean distance from `z` to
`prodWithLp Ω₁ Ω₂` satisfies
$\mathrm{dist}(z, \Omega_1 \times \Omega_2) =
\sqrt{\mathrm{dist}(z_1, \Omega_1)^2 + \mathrm{dist}(z_2, \Omega_2)^2}$. -/
theorem infDist_withLp_prod_eq_sqrt {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    (z : WithLp 2 (E₁ × E₂)) {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty) :
    Metric.infDist z (prodWithLp Ω₁ Ω₂) =
      Real.sqrt (Metric.infDist z.fst Ω₁ ^ 2 + Metric.infDist z.snd Ω₂ ^ 2) := by
  set d := Metric.infDist z (prodWithLp Ω₁ Ω₂)
  set d₁ := Metric.infDist z.fst Ω₁
  set d₂ := Metric.infDist z.snd Ω₂
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  have hd₁_nn : 0 ≤ d₁ := Metric.infDist_nonneg
  have hd₂_nn : 0 ≤ d₂ := Metric.infDist_nonneg
  have hprod_ne : (prodWithLp Ω₁ Ω₂).Nonempty := prodWithLp_nonempty_iff.2 ⟨h₁, h₂⟩
  refine le_antisymm ?_ ?_
  · have hsq : d ^ 2 ≤ d₁ ^ 2 + d₂ ^ 2 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      let δ : ℝ := min 1 (ε / (2 * (d₁ + d₂ + 2)))
      have hden_pos : 0 < 2 * (d₁ + d₂ + 2) := by positivity
      have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε hden_pos)
      have hδ_le1 : δ ≤ 1 := min_le_left _ _
      have hδ_bound : 2 * (d₁ + d₂ + 2) * δ ≤ ε := by
        have hle : δ ≤ ε / (2 * (d₁ + d₂ + 2)) := min_le_right _ _
        calc 2 * (d₁ + d₂ + 2) * δ
            ≤ 2 * (d₁ + d₂ + 2) * (ε / (2 * (d₁ + d₂ + 2))) :=
              mul_le_mul_of_nonneg_left hle hden_pos.le
          _ = ε := mul_div_cancel₀ ε hden_pos.ne'
      obtain ⟨y₁, hy₁, hdist₁⟩ := (Metric.infDist_lt_iff h₁).1 (show d₁ < d₁ + δ by linarith)
      obtain ⟨y₂, hy₂, hdist₂⟩ := (Metric.infDist_lt_iff h₂).1 (show d₂ < d₂ + δ by linarith)
      let w : WithLp 2 (E₁ × E₂) := WithLp.toLp 2 (y₁, y₂)
      have hw_mem : w ∈ prodWithLp Ω₁ Ω₂ := ⟨hy₁, hy₂⟩
      have hd_le : d ≤ dist z w := Metric.infDist_le_dist_of_mem hw_mem
      have hzw_sq : dist z w ^ 2 = dist z.fst y₁ ^ 2 + dist z.snd y₂ ^ 2 := by
        rw [WithLp.prod_dist_eq_of_L2]
        exact Real.sq_sqrt (by positivity)
      have hsq_zw : d ^ 2 ≤ dist z w ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := z) (y := w)]) hd_le
      nlinarith [dist_nonneg (x := z.fst) (y := y₁), dist_nonneg (x := z.snd) (y := y₂),
        sq_nonneg δ]
    calc d = Real.sqrt (d ^ 2) := (Real.sqrt_sq hd_nn).symm
      _ ≤ Real.sqrt (d₁ ^ 2 + d₂ ^ 2) := Real.sqrt_le_sqrt hsq
  · rw [Metric.le_infDist hprod_ne]
    intro w hw
    rw [WithLp.prod_dist_eq_of_L2]
    refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
    · exact sq_le_sq' (by linarith [dist_nonneg (x := z.fst) (y := w.fst)])
        (Metric.infDist_le_dist_of_mem hw.1)
    · exact sq_le_sq' (by linarith [dist_nonneg (x := z.snd) (y := w.snd)])
        (Metric.infDist_le_dist_of_mem hw.2)

/-- For nonempty sets `Ω₁` and `Ω₂`, `Metric.infDist (z k) (prodWithLp Ω₁ Ω₂) → 0` if and only if
both coordinate distances `Metric.infDist (z k).fst Ω₁` and `Metric.infDist (z k).snd Ω₂` tend to
`0`. -/
theorem tendsto_infDist_withLp_prod_zero_iff {E₁ E₂ ι : Type*}
    [SeminormedAddCommGroup E₁] [SeminormedAddCommGroup E₂]
    {l : Filter ι} {z : ι → WithLp 2 (E₁ × E₂)} {Ω₁ : Set E₁} {Ω₂ : Set E₂}
    (h₁ : Ω₁.Nonempty) (h₂ : Ω₂.Nonempty) :
    Tendsto (fun k ↦ Metric.infDist (z k) (prodWithLp Ω₁ Ω₂)) l (𝓝 0) ↔
      Tendsto (fun k ↦ Metric.infDist (z k).fst Ω₁) l (𝓝 0) ∧
        Tendsto (fun k ↦ Metric.infDist (z k).snd Ω₂) l (𝓝 0) := by
  constructor
  · intro h
    refine ⟨squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) h,
      squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun k ↦ ?_) h⟩
    · rw [infDist_withLp_prod_eq_sqrt (z k) h₁ h₂]
      calc Metric.infDist (z k).fst Ω₁
          = Real.sqrt (Metric.infDist (z k).fst Ω₁ ^ 2) :=
            (Real.sqrt_sq Metric.infDist_nonneg).symm
        _ ≤ Real.sqrt (Metric.infDist (z k).fst Ω₁ ^ 2 + Metric.infDist (z k).snd Ω₂ ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · rw [infDist_withLp_prod_eq_sqrt (z k) h₁ h₂]
      calc Metric.infDist (z k).snd Ω₂
          = Real.sqrt (Metric.infDist (z k).snd Ω₂ ^ 2) :=
            (Real.sqrt_sq Metric.infDist_nonneg).symm
        _ ≤ Real.sqrt (Metric.infDist (z k).fst Ω₁ ^ 2 + Metric.infDist (z k).snd Ω₂ ^ 2) :=
            Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  · rintro ⟨h_fst, h_snd⟩
    have hsq : Tendsto (fun k ↦ Metric.infDist (z k).fst Ω₁ ^ 2 +
        Metric.infDist (z k).snd Ω₂ ^ 2) l (𝓝 0) := by
      simpa using (h_fst.pow 2).add (h_snd.pow 2)
    have hsqrt : Tendsto (fun k ↦ Real.sqrt (Metric.infDist (z k).fst Ω₁ ^ 2 +
        Metric.infDist (z k).snd Ω₂ ^ 2)) l (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hsq
    exact hsqrt.congr fun k ↦ (infDist_withLp_prod_eq_sqrt (z k) h₁ h₂).symm

end ProdWithLp

/-! ### Stationarity, Lazy Slope, and Sequential Stationarity Criterion -/

section StationaryAndLazySlope

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Any point admitting a limiting subgradient of `F` lies in `effectiveDomain F`. -/
theorem mem_effectiveDomain_of_mem_limitingSubdiff {F : E → EReal} {z : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff F z) : z ∈ effectiveDomain F :=
  ne_top_of_mem_limitingSubdiff hξ

/-- A point `z : E` is a *stationary point* of `F : E → EReal` if the zero covector belongs to
`limitingSubdiff F z`. -/
def IsStationaryPoint (F : E → EReal) (z : E) : Prop :=
  (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F z

/-- Definitional unfolding of `IsStationaryPoint`. -/
theorem isStationaryPoint_def (F : E → EReal) (z : E) :
    IsStationaryPoint F z = ((0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F z) := rfl

@[simp, grind =]
theorem isStationaryPoint_iff {F : E → EReal} {z : E} :
    IsStationaryPoint F z ↔ (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F z := Iff.rfl

/-- At a stationary point `z` of `F`, `F z ≠ ⊥`. -/
theorem IsStationaryPoint.ne_bot {F : E → EReal} {z : E} (h : IsStationaryPoint F z) :
    F z ≠ ⊥ :=
  ne_bot_of_mem_limitingSubdiff h

/-- At a stationary point `z` of `F`, `F z ≠ ⊤`. -/
theorem IsStationaryPoint.ne_top {F : E → EReal} {z : E} (h : IsStationaryPoint F z) :
    F z ≠ ⊤ :=
  ne_top_of_mem_limitingSubdiff h

/-- Every stationary point of `F` belongs to `effectiveDomain F`. -/
theorem IsStationaryPoint.mem_effectiveDomain {F : E → EReal} {z : E}
    (h : IsStationaryPoint F z) : z ∈ effectiveDomain F :=
  h.ne_top

/-- Any local minimizer `z` at which `F z` is finite is a stationary point of `F`. -/
theorem isStationaryPoint_of_isLocalMin {F : E → EReal} {z : E}
    (hbot : F z ≠ ⊥) (htop : F z ≠ ⊤) (hmin : IsLocalMin F z) :
    IsStationaryPoint F z :=
  zero_mem_limitingSubdiff_of_isLocalMin hbot htop hmin

/-- The *lazy slope* (nonsmooth slope) $\|\partial F(z)\|_- = \inf_{\xi \in \partial F(z)} \|\xi\|$
in `ℝ≥0∞`, taking the value `⊤` when `limitingSubdiff F z` is empty. -/
noncomputable def lazySlope (F : E → EReal) (z : E) : ℝ≥0∞ :=
  sInf ((fun ξ : E →L[ℝ] ℝ ↦ (‖ξ‖₊ : ℝ≥0∞)) '' limitingSubdiff F z)

/-- Definitional unfolding of `lazySlope`. -/
theorem lazySlope_def (F : E → EReal) (z : E) :
    lazySlope F z = sInf ((fun ξ : E →L[ℝ] ℝ ↦ (‖ξ‖₊ : ℝ≥0∞)) '' limitingSubdiff F z) := rfl

/-- Any `ξ ∈ limitingSubdiff F z` upper-bounds `lazySlope F z` by `(‖ξ‖₊ : ℝ≥0∞)`. -/
theorem lazySlope_le_coe_of_mem {F : E → EReal} {z : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff F z) :
    lazySlope F z ≤ (‖ξ‖₊ : ℝ≥0∞) :=
  sInf_le ⟨ξ, hξ, rfl⟩

private lemma ofReal_norm_eq_coe_nnnorm {F_sp : Type*} [SeminormedAddCommGroup F_sp] (v : F_sp) :
    ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

/-- Any `ξ ∈ limitingSubdiff F z` upper-bounds `lazySlope F z` by `ENNReal.ofReal ‖ξ‖`. -/
theorem lazySlope_le_ofReal_of_mem {F : E → EReal} {z : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff F z) :
    lazySlope F z ≤ ENNReal.ofReal ‖ξ‖ := by
  rw [ofReal_norm_eq_coe_nnnorm]
  exact lazySlope_le_coe_of_mem hξ

@[simp, grind =]
theorem lazySlope_eq_top_iff {F : E → EReal} {z : E} :
    lazySlope F z = ⊤ ↔ limitingSubdiff F z = ∅ := by
  rw [lazySlope_def, sInf_eq_top]
  constructor
  · intro h
    refine eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
    exact ENNReal.coe_ne_top (h (‖ξ‖₊ : ℝ≥0∞) ⟨ξ, hξ, rfl⟩)
  · rintro h _ ⟨ξ, hξ, -⟩
    rw [h] at hξ
    exact False.elim hξ

/-- `lazySlope F z ≠ ⊤` if and only if `limitingSubdiff F z` is nonempty. -/
theorem lazySlope_ne_top_iff {F : E → EReal} {z : E} :
    lazySlope F z ≠ ⊤ ↔ (limitingSubdiff F z).Nonempty := by
  rw [ne_eq, lazySlope_eq_top_iff, nonempty_iff_ne_empty]

@[simp, grind =]
theorem lazySlope_eq_zero_iff {F : E → EReal} {z : E} :
    lazySlope F z = 0 ↔ IsStationaryPoint F z := by
  constructor
  · intro h0
    have hex : ∀ n : ℕ, ∃ ξ ∈ limitingSubdiff F z, ‖ξ‖ < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) :=
        ENNReal.ofReal_pos.2 (by positivity)
      rw [← h0, lazySlope_def, sInf_lt_iff] at hpos
      obtain ⟨_, ⟨ξ, hξ, rfl⟩, hlt⟩ := hpos
      refine ⟨ξ, hξ, ?_⟩
      dsimp only at hlt
      rw [← ofReal_norm_eq_coe_nnnorm] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hlt
    choose ξ hξ_mem hξ_lt using hex
    have hlim : Tendsto ξ atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_zero_right]
      exact (hξ_lt n).trans_le (le_trans (by gcongr) hN.le)
    exact (isClosed_limitingSubdiff F z).mem_of_tendsto hlim (Filter.Eventually.of_forall hξ_mem)
  · intro hstat
    exact nonpos_iff_eq_zero.1
      ((lazySlope_le_coe_of_mem hstat).trans (by simp))

/-- `lazySlope F z` coincides with the extended distance `Metric.infEDist 0 (limitingSubdiff F z)`.
-/
theorem lazySlope_eq_infEDist (F : E → EReal) (z : E) :
    lazySlope F z = Metric.infEDist (0 : E →L[ℝ] ℝ) (limitingSubdiff F z) := by
  rw [lazySlope_def, Metric.infEDist, sInf_image]
  refine iInf_congr fun ξ ↦ iInf_congr fun _ ↦ ?_
  rw [edist_zero_left]

/-- The real projection `(lazySlope F z).toReal` equals `Metric.infDist 0 (limitingSubdiff F z)`. -/
theorem toReal_lazySlope_eq_infDist (F : E → EReal) (z : E) :
    (lazySlope F z).toReal = Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff F z) := by
  rw [lazySlope_eq_infEDist, Metric.infDist]

/-- When `limitingSubdiff F z` is nonempty, `ENNReal.ofReal` of the real distance to `0` recovers
`lazySlope F z`. -/
theorem ofReal_infDist_eq_lazySlope {F : E → EReal} {z : E}
    (hne : (limitingSubdiff F z).Nonempty) :
    ENNReal.ofReal (Metric.infDist (0 : E →L[ℝ] ℝ) (limitingSubdiff F z)) = lazySlope F z := by
  rw [← toReal_lazySlope_eq_infDist, ENNReal.ofReal_toReal (lazySlope_ne_top_iff.2 hne)]

/-- If `b > 0`, `r ≥ 0`, and `ENNReal.ofReal b * lazySlope F z ≤ ENNReal.ofReal r`, then
`limitingSubdiff F z` is nonempty and `b * (lazySlope F z).toReal ≤ r`. -/
theorem nonempty_and_mul_toReal_lazySlope_le {F : E → EReal} {z : E} {b r : ℝ}
    (hb : 0 < b) (hr : 0 ≤ r)
    (hle : ENNReal.ofReal b * lazySlope F z ≤ ENNReal.ofReal r) :
    (limitingSubdiff F z).Nonempty ∧ b * (lazySlope F z).toReal ≤ r := by
  have hne_top : lazySlope F z ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hb).ne'] at hle
    exact ENNReal.ofReal_ne_top (top_le_iff.1 hle)
  refine ⟨lazySlope_ne_top_iff.1 hne_top, ?_⟩
  rw [← ENNReal.ofReal_toReal hne_top, ← ENNReal.ofReal_mul hb.le] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hr).1 hle

/-- **Sequential stationarity criterion (real-value form)**: if `F z_bar` is finite,
`z k → z_bar`, `(F (z k)).toReal → (F z_bar).toReal`, and
`Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0`, then `0 ∈ limitingSubdiff F z_bar`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_toReal_lazySlope {F : E → EReal} {z_bar : E}
    {z : ℕ → E} (hz_bot : F z_bar ≠ ⊥) (hz_top : F z_bar ≠ ⊤)
    (hz : Tendsto z atTop (𝓝 z_bar))
    (hF : Tendsto (fun k ↦ (F (z k)).toReal) atTop (𝓝 (F z_bar).toReal))
    (hslope : Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F z_bar := by
  have hex : ∀ n : ℕ, ∃ (m : ℕ) (ξ : E →L[ℝ] ℝ),
      n ≤ m ∧ ξ ∈ limitingSubdiff F (z m) ∧ ‖ξ‖ < (1 : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have hε : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) :=
      ENNReal.ofReal_pos.2 (by positivity)
    have hlt_lim : Filter.liminf (fun k ↦ lazySlope F (z k)) atTop <
        ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) := hslope ▸ hε
    have hfreq : ∃ᶠ m in atTop,
        lazySlope F (z m) < ENNReal.ofReal ((1 : ℝ) / ((n : ℝ) + 1)) :=
      Filter.frequently_lt_of_liminf_lt (h := hlt_lim)
    obtain ⟨m, hnm, hlt⟩ := Filter.frequently_atTop.1 hfreq n
    rw [lazySlope_def, sInf_lt_iff] at hlt
    obtain ⟨_, ⟨ξ, hξ, rfl⟩, hξ_lt⟩ := hlt
    dsimp only at hξ_lt
    rw [← ofReal_norm_eq_coe_nnnorm] at hξ_lt
    exact ⟨m, ξ, hnm, hξ, (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hξ_lt⟩
  choose m ξ hnm hξ_mem hξ_lt using hex
  have hm_top : Tendsto m atTop atTop := tendsto_atTop_mono hnm tendsto_id
  have hξ_lim : Tendsto ξ atTop (𝓝 (0 : E →L[ℝ] ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_zero_right]
    exact (hξ_lt n).trans_le (le_trans (by gcongr) hN.le)
  exact mem_limitingSubdiff_of_tendsto hz_bot hz_top hξ_mem
    (hz.comp hm_top) (hF.comp hm_top) hξ_lim

/-- **Sequential stationarity criterion**: for a proper functional `F : E → EReal` and
`z_bar ∈ effectiveDomain F` (`F z_bar ≠ ⊤`), if `z k → z_bar`, `F (z k) → F z_bar` in `EReal`, and
`Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0`, then `0 ∈ limitingSubdiff F z_bar`. -/
theorem zero_mem_limitingSubdiff_of_tendsto_lazySlope {F : E → EReal} {z_bar : E}
    {z : ℕ → E} (hproper : IsProperPotential F) (hz_top : F z_bar ≠ ⊤)
    (hz : Tendsto z atTop (𝓝 z_bar))
    (hF : Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F z_bar)))
    (hslope : Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff F z_bar :=
  zero_mem_limitingSubdiff_of_tendsto_toReal_lazySlope (hproper.ne_bot z_bar) hz_top hz
    ((EReal.tendsto_toReal hz_top (hproper.ne_bot z_bar)).comp hF) hslope

/-- Stationarity form of `zero_mem_limitingSubdiff_of_tendsto_lazySlope`: under the same
hypotheses, `IsStationaryPoint F z_bar`. -/
theorem isStationaryPoint_of_tendsto_lazySlope {F : E → EReal} {z_bar : E}
    {z : ℕ → E} (hproper : IsProperPotential F) (hz_top : F z_bar ≠ ⊤)
    (hz : Tendsto z atTop (𝓝 z_bar))
    (hF : Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F z_bar)))
    (hslope : Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0) :
    IsStationaryPoint F z_bar :=
  zero_mem_limitingSubdiff_of_tendsto_lazySlope hproper hz_top hz hF hslope

end StationaryAndLazySlope

section SuffCriterionCounterexample

/-- **Counterexample without `F z_bar ≠ ⊤`**: the extended-real functional
$F(x) = \iota_{(0, \infty)}(x) + (x^{-1} + \sin x^{-1})$ on `ℝ` is proper and lower semicontinuous
(smooth on `(0, ∞)` and continuous in `EReal`), and along $z_k = ((2k + 1)\pi)^{-1} \to 0$
satisfies `F (z k) → F 0 = ⊤` and `lazySlope F (z k) = 0` for every `k`, yet
`0 ∉ limitingSubdiff F 0`. -/
theorem exists_counterexample_suff_criterion_at_top :
    ∃ (F : ℝ → EReal) (z_bar : ℝ) (z : ℕ → ℝ),
      IsProperPotential F ∧
        LowerSemicontinuous F ∧
        Tendsto z atTop (𝓝 z_bar) ∧
        Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F z_bar)) ∧
        Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0 ∧
        (0 : ℝ →L[ℝ] ℝ) ∉ limitingSubdiff F z_bar := by
  let g : ℝ → ℝ := fun x ↦ x⁻¹ + Real.sin x⁻¹
  let F : ℝ → EReal := fun x ↦ charIndicator (Ioi (0 : ℝ)) x + (g x : EReal)
  let z : ℕ → ℝ := fun k ↦ ((2 * (k : ℝ) + 1) * Real.pi)⁻¹
  have hF_pos : ∀ {x : ℝ}, 0 < x → F x = (g x : EReal) := fun {x} hx ↦ by
    have hmem : x ∈ Ioi (0 : ℝ) := hx
    simp [F, charIndicator_of_mem hmem]
  have hF_nonpos : ∀ {x : ℝ}, x ≤ 0 → F x = ⊤ := fun {x} hx ↦ by
    have hnot : x ∉ Ioi (0 : ℝ) := not_lt.2 hx
    simp [F, charIndicator_of_notMem hnot]
  have hproper : IsProperPotential F := by
    refine isProperPotential_iff.2 ⟨fun x ↦ ?_, 1, ?_⟩
    · by_cases hx : 0 < x
      · rw [hF_pos hx]; exact EReal.coe_ne_bot _
      · rw [hF_nonpos (not_lt.1 hx)]; exact top_ne_bot
    · rw [hF_pos one_pos]; exact EReal.coe_ne_top _
  have hlsc : LowerSemicontinuous F := by
    intro x
    rcases lt_trichotomy x 0 with hx_neg | rfl | hx_pos
    · intro a ha
      filter_upwards [Iio_mem_nhds hx_neg] with y hy
      change a < F y
      have hy_lt : y < 0 := hy
      rw [hF_nonpos hy_lt.le]
      rw [hF_nonpos hx_neg.le] at ha
      exact ha
    · intro a ha
      rw [show F 0 = ⊤ from hF_nonpos le_rfl] at ha
      cases a using EReal.rec with
      | bot =>
        filter_upwards with y
        change ⊥ < F y
        exact bot_lt_iff_ne_bot.2 (hproper.ne_bot y)
      | top => exact False.elim ((lt_irrefl (⊤ : EReal)) ha)
      | coe r =>
        let M : ℝ := max (r + 2) 1
        have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
        have hδ : 0 < M⁻¹ := inv_pos.2 hM_pos
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with y hy
        change (r : EReal) < F y
        by_cases hy_pos : 0 < y
        · rw [hF_pos hy_pos, EReal.coe_lt_coe_iff]
          have hy_lt : y < M⁻¹ := by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hy_pos] at hy
            exact hy
          have hinv_gt : M < y⁻¹ := by
            have := inv_strictAnti₀ hy_pos hy_lt
            rwa [inv_inv] at this
          have hr_le : r + 2 ≤ M := le_max_left _ _
          have hsin : -1 ≤ Real.sin y⁻¹ := Real.neg_one_le_sin y⁻¹
          dsimp only [g]
          linarith
        · rw [hF_nonpos (not_lt.1 hy_pos)]
          exact EReal.coe_lt_top r
    · have hg_cont : ContinuousAt g x :=
        ((continuousAt_inv₀ hx_pos.ne').add
          (Real.continuous_sin.continuousAt.comp (continuousAt_inv₀ hx_pos.ne')))
      have hF_cont : ContinuousAt F x := by
        refine (continuous_coe_real_ereal.continuousAt.comp hg_cont).congr ?_
        filter_upwards [Ioi_mem_nhds hx_pos] with y hy using (hF_pos hy).symm
      exact hF_cont.lowerSemicontinuousAt
  have hz_pos : ∀ k : ℕ, 0 < z k := fun k ↦ by
    dsimp only [z]
    exact inv_pos.2 (mul_pos (by positivity) Real.pi_pos)
  have hdenom_top : Tendsto (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * Real.pi) atTop atTop := by
    refine Filter.Tendsto.atTop_mul_const Real.pi_pos ?_
    exact Filter.Tendsto.atTop_add
      (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop) tendsto_const_nhds
  have hz_lim : Tendsto z atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdenom_top
  have hFz_lim : Tendsto (fun k ↦ F (z k)) atTop (𝓝 (F 0)) := by
    rw [hF_nonpos le_rfl]
    have hval : ∀ k : ℕ, F (z k) = (((2 * (k : ℝ) + 1) * Real.pi : ℝ) : EReal) := fun k ↦ by
      rw [hF_pos (hz_pos k)]
      congr 1
      dsimp only [g, z]
      rw [inv_inv]
      have hsin0 : Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 := by
        have heq : (2 * (k : ℝ) + 1) * Real.pi = ((2 * k + 1 : ℕ) : ℝ) * Real.pi := by
          push_cast; ring
        rw [heq, Real.sin_nat_mul_pi]
      rw [hsin0, add_zero]
    simp_rw [hval]
    exact EReal.tendsto_coe_atTop.comp hdenom_top
  have hstat_k : ∀ k : ℕ, lazySlope F (z k) = 0 := fun k ↦ by
    rw [lazySlope_eq_zero_iff, isStationaryPoint_iff]
    apply frechetSubdiff_subset_limitingSubdiff
    have hzk_ne : z k ≠ 0 := (hz_pos k).ne'
    have hcos : Real.cos (z k)⁻¹ = -1 := by
      dsimp only [z]
      rw [inv_inv]
      have heq : (2 * (k : ℝ) + 1) * Real.pi = (k : ℝ) * (2 * Real.pi) + Real.pi := by ring
      rw [heq]
      have hper : Real.cos ((k : ℝ) * (2 * Real.pi) + Real.pi) = Real.cos Real.pi := by
        rw [add_comm]
        exact Real.cos_add_nat_mul_two_pi Real.pi k
      rw [hper, Real.cos_pi]
    have hderiv_g : HasDerivAt g 0 (z k) := by
      have hinv : HasDerivAt (fun x : ℝ ↦ x⁻¹) (-(z k ^ 2)⁻¹) (z k) := hasDerivAt_inv hzk_ne
      have hsin : HasDerivAt (fun x : ℝ ↦ Real.sin x⁻¹)
          (Real.cos (z k)⁻¹ * (-(z k ^ 2)⁻¹)) (z k) :=
        (Real.hasDerivAt_sin (z k)⁻¹).comp (z k) hinv
      have hsum : HasDerivAt g (-(z k ^ 2)⁻¹ + Real.cos (z k)⁻¹ * (-(z k ^ 2)⁻¹)) (z k) :=
        HasDerivAt.add hinv hsin
      have hzero : -(z k ^ 2)⁻¹ + Real.cos (z k)⁻¹ * (-(z k ^ 2)⁻¹) = 0 := by
        rw [hcos]; ring
      rwa [hzero] at hsum
    have hfderiv_g : HasFDerivAt g (0 : ℝ →L[ℝ] ℝ) (z k) := by
      simpa using hderiv_g.hasFDerivAt
    rw [mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hfderiv_g, sub_zero,
      mem_frechetSubdiff_charIndicator_iff_mem_frechetNormalCone,
      frechetNormalCone_eq_singleton_zero_of_mem_nhds (Ioi_mem_nhds (hz_pos k))]
    rfl
  have hliminf : Filter.liminf (fun k ↦ lazySlope F (z k)) atTop = 0 := by
    simp [hstat_k]
  have hnot_mem : (0 : ℝ →L[ℝ] ℝ) ∉ limitingSubdiff F 0 := by
    rw [limitingSubdiff_eq_empty_of_eq_top (hF_nonpos le_rfl)]
    exact Set.notMem_empty 0
  exact ⟨F, 0, z, hproper, hlsc, hz_lim, hFz_lim, hliminf, hnot_mem⟩

end SuffCriterionCounterexample

section HilbertStationary

/-- On a real Hilbert space `H`, for any extended-real functional `F` with convex epigraph,
`IsStationaryPoint F z` coincides with `0 ∈ TauCeti.subdifferential (innerₗ H) F z`. -/
theorem isStationaryPoint_iff_zero_mem_subdifferential {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {F : H → EReal} {z : H}
    (hconv : Convex ℝ {p : H × ℝ | F p.1 ≤ (p.2 : EReal)}) :
    IsStationaryPoint F z ↔ (0 : H) ∈ TauCeti.subdifferential (innerₗ H) F z := by
  rw [isStationaryPoint_iff, ← map_zero (InnerProductSpace.toDual ℝ H),
    toDual_mem_limitingSubdiff_iff_mem_subdifferential hconv]

end HilbertStationary

end Papers.arxiv_2302_07545

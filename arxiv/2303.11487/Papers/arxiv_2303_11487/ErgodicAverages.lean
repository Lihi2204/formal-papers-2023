module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, Dominik Kwietniak, Jian Li,
   Habibeh Pourmand, "On the properties of the mean orbital pseudo-metric", arXiv:2303.11487v1,
   https://arxiv.org/abs/2303.11487v1, DOI: https://doi.org/10.1016/j.jde.2022.02.019. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Topology.UniformSpace.Equicontinuity
public import Papers.arxiv_2303_11487.Defs

import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Birkhoff and Banach Ergodic Averages for $\bar{E}$-Continuous Systems

This module establishes the ergodic-average characterizations of $\bar{E}$-continuous topological
dynamical systems on compact metric Borel spaces under standard Lean axioms:

1. Weak* continuity of integration against probability measures and identification of Birkhoff
   ergodic averages at generic points with space integrals.
2. Uniform equicontinuity and uniform convergence of Birkhoff averages from uniform
   equicontinuity of empirical occupation probability measures together with continuous
   generic-point assignment.
3. Shift invariance of pointwise Birkhoff-average limits and deduction of uniform-in-offset
   Banach ergodic average convergence from uniform Birkhoff-average convergence.
4. Recovery of pointwise Birkhoff-average convergence from Banach ergodic average convergence.
5. Construction of a continuous $T$-invariant generic-point assignment $x \mapsto \mu(x)$ and the
   integral representation $f^*(x) = \int_X f \, \mathrm{d}\mu(x)$ from pointwise convergence of
   Birkhoff averages to continuous functions.

## Main declarations

* `Papers.arxiv_2303_11487.continuous_integral_probabilityMeasure`,
  `Papers.arxiv_2303_11487.tendsto_birkhoffAverage_integral_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint`.
* `Papers.arxiv_2303_11487.uniformEquicontinuous_birkhoffAverage_succ_of_occupationProbMeasure`,
  `Papers.arxiv_2303_11487.tendstoUniformly_birkhoffAverage_of_equicontinuous_of_isGenericPoint`,
  `Papers.arxiv_2303_11487.forall_exists_tendstoUniformly_birkhoffAverage_of_equicontinuous`.
* `Papers.arxiv_2303_11487.birkhoffAverage_limit_comp_iterate`,
  `Papers.arxiv_2303_11487.tendstoBanachAverage_of_tendstoUniformly_birkhoffAverage`,
  `Papers.arxiv_2303_11487.forall_exists_tendstoBanachAverage_of_tendstoUniformly`.
* `Papers.arxiv_2303_11487.tendsto_birkhoffAverage_of_tendstoBanachAverage`,
  `Papers.arxiv_2303_11487.forall_exists_tendsto_birkhoffAverage_of_tendstoBanachAverage`.
* `Papers.arxiv_2303_11487.exists_continuous_isGenericPoint_of_forall_tendsto_birkhoffAverage`.

## Source correspondence

* `main.tex` (`arXiv:2303.11487v1`, Section 4):
  * `\label{thm-Fbar-continuous}` (`\label{Fbar-equi-1A}` + `\label{Fbar-equi-4}` $\implies$
    `\label{Fbar-equi-7}`, lines 757–765):
    `uniformEquicontinuous_birkhoffAverage_succ_of_occupationProbMeasure`,
    `tendstoUniformly_birkhoffAverage_of_equicontinuous_of_isGenericPoint`,
    `forall_exists_tendstoUniformly_birkhoffAverage_of_equicontinuous`.
  * `\label{thm-Fbar-continuous}` (`\label{Fbar-equi-7}` $\implies$ `\label{Fbar-equi-6}`,
    lines 766–777):
    `Papers.arxiv_2303_11487.birkhoffAverage_limit_comp_iterate`,
    `Papers.arxiv_2303_11487.tendstoBanachAverage_of_tendstoUniformly_birkhoffAverage`,
    `Papers.arxiv_2303_11487.forall_exists_tendstoBanachAverage_of_tendstoUniformly`.
  * `\label{thm-Fbar-continuous}` (`\label{Fbar-equi-6}` $\implies$ `\label{Fbar-equi-5}`,
    line 780):
    `Papers.arxiv_2303_11487.tendsto_birkhoffAverage_of_tendstoBanachAverage`,
    `Papers.arxiv_2303_11487.forall_exists_tendsto_birkhoffAverage_of_tendstoBanachAverage`.
  * `\label{thm-Fbar-continuous}` (`\label{Fbar-equi-5}` $\implies$ `\label{Fbar-equi-4}` and
    integral formula $f^*(x) = \int_X f \, \mathrm{d}\mu(x)$, lines 668–671 and 793–795):
    `Papers.arxiv_2303_11487.exists_continuous_isGenericPoint_of_forall_tendsto_birkhoffAverage`,
    `Papers.arxiv_2303_11487.eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_11487

open Dynamics Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ENNReal

/-! ### 1. Weak* Continuity of Integration and Birkhoff Averages at Generic Points -/

section GenericPointIntegrals

/-- On a compact topological space with measurable open sets, integrating a continuous real-valued
observable `f : C(Y, ℝ)` against a probability measure is continuous on `ProbabilityMeasure Y`. -/
theorem continuous_integral_probabilityMeasure
    {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (f : C(Y, ℝ)) :
    Continuous (fun μ : ProbabilityMeasure Y ↦ ∫ z, f z ∂(μ : Measure Y)) := by
  simpa using ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact f)

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [CompactSpace X] in
private lemma integral_occupationProbMeasure_eq_birkhoffAverage_succ (T : X → X) (x : X) (n : ℕ)
    (f : C(X, ℝ)) :
    ∫ z, f z ∂(occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X) =
      birkhoffAverage ℝ T f (n + 1) x := by
  rw [coe_occupationProbMeasure]
  simpa using integral_occupationMeasure_orbit_eq_birkhoffAverage T id x (n + 1)
    f.continuous.stronglyMeasurable

/-- If `x : X` is generic for `μ : ProbabilityMeasure X` under `T : X → X`, then for every
continuous observable `f : C(X, ℝ)` the Birkhoff averages `birkhoffAverage ℝ T f n x` converge as
`n → ∞` to `∫ z, f z ∂μ`. -/
theorem tendsto_birkhoffAverage_integral_of_isGenericPoint {T : X → X} {x : X}
    {μ : ProbabilityMeasure X} (hx : IsGenericPoint T x μ) (f : C(X, ℝ)) :
    Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
  let fBdd : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  have hocc : Tendsto
      (fun n ↦ ∫ z, fBdd z ∂(occupationProbMeasure (fun j ↦ T^[j] x) n : Measure X))
      atTop (𝓝 (∫ z, fBdd z ∂(μ : Measure X))) :=
    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (isGenericPoint_iff.mp hx) fBdd
  have hsucc : Tendsto (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) atTop
      (𝓝 (∫ z, f z ∂(μ : Measure X))) := by
    refine hocc.congr fun n ↦ ?_
    exact integral_occupationProbMeasure_eq_birkhoffAverage_succ T x n f
  exact (tendsto_add_atTop_iff_nat 1).mp hsucc

/-- Uniqueness of the Birkhoff-average limit at a generic point: if `x` is generic for `μ` and
`birkhoffAverage ℝ T f n x → c` for `f : C(X, ℝ)`, then `c = ∫ z, f z ∂μ`. -/
theorem eq_integral_of_tendsto_birkhoffAverage_of_isGenericPoint
    {T : X → X} {x : X} {μ : ProbabilityMeasure X} (hx : IsGenericPoint T x μ)
    {f : C(X, ℝ)} {c : ℝ}
    (hlim : Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c)) :
    c = ∫ z, f z ∂(μ : Measure X) :=
  tendsto_nhds_unique hlim (tendsto_birkhoffAverage_integral_of_isGenericPoint hx f)

/-! ### 2. Empirical Measure Equicontinuity Implies Uniform Convergence of Birkhoff Averages -/

omit [MeasurableSpace X] [BorelSpace X] in
private lemma tendstoUniformly_of_uniformEquicontinuous_of_tendsto
    {F : ℕ → X → ℝ} (hF : UniformEquicontinuous F) {g : X → ℝ} (hg : Continuous g)
    (hpt : ∀ x : X, Tendsto (fun n ↦ F n x) atTop (𝓝 (g x))) :
    TendstoUniformly F g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨δ₁, hδ₁, hF_eq⟩ := Metric.uniformEquicontinuous_iff.mp hF (ε / 3) hε3
  obtain ⟨δ₂, hδ₂, hg_uc⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg) (ε / 3) hε3
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x δ)
    (fun _ ↦ Metric.isOpen_ball) (fun x _ ↦ Set.mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩)
  have hev : ∀ᶠ n in atTop, ∀ x ∈ s, dist (F n x) (g x) < ε / 3 :=
    (Filter.eventually_all_finset s).mpr fun x _ ↦ Metric.tendsto_nhds.mp (hpt x) (ε / 3) hε3
  filter_upwards [hev] with n hn y
  obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ y))
  rw [Metric.mem_ball] at hyx
  have hyx₁ : dist y x < δ₁ := hyx.trans_le (min_le_left _ _)
  have hyx₂ : dist y x < δ₂ := hyx.trans_le (min_le_right _ _)
  have h1 : dist (g y) (g x) < ε / 3 := hg_uc hyx₂
  have h2 : dist (g x) (F n x) < ε / 3 := by rw [dist_comm]; exact hn x hxs
  have h3 : dist (F n x) (F n y) < ε / 3 := by rw [dist_comm]; exact hF_eq y x hyx₁ n
  exact (dist_triangle4 (g y) (g x) (F n x) (F n y)).trans_lt (by linarith)

/-- Uniform equicontinuity of the empirical occupation probability measures (with respect to the
Lévy--Prokhorov metric) implies uniform equicontinuity of the non-degenerate Birkhoff averages
`(n, x) ↦ birkhoffAverage ℝ T f (n + 1) x` for every continuous observable `f : C(X, ℝ)`. -/
theorem uniformEquicontinuous_birkhoffAverage_succ_of_occupationProbMeasure
    {T : X → X}
    (hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)))
    (f : C(X, ℝ)) :
    UniformEquicontinuous (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f (n + 1) x) := by
  let _ : CompactSpace (LevyProkhorov (ProbabilityMeasure X)) :=
    LevyProkhorov.probabilityMeasureHomeomorph.compactSpace
  let I : LevyProkhorov (ProbabilityMeasure X) → ℝ :=
    fun p ↦ ∫ z, f z ∂(p.toMeasure : Measure X)
  have hI_cont : Continuous I :=
    (continuous_integral_probabilityMeasure f).comp
      LevyProkhorov.continuous_toMeasure_probabilityMeasure
  have hI_uc : UniformContinuous I := CompactSpace.uniformContinuous_of_continuous hI_cont
  rw [Metric.uniformEquicontinuous_iff]
  intro ε hε
  obtain ⟨η, hη, hI_mod⟩ := Metric.uniformContinuous_iff.mp hI_uc ε hε
  obtain ⟨δ, hδ, hequi_mod⟩ := Metric.uniformEquicontinuous_iff.mp hequi η hη
  refine ⟨δ, hδ, fun x y hxy n ↦ ?_⟩
  have hLP := hequi_mod x y hxy n
  have hval := hI_mod hLP
  simpa only [I, integral_occupationProbMeasure_eq_birkhoffAverage_succ] using hval

/-- Uniform equicontinuity of the empirical occupation probability measures combined with a
continuous generic-point assignment `μ : X → ProbabilityMeasure X` implies uniform convergence of
the Birkhoff averages `birkhoffAverage ℝ T f n` to `x ↦ ∫ z, f z ∂(μ x)` for every
`f : C(X, ℝ)`. -/
theorem tendstoUniformly_birkhoffAverage_of_equicontinuous_of_isGenericPoint
    {T : X → X}
    (hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)))
    {μ : X → ProbabilityMeasure X} (hμ_cont : Continuous μ)
    (hμ_gen : ∀ x : X, IsGenericPoint T x (μ x)) (f : C(X, ℝ)) :
    TendstoUniformly (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f n x)
      (fun x ↦ ∫ z, f z ∂(μ x : Measure X)) atTop := by
  have hg_cont : Continuous (fun x : X ↦ ∫ z, f z ∂(μ x : Measure X)) :=
    (continuous_integral_probabilityMeasure f).comp hμ_cont
  have hpt_succ : ∀ x : X,
      Tendsto (fun n ↦ birkhoffAverage ℝ T f (n + 1) x) atTop
        (𝓝 (∫ z, f z ∂(μ x : Measure X))) :=
    fun x ↦ (tendsto_add_atTop_iff_nat 1).mpr
      (tendsto_birkhoffAverage_integral_of_isGenericPoint (hμ_gen x) f)
  have hunif_succ := tendstoUniformly_of_uniformEquicontinuous_of_tendsto
    (uniformEquicontinuous_birkhoffAverage_succ_of_occupationProbMeasure hequi f) hg_cont hpt_succ
  rw [Metric.tendstoUniformly_iff] at hunif_succ ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hunif_succ ε hε)
  refine eventually_atTop.mpr ⟨N + 1, fun n hn x ↦ ?_⟩
  have h := hN (n - 1) (by omega) x
  rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h

/-- Uniform equicontinuity of the empirical occupation probability measures together with a
continuous generic-point map `μ : X → ProbabilityMeasure X` yields, for each `f : C(X, ℝ)`, a
continuous limit function `fStar : C(X, ℝ)` given by `fStar x = ∫ z, f z ∂(μ x)` to which the
Birkhoff averages converge uniformly on `X`. -/
theorem forall_exists_tendstoUniformly_birkhoffAverage_of_equicontinuous
    {T : X → X}
    (hequi : UniformEquicontinuous (fun (n : ℕ) (x : X) ↦
      LevyProkhorov.ofMeasure (occupationProbMeasure (fun j ↦ T^[j] x) n)))
    {μ : X → ProbabilityMeasure X} (hμ_cont : Continuous μ)
    (hμ_gen : ∀ x : X, IsGenericPoint T x (μ x)) (f : C(X, ℝ)) :
    ∃ fStar : C(X, ℝ),
      (∀ x : X, fStar x = ∫ z, f z ∂(μ x : Measure X)) ∧
      TendstoUniformly (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f n x) fStar atTop :=
  ⟨⟨fun x ↦ ∫ z, f z ∂(μ x : Measure X),
      (continuous_integral_probabilityMeasure f).comp hμ_cont⟩,
    fun _ ↦ rfl,
    tendstoUniformly_birkhoffAverage_of_equicontinuous_of_isGenericPoint hequi hμ_cont hμ_gen f⟩

end GenericPointIntegrals

/-! ### 3. Uniform Convergence of Birkhoff Averages Implies Banach Average Convergence -/

section UniformToBanach

private lemma birkhoffAverage_limit_step {Y : Type*} {T : Y → Y} {f : Y → ℝ} {g : Y → ℝ}
    (hlim : ∀ x : Y, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (g x))) (x : Y) :
    g (T x) = g x := by
  have hLHS : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 1) (T x)) atTop (𝓝 (g (T x))) :=
    (tendsto_add_atTop_iff_nat 1).mpr (hlim (T x))
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hrat : Tendsto (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        fun n : ℕ ↦ 1 + ((n + 1 : ℕ) : ℝ)⁻¹ := by
      ext n
      have hpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      push_cast
      field_simp [hpos]
      ring
    rw [heq]
    simpa using tendsto_const_nhds.add hinv
  have hB2 : Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 2) x) atTop (𝓝 (g x)) :=
    (tendsto_add_atTop_iff_nat 2).mpr (hlim x)
  have hRHS : Tendsto
      (fun n : ℕ ↦
        (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * birkhoffAverage ℝ T f (n + 2) x -
          ((n + 1 : ℕ) : ℝ)⁻¹ * f x)
      atTop (𝓝 (g x)) := by
    simpa using (hrat.mul hB2).sub (hinv.mul tendsto_const_nhds)
  have hid : (fun n : ℕ ↦ birkhoffAverage ℝ T f (n + 1) (T x)) =
      fun n : ℕ ↦
        (((n + 2 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ)) * birkhoffAverage ℝ T f (n + 2) x -
          ((n + 1 : ℕ) : ℝ)⁻¹ * f x := by
    ext n
    have h1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
    have h2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
    simp only [birkhoffAverage, smul_eq_mul]
    rw [show n + 2 = (n + 1) + 1 from rfl, birkhoffSum_succ_apply' T f (n + 1) x]
    field_simp [h1, h2]
    ring
  rw [hid] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

/-- Forward-orbit invariance of any global pointwise limit of Birkhoff averages: if
`birkhoffAverage ℝ T f n y → g y` for every `y : X`, then `g (T^[m] x) = g x` for all `m : ℕ`
and `x : X`. -/
theorem birkhoffAverage_limit_comp_iterate {X : Type*} [TopologicalSpace X]
    {T : X → X} {f : C(X, ℝ)} {g : X → ℝ}
    (hlim : ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (g x)))
    (m : ℕ) (x : X) :
    g (T^[m] x) = g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', birkhoffAverage_limit_step hlim (T^[m] x), ih]

/-- If the Birkhoff averages of `f : C(X, ℝ)` converge uniformly on `X` to `fStar : C(X, ℝ)`, then
for every `x : X` the Banach (uniform-in-offset) ergodic averages converge to `fStar x`. -/
theorem tendstoBanachAverage_of_tendstoUniformly_birkhoffAverage
    {X : Type*} [TopologicalSpace X] {T : X → X} {f fStar : C(X, ℝ)}
    (hunif : TendstoUniformly (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f n x) fStar atTop)
    (x : X) :
    TendstoBanachAverage T f x (fStar x) := by
  have hpt : ∀ y : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n y) atTop (𝓝 (fStar y)) :=
    fun y ↦ hunif.tendsto_at y
  have hinv : ∀ m : ℕ, fStar (T^[m] x) = fStar x :=
    fun m ↦ birkhoffAverage_limit_comp_iterate hpt m x
  rw [tendstoBanachAverage_iff]
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
  refine ⟨max L₀ 1, le_max_right L₀ 1, fun m n hmn ↦ ?_⟩
  have hL₀_le : L₀ ≤ n - m := (le_max_left L₀ 1).trans hmn
  have hmn_pos : 1 ≤ n - m := (le_max_right L₀ 1).trans hmn
  have hsum : (∑ k ∈ Finset.Ico m n, f (T^[k] x)) =
      birkhoffSum T f (n - m) (T^[m] x) := by
    rw [birkhoffSum]
    refine Finset.sum_bij (fun k _ ↦ k - m)
      (fun k hk ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [Finset.mem_Ico] at hk₁ hk₂; omega)
      (fun j hj ↦ ⟨j + m, by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega,
        by omega⟩)
      (fun k hk ↦ ?_)
    simp only [Finset.mem_Ico] at hk
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hk.1]
  have havg : ((n - m : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.Ico m n, f (T^[k] x)) =
      birkhoffAverage ℝ T f (n - m) (T^[m] x) := by
    rw [hsum, birkhoffAverage, smul_eq_mul]
  rw [havg, ← hinv m, ← Real.dist_eq, dist_comm]
  exact hL₀ (n - m) hL₀_le (T^[m] x)

/-- Quantified deduction from uniform convergence of Birkhoff averages for all continuous
observables to Banach ergodic average convergence for all continuous observables. -/
theorem forall_exists_tendstoBanachAverage_of_tendstoUniformly
    {X : Type*} [TopologicalSpace X] {T : X → X}
    (h : ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
      TendstoUniformly (fun (n : ℕ) (x : X) ↦ birkhoffAverage ℝ T f n x) fStar atTop) :
    ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ), ∀ x : X, TendstoBanachAverage T f x (fStar x) :=
  fun f ↦
    let ⟨fStar, hfStar⟩ := h f
    ⟨fStar, tendstoBanachAverage_of_tendstoUniformly_birkhoffAverage hfStar⟩

end UniformToBanach

/-! ### 4. Banach Average Convergence Implies Pointwise Birkhoff Convergence -/

section BanachToPointwise

/-- Uniform-in-offset Banach ergodic average convergence at `x` implies standard Birkhoff average
convergence at `x` (obtained by specializing the lower offset `m` to `0`). -/
theorem tendsto_birkhoffAverage_of_tendstoBanachAverage
    {Y : Type*} {T : Y → Y} {f : Y → ℝ} {x : Y} {c : ℝ}
    (h : TendstoBanachAverage T f x c) :
    Tendsto (fun n : ℕ ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, _, hL⟩ := tendstoBanachAverage_iff.mp h ε hε
  refine ⟨L, fun n hn ↦ ?_⟩
  have h0 := hL 0 n (by simpa using hn)
  simpa [Nat.Ico_zero_eq_range, birkhoffAverage, birkhoffSum, smul_eq_mul, Real.dist_eq] using h0

/-- Quantified deduction from Banach ergodic average convergence for all continuous observables to
pointwise Birkhoff average convergence for all continuous observables. -/
theorem forall_exists_tendsto_birkhoffAverage_of_tendstoBanachAverage
    {X : Type*} [TopologicalSpace X] {T : X → X}
    (h : ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ), ∀ x : X, TendstoBanachAverage T f x (fStar x)) :
    ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
      ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (fStar x)) :=
  fun f ↦
    let ⟨fStar, hfStar⟩ := h f
    ⟨fStar, fun x ↦ tendsto_birkhoffAverage_of_tendstoBanachAverage (hfStar x)⟩

end BanachToPointwise

/-! ### 5. Pointwise Birkhoff Convergence to Continuous Limits Implies Continuous Generic Map -/

section PointwiseToGenericMap

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- If `T : X → X` is continuous on a compact metric Borel space `X` and for every `f : C(X, ℝ)`
the Birkhoff averages `birkhoffAverage ℝ T f n` converge pointwise to a continuous function
`fStar : C(X, ℝ)`, then there exists a continuous map `μ : X → ProbabilityMeasure X` such that
every `μ x` is `T`-invariant and every `x : X` is generic for `μ x`. -/
theorem exists_continuous_isGenericPoint_of_forall_tendsto_birkhoffAverage
    {T : X → X} (hT : Continuous T)
    (hconv : ∀ f : C(X, ℝ), ∃ fStar : C(X, ℝ),
      ∀ x : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n x) atTop (𝓝 (fStar x))) :
    ∃ μ : X → ProbabilityMeasure X,
      (∀ x : X, MeasurePreserving T (μ x : Measure X) (μ x : Measure X)) ∧
      (∀ x : X, IsGenericPoint T x (μ x)) ∧
      Continuous μ := by
  let μ : X → ProbabilityMeasure X := fun x ↦ (distributionMeasures_nonempty T x).some
  have hμ_mem : ∀ x : X, μ x ∈ distributionMeasures T x :=
    fun x ↦ (distributionMeasures_nonempty T x).some_mem
  have h_int_eq : ∀ (f : C(X, ℝ)) (fStar : C(X, ℝ)),
      (∀ y : X, Tendsto (fun n ↦ birkhoffAverage ℝ T f n y) atTop (𝓝 (fStar y))) →
        ∀ x : X, ∫ z, f z ∂(μ x : Measure X) = fStar x := by
    intro f fStar hfStar x
    obtain ⟨φ, hφ, hφ_lim⟩ := mem_distributionMeasures_iff_exists_strictMono.mp (hμ_mem x)
    let fBdd : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
    have hint : Tendsto
        (fun k ↦ ∫ z, fBdd z ∂(occupationProbMeasure (fun j ↦ T^[j] x) (φ k) : Measure X))
        atTop (𝓝 (∫ z, fBdd z ∂(μ x : Measure X))) :=
      ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hφ_lim fBdd
    have hφ_succ : StrictMono (fun k ↦ φ k + 1) := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) 1
    have hbirk : Tendsto (fun k ↦ birkhoffAverage ℝ T f (φ k + 1) x) atTop (𝓝 (fStar x)) :=
      (hfStar x).comp hφ_succ.tendsto_atTop
    have heq :
        (fun k ↦ ∫ z, fBdd z ∂(occupationProbMeasure (fun j ↦ T^[j] x) (φ k) : Measure X)) =
          fun k ↦ birkhoffAverage ℝ T f (φ k + 1) x := by
      ext k
      exact integral_occupationProbMeasure_eq_birkhoffAverage_succ T x (φ k) f
    rw [heq] at hint
    exact tendsto_nhds_unique hint hbirk
  refine ⟨μ, fun x ↦ measurePreserving_of_mem_distributionMeasures hT (hμ_mem x),
    fun x ↦ ?_, ?_⟩
  · rw [isGenericPoint_iff, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    obtain ⟨fStar, hfStar⟩ := hconv g.toContinuousMap
    rw [show ∫ z, g z ∂(μ x : Measure X) = fStar x from h_int_eq g.toContinuousMap fStar hfStar x]
    have hsucc : Tendsto (fun n ↦ birkhoffAverage ℝ T g.toContinuousMap (n + 1) x) atTop
        (𝓝 (fStar x)) :=
      (tendsto_add_atTop_iff_nat 1).mpr (hfStar x)
    refine hsucc.congr fun n ↦ ?_
    exact (integral_occupationProbMeasure_eq_birkhoffAverage_succ T x n g.toContinuousMap).symm
  · rw [continuous_iff_continuousAt]
    intro x
    rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
    intro g
    obtain ⟨fStar, hfStar⟩ := hconv g.toContinuousMap
    have hfun : (fun y : X ↦ ∫ z, g z ∂(μ y : Measure X)) = fStar :=
      funext fun y ↦ h_int_eq g.toContinuousMap fStar hfStar y
    rw [hfun, show ∫ z, g z ∂(μ x : Measure X) = fStar x from
      h_int_eq g.toContinuousMap fStar hfStar x]
    exact fStar.continuous.tendsto x

end PointwiseToGenericMap

end Papers.arxiv_2303_11487

end

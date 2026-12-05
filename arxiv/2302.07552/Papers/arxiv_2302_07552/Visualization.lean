module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Basic

import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.PeriodicLp
import Mathlib.Tactic.Positivity

/-!
# Polar Coordinate and Concentric Dyadic Visualization of Periodic Splinets

This module formalizes the polar coordinate and concentric dyadic visualization maps for periodic
splines and periodic splinets from Section 4 of Nassar and Podgórski,
*Splinets 1.5.0 -- Periodic Splinets* (`arXiv:2302.07552v1`).

Given a collection of periodic functions on `[0, 1]` with minimum `m` and positive maximum `M > 0`,
the single-circle polar coordinate transformation maps each Cartesian point `(x, y)` in the
rectangular region `(0, 1] × [m, M]` to azimuth-radius coordinates
`(θ, r) = (2π x, exp ((log 2 / M) y))`. Under `0 < M`, this transformation is globally injective
with explicit inverse on `(0, ∞)` radii, maps `(0, 1] × [m, M]` bijectively onto
`(0, 2π] × [exp ((log 2 / M) m), 2] ⊆ (0, 2π] × (0, 2]`, and separates positive and negative
spline values outside and inside the unit circle `r = 1`. Normalized knot angles map a strictly
increasing knot sequence `ξ₀ < ξ₁ < ⋯ < ξ_{n+1}` onto `[0, 2π]` with arc-length increments
proportional to knot spacing and endpoint coincidence on `AddCircle (2π)` and under `(cos, sin)`.

For a dyadic splinet with `N = ⌈log (n / k) / log 2⌉` levels (`N` satisfying `n = k 2^N` in the
fully dyadic case), the level-`l` concentric polar visualization map shifts radii by `2(N - l)`:
`T_l(x, y) = (2π x, 2(N - l) + exp ((log 2 / M) y))`. For `0 < M`, each level `l` maps
`(0, 1] × [m, M]` into the half-open radial band `(2(N - l), 2(N - l) + 2]` centered around the
baseline circle `y = 0` of radius `2(N - l) + 1` (producing radii `5, 3, 1` for `N = 3`), and the
family `(l, p) ↦ T_l(p)` is jointly injective across all levels on `(0, 1] × [m, M]`.

## Main declarations

* `polarScale`, `polarScale_pos`: radial scaling exponent `log 2 / M`.
* `polarRectRegion`, `mem_polarRectRegion_iff`: rectangular domain `(0, 1] × [m, M]`.
* `polarVisMap`, `polarVisInv`, `polarVisEquiv`: single-circle polar visualization map
  `T(x, y) = (2π x, exp (a y))`, explicit inverse, and equivalence with `ℝ × (0, ∞)`.
* `polarVisMap_injective`, `polarVisMap_injOn_polarRectRegion`, `polarVisMap_bijOn_polarRectRegion`:
  global injectivity, regional injectivity, and exact image bijection for `0 < M`.
* `polarVisMap_graph_mem`, `polarVisMap_graph_mem_of_bdd`, `polarVisMap_graph_mem_finset`:
  sharp sector containment `(0, 2π] × [exp (polarScale M * m), 2]` and `sInf`/`sSup` and `Finset`
  realizations for `m = min_{i,x} B_i(x)`, `M = max_{i,x} B_i(x)`.
* `polarVisMap_periodicBSplineExtension_mem`, `dyadicPolarVisMap_periodicBSplineExtension_mem`:
  direct visualization bounds for `BSpline.periodicBSplineExtension` in `[1, 2]` and
  `[2(N - l) + 1, 2(N - l) + 2]`.
* `one_lt_polarVisMap_snd_iff`, `polarVisMap_snd_eq_one_iff`, `polarVisMap_snd_lt_one_iff`:
  unit-circle sign separation for `y > 0`, `y = 0`, `y < 0`.
* `knotAngle`, `knotAngle_zero`, `knotAngle_last`, `knotAngle_zero_coe_addCircle_eq_last`,
  `cos_sin_knotAngle_zero_eq_last`, `knotAngle_succ_sub`, `strictMonoOn_knotAngle`: normalized knot
  angular mapping, circle endpoint coincidence, and arc-length proportionality.
* `dyadicLevelFormula`, `dyadicLevelFormula_mul_two_pow`, `dyadicLevelFormula_le_iff`: dyadic
  pyramid level count `⌈log (n / k) / log 2⌉` and exact evaluation on fully dyadic dimensions
  `n = k 2^N`.
* `dyadicPolarVisMap`, `dyadicPolarVisMap_self_eq_polarVisMap`, `dyadicPolarVisMap_injective`:
  level-`l` concentric polar map `T_l` and per-level injectivity.
* `dyadicPolarVisMap_snd_zero`, `dyadicPolarVisMap_snd_zero_one`,
  `dyadicPolarVisMap_snd_zero_one_ne_one_add_two_mul`, `dyadicPolarVisMap_three_radii`: baseline
  circle radii `2(N - l) + 1`, disproof of the printed radius `1 + 2N` vs `2N - 1`, and `N = 3`
  radii `5, 3, 1`.
* `dyadicPolarVisMap_snd_mem_Ioc`, `dyadicPolarVisMap_snd_ne_of_ne`, `dyadicPolarVisMap_ne_of_ne`,
  `dyadicPolarVisMap_injOn_levels`: concentric band containment, strict cross-level disjointness,
  and joint multi-level injectivity.
* `exists_three_level_dyadic_periodicBSpline_visualization_witness`: `k = 4, N = 3, n = 32` witness
  using `BSpline.periodicBSplineExtension`.

## Source correspondence

`ARXIVPeriodic_Splinets.tex` (`arXiv:2302.07552v1`), Section 4
("Graphical visualization", lines 199–280):
* Single-circle rectangular domain and polar coordinate map `T` (Equation (5),
  lines 218–228, 246–248): `polarScale`, `polarRectRegion`, `polarVisMap`, `polarVisInv`,
  `polarVisEquiv`, `polarVisMap_graph_mem`, `polarVisMap_graph_mem_of_bdd`,
  `polarVisMap_graph_mem_finset`, `polarVisMap_periodicBSplineExtension_mem`.
* Knot wrapping onto the circle and arc-length proportionality (Section 4,
  lines 244–245): `knotAngle`, `knotAngle_eq_polarVisMap_fst`, `knotAngle_zero`, `knotAngle_last`,
  `knotAngle_zero_coe_addCircle_eq_last`, `cos_sin_knotAngle_zero_eq_last`, `knotAngle_succ_sub`,
  `strictMonoOn_knotAngle`.
* Dyadic pyramid level formula and concentric polar maps `T_l` (Section 4,
  lines 252–274): `dyadicLevelFormula`, `dyadicLevelFormula_mul_two_pow`,
  `dyadicLevelFormula_le_iff`, `dyadicPolarVisMap`, `dyadicPolarVisMap_self_eq_polarVisMap`,
  `dyadicPolarVisMap_injective`, `dyadicPolarVisMap_snd_zero`, `dyadicPolarVisMap_snd_zero_one`,
  `dyadicPolarVisMap_snd_zero_one_ne_one_add_two_mul`, `dyadicPolarVisMap_three_radii`,
  `dyadicPolarVisMap_snd_mem_Ioc`, `dyadicPolarVisMap_injOn_levels`,
  `dyadicPolarVisMap_periodicBSplineExtension_mem`.

## Formalization notes

* Section 4 (`ARXIVPeriodic_Splinets.tex:256`, `arXiv:2302.07552v1`): the text states
  that the lowest level (`l = 1`) is presented on a circle of baseline radius `1 + 2N`. Under
  the level-`l` formula `2(N - l) + 1`, `l = 1` gives radius `2N - 1` (e.g., `5` for `N = 3` as
  used at line 272). Disproved in `dyadicPolarVisMap_snd_zero_one_ne_one_add_two_mul` and repaired
  in `dyadicPolarVisMap_snd_zero_one`.
-/

@[expose] public section

namespace Papers.arxiv_2302_07552

/-! ### 1. Single-Circle Polar Coordinate Visualization Map `T` -/

/-- Radial scaling exponent `a = log 2 / M` normalizing the maximum spline value `M` to radius `2`
under `y ↦ exp (a y)`. -/
noncomputable def polarScale (M : ℝ) : ℝ :=
  Real.log 2 / M

/-- Definitional formula for `polarScale`. -/
theorem polarScale_def (M : ℝ) : polarScale M = Real.log 2 / M :=
  rfl

@[simp, grind =]
theorem polarScale_zero : polarScale 0 = 0 := by
  rw [polarScale_def, div_zero]

/-- For positive maximum `0 < M`, the radial scaling exponent `polarScale M = log 2 / M` is
strictly positive. -/
theorem polarScale_pos {M : ℝ} (hM : 0 < M) : 0 < polarScale M := by
  rw [polarScale_def]
  exact div_pos (Real.log_pos one_lt_two) hM

/-- For nonzero `M`, the radial scaling exponent `polarScale M` is nonzero. -/
theorem polarScale_ne_zero {M : ℝ} (hM : M ≠ 0) : polarScale M ≠ 0 := by
  rw [polarScale_def]
  exact div_ne_zero (Real.log_pos one_lt_two).ne' hM

/-- Multiplying `polarScale M` by a nonzero `M` recovers `log 2`. -/
theorem polarScale_mul_self {M : ℝ} (hM : M ≠ 0) : polarScale M * M = Real.log 2 := by
  rw [polarScale_def, div_mul_cancel₀ _ hM]

/-- Rectangular visualization region `(0, 1] × [m, M]` for periodic functions on `(0, 1]` taking
values in `[m, M]`. -/
def polarRectRegion (m M : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc m M}

/-- Definitional formula for `polarRectRegion`. -/
theorem polarRectRegion_def (m M : ℝ) :
    polarRectRegion m M = {p | p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc m M} :=
  rfl

@[simp, grind =]
theorem mem_polarRectRegion_iff {m M : ℝ} {p : ℝ × ℝ} :
    p ∈ polarRectRegion m M ↔ p.1 ∈ Set.Ioc 0 1 ∧ p.2 ∈ Set.Icc m M :=
  Iff.rfl

/-- The rectangular visualization region `(0, 1] × [m, M]` is nonempty if and only if `m ≤ M`. -/
theorem polarRectRegion_nonempty_iff {m M : ℝ} :
    (polarRectRegion m M).Nonempty ↔ m ≤ M := by
  constructor
  · rintro ⟨⟨x, y⟩, -, hy₁, hy₂⟩
    exact hy₁.trans hy₂
  · intro hmM
    exact ⟨(1, m), ⟨zero_lt_one, le_rfl⟩, le_rfl, hmM⟩

/-- Single-circle polar coordinate visualization map `T(x, y) = (2π x, exp ((log 2 / M) y))`
sending Cartesian coordinates `(x, y)` to azimuth-radius coordinates `(θ, r)`. -/
noncomputable def polarVisMap (M : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi * p.1, Real.exp (polarScale M * p.2))

/-- Definitional formula for `polarVisMap`. -/
theorem polarVisMap_def (M : ℝ) (p : ℝ × ℝ) :
    polarVisMap M p = (2 * Real.pi * p.1, Real.exp (polarScale M * p.2)) :=
  rfl

@[simp, grind =]
theorem polarVisMap_fst (M : ℝ) (p : ℝ × ℝ) :
    (polarVisMap M p).1 = 2 * Real.pi * p.1 :=
  rfl

@[simp, grind =]
theorem polarVisMap_snd (M : ℝ) (p : ℝ × ℝ) :
    (polarVisMap M p).2 = Real.exp (polarScale M * p.2) :=
  rfl

/-- Every point mapped by `polarVisMap` has strictly positive radius. -/
theorem polarVisMap_snd_pos (M : ℝ) (p : ℝ × ℝ) : 0 < (polarVisMap M p).2 :=
  Real.exp_pos _

/-- Explicit inverse `(θ, r) ↦ (θ / (2π), log r / polarScale M)` of `polarVisMap M` on positive
radii `r > 0`. -/
noncomputable def polarVisInv (M : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / (2 * Real.pi), Real.log q.2 / polarScale M)

/-- Definitional formula for `polarVisInv`. -/
theorem polarVisInv_def (M : ℝ) (q : ℝ × ℝ) :
    polarVisInv M q = (q.1 / (2 * Real.pi), Real.log q.2 / polarScale M) :=
  rfl

@[simp, grind =]
theorem polarVisInv_fst (M : ℝ) (q : ℝ × ℝ) :
    (polarVisInv M q).1 = q.1 / (2 * Real.pi) :=
  rfl

@[simp, grind =]
theorem polarVisInv_snd (M : ℝ) (q : ℝ × ℝ) :
    (polarVisInv M q).2 = Real.log q.2 / polarScale M :=
  rfl

private theorem two_pi_pos : 0 < 2 * Real.pi := by
  positivity

private theorem two_pi_ne_zero : 2 * Real.pi ≠ 0 :=
  two_pi_pos.ne'

/-- Left-inverse identity `polarVisInv M (polarVisMap M p) = p` for `0 < M`. -/
@[simp]
theorem polarVisInv_polarVisMap {M : ℝ} (hM : 0 < M) (p : ℝ × ℝ) :
    polarVisInv M (polarVisMap M p) = p := by
  have ha : polarScale M ≠ 0 := (polarScale_pos hM).ne'
  ext
  · simp [mul_div_cancel_left₀ _ two_pi_ne_zero]
  · simp [mul_div_cancel_left₀ _ ha]

/-- Right-inverse identity `polarVisMap M (polarVisInv M q) = q` on `q.2 > 0` for `0 < M`. -/
theorem polarVisMap_polarVisInv {M : ℝ} (hM : 0 < M) {q : ℝ × ℝ} (hq : 0 < q.2) :
    polarVisMap M (polarVisInv M q) = q := by
  have ha : polarScale M ≠ 0 := (polarScale_pos hM).ne'
  ext
  · simp [mul_div_cancel₀ _ two_pi_ne_zero]
  · simp [mul_div_cancel₀ _ ha, Real.exp_log hq]

/-- Bundled equivalence between Cartesian coordinates `ℝ × ℝ` and polar coordinates
`ℝ × Set.Ioi 0` induced by `polarVisMap M` and `polarVisInv M` for `0 < M`. -/
noncomputable def polarVisEquiv {M : ℝ} (hM : 0 < M) : (ℝ × ℝ) ≃ (ℝ × Set.Ioi (0 : ℝ)) where
  toFun p := ((polarVisMap M p).1, ⟨(polarVisMap M p).2, polarVisMap_snd_pos M p⟩)
  invFun q := polarVisInv M (q.1, q.2.1)
  left_inv p := polarVisInv_polarVisMap hM p
  right_inv q := by
    have h := polarVisMap_polarVisInv hM (q := (q.1, q.2.1)) q.2.2
    have h1 : (polarVisMap M (polarVisInv M (q.1, q.2.1))).1 = q.1 := by rw [h]
    have h2 : (polarVisMap M (polarVisInv M (q.1, q.2.1))).2 = q.2.1 := by rw [h]
    exact Prod.ext h1 (Subtype.ext h2)

@[simp]
theorem polarVisEquiv_apply_fst {M : ℝ} (hM : 0 < M) (p : ℝ × ℝ) :
    (polarVisEquiv hM p).1 = (polarVisMap M p).1 :=
  rfl

@[simp]
theorem polarVisEquiv_apply_snd {M : ℝ} (hM : 0 < M) (p : ℝ × ℝ) :
    ((polarVisEquiv hM p).2 : ℝ) = (polarVisMap M p).2 :=
  rfl

@[simp]
theorem polarVisEquiv_symm_apply {M : ℝ} (hM : 0 < M) (q : ℝ × Set.Ioi (0 : ℝ)) :
    (polarVisEquiv hM).symm q = polarVisInv M (q.1, q.2.1) :=
  rfl

/-- For `0 < M`, the polar visualization map `polarVisMap M` is globally injective on `ℝ × ℝ`. -/
theorem polarVisMap_injective {M : ℝ} (hM : 0 < M) :
    Function.Injective (polarVisMap M) := by
  intro p₁ p₂ hp
  have h := congrArg (polarVisInv M) hp
  rwa [polarVisInv_polarVisMap hM, polarVisInv_polarVisMap hM] at h

/-- For `0 < M`, `polarVisMap M` is injective on `polarRectRegion m M`. -/
theorem polarVisMap_injOn_polarRectRegion {m M : ℝ} (hM : 0 < M) :
    Set.InjOn (polarVisMap M) (polarRectRegion m M) :=
  (polarVisMap_injective hM).injOn

/-- Global bijection of `polarVisMap M` from `ℝ × ℝ` onto `ℝ × (0, ∞)` for `0 < M`. -/
theorem polarVisMap_bijOn_univ_prod_Ioi {M : ℝ} (hM : 0 < M) :
    Set.BijOn (polarVisMap M) Set.univ (Set.univ ×ˢ Set.Ioi 0) := by
  refine ⟨fun p _ ↦ ⟨ trivial, polarVisMap_snd_pos M p ⟩, (polarVisMap_injective hM).injOn, ?_⟩
  rintro q ⟨-, hq⟩
  exact ⟨polarVisInv M q, trivial, polarVisMap_polarVisInv hM hq⟩

/-- Every point `p ∈ polarRectRegion m M` maps to an azimuth in `(0, 2π]`. -/
theorem polarVisMap_fst_mem_Ioc {m M : ℝ} {p : ℝ × ℝ} (hp : p ∈ polarRectRegion m M) :
    (polarVisMap M p).1 ∈ Set.Ioc 0 (2 * Real.pi) := by
  rcases hp with ⟨⟨hx₀, hx₁⟩, -⟩
  refine ⟨mul_pos two_pi_pos hx₀, ?_⟩
  simpa only [polarVisMap_fst, mul_one] using mul_le_mul_of_nonneg_left hx₁ two_pi_pos.le

/-- At the upper boundary `y = M > 0`, the polar radius attains its maximum value `2`. -/
theorem polarVisMap_snd_top {M : ℝ} (hM : 0 < M) (x : ℝ) :
    (polarVisMap M (x, M)).2 = 2 := by
  rw [polarVisMap_snd, polarScale_mul_self hM.ne', Real.exp_log zero_lt_two]

/-- On `polarRectRegion m M` with `0 < M`, the polar radius is bounded below by
`exp (polarScale M * m)`. -/
theorem exp_polarScale_mul_le_polarVisMap_snd {m M : ℝ} (hM : 0 < M) {p : ℝ × ℝ}
    (hp : p ∈ polarRectRegion m M) :
    Real.exp (polarScale M * m) ≤ (polarVisMap M p).2 := by
  rw [polarVisMap_snd]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2.1 (polarScale_pos hM).le)

/-- For `0 < M` and `p ∈ polarRectRegion m M`, the polar radius lies in `(0, 2]`. -/
theorem polarVisMap_snd_mem_Ioc {m M : ℝ} (hM : 0 < M) {p : ℝ × ℝ}
    (hp : p ∈ polarRectRegion m M) :
    (polarVisMap M p).2 ∈ Set.Ioc 0 2 := by
  refine ⟨polarVisMap_snd_pos M p, ?_⟩
  calc
    (polarVisMap M p).2 = Real.exp (polarScale M * p.2) := rfl
    _ ≤ Real.exp (polarScale M * M) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp.2.2 (polarScale_pos hM).le)
    _ = 2 := polarVisMap_snd_top hM p.1

/-- For `0 < M`, `polarVisMap M` maps `polarRectRegion m M` into `(0, 2π] × (0, 2]`. -/
theorem polarVisMap_mem_Ioc_prod_Ioc {m M : ℝ} (hM : 0 < M) {p : ℝ × ℝ}
    (hp : p ∈ polarRectRegion m M) :
    polarVisMap M p ∈ Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Ioc 0 2 :=
  ⟨polarVisMap_fst_mem_Ioc hp, polarVisMap_snd_mem_Ioc hM hp⟩

/-- For `0 < M`, `polarVisMap M` maps `polarRectRegion m M` bijectively onto the exact polar
sector `(0, 2π] × [exp (polarScale M * m), 2]`. -/
theorem polarVisMap_bijOn_polarRectRegion {m M : ℝ} (hM : 0 < M) :
    Set.BijOn (polarVisMap M) (polarRectRegion m M)
      (Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc (Real.exp (polarScale M * m)) 2) := by
  have ha : 0 < polarScale M := polarScale_pos hM
  refine ⟨?_, polarVisMap_injOn_polarRectRegion hM, ?_⟩
  · intro p hp
    exact ⟨polarVisMap_fst_mem_Ioc hp,
      exp_polarScale_mul_le_polarVisMap_snd hM hp, (polarVisMap_snd_mem_Ioc hM hp).2⟩
  · rintro ⟨θ, r⟩ ⟨⟨hθ₀, hθ₁⟩, hr₁, hr₂⟩
    have hr_pos : 0 < r := (Real.exp_pos _).trans_le hr₁
    refine ⟨polarVisInv M (θ, r), ⟨⟨?_, ?_⟩, ?_, ?_⟩, polarVisMap_polarVisInv hM hr_pos⟩
    · exact div_pos hθ₀ two_pi_pos
    · exact (div_le_one two_pi_pos).mpr hθ₁
    · rw [polarVisInv_snd, le_div_iff₀' ha, ← Real.log_exp (polarScale M * m)]
      exact Real.log_le_log (Real.exp_pos _) hr₁
    · rw [polarVisInv_snd, div_le_iff₀' ha, polarScale_mul_self hM.ne']
      exact Real.log_le_log hr_pos hr₂

/-- At `y = 0`, the polar visualization map places `(x, 0)` on the unit circle `r = 1`. -/
theorem polarVisMap_snd_zero (M x : ℝ) : (polarVisMap M (x, 0)).2 = 1 := by
  simp

/-- Unit-circle sign separation (outside): for `0 < M`, the polar radius exceeds `1` if and only
if `0 < y`. -/
theorem one_lt_polarVisMap_snd_iff {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    1 < (polarVisMap M (x, y)).2 ↔ 0 < y := by
  rw [polarVisMap_snd, Real.one_lt_exp_iff, mul_pos_iff_of_pos_left (polarScale_pos hM)]

/-- Unit-circle sign separation (on the circle): for `0 < M`, the polar radius equals `1` if and
only if `y = 0`. -/
theorem polarVisMap_snd_eq_one_iff {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    (polarVisMap M (x, y)).2 = 1 ↔ y = 0 := by
  rw [polarVisMap_snd, Real.exp_eq_one_iff, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (polarScale_pos hM).ne', fun hy ↦ Or.inr hy⟩

/-- Unit-circle sign separation (inside): for `0 < M`, the polar radius is strictly less than `1`
if and only if `y < 0`. -/
theorem polarVisMap_snd_lt_one_iff {M : ℝ} (hM : 0 < M) (x y : ℝ) :
    (polarVisMap M (x, y)).2 < 1 ↔ y < 0 := by
  have ha : 0 < polarScale M := polarScale_pos hM
  rw [polarVisMap_snd, Real.exp_lt_one_iff]
  exact ⟨fun h ↦ neg_of_mul_neg_right h ha.le, fun hy ↦ mul_neg_of_pos_of_neg ha hy⟩

/-- For any family of functions `B : ι → ℝ → ℝ` bounded at `(i, x)` by `m ≤ B i x ≤ M` with
`0 < M` and `x ∈ (0, 1]`, the transformed graph point `polarVisMap M (x, B i x)` lies in the
sharp polar sector `(0, 2π] × [exp (polarScale M * m), 2]`. -/
theorem polarVisMap_graph_mem {ι : Type*} {B : ι → ℝ → ℝ} (m : ℝ) {M : ℝ} (hM : 0 < M)
    {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 1) (hm : m ≤ B i x) (hB : B i x ≤ M) :
    polarVisMap M (x, B i x) ∈
      Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc (Real.exp (polarScale M * m)) 2 :=
  (polarVisMap_bijOn_polarRectRegion hM).mapsTo ⟨hx, hm, hB⟩

/-- Realization of the Section 4 rectangular-to-polar sector containment with explicit `sInf` and
`sSup` bounds `m = sInf S` and `M = sSup S` over the value range
`S = {B i x | i : ι, x ∈ Set.Ioc 0 1}`. -/
theorem polarVisMap_graph_mem_of_bdd {ι : Type*} {B : ι → ℝ → ℝ}
    (hbdd_below : BddBelow {y | ∃ i : ι, ∃ x ∈ Set.Ioc (0 : ℝ) 1, B i x = y})
    (hbdd_above : BddAbove {y | ∃ i : ι, ∃ x ∈ Set.Ioc (0 : ℝ) 1, B i x = y})
    (hM : 0 < sSup {y | ∃ i : ι, ∃ x ∈ Set.Ioc (0 : ℝ) 1, B i x = y})
    {i : ι} {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    let S : Set ℝ := {y | ∃ j : ι, ∃ t ∈ Set.Ioc (0 : ℝ) 1, B j t = y}
    polarVisMap (sSup S) (x, B i x) ∈
      Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc (Real.exp (polarScale (sSup S) * sInf S)) 2 := by
  intro S
  have hmem : B i x ∈ S := ⟨i, x, hx, rfl⟩
  exact polarVisMap_graph_mem (sInf S) hM hx (csInf_le hbdd_below hmem) (le_csSup hbdd_above hmem)

/-- Finite-family realization of the Section 4 rectangular-to-polar sector containment with
`m = (s ×ˢ t).inf' ... (fun p ↦ B p.1 p.2)` and `M = (s ×ˢ t).sup' ... (fun p ↦ B p.1 p.2)`
over finite nonempty index and sample sets `s : Finset ι` and `t : Finset ℝ`. -/
theorem polarVisMap_graph_mem_finset {ι : Type*} {B : ι → ℝ → ℝ}
    {s : Finset ι} {t : Finset ℝ} (hs : s.Nonempty) (ht : t.Nonempty)
    (ht_dom : ∀ x ∈ t, x ∈ Set.Ioc (0 : ℝ) 1)
    (hM : 0 < (s ×ˢ t).sup' (hs.product ht) (fun p ↦ B p.1 p.2))
    {i : ι} {x : ℝ} (hi : i ∈ s) (hx : x ∈ t) :
    let m : ℝ := (s ×ˢ t).inf' (hs.product ht) (fun p ↦ B p.1 p.2)
    let M : ℝ := (s ×ˢ t).sup' (hs.product ht) (fun p ↦ B p.1 p.2)
    polarVisMap M (x, B i x) ∈
      Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc (Real.exp (polarScale M * m)) 2 := by
  intro m M
  have hpair : (i, x) ∈ s ×ˢ t := Finset.mem_product.mpr ⟨hi, hx⟩
  exact polarVisMap_graph_mem m hM (ht_dom x hx)
    (Finset.inf'_le (fun p : ι × ℝ ↦ B p.1 p.2) hpair)
    (Finset.le_sup' (fun p : ι × ℝ ↦ B p.1 p.2) hpair)

/-- Direct connection to `BSpline.periodicBSplineExtension`: for a strictly increasing knot sequence
on `[0, 1]` (`ξ 0 = 0`, `ξ (n + 1) = 1`) and `k ≤ n + 1`, every periodic B-spline value
`BSpline.periodicBSplineExtension ξ n k i x` for `x ∈ (0, 1]` lies in `[0, 1]`, so under
`polarVisMap 1` its radius is at least `1` and its image lies in `(0, 2π] × [1, 2]`. -/
theorem polarVisMap_periodicBSplineExtension_mem {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    1 ≤ (polarVisMap 1 (x, BSpline.periodicBSplineExtension ξ n k i x)).2 ∧
      polarVisMap 1 (x, BSpline.periodicBSplineExtension ξ n k i x) ∈
        Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc 1 2 := by
  obtain ⟨h0, h1⟩ := BSpline.periodicBSplineExtension_mem_Icc_zero_one hkn hξ i x
  have hmem := polarVisMap_graph_mem 0 zero_lt_one hx h0 h1
  rw [mul_zero, Real.exp_zero] at hmem
  exact ⟨hmem.2.1, hmem⟩

/-! ### 2. Normalized Knot Angles, Circle Wrapping, and Arc-Length Proportionality -/

/-- Normalized angular position `θ_j = 2π (ξ_j - ξ_0) / (ξ_{n+1} - ξ_0)` of knot `ξ_j` along a
knot sequence `ξ₀, …, ξ_{n+1}` wrapped onto a circle of circumference `2π`. -/
noncomputable def knotAngle (ξ : ℕ → ℝ) (n j : ℕ) : ℝ :=
  2 * Real.pi * ((ξ j - ξ 0) / (ξ (n + 1) - ξ 0))

/-- Definitional formula for `knotAngle`. -/
theorem knotAngle_def (ξ : ℕ → ℝ) (n j : ℕ) :
    knotAngle ξ n j = 2 * Real.pi * ((ξ j - ξ 0) / (ξ (n + 1) - ξ 0)) :=
  rfl

/-- When the knot interval is `[0, 1]` (`ξ 0 = 0` and `ξ (n + 1) = 1`), `knotAngle ξ n j` agrees
with the azimuth component `(polarVisMap M (ξ j, y)).1 = 2π ξ_j`. -/
theorem knotAngle_eq_polarVisMap_fst {ξ : ℕ → ℝ} {n : ℕ} (h0 : ξ 0 = 0) (hn : ξ (n + 1) = 1)
    (M : ℝ) (j : ℕ) (y : ℝ) :
    knotAngle ξ n j = (polarVisMap M (ξ j, y)).1 := by
  rw [knotAngle_def, polarVisMap_fst, h0, hn, sub_zero, sub_zero, div_one]

/-- The initial knot `ξ₀` always maps to angle `θ₀ = 0`. -/
@[simp, grind =]
theorem knotAngle_zero (ξ : ℕ → ℝ) (n : ℕ) : knotAngle ξ n 0 = 0 := by
  rw [knotAngle_def, sub_self, zero_div, mul_zero]

/-- When `ξ 0 < ξ (n + 1)`, the terminal knot `ξ_{n+1}` maps to angle `θ_{n+1} = 2π`. -/
theorem knotAngle_last {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1)) :
    knotAngle ξ n (n + 1) = 2 * Real.pi := by
  have hsub : ξ (n + 1) - ξ 0 ≠ 0 := sub_ne_zero.mpr hξ.ne'
  rw [knotAngle_def, div_self hsub, mul_one]

/-- Endpoint coincidence on the additive circle `AddCircle (2π)`: when `ξ 0 < ξ (n + 1)`, the
initial angle `knotAngle ξ n 0 = 0` and terminal angle `knotAngle ξ n (n + 1) = 2π` represent the
same point in `AddCircle (2π)`. -/
theorem knotAngle_zero_coe_addCircle_eq_last {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1)) :
    ((knotAngle ξ n 0 : ℝ) : AddCircle (2 * Real.pi)) =
      ((knotAngle ξ n (n + 1) : ℝ) : AddCircle (2 * Real.pi)) := by
  rw [knotAngle_zero, knotAngle_last hξ, AddCircle.coe_zero, AddCircle.coe_period]

/-- Endpoint coincidence on the Euclidean unit circle: when `ξ 0 < ξ (n + 1)`, the initial and
terminal knot angles map to the same point `(1, 0)` under `(cos, sin)`. -/
theorem cos_sin_knotAngle_zero_eq_last {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1)) :
    (Real.cos (knotAngle ξ n 0), Real.sin (knotAngle ξ n 0)) =
      (Real.cos (knotAngle ξ n (n + 1)), Real.sin (knotAngle ξ n (n + 1))) := by
  rw [knotAngle_zero, knotAngle_last hξ, Real.cos_zero, Real.sin_zero,
    Real.cos_two_pi, Real.sin_two_pi]

/-- Difference of knot angles between arbitrary indices `i` and `j`: angular separation is
proportional to interval distance with proportionality constant `2π / (ξ_{n+1} - ξ_0)`. -/
theorem knotAngle_sub (ξ : ℕ → ℝ) (n i j : ℕ) :
    knotAngle ξ n i - knotAngle ξ n j =
      (2 * Real.pi / (ξ (n + 1) - ξ 0)) * (ξ i - ξ j) := by
  rw [knotAngle_def, knotAngle_def]
  ring

/-- Arc-length proportionality between neighboring knots: the angular arc increment
`θ_{j+1} - θ_j` on the unit circle equals `(2π / (ξ_{n+1} - ξ_0)) * (ξ_{j+1} - ξ_j)`. -/
theorem knotAngle_succ_sub (ξ : ℕ → ℝ) (n j : ℕ) :
    knotAngle ξ n (j + 1) - knotAngle ξ n j =
      (2 * Real.pi / (ξ (n + 1) - ξ 0)) * (ξ (j + 1) - ξ j) :=
  knotAngle_sub ξ n (j + 1) j

/-- Constant ratio of arc length to knot spacing for any distinct neighboring knots
`ξ_j ≠ ξ_{j+1}`. -/
theorem knotAngle_succ_sub_div {ξ : ℕ → ℝ} (n : ℕ) {j : ℕ} (hj : ξ j ≠ ξ (j + 1)) :
    (knotAngle ξ n (j + 1) - knotAngle ξ n j) / (ξ (j + 1) - ξ j) =
      2 * Real.pi / (ξ (n + 1) - ξ 0) := by
  rw [knotAngle_succ_sub, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hj.symm)]

/-- If the knot sequence `ξ` is strictly increasing on `{0, …, n + 1}`, then `knotAngle ξ n` is
strictly increasing on `{0, …, n + 1}`. -/
theorem strictMonoOn_knotAngle {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    StrictMonoOn (knotAngle ξ n) (Set.Iic (n + 1)) := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  have hscale : 0 < 2 * Real.pi / (ξ (n + 1) - ξ 0) :=
    div_pos two_pi_pos (sub_pos.mpr h0n)
  intro i hi j hj hij
  rw [← sub_pos, knotAngle_sub]
  exact mul_pos hscale (sub_pos.mpr (hξ hi hj hij))

/-- Under `ξ 0 < ξ (n + 1)`, strict monotonicity of `knotAngle ξ n` on `{0, …, n + 1}` is
equivalent to strict monotonicity of `ξ` on `{0, …, n + 1}`. -/
theorem strictMonoOn_knotAngle_iff {ξ : ℕ → ℝ} {n : ℕ} (h0n : ξ 0 < ξ (n + 1)) :
    StrictMonoOn (knotAngle ξ n) (Set.Iic (n + 1)) ↔
      StrictMonoOn ξ (Set.Iic (n + 1)) := by
  refine ⟨?_, strictMonoOn_knotAngle⟩
  have hscale : 0 < 2 * Real.pi / (ξ (n + 1) - ξ 0) :=
    div_pos two_pi_pos (sub_pos.mpr h0n)
  intro hθ i hi j hj hij
  have hpos : 0 < knotAngle ξ n j - knotAngle ξ n i := sub_pos.mpr (hθ hi hj hij)
  rw [knotAngle_sub, mul_pos_iff_of_pos_left hscale, sub_pos] at hpos
  exact hpos

/-- For a strictly increasing knot sequence on `{0, …, n + 1}`, every knot `ξ_j` with
`1 ≤ j ≤ n + 1` maps into `(0, 2π]`. -/
theorem knotAngle_mem_Ioc {ξ : ℕ → ℝ} {n j : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hj₀ : 1 ≤ j) (hjn : j ≤ n + 1) :
    knotAngle ξ n j ∈ Set.Ioc 0 (2 * Real.pi) := by
  have hmono := strictMonoOn_knotAngle hξ
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  refine ⟨?_, ?_⟩
  · simpa only [knotAngle_zero] using
      hmono (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr hjn) hj₀
  · rw [← knotAngle_last h0n]
    rcases eq_or_lt_of_le hjn with rfl | hlt
    · exact le_rfl
    · exact (hmono (Set.mem_Iic.mpr hjn) (Set.mem_Iic.mpr le_rfl) hlt).le

/-! ### 3. Dyadic Pyramid Level Count and Concentric Polar Maps `T_l` -/

/-- Number of levels `N = ⌈log (n / k) / log 2⌉₊` in the dyadic pyramid for splines of order `k`
over `n` knots. -/
noncomputable def dyadicLevelFormula (n k : ℕ) : ℕ :=
  ⌈Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2⌉₊

/-- Definitional formula for `dyadicLevelFormula`. -/
theorem dyadicLevelFormula_def (n k : ℕ) :
    dyadicLevelFormula n k = ⌈Real.log ((n : ℝ) / (k : ℝ)) / Real.log 2⌉₊ :=
  rfl

/-- Exact evaluation of `dyadicLevelFormula` in the fully dyadic case `n = k * 2 ^ N` for spline
order `1 ≤ k`. -/
theorem dyadicLevelFormula_mul_two_pow {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    dyadicLevelFormula (k * 2 ^ N) k = N := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [dyadicLevelFormula_def]
  push_cast
  rw [mul_div_cancel_left₀ _ hk_pos.ne', Real.log_pow, mul_div_cancel_right₀ _ hlog2,
    Nat.ceil_natCast]

/-- Ceiling characterization of `dyadicLevelFormula`: for `1 ≤ k` and `1 ≤ n`,
`dyadicLevelFormula n k ≤ N` holds if and only if `n ≤ k * 2 ^ N`. -/
theorem dyadicLevelFormula_le_iff {n k N : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    dyadicLevelFormula n k ≤ N ↔ n ≤ k * 2 ^ N := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [dyadicLevelFormula_def, Nat.ceil_le, div_le_iff₀ hlog2_pos, ← Real.log_pow,
    Real.log_le_log_iff (div_pos hn_pos hk_pos) (by positivity), div_le_iff₀ hk_pos,
    mul_comm ((2 : ℝ) ^ N) (k : ℝ)]
  exact_mod_cast Iff.rfl

/-- For `1 ≤ k` and `1 ≤ n`, `n` is bounded by `k * 2 ^ dyadicLevelFormula n k`. -/
theorem le_mul_two_pow_dyadicLevelFormula {n k : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    n ≤ k * 2 ^ dyadicLevelFormula n k :=
  (dyadicLevelFormula_le_iff hk hn).mp le_rfl

/-- Level-`l` concentric polar visualization map
`T_l(x, y) = (2π x, 2(N - l) + exp ((log 2 / M) y))` placing dyadic splinet level `l` on a
concentric circle of baseline radius `2(N - l) + 1`. -/
noncomputable def dyadicPolarVisMap (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * Real.pi * p.1, 2 * ((N : ℝ) - (l : ℝ)) + Real.exp (polarScale M * p.2))

/-- Definitional formula for `dyadicPolarVisMap`. -/
theorem dyadicPolarVisMap_def (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) :
    dyadicPolarVisMap M N l p =
      (2 * Real.pi * p.1, 2 * ((N : ℝ) - (l : ℝ)) + Real.exp (polarScale M * p.2)) :=
  rfl

@[simp, grind =]
theorem dyadicPolarVisMap_fst (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) :
    (dyadicPolarVisMap M N l p).1 = 2 * Real.pi * p.1 :=
  rfl

@[simp, grind =]
theorem dyadicPolarVisMap_snd (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) :
    (dyadicPolarVisMap M N l p).2 = 2 * ((N : ℝ) - (l : ℝ)) + Real.exp (polarScale M * p.2) :=
  rfl

/-- The radius of `dyadicPolarVisMap M N l p` shifts `(polarVisMap M p).2` radially by
`2(N - l)`. -/
theorem dyadicPolarVisMap_snd_eq_add_polarVisMap_snd (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) :
    (dyadicPolarVisMap M N l p).2 = 2 * ((N : ℝ) - (l : ℝ)) + (polarVisMap M p).2 :=
  rfl

/-- At the innermost level `l = N`, `dyadicPolarVisMap M N N` coincides with the single-circle
map `polarVisMap M`. -/
@[simp, grind =]
theorem dyadicPolarVisMap_self_apply (M : ℝ) (N : ℕ) (p : ℝ × ℝ) :
    dyadicPolarVisMap M N N p = polarVisMap M p := by
  ext <;> simp

/-- Equality of functions `dyadicPolarVisMap M N N = polarVisMap M` at the top level `l = N`. -/
theorem dyadicPolarVisMap_self_eq_polarVisMap (M : ℝ) (N : ℕ) :
    dyadicPolarVisMap M N N = polarVisMap M := by
  funext p
  exact dyadicPolarVisMap_self_apply M N p

/-- Explicit per-level inverse of `dyadicPolarVisMap M N l` on radii `r > 2(N - l)`. -/
noncomputable def dyadicPolarVisInv (M : ℝ) (N l : ℕ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 / (2 * Real.pi), Real.log (q.2 - 2 * ((N : ℝ) - (l : ℝ))) / polarScale M)

/-- Definitional formula for `dyadicPolarVisInv`. -/
theorem dyadicPolarVisInv_def (M : ℝ) (N l : ℕ) (q : ℝ × ℝ) :
    dyadicPolarVisInv M N l q =
      (q.1 / (2 * Real.pi), Real.log (q.2 - 2 * ((N : ℝ) - (l : ℝ))) / polarScale M) :=
  rfl

@[simp, grind =]
theorem dyadicPolarVisInv_fst (M : ℝ) (N l : ℕ) (q : ℝ × ℝ) :
    (dyadicPolarVisInv M N l q).1 = q.1 / (2 * Real.pi) :=
  rfl

@[simp, grind =]
theorem dyadicPolarVisInv_snd (M : ℝ) (N l : ℕ) (q : ℝ × ℝ) :
    (dyadicPolarVisInv M N l q).2 =
      Real.log (q.2 - 2 * ((N : ℝ) - (l : ℝ))) / polarScale M :=
  rfl

@[simp]
theorem dyadicPolarVisInv_dyadicPolarVisMap {M : ℝ} (hM : 0 < M) (N l : ℕ) (p : ℝ × ℝ) :
    dyadicPolarVisInv M N l (dyadicPolarVisMap M N l p) = p := by
  have ha : polarScale M ≠ 0 := (polarScale_pos hM).ne'
  ext
  · simp [mul_div_cancel_left₀ _ two_pi_ne_zero]
  · simp [mul_div_cancel_left₀ _ ha]

/-- Per-level right-inverse identity `dyadicPolarVisMap M N l (dyadicPolarVisInv M N l q) = q` on
radii `q.2 > 2(N - l)` for `0 < M`. -/
theorem dyadicPolarVisMap_dyadicPolarVisInv {M : ℝ} (hM : 0 < M) (N l : ℕ) {q : ℝ × ℝ}
    (hq : 2 * ((N : ℝ) - (l : ℝ)) < q.2) :
    dyadicPolarVisMap M N l (dyadicPolarVisInv M N l q) = q := by
  have ha : polarScale M ≠ 0 := (polarScale_pos hM).ne'
  have hsub : 0 < q.2 - 2 * ((N : ℝ) - (l : ℝ)) := sub_pos.mpr hq
  ext
  · simp [mul_div_cancel₀ _ two_pi_ne_zero]
  · simp [mul_div_cancel₀ _ ha, Real.exp_log hsub]

/-- Per-level injectivity: for `0 < M`, each concentric visualization map `dyadicPolarVisMap M N l`
is globally injective on `ℝ × ℝ`. -/
theorem dyadicPolarVisMap_injective {M : ℝ} (hM : 0 < M) (N l : ℕ) :
    Function.Injective (dyadicPolarVisMap M N l) := by
  intro p₁ p₂ hp
  have h := congrArg (dyadicPolarVisInv M N l) hp
  rwa [dyadicPolarVisInv_dyadicPolarVisMap hM, dyadicPolarVisInv_dyadicPolarVisMap hM] at h

/-- For `0 < M`, `dyadicPolarVisMap M N l` is injective on `polarRectRegion m M`. -/
theorem dyadicPolarVisMap_injOn_polarRectRegion {m M : ℝ} (hM : 0 < M) (N l : ℕ) :
    Set.InjOn (dyadicPolarVisMap M N l) (polarRectRegion m M) :=
  (dyadicPolarVisMap_injective hM N l).injOn

/-- Baseline circle radius at `y = 0`: level `l` maps `(x, 0)` onto the concentric circle of
radius `2(N - l) + 1`. -/
theorem dyadicPolarVisMap_snd_zero (M : ℝ) (N l : ℕ) (x : ℝ) :
    (dyadicPolarVisMap M N l (x, 0)).2 = 2 * ((N : ℝ) - (l : ℝ)) + 1 := by
  simp

/-- At the lowest 1-indexed level `l = 1`, the baseline circle `y = 0` has radius `2N - 1`. -/
theorem dyadicPolarVisMap_snd_zero_one (M : ℝ) (N : ℕ) (x : ℝ) :
    (dyadicPolarVisMap M N 1 (x, 0)).2 = 2 * (N : ℝ) - 1 := by
  rw [dyadicPolarVisMap_snd_zero]
  push_cast
  ring

/-- Disproof for Section 4 line 256 (`ARXIVPeriodic_Splinets.tex:256`, `arXiv:2302.07552v1`):
the paper claims the lowest level `l = 1` has baseline radius `1 + 2N`, whereas the level-`l`
formula `2(N - l) + 1` gives `2N - 1 ≠ 1 + 2N` for every `N : ℕ`. -/
theorem dyadicPolarVisMap_snd_zero_one_ne_one_add_two_mul (M : ℝ) (N : ℕ) (x : ℝ) :
    (dyadicPolarVisMap M N 1 (x, 0)).2 ≠ 1 + 2 * (N : ℝ) := by
  rw [dyadicPolarVisMap_snd_zero_one]
  linarith

/-- At the highest level `l = N`, the baseline circle `y = 0` has unit radius `1`. -/
theorem dyadicPolarVisMap_snd_zero_self (M : ℝ) (N : ℕ) (x : ℝ) :
    (dyadicPolarVisMap M N N (x, 0)).2 = 1 := by
  simp

/-- Adjacent levels in the dyadic pyramid have radii separated by an exact step of `2` at every
point `p`. -/
theorem dyadicPolarVisMap_snd_sub_succ (M : ℝ) (N l : ℕ) (p : ℝ × ℝ) :
    (dyadicPolarVisMap M N l p).2 - (dyadicPolarVisMap M N (l + 1) p).2 = 2 := by
  rw [dyadicPolarVisMap_snd, dyadicPolarVisMap_snd]
  push_cast
  ring

/-- Explicit verification of the concentric baseline radii `5, 3, 1` for a three-level dyadic
splinet (`N = 3`, levels `l = 1, 2, 3`). -/
theorem dyadicPolarVisMap_three_radii (M x : ℝ) :
    (dyadicPolarVisMap M 3 1 (x, 0)).2 = 5 ∧
      (dyadicPolarVisMap M 3 2 (x, 0)).2 = 3 ∧
      (dyadicPolarVisMap M 3 3 (x, 0)).2 = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [dyadicPolarVisMap_snd_zero]
      norm_num

/-- Level-`l` baseline sign separation: for `0 < M`, `(x, y)` lies outside the level-`l` baseline
circle `r = 2(N - l) + 1` if and only if `0 < y`. -/
theorem baseline_lt_dyadicPolarVisMap_snd_iff {M : ℝ} (hM : 0 < M) (N l : ℕ) (x y : ℝ) :
    2 * ((N : ℝ) - (l : ℝ)) + 1 < (dyadicPolarVisMap M N l (x, y)).2 ↔ 0 < y := by
  rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd, add_lt_add_iff_left,
    one_lt_polarVisMap_snd_iff hM]

/-- Level-`l` baseline sign separation: for `0 < M`, `(x, y)` lies on the level-`l` baseline
circle `r = 2(N - l) + 1` if and only if `y = 0`. -/
theorem dyadicPolarVisMap_snd_eq_baseline_iff {M : ℝ} (hM : 0 < M) (N l : ℕ) (x y : ℝ) :
    (dyadicPolarVisMap M N l (x, y)).2 = 2 * ((N : ℝ) - (l : ℝ)) + 1 ↔ y = 0 := by
  rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd, add_right_inj,
    polarVisMap_snd_eq_one_iff hM]

/-- Level-`l` baseline sign separation: for `0 < M`, `(x, y)` lies inside the level-`l` baseline
circle `r = 2(N - l) + 1` if and only if `y < 0`. -/
theorem dyadicPolarVisMap_snd_lt_baseline_iff {M : ℝ} (hM : 0 < M) (N l : ℕ) (x y : ℝ) :
    (dyadicPolarVisMap M N l (x, y)).2 < 2 * ((N : ℝ) - (l : ℝ)) + 1 ↔ y < 0 := by
  rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd, add_lt_add_iff_left,
    polarVisMap_snd_lt_one_iff hM]

/-- Radial band containment: for `0 < M` and `p ∈ polarRectRegion m M`, the level-`l` radius lies
in the half-open annulus `(2(N - l), 2(N - l) + 2]`. -/
theorem dyadicPolarVisMap_snd_mem_Ioc {m M : ℝ} (hM : 0 < M) (N l : ℕ) {p : ℝ × ℝ}
    (hp : p ∈ polarRectRegion m M) :
    (dyadicPolarVisMap M N l p).2 ∈
      Set.Ioc (2 * ((N : ℝ) - (l : ℝ))) (2 * ((N : ℝ) - (l : ℝ)) + 2) := by
  obtain ⟨hr₀, hr₂⟩ := polarVisMap_snd_mem_Ioc hM hp
  rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd]
  exact ⟨lt_add_of_pos_right _ hr₀, add_le_add_right hr₂ _⟩

/-- Direct concentric band containment for `BSpline.periodicBSplineExtension`: for `k ≤ n + 1`,
`hξ : StrictMonoOn ξ (Set.Iic (n + 1))`, and `x ∈ (0, 1]`, the level-`l` dyadic visualization map
at `M = 1` sends `(x, BSpline.periodicBSplineExtension ξ n k i x)` into the outer half-band
`(0, 2π] × [2(N - l) + 1, 2(N - l) + 2]`. -/
theorem dyadicPolarVisMap_periodicBSplineExtension_mem {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (N l : ℕ)
    (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ioc 0 1) :
    dyadicPolarVisMap 1 N l (x, BSpline.periodicBSplineExtension ξ n k i x) ∈
      Set.Ioc 0 (2 * Real.pi) ×ˢ
        Set.Icc (2 * ((N : ℝ) - (l : ℝ)) + 1) (2 * ((N : ℝ) - (l : ℝ)) + 2) := by
  have hmem := (polarVisMap_periodicBSplineExtension_mem hkn hξ i hx).2
  refine ⟨?_, ?_, ?_⟩
  · simpa [dyadicPolarVisMap_fst, polarVisMap_fst] using hmem.1
  · rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd]
    exact add_le_add_right hmem.2.1 _
  · rw [dyadicPolarVisMap_snd_eq_add_polarVisMap_snd]
    exact add_le_add_right hmem.2.2 _

/-- For `l ≤ N`, every point `p : ℝ × ℝ` has strictly positive radius under
`dyadicPolarVisMap M N l`. -/
theorem dyadicPolarVisMap_snd_pos_of_le (M : ℝ) {N l : ℕ} (hlN : l ≤ N) (p : ℝ × ℝ) :
    0 < (dyadicPolarVisMap M N l p).2 := by
  have hsub : 0 ≤ (N : ℝ) - (l : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hlN)
  have hexp : 0 < Real.exp (polarScale M * p.2) := Real.exp_pos _
  rw [dyadicPolarVisMap_snd]
  linarith

/-- Half-open concentric radial bands `(2(N - l), 2(N - l) + 2]` for distinct levels `l₁ ≠ l₂`
are pairwise disjoint. -/
theorem disjoint_dyadicRadialBand (N : ℕ) {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    Disjoint
      (Set.Ioc (2 * ((N : ℝ) - (l₁ : ℝ))) (2 * ((N : ℝ) - (l₁ : ℝ)) + 2))
      (Set.Ioc (2 * ((N : ℝ) - (l₂ : ℝ))) (2 * ((N : ℝ) - (l₂ : ℝ)) + 2)) := by
  rw [Set.disjoint_iff]
  rintro r ⟨⟨hr₁_lo, hr₁_hi⟩, ⟨hr₂_lo, hr₂_hi⟩⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · have hstep : (l₂ : ℝ) + 1 ≤ (l₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

/-- Strict radial separation across distinct dyadic levels: for `0 < M`, `l₁ ≠ l₂`,
`p₁ ∈ polarRectRegion m₁ M`, and `p₂ ∈ polarRectRegion m₂ M`, the radii under `T_{l₁}` and
`T_{l₂}` are strictly distinct. -/
theorem dyadicPolarVisMap_snd_ne_of_ne {m₁ m₂ M : ℝ} (hM : 0 < M) (N : ℕ) {l₁ l₂ : ℕ}
    (hne : l₁ ≠ l₂) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ polarRectRegion m₁ M) (hp₂ : p₂ ∈ polarRectRegion m₂ M) :
    (dyadicPolarVisMap M N l₁ p₁).2 ≠ (dyadicPolarVisMap M N l₂ p₂).2 := by
  intro heq
  have hmem₁ := dyadicPolarVisMap_snd_mem_Ioc hM N l₁ hp₁
  have hmem₂ := dyadicPolarVisMap_snd_mem_Ioc hM N l₂ hp₂
  rw [← heq] at hmem₂
  exact Set.disjoint_left.mp (disjoint_dyadicRadialBand N hne) hmem₁ hmem₂

/-- Concentric band disjointness: for `0 < M` and `l₁ ≠ l₂`, no point of `polarRectRegion m₁ M`
under `T_{l₁}` can collide with any point of `polarRectRegion m₂ M` under `T_{l₂}`. -/
theorem dyadicPolarVisMap_ne_of_ne {m₁ m₂ M : ℝ} (hM : 0 < M) (N : ℕ) {l₁ l₂ : ℕ}
    (hne : l₁ ≠ l₂) {p₁ p₂ : ℝ × ℝ}
    (hp₁ : p₁ ∈ polarRectRegion m₁ M) (hp₂ : p₂ ∈ polarRectRegion m₂ M) :
    dyadicPolarVisMap M N l₁ p₁ ≠ dyadicPolarVisMap M N l₂ p₂ := fun h ↦
  dyadicPolarVisMap_snd_ne_of_ne hM N hne hp₁ hp₂ (congrArg Prod.snd h)

/-- Image sets of rectangular visualization regions under distinct dyadic level maps `T_{l₁}` and
`T_{l₂}` (`l₁ ≠ l₂`) are disjoint for `0 < M`. -/
theorem disjoint_image_dyadicPolarVisMap {M : ℝ} (hM : 0 < M) (N : ℕ) {l₁ l₂ : ℕ}
    (hne : l₁ ≠ l₂) (m₁ m₂ : ℝ) :
    Disjoint (dyadicPolarVisMap M N l₁ '' polarRectRegion m₁ M)
      (dyadicPolarVisMap M N l₂ '' polarRectRegion m₂ M) := by
  rw [Set.disjoint_iff]
  rintro q ⟨⟨p₁, hp₁, rfl⟩, ⟨p₂, hp₂, heq⟩⟩
  exact dyadicPolarVisMap_ne_of_ne hM N hne hp₁ hp₂ heq.symm

/-- Joint multi-level injectivity: for `0 < M`, the combined concentric visualization map
`(l, p) ↦ dyadicPolarVisMap M N l p` is jointly injective on
`{q : ℕ × (ℝ × ℝ) | q.2 ∈ polarRectRegion m M}`. -/
theorem dyadicPolarVisMap_injOn_levels {m M : ℝ} (hM : 0 < M) (N : ℕ) :
    Set.InjOn (fun q : ℕ × (ℝ × ℝ) ↦ dyadicPolarVisMap M N q.1 q.2)
      {q : ℕ × (ℝ × ℝ) | q.2 ∈ polarRectRegion m M} := by
  rintro ⟨l₁, p₁⟩ hp₁ ⟨l₂, p₂⟩ hp₂ heq
  by_cases hne : l₁ = l₂
  · subst hne
    exact Prod.ext rfl (dyadicPolarVisMap_injective hM N l₁ heq)
  · exact False.elim (dyadicPolarVisMap_ne_of_ne hM N hne hp₁ hp₂ heq)

/-! ### 4. Intended-Domain Witnesses and Sharpness Counterexamples -/

/-- Degenerate `M = 0` sharpness check: when `M = 0`, `polarScale 0 = 0`, so `polarVisMap 0`
collapses all `y`-coordinates onto the unit circle `r = 1` and fails to be injective. -/
theorem not_injective_polarVisMap_zero :
    ¬ Function.Injective (polarVisMap 0) := by
  intro hinj
  have heq : polarVisMap 0 (1, -1) = polarVisMap 0 (1, 0) := by
    ext <;> simp
  have hpair := hinj heq
  norm_num at hpair

/-- Degenerate `M = 0` regional sharpness check: `polarVisMap 0` is not injective even when
restricted to the nontrivial rectangular region `polarRectRegion (-1) 0`. -/
theorem not_injOn_polarVisMap_zero_polarRectRegion :
    ¬ Set.InjOn (polarVisMap 0) (polarRectRegion (-1) 0) := by
  intro hinj
  have h₁ : ((1 : ℝ), (-1 : ℝ)) ∈ polarRectRegion (-1) 0 := by
    simp
  have h₂ : ((1 : ℝ), (0 : ℝ)) ∈ polarRectRegion (-1) 0 := by
    simp
  have heq : polarVisMap 0 (1, -1) = polarVisMap 0 (1, 0) := by
    ext <;> simp
  have hpair := hinj h₁ h₂ heq
  norm_num at hpair

/-- Negative `M < 0` sharpness check: when `M = -1 < 0`, a negative value `y = -2` inside
`polarRectRegion (-2) (-1)` maps to radius `4 > 2`, violating both the `(0, 2]` radial bound and
the unit-circle sign convention `r < 1 ↔ y < 0`. -/
theorem polarVisMap_neg_max_exceeds_two :
    ((1 : ℝ), (-2 : ℝ)) ∈ polarRectRegion (-2) (-1) ∧
      2 < (polarVisMap (-1) (1, -2)).2 := by
  refine ⟨by simp, ?_⟩
  have hscale : polarScale (-1) * (-2) = Real.log 4 := by
    rw [polarScale_def]
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    push_cast
    ring
  rw [polarVisMap_snd, hscale, Real.exp_log (by positivity)]
  norm_num

/-- Sharpness of the regional upper bound `y ≤ M` for multi-level injectivity: even for `M = 1 > 0`
and `N = 2`, the uncurried map `(l, p) ↦ dyadicPolarVisMap 1 2 l p` is not globally injective on
`ℕ × (ℝ × ℝ)` when `y` is allowed to exceed `M`. -/
theorem not_injective_uncurry_dyadicPolarVisMap :
    ¬ Function.Injective (fun q : ℕ × (ℝ × ℝ) ↦ dyadicPolarVisMap 1 2 q.1 q.2) := by
  intro hinj
  let y₂ : ℝ := Real.log 3 / Real.log 2
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have heq : dyadicPolarVisMap 1 2 1 (1, 0) = dyadicPolarVisMap 1 2 2 (1, y₂) := by
    ext
    · simp
    · rw [dyadicPolarVisMap_snd, dyadicPolarVisMap_snd, polarScale_def]
      have hy : (Real.log 2 / 1) * y₂ = Real.log 3 := by
        dsimp [y₂]
        rw [div_one, mul_div_cancel₀ _ hlog2]
      rw [hy, Real.exp_log (by positivity)]
      norm_num
  have hpair := @hinj (1, (1, 0)) (2, (1, y₂)) heq
  exact absurd (congrArg Prod.fst hpair) (by decide)

/-- Concrete intended-domain witness for fully dyadic three-level (`N = 3`), fourth-order
(`k = 4`, `n = 32` knots) periodic splinet parameters: `dyadicLevelFormula 32 4 = 3` and the three
concentric levels `l = 1, 2, 3` map `polarRectRegion (-1) 1` into pairwise disjoint positive radial
bands `(4, 6]`, `(2, 4]`, and `(0, 2]` around baseline radii `5, 3, 1`. -/
theorem exists_three_level_dyadic_visualization_witness :
    dyadicLevelFormula 32 4 = 3 ∧
      (polarRectRegion (-1) 1).Nonempty ∧
      (∀ p ∈ polarRectRegion (-1) 1,
        (dyadicPolarVisMap 1 3 1 p).2 ∈ Set.Ioc 4 6 ∧
        (dyadicPolarVisMap 1 3 2 p).2 ∈ Set.Ioc 2 4 ∧
        (dyadicPolarVisMap 1 3 3 p).2 ∈ Set.Ioc 0 2) := by
  have h32 : (32 : ℕ) = 4 * 2 ^ 3 := by norm_num
  refine ⟨?_, polarRectRegion_nonempty_iff.mpr (by norm_num), ?_⟩
  · rw [h32]
    exact dyadicLevelFormula_mul_two_pow (by decide) 3
  · intro p hp
    refine ⟨?_, ?_, ?_⟩
    · convert dyadicPolarVisMap_snd_mem_Ioc zero_lt_one 3 1 hp using 2 <;> norm_num
    · convert dyadicPolarVisMap_snd_mem_Ioc zero_lt_one 3 2 hp using 2 <;> norm_num
    · convert dyadicPolarVisMap_snd_mem_Ioc zero_lt_one 3 3 hp using 2 <;> norm_num

/-- Concrete three-level (`N = 3`), fourth-order (`k = 4`, `n = 32` intervals, knot vector
`ξ j = j / 32`) periodic B-spline visualization witness: `dyadicLevelFormula 32 4 = 3`,
the knot angles strictly increase from `0` to `2π` with uniform step `2π / 32`, and every
periodic B-spline `BSpline.periodicBSplineExtension (fun j ↦ (j : ℝ) / 32) 31 4 i` maps `(0, 1]`
under `dyadicPolarVisMap 1 3 l` (`l = 1, 2, 3`) into the disjoint bands `[5, 6]`, `[3, 4]`, and
`[1, 2]` around baseline radii `5, 3, 1`. -/
theorem exists_three_level_dyadic_periodicBSpline_visualization_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ) / 32
    dyadicLevelFormula 32 4 = 3 ∧
      StrictMonoOn ξ (Set.Iic 32) ∧
      knotAngle ξ 31 0 = 0 ∧
      knotAngle ξ 31 32 = 2 * Real.pi ∧
      (∀ i : Fin 32, ∀ x ∈ Set.Ioc (0 : ℝ) 1,
        dyadicPolarVisMap 1 3 1 (x, BSpline.periodicBSplineExtension ξ 31 4 i x) ∈
          Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc 5 6 ∧
        dyadicPolarVisMap 1 3 2 (x, BSpline.periodicBSplineExtension ξ 31 4 i x) ∈
          Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc 3 4 ∧
        dyadicPolarVisMap 1 3 3 (x, BSpline.periodicBSplineExtension ξ 31 4 i x) ∈
          Set.Ioc 0 (2 * Real.pi) ×ˢ Set.Icc 1 2) := by
  intro ξ
  have hξ : StrictMonoOn ξ (Set.Iic 32) := by
    intro a _ b _ hab
    exact div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by norm_num)
  have h0n : ξ 0 < ξ 32 :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (by decide)
  have h32 : (32 : ℕ) = 4 * 2 ^ 3 := by norm_num
  refine ⟨?_, hξ, knotAngle_zero ξ 31, knotAngle_last h0n, ?_⟩
  · rw [h32]
    exact dyadicLevelFormula_mul_two_pow (by decide) 3
  · intro i x hx
    refine ⟨?_, ?_, ?_⟩
    · convert dyadicPolarVisMap_periodicBSplineExtension_mem (by decide : 4 ≤ 31 + 1) hξ
        3 1 i hx using 2; norm_num
    · convert dyadicPolarVisMap_periodicBSplineExtension_mem (by decide : 4 ≤ 31 + 1) hξ
        3 2 i hx using 2; norm_num
    · convert dyadicPolarVisMap_periodicBSplineExtension_mem (by decide : 4 ≤ 31 + 1) hξ
        3 3 i hx using 2; norm_num

end Papers.arxiv_2302_07552

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.BanachAlgebra

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic
import TauCeti.Topology.Order.Interval

/-!
# Semigroup Scaling Functions and Supported $L^1$ Convolution Subalgebras

This module defines the sharp semigroup admissibility class `IsSemigroupScale` for generalized
Hausdorff scaling functions `a : ℝ → ℝ` in Theorem 2.2 and Corollary 2.3 of E. Liflyand and
A. Mirotin, *On Algebras of Hausdorff Operators on the Real Line* (`main.tex`,
`arXiv:2306.14000v1`), weakening `IsAdmissibleScale.tendsto_zero_right` ($a(0^+) = +\infty$) to
$$
  \lim_{u \to 0^+} a(u) = +\infty \qquad \text{or} \qquad 0 < a(u) \le 1 \text{ for all } u > 0.
$$

It also develops the differentiable sufficient criterion `isSemigroupScale_of_hasDerivAt`, the
smooth bounded-at-$0^+$ semigroup witness `expNegScale` ($a(u) = e^{-u}$ on $(0, \infty)$), and
the closed $L^1$ convolution subalgebra `l1SupportedSubalgebra S` together with non-closedness of
its angular Fourier image `wienerSubalgebraAngleSupported S` in $C_0(\mathbb{R}, \mathbb{C})$.

## Main declarations

* `IsSemigroupScale`, `IsAdmissibleScale.toIsSemigroupScale`:
  sharp semigroup admissibility predicate covering both $a(0^+) = +\infty$ and $0 < a(0^+) \le 1$.
* `scaleInvSemigroup`, `isSemigroupScale_of_hasDerivAt`, `expNegScale`, `isSemigroupScale_expNeg`:
  continuous inverse on $a((0, \infty))$, differentiable sufficient criterion, and $a(u) = e^{-u}$
  witness.
* `IsSupportedOn`, `l1SupportedSubalgebra`, `wienerSubalgebraAngleSupported`,
  `not_isClosed_wienerSubalgebraAngle_supported`:
  closed $L^1$ convolution subalgebra supported on an additive-semigroup interval and Banach
  Bounded Inverse proof of non-closedness of its angular Fourier image.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set TopologicalSpace Topology
open scoped BoundedContinuousFunction Convolution ENNReal Matrix Matrix.Norms.L2Operator
  ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ### Semigroup Scaling Functions and Inverse on Positive Range -/

section SemigroupScaleDefs

/-- Sharp semigroup admissibility predicate for generalized Hausdorff scaling functions
`a : ℝ → ℝ` in Theorem 2.2 and Corollary 2.3: `a` is measurable, odd off `0`, continuous and
strictly decreasing to `0` on `(0, ∞)`, mutually absolutely continuous with Lebesgue measure on
`a '' (0, ∞)`, and satisfies either `a(0⁺) = +∞` or `a u ≤ 1` for all `u > 0` (`0 < a(0⁺) ≤ 1`). -/
structure IsSemigroupScale (a : ℝ → ℝ) : Prop where
  /-- Measurability of the scaling function `a`. -/
  measurable : Measurable a
  /-- Oddness away from `0`: `a (-u) = -a u` for `u ≠ 0`. -/
  odd : ∀ u : ℝ, u ≠ 0 → a (-u) = -a u
  /-- Strict antitonicity on `(0, ∞)`. -/
  strictAntiOn : StrictAntiOn a (Set.Ioi 0)
  /-- Continuity on `(0, ∞)`. -/
  continuousOn : ContinuousOn a (Set.Ioi 0)
  /-- Behavior at `0⁺`: either `a u → +∞` as `u → 0⁺`, or `a u ≤ 1` for all `u > 0`. -/
  tendsto_zero_right_or_le_one :
    Tendsto a (𝓝[>] (0 : ℝ)) atTop ∨ ∀ u : ℝ, 0 < u → a u ≤ 1
  /-- Decay at `+∞`: `a u → 0` as `u → +∞`. -/
  tendsto_atTop : Tendsto a atTop (𝓝 0)
  /-- Forward Lusin-(N) property on `(0, ∞)`. -/
  ac_map : Measure.map a (volume.restrict (Set.Ioi 0)) ≪ volume.restrict (Set.Ioi 0)
  /-- Reverse Lusin-(N) property on the positive range `a '' (0, ∞)`. -/
  ac_vol : volume.restrict (a '' Set.Ioi 0) ≪ Measure.map a (volume.restrict (Set.Ioi 0))

/-- Every `IsAdmissibleScale` satisfies `IsSemigroupScale`. -/
theorem IsAdmissibleScale.toIsSemigroupScale {a : ℝ → ℝ} (ha : IsAdmissibleScale a) :
    IsSemigroupScale a where
  measurable := ha.measurable
  odd := ha.odd
  strictAntiOn := ha.strictAntiOn
  continuousOn := ha.continuousOn
  tendsto_zero_right_or_le_one := Or.inl ha.tendsto_zero_right
  tendsto_atTop := ha.tendsto_atTop
  ac_map := ha.ac_map
  ac_vol := by
    rw [ha.image_Ioi]
    exact ha.ac_vol

/-- Positivity of a semigroup scaling function on `(0, ∞)`. -/
theorem IsSemigroupScale.pos_of_pos {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ} (hu : 0 < u) :
    0 < a u := by
  by_contra hle
  rw [not_lt] at hle
  have hu1 : (0 : ℝ) < u + 1 := add_pos hu zero_lt_one
  have hlt : a (u + 1) < a u := ha.strictAntiOn hu hu1 (lt_add_one u)
  have h1 : ∀ᶠ x in atTop, a x < a (u + 1) := by
    filter_upwards [eventually_gt_atTop (u + 1)] with x hx
    exact ha.strictAntiOn hu1 (hu1.trans hx) hx
  have hlim_le : 0 ≤ a (u + 1) :=
    le_of_tendsto ha.tendsto_atTop (h1.mono fun _ hx ↦ hx.le)
  linarith

/-- Negativity of a semigroup scaling function on `(-∞, 0)`. -/
theorem IsSemigroupScale.neg_of_neg {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ} (hu : u < 0) :
    a u < 0 := by
  have hpos : 0 < a (-u) := ha.pos_of_pos (neg_pos.2 hu)
  have hodd := ha.odd (-u) (neg_ne_zero.2 hu.ne)
  rw [neg_neg] at hodd
  linarith

/-- Nonvanishing of a semigroup scaling function away from `0`. -/
theorem IsSemigroupScale.ne_zero_of_ne_zero {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ}
    (hu : u ≠ 0) : a u ≠ 0 := by
  rcases lt_or_gt_of_ne hu with hlt | hgt
  · exact (ha.neg_of_neg hlt).ne
  · exact (ha.pos_of_pos hgt).ne'

/-- Symmetry of the absolute value `|a (-u)| = |a u|` away from `0`. -/
theorem IsSemigroupScale.abs_neg {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ} (hu : u ≠ 0) :
    |a (-u)| = |a u| := by
  rw [ha.odd u hu, _root_.abs_neg]

/-- Almost-everywhere positivity of a semigroup scaling function on `(0, ∞)`. -/
theorem IsSemigroupScale.ae_pos_Ioi {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ u ∂volume.restrict (Set.Ioi (0 : ℝ)), 0 < a u := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact ha.pos_of_pos hu

/-- Almost-everywhere nonvanishing of a semigroup scaling function on `ℝ`. -/
theorem IsSemigroupScale.ae_ne_zero {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ u ∂volume, a u ≠ 0 := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  exact hne.mono fun _ hu ↦ ha.ne_zero_of_ne_zero hu

/-- Almost-everywhere oddness of a semigroup scaling function on `ℝ`. -/
theorem IsSemigroupScale.ae_odd {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ∀ᵐ u ∂volume, a (-u) = -a u := by
  have hne : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
    simp only [ae_iff, ne_eq, not_not, Set.ofPred_eq_eq_singleton, Real.volume_singleton]
  exact hne.mono fun u hu ↦ ha.odd u hu

private theorem image_Ioi_of_le_one {a : ℝ → ℝ}
    (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0))
    (htInf : Tendsto a atTop (𝓝 0))
    (hle1 : ∀ u : ℝ, 0 < u → a u ≤ 1)
    (hpos : ∀ u : ℝ, 0 < u → 0 < a u) :
    let L := sSup (a '' Set.Ioi 0)
    0 < L ∧ L ≤ 1 ∧ Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 L) ∧ a '' Set.Ioi 0 = Set.Ioo 0 L := by
  intro L
  have hne : (a '' Set.Ioi 0).Nonempty := ⟨a 1, 1, zero_lt_one, rfl⟩
  have hbdd : BddAbove (a '' Set.Ioi 0) := ⟨1, by rintro y ⟨u, hu, rfl⟩; exact hle1 u hu⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (hpos 1 zero_lt_one) (le_csSup hbdd ⟨1, zero_lt_one, rfl⟩)
  have hL_le : L ≤ 1 := csSup_le hne (by rintro y ⟨u, hu, rfl⟩; exact hle1 u hu)
  have ht0 : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 L) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨y₀, ⟨u₀, hu₀, rfl⟩, hy₀⟩ := exists_lt_of_lt_csSup hne (sub_lt_self L hε)
    refine ⟨u₀, hu₀, fun u hu hdist ↦ ?_⟩
    have hu_lt : u < u₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu] at hdist
      exact hdist
    have hlt_a : a u₀ < a u := hanti hu hu₀ hu_lt
    have hau_le : a u ≤ L := le_csSup hbdd ⟨u, hu, rfl⟩
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have himg : a '' Set.Ioi 0 = Set.Ioo 0 L := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨hpos u hu, ?_⟩
      have hu2 : 0 < u / 2 := half_pos hu
      have hlt : a u < a (u / 2) := hanti hu2 hu (half_lt_self hu)
      exact lt_of_lt_of_le hlt (le_csSup hbdd ⟨u / 2, hu2, rfl⟩)
    · rintro ⟨hy0, hyL⟩
      have h1 : ∀ᶠ u in 𝓝[>] (0 : ℝ), y < a u := ht0.eventually (eventually_gt_nhds hyL)
      obtain ⟨u₁, hu₁_gt, hu₁_pos⟩ := (h1.and self_mem_nhdsWithin).exists
      have h2 : ∀ᶠ u in atTop, a u < y := htInf.eventually (eventually_lt_nhds hy0)
      obtain ⟨u₂, hu₂_lt, hu₂_gt⟩ := (h2.and (eventually_gt_atTop u₁)).exists
      have hIcc_sub : Set.Icc u₁ u₂ ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦ lt_of_lt_of_le hu₁_pos hx.1
      have hy_mem : y ∈ Set.Icc (a u₂) (a u₁) := ⟨hu₂_lt.le, hu₁_gt.le⟩
      obtain ⟨u, hu_mem, hau⟩ :=
        intermediate_value_Icc' hu₂_gt.le (hcont.mono hIcc_sub) hy_mem
      exact ⟨u, hIcc_sub hu_mem, hau⟩
  exact ⟨hL_pos, hL_le, ht0, himg⟩

/-- Image of `(0, ∞)` under `a` is an open interval `(0, ∞)` or `(0, L)` with `0 < L ≤ 1`. -/
theorem IsSemigroupScale.image_Ioi_eq {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    a '' Set.Ioi 0 = Set.Ioi 0 ∨ ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ a '' Set.Ioi 0 = Set.Ioo 0 L := by
  rcases ha.tendsto_zero_right_or_le_one with ht0 | hle1
  · exact Or.inl (ha.continuousOn.image_Ioi_eq_Ioi_of_tendsto
      (fun _ hu ↦ ha.pos_of_pos hu) ha.tendsto_atTop ht0)
  · obtain ⟨hL_pos, hL_le, _, himg⟩ :=
      image_Ioi_of_le_one ha.strictAntiOn ha.continuousOn ha.tendsto_atTop hle1
        (fun _ hu ↦ ha.pos_of_pos hu)
    exact Or.inr ⟨sSup (a '' Set.Ioi 0), hL_pos, hL_le, himg⟩

/-- Openness of `a '' (0, ∞)` for a semigroup scaling function `a`. -/
theorem IsSemigroupScale.isOpen_image_Ioi {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    IsOpen (a '' Set.Ioi 0) := by
  rcases ha.image_Ioi_eq with h | ⟨_, _, _, h⟩ <;> rw [h]
  · exact isOpen_Ioi
  · exact isOpen_Ioo

/-- `a '' (0, ∞)` is contained in `(0, ∞)`. -/
theorem IsSemigroupScale.image_Ioi_subset_Ioi {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    a '' Set.Ioi 0 ⊆ Set.Ioi 0 := by
  rintro _ ⟨u, hu, rfl⟩
  exact ha.pos_of_pos hu

/-- Inverse of a semigroup scaling function `a` on `a '' (0, ∞)`, extended by `0` outside. -/
def scaleInvSemigroup (a : ℝ → ℝ) (_ha : IsSemigroupScale a) : ℝ → ℝ :=
  Set.indicator (a '' Set.Ioi (0 : ℝ)) (Function.invFunOn a (Set.Ioi (0 : ℝ)))

theorem scaleInvSemigroup_of_notMem {a : ℝ → ℝ} (_ha : IsSemigroupScale a) {y : ℝ}
    (hy : y ∉ a '' Set.Ioi (0 : ℝ)) : scaleInvSemigroup a _ha y = 0 :=
  Set.indicator_of_notMem hy _

theorem scaleInvSemigroup_pos_and_apply {a : ℝ → ℝ} (_ha : IsSemigroupScale a) {y : ℝ}
    (hy : y ∈ a '' Set.Ioi (0 : ℝ)) :
    0 < scaleInvSemigroup a _ha y ∧ a (scaleInvSemigroup a _ha y) = y := by
  rw [scaleInvSemigroup, Set.indicator_of_mem hy]
  exact Function.invFunOn_pos hy

theorem scaleInvSemigroup_pos {a : ℝ → ℝ} (ha : IsSemigroupScale a) {y : ℝ}
    (hy : y ∈ a '' Set.Ioi (0 : ℝ)) : 0 < scaleInvSemigroup a ha y :=
  (scaleInvSemigroup_pos_and_apply ha hy).1

theorem a_scaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) {y : ℝ}
    (hy : y ∈ a '' Set.Ioi (0 : ℝ)) : a (scaleInvSemigroup a ha y) = y :=
  (scaleInvSemigroup_pos_and_apply ha hy).2

theorem scaleInvSemigroup_a {a : ℝ → ℝ} (ha : IsSemigroupScale a) {u : ℝ} (hu : 0 < u) :
    scaleInvSemigroup a ha (a u) = u := by
  rw [scaleInvSemigroup, Set.indicator_of_mem (Set.mem_image_of_mem a hu)]
  exact ha.strictAntiOn.injOn.leftInvOn_invFunOn hu

theorem strictAntiOn_scaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    StrictAntiOn (scaleInvSemigroup a ha) (a '' Set.Ioi (0 : ℝ)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨hb₁, ha₁⟩ := scaleInvSemigroup_pos_and_apply ha hy₁
  obtain ⟨hb₂, ha₂⟩ := scaleInvSemigroup_pos_and_apply ha hy₂
  by_contra hle
  rw [not_lt] at hle
  have hge : a (scaleInvSemigroup a ha y₂) ≤ a (scaleInvSemigroup a ha y₁) :=
    ha.strictAntiOn.antitoneOn hb₁ hb₂ hle
  rw [ha₁, ha₂] at hge
  exact not_lt.2 hge hlt

theorem scaleInvSemigroup_image {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    scaleInvSemigroup a ha '' (a '' Set.Ioi (0 : ℝ)) = Set.Ioi 0 := by
  ext u
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact scaleInvSemigroup_pos ha hy
  · intro hu
    exact ⟨a u, ⟨u, hu, rfl⟩, scaleInvSemigroup_a ha hu⟩

theorem continuousAt_scaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) {y : ℝ}
    (hy : y ∈ a '' Set.Ioi (0 : ℝ)) : ContinuousAt (scaleInvSemigroup a ha) y := by
  have hb_anti := strictAntiOn_scaleInvSemigroup ha
  have hneg_mono : StrictMonoOn (fun z : ℝ ↦ -scaleInvSemigroup a ha z) (a '' Set.Ioi (0 : ℝ)) :=
    fun z₁ hz₁ z₂ hz₂ hlt ↦ neg_lt_neg (hb_anti hz₁ hz₂ hlt)
  have hneg_img :
      (fun z : ℝ ↦ -scaleInvSemigroup a ha z) '' (a '' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact neg_lt_zero.2 (scaleInvSemigroup_pos ha hz)
    · intro hx
      have hmx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.2 hx
      rw [← scaleInvSemigroup_image ha] at hmx
      rcases hmx with ⟨z, hz, hzx⟩
      exact ⟨z, hz, by dsimp only; rw [hzx, neg_neg]⟩
  have hneg_cont : ContinuousAt (fun z : ℝ ↦ -scaleInvSemigroup a ha z) y := by
    refine hneg_mono.continuousAt_of_image_mem_nhds (ha.isOpen_image_Ioi.mem_nhds hy) ?_
    rw [hneg_img]
    exact isOpen_Iio.mem_nhds (neg_lt_zero.2 (scaleInvSemigroup_pos ha hy))
  have hneg_eq : (fun z : ℝ ↦ - -scaleInvSemigroup a ha z) = scaleInvSemigroup a ha :=
    funext fun z ↦ neg_neg _
  exact hneg_eq ▸ hneg_cont.neg

theorem continuousOn_scaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    ContinuousOn (scaleInvSemigroup a ha) (a '' Set.Ioi (0 : ℝ)) :=
  fun _ hy ↦ (continuousAt_scaleInvSemigroup ha hy).continuousWithinAt

theorem measurable_scaleInvSemigroup {a : ℝ → ℝ} (ha : IsSemigroupScale a) :
    Measurable (scaleInvSemigroup a ha) := by
  classical
  have hpw : (a '' Set.Ioi (0 : ℝ)).piecewise (scaleInvSemigroup a ha) 0 =
      scaleInvSemigroup a ha := by
    ext y
    by_cases hy : y ∈ a '' Set.Ioi (0 : ℝ)
    · rw [Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply, scaleInvSemigroup_of_notMem ha hy]
  rw [← hpw]
  exact ContinuousOn.measurable_piecewise (continuousOn_scaleInvSemigroup ha)
    continuous_zero.continuousOn ha.isOpen_image_Ioi.measurableSet

/-- Differentiable sufficient criterion for `IsSemigroupScale`: if `a : ℝ → ℝ` is measurable, odd
off `0`, continuous and strictly decreasing to `0` on `(0, ∞)`, satisfies `a(0⁺) = +∞` or
`∀ u > 0, a u ≤ 1`, and has a strictly negative derivative at every point of `(0, ∞)`, then
`IsSemigroupScale a`. -/
theorem isSemigroupScale_of_hasDerivAt (a : ℝ → ℝ)
    (hmeas : Measurable a)
    (hodd : ∀ u : ℝ, u ≠ 0 → a (-u) = -a u)
    (hanti : StrictAntiOn a (Set.Ioi 0))
    (hcont : ContinuousOn a (Set.Ioi 0))
    (ht0 : Tendsto a (𝓝[>] (0 : ℝ)) atTop ∨ ∀ u : ℝ, 0 < u → a u ≤ 1)
    (htInf : Tendsto a atTop (𝓝 0))
    (hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), ∃ a' : ℝ, HasDerivAt a a' u ∧ a' < 0) :
    IsSemigroupScale a := by
  classical
  have hpos : ∀ u : ℝ, 0 < u → 0 < a u := by
    intro u hu
    by_contra hle
    rw [not_lt] at hle
    have hu1 : (0 : ℝ) < u + 1 := add_pos hu zero_lt_one
    have hlt : a (u + 1) < a u := hanti hu hu1 (lt_add_one u)
    have h1 : ∀ᶠ x in atTop, a x < a (u + 1) := by
      filter_upwards [eventually_gt_atTop (u + 1)] with x hx
      exact hanti hu1 (hu1.trans hx) hx
    have hlim_le : 0 ≤ a (u + 1) :=
      le_of_tendsto htInf (h1.mono fun _ hx ↦ hx.le)
    linarith
  have himg_eq :
      a '' Set.Ioi 0 = Set.Ioi 0 ∨ ∃ L : ℝ, 0 < L ∧ L ≤ 1 ∧ a '' Set.Ioi 0 = Set.Ioo 0 L := by
    rcases ht0 with ht0' | hle1
    · exact Or.inl (hcont.image_Ioi_eq_Ioi_of_tendsto (fun _ hu ↦ hpos _ hu) htInf ht0')
    · obtain ⟨hL_pos, hL_le, _, himg⟩ := image_Ioi_of_le_one hanti hcont htInf hle1 hpos
      exact Or.inr ⟨sSup (a '' Set.Ioi 0), hL_pos, hL_le, himg⟩
  have himg_open : IsOpen (a '' Set.Ioi 0) := by
    rcases himg_eq with h | ⟨_, _, _, h⟩ <;> rw [h]
    · exact isOpen_Ioi
    · exact isOpen_Ioo
  have himg_sub : a '' Set.Ioi 0 ⊆ Set.Ioi 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact hpos u hu
  let b : ℝ → ℝ := Set.indicator (a '' Set.Ioi (0 : ℝ)) (Function.invFunOn a (Set.Ioi (0 : ℝ)))
  have hb_pos : ∀ y ∈ a '' Set.Ioi (0 : ℝ), b y ∈ Set.Ioi (0 : ℝ) := fun y hy ↦ by
    dsimp only [b]
    rw [Set.indicator_of_mem hy]
    exact (Function.invFunOn_pos hy).1
  have hba : ∀ u ∈ Set.Ioi (0 : ℝ), b (a u) = u := fun u hu ↦ by
    dsimp only [b]
    rw [Set.indicator_of_mem (Set.mem_image_of_mem a hu)]
    exact hanti.injOn.leftInvOn_invFunOn hu
  have hb_cont : ContinuousOn b (a '' Set.Ioi (0 : ℝ)) := by
    intro y hy
    have hb_anti : StrictAntiOn b (a '' Set.Ioi (0 : ℝ)) := by
      intro y₁ hy₁ y₂ hy₂ hlt
      have hb₁ := Function.invFunOn_pos hy₁
      have hb₂ := Function.invFunOn_pos hy₂
      have heq₁ : b y₁ = Function.invFunOn a (Set.Ioi 0) y₁ := Set.indicator_of_mem hy₁ _
      have heq₂ : b y₂ = Function.invFunOn a (Set.Ioi 0) y₂ := Set.indicator_of_mem hy₂ _
      rw [heq₁, heq₂]
      by_contra hle
      rw [not_lt] at hle
      have hge := hanti.antitoneOn hb₁.1 hb₂.1 hle
      rw [hb₁.2, hb₂.2] at hge
      exact not_lt.2 hge hlt
    have hneg_mono : StrictMonoOn (fun z : ℝ ↦ -b z) (a '' Set.Ioi (0 : ℝ)) :=
      fun z₁ hz₁ z₂ hz₂ hlt ↦ neg_lt_neg (hb_anti hz₁ hz₂ hlt)
    have hb_img : b '' (a '' Set.Ioi (0 : ℝ)) = Set.Ioi 0 := by
      ext u
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hb_pos z hz
      · intro hu
        exact ⟨a u, ⟨u, hu, rfl⟩, hba u hu⟩
    have hneg_img : (fun z : ℝ ↦ -b z) '' (a '' Set.Ioi (0 : ℝ)) = Set.Iio 0 := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact neg_lt_zero.2 (hb_pos z hz)
      · intro hx
        have hmx : -x ∈ Set.Ioi (0 : ℝ) := neg_pos.2 hx
        rw [← hb_img] at hmx
        rcases hmx with ⟨z, hz, hzx⟩
        exact ⟨z, hz, by dsimp only; rw [hzx, neg_neg]⟩
    have hneg_cont : ContinuousAt (fun z : ℝ ↦ -b z) y := by
      refine hneg_mono.continuousAt_of_image_mem_nhds (himg_open.mem_nhds hy) ?_
      rw [hneg_img]
      exact isOpen_Iio.mem_nhds (neg_lt_zero.2 (hb_pos y hy))
    have hb_at : ContinuousAt b y := by
      have hbb : b = fun z : ℝ ↦ -(-b z) := by
        ext z
        simp
      rw [hbb]
      exact hneg_cont.neg
    exact hb_at.continuousWithinAt
  have hb_meas : Measurable b := by
    have hpw : (a '' Set.Ioi (0 : ℝ)).piecewise b 0 = b := by
      ext y
      by_cases hy : y ∈ a '' Set.Ioi (0 : ℝ)
      · rw [Set.piecewise_eq_of_mem _ _ _ hy]
      · rw [Set.piecewise_eq_of_notMem _ _ _ hy, Pi.zero_apply]
        dsimp only [b]
        rw [Set.indicator_of_notMem hy]
    rw [← hpw]
    exact ContinuousOn.measurable_piecewise hb_cont continuous_zero.continuousOn
      himg_open.measurableSet
  have hderiv_spec : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt a (deriv a u) u ∧ deriv a u < 0 := by
    intro u hu
    obtain ⟨a', ha', ha'neg⟩ := hderiv u hu
    rw [ha'.deriv]
    exact ⟨ha', ha'neg⟩
  let w : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal |(deriv a (b y))⁻¹|
  have hw_meas : Measurable w :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp ((measurable_deriv a).comp hb_meas).inv)
  have hcov : ((volume.restrict (Set.Ioi (0 : ℝ))).withDensity fun u ↦
      ENNReal.ofReal |deriv a u| * w (a u)).map a =
      (volume.restrict (a '' Set.Ioi 0)).withDensity w :=
    TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul measurableSet_Ioi
      (fun u hu ↦ (hderiv_spec u hu).1.hasDerivWithinAt) hanti.injOn
  have hweight_one : (fun u : ℝ ↦ ENNReal.ofReal |deriv a u| * w (a u)) =ᵐ[
      volume.restrict (Set.Ioi (0 : ℝ))] 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hne : deriv a u ≠ 0 := (hderiv_spec u hu).2.ne
    dsimp only [w, Pi.one_apply]
    rw [hba u hu, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv,
      mul_inv_cancel₀ (abs_ne_zero.2 hne), ENNReal.ofReal_one]
  have hmap_eq : Measure.map a (volume.restrict (Set.Ioi 0)) =
      (volume.restrict (a '' Set.Ioi 0)).withDensity w := by
    rw [withDensity_congr_ae hweight_one, withDensity_one] at hcov
    exact hcov
  have hac_map : Measure.map a (volume.restrict (Set.Ioi 0)) ≪ volume.restrict (Set.Ioi 0) := by
    rw [hmap_eq]
    exact (withDensity_absolutelyContinuous _ _).trans
      (Measure.restrict_mono himg_sub le_rfl).absolutelyContinuous
  have hw_ne_zero : ∀ᵐ y ∂volume.restrict (a '' Set.Ioi (0 : ℝ)), w y ≠ 0 := by
    filter_upwards [ae_restrict_mem himg_open.measurableSet] with y hy
    have hneg : deriv a (b y) < 0 := (hderiv_spec (b y) (hb_pos y hy)).2
    have hpos_abs : 0 < |(deriv a (b y))⁻¹| := abs_pos.2 (inv_ne_zero hneg.ne)
    exact (ENNReal.ofReal_pos.2 hpos_abs).ne'
  have hac_vol : volume.restrict (a '' Set.Ioi 0) ≪
      Measure.map a (volume.restrict (Set.Ioi 0)) := by
    rw [hmap_eq]
    exact withDensity_absolutelyContinuous' hw_meas.aemeasurable hw_ne_zero
  exact ⟨hmeas, hodd, hanti, hcont, ht0, htInf, hac_map, hac_vol⟩

/-- Smooth odd bounded-at-`0⁺` scaling function `a(u) = e^{-u}` on `(0, ∞)`, `-e^{u}` on
`(-∞, 0)`, and `0` at `0`. -/
def expNegScale (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-u) else if u < 0 then -Real.exp u else 0

theorem expNegScale_of_pos {u : ℝ} (hu : 0 < u) : expNegScale u = Real.exp (-u) := by
  simp [expNegScale, hu]

theorem expNegScale_of_neg {u : ℝ} (hu : u < 0) : expNegScale u = -Real.exp u := by
  simp [expNegScale, hu, not_lt.2 hu.le]

@[simp]
theorem expNegScale_zero : expNegScale 0 = 0 := by
  simp [expNegScale]

theorem measurable_expNegScale : Measurable expNegScale := by
  have h1 : Measurable (fun u : ℝ ↦ Real.exp (-u)) :=
    Real.continuous_exp.measurable.comp measurable_neg
  have h2 : Measurable (fun u : ℝ ↦ -Real.exp u) :=
    (Real.continuous_exp.measurable).neg
  exact Measurable.ite measurableSet_Ioi h1 (Measurable.ite measurableSet_Iio h2 measurable_zero)

theorem expNegScale_odd (u : ℝ) : expNegScale (-u) = -expNegScale u := by
  rcases lt_trichotomy u 0 with hlt | rfl | hgt
  · have hneg : 0 < -u := neg_pos.2 hlt
    rw [expNegScale_of_pos hneg, expNegScale_of_neg hlt, neg_neg, neg_neg]
  · simp
  · have hneg : -u < 0 := neg_lt_zero.2 hgt
    rw [expNegScale_of_neg hneg, expNegScale_of_pos hgt]

/-- `expNegScale` (`a(u) = e^{-u}` on `(0, ∞)`) satisfies `IsSemigroupScale`. -/
theorem isSemigroupScale_expNeg : IsSemigroupScale expNegScale := by
  refine isSemigroupScale_of_hasDerivAt expNegScale measurable_expNegScale
    (fun u _ ↦ expNegScale_odd u) ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy hxy
    rw [expNegScale_of_pos hx, expNegScale_of_pos hy]
    exact Real.exp_lt_exp.2 (neg_lt_neg hxy)
  · refine (Real.continuous_exp.comp continuous_neg).continuousOn.congr ?_
    intro u hu
    exact expNegScale_of_pos hu
  · refine Or.inr fun u hu ↦ ?_
    rw [expNegScale_of_pos hu, Real.exp_le_one_iff]
    linarith
  · have hev : (fun u : ℝ ↦ expNegScale u) =ᶠ[atTop] fun u : ℝ ↦ Real.exp (-u) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
      exact expNegScale_of_pos hu
    exact (Real.tendsto_exp_neg_atTop_nhds_zero).congr' hev.symm
  · intro u hu
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u := by
      have h := (Real.hasDerivAt_exp (-u)).comp u (hasDerivAt_neg u)
      simpa only [Function.comp_def, mul_neg, mul_one] using h
    have hcongr : (fun x : ℝ ↦ expNegScale x) =ᶠ[𝓝 u] fun x : ℝ ↦ Real.exp (-x) := by
      filter_upwards [isOpen_Ioi.mem_nhds hu] with x hx
      exact expNegScale_of_pos hx
    refine ⟨-Real.exp (-u), hderiv.congr_of_eventuallyEq hcongr, ?_⟩
    exact neg_lt_zero.2 (Real.exp_pos (-u))

end SemigroupScaleDefs

/-! ### Supported `L¹` Subalgebra and Non-Closedness of its Fourier Image -/

section L1SupportedSubalgebra

/-- Predicate stating that `k : L1ConvStarAlgebra ℝ` vanishes almost everywhere outside `S`. -/
def IsSupportedOn (S : Set ℝ) (k : L1ConvStarAlgebra ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict Sᶜ, (k.ofConv : ℝ → ℂ) t = 0

theorem isSupportedOn_def (S : Set ℝ) (k : L1ConvStarAlgebra ℝ) :
    IsSupportedOn S k ↔ ∀ᵐ t ∂volume.restrict Sᶜ, (k.ofConv : ℝ → ℂ) t = 0 :=
  Iff.rfl

theorem isSupportedOn_iff_ae (S : Set ℝ) (hS : MeasurableSet S) (k : L1ConvStarAlgebra ℝ) :
    IsSupportedOn S k ↔ ∀ᵐ t ∂volume, t ∉ S → (k.ofConv : ℝ → ℂ) t = 0 :=
  ae_restrict_iff' hS.compl

theorem isSupportedOn_zero (S : Set ℝ) : IsSupportedOn S 0 := by
  filter_upwards [ae_restrict_of_ae (s := Sᶜ)
    (Lp.coeFn_zero ℂ 1 (volume : Measure ℝ))] with t ht
  simp only [ht, Pi.zero_apply, L1ConvStarAlgebra.ofConv_zero]

theorem isSupportedOn_add {S : Set ℝ} {k₁ k₂ : L1ConvStarAlgebra ℝ}
    (h₁ : IsSupportedOn S k₁) (h₂ : IsSupportedOn S k₂) : IsSupportedOn S (k₁ + k₂) := by
  have hcoe : ∀ᵐ t ∂volume.restrict Sᶜ,
      ((k₁.ofConv + k₂.ofConv : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) t =
        (k₁.ofConv : ℝ → ℂ) t + (k₂.ofConv : ℝ → ℂ) t :=
    ae_restrict_of_ae (Lp.coeFn_add k₁.ofConv k₂.ofConv)
  filter_upwards [h₁, h₂, hcoe] with t ht₁ ht₂ hadd
  rw [L1ConvStarAlgebra.ofConv_add, hadd, ht₁, ht₂, add_zero]

theorem isSupportedOn_smul {S : Set ℝ} (c : ℂ) {k : L1ConvStarAlgebra ℝ}
    (h : IsSupportedOn S k) : IsSupportedOn S (c • k) := by
  have hcoe : ∀ᵐ t ∂volume.restrict Sᶜ,
      ((c • k.ofConv : Lp ℂ 1 (volume : Measure ℝ)) : ℝ → ℂ) t = c • (k.ofConv : ℝ → ℂ) t :=
    ae_restrict_of_ae (Lp.coeFn_smul c k.ofConv)
  filter_upwards [h, hcoe] with t ht hsmul
  rw [L1ConvStarAlgebra.ofConv_smul, hsmul, ht, smul_zero]

theorem isSupportedOn_mul {S : Set ℝ} (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) {k₁ k₂ : L1ConvStarAlgebra ℝ}
    (h₁ : IsSupportedOn S k₁) (h₂ : IsSupportedOn S k₂) : IsSupportedOn S (k₁ * k₂) := by
  have h1' : ∀ᵐ τ ∂volume, τ ∉ S → (k₁.ofConv : ℝ → ℂ) τ = 0 :=
    (isSupportedOn_iff_ae S hS_meas k₁).1 h₁
  have h2' : ∀ᵐ τ ∂volume, τ ∉ S → (k₂.ofConv : ℝ → ℂ) τ = 0 :=
    (isSupportedOn_iff_ae S hS_meas k₂).1 h₂
  have hmul_ae : ((k₁ * k₂).ofConv : ℝ → ℂ) =ᵐ[volume]
      (k₁.ofConv ⋆[ContinuousLinearMap.mul ℂ ℂ] k₂.ofConv) :=
    L1ConvStarAlgebra.coeFn_mul k₁ k₂
  rw [isSupportedOn_iff_ae S hS_meas]
  filter_upwards [hmul_ae] with t hmul ht
  rw [hmul]
  change ∫ τ : ℝ, (k₁.ofConv : ℝ → ℂ) τ * (k₂.ofConv : ℝ → ℂ) (t - τ) = 0
  have hmp : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume := by
    have heq : (fun τ : ℝ ↦ t - τ) = (fun x : ℝ ↦ t + x) ∘ (fun τ : ℝ ↦ -τ) := by
      ext τ; simp [sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_left volume t).comp
      ⟨measurable_neg, Measure.map_neg_eq_self volume⟩
  have h2_shift : ∀ᵐ τ ∂volume, t - τ ∉ S → (k₂.ofConv : ℝ → ℂ) (t - τ) = 0 :=
    hmp.quasiMeasurePreserving.ae h2'
  have hint_zero :
      (fun τ : ℝ ↦ (k₁.ofConv : ℝ → ℂ) τ * (k₂.ofConv : ℝ → ℂ) (t - τ)) =ᵐ[volume]
        fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [h1', h2_shift] with τ hτ1 hτ2
    by_cases hτS : τ ∈ S
    · have hsubS : t - τ ∉ S := fun hsub ↦
        ht (by simpa [add_sub_cancel] using hS_add τ hτS (t - τ) hsub)
      rw [hτ2 hsubS, mul_zero]
    · rw [hτ1 hτS, zero_mul]
  rw [integral_congr_ae hint_zero, integral_zero]

/-- Closed non-unital complex subalgebra of `L1ConvStarAlgebra ℝ` consisting of elements supported
almost everywhere on an additive-semigroup measurable set `S`. -/
def l1SupportedSubalgebra (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) :
    NonUnitalSubalgebra ℂ (L1ConvStarAlgebra ℝ) where
  carrier := {k | IsSupportedOn S k}
  zero_mem' := isSupportedOn_zero S
  add_mem' h₁ h₂ := isSupportedOn_add h₁ h₂
  mul_mem' h₁ h₂ := isSupportedOn_mul hS_meas hS_add h₁ h₂
  smul_mem' c _ h := isSupportedOn_smul c h

theorem isSupportedOn_iff_setIntegral_norm_eq_zero (S : Set ℝ) (k : L1ConvStarAlgebra ℝ) :
    IsSupportedOn S k ↔ ∫ t in Sᶜ, ‖(k.ofConv : ℝ → ℂ) t‖ = 0 := by
  have hint : IntegrableOn (fun t : ℝ ↦ ‖(k.ofConv : ℝ → ℂ) t‖) Sᶜ volume :=
    k.integrable_ofConv.norm.integrableOn
  rw [integral_eq_zero_iff_of_nonneg (fun _ ↦ norm_nonneg _) hint]
  simp only [Pi.zero_apply, norm_eq_zero, IsSupportedOn, Filter.EventuallyEq]

theorem isClosed_l1SupportedSubalgebra (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) :
    IsClosed (l1SupportedSubalgebra S hS_meas hS_add : Set (L1ConvStarAlgebra ℝ)) := by
  let J : L1ConvStarAlgebra ℝ → ℝ := fun k ↦ ∫ t in Sᶜ, ‖(k.ofConv : ℝ → ℂ) t‖
  have hJ_cont : Continuous J := by
    refine Metric.continuous_iff.mpr fun k ε hε ↦ ⟨ε, hε, fun k' hk' ↦ ?_⟩
    rw [dist_eq_norm] at hk'
    have hdiff : |J k' - J k| ≤ ‖k' - k‖ := by
      have hk_int : IntegrableOn (fun t : ℝ ↦ ‖(k.ofConv : ℝ → ℂ) t‖) Sᶜ volume :=
        k.integrable_ofConv.norm.integrableOn
      have hk'_int : IntegrableOn (fun t : ℝ ↦ ‖(k'.ofConv : ℝ → ℂ) t‖) Sᶜ volume :=
        k'.integrable_ofConv.norm.integrableOn
      have hkd_int : IntegrableOn (fun t : ℝ ↦ ‖((k' - k).ofConv : ℝ → ℂ) t‖) Sᶜ volume :=
        (k' - k).integrable_ofConv.norm.integrableOn
      have hsub_ae : (fun t : ℝ ↦ ‖(k'.ofConv : ℝ → ℂ) t - (k.ofConv : ℝ → ℂ) t‖) =ᵐ[
          volume.restrict Sᶜ] fun t : ℝ ↦ ‖((k' - k).ofConv : ℝ → ℂ) t‖ := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub k'.ofConv k.ofConv)] with t ht
        rw [L1ConvStarAlgebra.ofConv_sub, ht, Pi.sub_apply]
      have hle1 : J k' - J k ≤ ‖k' - k‖ := by
        calc J k' - J k = ∫ t in Sᶜ, (‖(k'.ofConv : ℝ → ℂ) t‖ - ‖(k.ofConv : ℝ → ℂ) t‖) :=
              (integral_sub hk'_int hk_int).symm
          _ ≤ ∫ t in Sᶜ, ‖(k'.ofConv : ℝ → ℂ) t - (k.ofConv : ℝ → ℂ) t‖ :=
              integral_mono (hk'_int.sub hk_int) (hkd_int.congr hsub_ae.symm)
                (fun t ↦ norm_sub_norm_le _ _)
          _ = ∫ t in Sᶜ, ‖((k' - k).ofConv : ℝ → ℂ) t‖ := integral_congr_ae hsub_ae
          _ ≤ ∫ t : ℝ, ‖((k' - k).ofConv : ℝ → ℂ) t‖ :=
              setIntegral_le_integral (k' - k).integrable_ofConv.norm
                (.of_forall fun _ ↦ norm_nonneg _)
          _ = ‖k' - k‖ := (L1ConvStarAlgebra.norm_eq_integral _).symm
      have hle2 : J k - J k' ≤ ‖k' - k‖ := by
        rw [norm_sub_rev]
        have hsub_ae' : (fun t : ℝ ↦ ‖(k.ofConv : ℝ → ℂ) t - (k'.ofConv : ℝ → ℂ) t‖) =ᵐ[
            volume.restrict Sᶜ] fun t : ℝ ↦ ‖((k - k').ofConv : ℝ → ℂ) t‖ := by
          filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub k.ofConv k'.ofConv)] with t ht
          rw [L1ConvStarAlgebra.ofConv_sub, ht, Pi.sub_apply]
        have hkd'_int : IntegrableOn (fun t : ℝ ↦ ‖((k - k').ofConv : ℝ → ℂ) t‖) Sᶜ volume :=
          (k - k').integrable_ofConv.norm.integrableOn
        calc J k - J k' = ∫ t in Sᶜ, (‖(k.ofConv : ℝ → ℂ) t‖ - ‖(k'.ofConv : ℝ → ℂ) t‖) :=
              (integral_sub hk_int hk'_int).symm
          _ ≤ ∫ t in Sᶜ, ‖(k.ofConv : ℝ → ℂ) t - (k'.ofConv : ℝ → ℂ) t‖ :=
              integral_mono (hk_int.sub hk'_int) (hkd'_int.congr hsub_ae'.symm)
                (fun t ↦ norm_sub_norm_le _ _)
          _ = ∫ t in Sᶜ, ‖((k - k').ofConv : ℝ → ℂ) t‖ := integral_congr_ae hsub_ae'
          _ ≤ ∫ t : ℝ, ‖((k - k').ofConv : ℝ → ℂ) t‖ :=
              setIntegral_le_integral (k - k').integrable_ofConv.norm
                (.of_forall fun _ ↦ norm_nonneg _)
          _ = ‖k - k'‖ := (L1ConvStarAlgebra.norm_eq_integral _).symm
      exact abs_sub_le_iff.2 ⟨hle1, hle2⟩
    exact lt_of_le_of_lt hdiff hk'
  have hset : (l1SupportedSubalgebra S hS_meas hS_add : Set (L1ConvStarAlgebra ℝ)) = J ⁻¹' {0} := by
    ext k
    exact isSupportedOn_iff_setIntegral_norm_eq_zero S k
  rw [hset]
  exact isClosed_singleton.preimage hJ_cont

/-- Image of `l1SupportedSubalgebra S` under `fourierC₀Angle` in `C₀(ℝ, ℂ)`. -/
def wienerSubalgebraAngleSupported (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) : NonUnitalSubalgebra ℂ C₀(ℝ, ℂ) :=
  (l1SupportedSubalgebra S hS_meas hS_add).map fourierC₀Angle.toNonUnitalAlgHom

theorem mem_wienerSubalgebraAngleSupported_iff (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (f : C₀(ℝ, ℂ)) :
    f ∈ wienerSubalgebraAngleSupported S hS_meas hS_add ↔
      ∃ k : L1ConvStarAlgebra ℝ, IsSupportedOn S k ∧ fourierC₀Angle k = f := by
  simp only [wienerSubalgebraAngleSupported, NonUnitalSubalgebra.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

/-- Non-closedness of `wienerSubalgebraAngleSupported S` in `C₀(ℝ, ℂ)` whenever `S` contains a
left half-line `(-∞, c)`, proved via Banach's Open Mapping Theorem and truncated left-shifted
`L¹` approximations reducing to `Real.not_exists_norm_le_fourierTransformC₀`. -/
theorem not_isClosed_wienerSubalgebraAngle_supported (S : Set ℝ) (hS_meas : MeasurableSet S)
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (c : ℝ) (hc : Set.Iio c ⊆ S) :
    ¬ IsClosed (wienerSubalgebraAngleSupported S hS_meas hS_add : Set C₀(ℝ, ℂ)) := by
  intro hclosed
  let L1S := l1SupportedSubalgebra S hS_meas hS_add
  let WS := wienerSubalgebraAngleSupported S hS_meas hS_add
  have hcompleteL1 : CompleteSpace L1S :=
    (isClosed_l1SupportedSubalgebra S hS_meas hS_add).completeSpace_coe
  have hcompleteWS : CompleteSpace WS := hclosed.completeSpace_coe
  let Φ : L1S →L[ℂ] WS :=
    LinearMap.mkContinuous
      { toFun k := ⟨fourierC₀Angle (k : L1ConvStarAlgebra ℝ),
          (mem_wienerSubalgebraAngleSupported_iff S hS_meas hS_add _).2 ⟨k, k.2, rfl⟩⟩
        map_add' k₁ k₂ := Subtype.ext (map_add fourierC₀Angle _ _)
        map_smul' z k := Subtype.ext (map_smul fourierC₀Angle z _) }
      1 fun k ↦ by
        change ‖fourierC₀Angle (k : L1ConvStarAlgebra ℝ)‖ ≤ 1 * ‖(k : L1ConvStarAlgebra ℝ)‖
        simpa only [one_mul] using norm_fourierC₀Angle_le (k : L1ConvStarAlgebra ℝ)
  have hsurj : Function.Surjective Φ := by
    rintro ⟨f, hf⟩
    obtain ⟨k, hk, rfl⟩ := (mem_wienerSubalgebraAngleSupported_iff S hS_meas hS_add f).1 hf
    exact ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨C, _, hbound⟩ := Φ.exists_preimage_norm_le hsurj
  let M : ℝ := max C 0 + 1
  have hM_pos : 0 < M := by positivity
  have hrev_S : ∀ k : L1ConvStarAlgebra ℝ, IsSupportedOn S k → ‖k‖ ≤ M * ‖fourierC₀Angle k‖ := by
    intro k hk
    obtain ⟨x, hx, hxnorm⟩ := hbound (Φ ⟨k, hk⟩)
    have hxk : (x : L1ConvStarAlgebra ℝ) = k :=
      fourierC₀Angle_injective (congrArg Subtype.val hx)
    have h1 : ‖k‖ ≤ C * ‖fourierC₀Angle k‖ := by
      simpa [Φ, hxk] using hxnorm
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (norm_nonneg _))
  apply Real.not_exists_norm_le_fourierTransformC₀ (V := ℝ)
  refine ⟨M, fun a ↦ ?_⟩
  let bFun : ℕ → ℝ → ℂ := fun n t ↦ Set.indicator (Set.Icc (-(n : ℝ)) n) (a.ofConv : ℝ → ℂ) t
  have hb_int : ∀ n : ℕ, Integrable (bFun n) volume := fun n ↦
    a.integrable_ofConv.indicator measurableSet_Icc
  let b : ℕ → L1ConvStarAlgebra ℝ := fun n ↦ L1ConvStarAlgebra.ofIntegrable (bFun n) (hb_int n)
  have hb_bound : ∀ n : ℕ, ‖b n‖ ≤ M * ‖fourierC₀Angle (b n)‖ := by
    intro n
    let d : ℝ := c - (n : ℝ) - 1
    let kFun : ℝ → ℂ := fun t ↦ bFun n (t + -d)
    have hmp : MeasurePreserving (MeasurableEquiv.addRight (-d)) volume volume :=
      measurePreserving_add_right volume (-d)
    have hk_int : Integrable kFun volume :=
      (hmp.integrable_comp_emb (MeasurableEquiv.addRight (-d)).measurableEmbedding).2 (hb_int n)
    let k : L1ConvStarAlgebra ℝ := L1ConvStarAlgebra.ofIntegrable kFun hk_int
    have hk_supp : IsSupportedOn S k := by
      rw [isSupportedOn_iff_ae S hS_meas]
      filter_upwards [L1ConvStarAlgebra.coeFn_ofIntegrable kFun hk_int] with t ht htS
      rw [ht]
      dsimp only [kFun, bFun]
      apply Set.indicator_of_notMem
      intro hmem
      apply htS
      apply hc
      change t < c
      linarith [hmem.2]
    have hnorm_k : ‖k‖ = ‖b n‖ := by
      rw [L1ConvStarAlgebra.norm_ofIntegrable, L1ConvStarAlgebra.norm_ofIntegrable]
      exact hmp.integral_comp' (g := fun u : ℝ ↦ ‖bFun n u‖)
    have hshift_eq : ∀ s : ℝ,
        ∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * kFun t =
          Complex.exp (-(s * d : ℂ) * Complex.I) *
            ∫ u : ℝ, Complex.exp (-(s * u : ℂ) * Complex.I) * bFun n u := by
      intro s
      have hsub : (fun t : ℝ ↦ Complex.exp (-(s * t : ℂ) * Complex.I) * kFun t) =
          fun t : ℝ ↦ Complex.exp (-(s * d : ℂ) * Complex.I) *
            (Complex.exp (-(s * (((MeasurableEquiv.addRight (-d) t : ℝ) : ℂ))) * Complex.I) *
              bFun n (MeasurableEquiv.addRight (-d) t)) := by
        ext t
        dsimp only [kFun, MeasurableEquiv.coe_addRight, Equiv.coe_addRight]
        rw [← mul_assoc, ← Complex.exp_add]
        congr 2
        push_cast
        ring
      rw [hsub, integral_const_mul]
      congr 1
      exact hmp.integral_comp'
        (g := fun u : ℝ ↦ Complex.exp (-(s * u : ℂ) * Complex.I) * bFun n u)
    have hnorm_ft : ‖fourierC₀Angle k‖ = ‖fourierC₀Angle (b n)‖ := by
      refine le_antisymm ?_ ?_
      · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
        dsimp only [k, b]
        rw [fourierC₀Angle_ofIntegrable_apply, hshift_eq s, norm_mul]
        have hexp_norm : ‖Complex.exp (-(s * d : ℂ) * Complex.I)‖ = 1 := by
          have hreal : -(s * d : ℂ) * Complex.I = (((-(s * d) : ℝ) : ℂ) * Complex.I) := by
            push_cast; ring
          rw [hreal, Complex.norm_exp_ofReal_mul_I]
        rw [hexp_norm, one_mul, ← fourierC₀Angle_ofIntegrable_apply (bFun n) (hb_int n) s]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm (fourierC₀Angle (b n)) s
      · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
        dsimp only [b]
        rw [fourierC₀Angle_ofIntegrable_apply]
        have hnorm_pt : ‖∫ u : ℝ, Complex.exp (-(s * u : ℂ) * Complex.I) * bFun n u‖ =
            ‖∫ t : ℝ, Complex.exp (-(s * t : ℂ) * Complex.I) * kFun t‖ := by
          rw [hshift_eq s, norm_mul]
          have hexp_norm : ‖Complex.exp (-(s * d : ℂ) * Complex.I)‖ = 1 := by
            have hreal : -(s * d : ℂ) * Complex.I = (((-(s * d) : ℝ) : ℂ) * Complex.I) := by
              push_cast; ring
            rw [hreal, Complex.norm_exp_ofReal_mul_I]
          rw [hexp_norm, one_mul]
        rw [hnorm_pt, ← fourierC₀Angle_ofIntegrable_apply kFun hk_int s]
        exact ZeroAtInftyContinuousMap.norm_coe_le_norm (fourierC₀Angle k) s
    rw [← hnorm_k, ← hnorm_ft]
    exact hrev_S k hk_supp
  have hb_tendsto : Tendsto b atTop (𝓝 a) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_diff : ∀ n : ℕ, ‖b n - a‖ = ∫ t : ℝ, ‖bFun n t - (a.ofConv : ℝ → ℂ) t‖ := by
      intro n
      rw [L1ConvStarAlgebra.norm_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (b n).ofConv a.ofConv,
        L1ConvStarAlgebra.coeFn_ofIntegrable (bFun n) (hb_int n)] with t hsub hb_ae
      rw [L1ConvStarAlgebra.ofConv_sub, hsub, Pi.sub_apply, hb_ae]
    simp_rw [hnorm_diff]
    have hlim := tendsto_integral_of_dominated_convergence (fun t : ℝ ↦ ‖(a.ofConv : ℝ → ℂ) t‖)
      (fun n ↦ ((hb_int n).sub a.integrable_ofConv).norm.aestronglyMeasurable)
      a.integrable_ofConv.norm
      (fun n ↦ ae_of_all _ fun t ↦ by
        dsimp only [Pi.sub_apply]
        by_cases ht : t ∈ Set.Icc (-(n : ℝ)) n <;> simp [bFun, ht])
      (ae_of_all _ fun t ↦ by
        obtain ⟨N, hN⟩ := exists_nat_ge |t|
        have hev : ∀ᶠ n in atTop, ‖bFun n t - (a.ofConv : ℝ → ℂ) t‖ = 0 := by
          filter_upwards [eventually_ge_atTop N] with n hn
          have hle : |t| ≤ (n : ℝ) := hN.trans (Nat.cast_le.2 hn)
          have ht_mem : t ∈ Set.Icc (-(n : ℝ)) n := abs_le.1 hle
          simp [bFun, ht_mem]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    simpa only [Pi.sub_apply, integral_zero] using hlim
  have hft_tendsto : Tendsto (fun n ↦ fourierC₀Angle (b n)) atTop (𝓝 (fourierC₀Angle a)) := by
    have hcont : Continuous (fourierC₀Angle : L1ConvStarAlgebra ℝ → C₀(ℝ, ℂ)) :=
      AddMonoidHomClass.continuous_of_bound fourierC₀Angle 1 fun x ↦ by
        simpa only [one_mul] using norm_fourierC₀Angle_le x
    exact (hcont.tendsto a).comp hb_tendsto
  have hle_angle : ‖a‖ ≤ M * ‖fourierC₀Angle a‖ :=
    le_of_tendsto_of_tendsto hb_tendsto.norm (hft_tendsto.norm.const_mul M)
      (Eventually.of_forall hb_bound)
  have hnorm_ft_eq : ‖fourierC₀Angle a‖ = ‖Real.fourierTransformC₀ a‖ := by
    refine le_antisymm ?_ ?_
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun s ↦ ?_
      rw [fourierC₀Angle_eq_fourierTransformC₀]
      exact ZeroAtInftyContinuousMap.norm_coe_le_norm (Real.fourierTransformC₀ a) _
    · refine (ZeroAtInftyContinuousMap.norm_le (norm_nonneg _)).2 fun ξ ↦ ?_
      have h := ZeroAtInftyContinuousMap.norm_coe_le_norm (fourierC₀Angle a) (2 * Real.pi * ξ)
      rwa [fourierC₀Angle_eq_fourierTransformC₀,
        mul_div_cancel_left₀ _ Real.two_pi_pos.ne'] at h
  rwa [hnorm_ft_eq] at hle_angle

end L1SupportedSubalgebra

end Papers.arxiv_2306_14000

end

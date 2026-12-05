module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "A continuous field of Roe
   algebras", arXiv:2312.09363 (2025-03-05 revision), https://arxiv.org/abs/2312.09363. Original
   paper copyright (c) 2023-2025 V. Manuilov, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author is
   implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Topology.Perfect
public import Mathlib.Topology.Sets.Closeds

import PaperLib.Topology.MetricSpace.SeparatedSet
import Mathlib.Topology.Algebra.Module.PerfectSpace
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Space of Controlled Delone Sets

This module formalizes Section 1 of V. Manuilov, *A continuous field of Roe algebras*,
`arXiv:2312.09363` (2025-03-05 revision): `r`-discrete and `R`-dense subsets, `(r, R)`-Delone
and Delone subsets of metric spaces, Zorn existence of `(r, r)`-Delone sets, the separation and
covering-radius invariants `r(D)` and `R(D)`, control functions and controlled Delone sets, the
Smilansky–Solomon Chabauty metric on closed subsets, compactness of the augmented space
`\overline{\mathcal D}_F` over proper metric spaces, convergence `R(D_n) → 0` along sequences
`D_n → X` over metric spaces without isolated points, concrete positive witnesses on `ℝ`, and
counterexamples documenting the strict-positivity condition on control functions.

## Main declarations

* `IsRDiscrete`, `IsRDense`, `IsDeloneWith`, `IsDeloneSet`:
  `r`-discreteness, `R`-density, `(r, R)`-Delone sets, and Delone sets in a metric space.
* `IsDeloneSet.isClosed`, `IsDeloneSet.nonempty`, `IsDeloneSet.ne_univ`,
  `exists_isDeloneWith`, `exists_isDeloneSet`: basic topological properties and
  Zorn existence of Delone sets.
* `deloneSep`, `deloneCovRad`: guarded extended-real separation `r(D) : ℝ≥0∞`
  (`⊤` on subsingletons) and covering radius `R(D) : ℝ`.
* `IsLiteralControlFun`, `IsControlFun`, `IsControlledDelone`,
  `controlledDelone_mono`: literal and strictly positive control functions on `[0, 1]` and
  monotonicity of controlled Delone sets.
* `ChabautyMetricCloseds`, `smilanskySolomonDist`,
  `instMetricSpaceChabautyMetricCloseds`, `controlledDeloneSpace`,
  `controlledDeloneClosure`: the Smilansky–Solomon Chabauty metric space of closed subsets
  and the spaces `\mathcal D_F` and `\overline{\mathcal D}_F = \mathcal D_F ∪ \{X\}`.
* `isCompact_controlledDeloneClosure`,
  `tendsto_deloneCovRad_zero_of_tendsto_univ`: compactness of `\overline{\mathcal D}_F` for
  proper `X` and vanishing covering radius along sequences in `\mathcal D_F` converging to `X`
  when `X` has no isolated points.
* `halfControlFun`, `isControlFun_halfControlFun`, `scaledIntDelone`,
  `scaledIntChabauty`, `mem_controlledDeloneSpace_scaledIntDelone`,
  `tendsto_scaledIntDelone_univ`, `tendsto_deloneCovRad_scaledIntDelone_zero`:
  explicit controlled Delone witnesses on `ℝ` converging to `ℝ`.
* `zeroHalfControlFun`, `isLiteralControlFun_zeroHalfControlFun`,
  `realizable_zeroHalfControlFun`,
  `not_isCompact_controlledDeloneClosure_zeroHalfControlFun`,
  `exists_not_tendsto_deloneCovRad_zero_zeroHalfControlFun`: counterexamples on `ℝ` for
  control functions vanishing on `(0, 1/2]`.

## Source correspondence

* `\label{S1}` (lines 140–158) — `IsRDiscrete`, `IsRDense`, `IsDeloneWith`,
  `IsDeloneSet`, `exists_isDeloneWith`, `exists_isDeloneSet`,
  `deloneSep`, `deloneCovRad`, `ChabautyMetricCloseds`,
  `smilanskySolomonDist`, `controlledDeloneSpace`, `controlledDeloneClosure`.
* `\label{controlled}` (lines 146–154) — `IsLiteralControlFun`, `IsControlFun`,
  `IsControlledDelone`, `controlledDelone_mono`.
* `\label{S1}` compactness theorem (lines 162–209) — `isCompact_controlledDeloneClosure`.
* `\label{r-R}` (lines 212–227) — `tendsto_deloneCovRad_zero_of_tendsto_univ`.

## Formalization Notes

* Control-function positivity on `(0, 1]` (lines 146–154, 174, 225): line 153 refers to control
  functions `F` satisfying `(c1)` and `(c2)` (referencing conditions from `[Lobachevskii]`), while
  Definition `\label{controlled}` and the realizability remark on line 151 state only monotonicity,
  continuity, `F : [0, 1] → [0, 1]`, and `F(0) = 0` (`IsLiteralControlFun`). The proofs on
  lines 174 (`F(α) > 0` for `α > 0`) and 225 (`r(D_n) → 0` implies `R(D_n) → 0`) use strict
  positivity `0 < F(R)` for `R ∈ (0, 1]` (`IsControlFun`). Without strict positivity on
  `(0, 1]`, `zeroHalfControlFun` (`t ↦ max 0 (t - 1/2)`) satisfies both
  `isLiteralControlFun_zeroHalfControlFun` and `realizable_zeroHalfControlFun` on
  `ℝ`, yet refutes both compactness
  (`not_isCompact_controlledDeloneClosure_zeroHalfControlFun`) and `R(D_n) → 0`
  (`exists_not_tendsto_deloneCovRad_zero_zeroHalfControlFun`).
-/

@[expose] public section

open Filter Set TopologicalSpace
open scoped ENNReal Topology

open Metric
namespace Papers.arxiv_2312_09363

/-! ### Delone sets and Zorn existence -/

section DeloneDefs

variable {X : Type*} [MetricSpace X]

/-- A subset `D` of a metric space is *`r`-discrete* if any two distinct points of `D` have
distance at least `r`. -/
def IsRDiscrete (r : ℝ) (D : Set X) : Prop :=
  ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r ≤ dist x y

lemma isRDiscrete_def (r : ℝ) (D : Set X) :
    IsRDiscrete r D = ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r ≤ dist x y := rfl

@[simp, grind =]
lemma isRDiscrete_iff {r : ℝ} {D : Set X} :
    IsRDiscrete r D ↔ ∀ x ∈ D, ∀ y ∈ D, x ≠ y → r ≤ dist x y := Iff.rfl

/-- A subset `D` of a metric space is *`R`-dense* if every point of `X` lies within distance at
most `R` of some point of `D`. -/
def IsRDense (R : ℝ) (D : Set X) : Prop :=
  ∀ x : X, ∃ y ∈ D, dist x y ≤ R

lemma isRDense_def (R : ℝ) (D : Set X) :
    IsRDense R D = ∀ x : X, ∃ y ∈ D, dist x y ≤ R := rfl

@[simp, grind =]
lemma isRDense_iff {R : ℝ} {D : Set X} :
    IsRDense R D ↔ ∀ x : X, ∃ y ∈ D, dist x y ≤ R := Iff.rfl

/-- A subset `D` of a metric space is an *`(r, R)`-Delone set* if `0 < r`, `0 < R`, `D` is
`r`-discrete, and `D` is `R`-dense. -/
def IsDeloneWith (r R : ℝ) (D : Set X) : Prop :=
  0 < r ∧ 0 < R ∧ IsRDiscrete r D ∧ IsRDense R D

lemma isDeloneWith_def (r R : ℝ) (D : Set X) :
    IsDeloneWith r R D = (0 < r ∧ 0 < R ∧ IsRDiscrete r D ∧ IsRDense R D) := rfl

@[simp, grind =]
lemma isDeloneWith_iff {r R : ℝ} {D : Set X} :
    IsDeloneWith r R D ↔ 0 < r ∧ 0 < R ∧ IsRDiscrete r D ∧ IsRDense R D := Iff.rfl

/-- A subset `D` of a metric space is a *Delone set* if it is an `(r, R)`-Delone set for some
`r, R > 0`. -/
def IsDeloneSet (D : Set X) : Prop :=
  ∃ r R, IsDeloneWith r R D

lemma isDeloneSet_def (D : Set X) :
    IsDeloneSet D = ∃ r R, IsDeloneWith r R D := rfl

@[simp, grind =]
lemma isDeloneSet_iff {D : Set X} :
    IsDeloneSet D ↔ ∃ r R, IsDeloneWith r R D := Iff.rfl

end DeloneDefs

section DeloneBasic

variable {X : Type*} [MetricSpace X]

/-- Any subset of an `r`-discrete set is `r`-discrete. -/
theorem IsRDiscrete.subset {r : ℝ} {D₁ D₂ : Set X} (hD : IsRDiscrete r D₂) (h : D₁ ⊆ D₂) :
    IsRDiscrete r D₁ :=
  fun x hx y hy hne ↦ hD x (h hx) y (h hy) hne

/-- Decreasing the separation threshold preserves `r`-discreteness. -/
theorem IsRDiscrete.anti {r₁ r₂ : ℝ} {D : Set X} (hD : IsRDiscrete r₂ D) (hr : r₁ ≤ r₂) :
    IsRDiscrete r₁ D :=
  fun x hx y hy hne ↦ hr.trans (hD x hx y hy hne)

/-- Increasing the covering radius preserves `R`-density. -/
theorem IsRDense.mono {R₁ R₂ : ℝ} {D : Set X} (hD : IsRDense R₁ D) (hR : R₁ ≤ R₂) :
    IsRDense R₂ D := fun x ↦
  let ⟨y, hy, hxy⟩ := hD x
  ⟨y, hy, hxy.trans hR⟩

/-- Any superset of an `R`-dense set is `R`-dense. -/
theorem IsRDense.mono_set {R : ℝ} {D₁ D₂ : Set X} (hD : IsRDense R D₁) (h : D₁ ⊆ D₂) :
    IsRDense R D₂ := fun x ↦
  let ⟨y, hy, hxy⟩ := hD x
  ⟨y, h hy, hxy⟩

/-- Every `r`-discrete subset with `0 < r` is closed. -/
theorem IsRDiscrete.isClosed {r : ℝ} {D : Set X} (hr : 0 < r) (hD : IsRDiscrete r D) :
    IsClosed D := by
  rw [← closure_subset_iff_isClosed]
  intro x hx
  by_contra hxD
  obtain ⟨y, hyD, hxy⟩ := Metric.mem_closure_iff.mp hx (r / 2) (half_pos hr)
  have hne_xy : x ≠ y := fun h ↦ hxD (h ▸ hyD)
  have hpos : 0 < min (r / 2) (dist x y) := lt_min (half_pos hr) (dist_pos.mpr hne_xy)
  obtain ⟨z, hzD, hxz⟩ := Metric.mem_closure_iff.mp hx (min (r / 2) (dist x y)) hpos
  have hne_zy : z ≠ y := fun hzy ↦
    (lt_of_lt_of_le (hzy ▸ hxz) (min_le_right _ _)).false
  have hz_lt : dist x z < r / 2 := lt_of_lt_of_le hxz (min_le_left _ _)
  have htri : dist z y ≤ dist z x + dist x y := dist_triangle z x y
  rw [dist_comm z x] at htri
  linarith [hD z hzD y hyD hne_zy]

/-- Every `(r, R)`-Delone set is a Delone set. -/
theorem IsDeloneWith.isDeloneSet {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    IsDeloneSet D := ⟨r, R, hD⟩

/-- Every `(r, R)`-Delone set is closed. -/
theorem IsDeloneWith.isClosed {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    IsClosed D := hD.2.2.1.isClosed hD.1

/-- Every Delone set in a metric space is closed. -/
theorem IsDeloneSet.isClosed {D : Set X} (hD : IsDeloneSet D) : IsClosed D :=
  let ⟨_, _, hrR⟩ := hD; hrR.isClosed

/-- An `(r, r)`-Delone set exists for each `r > 0` by Zorn's lemma. -/
theorem exists_isDeloneWith {r : ℝ} (hr : 0 < r) : ∃ D : Set X, IsDeloneWith r r D := by
  obtain ⟨D, -, hsep, hcov, -⟩ := Metric.exists_maximal_isSeparatedBy (C := (Set.univ : Set X)) hr
  refine ⟨D, hr, hr, fun x hx y hy hne ↦ hsep hx hy hne, fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
  exact ⟨y, hy, (Metric.mem_ball.mp hxy).le⟩

end DeloneBasic

/-- Every metric space admits a Delone subset. -/
theorem exists_isDeloneSet (X : Type*) [MetricSpace X] : ∃ D : Set X, IsDeloneSet D :=
  let ⟨D, hD⟩ := exists_isDeloneWith (X := X) zero_lt_one
  ⟨D, hD.isDeloneSet⟩

section DeloneNonempty

variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- In a nonempty metric space, every Delone set is nonempty. -/
theorem IsDeloneSet.nonempty {D : Set X} (hD : IsDeloneSet D) : D.Nonempty := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨_, R, -, -, -, hdense⟩ := hD
  obtain ⟨y, hy, -⟩ := hdense x₀
  exact ⟨y, hy⟩

end DeloneNonempty

section DelonePerfect

variable {X : Type*} [MetricSpace X] [Nonempty X] [PerfectSpace X]

/-- In a nonempty metric space without isolated points, no Delone set equals `Set.univ`. -/
theorem IsDeloneSet.ne_univ {D : Set X} (hD : IsDeloneSet D) : D ≠ Set.univ := by
  intro h_univ
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨r, _, hr, -, hdisc, -⟩ := hD
  have hmem : ball x₀ r \ {x₀} ∈ 𝓝[≠] x₀ :=
    sdiff_mem_nhdsWithin_compl (ball_mem_nhds x₀ hr) {x₀}
  obtain ⟨y, hy_ball, hy_ne⟩ := (PerfectSpace.not_isolated x₀).nonempty_of_mem hmem
  have hlt : dist y x₀ < r := mem_ball.mp hy_ball
  have hge : r ≤ dist y x₀ :=
    hdisc y (h_univ ▸ mem_univ y) x₀ (h_univ ▸ mem_univ x₀) (mem_singleton_iff.not.mp hy_ne)
  exact hlt.not_ge hge

end DelonePerfect

/-! ### Guarded separation and covering-radius invariants -/

section DeloneInvariants

variable {X : Type*} [MetricSpace X]

/-- Extended-real separation invariant `r(D)` of a subset `D ⊆ X`, taking the value `⊤` when `D`
is a subsingleton. -/
noncomputable def deloneSep (D : Set X) : ℝ≥0∞ :=
  ⨅ (x : D) (y : D) (_ : (x : X) ≠ y), ENNReal.ofReal (dist x.1 y.1)

lemma deloneSep_def (D : Set X) :
    deloneSep D = ⨅ (x : D) (y : D) (_ : (x : X) ≠ y), ENNReal.ofReal (dist x.1 y.1) := rfl

@[simp] lemma deloneSep_empty : deloneSep (∅ : Set X) = ⊤ := by simp [deloneSep]

@[simp] lemma deloneSep_singleton (x₀ : X) : deloneSep ({x₀} : Set X) = ⊤ := by simp [deloneSep]

/-- For every real threshold `r`, `ENNReal.ofReal r ≤ deloneSep D` holds if and only if `D` is
`r`-discrete. -/
theorem ofReal_le_deloneSep_iff {r : ℝ} {D : Set X} :
    ENNReal.ofReal r ≤ deloneSep D ↔ IsRDiscrete r D := by
  rw [deloneSep_def, le_iInf_iff]
  constructor
  · intro h x hx y hy hne
    have hxy := iInf_le (fun _ : (⟨x, hx⟩ : D).1 ≠ (⟨y, hy⟩ : D).1 ↦
      ENNReal.ofReal (dist x y)) hne
    have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (dist x y) :=
      (h ⟨x, hx⟩).trans ((iInf_le _ ⟨y, hy⟩).trans hxy)
    exact (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hle
  · rintro h ⟨x, hx⟩
    exact le_iInf fun ⟨y, hy⟩ ↦ le_iInf fun hne ↦ ENNReal.ofReal_le_ofReal (h x hx y hy hne)

/-- If `D` is an `(r, R)`-Delone set, then `ENNReal.ofReal r ≤ deloneSep D`. -/
theorem IsDeloneWith.ofReal_le_deloneSep {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    ENNReal.ofReal r ≤ deloneSep D :=
  ofReal_le_deloneSep_iff.mpr hD.2.2.1

/-- Every `(r, R)`-Delone set has strictly positive separation `0 < deloneSep D`. -/
theorem IsDeloneWith.deloneSep_pos {r R : ℝ} {D : Set X} (hD : IsDeloneWith r R D) :
    0 < deloneSep D :=
  (ENNReal.ofReal_pos.mpr hD.1).trans_le hD.ofReal_le_deloneSep

/-- Every Delone set has strictly positive separation `0 < deloneSep D`. -/
theorem IsDeloneSet.deloneSep_pos {D : Set X} (hD : IsDeloneSet D) : 0 < deloneSep D :=
  let ⟨_, _, hrR⟩ := hD; hrR.deloneSep_pos

/-- Covering radius `R(D)` of a subset `D ⊆ X`, defined as the infimum of nonnegative `R` for
which `D` is `R`-dense. -/
noncomputable def deloneCovRad (D : Set X) : ℝ :=
  sInf {R : ℝ | 0 ≤ R ∧ IsRDense R D}

lemma deloneCovRad_def (D : Set X) :
    deloneCovRad D = sInf {R : ℝ | 0 ≤ R ∧ IsRDense R D} := rfl

/-- The covering radius `deloneCovRad D` is always nonnegative. -/
theorem deloneCovRad_nonneg (D : Set X) : 0 ≤ deloneCovRad D :=
  Real.sInf_nonneg fun _ hR ↦ hR.1

/-- Any nonnegative `R` for which `D` is `R`-dense bounds `deloneCovRad D` from above. -/
theorem deloneCovRad_le {D : Set X} {R : ℝ} (hR₀ : 0 ≤ R) (hR : IsRDense R D) :
    deloneCovRad D ≤ R :=
  csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hR₀, hR⟩

/-- Every Delone set `D` is `(deloneCovRad D + ε)`-dense for all `ε > 0`. -/
theorem IsDeloneSet.isRDense_deloneCovRad_add {D : Set X} (hD : IsDeloneSet D) {ε : ℝ}
    (hε : 0 < ε) : IsRDense (deloneCovRad D + ε) D := by
  obtain ⟨_, R, -, hR_pos, -, hR_dense⟩ := hD
  have hne : {R' : ℝ | 0 ≤ R' ∧ IsRDense R' D}.Nonempty := ⟨R, hR_pos.le, hR_dense⟩
  obtain ⟨R', ⟨-, hR'_dense⟩, hlt⟩ :=
    exists_lt_of_csInf_lt hne (lt_add_of_pos_right (deloneCovRad D) hε)
  exact hR'_dense.mono hlt.le

/-- Lower bound criterion for `deloneCovRad D`: if some point `x : X` has distance at least `b`
to every point of a Delone set `D`, then `b ≤ deloneCovRad D`. -/
theorem IsDeloneSet.le_deloneCovRad_of_forall_dist {D : Set X} (hD : IsDeloneSet D) {b : ℝ}
    (x : X) (hx : ∀ y ∈ D, b ≤ dist x y) : b ≤ deloneCovRad D := by
  obtain ⟨_, R, -, hR_pos, -, hR_dense⟩ := hD
  refine le_csInf ⟨R, hR_pos.le, hR_dense⟩ fun R' hR' ↦ ?_
  obtain ⟨y, hy, hxy⟩ := hR'.2 x
  exact (hx y hy).trans hxy

end DeloneInvariants

section DeloneInvariantsNonempty

variable {X : Type*} [MetricSpace X] [Nonempty X]

/-- In a nonempty metric space, `deloneCovRad D` coincides with `sInf {R : ℝ | IsRDense R D}`. -/
theorem deloneCovRad_eq_sInf_isRDense (D : Set X) :
    deloneCovRad D = sInf {R : ℝ | IsRDense R D} := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  rw [deloneCovRad_def]
  congr 1
  ext R
  simp only [mem_ofPred_eq, and_iff_right_iff_imp]
  intro hR
  obtain ⟨y, -, hxy⟩ := hR x₀
  exact dist_nonneg.trans hxy

/-- In a nonempty metric space, any `R` for which `D` is `R`-dense satisfies
`deloneCovRad D ≤ R`. -/
theorem deloneCovRad_le_of_isRDense {D : Set X} {R : ℝ} (hR : IsRDense R D) :
    deloneCovRad D ≤ R := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨y, -, hxy⟩ := hR x₀
  exact deloneCovRad_le (dist_nonneg.trans hxy) hR

end DeloneInvariantsNonempty

section DeloneInvariantsPerfect

variable {X : Type*} [MetricSpace X] [Nonempty X] [PerfectSpace X]

/-- In a nonempty metric space without isolated points, every Delone set has strictly positive
covering radius `0 < deloneCovRad D`. -/
theorem IsDeloneSet.deloneCovRad_pos {D : Set X} (hD : IsDeloneSet D) : 0 < deloneCovRad D := by
  by_contra hnot
  push Not at hnot
  have hzero : deloneCovRad D = 0 := le_antisymm hnot (deloneCovRad_nonneg D)
  refine hD.ne_univ (eq_univ_of_forall fun x ↦ ?_)
  rw [← hD.isClosed.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hdense := hD.isRDense_deloneCovRad_add (half_pos hε)
  rw [hzero, zero_add] at hdense
  obtain ⟨y, hy, hxy⟩ := hdense x
  exact ⟨y, hy, hxy.trans_lt (half_lt_self hε)⟩

end DeloneInvariantsPerfect

/-! ### Control functions and controlled Delone sets -/

/-- A function `F : ℝ → ℝ` is a *literal control function* on `[0, 1]` if it is monotone and
continuous on `[0, 1]`, maps `[0, 1]` into `[0, 1]`, and satisfies `F 0 = 0`. -/
def IsLiteralControlFun (F : ℝ → ℝ) : Prop :=
  MonotoneOn F (Set.Icc 0 1) ∧ ContinuousOn F (Set.Icc 0 1) ∧
    Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) ∧ F 0 = 0

lemma isLiteralControlFun_def (F : ℝ → ℝ) :
    IsLiteralControlFun F = (MonotoneOn F (Set.Icc 0 1) ∧ ContinuousOn F (Set.Icc 0 1) ∧
      Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) ∧ F 0 = 0) := rfl

@[simp, grind =]
lemma isLiteralControlFun_iff {F : ℝ → ℝ} :
    IsLiteralControlFun F ↔ MonotoneOn F (Set.Icc 0 1) ∧ ContinuousOn F (Set.Icc 0 1) ∧
      Set.MapsTo F (Set.Icc 0 1) (Set.Icc 0 1) ∧ F 0 = 0 := Iff.rfl

/-- A function `F : ℝ → ℝ` is a *strictly positive control function* on `[0, 1]` if it is a
literal control function and satisfies `0 < F R` for every `R ∈ (0, 1]`. -/
def IsControlFun (F : ℝ → ℝ) : Prop :=
  IsLiteralControlFun F ∧ ∀ R ∈ Set.Ioc 0 1, 0 < F R

lemma isControlFun_def (F : ℝ → ℝ) :
    IsControlFun F = (IsLiteralControlFun F ∧ ∀ R ∈ Set.Ioc 0 1, 0 < F R) := rfl

@[simp, grind =]
lemma isControlFun_iff {F : ℝ → ℝ} :
    IsControlFun F ↔ IsLiteralControlFun F ∧ ∀ R ∈ Set.Ioc 0 1, 0 < F R := Iff.rfl

section ControlledDelone

variable {X : Type*} [MetricSpace X]

/-- A subset `D ⊆ X` is a *controlled Delone set* with respect to `F` (and unit covering bound)
if `D` is a Delone set with `deloneCovRad D ≤ 1` and `ENNReal.ofReal (F R) ≤ deloneSep D` for
all `R ∈ [0, 1]` satisfying `R ≤ deloneCovRad D`. -/
def IsControlledDelone (F : ℝ → ℝ) (D : Set X) : Prop :=
  IsDeloneSet D ∧ deloneCovRad D ≤ 1 ∧
    ∀ R ∈ Set.Icc 0 1, R ≤ deloneCovRad D → ENNReal.ofReal (F R) ≤ deloneSep D

lemma isControlledDelone_def (F : ℝ → ℝ) (D : Set X) :
    IsControlledDelone F D = (IsDeloneSet D ∧ deloneCovRad D ≤ 1 ∧
      ∀ R ∈ Set.Icc 0 1, R ≤ deloneCovRad D → ENNReal.ofReal (F R) ≤ deloneSep D) := rfl

@[simp, grind =]
lemma isControlledDelone_iff {F : ℝ → ℝ} {D : Set X} :
    IsControlledDelone F D ↔ IsDeloneSet D ∧ deloneCovRad D ≤ 1 ∧
      ∀ R ∈ Set.Icc 0 1, R ≤ deloneCovRad D → ENNReal.ofReal (F R) ≤ deloneSep D := Iff.rfl

/-- Pointwise domination `F₁ ≤ F₂` on `[0, 1]` reverses inclusion of controlled Delone sets:
every Delone set controlled by `F₂` is controlled by `F₁`. -/
theorem controlledDelone_mono {F₁ F₂ : ℝ → ℝ} {D : Set X}
    (hF : ∀ R ∈ Set.Icc 0 1, F₁ R ≤ F₂ R) (hD : IsControlledDelone F₂ D) :
    IsControlledDelone F₁ D :=
  ⟨hD.1, hD.2.1, fun R hR hRcov ↦
    (ENNReal.ofReal_le_ofReal (hF R hR)).trans (hD.2.2 R hR hRcov)⟩

end ControlledDelone

/-! ### Smilansky–Solomon Chabauty metric space of closed subsets -/

/-- Closed subsets of a pointed metric space `(X, x₀)`, equipped with the Smilansky–Solomon
Chabauty metric rather than the global Hausdorff extended metric on `TopologicalSpace.Closeds X`. -/
@[ext]
structure ChabautyMetricCloseds (X : Type*) [MetricSpace X] (x₀ : X) where
  /-- Underlying closed subset of `X`. -/
  toCloseds : Closeds X

namespace ChabautyMetricCloseds

section Basic

variable {X : Type*} [MetricSpace X] {x₀ : X}

/-- `ChabautyMetricCloseds X x₀` embeds into `Set X` via its underlying carrier. -/
instance instSetLike : SetLike (ChabautyMetricCloseds X x₀) X where
  coe D := (D.toCloseds : Set X)
  coe_injective _ _ h := ChabautyMetricCloseds.ext (SetLike.coe_injective h)

@[simp]
lemma coe_toCloseds (D : ChabautyMetricCloseds X x₀) :
    (D.toCloseds : Set X) = (D : Set X) := rfl

/-- Every element of `ChabautyMetricCloseds X x₀` is a closed subset of `X`. -/
theorem isClosed (D : ChabautyMetricCloseds X x₀) : IsClosed (D : Set X) :=
  D.toCloseds.isClosed

/-- Bundle a closed subset of `X` into `ChabautyMetricCloseds X x₀`. -/
def ofIsClosed (S : Set X) (hS : IsClosed S) : ChabautyMetricCloseds X x₀ := ⟨⟨S, hS⟩⟩

@[simp, norm_cast]
lemma coe_ofIsClosed (S : Set X) (hS : IsClosed S) :
    ((ofIsClosed S hS : ChabautyMetricCloseds X x₀) : Set X) = S := rfl

@[simp]
lemma mem_ofIsClosed {S : Set X} {hS : IsClosed S} {x : X} :
    x ∈ (ofIsClosed S hS : ChabautyMetricCloseds X x₀) ↔ x ∈ S := Iff.rfl

/-- The whole ambient space `X` viewed as a point of `ChabautyMetricCloseds X x₀`. -/
def univ : ChabautyMetricCloseds X x₀ := ⟨⊤⟩

@[simp, norm_cast]
lemma coe_univ : ((univ : ChabautyMetricCloseds X x₀) : Set X) = Set.univ := rfl

@[simp]
lemma mem_univ (x : X) : x ∈ (univ : ChabautyMetricCloseds X x₀) := trivial

end Basic

end ChabautyMetricCloseds

section SmilanskySolomonMetric

variable {X : Type*} [MetricSpace X] {x₀ : X}

/-- The Smilansky–Solomon Chabauty distance on `ChabautyMetricCloseds X x₀` with basepoint `x₀`. -/
noncomputable def smilanskySolomonDist (D₁ D₂ : ChabautyMetricCloseds X x₀) : ℝ :=
  sInf ({ε : ℝ | 0 < ε ∧
      (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)} ∪ {1})

lemma smilanskySolomonDist_def (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    smilanskySolomonDist D₁ D₂ =
      sInf ({ε : ℝ | 0 < ε ∧
        (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
        (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)} ∪ {1}) := rfl

private lemma smilanskySolomonSet_nonneg {D₁ D₂ : ChabautyMetricCloseds X x₀} {ε : ℝ}
    (hε : ε ∈ {ε : ℝ | 0 < ε ∧
      (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)} ∪ {1}) :
    0 ≤ ε := by
  rcases hε with ⟨hpos, -, -⟩ | rfl
  · exact hpos.le
  · exact zero_le_one

private lemma bddBelow_smilanskySolomonSet (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    BddBelow ({ε : ℝ | 0 < ε ∧
      (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)} ∪ {1}) :=
  ⟨0, fun _ hε ↦ smilanskySolomonSet_nonneg hε⟩

private lemma nonempty_smilanskySolomonSet (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    ({ε : ℝ | 0 < ε ∧
      (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)} ∪ {1}).Nonempty :=
  ⟨1, Or.inr rfl⟩

/-- `smilanskySolomonDist` is bounded above by `1`. -/
theorem smilanskySolomonDist_le_one (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    smilanskySolomonDist D₁ D₂ ≤ 1 :=
  csInf_le (bddBelow_smilanskySolomonSet D₁ D₂) (Or.inr rfl)

/-- `smilanskySolomonDist` is nonnegative. -/
theorem smilanskySolomonDist_nonneg (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    0 ≤ smilanskySolomonDist D₁ D₂ :=
  Real.sInf_nonneg fun _ hε ↦ smilanskySolomonSet_nonneg hε

private lemma smilanskySolomonDist_le_of_inclusions {D₁ D₂ : ChabautyMetricCloseds X x₀} {ε : ℝ}
    (hε : 0 < ε)
    (h₁₂ : (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X))
    (h₂₁ : (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)) :
    smilanskySolomonDist D₁ D₂ ≤ ε :=
  csInf_le (bddBelow_smilanskySolomonSet D₁ D₂) (Or.inl ⟨hε, h₁₂, h₂₁⟩)

private lemma inclusions_of_smilanskySolomonDist_lt {D₁ D₂ : ChabautyMetricCloseds X x₀} {ε : ℝ}
    (hε1 : ε ≤ 1) (hlt : smilanskySolomonDist D₁ D₂ < ε) :
    0 < ε ∧
      (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X) := by
  have hε_pos : 0 < ε := (smilanskySolomonDist_nonneg D₁ D₂).trans_lt hlt
  obtain ⟨δ, hδ_mem, hδ_lt⟩ :=
    exists_lt_of_csInf_lt (nonempty_smilanskySolomonSet D₁ D₂) hlt
  rcases hδ_mem with ⟨hδ_pos, h₁₂, h₂₁⟩ | rfl
  · have hball : ball x₀ (1 / ε) ⊆ ball x₀ (1 / δ) :=
      ball_subset_ball (one_div_le_one_div_of_le hδ_pos hδ_lt.le)
    refine ⟨hε_pos, ?_, ?_⟩
    · exact (inter_subset_inter_right _ hball).trans (h₁₂.trans (thickening_mono hδ_lt.le _))
    · exact (inter_subset_inter_right _ hball).trans (h₂₁.trans (thickening_mono hδ_lt.le _))
  · exact absurd (hδ_lt.trans_le hε1) (lt_irrefl 1)

/-- Self-distance under `smilanskySolomonDist` vanishes. -/
theorem smilanskySolomonDist_self (D : ChabautyMetricCloseds X x₀) :
    smilanskySolomonDist D D = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (smilanskySolomonDist_nonneg D D)
  rw [zero_add]
  have hsub : (D : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D : Set X) :=
    inter_subset_left.trans (self_subset_thickening hε _)
  exact smilanskySolomonDist_le_of_inclusions hε hsub hsub

/-- `smilanskySolomonDist` is symmetric. -/
theorem smilanskySolomonDist_comm (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    smilanskySolomonDist D₁ D₂ = smilanskySolomonDist D₂ D₁ := by
  simp only [smilanskySolomonDist_def, and_comm]

private lemma step_inclusion_smilanskySolomon {S₁ S₂ S₃ : Set X} {ε₁ ε₂ : ℝ}
    (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (hsum : ε₁ + ε₂ ≤ 1)
    (h₁₂ : S₁ ∩ ball x₀ (1 / ε₁) ⊆ thickening ε₁ S₂)
    (h₂₃ : S₂ ∩ ball x₀ (1 / ε₂) ⊆ thickening ε₂ S₃) :
    S₁ ∩ ball x₀ (1 / (ε₁ + ε₂)) ⊆ thickening (ε₁ + ε₂) S₃ := by
  rintro x ⟨hx₁, hx_ball⟩
  have hε_sum_pos : 0 < ε₁ + ε₂ := add_pos hε₁ hε₂
  have hx_ball₁ : x ∈ ball x₀ (1 / ε₁) :=
    ball_subset_ball (one_div_le_one_div_of_le hε₁ (le_add_of_nonneg_right hε₂.le)) hx_ball
  obtain ⟨y, hy₂, hxy⟩ := mem_thickening_iff.mp (h₁₂ ⟨hx₁, hx_ball₁⟩)
  have h_inv_ineq : ε₁ + 1 / (ε₁ + ε₂) ≤ 1 / ε₂ := by
    have hprod_pos : 0 < ε₂ * (ε₁ + ε₂) := mul_pos hε₂ hε_sum_pos
    have hε₂_le : ε₂ ≤ 1 := (le_add_of_nonneg_left hε₁.le).trans hsum
    have hprod_le_one : ε₂ * (ε₁ + ε₂) ≤ 1 := by nlinarith
    have hmul_le : ε₁ * (ε₂ * (ε₁ + ε₂)) + ε₂ ≤ ε₁ + ε₂ := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul_le hprod_pos.le
    have h_lhs : (ε₁ * (ε₂ * (ε₁ + ε₂)) + ε₂) / (ε₂ * (ε₁ + ε₂)) = ε₁ + 1 / (ε₁ + ε₂) := by
      field_simp
    have h_rhs : (ε₁ + ε₂) / (ε₂ * (ε₁ + ε₂)) = 1 / ε₂ := by field_simp
    rwa [h_lhs, h_rhs] at hdiv
  have hy_ball₂ : y ∈ ball x₀ (1 / ε₂) := by
    rw [mem_ball] at hx_ball ⊢
    have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
    rw [dist_comm y x] at htri
    linarith
  obtain ⟨z, hz₃, hyz⟩ := mem_thickening_iff.mp (h₂₃ ⟨hy₂, hy_ball₂⟩)
  exact mem_thickening_iff.mpr ⟨z, hz₃, (dist_triangle x y z).trans_lt (add_lt_add hxy hyz)⟩

/-- Triangle inequality for `smilanskySolomonDist`. -/
theorem smilanskySolomonDist_triangle (D₁ D₂ D₃ : ChabautyMetricCloseds X x₀) :
    smilanskySolomonDist D₁ D₃ ≤ smilanskySolomonDist D₁ D₂ + smilanskySolomonDist D₂ D₃ := by
  by_cases hge : 1 ≤ smilanskySolomonDist D₁ D₂ + smilanskySolomonDist D₂ D₃
  · exact (smilanskySolomonDist_le_one D₁ D₃).trans hge
  · push Not at hge
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    set b := smilanskySolomonDist D₁ D₂ + smilanskySolomonDist D₂ D₃
    set δ := min (η / 2) ((1 - b) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hη) (by linarith)
    have hδ_b : δ ≤ (1 - b) / 2 := min_le_right _ _
    obtain ⟨ε₁, hε₁_pos, h₁₂, h₁₂_sub, h₂₁_sub⟩ :
        ∃ ε₁, 0 < ε₁ ∧ ε₁ < smilanskySolomonDist D₁ D₂ + δ ∧
          (D₁ : Set X) ∩ ball x₀ (1 / ε₁) ⊆ thickening ε₁ (D₂ : Set X) ∧
          (D₂ : Set X) ∩ ball x₀ (1 / ε₁) ⊆ thickening ε₁ (D₁ : Set X) := by
      have hlt₁ : smilanskySolomonDist D₁ D₂ < smilanskySolomonDist D₁ D₂ + δ :=
        lt_add_of_pos_right _ hδ_pos
      have hle₁ : smilanskySolomonDist D₁ D₂ + δ ≤ 1 := by
        linarith [smilanskySolomonDist_nonneg D₂ D₃]
      obtain ⟨ε₁, hmem, hlt⟩ :=
        exists_lt_of_csInf_lt (nonempty_smilanskySolomonSet D₁ D₂) hlt₁
      rcases hmem with ⟨hp, ha, hb'⟩ | rfl
      · exact ⟨ε₁, hp, hlt, ha, hb'⟩
      · exact absurd (hlt.trans_le hle₁) (lt_irrefl 1)
    obtain ⟨ε₂, hε₂_pos, hε₂_lt, h₂₃_sub, h₃₂_sub⟩ :
        ∃ ε₂, 0 < ε₂ ∧ ε₂ < smilanskySolomonDist D₂ D₃ + δ ∧
          (D₂ : Set X) ∩ ball x₀ (1 / ε₂) ⊆ thickening ε₂ (D₃ : Set X) ∧
          (D₃ : Set X) ∩ ball x₀ (1 / ε₂) ⊆ thickening ε₂ (D₂ : Set X) := by
      have hlt₂ : smilanskySolomonDist D₂ D₃ < smilanskySolomonDist D₂ D₃ + δ :=
        lt_add_of_pos_right _ hδ_pos
      have hle₂ : smilanskySolomonDist D₂ D₃ + δ ≤ 1 := by
        linarith [smilanskySolomonDist_nonneg D₁ D₂]
      obtain ⟨ε₂, hmem, hlt⟩ :=
        exists_lt_of_csInf_lt (nonempty_smilanskySolomonSet D₂ D₃) hlt₂
      rcases hmem with ⟨hp, ha, hb'⟩ | rfl
      · exact ⟨ε₂, hp, hlt, ha, hb'⟩
      · exact absurd (hlt.trans_le hle₂) (lt_irrefl 1)
    have hsum_le_one : ε₁ + ε₂ ≤ 1 := by linarith
    have h_le : smilanskySolomonDist D₁ D₃ ≤ ε₁ + ε₂ :=
      smilanskySolomonDist_le_of_inclusions (add_pos hε₁_pos hε₂_pos)
        (step_inclusion_smilanskySolomon hε₁_pos hε₂_pos hsum_le_one h₁₂_sub h₂₃_sub)
        (by
          rw [add_comm]
          exact step_inclusion_smilanskySolomon hε₂_pos hε₁_pos
            (by rwa [add_comm]) h₃₂_sub h₂₁_sub)
    have hδ_η : δ ≤ η / 2 := min_le_left _ _
    linarith

private lemma exists_pos_le_one_and_lt_one_div (a d : ℝ) (ha : 0 < a) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ a ∧ ε ≤ 1 ∧ d < 1 / ε := by
  set M : ℝ := max 2 (d + 1)
  have hM : 0 < M := lt_of_lt_of_le two_pos (le_max_left _ _)
  set ε : ℝ := min a (1 / M)
  have hε : 0 < ε := lt_min ha (one_div_pos.mpr hM)
  have hε_inv : M ≤ 1 / ε := by
    have h1 : ε * M ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le).trans_eq
      (one_div_mul_cancel hM.ne')
    rwa [le_div_iff₀' hε]
  refine ⟨ε, hε, min_le_left _ _, ?_, ?_⟩
  · have h1M : (1 : ℝ) ≤ M := (by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _)
    exact (min_le_right _ _).trans (div_le_one_of_le₀ h1M hM.le)
  · exact (lt_add_one d).trans_le ((le_max_right 2 (d + 1)).trans hε_inv)

private lemma subset_of_smilanskySolomonDist_eq_zero {D₁ D₂ : ChabautyMetricCloseds X x₀}
    (h : smilanskySolomonDist D₁ D₂ = 0) : (D₁ : Set X) ⊆ (D₂ : Set X) := by
  intro x hx
  rw [← D₂.isClosed.closure_eq, Metric.mem_closure_iff]
  intro δ hδ
  obtain ⟨η, hη_pos, hη_le, hη_one, hx_lt⟩ :=
    exists_pos_le_one_and_lt_one_div (δ / 2) (dist x x₀) (half_pos hδ)
  obtain ⟨-, h₁₂, -⟩ := inclusions_of_smilanskySolomonDist_lt hη_one (h ▸ hη_pos)
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp (h₁₂ ⟨hx, mem_ball.mpr hx_lt⟩)
  exact ⟨y, hy, hxy.trans (hη_le.trans_lt (half_lt_self hδ))⟩

/-- Closed sets at zero `smilanskySolomonDist` are equal. -/
theorem eq_of_smilanskySolomonDist_eq_zero {D₁ D₂ : ChabautyMetricCloseds X x₀}
    (h : smilanskySolomonDist D₁ D₂ = 0) : D₁ = D₂ := by
  refine SetLike.coe_injective (Subset.antisymm (subset_of_smilanskySolomonDist_eq_zero h) ?_)
  exact subset_of_smilanskySolomonDist_eq_zero ((smilanskySolomonDist_comm D₂ D₁).trans h)

/-- `ChabautyMetricCloseds X x₀` is a metric space under `smilanskySolomonDist`. -/
noncomputable instance instMetricSpaceChabautyMetricCloseds :
    MetricSpace (ChabautyMetricCloseds X x₀) where
  dist := smilanskySolomonDist
  dist_self := smilanskySolomonDist_self
  dist_comm := smilanskySolomonDist_comm
  dist_triangle := smilanskySolomonDist_triangle
  eq_of_dist_eq_zero := eq_of_smilanskySolomonDist_eq_zero

/-- Explicit unfolding of `dist` on `ChabautyMetricCloseds X x₀` as `smilanskySolomonDist`. -/
lemma dist_chabautyMetricCloseds_def (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    dist D₁ D₂ = smilanskySolomonDist D₁ D₂ := rfl

/-- Every distance in `ChabautyMetricCloseds X x₀` is at most `1`. -/
theorem dist_chabautyMetricCloseds_le_one (D₁ D₂ : ChabautyMetricCloseds X x₀) :
    dist D₁ D₂ ≤ 1 :=
  smilanskySolomonDist_le_one D₁ D₂

/-- Upper bound criterion for distance in `ChabautyMetricCloseds X x₀`. -/
theorem dist_le_of_inter_ball_subset_thickening {D₁ D₂ : ChabautyMetricCloseds X x₀} {ε : ℝ}
    (hε : 0 < ε)
    (h₁₂ : (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X))
    (h₂₁ : (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X)) :
    dist D₁ D₂ ≤ ε :=
  smilanskySolomonDist_le_of_inclusions hε h₁₂ h₂₁

/-- Mutual thickening inclusions on `ball x₀ (1 / ε)` deduced from `dist D₁ D₂ < ε` with `ε ≤ 1`. -/
theorem inter_ball_subset_thickening_of_dist_lt {D₁ D₂ : ChabautyMetricCloseds X x₀} {ε : ℝ}
    (hε1 : ε ≤ 1) (hlt : dist D₁ D₂ < ε) :
    (D₁ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₂ : Set X) ∧
      (D₂ : Set X) ∩ ball x₀ (1 / ε) ⊆ thickening ε (D₁ : Set X) :=
  (inclusions_of_smilanskySolomonDist_lt hε1 hlt).2

end SmilanskySolomonMetric

section ControlledDeloneSpaces

/-- The subset `\mathcal D_F` of `ChabautyMetricCloseds X x₀` consisting of Delone sets with
covering radius at most `1` controlled by `F`. -/
def controlledDeloneSpace (X : Type*) [MetricSpace X] (x₀ : X) (F : ℝ → ℝ) :
    Set (ChabautyMetricCloseds X x₀) :=
  {D : ChabautyMetricCloseds X x₀ | IsControlledDelone F (D : Set X)}

lemma controlledDeloneSpace_def (X : Type*) [MetricSpace X] (x₀ : X) (F : ℝ → ℝ) :
    controlledDeloneSpace X x₀ F =
      {D : ChabautyMetricCloseds X x₀ | IsControlledDelone F (D : Set X)} := rfl

@[simp, grind =]
lemma mem_controlledDeloneSpace_iff {X : Type*} [MetricSpace X] {x₀ : X} {F : ℝ → ℝ}
    {D : ChabautyMetricCloseds X x₀} :
    D ∈ controlledDeloneSpace X x₀ F ↔ IsControlledDelone F (D : Set X) := Iff.rfl

/-- Pointwise domination `F₁ ≤ F₂` on `[0, 1]` reverses inclusion of `controlledDeloneSpace`. -/
theorem controlledDeloneSpace_mono {X : Type*} [MetricSpace X] {x₀ : X} {F₁ F₂ : ℝ → ℝ}
    (hF : ∀ R ∈ Set.Icc 0 1, F₁ R ≤ F₂ R) :
    controlledDeloneSpace X x₀ F₂ ⊆ controlledDeloneSpace X x₀ F₁ :=
  fun _ hD ↦ controlledDelone_mono hF hD

/-- The augmented space `\overline{\mathcal D}_F = \mathcal D_F ∪ \{X\}` inside
`ChabautyMetricCloseds X x₀`. -/
def controlledDeloneClosure (X : Type*) [MetricSpace X] (x₀ : X) (F : ℝ → ℝ) :
    Set (ChabautyMetricCloseds X x₀) :=
  controlledDeloneSpace X x₀ F ∪ {ChabautyMetricCloseds.univ}

lemma controlledDeloneClosure_def (X : Type*) [MetricSpace X] (x₀ : X) (F : ℝ → ℝ) :
    controlledDeloneClosure X x₀ F =
      controlledDeloneSpace X x₀ F ∪ {ChabautyMetricCloseds.univ} := rfl

@[simp, grind =]
lemma mem_controlledDeloneClosure_iff {X : Type*} [MetricSpace X] {x₀ : X} {F : ℝ → ℝ}
    {D : ChabautyMetricCloseds X x₀} :
    D ∈ controlledDeloneClosure X x₀ F ↔
      D ∈ controlledDeloneSpace X x₀ F ∨ D = ChabautyMetricCloseds.univ :=
  Set.mem_union _ _ _

end ControlledDeloneSpaces

/-! ### Compactness of `\overline{\mathcal D}_F` and convergence `R(D_n) → 0` -/

private lemma isRDiscrete_limit_of_eventually {X : Type*} [MetricSpace X] {x₀ : X}
    {D : ℕ → ChabautyMetricCloseds X x₀} {E : ChabautyMetricCloseds X x₀}
    (hlim : Tendsto D atTop (𝓝 E)) {s : ℝ}
    (hs : ∀ᶠ n in atTop, IsRDiscrete s (D n : Set X)) :
    IsRDiscrete s (E : Set X) := by
  intro u hu v hv huv
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have huv_pos : 0 < dist u v := dist_pos.mpr huv
  obtain ⟨ε, hε_pos, hε_le, hε_le_one, hd_lt⟩ :=
    exists_pos_le_one_and_lt_one_div (min (δ / 2) (dist u v / 3))
      (max (dist u x₀) (dist v x₀)) (lt_min (half_pos hδ) (by linarith))
  have h_ev : ∀ᶠ n in atTop, IsRDiscrete s (D n : Set X) ∧ dist (D n) E < ε :=
    hs.and (eventually_atTop.mpr (Metric.tendsto_atTop.mp hlim ε hε_pos))
  obtain ⟨n, hdisc_n, hdist_n⟩ := h_ev.exists
  have h_inc := (inter_ball_subset_thickening_of_dist_lt hε_le_one (dist_comm E (D n) ▸ hdist_n)).1
  have hu_ball : u ∈ ball x₀ (1 / ε) := mem_ball.mpr ((le_max_left _ _).trans_lt hd_lt)
  have hv_ball : v ∈ ball x₀ (1 / ε) := mem_ball.mpr ((le_max_right _ _).trans_lt hd_lt)
  obtain ⟨u', hu'_D, huu'⟩ := mem_thickening_iff.mp (h_inc ⟨hu, hu_ball⟩)
  obtain ⟨v', hv'_D, hvv'⟩ := mem_thickening_iff.mp (h_inc ⟨hv, hv_ball⟩)
  have hu'v'_ne : u' ≠ v' := by
    intro heq
    subst heq
    have htri : dist u v ≤ dist u u' + dist u' v := dist_triangle u u' v
    rw [dist_comm u' v] at htri
    have hε_uv : ε ≤ dist u v / 3 := hε_le.trans (min_le_right _ _)
    linarith
  have hs_le : s ≤ dist u' v' := hdisc_n u' hu'_D v' hv'_D hu'v'_ne
  have htri₁ : dist u' v' ≤ dist u' u + dist u v' := dist_triangle u' u v'
  have htri₂ : dist u v' ≤ dist u v + dist v v' := dist_triangle u v v'
  rw [dist_comm u' u] at htri₁
  have hε_δ : ε ≤ δ / 2 := hε_le.trans (min_le_left _ _)
  linarith

section ProperChabautyCompact

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Over a proper metric space, `ChabautyMetricCloseds X x₀` is complete. -/
instance instCompleteSpaceChabautyMetricCloseds (x₀ : X) :
    CompleteSpace (ChabautyMetricCloseds X x₀) := by
  refine Metric.complete_of_cauchySeq_tendsto fun D hD ↦ ?_
  let E₀ : Set X := ⋂ M : ℕ, closure (⋃ m ≥ M, (D m : Set X))
  let E : ChabautyMetricCloseds X x₀ :=
    ChabautyMetricCloseds.ofIsClosed E₀ (isClosed_iInter fun _ ↦ isClosed_closure)
  refine ⟨E, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  set η : ℝ := min (ε / 3) (1 / 3)
  have hη_pos : 0 < η := lt_min (by linarith) (by norm_num)
  have hη_le_one : η ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have h2η_lt : 2 * η < ε := by
    have : η ≤ ε / 3 := min_le_left _ _
    linarith
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hD η hη_pos
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have hball_sub : ball x₀ (1 / (2 * η)) ⊆ ball x₀ (1 / η) :=
    ball_subset_ball (one_div_le_one_div_of_le hη_pos (by linarith))
  have h_le : dist (D n) E ≤ 2 * η := by
    refine dist_le_of_inter_ball_subset_thickening (by linarith) ?_ ?_
    · rintro x ⟨hx_Dn, hx_ball⟩
      have hx_ballη : x ∈ ball x₀ (1 / η) := hball_sub hx_ball
      have hex : ∀ k : ℕ, ∃ y ∈ (D (N₀ + k) : Set X), dist x y < η := fun k ↦ by
        have hlt := hN₀ n hn (N₀ + k) (Nat.le_add_right N₀ k)
        exact mem_thickening_iff.mp
          ((inter_ball_subset_thickening_of_dist_lt hη_le_one hlt).1 ⟨hx_Dn, hx_ballη⟩)
      choose y hy_mem hy_dist using hex
      obtain ⟨z, hz_cb, φ, hφ, hz_lim⟩ :=
        (isCompact_closedBall x η).tendsto_subseq fun k ↦ mem_closedBall'.mpr (hy_dist k).le
      have hz_E₀ : z ∈ E₀ := by
        refine mem_iInter.mpr fun M ↦ mem_closure_of_tendsto hz_lim ?_
        filter_upwards [eventually_ge_atTop M] with k hk
        exact mem_iUnion₂.mpr ⟨N₀ + φ k,
          hk.trans ((hφ.id_le k).trans (Nat.le_add_left _ _)), hy_mem (φ k)⟩
      have hxz : dist x z < 2 * η := by
        linarith [mem_closedBall'.mp hz_cb]
      exact mem_thickening_iff.mpr ⟨z, hz_E₀, hxz⟩
    · rintro x ⟨hx_E, hx_ball⟩
      have hx_lt_inv : dist x x₀ < 1 / η := mem_ball.mp (hball_sub hx_ball)
      set δ : ℝ := min η (1 / η - dist x x₀)
      have hδ_pos : 0 < δ := lt_min hη_pos (sub_pos.mpr hx_lt_inv)
      obtain ⟨y, hy_un, hxy⟩ :=
        Metric.mem_closure_iff.mp (mem_iInter.mp hx_E N₀) δ hδ_pos
      obtain ⟨m, hm, hy_Dm⟩ := mem_iUnion₂.mp hy_un
      have hy_ball : y ∈ ball x₀ (1 / η) := by
        rw [mem_ball]
        have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        rw [dist_comm y x] at htri
        have : δ ≤ 1 / η - dist x x₀ := min_le_right _ _
        linarith
      have hy_th :=
        (inter_ball_subset_thickening_of_dist_lt hη_le_one (hN₀ m hm n hn)).1 ⟨hy_Dm, hy_ball⟩
      obtain ⟨z, hz_Dn, hyz⟩ := mem_thickening_iff.mp hy_th
      have hxz : dist x z < 2 * η := by
        have : δ ≤ η := min_le_left _ _
        linarith [dist_triangle x y z]
      exact mem_thickening_iff.mpr ⟨z, hz_Dn, hxz⟩
  exact h_le.trans_lt h2η_lt

/-- Over a proper metric space, `ChabautyMetricCloseds X x₀` is compact. -/
instance instCompactSpaceChabautyMetricCloseds (x₀ : X) :
    CompactSpace (ChabautyMetricCloseds X x₀) := by
  rw [← isCompact_univ_iff, isCompact_iff_totallyBounded_isComplete]
  refine ⟨Metric.totallyBounded_iff.mpr fun δ hδ ↦ ?_, isComplete_univ⟩
  set η : ℝ := min (δ / 2) (1 / 2)
  have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
  obtain ⟨A, hA_fin, hA_cov⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall x₀ (1 / η)).totallyBounded η hη_pos
  let liftSub (B : 𝒫 A) : ChabautyMetricCloseds X x₀ :=
    ChabautyMetricCloseds.ofIsClosed B.1 (hA_fin.subset B.2).isClosed
  have : Finite (𝒫 A) := hA_fin.finite_subsets
  refine ⟨Set.range liftSub, Set.finite_range liftSub, fun D _ ↦ ?_⟩
  let B₀ : Set X := {a ∈ A | a ∈ thickening η (D : Set X)}
  have hB₀_sub : B₀ ∈ 𝒫 A := fun _ ha ↦ ha.1
  let B_pt : ChabautyMetricCloseds X x₀ := liftSub ⟨B₀, hB₀_sub⟩
  have hB_mem : B_pt ∈ Set.range liftSub := ⟨⟨B₀, hB₀_sub⟩, rfl⟩
  refine mem_iUnion₂.mpr ⟨B_pt, hB_mem, ?_⟩
  rw [mem_ball]
  have hdist_le : dist D B_pt ≤ η := by
    refine dist_le_of_inter_ball_subset_thickening hη_pos ?_ (fun _ ha ↦ ha.1.2)
    rintro x ⟨hx_D, hx_ball⟩
    obtain ⟨a, ha_A, hxa⟩ := mem_iUnion₂.mp (hA_cov (ball_subset_closedBall hx_ball))
    have hdist_xa : dist x a < η := mem_ball.mp hxa
    have ha_B₀ : a ∈ B₀ := ⟨ha_A, mem_thickening_iff.mpr ⟨x, hx_D, dist_comm a x ▸ hdist_xa⟩⟩
    exact mem_thickening_iff.mpr ⟨a, ha_B₀, hdist_xa⟩
  exact hdist_le.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))

private lemma isRDense_of_forall_pos_add {E : Set X} (hE : IsClosed E) {R : ℝ}
    (h : ∀ x : X, ∀ ε > 0, ∃ y ∈ E, dist x y ≤ R + ε) : IsRDense R E := by
  intro x
  have hex : ∀ k : ℕ, ∃ y ∈ E, dist x y ≤ R + 1 / ((k : ℝ) + 1) := fun k ↦
    h x (1 / ((k : ℝ) + 1)) (by positivity)
  choose y hy_E hy_dist using hex
  have hy_cb : ∀ k : ℕ, y k ∈ closedBall x (R + 1) := fun k ↦ by
    rw [mem_closedBall']
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith [hy_dist k]
  obtain ⟨z, -, φ, hφ, hz_lim⟩ := (isCompact_closedBall x (R + 1)).tendsto_subseq hy_cb
  have hz_E : z ∈ E := hE.mem_of_tendsto hz_lim (Eventually.of_forall fun k ↦ hy_E (φ k))
  have h_tendsto_rhs : Tendsto (fun k : ℕ ↦ R + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 R) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    have hφk : K ≤ φ k := hk.trans (hφ.id_le k)
    have h1 : 1 / ε < (φ k : ℝ) + 1 := hK.trans_le (by exact_mod_cast Nat.le_succ_of_le hφk)
    exact (one_div_lt (by positivity) hε).mpr h1
  exact ⟨z, hz_E, le_of_tendsto_of_tendsto (tendsto_const_nhds.dist hz_lim) h_tendsto_rhs
    (Eventually.of_forall fun k ↦ hy_dist (φ k))⟩

/-- Over a proper metric space, `controlledDeloneClosure X x₀ F` is closed for every strictly
positive control function `F`. -/
theorem isClosed_controlledDeloneClosure (x₀ : X) {F : ℝ → ℝ} (hF : IsControlFun F) :
    IsClosed (controlledDeloneClosure X x₀ F) := by
  rw [← closure_subset_iff_isClosed, controlledDeloneClosure_def, closure_union,
    isClosed_singleton.closure_eq]
  refine union_subset (fun E hE_cl ↦ ?_) subset_union_right
  by_cases hE_univ : E = ChabautyMetricCloseds.univ
  · exact Or.inr hE_univ
  · refine Or.inl ?_
    obtain ⟨D, hD_mem, hD_lim⟩ := mem_closure_iff_seq_limit.mp hE_cl
    have hE_one_dense : IsRDense 1 (E : Set X) := by
      refine isRDense_of_forall_pos_add E.isClosed fun x η hη ↦ ?_
      obtain ⟨ε, hε_pos, hε_η, hε_le_one, hx_lt⟩ :=
        exists_pos_le_one_and_lt_one_div (η / 2) (dist x x₀ + 2) (half_pos hη)
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_lim ε hε_pos
      have hDN := hD_mem N
      obtain ⟨y, hy_DN, hxy⟩ := hDN.1.isRDense_deloneCovRad_add hε_pos x
      have hxy_le : dist x y ≤ 1 + ε := by linarith [hDN.2.1]
      have hy_ball : y ∈ ball x₀ (1 / ε) := by
        rw [mem_ball]
        have htri : dist y x₀ ≤ dist y x + dist x x₀ := dist_triangle y x x₀
        rw [dist_comm y x] at htri
        linarith
      have h_inc := (inter_ball_subset_thickening_of_dist_lt hε_le_one (hN N le_rfl)).1
      obtain ⟨z, hz_E, hyz⟩ := mem_thickening_iff.mp (h_inc ⟨hy_DN, hy_ball⟩)
      exact ⟨z, hz_E, (dist_triangle x y z).trans (by linarith)⟩
    have hE_cov_le_one : deloneCovRad (E : Set X) ≤ 1 := deloneCovRad_le zero_le_one hE_one_dense
    set α : ℝ := dist ChabautyMetricCloseds.univ E / 2 with hα_def
    have hα_pos : 0 < α := half_pos (dist_pos.mpr (Ne.symm hE_univ))
    have hα_le_half : α ≤ 1 / 2 := by
      have h1 := dist_chabautyMetricCloseds_le_one (x₀ := x₀) ChabautyMetricCloseds.univ E
      linarith
    have hα_Ioc : α ∈ Set.Ioc 0 1 := ⟨hα_pos, hα_le_half.trans (by norm_num)⟩
    have h_ev_discα : ∀ᶠ n in atTop, IsRDiscrete (F α) (D n : Set X) := by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_lim α hα_pos
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hdist_gt : α < dist ChabautyMetricCloseds.univ (D n) := by
        have htri := dist_triangle (ChabautyMetricCloseds.univ (X := X) (x₀ := x₀)) (D n) E
        have hn_lt : dist (D n) E < α := hN n hn
        linarith
      have hcov_ge_α : α ≤ deloneCovRad (D n : Set X) := by
        refine le_of_forall_pos_lt_add fun η hη ↦ ?_
        by_cases hη_ge : α ≤ η / 2
        · linarith [deloneCovRad_nonneg (D n : Set X)]
        · push Not at hη_ge
          set β : ℝ := α - η / 2 with hβ_def
          have hβ_pos : 0 < β := sub_pos.mpr hη_ge
          have hβ_lt_α : β < α := sub_lt_self α (half_pos hη)
          have hnot_sub : ¬ (ball x₀ (1 / β) ⊆ thickening β (D n : Set X)) := by
            intro hsub
            have h_le_β : dist ChabautyMetricCloseds.univ (D n) ≤ β :=
              dist_le_of_inter_ball_subset_thickening hβ_pos (inter_subset_right.trans hsub)
                fun y _ ↦ self_subset_thickening hβ_pos Set.univ (mem_univ y)
            linarith
          obtain ⟨w, -, hw_not⟩ := not_subset.mp hnot_sub
          have hw_far : ∀ y ∈ (D n : Set X), β ≤ dist w y := fun y hy ↦ by
            by_contra hlt
            push Not at hlt
            exact hw_not (mem_thickening_iff.mpr ⟨y, hy, hlt⟩)
          have hβ_le : β ≤ deloneCovRad (D n : Set X) :=
            (hD_mem n).1.le_deloneCovRad_of_forall_dist w hw_far
          linarith
      exact ofReal_le_deloneSep_iff.mp ((hD_mem n).2.2 α ⟨hα_pos.le, hα_Ioc.2⟩ hcov_ge_α)
    have hE_delone : IsDeloneSet (E : Set X) :=
      ⟨F α, 1, hF.2 α hα_Ioc, one_pos, isRDiscrete_limit_of_eventually hD_lim h_ev_discα,
        hE_one_dense⟩
    refine ⟨hE_delone, hE_cov_le_one, fun R hR hR_cov ↦ ?_⟩
    rcases eq_or_lt_of_le hR.1 with rfl | hR_pos
    · rw [hF.1.2.2.2, ENNReal.ofReal_zero]
      exact bot_le
    · rw [ofReal_le_deloneSep_iff]
      intro u hu v hv huv
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      obtain ⟨ηF, hηF_pos, hηF⟩ :=
        Metric.continuousOn_iff.mp hF.1.2.1 R hR (ε' / 2) (half_pos hε')
      set δ : ℝ := min (R / 3) (min (ηF / 3) (ε' / 4))
      have hδ_pos : 0 < δ := lt_min (by linarith) (lt_min (by linarith) (by linarith))
      have h2δ_lt_R : 2 * δ < R := by
        have : δ ≤ R / 3 := min_le_left _ _
        linarith
      have hR2δ_Icc : R - 2 * δ ∈ Set.Icc 0 1 := ⟨by linarith, by linarith [hR.2]⟩
      have hF_close : F R - ε' / 2 < F (R - 2 * δ) := by
        have hdist_lt : dist (R - 2 * δ) R < ηF := by
          rw [Real.dist_eq]
          have : R - 2 * δ - R = -(2 * δ) := by ring
          rw [this, abs_neg, abs_of_pos (by linarith)]
          have : δ ≤ ηF / 3 := (min_le_right _ _).trans (min_le_left _ _)
          linarith
        have habs := Real.dist_eq (F (R - 2 * δ)) (F R) ▸ hηF (R - 2 * δ) hR2δ_Icc hdist_lt
        linarith [(abs_lt.mp habs).1]
      have hnot_Rδ_dense : ¬ IsRDense (R - δ) (E : Set X) := fun hdense ↦ by
        linarith [deloneCovRad_le (by linarith) hdense]
      obtain ⟨w, hw_far⟩ := by
        rw [isRDense_iff] at hnot_Rδ_dense
        push Not at hnot_Rδ_dense
        exact hnot_Rδ_dense
      obtain ⟨ε₀, hε₀_pos, hε₀_δ, hε₀_le_one, hw_lt⟩ :=
        exists_pos_le_one_and_lt_one_div δ (dist w x₀ + 2) hδ_pos
      have h_ev_discR : ∀ᶠ n in atTop, IsRDiscrete (F (R - 2 * δ)) (D n : Set X) := by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hD_lim ε₀ hε₀_pos
        refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
        have hcov_ge : R - 2 * δ ≤ deloneCovRad (D n : Set X) := by
          refine (hD_mem n).1.le_deloneCovRad_of_forall_dist w fun y hy_Dn ↦ ?_
          by_contra hlt
          push Not at hlt
          have hy_ball : y ∈ ball x₀ (1 / ε₀) := by
            rw [mem_ball]
            have htri : dist y x₀ ≤ dist y w + dist w x₀ := dist_triangle y w x₀
            rw [dist_comm y w] at htri
            linarith [hR.2]
          have h_inc := (inter_ball_subset_thickening_of_dist_lt hε₀_le_one (hN n hn)).1
          obtain ⟨z, hz_E, hyz⟩ := mem_thickening_iff.mp (h_inc ⟨hy_Dn, hy_ball⟩)
          linarith [hw_far z hz_E, dist_triangle w y z]
        exact ofReal_le_deloneSep_iff.mp ((hD_mem n).2.2 (R - 2 * δ) hR2δ_Icc hcov_ge)
      have hE_discR : IsRDiscrete (F (R - 2 * δ)) (E : Set X) :=
        isRDiscrete_limit_of_eventually hD_lim h_ev_discR
      linarith [hE_discR u hu v hv huv]

/-- Over a proper metric space, the augmented controlled Delone space
`controlledDeloneClosure X x₀ F` is compact for every strictly positive control function `F`. -/
theorem isCompact_controlledDeloneClosure (x₀ : X) {F : ℝ → ℝ} (hF : IsControlFun F) :
    IsCompact (controlledDeloneClosure X x₀ F) :=
  (isClosed_controlledDeloneClosure x₀ hF).isCompact

end ProperChabautyCompact

section ConvergenceToUniv

variable {X : Type*} [MetricSpace X] [PerfectSpace X]

/-- In a metric space without isolated points, if a sequence of Delone sets in
`controlledDeloneSpace X x₀ F` (for a strictly positive control function `F`) converges to `X`
in `ChabautyMetricCloseds X x₀`, then their covering radii tend to `0`. -/
theorem tendsto_deloneCovRad_zero_of_tendsto_univ (x₀ : X) {F : ℝ → ℝ} (hF : IsControlFun F)
    {D : ℕ → ChabautyMetricCloseds X x₀}
    (hD : ∀ n, D n ∈ controlledDeloneSpace X x₀ F)
    (hlim : Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ)) :
    Tendsto (fun n ↦ deloneCovRad (D n : Set X)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
  set R : ℝ := min (η / 2) 1
  have hR_pos : 0 < R := lt_min (half_pos hη) one_pos
  have hR_Ioc : R ∈ Set.Ioc 0 1 := ⟨hR_pos, min_le_right _ _⟩
  have hFR_pos : 0 < F R := hF.2 R hR_Ioc
  have hmem_nhds : ball x₀ (min (F R / 3) 1) \ {x₀} ∈ 𝓝[≠] x₀ :=
    sdiff_mem_nhdsWithin_compl (ball_mem_nhds x₀ (lt_min (by linarith) one_pos)) {x₀}
  obtain ⟨y, hy_ball, hy_ne⟩ := (PerfectSpace.not_isolated x₀).nonempty_of_mem hmem_nhds
  have hyx₀_ne : y ≠ x₀ := mem_singleton_iff.not.mp hy_ne
  have hd_pos : 0 < dist y x₀ := dist_pos.mpr hyx₀_ne
  have hd_lt_FR : dist y x₀ < F R / 3 := (mem_ball.mp hy_ball).trans_le (min_le_left _ _)
  have hd_lt_one : dist y x₀ < 1 := (mem_ball.mp hy_ball).trans_le (min_le_right _ _)
  set ε : ℝ := min (dist y x₀ / 3) (min (F R / 3) (1 / 2))
  have hε_pos : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by norm_num))
  have hε_le_one : ε ≤ 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε_pos
  refine ⟨N, fun n hn ↦ ?_⟩
  have h_inc := (inter_ball_subset_thickening_of_dist_lt hε_le_one
    (dist_comm (D n) ChabautyMetricCloseds.univ ▸ hN n hn)).1
  have h_inv_gt_one : 1 < 1 / ε := by
    have hε_half : ε ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [lt_div_iff₀ hε_pos]
    linarith
  have hx₀_ball : x₀ ∈ ball x₀ (1 / ε) := mem_ball_self (zero_lt_one.trans h_inv_gt_one)
  have hy_ballε : y ∈ ball x₀ (1 / ε) := mem_ball.mpr (hd_lt_one.trans h_inv_gt_one)
  obtain ⟨u, hu_Dn, hx₀u⟩ := mem_thickening_iff.mp (h_inc ⟨trivial, hx₀_ball⟩)
  obtain ⟨v, hv_Dn, hyv⟩ := mem_thickening_iff.mp (h_inc ⟨trivial, hy_ballε⟩)
  have huv_ne : u ≠ v := by
    intro heq
    subst heq
    have htri : dist y x₀ ≤ dist y u + dist u x₀ := dist_triangle y u x₀
    rw [dist_comm u x₀] at htri
    have hε_d : ε ≤ dist y x₀ / 3 := min_le_left _ _
    linarith
  have huv_lt : dist u v < F R := by
    have htri₁ : dist u v ≤ dist u x₀ + dist x₀ v := dist_triangle u x₀ v
    have htri₂ : dist x₀ v ≤ dist x₀ y + dist y v := dist_triangle x₀ y v
    rw [dist_comm u x₀] at htri₁
    rw [dist_comm x₀ y] at htri₂
    have hε_FR : ε ≤ F R / 3 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hcov_lt_R : deloneCovRad (D n : Set X) < R := by
    by_contra hge
    push Not at hge
    have hdisc := ofReal_le_deloneSep_iff.mp ((hD n).2.2 R ⟨hR_pos.le, hR_Ioc.2⟩ hge)
    exact huv_lt.not_ge (hdisc u hu_Dn v hv_Dn huv_ne)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (deloneCovRad_nonneg (D n : Set X))]
  exact hcov_lt_R.trans ((min_le_left _ _).trans_lt (half_lt_self hη))

end ConvergenceToUniv

/-! ### Positive witnesses and strict-positivity counterexamples on `ℝ` -/

section RealWitnesses

/-- The strictly positive control function `F(t) = t / 2` on `ℝ`. -/
noncomputable def halfControlFun (t : ℝ) : ℝ := t / 2

lemma halfControlFun_def (t : ℝ) : halfControlFun t = t / 2 := rfl

@[simp, grind =]
lemma halfControlFun_apply (t : ℝ) : halfControlFun t = t / 2 := rfl

/-- `halfControlFun` (`t ↦ t / 2`) is a strictly positive control function on `[0, 1]`. -/
theorem isControlFun_halfControlFun : IsControlFun halfControlFun := by
  refine ⟨⟨?_, (continuous_id.div_const 2).continuousOn, ?_, by simp⟩,
    fun R hR ↦ half_pos hR.1⟩
  · intro a _ b _ hab
    exact div_le_div_of_nonneg_right hab zero_le_two
  · rintro t ⟨ht₀, ht₁⟩
    rw [halfControlFun_apply]
    exact ⟨by positivity, by linarith⟩

/-- Rescaled integer lattices `(n + 2)⁻¹ ℤ ⊆ ℝ` forming controlled Delone sets converging to `ℝ`. -/
noncomputable def scaledIntDelone (n : ℕ) : Set ℝ :=
  Set.range (fun k : ℤ ↦ (k : ℝ) / ((n : ℝ) + 2))

lemma scaledIntDelone_def (n : ℕ) :
    scaledIntDelone n = Set.range (fun k : ℤ ↦ (k : ℝ) / ((n : ℝ) + 2)) := rfl

private lemma dist_floor_scaled_le (n : ℕ) (x : ℝ) :
    dist x ((⌊x * ((n : ℝ) + 2)⌋ : ℝ) / ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
  have hfl_le : (k : ℝ) ≤ x * ((n : ℝ) + 2) := Int.floor_le _
  have hlt_fl : x * ((n : ℝ) + 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiff_nonneg : 0 ≤ x - (k : ℝ) / ((n : ℝ) + 2) :=
    sub_nonneg.mpr ((div_le_iff₀ hden).mpr hfl_le)
  rw [Real.dist_eq, abs_of_nonneg hdiff_nonneg, le_div_iff₀ hden, sub_mul,
    div_mul_cancel₀ _ hden.ne']
  linarith

private lemma dist_floor_succ_scaled_le (n : ℕ) (x : ℝ) :
    dist x ((((⌊x * ((n : ℝ) + 2)⌋ + 1 : ℤ) : ℝ)) / ((n : ℝ) + 2)) ≤ 1 / ((n : ℝ) + 2) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
  have hfl_le : (k : ℝ) ≤ x * ((n : ℝ) + 2) := Int.floor_le _
  have hlt_fl : x * ((n : ℝ) + 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hcast : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
  rw [hcast]
  have hdiff_nonpos : x - ((k : ℝ) + 1) / ((n : ℝ) + 2) ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hden).mpr hlt_fl.le)
  rw [Real.dist_eq, abs_of_nonpos hdiff_nonpos, neg_sub, le_div_iff₀ hden, sub_mul,
    div_mul_cancel₀ _ hden.ne']
  linarith

/-- `scaledIntDelone n` is an `((n + 2)⁻¹, (n + 2)⁻¹)`-Delone set in `ℝ`. -/
theorem isDeloneWith_scaledIntDelone (n : ℕ) :
    IsDeloneWith (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 2)) (scaledIntDelone n) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hinv_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hden
  refine ⟨hinv_pos, hinv_pos, ?_, fun x ↦ ⟨_, ⟨⌊x * ((n : ℝ) + 2)⌋, rfl⟩, dist_floor_scaled_le n x⟩⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  have hk_ne : k₁ ≠ k₂ := fun h ↦ hne (by rw [h])
  have habs_real : (1 : ℝ) ≤ |(k₁ : ℝ) - (k₂ : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hk_ne)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hden]
  exact div_le_div_of_nonneg_right habs_real hden.le

/-- `scaledIntDelone n` is a Delone subset of `ℝ`. -/
theorem isDeloneSet_scaledIntDelone (n : ℕ) : IsDeloneSet (scaledIntDelone n) :=
  (isDeloneWith_scaledIntDelone n).isDeloneSet

/-- `scaledIntDelone n` is controlled by `halfControlFun`. -/
theorem isControlledDelone_scaledIntDelone (n : ℕ) :
    IsControlledDelone halfControlFun (scaledIntDelone n) := by
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdel := isDeloneWith_scaledIntDelone n
  have hcov_le : deloneCovRad (scaledIntDelone n) ≤ 1 / ((n : ℝ) + 2) :=
    deloneCovRad_le (one_div_nonneg.mpr hden.le) hdel.2.2.2
  have hinv_le_one : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) hden.le
  refine ⟨hdel.isDeloneSet, hcov_le.trans hinv_le_one, fun R _ hRcov ↦ ?_⟩
  have hFR_le : halfControlFun R ≤ 1 / ((n : ℝ) + 2) := by
    rw [halfControlFun_apply]
    have hpos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hden
    linarith [hRcov.trans hcov_le]
  exact (ENNReal.ofReal_le_ofReal hFR_le).trans hdel.ofReal_le_deloneSep

/-- `scaledIntDelone n` bundled as a point of `ChabautyMetricCloseds ℝ x₀`. -/
noncomputable def scaledIntChabauty (x₀ : ℝ) (n : ℕ) : ChabautyMetricCloseds ℝ x₀ :=
  ChabautyMetricCloseds.ofIsClosed (scaledIntDelone n) (isDeloneSet_scaledIntDelone n).isClosed

@[simp, norm_cast]
lemma coe_scaledIntChabauty (x₀ : ℝ) (n : ℕ) :
    ((scaledIntChabauty x₀ n : ChabautyMetricCloseds ℝ x₀) : Set ℝ) = scaledIntDelone n := rfl

/-- Every `scaledIntChabauty x₀ n` belongs to `controlledDeloneSpace ℝ x₀ halfControlFun`. -/
theorem mem_controlledDeloneSpace_scaledIntDelone (x₀ : ℝ) (n : ℕ) :
    scaledIntChabauty x₀ n ∈ controlledDeloneSpace ℝ x₀ halfControlFun :=
  isControlledDelone_scaledIntDelone n

/-- `scaledIntChabauty x₀` converges to `ChabautyMetricCloseds.univ` in
`ChabautyMetricCloseds ℝ x₀`. -/
theorem tendsto_scaledIntDelone_univ (x₀ : ℝ) :
    Tendsto (scaledIntChabauty x₀) atTop (𝓝 ChabautyMetricCloseds.univ) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun n hn ↦ ?_⟩
  set η : ℝ := 1 / ((n : ℝ) + 1)
  have hη_pos : 0 < η := by positivity
  have hdist_le : dist (scaledIntChabauty x₀ n) ChabautyMetricCloseds.univ ≤ η := by
    refine dist_le_of_inter_ball_subset_thickening hη_pos
      (fun x _ ↦ self_subset_thickening hη_pos Set.univ (mem_univ x)) ?_
    rintro x ⟨-, -⟩
    obtain ⟨y, hy, hxy⟩ := (isDeloneWith_scaledIntDelone n).2.2.2 x
    have hlt : 1 / ((n : ℝ) + 2) < η :=
      one_div_lt_one_div_of_lt (by positivity) (by linarith)
    exact mem_thickening_iff.mpr ⟨y, hy, hxy.trans_lt hlt⟩
  have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
  exact hdist_le.trans_lt ((one_div_lt (by positivity) hε).mpr h1)

/-- End-to-end instantiation on `ℝ`: the covering radii `deloneCovRad (scaledIntDelone n)` tend to
`0` as `n → ∞`. -/
theorem tendsto_deloneCovRad_scaledIntDelone_zero :
    Tendsto (fun n ↦ deloneCovRad (scaledIntDelone n)) atTop (𝓝 0) :=
  tendsto_deloneCovRad_zero_of_tendsto_univ (0 : ℝ) isControlFun_halfControlFun
    (mem_controlledDeloneSpace_scaledIntDelone 0) (tendsto_scaledIntDelone_univ 0)

/-! ### Counterexamples for `zeroHalfControlFun` (`t ↦ max 0 (t - 1 / 2)`) -/

/-- The literal control function `F(t) = max 0 (t - 1 / 2)`, which vanishes on `[0, 1 / 2]`. -/
noncomputable def zeroHalfControlFun (t : ℝ) : ℝ := max 0 (t - 1 / 2)

lemma zeroHalfControlFun_def (t : ℝ) : zeroHalfControlFun t = max 0 (t - 1 / 2) := rfl

@[simp, grind =]
lemma zeroHalfControlFun_apply (t : ℝ) : zeroHalfControlFun t = max 0 (t - 1 / 2) := rfl

/-- `zeroHalfControlFun` satisfies `IsLiteralControlFun` (monotonicity, continuity, `[0, 1]`
range, and `F 0 = 0`). -/
theorem isLiteralControlFun_zeroHalfControlFun : IsLiteralControlFun zeroHalfControlFun := by
  refine ⟨fun a _ b _ hab ↦ max_le_max le_rfl (sub_le_sub_right hab _),
    (continuous_const.max (continuous_id.sub continuous_const)).continuousOn,
    fun t ht ↦ ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.2])⟩, ?_⟩
  simp only [zeroHalfControlFun_apply, zero_sub, max_eq_left_iff]
  norm_num

/-- `zeroHalfControlFun` also satisfies the Delone realizability condition on `ℝ` for every
`R ∈ (0, 1]`. -/
theorem realizable_zeroHalfControlFun :
    ∀ R ∈ Set.Ioc (0 : ℝ) 1, ∃ D : Set ℝ,
      IsDeloneSet D ∧ deloneCovRad D ≤ R ∧
        ENNReal.ofReal (zeroHalfControlFun R) ≤ deloneSep D := by
  rintro R ⟨hR_pos, _⟩
  obtain ⟨D, hD⟩ := exists_isDeloneWith (X := ℝ) hR_pos
  refine ⟨D, hD.isDeloneSet, deloneCovRad_le hR_pos.le hD.2.2.2, ?_⟩
  have hle : zeroHalfControlFun R ≤ R := max_le hR_pos.le (by linarith)
  exact (ENNReal.ofReal_le_ofReal hle).trans hD.ofReal_le_deloneSep

private lemma isRDense_half_range_intCast :
    IsRDense (1 / 2 : ℝ) (Set.range ((↑) : ℤ → ℝ)) := by
  intro x
  refine ⟨(⌊x + 1 / 2⌋ : ℝ), ⟨⌊x + 1 / 2⌋, rfl⟩, ?_⟩
  have h1 : (⌊x + 1 / 2⌋ : ℝ) ≤ x + 1 / 2 := Int.floor_le (x + 1 / 2)
  have h2 : x + 1 / 2 < (⌊x + 1 / 2⌋ : ℝ) + 1 := Int.lt_floor_add_one (x + 1 / 2)
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Without strict positivity on `(0, 1]`, `controlledDeloneClosure ℝ 0 zeroHalfControlFun` fails
to be compact on the proper metric space `ℝ`. -/
theorem not_isCompact_controlledDeloneClosure_zeroHalfControlFun :
    ¬ IsCompact (controlledDeloneClosure ℝ 0 zeroHalfControlFun) := by
  intro hcomp
  let S (n : ℕ) : Set ℝ :=
    Set.range (fun k : ℕ ↦ -(k : ℝ) / ((n : ℝ) + 2)) ∪ Set.range ((↑) : ℤ → ℝ)
  have hS_sub_scaled : ∀ n : ℕ, S n ⊆ scaledIntDelone n := by
    intro n x hx
    rcases hx with ⟨k, rfl⟩ | ⟨z, rfl⟩
    · refine ⟨-(k : ℤ), ?_⟩
      push_cast; ring
    · have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
      refine ⟨z * ((n : ℤ) + 2), ?_⟩
      push_cast
      exact mul_div_cancel_right₀ (z : ℝ) hden
  have hS_delone : ∀ n : ℕ, IsDeloneSet (S n) := fun n ↦
    ⟨1 / ((n : ℝ) + 2), 1 / 2, by positivity, by norm_num,
      (isDeloneWith_scaledIntDelone n).2.2.1.subset (hS_sub_scaled n),
      isRDense_half_range_intCast.mono_set subset_union_right⟩
  let D (n : ℕ) : ChabautyMetricCloseds ℝ 0 :=
    ChabautyMetricCloseds.ofIsClosed (S n) (hS_delone n).isClosed
  have hD_mem : ∀ n : ℕ, D n ∈ controlledDeloneClosure ℝ 0 zeroHalfControlFun := fun n ↦ by
    have hcov_half : deloneCovRad (S n) ≤ 1 / 2 :=
      deloneCovRad_le (by norm_num) (isRDense_half_range_intCast.mono_set subset_union_right)
    refine Or.inl ⟨hS_delone n, ?_, fun R _ hRcov ↦ ?_⟩
    · change deloneCovRad (S n) ≤ 1
      linarith
    · change R ≤ deloneCovRad (S n) at hRcov
      have hzero : ENNReal.ofReal (zeroHalfControlFun R) = 0 :=
        ENNReal.ofReal_eq_zero.mpr
          (by rw [zeroHalfControlFun_apply]; exact max_le le_rfl (by linarith))
      rw [hzero]
      exact bot_le
  let E₀ : Set ℝ := Set.Iic 0 ∪ Set.range ((↑) : ℤ → ℝ)
  have hZ_closed : IsClosed (Set.range ((↑) : ℤ → ℝ)) :=
    (IsRDiscrete.isClosed (r := 1) one_pos fun _ hx _ hy hne ↦
      Metric.isSeparatedBy_one_range_intCast hx hy hne)
  let E : ChabautyMetricCloseds ℝ 0 :=
    ChabautyMetricCloseds.ofIsClosed E₀ (isClosed_Iic.union hZ_closed)
  have hD_tendsto : Tendsto D atTop (𝓝 E) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    set η : ℝ := 1 / ((n : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hS_sub_E₀ : S n ⊆ E₀ := by
      rintro x (⟨k, rfl⟩ | hz)
      · exact Or.inl (div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg k)) (by positivity))
      · exact Or.inr hz
    have hdist_le : dist (D n) E ≤ η := by
      refine dist_le_of_inter_ball_subset_thickening hη_pos
        (inter_subset_left.trans (hS_sub_E₀.trans (self_subset_thickening hη_pos E₀))) ?_
      rintro x ⟨hx_E₀, -⟩
      rcases hx_E₀ with hx_nonpos | hz
      · have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
        set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
        have hk_nonpos : k ≤ 0 :=
          Int.floor_nonpos (mul_nonpos_of_nonpos_of_nonneg hx_nonpos hden.le)
        have hk_eq : (k : ℝ) = -(((-k).toNat : ℕ) : ℝ) := by
          have : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (neg_nonneg.mpr hk_nonpos)
          have h_int : k = -((-k).toNat : ℤ) := by omega
          exact_mod_cast h_int
        have hy_S : (k : ℝ) / ((n : ℝ) + 2) ∈ S n :=
          Or.inl ⟨(-k).toNat, hk_eq.symm ▸ rfl⟩
        have hlt_η : 1 / ((n : ℝ) + 2) < η :=
          one_div_lt_one_div_of_lt (by positivity) (by linarith)
        exact mem_thickening_iff.mpr
          ⟨(k : ℝ) / ((n : ℝ) + 2), hy_S, (dist_floor_scaled_le n x).trans_lt hlt_η⟩
      · exact self_subset_thickening hη_pos (S n) (subset_union_right hz)
    have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    exact hdist_le.trans_lt ((one_div_lt (by positivity) hε).mpr h1)
  have hE_mem : E ∈ controlledDeloneClosure ℝ 0 zeroHalfControlFun :=
    hcomp.isClosed.mem_of_tendsto hD_tendsto (Eventually.of_forall hD_mem)
  rcases hE_mem with hE_ctrl | hE_univ
  · obtain ⟨r, _, hr_pos, -, hdisc, -⟩ := hE_ctrl.1
    set y : ℝ := -min (r / 2) 1 with hy_def
    have hy_neg : y < 0 := neg_lt_zero.mpr (lt_min (half_pos hr_pos) one_pos)
    have hdist_le : r ≤ dist (0 : ℝ) y :=
      hdisc 0 (Or.inl le_rfl) y (Or.inl hy_neg.le) hy_neg.ne'
    have hdist_eq : dist (0 : ℝ) y = min (r / 2) 1 := by
      rw [Real.dist_eq, zero_sub, hy_def, neg_neg, abs_of_pos (lt_min (half_pos hr_pos) one_pos)]
    have : min (r / 2) 1 ≤ r / 2 := min_le_left _ _
    linarith
  · have hhalf_mem : (1 / 2 : ℝ) ∈ E₀ := by
      change (1 / 2 : ℝ) ∈ (E : Set ℝ)
      rw [hE_univ]
      exact trivial
    rcases hhalf_mem with hle | ⟨z, hz⟩
    · norm_num at hle
    · have h2z : ((2 * z : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by
        push_cast; linarith
      have h2z_int : 2 * z = 1 := Int.cast_injective h2z
      omega

/-- Without strict positivity on `(0, 1]`, there exists a sequence in
`controlledDeloneSpace ℝ 0 zeroHalfControlFun` converging to `ℝ` whose covering radii remain
equal to `1 / 2` and therefore do not tend to `0`. -/
theorem exists_not_tendsto_deloneCovRad_zero_zeroHalfControlFun :
    ∃ D : ℕ → ChabautyMetricCloseds ℝ 0,
      (∀ n, D n ∈ controlledDeloneSpace ℝ 0 zeroHalfControlFun) ∧
      Tendsto D atTop (𝓝 ChabautyMetricCloseds.univ) ∧
      ¬ Tendsto (fun n ↦ deloneCovRad (D n : Set ℝ)) atTop (𝓝 0) := by
  let S (n : ℕ) : Set ℝ :=
    {x ∈ scaledIntDelone n | x ≤ (n : ℝ) + 2 ∨ (n : ℝ) + 3 ≤ x}
  have hn2_mem : ∀ n : ℕ, (n : ℝ) + 2 ∈ S n := fun n ↦ by
    have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
    refine ⟨⟨((n : ℤ) + 2) * ((n : ℤ) + 2), ?_⟩, Or.inl le_rfl⟩
    push_cast
    exact mul_div_cancel_right₀ ((n : ℝ) + 2) hden
  have hn3_mem : ∀ n : ℕ, (n : ℝ) + 3 ∈ S n := fun n ↦ by
    have hden : ((n : ℝ) + 2) ≠ 0 := by positivity
    refine ⟨⟨((n : ℤ) + 3) * ((n : ℤ) + 2), ?_⟩, Or.inr le_rfl⟩
    push_cast
    exact mul_div_cancel_right₀ ((n : ℝ) + 3) hden
  have hS_half_dense : ∀ n : ℕ, IsRDense (1 / 2) (S n) := fun n x ↦ by
    have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hinv_le_half : 1 / ((n : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le two_pos (by linarith)
    by_cases hx1 : x ≤ (n : ℝ) + 2
    · set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
      have hy_le : (k : ℝ) / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
        rw [div_le_iff₀ hden]
        exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right hx1 hden.le)
      exact ⟨(k : ℝ) / ((n : ℝ) + 2), ⟨⟨k, rfl⟩, Or.inl hy_le⟩,
        (dist_floor_scaled_le n x).trans hinv_le_half⟩
    · push Not at hx1
      by_cases hx2 : x ≤ (n : ℝ) + 5 / 2
      · refine ⟨(n : ℝ) + 2, hn2_mem n, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
      · push Not at hx2
        by_cases hx3 : x < (n : ℝ) + 3
        · refine ⟨(n : ℝ) + 3, hn3_mem n, ?_⟩
          rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith
        · push Not at hx3
          set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
          have hy_ge : (n : ℝ) + 3 ≤ (((k + 1 : ℤ) : ℝ)) / ((n : ℝ) + 2) := by
            rw [le_div_iff₀ hden]
            have hlt_fl : x * ((n : ℝ) + 2) < (k : ℝ) + 1 := Int.lt_floor_add_one _
            have hmul : ((n : ℝ) + 3) * ((n : ℝ) + 2) ≤ x * ((n : ℝ) + 2) :=
              mul_le_mul_of_nonneg_right hx3 hden.le
            have hcast : (((k + 1 : ℤ) : ℝ)) = (k : ℝ) + 1 := by push_cast; rfl
            linarith
          exact ⟨(((k + 1 : ℤ) : ℝ)) / ((n : ℝ) + 2), ⟨⟨k + 1, rfl⟩, Or.inr hy_ge⟩,
            (dist_floor_succ_scaled_le n x).trans hinv_le_half⟩
  have hS_delone : ∀ n : ℕ, IsDeloneSet (S n) := fun n ↦
    ⟨1 / ((n : ℝ) + 2), 1 / 2, by positivity, by norm_num,
      (isDeloneWith_scaledIntDelone n).2.2.1.subset fun _ h ↦ h.1, hS_half_dense n⟩
  have hS_cov_eq : ∀ n : ℕ, deloneCovRad (S n) = 1 / 2 := fun n ↦ by
    refine le_antisymm (deloneCovRad_le (by norm_num) (hS_half_dense n)) ?_
    refine (hS_delone n).le_deloneCovRad_of_forall_dist ((n : ℝ) + 5 / 2) fun y hy ↦ ?_
    rcases hy.2 with hy_le | hy_ge
    · rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    · rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith
  let D (n : ℕ) : ChabautyMetricCloseds ℝ 0 :=
    ChabautyMetricCloseds.ofIsClosed (S n) (hS_delone n).isClosed
  refine ⟨D, fun n ↦ ?_, ?_, ?_⟩
  · refine ⟨hS_delone n, ?_, fun R _ hRcov ↦ ?_⟩
    · change deloneCovRad (S n) ≤ 1
      rw [hS_cov_eq n]; norm_num
    · change R ≤ deloneCovRad (S n) at hRcov
      rw [hS_cov_eq n] at hRcov
      have hzero : ENNReal.ofReal (zeroHalfControlFun R) = 0 :=
        ENNReal.ofReal_eq_zero.mpr
          (by rw [zeroHalfControlFun_apply]; exact max_le le_rfl (by linarith))
      rw [hzero]
      exact bot_le
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    set η : ℝ := 1 / ((n : ℝ) + 1)
    have hη_pos : 0 < η := by positivity
    have hdist_le : dist (D n) ChabautyMetricCloseds.univ ≤ η := by
      refine dist_le_of_inter_ball_subset_thickening hη_pos
        (fun x _ ↦ self_subset_thickening hη_pos Set.univ (mem_univ x)) ?_
      rintro x ⟨-, hx_ball⟩
      rw [mem_ball, one_div_one_div, Real.dist_eq, sub_zero] at hx_ball
      have hx_lt_n1 : x < (n : ℝ) + 1 := (le_abs_self x).trans_lt hx_ball
      have hden : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      set k : ℤ := ⌊x * ((n : ℝ) + 2)⌋
      have hy_le : (k : ℝ) / ((n : ℝ) + 2) ≤ (n : ℝ) + 2 := by
        rw [div_le_iff₀ hden]
        exact (Int.floor_le _).trans (mul_le_mul_of_nonneg_right (by linarith) hden.le)
      have hlt_η : 1 / ((n : ℝ) + 2) < η :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      exact mem_thickening_iff.mpr ⟨(k : ℝ) / ((n : ℝ) + 2), ⟨⟨k, rfl⟩, Or.inl hy_le⟩,
        (dist_floor_scaled_le n x).trans_lt hlt_η⟩
    have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast Nat.le_succ_of_le hn)
    exact hdist_le.trans_lt ((one_div_lt (by positivity) hε).mpr h1)
  · intro h_lim
    have h_const : (fun n : ℕ ↦ deloneCovRad (D n : Set ℝ)) = fun _ ↦ (1 / 2 : ℝ) :=
      funext hS_cov_eq
    rw [h_const] at h_lim
    have heq : (1 / 2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds h_lim
    norm_num at heq

end RealWitnesses

end Papers.arxiv_2312_09363

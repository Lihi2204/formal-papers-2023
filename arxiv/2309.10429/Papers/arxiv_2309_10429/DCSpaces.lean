module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoran D. Mitrovic, Ivan D. Arandjelovic,
   "Some fixed points results for extended nonlinear contractions defined on $d-CS$ spaces",
   arXiv:2309.10429, https://arxiv.org/abs/2309.10429. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# $d$-C Spaces, $d$-CS Spaces, and Quasi-Metric Spaces

This module formalizes under standard Lean axioms the topological and metric-like space
foundations of Aranđelović and Mitrović (`arXiv:2309.10429`), covering distance axioms,
quasi-metric spaces, $d$-C and $d$-CS spaces, properties (W3) and (JMS), and diameter
characterizations.

## Main declarations

* `Papers.arxiv_2309_10429.IsNonnegDist`, `SatisfiesA0`, `SatisfiesA1`, `SatisfiesA2`,
  `SatisfiesA3`, `IsDislocatedMetric`, `IsMetricDist`, `IsSymmetricDist`,
  `IsPseudoQuasiMetric`, `IsQuasiMetric`: the five distance-axiom space classes.
* `Papers.arxiv_2309_10429.dBall`, `DConvergesTo`, `IsLeftCauchy`,
  `IsCompleteQuasiMetric`, `IsSeqContinuousQuasiMetric`, `wilsonQuasiMetric`: balls, left
  convergence, left Cauchy completeness, sequential continuity, and Wilson's asymmetric
  quasi-metric on $\mathbb{R}$.
* `Papers.arxiv_2309_10429.setDist`, `dcTopology`, `unitIntervalRevDist`: the closed-set
  topology $\tau_d$ of a $d$-C space and the unit-interval reverse distance witness.
* `Papers.arxiv_2309_10429.IsLeftSeqContinuous`, `SatisfiesW3`, `SatisfiesJMS`, `dSetDiam`,
  `satisfiesJMS_tfae`, `satisfiesJMS_iff_exists_max_lt`, `IsDCSSpace`: left sequential
  $d$-continuity, Fréchet limit uniqueness, the Jachymski–Matkowski–Świątkowski property,
  its diameter characterizations, and $d$-CS spaces.

## Source correspondence

* Section 2.2, Definition 2.5: `SatisfiesA0`–`SatisfiesA3`,
  `IsDislocatedMetric`, `IsMetricDist`, `IsSymmetricDist`, `IsPseudoQuasiMetric`,
  `IsQuasiMetric`, and hierarchy/Mathlib `MetricSpace` bridges.
* Section 2.2, Example 2.6 and Definition 2.7: `wilsonQuasiMetric`, `dBall`,
  `DConvergesTo`, `IsLeftCauchy`, `IsCompleteQuasiMetric`, `IsSeqContinuousQuasiMetric`.
* Section 3, Definition 3.1 and Example 3.2: `setDist`, `setDistReal`,
  `IsDCClosed`, `dcTopology`, `unitIntervalRevDist`.
* Section 3, Proposition 3.3: `exists_dBall_subset_of_isOpen_dcTopology`,
  `tendsto_dcTopology_of_dConvergesTo`, `hasBasis_nhds_dcTopology_iff`,
  `errata_prop3_1_not_mem_nhds_unitIntervalRevDist`, `fanSeqSymDist`, and
  `errata_prop3_1_zero_diag_symmetric_not_hasBasis`.
* Section 3, Definitions 3.4–3.5, Theorem 3.6,
  Remark 3.7, and Definition 3.8: `IsLeftSeqContinuous`, `SatisfiesW3`,
  `SatisfiesJMS`, `dSetDiam`, `satisfiesJMS_tfae`, `satisfiesJMS_iff_exists_max_lt`,
  `IsDCSSpace`.

## Formalization Notes

* Section 3, Proposition 3.3: Every $\tau_d$-open neighborhood of $x$ contains
  some ball $B(x, \eta)$ and $d$-convergence implies $\tau_d$-convergence, but $\{B(x, r) : r > 0\}$
  need not form a neighborhood basis in $\tau_d$ on general $d$-C spaces; on Example 3.2
  (`unitIntervalRevDist`), $B(1, 1) \notin \mathcal{N}_{\tau_d}(1)$, and on the symmetric space
  $(\mathbb{N} \times \mathbb{N}, \mathrm{fanSeqSymDist})$ satisfying `(A1)` and `(A2)`,
  $B((0, 0), 1) \notin \mathcal{N}_{\tau_d}((0, 0))$.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Papers.arxiv_2309_10429

/-! ### Section 2.2: Distance axioms and space classes -/

section DistanceAxioms

variable {X : Type*}

/-- Nonnegativity of a distance functional `d : X → X → ℝ`. -/
def IsNonnegDist (d : X → X → ℝ) : Prop :=
  ∀ x y, 0 ≤ d x y

/-- Definitional unfolding of `IsNonnegDist`. -/
theorem isNonnegDist_def (d : X → X → ℝ) : IsNonnegDist d = (∀ x y, 0 ≤ d x y) := rfl

/-- Characterization of `IsNonnegDist`. -/
@[simp, grind =]
theorem isNonnegDist_iff {d : X → X → ℝ} : IsNonnegDist d ↔ ∀ x y, 0 ≤ d x y := Iff.rfl

/-- Axiom `(A0)`: `d x y = 0` implies `x = y`. -/
def SatisfiesA0 (d : X → X → ℝ) : Prop := ∀ x y, d x y = 0 → x = y

/-- Definitional unfolding of `SatisfiesA0`. -/
theorem satisfiesA0_def (d : X → X → ℝ) : SatisfiesA0 d = (∀ x y, d x y = 0 → x = y) := rfl

/-- Characterization of `SatisfiesA0`. -/
@[simp, grind =]
theorem satisfiesA0_iff {d : X → X → ℝ} : SatisfiesA0 d ↔ ∀ x y, d x y = 0 → x = y := Iff.rfl

/-- Axiom `(A1)`: `d x y = 0` if and only if `x = y`. -/
def SatisfiesA1 (d : X → X → ℝ) : Prop := ∀ x y, d x y = 0 ↔ x = y

/-- Definitional unfolding of `SatisfiesA1`. -/
theorem satisfiesA1_def (d : X → X → ℝ) : SatisfiesA1 d = (∀ x y, d x y = 0 ↔ x = y) := rfl

/-- Characterization of `SatisfiesA1`. -/
@[simp, grind =]
theorem satisfiesA1_iff {d : X → X → ℝ} : SatisfiesA1 d ↔ ∀ x y, d x y = 0 ↔ x = y := Iff.rfl

/-- Axiom `(A2)`: symmetry `d x y = d y x`. -/
def SatisfiesA2 (d : X → X → ℝ) : Prop := ∀ x y, d x y = d y x

/-- Definitional unfolding of `SatisfiesA2`. -/
theorem satisfiesA2_def (d : X → X → ℝ) : SatisfiesA2 d = (∀ x y, d x y = d y x) := rfl

/-- Characterization of `SatisfiesA2`. -/
@[simp, grind =]
theorem satisfiesA2_iff {d : X → X → ℝ} : SatisfiesA2 d ↔ ∀ x y, d x y = d y x := Iff.rfl

/-- Axiom `(A3)`: triangle inequality `d x y ≤ d x z + d z y`. -/
def SatisfiesA3 (d : X → X → ℝ) : Prop := ∀ x y z, d x y ≤ d x z + d z y

/-- Definitional unfolding of `SatisfiesA3`. -/
theorem satisfiesA3_def (d : X → X → ℝ) :
    SatisfiesA3 d = (∀ x y z, d x y ≤ d x z + d z y) := rfl

/-- Characterization of `SatisfiesA3`. -/
@[simp, grind =]
theorem satisfiesA3_iff {d : X → X → ℝ} :
    SatisfiesA3 d ↔ ∀ x y z, d x y ≤ d x z + d z y := Iff.rfl

/-- Axiom `(A1)` implies axiom `(A0)`. -/
theorem SatisfiesA1.satisfiesA0 {d : X → X → ℝ} (h : SatisfiesA1 d) : SatisfiesA0 d :=
  fun x y hxy ↦ (h x y).mp hxy

/-- Axiom `(A1)` implies vanishing on the diagonal. -/
theorem SatisfiesA1.self {d : X → X → ℝ} (h : SatisfiesA1 d) (x : X) : d x x = 0 :=
  (h x x).mpr rfl

/-- Nonnegativity and `(A0)` give strict positivity for distinct points. -/
theorem IsNonnegDist.pos_of_ne {d : X → X → ℝ} (hd : IsNonnegDist d) (ha0 : SatisfiesA0 d)
    {x y : X} (hxy : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hd x y) (fun h ↦ hxy (ha0 x y h.symm))

/-- Dislocated (pseudo-metric / metric-like) distance: nonnegative with `(A0)`, `(A2)`, `(A3)`. -/
def IsDislocatedMetric (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d

/-- Definitional unfolding of `IsDislocatedMetric`. -/
theorem isDislocatedMetric_def (d : X → X → ℝ) :
    IsDislocatedMetric d =
      (IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d) := rfl

/-- Characterization of `IsDislocatedMetric`. -/
@[simp, grind =]
theorem isDislocatedMetric_iff {d : X → X → ℝ} :
    IsDislocatedMetric d ↔
      IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d := Iff.rfl

/-- Metric distance: nonnegative with `(A1)`, `(A2)`, `(A3)`. -/
def IsMetricDist (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d

/-- Definitional unfolding of `IsMetricDist`. -/
theorem isMetricDist_def (d : X → X → ℝ) :
    IsMetricDist d = (IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d) := rfl

/-- Characterization of `IsMetricDist`. -/
@[simp, grind =]
theorem isMetricDist_iff {d : X → X → ℝ} :
    IsMetricDist d ↔ IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d ∧ SatisfiesA3 d := Iff.rfl

/-- Symmetric space distance: nonnegative with `(A1)` and `(A2)`. -/
def IsSymmetricDist (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d

/-- Definitional unfolding of `IsSymmetricDist`. -/
theorem isSymmetricDist_def (d : X → X → ℝ) :
    IsSymmetricDist d = (IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d) := rfl

/-- Characterization of `IsSymmetricDist`. -/
@[simp, grind =]
theorem isSymmetricDist_iff {d : X → X → ℝ} :
    IsSymmetricDist d ↔ IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA2 d := Iff.rfl

/-- Pseudo quasi-metric distance: nonnegative with `(A0)` and `(A3)`. -/
def IsPseudoQuasiMetric (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA3 d

/-- Definitional unfolding of `IsPseudoQuasiMetric`. -/
theorem isPseudoQuasiMetric_def (d : X → X → ℝ) :
    IsPseudoQuasiMetric d = (IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA3 d) := rfl

/-- Characterization of `IsPseudoQuasiMetric`. -/
@[simp, grind =]
theorem isPseudoQuasiMetric_iff {d : X → X → ℝ} :
    IsPseudoQuasiMetric d ↔ IsNonnegDist d ∧ SatisfiesA0 d ∧ SatisfiesA3 d := Iff.rfl

/-- Quasi-metric distance: nonnegative with `(A1)` and `(A3)`. -/
def IsQuasiMetric (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA3 d

/-- Definitional unfolding of `IsQuasiMetric`. -/
theorem isQuasiMetric_def (d : X → X → ℝ) :
    IsQuasiMetric d = (IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA3 d) := rfl

/-- Characterization of `IsQuasiMetric`. -/
@[simp, grind =]
theorem isQuasiMetric_iff {d : X → X → ℝ} :
    IsQuasiMetric d ↔ IsNonnegDist d ∧ SatisfiesA1 d ∧ SatisfiesA3 d := Iff.rfl

/-- Every metric distance is a dislocated metric distance. -/
theorem IsMetricDist.isDislocatedMetric {d : X → X → ℝ} (h : IsMetricDist d) :
    IsDislocatedMetric d := ⟨h.1, h.2.1.satisfiesA0, h.2.2.1, h.2.2.2⟩

/-- Every metric distance is a symmetric space distance. -/
theorem IsMetricDist.isSymmetricDist {d : X → X → ℝ} (h : IsMetricDist d) :
    IsSymmetricDist d := ⟨h.1, h.2.1, h.2.2.1⟩

/-- Every metric distance is a quasi-metric distance. -/
theorem IsMetricDist.isQuasiMetric {d : X → X → ℝ} (h : IsMetricDist d) :
    IsQuasiMetric d := ⟨h.1, h.2.1, h.2.2.2⟩

/-- Every quasi-metric distance is a pseudo quasi-metric distance. -/
theorem IsQuasiMetric.isPseudoQuasiMetric {d : X → X → ℝ} (h : IsQuasiMetric d) :
    IsPseudoQuasiMetric d := ⟨h.1, h.2.1.satisfiesA0, h.2.2⟩

/-- Every dislocated metric distance is a pseudo quasi-metric distance. -/
theorem IsDislocatedMetric.isPseudoQuasiMetric {d : X → X → ℝ} (h : IsDislocatedMetric d) :
    IsPseudoQuasiMetric d := ⟨h.1, h.2.1, h.2.2.2⟩

/-- Nonnegativity extracted from `IsQuasiMetric`. -/
theorem IsQuasiMetric.nonneg {d : X → X → ℝ} (h : IsQuasiMetric d) : IsNonnegDist d := h.1

/-- Axiom `(A1)` extracted from `IsQuasiMetric`. -/
theorem IsQuasiMetric.a1 {d : X → X → ℝ} (h : IsQuasiMetric d) : SatisfiesA1 d := h.2.1

/-- Axiom `(A3)` extracted from `IsQuasiMetric`. -/
theorem IsQuasiMetric.a3 {d : X → X → ℝ} (h : IsQuasiMetric d) : SatisfiesA3 d := h.2.2

/-- Self-distance vanishes in any quasi-metric space. -/
theorem IsQuasiMetric.self {d : X → X → ℝ} (h : IsQuasiMetric d) (x : X) : d x x = 0 := h.a1.self x

/-- Standard Mathlib `MetricSpace` distance satisfies `IsMetricDist`. -/
theorem isMetricDist_dist [MetricSpace X] : IsMetricDist (dist : X → X → ℝ) :=
  ⟨fun _ _ ↦ dist_nonneg, fun _ _ ↦ dist_eq_zero, dist_comm, fun x y z ↦ dist_triangle x z y⟩

/-- Constructing a Mathlib `MetricSpace` whose `dist` equals a given `IsMetricDist` function. -/
@[instance_reducible]
noncomputable def IsMetricDist.toMetricSpace {d : X → X → ℝ} (hd : IsMetricDist d) :
    MetricSpace X :=
  let _top : TopologicalSpace X :=
    { IsOpen U := ∀ x ∈ U, ∃ ε > 0, ∀ y, d x y < ε → y ∈ U
      isOpen_univ := fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩
      isOpen_inter := fun _ _ hU hV x hx ↦ by
        rcases hU x hx.1 with ⟨r₁, hr₁, h₁⟩
        rcases hV x hx.2 with ⟨r₂, hr₂, h₂⟩
        exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦
          ⟨h₁ y (hy.trans_le (min_le_left _ _)), h₂ y (hy.trans_le (min_le_right _ _))⟩⟩
      isOpen_sUnion := fun _ hS x ⟨U, hU, hx⟩ ↦ by
        rcases hS U hU x hx with ⟨r, hr, hsub⟩
        exact ⟨r, hr, fun y hy ↦ ⟨U, hU, hsub y hy⟩⟩ }
  MetricSpace.ofDistTopology d (fun x ↦ (hd.2.1 x x).mpr rfl) hd.2.2.1
    (fun x y z ↦ hd.2.2.2 x z y) (fun _ ↦ Iff.rfl) (fun _ _ h ↦ (hd.2.1 _ _).mp h)

/-- The `MetricSpace` constructed from `IsMetricDist` preserves the underlying distance `d`. -/
@[simp]
theorem IsMetricDist.toMetricSpace_dist {d : X → X → ℝ} (hd : IsMetricDist d) (x y : X) :
    @dist X hd.toMetricSpace.toDist x y = d x y := rfl

end DistanceAxioms

/-! ### Balls, left convergence, left Cauchy sequences, and quasi-metric completeness -/

section ConvergenceAndBalls

variable {X Y : Type*}

/-- Left open ball $B(x, r) = \{y \in X : d(y, x) < r\}$. -/
def dBall (d : X → X → ℝ) (x : X) (r : ℝ) : Set X := {y : X | d y x < r}

/-- Definitional unfolding of `dBall`. -/
theorem dBall_def (d : X → X → ℝ) (x : X) (r : ℝ) : dBall d x r = {y : X | d y x < r} := rfl

/-- Membership characterization for `dBall`. -/
@[simp, grind =]
theorem mem_dBall_iff {d : X → X → ℝ} {x y : X} {r : ℝ} : y ∈ dBall d x r ↔ d y x < r := Iff.rfl

/-- Center membership in `dBall` when `d x x = 0` and `0 < r`. -/
theorem mem_dBall_self {d : X → X → ℝ} {x : X} {r : ℝ} (hxx : d x x = 0) (hr : 0 < r) :
    x ∈ dBall d x r := by simpa [hxx] using hr

/-- Monotonicity of `dBall` in the radius. -/
theorem dBall_mono {d : X → X → ℝ} {x : X} {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    dBall d x r₁ ⊆ dBall d x r₂ := fun _ hy ↦ lt_of_lt_of_le hy hr

/-- Left $d$-convergence $\lim^d x_n = x$, i.e. $\lim_{n \to \infty} d(x_n, x) = 0$. -/
def DConvergesTo (d : X → X → ℝ) (u : ℕ → X) (x : X) : Prop :=
  Tendsto (fun n ↦ d (u n) x) atTop (nhds 0)

/-- Definitional unfolding of `DConvergesTo`. -/
theorem dConvergesTo_def (d : X → X → ℝ) (u : ℕ → X) (x : X) :
    DConvergesTo d u x = Tendsto (fun n ↦ d (u n) x) atTop (nhds 0) := rfl

/-- Characterization of `DConvergesTo`. -/
@[simp, grind =]
theorem dConvergesTo_iff {d : X → X → ℝ} {u : ℕ → X} {x : X} :
    DConvergesTo d u x ↔ Tendsto (fun n ↦ d (u n) x) atTop (nhds 0) := Iff.rfl

/-- $\varepsilon$-$N$ characterization of `DConvergesTo` for nonnegative distances. -/
theorem dConvergesTo_iff_eps {d : X → X → ℝ} (hd : IsNonnegDist d) {u : ℕ → X} {x : X} :
    DConvergesTo d u x ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, d (u n) x < ε := by
  rw [dConvergesTo_iff, Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hd (u n) x)] at hdist
  · intro h ε hε
    rcases h ε hε with ⟨N, hN⟩
    exact ⟨N, fun n hn ↦ by rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd (u n) x)]; exact hN n hn⟩

/-- A constant sequence $d$-converges to its value when `d x x = 0`. -/
theorem dConvergesTo_const {d : X → X → ℝ} {x : X} (hxx : d x x = 0) :
    DConvergesTo d (fun _ ↦ x) x := by simp [DConvergesTo, hxx]

/-- Shifting a sequence preserves `DConvergesTo`. -/
theorem DConvergesTo.shift {d : X → X → ℝ} {u : ℕ → X} {x : X} (hu : DConvergesTo d u x)
    (k : ℕ) : DConvergesTo d (fun n ↦ u (n + k)) x := hu.comp (tendsto_add_atTop_nat k)

/-- Subsequences tending to infinity preserve `DConvergesTo`. -/
theorem DConvergesTo.subseq {d : X → X → ℝ} {u : ℕ → X} {x : X} (hu : DConvergesTo d u x)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) : DConvergesTo d (u ∘ φ) x := hu.comp hφ

/-- Pointwise smaller nonnegative distances preserve `DConvergesTo`. -/
theorem DConvergesTo.mono_dist {d₁ d₂ : X → X → ℝ} (hd₁ : IsNonnegDist d₁)
    (hle : ∀ a b, d₁ a b ≤ d₂ a b) {u : ℕ → X} {x : X} (hu : DConvergesTo d₂ u x) :
    DConvergesTo d₁ u x :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n ↦ hd₁ (u n) x) (fun n ↦ hle (u n) x)

/-- Left Cauchy sequence: $\forall \varepsilon > 0, \exists N, \forall m > n \ge N$,
$d(x_n, x_m) < \varepsilon$. -/
def IsLeftCauchy (d : X → X → ℝ) (u : ℕ → X) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, N ≤ n → n < m → d (u n) (u m) < ε

/-- Definitional unfolding of `IsLeftCauchy`. -/
theorem isLeftCauchy_def (d : X → X → ℝ) (u : ℕ → X) :
    IsLeftCauchy d u =
      (∀ ε > 0, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, N ≤ n → n < m → d (u n) (u m) < ε) := rfl

/-- Characterization of `IsLeftCauchy`. -/
@[simp, grind =]
theorem isLeftCauchy_iff {d : X → X → ℝ} {u : ℕ → X} :
    IsLeftCauchy d u ↔
      ∀ ε > 0, ∃ N : ℕ, ∀ ⦃n m : ℕ⦄, N ≤ n → n < m → d (u n) (u m) < ε := Iff.rfl

/-- Shifting a left Cauchy sequence preserves `IsLeftCauchy`. -/
theorem IsLeftCauchy.shift {d : X → X → ℝ} {u : ℕ → X} (hu : IsLeftCauchy d u) (k : ℕ) :
    IsLeftCauchy d (fun n ↦ u (n + k)) := by
  intro ε hε; rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun n m hn hnm ↦ hN (Nat.le_add_right_of_le hn) (Nat.add_lt_add_right hnm k)⟩

/-- Pointwise smaller distances inherit `IsLeftCauchy`. -/
theorem IsLeftCauchy.mono_dist {d₁ d₂ : X → X → ℝ} (hle : ∀ a b, d₁ a b ≤ d₂ a b)
    {u : ℕ → X} (hu : IsLeftCauchy d₂ u) : IsLeftCauchy d₁ u := by
  intro ε hε; rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun n m hn hnm ↦ lt_of_le_of_lt (hle _ _) (hN hn hnm)⟩

/-- Left completeness of a quasi-metric space. -/
def IsCompleteQuasiMetric (d : X → X → ℝ) : Prop :=
  IsQuasiMetric d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x

/-- Definitional unfolding of `IsCompleteQuasiMetric`. -/
theorem isCompleteQuasiMetric_def (d : X → X → ℝ) :
    IsCompleteQuasiMetric d =
      (IsQuasiMetric d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x) := rfl

/-- Characterization of `IsCompleteQuasiMetric`. -/
@[simp, grind =]
theorem isCompleteQuasiMetric_iff {d : X → X → ℝ} :
    IsCompleteQuasiMetric d ↔
      IsQuasiMetric d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x := Iff.rfl

/-- Sequential continuity between quasi-metric spaces. -/
def IsSeqContinuousQuasiMetric (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃p : X⦄, DConvergesTo dX u p → DConvergesTo dY (fun n ↦ f (u n)) (f p)

/-- Definitional unfolding of `IsSeqContinuousQuasiMetric`. -/
theorem isSeqContinuousQuasiMetric_def (dX : X → X → ℝ) (dY : Y → Y → ℝ) (f : X → Y) :
    IsSeqContinuousQuasiMetric dX dY f =
      (∀ ⦃u : ℕ → X⦄ ⦃p : X⦄,
        DConvergesTo dX u p → DConvergesTo dY (fun n ↦ f (u n)) (f p)) := rfl

/-- Characterization of `IsSeqContinuousQuasiMetric`. -/
@[simp, grind =]
theorem isSeqContinuousQuasiMetric_iff {dX : X → X → ℝ} {dY : Y → Y → ℝ} {f : X → Y} :
    IsSeqContinuousQuasiMetric dX dY f ↔
      ∀ ⦃u : ℕ → X⦄ ⦃p : X⦄,
        DConvergesTo dX u p → DConvergesTo dY (fun n ↦ f (u n)) (f p) := Iff.rfl

end ConvergenceAndBalls

/-! ### Example 2.6: Wilson's asymmetric quasi-metric on $\mathbb{R}$ -/

section WilsonExample

/-- Wilson's asymmetric quasi-metric on $\mathbb{R}$: $d(x, y) = |y - x| + (y - x)/2$. -/
noncomputable def wilsonQuasiMetric (x y : ℝ) : ℝ := |y - x| + (y - x) / 2

/-- Definitional unfolding of `wilsonQuasiMetric`. -/
theorem wilsonQuasiMetric_def (x y : ℝ) : wilsonQuasiMetric x y = |y - x| + (y - x) / 2 := rfl

/-- Pointwise formula for `wilsonQuasiMetric`. -/
@[simp, grind =]
theorem wilsonQuasiMetric_apply (x y : ℝ) : wilsonQuasiMetric x y = |y - x| + (y - x) / 2 := rfl

/-- Lower comparison with Euclidean distance: $|y - x| \le 2 d(x, y)$. -/
theorem abs_sub_le_two_mul_wilsonQuasiMetric (x y : ℝ) :
    |y - x| ≤ 2 * wilsonQuasiMetric x y := by
  have h : -|y - x| ≤ y - x := neg_abs_le (y - x)
  rw [wilsonQuasiMetric_apply]
  linarith

/-- Upper comparison with Euclidean distance: $d(x, y) \le \frac{3}{2} |y - x|$. -/
theorem wilsonQuasiMetric_le_three_div_two_mul_abs_sub (x y : ℝ) :
    wilsonQuasiMetric x y ≤ (3 / 2 : ℝ) * |y - x| := by
  have h : y - x ≤ |y - x| := le_abs_self (y - x)
  rw [wilsonQuasiMetric_apply]
  linarith

/-- Wilson's distance on $\mathbb{R}$ is a quasi-metric. -/
theorem isQuasiMetric_wilsonQuasiMetric : IsQuasiMetric wilsonQuasiMetric := by
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y z ↦ ?_⟩
  · linarith [abs_sub_le_two_mul_wilsonQuasiMetric x y, abs_nonneg (y - x)]
  · constructor
    · intro h
      have hle := abs_sub_le_two_mul_wilsonQuasiMetric x y
      rw [h, mul_zero] at hle
      exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm
    · rintro rfl; simp
  · have htri : |y - x| ≤ |y - z| + |z - x| := by
      simpa [sub_add_sub_cancel] using abs_add_le (y - z) (z - x)
    simp only [wilsonQuasiMetric_apply]
    linarith

/-- Wilson's quasi-metric is not symmetric (`(A2)` fails). -/
theorem not_satisfiesA2_wilsonQuasiMetric : ¬ SatisfiesA2 wilsonQuasiMetric := by
  intro hs
  have h01 := hs 0 1
  norm_num [wilsonQuasiMetric_apply] at h01

/-- Wilson's quasi-metric space on $\mathbb{R}$ is left complete. -/
theorem isCompleteQuasiMetric_wilsonQuasiMetric : IsCompleteQuasiMetric wilsonQuasiMetric := by
  refine ⟨isQuasiMetric_wilsonQuasiMetric, fun u hu ↦ ?_⟩
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    rcases hu (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    rcases eq_or_lt_of_le hn with rfl | hlt
    · simpa using hε
    · rw [Real.dist_eq]
      linarith [hN le_rfl hlt, abs_sub_le_two_mul_wilsonQuasiMetric (u N) (u n)]
  rcases cauchySeq_tendsto_of_complete hcauchy with ⟨x, hx⟩
  refine ⟨x, ?_⟩
  rw [dConvergesTo_iff_eps isQuasiMetric_wilsonQuasiMetric.nonneg]
  intro ε hε
  rw [Metric.tendsto_atTop] at hx
  rcases hx (2 * ε / 3) (by positivity) with ⟨N, hN⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, abs_sub_comm] at h1
  linarith [wilsonQuasiMetric_le_three_div_two_mul_abs_sub (u n) x]

end WilsonExample

/-! ### Section 3: $d$-C spaces, topology $\tau_d$, Example 3.2, and Proposition 3.3 -/

section DCSpaceTopology

variable {X : Type*}

/-- Extended point-to-set distance $d(A, x) = \inf_{a \in A} d(a, x)$ in $\mathbb{R}_{\ge 0}^\infty$
(taking value $\top$ when $A = \emptyset$ so $\emptyset$ is closed). -/
noncomputable def setDist (d : X → X → ℝ) (A : Set X) (x : X) : ℝ≥0∞ :=
  ⨅ a ∈ A, ENNReal.ofReal (d a x)

/-- Definitional unfolding of `setDist`. -/
theorem setDist_def (d : X → X → ℝ) (A : Set X) (x : X) :
    setDist d A x = ⨅ a ∈ A, ENNReal.ofReal (d a x) := rfl

/-- Pointwise evaluation of `setDist`. -/
@[simp, grind =]
theorem setDist_apply (d : X → X → ℝ) (A : Set X) (x : X) :
    setDist d A x = ⨅ a ∈ A, ENNReal.ofReal (d a x) := rfl

/-- Distance from the empty set is $\top$. -/
theorem setDist_empty (d : X → X → ℝ) (x : X) : setDist d ∅ x = ⊤ := by simp [setDist]

/-- Point-to-set distance on a union is the minimum of the two set distances. -/
theorem setDist_union (d : X → X → ℝ) (A B : Set X) (x : X) :
    setDist d (A ∪ B) x = min (setDist d A x) (setDist d B x) := by
  simp only [setDist, iInf_union]

/-- Antitonicity of `setDist` in the set argument. -/
theorem setDist_anti {d : X → X → ℝ} {A B : Set X} (hAB : A ⊆ B) (x : X) :
    setDist d B x ≤ setDist d A x := biInf_mono hAB

/-- Upper bound for `setDist` by any member of the set. -/
theorem setDist_le_of_mem {d : X → X → ℝ} {A : Set X} {a : X} (x : X) (ha : a ∈ A) :
    setDist d A x ≤ ENNReal.ofReal (d a x) := biInf_le (fun y ↦ ENNReal.ofReal (d y x)) ha

/-- Zero-distance characterization for `setDist`. -/
theorem setDist_eq_zero_iff {d : X → X → ℝ} {A : Set X} {x : X} :
    setDist d A x = 0 ↔ ∀ ε > 0, ∃ a ∈ A, d a x < ε := by
  constructor
  · intro h ε hε
    have hlt : (⨅ a : X, ⨅ _ : a ∈ A, ENNReal.ofReal (d a x)) < ENNReal.ofReal ε := by
      calc (⨅ a : X, ⨅ _ : a ∈ A, ENNReal.ofReal (d a x)) = setDist d A x := rfl
        _ = 0 := h
        _ < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
    rcases iInf_lt_iff.mp hlt with ⟨a, ha⟩
    rcases iInf_lt_iff.mp ha with ⟨haA, hax⟩
    exact ⟨a, haA, (ENNReal.ofReal_lt_ofReal_iff hε).mp hax⟩
  · intro h
    refine le_antisymm ?_ bot_le
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ ↦ ?_
    rcases h (δ : ℝ) hδ with ⟨a, ha, hax⟩
    calc
      setDist d A x ≤ ENNReal.ofReal (d a x) := setDist_le_of_mem x ha
      _ ≤ ENNReal.ofReal (δ : ℝ) := ENNReal.ofReal_le_ofReal hax.le
      _ = 0 + (δ : ℝ≥0∞) := by simp

/-- Real-valued infimum point-to-set distance $\inf \{d(a, x) : a \in A\}$. -/
noncomputable def setDistReal (d : X → X → ℝ) (A : Set X) (x : X) : ℝ :=
  sInf ((fun a ↦ d a x) '' A)

/-- Definitional unfolding of `setDistReal`. -/
theorem setDistReal_def (d : X → X → ℝ) (A : Set X) (x : X) :
    setDistReal d A x = sInf ((fun a ↦ d a x) '' A) := rfl

/-- On nonempty sets and nonnegative distances, `setDist` vanishes iff `setDistReal` vanishes. -/
theorem setDist_eq_zero_iff_setDistReal_eq_zero {d : X → X → ℝ} (hd : IsNonnegDist d)
    {A : Set X} (hA : A.Nonempty) {x : X} :
    setDist d A x = 0 ↔ setDistReal d A x = 0 := by
  have hbdd : BddBelow ((fun a ↦ d a x) '' A) := ⟨0, by rintro _ ⟨a, _, rfl⟩; exact hd a x⟩
  have himg : ((fun a ↦ d a x) '' A).Nonempty := hA.image _
  have hnonneg : 0 ≤ setDistReal d A x := le_csInf himg (by rintro _ ⟨a, _, rfl⟩; exact hd a x)
  rw [setDist_eq_zero_iff]
  constructor
  · intro h
    refine le_antisymm ?_ hnonneg
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases h ε hε with ⟨a, ha, hax⟩
    exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans (by linarith)
  · intro h ε hε
    rcases (csInf_lt_iff hbdd himg).mp (by linarith : setDistReal d A x < ε) with
      ⟨_, ⟨a, ha, rfl⟩, hax⟩
    exact ⟨a, ha, hax⟩

/-- Closedness predicate defining a $d$-C space: $\forall x, d(A, x) = 0 \implies x \in A$. -/
def IsDCClosed (d : X → X → ℝ) (A : Set X) : Prop :=
  ∀ x : X, setDist d A x = 0 → x ∈ A

/-- Definitional unfolding of `IsDCClosed`. -/
theorem isDCClosed_def (d : X → X → ℝ) (A : Set X) :
    IsDCClosed d A = (∀ x : X, setDist d A x = 0 → x ∈ A) := rfl

/-- Characterization of `IsDCClosed`. -/
@[simp, grind =]
theorem isDCClosed_iff {d : X → X → ℝ} {A : Set X} :
    IsDCClosed d A ↔ ∀ x : X, setDist d A x = 0 → x ∈ A := Iff.rfl

/-- The topology $\tau_d$ of a $d$-C space generated by `IsDCClosed d`. -/
@[instance_reducible]
def dcTopology (d : X → X → ℝ) : TopologicalSpace X :=
  TopologicalSpace.ofClosed {A : Set X | IsDCClosed d A}
    (fun x h ↦ by simp at h)
    (fun F hF x hx A hAF ↦ hF hAF x (le_antisymm
      ((setDist_anti (sInter_subset_of_mem hAF) x).trans hx.le) bot_le))
    (fun A hA B hB x hx ↦ by
      rw [setDist_union, min_eq_iff] at hx
      rcases hx with ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inl (hA x h)
      · exact Or.inr (hB x h))

/-- Closedness criterion in `dcTopology d`. -/
theorem isClosed_dcTopology_iff {d : X → X → ℝ} {A : Set X} :
    @IsClosed X (dcTopology d) A ↔ ∀ x : X, setDist d A x = 0 → x ∈ A := by
  let _top := dcTopology d
  rw [← isOpen_compl_iff]
  change (Aᶜ)ᶜ ∈ {S : Set X | IsDCClosed d S} ↔ _
  simp [IsDCClosed]

/-- Openness criterion in `dcTopology d` via `setDist`. -/
theorem isOpen_dcTopology_iff {d : X → X → ℝ} {U : Set X} :
    @IsOpen X (dcTopology d) U ↔ ∀ x ∈ U, setDist d Uᶜ x ≠ 0 := by
  have hcl : @IsOpen X (dcTopology d) U ↔ @IsClosed X (dcTopology d) Uᶜ :=
    (@isClosed_compl_iff _ (dcTopology d) U).symm
  rw [hcl, isClosed_dcTopology_iff]
  constructor
  · intro h x hx hzero; exact (h x hzero) hx
  · intro h x hzero; by_contra hx; exact h x (by simpa using hx) hzero

/-- Openness criterion in `dcTopology d` via left balls `dBall`. -/
theorem isOpen_dcTopology_iff_dBall {d : X → X → ℝ} {U : Set X} :
    @IsOpen X (dcTopology d) U ↔ ∀ x ∈ U, ∃ η > 0, dBall d x η ⊆ U := by
  rw [isOpen_dcTopology_iff]
  refine forall₂_congr fun x _ ↦ ?_
  rw [ne_eq, setDist_eq_zero_iff]
  push Not
  simp only [mem_compl_iff, subset_def, mem_dBall_iff]
  exact ⟨fun ⟨ε, hε, h⟩ ↦ ⟨ε, hε, fun y hy ↦ by by_contra hyU; linarith [h y hyU]⟩,
    fun ⟨η, hη, h⟩ ↦ ⟨η, hη, fun y hyU ↦ not_lt.mp fun hy ↦ hyU (h y hy)⟩⟩

/-- Every $\tau_d$-open neighborhood of $x$ contains a ball $B(x, \eta)$. -/
theorem exists_dBall_subset_of_isOpen_dcTopology {d : X → X → ℝ}
    {U : Set X} (hU : @IsOpen X (dcTopology d) U) {x : X} (hx : x ∈ U) :
    ∃ η > 0, dBall d x η ⊆ U :=
  isOpen_dcTopology_iff_dBall.mp hU x hx

/-- Left $d$-convergence implies topological convergence in $\tau_d$. -/
theorem tendsto_dcTopology_of_dConvergesTo {d : X → X → ℝ} (hd : IsNonnegDist d)
    {u : ℕ → X} {x : X} (hu : DConvergesTo d u x) :
    Tendsto u atTop (@nhds X (dcTopology d) x) := by
  rw [@tendsto_nhds X (dcTopology d)]
  intro U hU hxU
  rcases exists_dBall_subset_of_isOpen_dcTopology hU hxU with ⟨η, hη, hsub⟩
  rw [dConvergesTo_iff_eps hd] at hu
  rcases hu η hη with ⟨N, hN⟩
  exact eventually_atTop.mpr ⟨N, fun n hn ↦ hsub (hN n hn)⟩

/-- Exact condition under which left balls form a $\tau_d$-neighborhood basis at $x$. -/
theorem hasBasis_nhds_dcTopology_iff {d : X → X → ℝ} (x : X) :
    (@nhds X (dcTopology d) x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ dBall d x r) ↔
      ∀ r > 0, dBall d x r ∈ @nhds X (dcTopology d) x := by
  refine ⟨fun h r hr ↦ h.mem_of_mem hr, fun h ↦ ⟨fun U ↦ ?_⟩⟩
  constructor
  · intro hU
    rcases (@mem_nhds_iff _ (dcTopology d) x U).mp hU with ⟨V, hVU, hVopen, hxV⟩
    rcases exists_dBall_subset_of_isOpen_dcTopology hVopen hxV with ⟨η, hη, hsub⟩
    exact ⟨η, hη, hsub.trans hVU⟩
  · rintro ⟨r, hr, hrU⟩
    exact mem_of_superset (h r hr) hrU

end DCSpaceTopology

/-! ### Quasi-metric neighborhood basis equivalence in `dcTopology` -/

section QuasiMetricTopology

variable {X : Type*}

/-- In any quasi-metric space, every left open ball $B(x, r)$ is open in $\tau_d$. -/
theorem IsQuasiMetric.isOpen_dBall {d : X → X → ℝ} (hd : IsQuasiMetric d) (x : X) (r : ℝ) :
    @IsOpen X (dcTopology d) (dBall d x r) := by
  rw [isOpen_dcTopology_iff_dBall]
  intro y hy
  refine ⟨r - d y x, sub_pos.mpr hy, fun z hz ↦ ?_⟩
  have hzy : d z y < r - d y x := hz
  have htri : d z x ≤ d z y + d y x := hd.a3 z x y
  rw [mem_dBall_iff]
  linarith

/-- In any quasi-metric space, positive-radius left balls are neighborhoods of their centers. -/
theorem IsQuasiMetric.dBall_mem_nhds {d : X → X → ℝ} (hd : IsQuasiMetric d) (x : X) {r : ℝ}
    (hr : 0 < r) : dBall d x r ∈ @nhds X (dcTopology d) x :=
  @IsOpen.mem_nhds _ (dcTopology d) _ _ (hd.isOpen_dBall x r) (mem_dBall_self (hd.self x) hr)

/-- In any quasi-metric space, $\{B(x, r) : r > 0\}$ is a neighborhood basis at $x$ in $\tau_d$. -/
theorem IsQuasiMetric.hasBasis_nhds_dcTopology {d : X → X → ℝ} (hd : IsQuasiMetric d) (x : X) :
    (@nhds X (dcTopology d) x).HasBasis (fun r : ℝ ↦ 0 < r) (fun r ↦ dBall d x r) :=
  (hasBasis_nhds_dcTopology_iff x).mpr fun _ hr ↦ hd.dBall_mem_nhds x hr

/-- In any quasi-metric space, topological convergence in $\tau_d$ matches $d$-convergence. -/
theorem IsQuasiMetric.tendsto_dcTopology_iff_dConvergesTo {d : X → X → ℝ} (hd : IsQuasiMetric d)
    {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X (dcTopology d) x) ↔ DConvergesTo d u x := by
  rw [(hd.hasBasis_nhds_dcTopology x).tendsto_right_iff, dConvergesTo_iff_eps hd.nonneg]
  simp [mem_dBall_iff, eventually_atTop]

end QuasiMetricTopology

/-! ### Example 3.2 and Proposition 3.3 counterexample on $[0, 1]$ -/

section UnitIntervalRevExample

/-- Reverse distance $d(x, y) = 1 - |x - y|$ on $[0, 1]$ . -/
def unitIntervalRevDist (x y : Set.Icc (0 : ℝ) 1) : ℝ :=
  1 - |(x : ℝ) - (y : ℝ)|

/-- Definitional unfolding of `unitIntervalRevDist`. -/
theorem unitIntervalRevDist_def (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalRevDist x y = 1 - |(x : ℝ) - (y : ℝ)| := rfl

/-- Pointwise formula for `unitIntervalRevDist`. -/
@[simp, grind =]
theorem unitIntervalRevDist_apply (x y : Set.Icc (0 : ℝ) 1) :
    unitIntervalRevDist x y = 1 - |(x : ℝ) - (y : ℝ)| := rfl

/-- `unitIntervalRevDist` is nonnegative on $[0, 1]$. -/
theorem isNonnegDist_unitIntervalRevDist : IsNonnegDist unitIntervalRevDist := by
  intro ⟨x, hx0, hx1⟩ ⟨y, hy0, hy1⟩
  have habs : |x - y| ≤ 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  simp [unitIntervalRevDist, habs]

/-- For `unitIntervalRevDist`, $d(\{1\}, 0) = 0$. -/
theorem setDist_singleton_one_zero_unitIntervalRevDist :
    setDist unitIntervalRevDist {⟨1, by norm_num⟩} ⟨0, by norm_num⟩ = 0 := by
  simp [setDist, unitIntervalRevDist]

/-- For `unitIntervalRevDist`, $\{1\}$ is not $\tau_d$-closed. -/
theorem not_isClosed_singleton_one_unitIntervalRevDist :
    ¬ @IsClosed _ (dcTopology unitIntervalRevDist) {⟨1, by norm_num⟩} := by
  intro hclosed
  rw [isClosed_dcTopology_iff] at hclosed
  have hmem := hclosed ⟨0, by norm_num⟩ setDist_singleton_one_zero_unitIntervalRevDist
  simp only [mem_singleton_iff, Subtype.mk.injEq] at hmem
  norm_num at hmem

/-- For `unitIntervalRevDist`, $B(1, 1) = \{y \in [0, 1] : y < 1\}$. -/
theorem dBall_one_one_unitIntervalRevDist :
    dBall unitIntervalRevDist ⟨1, by norm_num⟩ 1 =
      {y : Set.Icc (0 : ℝ) 1 | (y : ℝ) < 1} := by
  ext ⟨y, hy0, hy1⟩
  simp only [mem_dBall_iff, unitIntervalRevDist_apply, Set.mem_ofPred_eq]
  have habs : |y - 1| = 1 - y := by
    rw [abs_of_nonpos (sub_nonpos.mpr hy1), neg_sub]
  rw [habs]
  constructor <;> intro h <;> linarith

/-- For `unitIntervalRevDist`, $B(1, 1)$ is not $\tau_d$-open. -/
theorem not_isOpen_dBall_one_one_unitIntervalRevDist :
    ¬ @IsOpen _ (dcTopology unitIntervalRevDist)
      (dBall unitIntervalRevDist ⟨1, by norm_num⟩ 1) := by
  intro hopen
  rw [isOpen_dcTopology_iff_dBall] at hopen
  rcases hopen ⟨0, by norm_num⟩ (by simp [unitIntervalRevDist]) with ⟨η, hη, hsub⟩
  have h1 : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈
      dBall unitIntervalRevDist ⟨0, by norm_num⟩ η := by
    simpa [unitIntervalRevDist] using hη
  have hmem := hsub h1
  simp [unitIntervalRevDist] at hmem

/-- Errata counterexample for the neighborhood-basis claim: in `unitIntervalRevDist`,
$B(1, 1) \notin \mathcal{N}_{\tau_d}(1)$, so left balls do not form a neighborhood basis at $1$. -/
theorem errata_prop3_1_not_mem_nhds_unitIntervalRevDist :
    dBall unitIntervalRevDist ⟨1, by norm_num⟩ 1 ∉
        @nhds _ (dcTopology unitIntervalRevDist) ⟨1, by norm_num⟩ ∧
      ¬ (@nhds _ (dcTopology unitIntervalRevDist) ⟨1, by norm_num⟩).HasBasis
        (fun r : ℝ ↦ 0 < r) (fun r ↦ dBall unitIntervalRevDist ⟨1, by norm_num⟩ r) := by
  have hnotmem : dBall unitIntervalRevDist ⟨1, by norm_num⟩ 1 ∉
      @nhds _ (dcTopology unitIntervalRevDist) ⟨1, by norm_num⟩ := by
    intro hnhds
    have h1 := @mem_of_mem_nhds _ (dcTopology unitIntervalRevDist) _ _ hnhds
    simp [unitIntervalRevDist] at h1
  refine ⟨hnotmem, fun hbasis ↦ hnotmem (hbasis.mem_of_mem zero_lt_one)⟩

/-- Convergence in $\tau_d$ need not imply $d$-convergence, witnessed by the constant sequence
$0$ for `unitIntervalRevDist`. -/
theorem not_dConvergesTo_of_tendsto_dcTopology_unitIntervalRevDist :
    Tendsto (fun _ : ℕ ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) atTop
        (@nhds _ (dcTopology unitIntervalRevDist) ⟨0, by norm_num⟩) ∧
      ¬ DConvergesTo unitIntervalRevDist
        (fun _ : ℕ ↦ (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ⟨0, by norm_num⟩ := by
  refine ⟨@tendsto_const_nhds _ (dcTopology unitIntervalRevDist) _ _ _, fun hconv ↦ ?_⟩
  simp [DConvergesTo, unitIntervalRevDist] at hconv

/-- Symmetric distance on $\mathbb{N} \times \mathbb{N}$ satisfying `(A1)` and `(A2)`:
$d((0, 0), (n + 1, 0)) = 1 / (n + 2)$, $d((n + 1, 0), (n + 1, k + 1)) = 1 / (k + 2)$, and $d = 2$
on all other distinct pairs. -/
noncomputable def fanSeqSymDist (x y : ℕ × ℕ) : ℝ :=
  if x = y then 0
  else if (x = (0, 0) ∧ 1 ≤ y.1 ∧ y.2 = 0) ∨ (y = (0, 0) ∧ 1 ≤ x.1 ∧ x.2 = 0) then
    1 / ((max x.1 y.1 : ℝ) + 1)
  else if 1 ≤ x.1 ∧ x.1 = y.1 ∧ ((x.2 = 0 ∧ 1 ≤ y.2) ∨ (y.2 = 0 ∧ 1 ≤ x.2)) then
    1 / ((max x.2 y.2 : ℝ) + 1)
  else 2

/-- Definitional unfolding of `fanSeqSymDist`. -/
theorem fanSeqSymDist_def (x y : ℕ × ℕ) :
    fanSeqSymDist x y =
      if x = y then 0
      else if (x = (0, 0) ∧ 1 ≤ y.1 ∧ y.2 = 0) ∨ (y = (0, 0) ∧ 1 ≤ x.1 ∧ x.2 = 0) then
        1 / ((max x.1 y.1 : ℝ) + 1)
      else if 1 ≤ x.1 ∧ x.1 = y.1 ∧ ((x.2 = 0 ∧ 1 ≤ y.2) ∨ (y.2 = 0 ∧ 1 ≤ x.2)) then
        1 / ((max x.2 y.2 : ℝ) + 1)
      else 2 := rfl

/-- `fanSeqSymDist` vanishes on the diagonal. -/
@[simp, grind =]
theorem fanSeqSymDist_self (x : ℕ × ℕ) : fanSeqSymDist x x = 0 := by
  simp [fanSeqSymDist_def]

/-- Even on a symmetric space (`IsSymmetricDist`, satisfying `(A1)` and `(A2)` so
$d(x, x) = 0$ for all $x$), a positive-radius left ball $B((0, 0), 1)$ need not belong to
$\mathcal{N}_{\tau_d}((0, 0))$, so $\{B((0, 0), r) : r > 0\}$ does not form a neighborhood basis at
$(0, 0)$ in $\tau_d$. -/
theorem errata_prop3_1_zero_diag_symmetric_not_hasBasis :
    IsSymmetricDist fanSeqSymDist ∧
      dBall fanSeqSymDist (0, 0) 1 ∉ @nhds _ (dcTopology fanSeqSymDist) (0, 0) ∧
      ¬ (@nhds _ (dcTopology fanSeqSymDist) (0, 0)).HasBasis
        (fun r : ℝ ↦ 0 < r) (fun r ↦ dBall fanSeqSymDist (0, 0) r) := by
  have hpos : ∀ x y : ℕ × ℕ, x ≠ y → 0 < fanSeqSymDist x y := by
    intro x y hne
    rw [fanSeqSymDist_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
    split_ifs <;> positivity
  have hsym : IsSymmetricDist fanSeqSymDist := by
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x y ↦ ?_⟩
    · by_cases hxy : x = y
      · simp [hxy]
      · exact (hpos x y hxy).le
    · constructor
      · intro h0
        by_contra hne
        exact (hpos x y hne).ne' h0
      · intro hxy
        simp [hxy]
    · have heq1 : (x = y) ↔ (y = x) := eq_comm
      have hor1 :
          ((x = (0, 0) ∧ 1 ≤ y.1 ∧ y.2 = 0) ∨ (y = (0, 0) ∧ 1 ≤ x.1 ∧ x.2 = 0)) ↔
          ((y = (0, 0) ∧ 1 ≤ x.1 ∧ x.2 = 0) ∨ (x = (0, 0) ∧ 1 ≤ y.1 ∧ y.2 = 0)) := Or.comm
      have hor2 :
          (1 ≤ x.1 ∧ x.1 = y.1 ∧ ((x.2 = 0 ∧ 1 ≤ y.2) ∨ (y.2 = 0 ∧ 1 ≤ x.2))) ↔
          (1 ≤ y.1 ∧ y.1 = x.1 ∧ ((y.2 = 0 ∧ 1 ≤ x.2) ∨ (x.2 = 0 ∧ 1 ≤ y.2))) := by
        constructor <;> rintro ⟨ha, hb, hc⟩ <;> exact ⟨hb ▸ ha, hb.symm, hc.symm⟩
      rw [fanSeqSymDist_def, fanSeqSymDist_def]
      simp only [heq1, hor1, hor2, max_comm (x.1 : ℝ), max_comm (x.2 : ℝ)]
  have hnotnhds : dBall fanSeqSymDist (0, 0) 1 ∉ @nhds _ (dcTopology fanSeqSymDist) (0, 0) := by
    intro hnhds
    rcases (@mem_nhds_iff _ (dcTopology fanSeqSymDist) (0, 0) _).mp hnhds with
      ⟨V, hVB, hVopen, h0V⟩
    rw [isOpen_dcTopology_iff_dBall] at hVopen
    rcases hVopen (0, 0) h0V with ⟨η, hη, hball0⟩
    rcases exists_nat_gt (1 / η) with ⟨n, hn⟩
    have hn_mem : (n + 1, 0) ∈ V := by
      refine hball0 ?_
      have hd1 : fanSeqSymDist (n + 1, 0) (0, 0) = 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        rw [fanSeqSymDist_def]
        split_ifs with h_eq h_a
        · simp at h_eq
        · have hmax1 : (max (n + 1 : ℕ) 0 : ℕ) = n + 1 := Nat.max_zero (n + 1)
          rw [← Nat.cast_max, hmax1]
        · exfalso; exact h_a (Or.inr ⟨rfl, by omega, rfl⟩)
        · exfalso; exact h_a (Or.inr ⟨rfl, by omega, rfl⟩)
      rw [mem_dBall_iff, hd1]
      have hpos_n : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos_n]
      have hn' : 1 < (n : ℝ) * η := (div_lt_iff₀ hη).mp hn
      push_cast
      nlinarith
    rcases hVopen (n + 1, 0) hn_mem with ⟨δ, hδ, hballn⟩
    rcases exists_nat_gt (1 / δ) with ⟨k, hk⟩
    have hk_mem : (n + 1, k + 1) ∈ V := by
      refine hballn ?_
      have hd2 : fanSeqSymDist (n + 1, k + 1) (n + 1, 0) = 1 / (((k + 1 : ℕ) : ℝ) + 1) := by
        rw [fanSeqSymDist_def]
        split_ifs with h_eq h_a h_c
        · simp at h_eq
        · simp at h_a
        · have hmax : (max (k + 1 : ℕ) 0 : ℕ) = k + 1 := Nat.max_zero (k + 1)
          rw [← Nat.cast_max, hmax]
        · exfalso
          exact h_c ⟨by omega, rfl, Or.inr ⟨rfl, by omega⟩⟩
      rw [mem_dBall_iff, hd2]
      have hpos_k : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos_k]
      have hk' : 1 < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk
      push_cast
      nlinarith
    have hk_ball : (n + 1, k + 1) ∈ dBall fanSeqSymDist (0, 0) 1 := hVB hk_mem
    have hdist2 : fanSeqSymDist (n + 1, k + 1) (0, 0) = 2 := by
      rw [fanSeqSymDist_def]
      split_ifs with h_eq h_a h_c
      · simp at h_eq
      · simp at h_a
      · rcases h_c with ⟨_, hfst, _⟩; simp at hfst
      · rfl
    rw [mem_dBall_iff, hdist2] at hk_ball
    norm_num at hk_ball
  exact ⟨hsym, hnotnhds, fun hb ↦ hnotnhds (hb.mem_of_mem zero_lt_one)⟩

end UnitIntervalRevExample

/-! ### Section 3: Left sequential continuity, (W3), (JMS), Theorem 3.6, and $d$-CS spaces -/

section JMSAndDCS

variable {X : Type*}

/-- Left sequential $d$-continuity:
$\lim^d x_n = x \implies \lim^d f(x_n) = f(x)$. -/
def IsLeftSeqContinuous (d : X → X → ℝ) (f : X → X) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConvergesTo d u x → DConvergesTo d (fun n ↦ f (u n)) (f x)

/-- Definitional unfolding of `IsLeftSeqContinuous`. -/
theorem isLeftSeqContinuous_def (d : X → X → ℝ) (f : X → X) :
    IsLeftSeqContinuous d f =
      (∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConvergesTo d u x → DConvergesTo d (fun n ↦ f (u n)) (f x)) := rfl

/-- Characterization of `IsLeftSeqContinuous`. -/
@[simp, grind =]
theorem isLeftSeqContinuous_iff {d : X → X → ℝ} {f : X → X} :
    IsLeftSeqContinuous d f ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x : X⦄, DConvergesTo d u x → DConvergesTo d (fun n ↦ f (u n)) (f x) :=
  Iff.rfl

/-- The identity map is left sequentially $d$-continuous. -/
theorem IsLeftSeqContinuous.id (d : X → X → ℝ) : IsLeftSeqContinuous d id :=
  fun _ _ h ↦ h

/-- Composition preserves left sequential $d$-continuity. -/
theorem IsLeftSeqContinuous.comp {d : X → X → ℝ} {f g : X → X}
    (hf : IsLeftSeqContinuous d f) (hg : IsLeftSeqContinuous d g) :
    IsLeftSeqContinuous d (f ∘ g) :=
  fun _ _ hu ↦ hf (hg hu)

/-- Iteration preserves left sequential $d$-continuity. -/
theorem IsLeftSeqContinuous.iterate {d : X → X → ℝ} {f : X → X}
    (hf : IsLeftSeqContinuous d f) : ∀ n : ℕ, IsLeftSeqContinuous d (f^[n])
  | 0 => IsLeftSeqContinuous.id d
  | n + 1 => by
    have h := (hf.iterate n).comp hf
    simpa [Function.iterate_succ] using h

/-- Property `(W3)`: uniqueness of left $d$-limits. -/
def SatisfiesW3 (d : X → X → ℝ) : Prop :=
  ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, DConvergesTo d u x → DConvergesTo d u y → x = y

/-- Definitional unfolding of `SatisfiesW3`. -/
theorem satisfiesW3_def (d : X → X → ℝ) :
    SatisfiesW3 d =
      (∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, DConvergesTo d u x → DConvergesTo d u y → x = y) := rfl

/-- Characterization of `SatisfiesW3`. -/
@[simp, grind =]
theorem satisfiesW3_iff {d : X → X → ℝ} :
    SatisfiesW3 d ↔
      ∀ ⦃u : ℕ → X⦄ ⦃x y : X⦄, DConvergesTo d u x → DConvergesTo d u y → x = y := Iff.rfl

/-- Property `(JMS)`: $\lim d(x_n, z_n) = 0$ and $\lim d(y_n, z_n) = 0$ imply
$\overline{\lim}\, d(x_n, y_n) \ne +\infty$. -/
def SatisfiesJMS (d : X → X → ℝ) : Prop :=
  ∀ ⦃x y z : ℕ → X⦄,
    Tendsto (fun n ↦ d (x n) (z n)) atTop (nhds 0) →
    Tendsto (fun n ↦ d (y n) (z n)) atTop (nhds 0) →
    Filter.limsup (fun n ↦ ENNReal.ofReal (d (x n) (y n))) atTop ≠ ⊤

/-- Definitional unfolding of `SatisfiesJMS`. -/
theorem satisfiesJMS_def (d : X → X → ℝ) :
    SatisfiesJMS d =
      (∀ ⦃x y z : ℕ → X⦄,
        Tendsto (fun n ↦ d (x n) (z n)) atTop (nhds 0) →
        Tendsto (fun n ↦ d (y n) (z n)) atTop (nhds 0) →
        Filter.limsup (fun n ↦ ENNReal.ofReal (d (x n) (y n))) atTop ≠ ⊤) := rfl

/-- Characterization of `SatisfiesJMS`. -/
@[simp, grind =]
theorem satisfiesJMS_iff {d : X → X → ℝ} :
    SatisfiesJMS d ↔
      ∀ ⦃x y z : ℕ → X⦄,
        Tendsto (fun n ↦ d (x n) (z n)) atTop (nhds 0) →
        Tendsto (fun n ↦ d (y n) (z n)) atTop (nhds 0) →
        Filter.limsup (fun n ↦ ENNReal.ofReal (d (x n) (y n))) atTop ≠ ⊤ := Iff.rfl

/-- Extended diameter of a subset $S \subseteq X$ with respect to $d$. -/
noncomputable def dSetDiam (d : X → X → ℝ) (S : Set X) : ℝ≥0∞ :=
  ⨆ u ∈ S, ⨆ v ∈ S, ENNReal.ofReal (d u v)

/-- Definitional unfolding of `dSetDiam`. -/
theorem dSetDiam_def (d : X → X → ℝ) (S : Set X) :
    dSetDiam d S = ⨆ u ∈ S, ⨆ v ∈ S, ENNReal.ofReal (d u v) := rfl

/-- Pointwise formula for `dSetDiam`. -/
@[simp, grind =]
theorem dSetDiam_apply (d : X → X → ℝ) (S : Set X) :
    dSetDiam d S = ⨆ u ∈ S, ⨆ v ∈ S, ENNReal.ofReal (d u v) := rfl

/-- Upper-bound characterization for `dSetDiam`. -/
theorem dSetDiam_le_iff {d : X → X → ℝ} {S : Set X} {c : ℝ≥0∞} :
    dSetDiam d S ≤ c ↔ ∀ u ∈ S, ∀ v ∈ S, ENNReal.ofReal (d u v) ≤ c := by
  simp [dSetDiam]

private theorem limsup_ofReal_ne_top_iff_isBoundedUnder (f : ℕ → ℝ) :
    Filter.limsup (fun n ↦ ENNReal.ofReal (f n)) atTop ≠ ⊤ ↔
      ∃ M : ℝ, ∀ᶠ n in atTop, f n ≤ M := by
  constructor
  · intro h
    have hlt : Filter.limsup (fun n ↦ ENNReal.ofReal (f n)) atTop < ⊤ := lt_top_iff_ne_top.mpr h
    rcases ENNReal.lt_iff_exists_real_btwn.mp hlt with ⟨M, hMnn, hMlt, -⟩
    refine ⟨M, ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hMlt] with n hn
    by_cases hfn : 0 ≤ f n
    · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hfn).mp hn).le
    · linarith
  · rintro ⟨M, hM⟩
    have hle : Filter.limsup (fun n ↦ ENNReal.ofReal (f n)) atTop ≤ ENNReal.ofReal (max M 0) := by
      refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hM] with n hn
      exact ENNReal.ofReal_le_ofReal (hn.trans (le_max_left M 0))
    exact (hle.trans_lt ENNReal.ofReal_lt_top).ne

private theorem jms_of_exists_lt {d : X → X → ℝ}
    (h : ∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η) :
    SatisfiesJMS d := by
  rcases h with ⟨δ, hδ, η, -, hbound⟩
  intro x y z hxz hyz
  rw [limsup_ofReal_ne_top_iff_isBoundedUnder]
  refine ⟨η, ?_⟩
  have h1 : ∀ᶠ n in atTop, d (x n) (z n) < δ / 2 := hxz.eventually (gt_mem_nhds (half_pos hδ))
  have h2 : ∀ᶠ n in atTop, d (y n) (z n) < δ / 2 := hyz.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [h1, h2] with n hnx hny
  exact (hbound (x n) (y n) (z n) (by linarith)).le

private theorem exists_lt_of_iSup_dSetDiam_lt_top {d : X → X → ℝ} (hd : IsNonnegDist d)
    (h : ∃ r > 0, (⨆ x : X, dSetDiam d (dBall d x r)) < ⊤) :
    ∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η := by
  rcases h with ⟨r, hr, hlt⟩
  let R := ⨆ x : X, dSetDiam d (dBall d x r)
  refine ⟨r / 2, half_pos hr, R.toReal + 1,
    add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one, fun x y z hsum ↦ ?_⟩
  have hx : x ∈ dBall d z r := by rw [mem_dBall_iff]; linarith [hd y z]
  have hy : y ∈ dBall d z r := by rw [mem_dBall_iff]; linarith [hd x z]
  have hle : ENNReal.ofReal (d x y) ≤ R :=
    (le_biSup (fun u ↦ ⨆ v ∈ dBall d z r, ENNReal.ofReal (d u v)) hx).trans'
      (le_biSup (fun v ↦ ENNReal.ofReal (d x v)) hy) |>.trans
      (le_iSup (fun w ↦ dSetDiam d (dBall d w r)) z)
  linarith [ENNReal.ofReal_le_iff_le_toReal hlt.ne |>.mp hle]

private theorem iSup_dSetDiam_lt_top_of_jms {d : X → X → ℝ} (hd : IsNonnegDist d)
    (hjms : SatisfiesJMS d) :
    ∃ r > 0, (⨆ x : X, dSetDiam d (dBall d x r)) < ⊤ := by
  by_contra h
  push Not at h
  have hgt : ∀ n : ℕ, ∃ z x y : X,
      d x z < 1 / ((n : ℝ) + 1) ∧ d y z < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < d x y := by
    intro n
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have htop := top_le_iff.mp (h (1 / ((n : ℝ) + 1)) hr)
    have hlt : (n : ℝ≥0∞) < ⨆ z : X, dSetDiam d (dBall d z (1 / ((n : ℝ) + 1))) := by
      rw [htop]
      exact ENNReal.natCast_lt_top n
    rcases lt_iSup_iff.mp hlt with ⟨z, hz⟩
    rcases lt_iSup_iff.mp hz with ⟨x, hx⟩
    rcases lt_iSup_iff.mp hx with ⟨hxball, hx'⟩
    rcases lt_iSup_iff.mp hx' with ⟨y, hy⟩
    rcases lt_iSup_iff.mp hy with ⟨hyball, hxy⟩
    refine ⟨z, x, y, hxball, hyball, ?_⟩
    by_contra hle
    have h1 : ENNReal.ofReal (d x y) ≤ ENNReal.ofReal (n : ℝ) :=
      ENNReal.ofReal_le_ofReal (not_lt.mp hle)
    rw [ENNReal.ofReal_natCast] at h1
    exact (lt_of_lt_of_le hxy h1).false
  choose z x y hxz hyz hxy using hgt
  have hten : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hxconv : Tendsto (fun n ↦ d (x n) (z n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
      (fun n ↦ hd (x n) (z n)) (fun n ↦ (hxz n).le)
  have hyconv : Tendsto (fun n ↦ d (y n) (z n)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hten
      (fun n ↦ hd (y n) (z n)) (fun n ↦ (hyz n).le)
  have hlimsup := hjms hxconv hyconv
  rw [limsup_ofReal_ne_top_iff_isBoundedUnder] at hlimsup
  rcases hlimsup with ⟨M, hM⟩
  rcases eventually_atTop.mp hM with ⟨N, hN⟩
  rcases exists_nat_gt M with ⟨K, hK⟩
  have h1 := hN (max N K) (le_max_left N K)
  have h2 := hxy (max N K)
  have h3 : (K : ℝ) ≤ ((max N K : ℕ) : ℝ) := by exact_mod_cast le_max_right N K
  linarith

/-- Equivalence of `(JMS)`, uniform small-pair boundedness, and existence of a radius whose
left balls have uniformly bounded diameter. -/
theorem satisfiesJMS_tfae {d : X → X → ℝ} (hd : IsNonnegDist d) :
    List.TFAE
      [SatisfiesJMS d,
       (∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η),
       (∃ r > 0, (⨆ x : X, dSetDiam d (dBall d x r)) < ⊤)] := by
  tfae_have 1 → 3 := iSup_dSetDiam_lt_top_of_jms hd
  tfae_have 3 → 2 := exists_lt_of_iSup_dSetDiam_lt_top hd
  tfae_have 2 → 1 := jms_of_exists_lt
  tfae_finish

/-- Equivalence between `(JMS)` and uniform small-pair boundedness. -/
theorem satisfiesJMS_iff_exists_lt {d : X → X → ℝ} (hd : IsNonnegDist d) :
    SatisfiesJMS d ↔ ∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η :=
  (satisfiesJMS_tfae hd).out 1 2 rfl rfl

/-- Equivalence between `(JMS)` and uniformly bounded left-ball diameter at some radius. -/
theorem satisfiesJMS_iff_exists_iSup_dSetDiam_lt_top {d : X → X → ℝ} (hd : IsNonnegDist d) :
    SatisfiesJMS d ↔ ∃ r > 0, (⨆ x : X, dSetDiam d (dBall d x r)) < ⊤ :=
  (satisfiesJMS_tfae hd).out 1 3 rfl rfl

/-- Equivalence between uniform small-pair boundedness and bounded left-ball diameter. -/
theorem exists_lt_iff_exists_iSup_dSetDiam_lt_top {d : X → X → ℝ} (hd : IsNonnegDist d) :
    (∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η) ↔
      ∃ r > 0, (⨆ x : X, dSetDiam d (dBall d x r)) < ⊤ :=
  (satisfiesJMS_tfae hd).out 2 3 rfl rfl

/-- Uniform small-pair boundedness is equivalent to bounding `max (d x y) (d y x)`. -/
theorem exists_lt_iff_exists_max_lt (d : X → X → ℝ) :
    (∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → d x y < η) ↔
      ∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → max (d x y) (d y x) < η := by
  constructor
  · rintro ⟨δ, hδ, η, hη, h⟩
    refine ⟨δ, hδ, η, hη, fun x y z hsum ↦ max_lt (h x y z hsum) (h y x z (by linarith))⟩
  · rintro ⟨δ, hδ, η, hη, h⟩
    exact ⟨δ, hδ, η, hη, fun x y z hsum ↦ lt_of_le_of_lt (le_max_left _ _) (h x y z hsum)⟩

/-- Property `(JMS)` characterized via symmetric `max (d x y) (d y x)` bounds. -/
theorem satisfiesJMS_iff_exists_max_lt {d : X → X → ℝ} (hd : IsNonnegDist d) :
    SatisfiesJMS d ↔
      ∃ δ > 0, ∃ η > 0, ∀ x y z : X, d x z + d y z < δ → max (d x y) (d y x) < η :=
  (satisfiesJMS_iff_exists_lt hd).trans (exists_lt_iff_exists_max_lt d)

/-- A $d$-CS space is a nonnegative distance space in which every left Cauchy sequence has a
left $d$-limit. -/
def IsDCSSpace (d : X → X → ℝ) : Prop :=
  IsNonnegDist d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x

/-- Definitional unfolding of `IsDCSSpace`. -/
theorem isDCSSpace_def (d : X → X → ℝ) :
    IsDCSSpace d =
      (IsNonnegDist d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x) := rfl

/-- Characterization of `IsDCSSpace`. -/
@[simp, grind =]
theorem isDCSSpace_iff {d : X → X → ℝ} :
    IsDCSSpace d ↔
      IsNonnegDist d ∧ ∀ u : ℕ → X, IsLeftCauchy d u → ∃ x : X, DConvergesTo d u x := Iff.rfl

/-- Nonnegativity extracted from `IsDCSSpace`. -/
theorem IsDCSSpace.nonneg {d : X → X → ℝ} (hd : IsDCSSpace d) : IsNonnegDist d := hd.1

/-- Extracting a left $d$-limit for a left Cauchy sequence in a $d$-CS space. -/
theorem IsDCSSpace.exists_dConvergesTo {d : X → X → ℝ} (hd : IsDCSSpace d)
    {u : ℕ → X} (hu : IsLeftCauchy d u) : ∃ x : X, DConvergesTo d u x := hd.2 u hu

/-- Every left Cauchy sequence in a $d$-CS space converges in $\tau_d$. -/
theorem IsDCSSpace.exists_tendsto_dcTopology {d : X → X → ℝ} (hd : IsDCSSpace d)
    {u : ℕ → X} (hu : IsLeftCauchy d u) :
    ∃ x : X, Tendsto u atTop (@nhds X (dcTopology d) x) :=
  let ⟨x, hx⟩ := hd.exists_dConvergesTo hu
  ⟨x, tendsto_dcTopology_of_dConvergesTo hd.nonneg hx⟩

end JMSAndDCS


end Papers.arxiv_2309_10429

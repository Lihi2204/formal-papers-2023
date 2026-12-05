module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikkel Abrahamsen, Sarita de Berg, Lucas
   Meijer, André Nusser, Leonidas Theocharous, "Clustering with Few Disks to Minimize the Sum of
   Radii", arXiv:2312.08803, https://arxiv.org/abs/2312.08803. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for $k$-MinSumRadius Clustering

This module defines the Euclidean point-set clustering objects from Section 2 (Preliminaries) of
Abrahamsen, de Berg, Meijer, Nusser, and Theocharous, *"Clustering with Few Disks to Minimize the
Sum of Radii"* (`arXiv:2312.08803`, `main.tex` L176–207) on the
canonical Mathlib carrier `EuclideanSpace ℝ (Fin d)`.

## Main definitions

* `Point`: Euclidean space `ℝ^d` modeled as `EuclideanSpace ℝ (Fin d)`.
* `IsMinEnclosingBall`, `mebCenter`, `mebRadius`, `meb`: minimal enclosing ball predicate, unique
  center, radius, and closed-ball carrier of $\mathrm{MEB}(Q)$ for a finite point set
  $Q \subset \mathbb{R}^d$, with $\mathrm{MEB}(\emptyset) = \emptyset$ and $r(\emptyset) = 0$.
* `med`, `medRadius`: planar specializations ($d = 2$) for minimum enclosing disks.
* `DefinesMEB`: predicate stating that a subset $Q \subseteq P$ defines $\mathrm{MEB}(P)$.
* `antipodal`, `diameterSegment`: diametrically opposing point $p^*$ and diameter $d(p)$ of a ball.
* `IsClustering`, `clusteringCost`, `IsOptimalClustering`, `optimalCost`: the $k$-MinSumRadius
  clustering problem (Definition at `main.tex:180–182`).
* `Hyperplane`, `Hyperplane.Separates`, `Hyperplane.OrthogonalToDiameter`: $(d - 1)$-dimensional
  hyperplanes, hyperplane separation (`main.tex:205`), and orthogonality to a diameter.

## Main results

* `existsUnique_minEnclosingBall`, `isMinEnclosingBall_meb`, `meb_eq_iff`, `mebRadius_mono`:
  existence, uniqueness, and basic properties of finite minimum enclosing balls.
* `isMinEnclosingBall_finset_iff`, `meb_filter_sphere_eq`, `exists_definingSet_card_le`:
  contact-point convex-hull characterization, boundary reduction, and Carathéodory existence of a
  defining subset of size at most $d + 1$.
* `exists_optimalClustering`: existence of an optimal $k$-MinSumRadius clustering for every
  positive integer $k$.
* `Hyperplane.orthogonalToDiameter_iff`, `exists_hyperplane_separates_of_forall_lt`:
  characterizations of diameter-orthogonal and separating hyperplanes.
-/

public section

namespace Papers.arxiv_2312_08803

open scoped RealInnerProductSpace

/-- A point in `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Point (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-! ### Minimum Enclosing Balls (`MEB` / `MED`) -/

section MEB

variable {d : ℕ}

/-- A closed ball `Metric.closedBall c R` is a minimal enclosing ball of `K ⊆ ℝ^d` if `0 ≤ R`,
`K ⊆ Metric.closedBall c R`, and every enclosing closed ball of `K` has radius at least `R`. -/
def IsMinEnclosingBall (K : Set (Point d)) (c : Point d) (R : ℝ) : Prop :=
  0 ≤ R ∧ K ⊆ Metric.closedBall c R ∧
    ∀ c' : Point d, ∀ R' : ℝ, K ⊆ Metric.closedBall c' R' → R ≤ R'

/-- Maximum distance from a point `x` to a nonempty finite set `Q ⊂ ℝ^d`. -/
private noncomputable def maxDist (Q : Finset (Point d)) (hQ : Q.Nonempty) (x : Point d) : ℝ :=
  Q.sup' hQ fun q ↦ dist q x

private theorem continuous_maxDist (Q : Finset (Point d)) (hQ : Q.Nonempty) :
    Continuous (maxDist Q hQ) := by
  classical
  induction hQ using Finset.Nonempty.cons_induction with
  | singleton a =>
    have hfun : maxDist {a} (Finset.singleton_nonempty a) = fun x ↦ dist a x := by
      ext x
      simp [maxDist]
    rw [hfun]
    exact continuous_const.dist continuous_id
  | cons a s ha hs ih =>
    have hfun : maxDist (Finset.cons a s ha) (Finset.cons_nonempty ha) =
        fun x ↦ max (dist a x) (maxDist s hs x) := by
      ext x
      simp [maxDist, Finset.sup'_insert hs]
    rw [hfun]
    exact (continuous_const.dist continuous_id).max ih

private theorem dist_le_maxDist {Q : Finset (Point d)} (hQ : Q.Nonempty) {q : Point d}
    (hq : q ∈ Q) (x : Point d) : dist q x ≤ maxDist Q hQ x :=
  Finset.le_sup' (f := fun q ↦ dist q x) hq

private theorem maxDist_le_iff {Q : Finset (Point d)} (hQ : Q.Nonempty) {x : Point d} {R : ℝ} :
    maxDist Q hQ x ≤ R ↔ ∀ q ∈ Q, dist q x ≤ R :=
  Finset.sup'_le_iff hQ _

private theorem maxDist_nonneg {Q : Finset (Point d)} (hQ : Q.Nonempty) (x : Point d) :
    0 ≤ maxDist Q hQ x := by
  rcases hQ with ⟨q, hq⟩
  exact dist_nonneg.trans (dist_le_maxDist ⟨q, hq⟩ hq x)

/-- Every nonempty finite subset `Q ⊂ ℝ^d` admits a unique minimal enclosing closed ball. -/
theorem existsUnique_minEnclosingBall {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    ∃! p : Point d × ℝ, IsMinEnclosingBall (Q : Set (Point d)) p.1 p.2 := by
  rcases hQ with ⟨q₀, hq₀⟩
  have hQ' : Q.Nonempty := ⟨q₀, hq₀⟩
  set R₀ : ℝ := maxDist Q hQ' q₀
  have hR₀ : 0 ≤ R₀ := maxDist_nonneg hQ' q₀
  set S : Set (Point d) := Metric.closedBall q₀ (2 * R₀)
  have hS_comp : IsCompact S := isCompact_closedBall q₀ (2 * R₀)
  have hS_ne : S.Nonempty := ⟨q₀, by simp [S, hR₀]⟩
  rcases hS_comp.exists_isMinOn hS_ne (continuous_maxDist Q hQ').continuousOn with
    ⟨c, hcS, hcMin⟩
  have hglobal : ∀ x : Point d, maxDist Q hQ' c ≤ maxDist Q hQ' x := by
    intro x
    by_cases hx : x ∈ S
    · exact hcMin hx
    · rw [Metric.mem_closedBall, not_le] at hx
      have hcq₀ : maxDist Q hQ' c ≤ R₀ := hcMin (by simp [S, hR₀])
      have hq₀x : dist q₀ x ≤ maxDist Q hQ' x := dist_le_maxDist hQ' hq₀ x
      rw [dist_comm] at hx
      linarith
  have hB : IsMinEnclosingBall (Q : Set (Point d)) c (maxDist Q hQ' c) := by
    refine ⟨maxDist_nonneg hQ' c, ?_, ?_⟩
    · intro q hq
      rw [Metric.mem_closedBall]
      exact dist_le_maxDist hQ' hq c
    · intro c' R' hsub
      refine (hglobal c').trans ((maxDist_le_iff hQ').mpr fun q hq ↦ ?_)
      exact Metric.mem_closedBall.mp (hsub hq)
  refine ⟨(c, maxDist Q hQ' c), hB, ?_⟩
  rintro ⟨c₁, R₁⟩ hB₁
  have hReq : R₁ = maxDist Q hQ' c :=
    le_antisymm (hB₁.2.2 c (maxDist Q hQ' c) hB.2.1) (hB.2.2 c₁ R₁ hB₁.2.1)
  have hceq : c₁ = c := by
    by_contra hne
    have hpos : 0 < ‖c₁ - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let m : Point d := (1 / 2 : ℝ) • (c₁ + c)
    have hpar : ∀ q ∈ Q, 4 * ‖q - m‖ ^ 2 + ‖c - c₁‖ ^ 2 ≤ 4 * R₁ ^ 2 := by
      intro q hq
      have h1 : ‖q - c₁‖ ≤ R₁ := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hB₁.2.1 hq
      have h2 : ‖q - c‖ ≤ R₁ := by
        rw [hReq]
        simpa [Metric.mem_closedBall, dist_eq_norm] using hB.2.1 hq
      have hsq1 : ‖q - c₁‖ ^ 2 ≤ R₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (q - c₁)]) h1
      have hsq2 : ‖q - c‖ ^ 2 ≤ R₁ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (q - c)]) h2
      have hadd : (q - c₁) + (q - c) = (2 : ℝ) • (q - m) := by
        simp only [m, smul_add, smul_sub, smul_smul]
        norm_num
        module
      have hsub : (q - c₁) - (q - c) = c - c₁ := by abel
      have hid := parallelogram_law_with_norm ℝ (q - c₁) (q - c)
      rw [hadd, hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hid
      have hsq : (2 * ‖q - m‖) ^ 2 = 4 * ‖q - m‖ ^ 2 := by ring
      nlinarith
    have hsq_pos : 0 < ‖c - c₁‖ ^ 2 := by
      rw [norm_sub_rev]
      exact sq_pos_of_pos hpos
    have hrad_nonneg : 0 ≤ R₁ ^ 2 - ‖c - c₁‖ ^ 2 / 4 := by
      have := hpar q₀ hq₀
      nlinarith [sq_nonneg ‖q₀ - m‖]
    let R' : ℝ := Real.sqrt (R₁ ^ 2 - ‖c - c₁‖ ^ 2 / 4)
    have hsub' : (Q : Set (Point d)) ⊆ Metric.closedBall m R' := by
      intro q hq
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hq' := hpar q hq
      have hle : ‖q - m‖ ^ 2 ≤ R₁ ^ 2 - ‖c - c₁‖ ^ 2 / 4 := by linarith
      calc ‖q - m‖ = Real.sqrt (‖q - m‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ R' := Real.sqrt_le_sqrt hle
    have hR₁_le : R₁ ≤ R' := hB₁.2.2 m R' hsub'
    have hR'_lt : R' < R₁ := by
      have hlt_sq : R₁ ^ 2 - ‖c - c₁‖ ^ 2 / 4 < R₁ ^ 2 := by linarith
      calc R' < Real.sqrt (R₁ ^ 2) := Real.sqrt_lt_sqrt hrad_nonneg hlt_sq
        _ = R₁ := Real.sqrt_sq hB₁.1
    linarith
  exact Prod.ext hceq hReq

/-- The center of the minimum enclosing ball of a nonempty finite point set `Q ⊂ ℝ^d`. -/
noncomputable def mebCenter (Q : Finset (Point d)) (hQ : Q.Nonempty) : Point d :=
  (existsUnique_minEnclosingBall hQ).choose.1

/-- The radius `r(Q)` of the minimum enclosing ball of a finite point set `Q ⊂ ℝ^d`, with
`r(∅) = 0`. -/
noncomputable def mebRadius (Q : Finset (Point d)) : ℝ :=
  if hQ : Q.Nonempty then (existsUnique_minEnclosingBall hQ).choose.2 else 0

/-- The minimum enclosing ball `MEB(Q)` of a finite point set `Q ⊂ ℝ^d`, defined as the unique
minimum enclosing closed ball when `Q` is nonempty and `∅` when `Q = ∅`. -/
noncomputable def meb (Q : Finset (Point d)) : Set (Point d) :=
  if hQ : Q.Nonempty then
    Metric.closedBall (mebCenter Q hQ) (mebRadius Q)
  else ∅

/-- Planar specialization (`d = 2`): minimum enclosing disk `MED(Q)`. -/
noncomputable abbrev med (Q : Finset (Point 2)) : Set (Point 2) := meb Q

/-- Planar specialization (`d = 2`): radius of the minimum enclosing disk `MED(Q)`. -/
noncomputable abbrev medRadius (Q : Finset (Point 2)) : ℝ := mebRadius Q

/-- The minimum enclosing radius of the empty point set is `0`. -/
@[simp]
theorem mebRadius_empty : mebRadius (∅ : Finset (Point d)) = 0 := by
  simp [mebRadius]

/-- The minimum enclosing ball of the empty point set is `∅`. -/
@[simp]
theorem meb_empty : meb (∅ : Finset (Point d)) = ∅ := by
  simp [meb]

/-- For a nonempty finite set `Q`, `meb Q` is the closed ball centered at `mebCenter Q hQ` with
radius `mebRadius Q`. -/
theorem meb_of_nonempty {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    meb Q = Metric.closedBall (mebCenter Q hQ) (mebRadius Q) := by
  simp [meb, hQ]

/-- For a nonempty finite set `Q`, `(mebCenter Q hQ, mebRadius Q)` is a minimal enclosing ball. -/
theorem isMinEnclosingBall_meb {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    IsMinEnclosingBall (Q : Set (Point d)) (mebCenter Q hQ) (mebRadius Q) := by
  simpa [mebCenter, mebRadius, hQ] using (existsUnique_minEnclosingBall hQ).choose_spec.1

/-- The minimum enclosing radius of any finite point set is nonnegative. -/
theorem mebRadius_nonneg (Q : Finset (Point d)) : 0 ≤ mebRadius Q := by
  by_cases hQ : Q.Nonempty
  · exact (isMinEnclosingBall_meb hQ).1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, mebRadius_empty]

/-- Every finite point set is contained in its minimum enclosing ball. -/
theorem subset_meb (Q : Finset (Point d)) : (Q : Set (Point d)) ⊆ meb Q := by
  by_cases hQ : Q.Nonempty
  · rw [meb_of_nonempty hQ]
    exact (isMinEnclosingBall_meb hQ).2.1
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, Finset.coe_empty, meb_empty]

/-- Every point `p ∈ Q` satisfies `dist p (mebCenter Q hQ) ≤ mebRadius Q`. -/
theorem dist_le_mebRadius {Q : Finset (Point d)} (hQ : Q.Nonempty) {p : Point d} (hp : p ∈ Q) :
    dist p (mebCenter Q hQ) ≤ mebRadius Q := by
  have hmem : p ∈ Metric.closedBall (mebCenter Q hQ) (mebRadius Q) := by
    rw [← meb_of_nonempty hQ]
    exact subset_meb Q hp
  exact Metric.mem_closedBall.mp hmem

/-- Any closed ball enclosing `Q` has radius at least `mebRadius Q`. -/
theorem mebRadius_le_of_subset_closedBall {Q : Finset (Point d)} {c : Point d} {R : ℝ}
    (hR : 0 ≤ R) (hsub : (Q : Set (Point d)) ⊆ Metric.closedBall c R) :
    mebRadius Q ≤ R := by
  by_cases hQ : Q.Nonempty
  · exact (isMinEnclosingBall_meb hQ).2.2 c R hsub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hQ, mebRadius_empty]
    exact hR

/-- Uniqueness of center for any minimal enclosing ball of `Q`. -/
theorem eq_mebCenter_of_isMinEnclosingBall {Q : Finset (Point d)} (hQ : Q.Nonempty)
    {c : Point d} {R : ℝ} (hB : IsMinEnclosingBall (Q : Set (Point d)) c R) :
    c = mebCenter Q hQ := by
  have heq := (existsUnique_minEnclosingBall hQ).choose_spec.2 (c, R) hB
  exact congrArg Prod.fst heq

/-- Uniqueness of radius for any minimal enclosing ball of `Q`. -/
theorem eq_mebRadius_of_isMinEnclosingBall {Q : Finset (Point d)} (hQ : Q.Nonempty)
    {c : Point d} {R : ℝ} (hB : IsMinEnclosingBall (Q : Set (Point d)) c R) :
    R = mebRadius Q := by
  have heq := (existsUnique_minEnclosingBall hQ).choose_spec.2 (c, R) hB
  simpa [mebRadius, hQ] using congrArg Prod.snd heq

/-- Monotonicity of `mebRadius` under set inclusion. -/
@[gcongr]
theorem mebRadius_mono {Q₁ Q₂ : Finset (Point d)} (h : Q₁ ⊆ Q₂) :
    mebRadius Q₁ ≤ mebRadius Q₂ := by
  by_cases h₂ : Q₂.Nonempty
  · exact mebRadius_le_of_subset_closedBall (mebRadius_nonneg Q₂)
      ((Finset.coe_subset.mpr h).trans (by rw [← meb_of_nonempty h₂]; exact subset_meb Q₂))
  · have h₂' : Q₂ = ∅ := Finset.not_nonempty_iff_eq_empty.mp h₂
    have h₁' : Q₁ = ∅ := Finset.subset_empty.mp (h₂' ▸ h)
    rw [h₁', h₂']

/-- The minimum enclosing radius of a singleton `{p}` is `0`. -/
@[simp]
theorem mebRadius_singleton (p : Point d) : mebRadius ({p} : Finset (Point d)) = 0 := by
  refine le_antisymm ?_ (mebRadius_nonneg _)
  exact mebRadius_le_of_subset_closedBall (c := p) le_rfl (by simp)

/-- The minimum enclosing center of a singleton `{p}` is `p`. -/
theorem mebCenter_singleton (p : Point d) :
    mebCenter ({p} : Finset (Point d)) (Finset.singleton_nonempty p) = p := by
  have h := dist_le_mebRadius (Finset.singleton_nonempty p) (Finset.mem_singleton_self p)
  rw [mebRadius_singleton] at h
  exact (dist_eq_zero.mp (le_antisymm h dist_nonneg)).symm

/-- The distance between any two points of `Q` is at most twice `mebRadius Q`. -/
theorem dist_le_two_mul_mebRadius {Q : Finset (Point d)} {p q : Point d}
    (hp : p ∈ Q) (hq : q ∈ Q) :
    dist p q ≤ 2 * mebRadius Q := by
  have hQ : Q.Nonempty := ⟨p, hp⟩
  calc dist p q
      ≤ dist p (mebCenter Q hQ) + dist (mebCenter Q hQ) q := dist_triangle _ _ _
    _ = dist p (mebCenter Q hQ) + dist q (mebCenter Q hQ) := by rw [dist_comm (mebCenter Q hQ) q]
    _ ≤ mebRadius Q + mebRadius Q :=
        add_le_add (dist_le_mebRadius hQ hp) (dist_le_mebRadius hQ hq)
    _ = 2 * mebRadius Q := by ring

/-- Two closed balls in `ℝ^d` (`d ≥ 1`) with nonnegative radii are equal as sets iff their centers
and radii agree. -/
theorem closedBall_eq_closedBall_iff [NeZero d] {c₁ c₂ : Point d} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    Metric.closedBall c₁ r₁ = Metric.closedBall c₂ r₂ ↔ c₁ = c₂ ∧ r₁ = r₂ := by
  constructor
  · intro heq
    have hu : ∃ u : Point d, ‖u‖ = 1 := by
      let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
      exact ⟨EuclideanSpace.basisFun (Fin d) ℝ i₀,
        (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀⟩
    rcases hu with ⟨u, hu⟩
    have hr_le : ∀ {a b : Point d} {ra rb : ℝ}, 0 ≤ ra →
        Metric.closedBall a ra ⊆ Metric.closedBall b rb → ra ≤ rb := by
      intro a b ra rb hra hsub
      have hp : a + ra • u ∈ Metric.closedBall b rb := hsub (by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg hra, hu, mul_one])
      have hm : a - ra • u ∈ Metric.closedBall b rb := hsub (by
        rw [Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg hra, hu, mul_one])
      have htri : dist (a + ra • u) (a - ra • u) ≤ 2 * rb := by
        calc dist (a + ra • u) (a - ra • u)
            ≤ dist (a + ra • u) b + dist b (a - ra • u) := dist_triangle _ _ _
          _ = dist (a + ra • u) b + dist (a - ra • u) b := by rw [dist_comm b]
          _ ≤ rb + rb := add_le_add (Metric.mem_closedBall.mp hp) (Metric.mem_closedBall.mp hm)
          _ = 2 * rb := by ring
      have hdist : dist (a + ra • u) (a - ra • u) = 2 * ra := by
        rw [dist_eq_norm]
        have hsub' : (a + ra • u) - (a - ra • u) = (2 * ra) • u := by
          rw [mul_smul, two_smul]; abel
        rw [hsub', norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
    have hreq : r₁ = r₂ := le_antisymm (hr_le hr₁ heq.subset) (hr_le hr₂ heq.symm.subset)
    subst hreq
    refine ⟨?_, rfl⟩
    by_contra hne
    have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let w : Point d := (‖c₁ - c₂‖⁻¹) • (c₁ - c₂)
    have hw : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    have hmem : c₁ + r₁ • w ∈ Metric.closedBall c₂ r₁ := by
      rw [← heq, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr₁, hw, mul_one]
    have hnorm : ‖(c₁ + r₁ • w) - c₂‖ = ‖c₁ - c₂‖ + r₁ := by
      have hrew : (c₁ + r₁ • w) - c₂ = (1 + r₁ * ‖c₁ - c₂‖⁻¹) • (c₁ - c₂) := by
        simp only [w, smul_smul, add_smul, one_smul]
        abel
      rw [hrew, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
        mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one, add_comm]
    have hle := Metric.mem_closedBall.mp hmem
    rw [dist_eq_norm, hnorm] at hle
    linarith
  · rintro ⟨rfl, rfl⟩; rfl

/-- Two nonempty finite point sets in `ℝ^d` (`d ≥ 1`) have the same minimum enclosing ball iff
they have the same center and the same radius. -/
theorem meb_eq_iff [NeZero d] {Q₁ Q₂ : Finset (Point d)} (h₁ : Q₁.Nonempty) (h₂ : Q₂.Nonempty) :
    meb Q₁ = meb Q₂ ↔ mebCenter Q₁ h₁ = mebCenter Q₂ h₂ ∧ mebRadius Q₁ = mebRadius Q₂ := by
  rw [meb_of_nonempty h₁, meb_of_nonempty h₂]
  exact closedBall_eq_closedBall_iff (mebRadius_nonneg Q₁) (mebRadius_nonneg Q₂)

/-- Characterization of minimal enclosing ball via the boundary contact set for a finite set:
`IsMinEnclosingBall Q c R` iff `0 ≤ R`, `Q ⊆ Metric.closedBall c R`, and
`c ∈ convexHull ℝ (Q ∩ Metric.sphere c R)`. -/
theorem isMinEnclosingBall_finset_iff {Q : Finset (Point d)} (hQ : Q.Nonempty)
    {c : Point d} {R : ℝ} :
    IsMinEnclosingBall (Q : Set (Point d)) c R ↔
      0 ≤ R ∧ (Q : Set (Point d)) ⊆ Metric.closedBall c R ∧
        c ∈ convexHull ℝ ((Q : Set (Point d)) ∩ Metric.sphere c R) := by
  classical
  constructor
  · rintro ⟨hR, hsub, hmin⟩
    refine ⟨hR, hsub, ?_⟩
    set K : Set (Point d) := (Q : Set (Point d)) ∩ Metric.sphere c R
    have hK_fin : K.Finite := Q.finite_toSet.subset Set.inter_subset_left
    have hK_ne : K.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hlt : ∀ q ∈ Q, dist q c < R := by
        intro q hq
        have hle : dist q c ≤ R := Metric.mem_closedBall.mp (hsub hq)
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hmem : q ∈ K := ⟨hq, Metric.mem_sphere.mpr heq⟩
        rw [hempty] at hmem
        exact hmem
      have hsup_lt : maxDist Q hQ c < R := by
        rw [maxDist, Finset.sup'_lt_iff]
        exact hlt
      have hle_sup : R ≤ maxDist Q hQ c := hmin c (maxDist Q hQ c) fun q hq ↦ by
        rw [Metric.mem_closedBall]
        exact dist_le_maxDist hQ hq c
      linarith
    by_contra hnotmem
    have hconv : Convex ℝ (convexHull ℝ K) := convex_convexHull ℝ K
    have hcl : IsClosed (convexHull ℝ K) := (hK_fin.isCompact_convexHull (𝕜 := ℝ)).isClosed
    rcases geometric_hahn_banach_point_closed hconv hcl hnotmem with ⟨f, s, hfc, hfs⟩
    let u : Point d := (InnerProductSpace.toDual ℝ (Point d)).symm f
    have hu_pos : ∀ q ∈ K, 0 < ⟪q - c, u⟫ := by
      intro q hq
      have h1 : f c < f q := hfc.trans (hfs q (subset_convexHull ℝ K hq))
      have h2 : ⟪u, q⟫ = f q := InnerProductSpace.toDual_symm_apply
      have h3 : ⟪u, c⟫ = f c := InnerProductSpace.toDual_symm_apply
      rw [inner_sub_left, real_inner_comm u q, real_inner_comm u c]
      linarith
    rcases hK_ne with ⟨q₀, hq₀K⟩
    have hu_ne : u ≠ 0 := by
      intro h0
      have := hu_pos q₀ hq₀K
      rw [h0, inner_zero_right] at this
      exact lt_irrefl 0 this
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    let thresh : Point d → ℝ := fun q ↦
      if dist q c = R then ⟪q - c, u⟫ / ‖u‖ ^ 2 else (R - dist q c) / (2 * ‖u‖)
    have hthresh_pos : ∀ q ∈ Q, 0 < thresh q := by
      intro q hq
      simp only [thresh]
      split_ifs with heq
      · exact div_pos (hu_pos q ⟨hq, Metric.mem_sphere.mpr heq⟩) (sq_pos_of_pos hu_norm_pos)
      · have hlt : dist q c < R := lt_of_le_of_ne (Metric.mem_closedBall.mp (hsub hq)) heq
        exact div_pos (by linarith) (by positivity)
    set t : ℝ := Q.inf' hQ thresh
    have ht_pos : 0 < t := (Finset.lt_inf'_iff hQ).mpr hthresh_pos
    have hstrict : ∀ q ∈ Q, dist q (c + t • u) < R := by
      intro q hq
      have ht_le : t ≤ thresh q := Finset.inf'_le thresh hq
      by_cases heq : dist q c = R
      · have hqK : q ∈ K := ⟨hq, Metric.mem_sphere.mpr heq⟩
        have hpos_in : 0 < ⟪q - c, u⟫ := hu_pos q hqK
        simp only [thresh, heq, ↓reduceIte] at ht_le
        have hmul : t * ‖u‖ ^ 2 ≤ ⟪q - c, u⟫ :=
          (le_div_iff₀ (sq_pos_of_pos hu_norm_pos)).mp ht_le
        have hsq : ‖q - (c + t • u)‖ ^ 2 < R ^ 2 := by
          have hrew : q - (c + t • u) = (q - c) - t • u := by abel
          rw [hrew, norm_sub_sq_real, ← dist_eq_norm, heq, real_inner_smul_right,
            norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow]
          nlinarith
        have hR_pos : 0 < R := by
          by_contra hR0
          have hR0' : R = 0 := le_antisymm (not_lt.mp hR0) hR
          rw [hR0'] at hsq
          nlinarith [sq_nonneg ‖q - (c + t • u)‖]
        rw [dist_eq_norm]
        nlinarith [norm_nonneg (q - (c + t • u))]
      · simp only [thresh, heq, ↓reduceIte] at ht_le
        have hlt : dist q c < R := lt_of_le_of_ne (Metric.mem_closedBall.mp (hsub hq)) heq
        have hmul : t * (2 * ‖u‖) ≤ R - dist q c :=
          (le_div_iff₀ (by positivity)).mp ht_le
        calc dist q (c + t • u)
            ≤ dist q c + dist c (c + t • u) := dist_triangle _ _ _
          _ = dist q c + t * ‖u‖ := by
              rw [dist_eq_norm c (c + t • u), sub_add_cancel_left, norm_neg, norm_smul,
                Real.norm_of_nonneg ht_pos.le]
          _ < R := by nlinarith
    have hsup_lt : maxDist Q hQ (c + t • u) < R := by
      rw [maxDist, Finset.sup'_lt_iff]
      exact hstrict
    have hR_le : R ≤ maxDist Q hQ (c + t • u) := hmin (c + t • u) (maxDist Q hQ (c + t • u))
      fun q hq ↦ by
        rw [Metric.mem_closedBall]
        exact dist_le_maxDist hQ hq (c + t • u)
    linarith
  · rintro ⟨hR, hsub, hc_hull⟩
    refine ⟨hR, hsub, fun c' R' hsub' ↦ ?_⟩
    rcases hQ with ⟨q₀, hq₀⟩
    have hR'_nonneg : 0 ≤ R' := dist_nonneg.trans (Metric.mem_closedBall.mp (hsub' hq₀))
    let S : Set (Point d) :=
      {x : Point d | R ^ 2 + ‖c' - c‖ ^ 2 - R' ^ 2 ≤ 2 * ⟪x - c, c' - c⟫}
    have hS_conv : Convex ℝ S := by
      intro x hx y hy a b ha hb hab
      simp only [S, Set.mem_ofPred_eq] at hx hy ⊢
      have hlin : (a • x + b • y) - c = a • (x - c) + b • (y - c) := by
        rw [smul_sub, smul_sub]
        have hc_eq : c = a • c + b • c := by rw [← add_smul, hab, one_smul]
        nth_rw 1 [hc_eq]
        abel
      rw [hlin, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hsum : (a + b) * (R ^ 2 + ‖c' - c‖ ^ 2 - R' ^ 2) =
          R ^ 2 + ‖c' - c‖ ^ 2 - R' ^ 2 := by rw [hab, one_mul]
      nlinarith
    have hK_sub : (Q : Set (Point d)) ∩ Metric.sphere c R ⊆ S := by
      rintro q ⟨hqQ, hqS⟩
      simp only [S, Set.mem_ofPred_eq]
      have h1 : ‖q - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hqS
      have h2 : ‖q - c'‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_eq_norm] using hsub' hqQ
      have hsq : ‖q - c'‖ ^ 2 ≤ R' ^ 2 := sq_le_sq' (by linarith [norm_nonneg (q - c')]) h2
      have hexp : ‖q - c'‖ ^ 2 = R ^ 2 - 2 * ⟪q - c, c' - c⟫ + ‖c' - c‖ ^ 2 := by
        have hrew : q - c' = (q - c) - (c' - c) := by abel
        rw [hrew, norm_sub_sq_real, h1]
      linarith
    have hc_in_S : c ∈ S := convexHull_min hK_sub hS_conv hc_hull
    simp only [S, Set.mem_ofPred_eq, sub_self, inner_zero_left, mul_zero] at hc_in_S
    have hsq_le : R ^ 2 ≤ R' ^ 2 := by nlinarith [sq_nonneg ‖c' - c‖]
    nlinarith

/-- The center of `MEB(Q)` lies in the convex hull of the boundary contact set
`Q ∩ Metric.sphere (mebCenter Q hQ) (mebRadius Q)`. -/
theorem mebCenter_mem_convexHull_contact {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    mebCenter Q hQ ∈
      convexHull ℝ ((Q : Set (Point d)) ∩ Metric.sphere (mebCenter Q hQ) (mebRadius Q)) :=
  ((isMinEnclosingBall_finset_iff hQ).mp (isMinEnclosingBall_meb hQ)).2.2

/-- The center of `MEB(Q)` lies in the convex hull of `Q`. -/
theorem mebCenter_mem_convexHull {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    mebCenter Q hQ ∈ convexHull ℝ (Q : Set (Point d)) :=
  convexHull_mono Set.inter_subset_left (mebCenter_mem_convexHull_contact hQ)

/-- If `Q ⊆ P` has `meb Q = meb P` and `P` is nonempty, then `Q` is nonempty. -/
theorem nonempty_of_meb_eq {Q P : Finset (Point d)} (hP : P.Nonempty) (heq : meb Q = meb P) :
    Q.Nonempty := by
  by_contra hQ
  rw [Finset.not_nonempty_iff_eq_empty.mp hQ, meb_empty] at heq
  rcases hP with ⟨p, hp⟩
  have hmem : p ∈ meb P := subset_meb P hp
  rw [← heq] at hmem
  exact hmem

/-- Restricting a nonempty finite set `Q` to its boundary points on `∂MEB(Q)` preserves `MEB`. -/
theorem meb_filter_sphere_eq {Q : Finset (Point d)} (hQ : Q.Nonempty) :
    let c := mebCenter Q hQ
    let R := mebRadius Q
    let Q' := by classical exact Q.filter fun q ↦ dist q c = R
    Q'.Nonempty ∧ meb Q' = meb Q := by
  classical
  intro c R Q'
  have hcontact :
      (Q' : Set (Point d)) = (Q : Set (Point d)) ∩ Metric.sphere c R := by
    ext x
    simp [Q', dist_eq_norm]
  have hc_mem : c ∈ convexHull ℝ (Q' : Set (Point d)) := by
    rw [hcontact]
    exact mebCenter_mem_convexHull_contact hQ
  have hQ'_ne : Q'.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty] at hc_mem
    exact hc_mem
  have hsub : (Q' : Set (Point d)) ⊆ Metric.closedBall c R := by
    intro x hx
    rw [hcontact] at hx
    exact Metric.sphere_subset_closedBall hx.2
  have hQ'_ball : IsMinEnclosingBall (Q' : Set (Point d)) c R := by
    rw [isMinEnclosingBall_finset_iff hQ'_ne]
    refine ⟨mebRadius_nonneg Q, hsub, ?_⟩
    have hself : (Q' : Set (Point d)) ∩ Metric.sphere c R = (Q' : Set (Point d)) := by
      ext x
      simp only [Set.mem_inter_iff, and_iff_left_iff_imp]
      intro hx
      rw [hcontact] at hx
      exact hx.2
    rw [hself]
    exact hc_mem
  refine ⟨hQ'_ne, ?_⟩
  rw [meb_of_nonempty hQ'_ne, meb_of_nonempty hQ,
    ← eq_mebCenter_of_isMinEnclosingBall hQ'_ne hQ'_ball,
    ← eq_mebRadius_of_isMinEnclosingBall hQ'_ne hQ'_ball]

/-- Carathéodory defining-set theorem: every nonempty finite point set `P ⊂ ℝ^d` admits a
nonempty subset `Q ⊆ P` with `Q.card ≤ d + 1`, lying on `∂MEB(P)`, such that `meb Q = meb P`. -/
theorem exists_definingSet_card_le {P : Finset (Point d)} (hP : P.Nonempty) :
    ∃ Q : Finset (Point d), Q ⊆ P ∧ Q.Nonempty ∧ Q.card ≤ d + 1 ∧
      (∀ q ∈ Q, dist q (mebCenter P hP) = mebRadius P) ∧
      meb Q = meb P := by
  have hc := mebCenter_mem_convexHull_contact hP
  rw [convexHull_eq_union] at hc
  simp only [Set.mem_iUnion] at hc
  rcases hc with ⟨Q, hQ_sub, hQ_ind, hc_mem⟩
  have hQ_ne : Q.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.coe_empty, convexHull_empty] at hc_mem
    exact hc_mem
  have hQ_card : Q.card ≤ d + 1 := by
    have h1 := hQ_ind.card_le_finrank_succ
    rw [Fintype.card_coe] at h1
    have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : Q → Point d))) ≤
        Module.finrank ℝ (Point d) := Submodule.finrank_le _
    rw [finrank_euclideanSpace_fin] at h2
    omega
  have hQ_subP : Q ⊆ P := fun q hq ↦ (hQ_sub hq).1
  have hQ_sphere : ∀ q ∈ Q, dist q (mebCenter P hP) = mebRadius P := fun q hq ↦
    Metric.mem_sphere.mp (hQ_sub hq).2
  have hB : IsMinEnclosingBall (Q : Set (Point d)) (mebCenter P hP) (mebRadius P) := by
    rw [isMinEnclosingBall_finset_iff hQ_ne]
    refine ⟨mebRadius_nonneg P, ?_, ?_⟩
    · intro q hq
      rw [Metric.mem_closedBall, hQ_sphere q hq]
    · have hinter : (Q : Set (Point d)) ∩ Metric.sphere (mebCenter P hP) (mebRadius P) =
          (Q : Set (Point d)) := by
        ext q
        simp only [Set.mem_inter_iff, and_iff_left_iff_imp, Finset.mem_coe, Metric.mem_sphere]
        exact hQ_sphere q
      rw [hinter]
      exact hc_mem
  refine ⟨Q, hQ_subP, hQ_ne, hQ_card, hQ_sphere, ?_⟩
  rw [meb_of_nonempty hQ_ne, meb_of_nonempty hP,
    ← eq_mebCenter_of_isMinEnclosingBall hQ_ne hB,
    ← eq_mebRadius_of_isMinEnclosingBall hQ_ne hB]

/-- A subset `Q` defines `MEB(P)` if `Q ⊆ P` and `MEB(Q) = MEB(P)` (`main.tex:184`). -/
def DefinesMEB (Q P : Finset (Point d)) : Prop :=
  Q ⊆ P ∧ meb Q = meb P

/-- Characterization of `DefinesMEB`. -/
theorem definesMEB_iff {Q P : Finset (Point d)} :
    DefinesMEB Q P ↔ Q ⊆ P ∧ meb Q = meb P :=
  Iff.rfl

/-- A defining set of `MEB(P)` is a subset of `P`. -/
theorem DefinesMEB.subset {Q P : Finset (Point d)} (h : DefinesMEB Q P) : Q ⊆ P := h.1

/-- A defining set of `MEB(P)` has the same minimum enclosing ball as `P`. -/
theorem DefinesMEB.meb_eq {Q P : Finset (Point d)} (h : DefinesMEB Q P) : meb Q = meb P := h.2

/-- The diametrically opposing point `p*` of `p` with respect to center `c` (`main.tex:185`). -/
def antipodal (c p : Point d) : Point d := (2 : ℝ) • c - p

/-- The diameter `d(p)` of the ball centered at `c` through `p`, i.e. the segment from `p` to
`p*` (`main.tex:186`). -/
def diameterSegment (c p : Point d) : Set (Point d) := segment ℝ p (antipodal c p)

/-- The vector from `c` to `antipodal c p` is `-(p - c)`. -/
theorem antipodal_sub_center (c p : Point d) : antipodal c p - c = -(p - c) := by
  simp only [antipodal, two_smul]
  abel

/-- `antipodal c p` has the same distance to `c` as `p`. -/
theorem dist_antipodal_center (c p : Point d) : dist (antipodal c p) c = dist p c := by
  rw [dist_eq_norm, dist_eq_norm, antipodal_sub_center, norm_neg]

/-- `antipodal` is an involution. -/
@[simp]
theorem antipodal_antipodal (c p : Point d) : antipodal c (antipodal c p) = p := by
  simp only [antipodal, two_smul]
  abel

end MEB

/-! ### $k$-MinSumRadius Clustering (`main.tex:180–182`) -/

section Clustering

variable {d : ℕ}

/-- A `k`-clustering of a finite point set `P ⊂ ℝ^d` is a partition of `P` into `k` pairwise
disjoint clusters `C 0, ..., C (k - 1)` (empty clusters are allowed). -/
def IsClustering (P : Finset (Point d)) {k : ℕ} (C : Fin k → Finset (Point d)) : Prop :=
  Finset.univ.biUnion C = P ∧ Pairwise fun i j ↦ Disjoint (C i) (C j)

/-- Characterization of `IsClustering`. -/
theorem isClustering_iff {P : Finset (Point d)} {k : ℕ} {C : Fin k → Finset (Point d)} :
    IsClustering P C ↔ Finset.univ.biUnion C = P ∧ Pairwise fun i j ↦ Disjoint (C i) (C j) :=
  Iff.rfl

/-- The union of all clusters in a clustering equals `P`. -/
theorem IsClustering.biUnion_eq {P : Finset (Point d)} {k : ℕ} {C : Fin k → Finset (Point d)}
    (hC : IsClustering P C) : Finset.univ.biUnion C = P := hC.1

/-- Distinct clusters in a clustering are pairwise disjoint. -/
theorem IsClustering.pairwise_disjoint {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsClustering P C) :
    Pairwise fun i j ↦ Disjoint (C i) (C j) := hC.2

/-- The `k`-MinSumRadius objective value `∑ i, r(C i)`. -/
noncomputable def clusteringCost {k : ℕ} (C : Fin k → Finset (Point d)) : ℝ :=
  ∑ i : Fin k, mebRadius (C i)

/-- Sum expansion of `clusteringCost`. -/
theorem clusteringCost_eq_sum {k : ℕ} (C : Fin k → Finset (Point d)) :
    clusteringCost C = ∑ i : Fin k, mebRadius (C i) := by rfl

/-- A `k`-clustering `C` of `P` is optimal if it minimizes `clusteringCost` over all
`k`-clusterings of `P` (`main.tex:180–182`). -/
def IsOptimalClustering (P : Finset (Point d)) {k : ℕ} (C : Fin k → Finset (Point d)) : Prop :=
  IsClustering P C ∧ ∀ C' : Fin k → Finset (Point d), IsClustering P C' →
    clusteringCost C ≤ clusteringCost C'

/-- Characterization of `IsOptimalClustering`. -/
theorem isOptimalClustering_iff {P : Finset (Point d)} {k : ℕ} {C : Fin k → Finset (Point d)} :
    IsOptimalClustering P C ↔
      IsClustering P C ∧ ∀ C' : Fin k → Finset (Point d), IsClustering P C' →
        clusteringCost C ≤ clusteringCost C' :=
  Iff.rfl

/-- An optimal clustering is a valid clustering. -/
theorem IsOptimalClustering.isClustering {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsOptimalClustering P C) : IsClustering P C := hC.1

/-- An optimal clustering has cost at most any other valid clustering. -/
theorem IsOptimalClustering.le_of_isClustering {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsOptimalClustering P C)
    {C' : Fin k → Finset (Point d)} (hC' : IsClustering P C') :
    clusteringCost C ≤ clusteringCost C' := hC.2 C' hC'

/-- The optimal `k`-MinSumRadius cost of `P`. -/
noncomputable def optimalCost (P : Finset (Point d)) (k : ℕ) : ℝ :=
  sInf (clusteringCost '' {C : Fin k → Finset (Point d) | IsClustering P C})

/-- Every cluster in a clustering of `P` is a subset of `P`. -/
theorem IsClustering.subset {P : Finset (Point d)} {k : ℕ} {C : Fin k → Finset (Point d)}
    (hC : IsClustering P C) (i : Fin k) : C i ⊆ P := by
  rw [← hC.1]
  exact Finset.subset_biUnion_of_mem C (Finset.mem_univ i)

/-- Every point of `P` belongs to a unique cluster of a clustering `C`. -/
theorem IsClustering.exists_mem {P : Finset (Point d)} {k : ℕ} {C : Fin k → Finset (Point d)}
    (hC : IsClustering P C) {p : Point d} (hp : p ∈ P) : ∃ i : Fin k, p ∈ C i := by
  rw [← hC.1, Finset.mem_biUnion] at hp
  rcases hp with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

/-- The cost of any clustering is nonnegative. -/
theorem clusteringCost_nonneg {k : ℕ} (C : Fin k → Finset (Point d)) : 0 ≤ clusteringCost C :=
  Finset.sum_nonneg fun i _ ↦ mebRadius_nonneg (C i)

/-- The trivial single-cluster `k`-clustering `(P, ∅, ..., ∅)` for `0 < k`. -/
def singleCluster (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) : Fin k → Finset (Point d) :=
  fun i ↦ if i = ⟨0, hk⟩ then P else ∅

/-- The first cluster of `singleCluster P hk` is `P`. -/
@[simp]
theorem singleCluster_zero (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) :
    singleCluster P hk ⟨0, hk⟩ = P := by
  simp [singleCluster]

/-- Every cluster after index `0` in `singleCluster P hk` is `∅`. -/
theorem singleCluster_of_ne (P : Finset (Point d)) {k : ℕ} (hk : 0 < k)
    {i : Fin k} (hi : i ≠ ⟨0, hk⟩) :
    singleCluster P hk i = ∅ := by
  simp [singleCluster, hi]

/-- `singleCluster P hk` is a valid `k`-clustering of `P`. -/
theorem isClustering_singleCluster (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) :
    IsClustering P (singleCluster P hk) := by
  refine ⟨?_, ?_⟩
  · ext p
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, singleCluster]
    constructor
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · exact hi
      · exact absurd hi (Finset.notMem_empty p)
    · intro hp
      exact ⟨⟨0, hk⟩, by simp [hp]⟩
  · intro i j hij
    simp only [singleCluster]
    by_cases hi : i = ⟨0, hk⟩
    · have hj : j ≠ ⟨0, hk⟩ := fun h ↦ hij (hi.trans h.symm)
      simp [hi, hj]
    · simp [hi]

/-- The cost of `singleCluster P hk` is `mebRadius P`. -/
theorem clusteringCost_singleCluster (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) :
    clusteringCost (singleCluster P hk) = mebRadius P := by
  simp only [clusteringCost, singleCluster, apply_ite mebRadius, mebRadius_empty,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Every optimal `k`-clustering has cost at most `mebRadius P` (for `0 < k`). -/
theorem IsOptimalClustering.cost_le_mebRadius {P : Finset (Point d)} {k : ℕ} (hk : 0 < k)
    {C : Fin k → Finset (Point d)} (hC : IsOptimalClustering P C) :
    clusteringCost C ≤ mebRadius P := by
  rw [← clusteringCost_singleCluster P hk]
  exact hC.2 _ (isClustering_singleCluster P hk)

/-- The set of all `k`-clusterings of a finite set `P` is finite. -/
theorem finite_isClustering (P : Finset (Point d)) (k : ℕ) :
    {C : Fin k → Finset (Point d) | IsClustering P C}.Finite := by
  have hpi : (Set.univ.pi fun _ : Fin k ↦ (P.powerset : Set (Finset (Point d)))).Finite :=
    Set.Finite.pi fun _ ↦ P.powerset.finite_toSet
  refine hpi.subset ?_
  intro C hC i _
  exact Finset.mem_powerset.mpr (hC.subset i)

/-- Existence of an optimal `k`-MinSumRadius clustering for every finite point set `P ⊂ ℝ^d` and
every `k > 0`. -/
theorem exists_optimalClustering (P : Finset (Point d)) {k : ℕ} (hk : 0 < k) :
    ∃ C : Fin k → Finset (Point d), IsOptimalClustering P C := by
  have hfin_set : {C : Fin k → Finset (Point d) | IsClustering P C}.Finite :=
    finite_isClustering P k
  have hne : hfin_set.toFinset.Nonempty := by
    refine ⟨singleCluster P hk, hfin_set.mem_toFinset.mpr (isClustering_singleCluster P hk)⟩
  rcases hfin_set.toFinset.exists_min_image clusteringCost hne with ⟨C, hC_mem, hmin⟩
  refine ⟨C, hfin_set.mem_toFinset.mp hC_mem, fun C' hC' ↦
    hmin C' (hfin_set.mem_toFinset.mpr hC')⟩

/-- Any optimal `k`-clustering attains `optimalCost P k`. -/
theorem IsOptimalClustering.cost_eq_optimalCost {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsOptimalClustering P C) :
    clusteringCost C = optimalCost P k := by
  refine le_antisymm ?_ ?_
  · exact le_csInf ⟨clusteringCost C, C, hC.1, rfl⟩ (by rintro _ ⟨C', hC', rfl⟩; exact hC.2 C' hC')
  · exact csInf_le ⟨0, by rintro _ ⟨C', _, rfl⟩; exact clusteringCost_nonneg C'⟩ ⟨C, hC.1, rfl⟩

/-- Every valid `k`-clustering has cost at least `optimalCost P k`. -/
theorem optimalCost_le_clusteringCost {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsClustering P C) :
    optimalCost P k ≤ clusteringCost C :=
  csInf_le ⟨0, by rintro _ ⟨C', _, rfl⟩; exact clusteringCost_nonneg C'⟩ ⟨C, hC, rfl⟩

/-- A valid `k`-clustering with cost `≤ optimalCost P k` is optimal. -/
theorem isOptimalClustering_of_cost_le {P : Finset (Point d)} {k : ℕ}
    {C : Fin k → Finset (Point d)} (hC : IsClustering P C)
    (hle : clusteringCost C ≤ optimalCost P k) :
    IsOptimalClustering P C :=
  ⟨hC, fun _ hC' ↦ hle.trans (optimalCost_le_clusteringCost hC')⟩

/-- Convenient constructor for a 2-clustering from a pair of disjoint sets covering `P`. -/
def pairClustering (A B : Finset (Point d)) : Fin 2 → Finset (Point d) := ![A, B]

/-- First cluster of `pairClustering A B`. -/
@[simp]
theorem pairClustering_zero (A B : Finset (Point d)) : pairClustering A B 0 = A := by rfl

/-- Second cluster of `pairClustering A B`. -/
@[simp]
theorem pairClustering_one (A B : Finset (Point d)) : pairClustering A B 1 = B := by rfl

/-- Cost of a `pairClustering A B` is `mebRadius A + mebRadius B`. -/
theorem clusteringCost_pairClustering (A B : Finset (Point d)) :
    clusteringCost (pairClustering A B) = mebRadius A + mebRadius B := by
  simp [clusteringCost, pairClustering, Fin.sum_univ_two]

/-- `pairClustering A B` is a 2-clustering of `P` iff `A ∪ B = P` and `Disjoint A B`. -/
theorem isClustering_pairClustering_iff {P A B : Finset (Point d)} :
    IsClustering P (pairClustering A B) ↔ A ∪ B = P ∧ Disjoint A B := by
  constructor
  · rintro ⟨hun, hdisj⟩
    refine ⟨?_, ?_⟩
    · rw [← hun]
      ext x
      simp [pairClustering, Fin.exists_fin_two]
    · exact hdisj (by decide : (0 : Fin 2) ≠ 1)
  · rintro ⟨hun, hdisj⟩
    refine ⟨?_, ?_⟩
    · rw [← hun]
      ext x
      simp [pairClustering, Fin.exists_fin_two]
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij

/-- Convenient constructor for a 3-clustering from three pairwise disjoint sets covering `P`. -/
def tripleClustering (A B C : Finset (Point d)) : Fin 3 → Finset (Point d) := ![A, B, C]

/-- First cluster of `tripleClustering A B C`. -/
@[simp]
theorem tripleClustering_zero (A B C : Finset (Point d)) : tripleClustering A B C 0 = A := by rfl

/-- Second cluster of `tripleClustering A B C`. -/
@[simp]
theorem tripleClustering_one (A B C : Finset (Point d)) : tripleClustering A B C 1 = B := by rfl

/-- Third cluster of `tripleClustering A B C`. -/
@[simp]
theorem tripleClustering_two (A B C : Finset (Point d)) : tripleClustering A B C 2 = C := by rfl

/-- Cost of a `tripleClustering A B C` is `mebRadius A + mebRadius B + mebRadius C`. -/
theorem clusteringCost_tripleClustering (A B C : Finset (Point d)) :
    clusteringCost (tripleClustering A B C) = mebRadius A + mebRadius B + mebRadius C := by
  simp [clusteringCost, tripleClustering, Fin.sum_univ_three]

/-- `tripleClustering A B C` is a 3-clustering of `P` iff `A ∪ B ∪ C = P` and `A, B, C` are
pairwise disjoint. -/
theorem isClustering_tripleClustering_iff {P A B C : Finset (Point d)} :
    IsClustering P (tripleClustering A B C) ↔
      A ∪ B ∪ C = P ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
  have hunion : Finset.univ.biUnion (tripleClustering A B C) = A ∪ B ∪ C := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union, tripleClustering]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
      · exact Or.inr hi
    · rintro ((hx | hx) | hx)
      · exact ⟨0, hx⟩
      · exact ⟨1, hx⟩
      · exact ⟨2, hx⟩
  constructor
  · rintro ⟨hun, hdisj⟩
    refine ⟨hunion.symm.trans hun, hdisj (by decide : (0 : Fin 3) ≠ 1),
      hdisj (by decide : (0 : Fin 3) ≠ 2), hdisj (by decide : (1 : Fin 3) ≠ 2)⟩
  · rintro ⟨hun, hAB, hAC, hBC⟩
    refine ⟨hunion.trans hun, ?_⟩
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hAB
    · exact hAC
    · exact hAB.symm
    · exact absurd rfl hij
    · exact hBC
    · exact hAC.symm
    · exact hBC.symm
    · exact absurd rfl hij

end Clustering

/-! ### Hyperplanes, Separation, and Diameter Orthogonality (`main.tex:205`) -/

section Hyperplanes

variable {d : ℕ}

/-- A `(d - 1)`-dimensional affine hyperplane `{x : ℝ^d | ⟪x, normal⟫ = offset}` with nonzero
normal vector `normal ≠ 0`. -/
@[ext]
structure Hyperplane (d : ℕ) where
  /-- Nonzero normal vector defining the orientation of the hyperplane. -/
  normal : Point d
  /-- Witness that the normal vector is nonzero. -/
  normal_ne_zero : normal ≠ 0
  /-- Affine offset defining `{x | ⟪x, normal⟫ = offset}`. -/
  offset : ℝ

namespace Hyperplane

/-- The point set `{x : ℝ^d | ⟪x, H.normal⟫ = H.offset}` of a hyperplane `H`. -/
def carrier (H : Hyperplane d) : Set (Point d) :=
  {x | ⟪x, H.normal⟫ = H.offset}

/-- Membership characterization for `H.carrier`. -/
@[simp]
theorem mem_carrier_iff {H : Hyperplane d} {x : Point d} :
    x ∈ H.carrier ↔ ⟪x, H.normal⟫ = H.offset := Iff.rfl

/-- The closed negative half-space `{x : ℝ^d | ⟪x, H.normal⟫ ≤ H.offset}`. -/
def closedHalfSpaceLe (H : Hyperplane d) : Set (Point d) :=
  {x | ⟪x, H.normal⟫ ≤ H.offset}

/-- Membership characterization for `H.closedHalfSpaceLe`. -/
@[simp]
theorem mem_closedHalfSpaceLe_iff {H : Hyperplane d} {x : Point d} :
    x ∈ H.closedHalfSpaceLe ↔ ⟪x, H.normal⟫ ≤ H.offset := Iff.rfl

/-- The closed positive half-space `{x : ℝ^d | H.offset ≤ ⟪x, H.normal⟫}`. -/
def closedHalfSpaceGe (H : Hyperplane d) : Set (Point d) :=
  {x | H.offset ≤ ⟪x, H.normal⟫}

/-- Membership characterization for `H.closedHalfSpaceGe`. -/
@[simp]
theorem mem_closedHalfSpaceGe_iff {H : Hyperplane d} {x : Point d} :
    x ∈ H.closedHalfSpaceGe ↔ H.offset ≤ ⟪x, H.normal⟫ := Iff.rfl

/-- A hyperplane `H` separates two sets `A, B ⊂ ℝ^d` if `A` and `B` lie in opposite closed
half-spaces defined by `H` and at least one of `A, B` is disjoint from `H` (`main.tex:205`). -/
def Separates (H : Hyperplane d) (A B : Set (Point d)) : Prop :=
  ((A ⊆ H.closedHalfSpaceLe ∧ B ⊆ H.closedHalfSpaceGe) ∨
    (A ⊆ H.closedHalfSpaceGe ∧ B ⊆ H.closedHalfSpaceLe)) ∧
  (Disjoint H.carrier A ∨ Disjoint H.carrier B)

/-- Separation is symmetric in `A` and `B`. -/
theorem separates_symm {H : Hyperplane d} {A B : Set (Point d)} (h : H.Separates A B) :
    H.Separates B A := by
  rcases h with ⟨hside, hdisj⟩
  refine ⟨?_, hdisj.symm⟩
  rcases hside with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact Or.inr ⟨hB, hA⟩
  · exact Or.inl ⟨hB, hA⟩

/-- Sufficient condition for separation: `A` strictly below `H.offset` and `B` at or above it. -/
theorem separates_of_lt_of_le {H : Hyperplane d} {A B : Set (Point d)}
    (hA : ∀ a ∈ A, ⟪a, H.normal⟫ < H.offset) (hB : ∀ b ∈ B, H.offset ≤ ⟪b, H.normal⟫) :
    H.Separates A B := by
  refine ⟨Or.inl ⟨fun a ha ↦ (hA a ha).le, hB⟩, Or.inl ?_⟩
  rw [Set.disjoint_left]
  intro x hxH hxA
  exact (ne_of_lt (hA x hxA)) hxH

/-- Sufficient condition for separation: `A` at or below `H.offset` and `B` strictly above it. -/
theorem separates_of_le_of_lt {H : Hyperplane d} {A B : Set (Point d)}
    (hA : ∀ a ∈ A, ⟪a, H.normal⟫ ≤ H.offset) (hB : ∀ b ∈ B, H.offset < ⟪b, H.normal⟫) :
    H.Separates A B := by
  refine ⟨Or.inl ⟨hA, fun b hb ↦ (hB b hb).le⟩, Or.inr ?_⟩
  rw [Set.disjoint_left]
  intro x hxH hxB
  exact (ne_of_gt (hB x hxB)) hxH

/-- If `H` separates `A` and `B`, then the inner product with `H.normal` strictly separates all
pairs `(a, b) ∈ A × B` in one of the two directions. -/
theorem forall_lt_or_gt_of_separates {H : Hyperplane d} {A B : Set (Point d)}
    (h : H.Separates A B) :
    (∀ a ∈ A, ∀ b ∈ B, ⟪a, H.normal⟫ < ⟪b, H.normal⟫) ∨
      (∀ a ∈ A, ∀ b ∈ B, ⟪b, H.normal⟫ < ⟪a, H.normal⟫) := by
  rcases h with ⟨⟨hA, hB⟩ | ⟨hA, hB⟩, hdisjA | hdisjB⟩
  · left
    intro a ha b hb
    have hlt : ⟪a, H.normal⟫ < H.offset :=
      lt_of_le_of_ne (hA ha) fun heq ↦ Set.disjoint_left.mp hdisjA heq ha
    exact lt_of_lt_of_le hlt (hB hb)
  · left
    intro a ha b hb
    have hgt : H.offset < ⟪b, H.normal⟫ :=
      lt_of_le_of_ne (hB hb) fun heq ↦ Set.disjoint_left.mp hdisjB heq.symm hb
    exact lt_of_le_of_lt (hA ha) hgt
  · right
    intro a ha b hb
    have hgt : H.offset < ⟪a, H.normal⟫ :=
      lt_of_le_of_ne (hA ha) fun heq ↦ Set.disjoint_left.mp hdisjA heq.symm ha
    exact lt_of_le_of_lt (hB hb) hgt
  · right
    intro a ha b hb
    have hlt : ⟪b, H.normal⟫ < H.offset :=
      lt_of_le_of_ne (hB hb) fun heq ↦ Set.disjoint_left.mp hdisjB heq hb
    exact lt_of_lt_of_le hlt (hA ha)

/-- A hyperplane `H` is orthogonal to the diameter `d(q)` of the ball centered at `c` if every
direction vector `x - y` parallel to `H` is orthogonal to `c - q`. -/
def OrthogonalToDiameter (H : Hyperplane d) (c q : Point d) : Prop :=
  ∀ x ∈ H.carrier, ∀ y ∈ H.carrier, ⟪x - y, c - q⟫ = 0

/-- A hyperplane `H` is orthogonal to the diameter through `q` (with ball center `c`) iff `c - q`
is a scalar multiple of `H.normal`. -/
theorem orthogonalToDiameter_iff (H : Hyperplane d) (c q : Point d) :
    H.OrthogonalToDiameter c q ↔ ∃ α : ℝ, c - q = α • H.normal := by
  constructor
  · intro horth
    have hnorm_pos : 0 < ‖H.normal‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr H.normal_ne_zero)
    let α : ℝ := ⟪c - q, H.normal⟫ / ‖H.normal‖ ^ 2
    let w : Point d := (c - q) - α • H.normal
    have hw_orth : ⟪w, H.normal⟫ = 0 := by
      simp only [w, α, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      rw [div_mul_cancel₀ _ hnorm_pos.ne', sub_self]
    let x₀ : Point d := (H.offset / ‖H.normal‖ ^ 2) • H.normal
    have hx₀ : x₀ ∈ H.carrier := by
      simp only [carrier, Set.mem_ofPred_eq, x₀, real_inner_smul_left, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ _ hnorm_pos.ne'
    have hx₁ : x₀ + w ∈ H.carrier := by
      simp only [carrier, Set.mem_ofPred_eq, inner_add_left, hw_orth, add_zero]
      exact hx₀
    have hwcq : ⟪w, c - q⟫ = 0 := by
      simpa [add_sub_cancel_left] using horth (x₀ + w) hx₁ x₀ hx₀
    have hww : ⟪w, w⟫ = 0 := by
      calc ⟪w, w⟫ = ⟪w, c - q⟫ - α * ⟪w, H.normal⟫ := by
            simp only [w, inner_sub_right, real_inner_smul_right]
        _ = 0 := by rw [hwcq, hw_orth, mul_zero, sub_zero]
    have hw0 : w = 0 := inner_self_eq_zero.mp hww
    exact ⟨α, sub_eq_zero.mp hw0⟩
  · rintro ⟨α, hα⟩ x hx y hy
    rw [hα, real_inner_smul_right, inner_sub_left]
    simp only [carrier, Set.mem_ofPred_eq] at hx hy
    rw [hx, hy, sub_self, mul_zero]

/-- Any hyperplane with normal `c - q` is orthogonal to the diameter through `q`. -/
theorem orthogonalToDiameter_of_normal_eq (H : Hyperplane d) {c q : Point d}
    (h : H.normal = c - q) : H.OrthogonalToDiameter c q :=
  (H.orthogonalToDiameter_iff c q).mpr ⟨1, by rw [one_smul, h]⟩

end Hyperplane

/-- Given a nonzero normal vector `v` and finite sets `A, B ⊂ ℝ^d` strictly separated in the `v`
direction (`∀ a ∈ A, ∀ b ∈ B, ⟪a, v⟫ < ⟪b, v⟫`), there exists a hyperplane with normal `v`
separating `A` and `B`. -/
theorem exists_hyperplane_separates_of_forall_lt {v : Point d} (hv : v ≠ 0)
    (A B : Finset (Point d)) (h : ∀ a ∈ A, ∀ b ∈ B, ⟪a, v⟫ < ⟪b, v⟫) :
    ∃ H : Hyperplane d, H.normal = v ∧ H.Separates (A : Set (Point d)) (B : Set (Point d)) := by
  by_cases hA : A.Nonempty
  · let t : ℝ := (A.image fun a ↦ ⟪a, v⟫).max' (hA.image _)
    refine ⟨⟨v, hv, t⟩, rfl, Hyperplane.separates_of_le_of_lt ?_ ?_⟩
    · intro a ha
      exact Finset.le_max' (A.image fun a ↦ ⟪a, v⟫) ⟪a, v⟫ (Finset.mem_image_of_mem _ ha)
    · intro b hb
      have ht_mem : t ∈ A.image fun a ↦ ⟪a, v⟫ := Finset.max'_mem _ _
      rcases Finset.mem_image.mp ht_mem with ⟨a, ha, hat⟩
      change t < ⟪b, v⟫
      rw [← hat]
      exact h a ha b hb
  · have hA_eq : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
    by_cases hB : B.Nonempty
    · let t : ℝ := (B.image fun b ↦ ⟪b, v⟫).min' (hB.image _)
      refine ⟨⟨v, hv, t⟩, rfl, Hyperplane.separates_of_lt_of_le ?_ ?_⟩
      · intro a ha
        rw [hA_eq] at ha
        exact absurd ha (by simp)
      · intro b hb
        exact Finset.min'_le (B.image fun b ↦ ⟪b, v⟫) ⟪b, v⟫ (Finset.mem_image_of_mem _ hb)
    · have hB_eq : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hB
      refine ⟨⟨v, hv, 0⟩, rfl, Hyperplane.separates_of_lt_of_le ?_ ?_⟩ <;>
        simp [hA_eq, hB_eq]

/-- Any point set `P` and empty set `∅` are separated by a hyperplane orthogonal to any diameter
`d(q)` whenever `d ≥ 1`. -/
theorem exists_hyperplane_separates_empty [NeZero d] (P : Finset (Point d)) (c q : Point d) :
    ∃ H : Hyperplane d, H.OrthogonalToDiameter c q ∧
      H.Separates (P : Set (Point d)) (∅ : Set (Point d)) := by
  by_cases hcq : c - q = 0
  · let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
    let v : Point d := EuclideanSpace.basisFun (Fin d) ℝ i₀
    have hv : v ≠ 0 := by
      intro h0
      have h1 : ‖v‖ = 1 := (EuclideanSpace.basisFun (Fin d) ℝ).orthonormal.1 i₀
      rw [h0, norm_zero] at h1
      norm_num at h1
    rcases exists_hyperplane_separates_of_forall_lt hv P ∅ (by simp) with ⟨H, _, hsep⟩
    exact ⟨H, (H.orthogonalToDiameter_iff c q).mpr ⟨0, by rw [zero_smul, hcq]⟩, by simpa using hsep⟩
  · rcases exists_hyperplane_separates_of_forall_lt hcq P ∅ (by simp) with ⟨H, hnorm, hsep⟩
    exact ⟨H, H.orthogonalToDiameter_of_normal_eq hnorm, by simpa using hsep⟩

end Hyperplanes

end Papers.arxiv_2312_08803

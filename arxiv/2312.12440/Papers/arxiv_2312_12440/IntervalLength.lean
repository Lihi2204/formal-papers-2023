module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ross Ure Anderson, "Intervals and Outer
   Measure on $\mathbb{R}$", arXiv:2312.12440 (v1), https://arxiv.org/abs/2312.12440. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Topology.EMetricSpace.Diam

import Mathlib.Order.BooleanAlgebra.Set
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Properties of Intervals on $\mathbb{R}$

Formalization of Section 2 (`Properties of Intervals`) of Ross Ure Anderson,
*Intervals and Outer Measure on $\mathbb{R}$* (`arXiv:2312.12440v1`).

Intervals in $\mathbb{R}$ are represented via Mathlib's canonical `Set.OrdConnected` predicate,
and interval length $l(I) \in [0, \infty]$ is realized via `Metric.ediam I : ℝ≥0∞`.

## Main declarations

* `Papers.«arxiv-2312.12440».intervalLength`: length $l(I) \in [0, \infty]$ of a subset of
  $\mathbb{R}$.
* `Papers.«arxiv-2312.12440».systemOfIntervals`: the system of intervals $\mathcal{I}$ of all
  countable unions of intervals in $\mathbb{R}$.
* `Papers.«arxiv-2312.12440».ordConnected_eq_interval_cases`: classification of `Set.OrdConnected`
  subsets of $\mathbb{R}$ into the ten standard interval forms.
* `Papers.«arxiv-2312.12440».intervalLength_sum_le`: finite disjoint subinterval length bound.
* `Papers.«arxiv-2312.12440».intervalLength_tsum_le`: countable disjoint subinterval length bound.
* `Papers.«arxiv-2312.12440».ordConnected_sdiff_two_intervals`: set difference of two intervals is
  either an interval or a disjoint union of two subintervals.
* `Papers.«arxiv-2312.12440».ordConnected_sdiff_finset_intervals`: set difference of an interval by
  finitely many intervals is a finite disjoint union of subintervals.
* `Papers.«arxiv-2312.12440».countable_union_intervals_eq_disjoint`: countable union of intervals
  rewritten as a pairwise disjoint countable union of intervals without increasing total length.
* `Papers.«arxiv-2312.12440».finite_union_intervals_eq_disjoint`: finite union of intervals
  rewritten as a pairwise disjoint finite union of intervals without increasing total length.
* `Papers.«arxiv-2312.12440».mem_systemOfIntervals_iff_disjoint`: characterization of $\mathcal{I}$
  via pairwise disjoint countable unions of intervals.
* `Papers.«arxiv-2312.12440».intervalLength_sum_eq_of_iUnion_eq`: finite additivity of interval
  length for disjoint interval partitions.
* `Papers.«arxiv-2312.12440».intervalLength_le_sum_of_subset_iUnion`: finite subadditivity of
  interval length for finite interval covers.

## Source correspondence

* Definition 2.1 (`\label{defn:interval-length}`): `intervalLength` and the explicit endpoint
  formulas `intervalLength_empty`, `intervalLength_Icc`, `intervalLength_Ioo`,
  `intervalLength_Ico`, `intervalLength_Ioc`, `intervalLength_Ioi`, `intervalLength_Ici`,
  `intervalLength_Iio`, `intervalLength_Iic`, `intervalLength_univ`,
  `intervalLength_eq_ofReal_sSup_sub_sInf`, `intervalLength_eq_top_iff_not_bdd`.
* Theorem 2.2 (`\label{thm:propints-finite-disj}`): `intervalLength_sum_le`.
* Theorem 2.3 (`\label{thm:propints-infinite-disj}`): `intervalLength_tsum_le`.
* Theorem 2.4 (`\label{thm:propints-subtract-1-int}`): `ordConnected_sdiff_two_intervals`.
* Theorem 2.5 (`\label{thm:propints-subtract-n-ints}`): `ordConnected_sdiff_finset_intervals`.
* Theorem 2.6 (`\label{thm:propints-disj-count-union}`) & Corollary:
  `countable_union_intervals_eq_disjoint`, `finite_union_intervals_eq_disjoint`,
  `mem_systemOfIntervals_iff_disjoint`.
* Theorem 2.7 (`\label{thm:propints-finite-disj-equal}`):
  `intervalLength_sum_eq_of_iUnion_eq`.
* Theorem 2.8 (`\label{thm:propints-finite-disj-superset}`):
  `intervalLength_le_sum_of_subset_iUnion`.
-/

public section

open Set MeasureTheory Function
open scoped ENNReal

namespace Papers.arxiv_2312_12440

/-! ### Interval Length and Classification of Intervals in $\mathbb{R}$ -/

/-- The length $l(I) \in [0, \infty]$ of a subset (in particular, an interval)
$I \subseteq \mathbb{R}$, defined via extended metric diameter. -/
noncomputable def intervalLength (I : Set ℝ) : ℝ≥0∞ :=
  Metric.ediam I

theorem intervalLength_def (I : Set ℝ) : intervalLength I = Metric.ediam I := by
  unfold intervalLength; rfl

@[simp, grind =]
theorem intervalLength_empty : intervalLength ∅ = 0 :=
  Metric.ediam_empty

@[simp, grind =]
theorem intervalLength_singleton (a : ℝ) : intervalLength {a} = 0 :=
  Metric.ediam_singleton

theorem intervalLength_mono {I J : Set ℝ} (hIJ : I ⊆ J) :
    intervalLength I ≤ intervalLength J :=
  Metric.ediam_mono hIJ

@[simp]
theorem intervalLength_Icc (a b : ℝ) :
    intervalLength (Icc a b) = ENNReal.ofReal (b - a) := by
  rw [intervalLength_def, Real.ediam_Icc]

@[simp]
theorem intervalLength_Ioo (a b : ℝ) :
    intervalLength (Ioo a b) = ENNReal.ofReal (b - a) := by
  rw [intervalLength_def, Real.ediam_Ioo]

@[simp]
theorem intervalLength_Ico (a b : ℝ) :
    intervalLength (Ico a b) = ENNReal.ofReal (b - a) := by
  rw [intervalLength_def, Real.ediam_Ico]

@[simp]
theorem intervalLength_Ioc (a b : ℝ) :
    intervalLength (Ioc a b) = ENNReal.ofReal (b - a) := by
  rw [intervalLength_def, Real.ediam_Ioc]

@[simp]
theorem intervalLength_Ioi (a : ℝ) : intervalLength (Ioi a) = ⊤ := by
  rw [intervalLength_def, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (0 : ℝ) c.toReal)
  have hlt : c.toReal < (n : ℝ) := lt_of_le_of_lt (le_max_right 0 _) hn
  calc
    c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
    _ < ENNReal.ofReal (n : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hlt
    _ = edist (a + 1) (a + 1 + (n : ℝ)) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (by linarith)]; ring_nf
    _ ≤ Metric.ediam (Ioi a) :=
      Metric.edist_le_ediam_of_mem (mem_Ioi.mpr (by linarith))
        (mem_Ioi.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))

@[simp]
theorem intervalLength_Ici (a : ℝ) : intervalLength (Ici a) = ⊤ :=
  top_unique (intervalLength_Ioi a ▸ intervalLength_mono Ioi_subset_Ici_self)

@[simp]
theorem intervalLength_Iio (a : ℝ) : intervalLength (Iio a) = ⊤ := by
  rw [intervalLength_def, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (0 : ℝ) c.toReal)
  have hlt : c.toReal < (n : ℝ) := lt_of_le_of_lt (le_max_right 0 _) hn
  calc
    c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc.ne_top).symm
    _ < ENNReal.ofReal (n : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hlt
    _ = edist (a - 1 - (n : ℝ)) (a - 1) := by
      rw [edist_dist, Real.dist_eq, abs_of_nonpos (by linarith)]; ring_nf
    _ ≤ Metric.ediam (Iio a) :=
      Metric.edist_le_ediam_of_mem (mem_Iio.mpr (by linarith)) (mem_Iio.mpr (by linarith))

@[simp]
theorem intervalLength_Iic (a : ℝ) : intervalLength (Iic a) = ⊤ :=
  top_unique (intervalLength_Iio a ▸ intervalLength_mono Iio_subset_Iic_self)

@[simp]
theorem intervalLength_univ : intervalLength univ = ⊤ :=
  top_unique (intervalLength_Ioi 0 ▸ intervalLength_mono (subset_univ _))

/-- Classification of `Set.OrdConnected` subsets of `ℝ` into the ten standard interval forms. -/
theorem ordConnected_eq_interval_cases {I : Set ℝ} (hI : I.OrdConnected) :
    I = ∅ ∨ I = univ ∨
      (∃ b : ℝ, I = Iic b ∨ I = Iio b) ∨
      (∃ a : ℝ, I = Ici a ∨ I = Ioi a) ∨
      (∃ a b : ℝ, a ≤ b ∧
        (I = Icc a b ∨ I = Ico a b ∨ I = Ioc a b ∨ I = Ioo a b)) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · exact Or.inl rfl
  by_cases hlow : BddBelow I <;> by_cases hhigh : BddAbove I
  · right; right; right; right
    refine ⟨sInf I, sSup I, csInf_le_csSup hne hlow hhigh, ?_⟩
    have hsub1 : Ioo (sInf I) (sSup I) ⊆ I := by
      intro x hx
      obtain ⟨u, huI, hu⟩ := exists_lt_of_csInf_lt hne hx.1
      obtain ⟨v, hvI, hv⟩ := exists_lt_of_lt_csSup hne hx.2
      exact hI.out huI hvI ⟨hu.le, hv.le⟩
    have hsub2 : I ⊆ Icc (sInf I) (sSup I) := subset_Icc_csInf_csSup hlow hhigh
    by_cases ha : sInf I ∈ I <;> by_cases hb : sSup I ∈ I
    · left
      refine Subset.antisymm hsub2 fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hlt1
      · exact ha
      rcases eq_or_lt_of_le hx.2 with rfl | hlt2
      · exact hb
      exact hsub1 ⟨hlt1, hlt2⟩
    · right; left
      refine Subset.antisymm (fun x hx ↦ ⟨(hsub2 hx).1, lt_of_le_of_ne (hsub2 hx).2
        (fun h ↦ hb (h ▸ hx))⟩) fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.1 with rfl | hlt1
      · exact ha
      exact hsub1 ⟨hlt1, hx.2⟩
    · right; right; left
      refine Subset.antisymm (fun x hx ↦ ⟨lt_of_le_of_ne (hsub2 hx).1
        (fun h ↦ ha (h.symm ▸ hx)), (hsub2 hx).2⟩) fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx.2 with rfl | hlt2
      · exact hb
      exact hsub1 ⟨hx.1, hlt2⟩
    · right; right; right
      refine Subset.antisymm (fun x hx ↦ ⟨lt_of_le_of_ne (hsub2 hx).1
        (fun h ↦ ha (h.symm ▸ hx)), lt_of_le_of_ne (hsub2 hx).2 (fun h ↦ hb (h ▸ hx))⟩) hsub1
  · right; right; right; left
    refine ⟨sInf I, ?_⟩
    have hsub1 : Ioi (sInf I) ⊆ I := by
      intro x hx
      obtain ⟨u, huI, hu⟩ := exists_lt_of_csInf_lt hne hx
      obtain ⟨v, hvI, hv⟩ := not_bddAbove_iff.mp hhigh x
      exact hI.out huI hvI ⟨hu.le, hv.le⟩
    have hsub2 : I ⊆ Ici (sInf I) := fun x hx ↦ csInf_le hlow hx
    by_cases ha : sInf I ∈ I
    · left
      refine Subset.antisymm hsub2 fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact ha
      exact hsub1 hlt
    · right
      refine Subset.antisymm (fun x hx ↦ lt_of_le_of_ne (hsub2 hx) (fun h ↦ ha (h.symm ▸ hx))) hsub1
  · right; right; left
    refine ⟨sSup I, ?_⟩
    have hsub1 : Iio (sSup I) ⊆ I := by
      intro x hx
      obtain ⟨u, huI, hu⟩ := not_bddBelow_iff.mp hlow x
      obtain ⟨v, hvI, hv⟩ := exists_lt_of_lt_csSup hne hx
      exact hI.out huI hvI ⟨hu.le, hv.le⟩
    have hsub2 : I ⊆ Iic (sSup I) := fun x hx ↦ le_csSup hhigh hx
    by_cases hb : sSup I ∈ I
    · left
      refine Subset.antisymm hsub2 fun x hx ↦ ?_
      rcases eq_or_lt_of_le hx with rfl | hlt
      · exact hb
      exact hsub1 hlt
    · right
      refine Subset.antisymm (fun x hx ↦ lt_of_le_of_ne (hsub2 hx) (fun h ↦ hb (h ▸ hx))) hsub1
  · right; left
    refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨u, huI, hu⟩ := not_bddBelow_iff.mp hlow x
    obtain ⟨v, hvI, hv⟩ := not_bddAbove_iff.mp hhigh x
    exact hI.out huI hvI ⟨hu.le, hv.le⟩

/-- Every `Set.OrdConnected` subset of `ℝ` is Borel measurable. -/
theorem ordConnected_measurableSet {I : Set ℝ} (hI : I.OrdConnected) : MeasurableSet I := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · exact MeasurableSet.empty
  · exact MeasurableSet.univ
  · exact measurableSet_Iic
  · exact measurableSet_Iio
  · exact measurableSet_Ici
  · exact measurableSet_Ioi
  · exact measurableSet_Icc
  · exact measurableSet_Ico
  · exact measurableSet_Ioc
  · exact measurableSet_Ioo

/-- For every interval `I ⊆ ℝ`, `intervalLength I` equals its Lebesgue measure `volume I`. -/
theorem intervalLength_eq_volume {I : Set ℝ} (hI : I.OrdConnected) :
    intervalLength I = volume I := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, hab, rfl | rfl | rfl | rfl⟩ <;>
    simp [*]

/-- For every nonempty bounded interval `I ⊆ ℝ`,
`intervalLength I = ENNReal.ofReal (sSup I - sInf I)`. -/
theorem intervalLength_eq_ofReal_sSup_sub_sInf {I : Set ℝ} (hI : I.OrdConnected)
    (hne : I.Nonempty) (hlow : BddBelow I) (hhigh : BddAbove I) :
    intervalLength I = ENNReal.ofReal (sSup I - sInf I) := by
  have hsub1 : Ioo (sInf I) (sSup I) ⊆ I := by
    intro x hx
    obtain ⟨u, huI, hu⟩ := exists_lt_of_csInf_lt hne hx.1
    obtain ⟨v, hvI, hv⟩ := exists_lt_of_lt_csSup hne hx.2
    exact hI.out huI hvI ⟨hu.le, hv.le⟩
  have hsub2 : I ⊆ Icc (sInf I) (sSup I) := subset_Icc_csInf_csSup hlow hhigh
  have hab : sInf I ≤ sSup I := csInf_le_csSup hne hlow hhigh
  exact le_antisymm
    ((intervalLength_mono hsub2).trans (intervalLength_Icc (sInf I) (sSup I)).le)
    ((intervalLength_Ioo (sInf I) (sSup I)).symm.le.trans (intervalLength_mono hsub1))

/-- An interval `I ⊆ ℝ` has infinite length iff it is unbounded. -/
theorem intervalLength_eq_top_iff_not_bdd {I : Set ℝ} (hI : I.OrdConnected) :
    intervalLength I = ⊤ ↔ ¬ (BddBelow I ∧ BddAbove I) := by
  rcases ordConnected_eq_interval_cases hI with
    rfl | rfl | ⟨b, rfl | rfl⟩ | ⟨a, rfl | rfl⟩ | ⟨a, b, _, rfl | rfl | rfl | rfl⟩
  · simp
  · simp [not_bddBelow_univ]
  · simp [not_bddBelow_Iic]
  · simp [not_bddBelow_Iio]
  · simp [not_bddAbove_Ici]
  · simp [not_bddAbove_Ioi]
  · simp [bddBelow_Icc, bddAbove_Icc]
  · simp [bddBelow_Ico, bddAbove_Ico]
  · simp [bddBelow_Ioc, bddAbove_Ioc]
  · simp [bddBelow_Ioo, bddAbove_Ioo]

/-- An interval `I ⊆ ℝ` has finite length iff it is bounded below and above. -/
theorem intervalLength_lt_top_iff_bdd {I : Set ℝ} (hI : I.OrdConnected) :
    intervalLength I < ⊤ ↔ BddBelow I ∧ BddAbove I := by
  rw [lt_top_iff_ne_top, ne_eq, intervalLength_eq_top_iff_not_bdd hI, not_not]

/-! ### Finite and Countable Subinterval Bounds (Theorems 2.2 and 2.3) -/

/-- **Theorem 2.2 (`thm:propints-finite-disj`)**: If `I_k` (`k ∈ s`) are pairwise disjoint
subintervals of an interval `I`, then `∑ k ∈ s, intervalLength (I_k) ≤ intervalLength I`. -/
theorem intervalLength_sum_le {ι : Type*} (s : Finset ι) {K : ι → Set ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hK : ∀ k ∈ s, (K k).OrdConnected)
    (hsub : ∀ k ∈ s, K k ⊆ I) (hdisj : (s : Set ι).PairwiseDisjoint K) :
    ∑ k ∈ s, intervalLength (K k) ≤ intervalLength I := by
  calc
    ∑ k ∈ s, intervalLength (K k) = ∑ k ∈ s, volume (K k) :=
      Finset.sum_congr rfl fun k hk ↦ intervalLength_eq_volume (hK k hk)
    _ = volume (⋃ k ∈ s, K k) :=
      (measure_biUnion_finset hdisj fun k hk ↦ ordConnected_measurableSet (hK k hk)).symm
    _ ≤ volume I := measure_mono (iUnion₂_subset hsub)
    _ = intervalLength I := (intervalLength_eq_volume hI).symm

/-- **Theorem 2.3 (`thm:propints-infinite-disj`)**: If `(K_n)` is a sequence of pairwise disjoint
subintervals of an interval `I`, then `∑' n, intervalLength (K n) ≤ intervalLength I`. -/
theorem intervalLength_tsum_le {K : ℕ → Set ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hK : ∀ n, (K n).OrdConnected)
    (hsub : ∀ n, K n ⊆ I) (hdisj : Pairwise (Disjoint on K)) :
    ∑' n, intervalLength (K n) ≤ intervalLength I := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine iSup_le fun N ↦ ?_
  exact intervalLength_sum_le (Finset.range N) hI (fun k _ ↦ hK k) (fun k _ ↦ hsub k)
    (fun i _ j _ hij ↦ hdisj hij)

/-! ### Set Differences of Intervals (Theorems 2.4 and 2.5) -/

/-- **Theorem 2.4 (`thm:propints-subtract-1-int`)**: If `I` and `J` are intervals in `ℝ`, then
`I \ J` is either a subinterval of `I` or a disjoint union of two subintervals of `I`. -/
theorem ordConnected_sdiff_two_intervals {I J : Set ℝ} (hI : I.OrdConnected) (hJ : J.OrdConnected) :
    (I \ J).OrdConnected ∨
      ∃ K₁ K₂ : Set ℝ, K₁.OrdConnected ∧ K₂.OrdConnected ∧ K₁ ⊆ I ∧ K₂ ⊆ I ∧
        Disjoint K₁ K₂ ∧ I \ J = K₁ ∪ K₂ := by
  let K₁ : Set ℝ := {x ∈ I | ∀ y ∈ J, x < y}
  let K₂ : Set ℝ := {x ∈ I | ∀ y ∈ J, y < x}
  have hK₁_ord : K₁.OrdConnected := ⟨by
    rintro x₁ hx₁ x₂ hx₂ z hz
    exact ⟨hI.out hx₁.1 hx₂.1 hz, fun y hy ↦ lt_of_le_of_lt hz.2 (hx₂.2 y hy)⟩⟩
  have hK₂_ord : K₂.OrdConnected := ⟨by
    rintro x₁ hx₁ x₂ hx₂ z hz
    exact ⟨hI.out hx₁.1 hx₂.1 hz, fun y hy ↦ lt_of_lt_of_le (hx₁.2 y hy) hz.1⟩⟩
  have heq : I \ J = K₁ ∪ K₂ := by
    ext x
    simp only [mem_sdiff, mem_union, mem_ofPred_eq, K₁, K₂]
    refine ⟨fun ⟨hxI, hxJ⟩ ↦ ?_, ?_⟩
    · by_cases hleft : ∀ y ∈ J, x < y
      · exact Or.inl ⟨hxI, hleft⟩
      · push Not at hleft
        obtain ⟨y₀, hy₀J, hy₀x⟩ := hleft
        refine Or.inr ⟨hxI, fun y hyJ ↦ ?_⟩
        by_contra hxy
        push Not at hxy
        exact hxJ (hJ.out hy₀J hyJ ⟨hy₀x, hxy⟩)
    · rintro (⟨hxI, hleft⟩ | ⟨hxI, hright⟩)
      · exact ⟨hxI, fun hxJ ↦ lt_irrefl x (hleft x hxJ)⟩
      · exact ⟨hxI, fun hxJ ↦ lt_irrefl x (hright x hxJ)⟩
  rcases J.eq_empty_or_nonempty with rfl | ⟨y₀, hy₀J⟩
  · left
    simpa only [sdiff_empty] using hI
  · right
    refine ⟨K₁, K₂, hK₁_ord, hK₂_ord, fun _ hx ↦ hx.1, fun _ hx ↦ hx.1, ?_, heq⟩
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact lt_asymm (hx₁.2 y₀ hy₀J) (hx₂.2 y₀ hy₀J)

/-- **Theorem 2.5 (`thm:propints-subtract-n-ints`)**: For intervals `I` and `J_0, …, J_{n-1}`,
`I \ (⋃ i : Fin n, J i)` is a disjoint union of finitely many subintervals of `I`. -/
theorem ordConnected_sdiff_finset_intervals {I : Set ℝ} (hI : I.OrdConnected) :
    ∀ {n : ℕ} (J : Fin n → Set ℝ), (∀ i, (J i).OrdConnected) →
      ∃ (m : ℕ) (K : Fin m → Set ℝ),
        (∀ r, (K r).OrdConnected ∧ K r ⊆ I) ∧
        Pairwise (Disjoint on K) ∧
        I \ (⋃ i, J i) = ⋃ r, K r
  | 0, _, _ => by
    refine ⟨1, fun _ ↦ I, fun _ ↦ ⟨hI, Subset.rfl⟩,
      fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
    ext x; simp
  | n + 1, J, hJ => by
    obtain ⟨m, K, hK_prop, hK_disj, hK_eq⟩ :=
      ordConnected_sdiff_finset_intervals hI (fun i : Fin n ↦ J i.castSucc)
        (fun i ↦ hJ i.castSucc)
    have hstep (r : Fin m) : ∃ (L : Fin 2 → Set ℝ),
        (∀ b, (L b).OrdConnected ∧ L b ⊆ I) ∧
        Pairwise (Disjoint on L) ∧
        K r \ J (Fin.last n) = ⋃ b, L b := by
      rcases ordConnected_sdiff_two_intervals (hK_prop r).1 (hJ (Fin.last n)) with hsingle | htwo
      · refine ⟨![K r \ J (Fin.last n), ∅], ?_, ?_, ?_⟩
        · intro b
          fin_cases b
          · exact ⟨hsingle, sdiff_subset.trans (hK_prop r).2⟩
          · exact ⟨ordConnected_empty, empty_subset _⟩
        · intro a b hab
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · exact disjoint_empty _
          · exact empty_disjoint _
          · exact (hab rfl).elim
        · ext x; simp
      · obtain ⟨L₁, L₂, hL₁, hL₂, hL₁sub, hL₂sub, hLdisj, hLeq⟩ := htwo
        refine ⟨![L₁, L₂], ?_, ?_, ?_⟩
        · intro b
          fin_cases b
          · exact ⟨hL₁, hL₁sub.trans (hK_prop r).2⟩
          · exact ⟨hL₂, hL₂sub.trans (hK_prop r).2⟩
        · intro a b hab
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · exact hLdisj
          · exact hLdisj.symm
          · exact (hab rfl).elim
        · ext x; simp [hLeq]
    choose L hL_prop hL_disj hL_eq using hstep
    let e : Fin m × Fin 2 ≃ Fin (m * 2) := finProdFinEquiv
    refine ⟨m * 2, fun idx ↦ L (e.symm idx).1 (e.symm idx).2, ?_, ?_, ?_⟩
    · intro idx
      exact hL_prop (e.symm idx).1 (e.symm idx).2
    · intro idx₁ idx₂ hne
      have hne' : e.symm idx₁ ≠ e.symm idx₂ := e.symm.injective.ne hne
      by_cases hr : (e.symm idx₁).1 = (e.symm idx₂).1
      · have hb : (e.symm idx₁).2 ≠ (e.symm idx₂).2 := fun h ↦ hne' (Prod.ext hr h)
        dsimp only [Function.onFun]
        rw [hr]
        exact hL_disj (e.symm idx₂).1 hb
      · refine (hK_disj hr).mono ?_ ?_
        · intro x hx
          have : x ∈ K (e.symm idx₁).1 \ J (Fin.last n) := by
            rw [hL_eq]; exact mem_iUnion.mpr ⟨(e.symm idx₁).2, hx⟩
          exact this.1
        · intro x hx
          have : x ∈ K (e.symm idx₂).1 \ J (Fin.last n) := by
            rw [hL_eq]; exact mem_iUnion.mpr ⟨(e.symm idx₂).2, hx⟩
          exact this.1
    · have hunion : (⋃ i : Fin (n + 1), J i) = (⋃ i : Fin n, J i.castSucc) ∪ J (Fin.last n) := by
        ext x
        simp only [mem_iUnion, mem_union]
        constructor
        · rintro ⟨i, hi⟩
          revert hi
          refine Fin.lastCases ?_ ?_ i
          · intro hi; exact Or.inr hi
          · intro j hi; exact Or.inl ⟨j, hi⟩
        · rintro (⟨j, hj⟩ | hlast)
          · exact ⟨j.castSucc, hj⟩
          · exact ⟨Fin.last n, hlast⟩
      rw [hunion, ← Set.sdiff_sdiff, hK_eq, iUnion_sdiff]
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨r, hx⟩
        rw [hL_eq r, mem_iUnion] at hx
        obtain ⟨b, hb⟩ := hx
        exact ⟨e (r, b), by simpa using hb⟩
      · rintro ⟨idx, hidx⟩
        refine ⟨(e.symm idx).1, ?_⟩
        rw [hL_eq]
        exact mem_iUnion.mpr ⟨(e.symm idx).2, hidx⟩

/-! ### Disjointification of Countable and Finite Unions of Intervals (Theorem 2.6) -/

/-- The system of intervals $\mathcal{I}$, consisting of all countable unions of intervals in
$\mathbb{R}$. -/
def systemOfIntervals : Set (Set ℝ) :=
  {A | ∃ I : ℕ → Set ℝ, (∀ n, (I n).OrdConnected) ∧ A = ⋃ n, I n}

theorem mem_systemOfIntervals_iff {A : Set ℝ} :
    A ∈ systemOfIntervals ↔ ∃ I : ℕ → Set ℝ, (∀ n, (I n).OrdConnected) ∧ A = ⋃ n, I n :=
  Iff.rfl

/-- **Theorem 2.6 (`thm:propints-disj-count-union`, countable case)**: Every countable union of
intervals in `ℝ` can be written as a pairwise disjoint countable union of intervals whose sum of
lengths does not exceed the original sum of lengths. -/
theorem countable_union_intervals_eq_disjoint {I : ℕ → Set ℝ} (hI : ∀ n, (I n).OrdConnected) :
    ∃ K : ℕ → Set ℝ,
      (∀ n, (K n).OrdConnected) ∧
      Pairwise (Disjoint on K) ∧
      (⋃ n, K n) = (⋃ n, I n) ∧
      ∑' n, intervalLength (K n) ≤ ∑' n, intervalLength (I n) := by
  have hrow (n : ℕ) : ∃ (r : ℕ) (J : Fin r → Set ℝ),
      (∀ j, (J j).OrdConnected ∧ J j ⊆ I n) ∧
      Pairwise (Disjoint on J) ∧
      I n \ (⋃ k : Fin n, I k.1) = ⋃ j, J j :=
    ordConnected_sdiff_finset_intervals (hI n) (fun k : Fin n ↦ I k.1) (fun k ↦ hI k.1)
  choose r J hJ_prop hJ_disj hJ_eq using hrow
  let grid : ℕ → ℕ → Set ℝ := fun n j ↦ if hj : j < r n then J n ⟨j, hj⟩ else ∅
  have hgrid_ord (n j : ℕ) : (grid n j).OrdConnected := by
    dsimp [grid]; split_ifs with hj
    · exact (hJ_prop n ⟨j, hj⟩).1
    · exact ordConnected_empty
  have hgrid_sub (n j : ℕ) : grid n j ⊆ I n \ (⋃ k : Fin n, I k.1) := by
    dsimp [grid]; split_ifs with hj
    · rw [hJ_eq n]; exact subset_iUnion (fun j : Fin (r n) ↦ J n j) ⟨j, hj⟩
    · exact empty_subset _
  have hgrid_disj {n₁ j₁ n₂ j₂ : ℕ} (hne : (n₁, j₁) ≠ (n₂, j₂)) :
      Disjoint (grid n₁ j₁) (grid n₂ j₂) := by
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · refine Disjoint.mono (hgrid_sub n₁ j₁) (hgrid_sub n₂ j₂) ?_
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      let k₀ : Fin n₂ := ⟨n₁, hlt⟩
      exact hx₂.2 (mem_iUnion_of_mem k₀ hx₁.1)
    · have hjne : j₁ ≠ j₂ := fun h ↦ hne (Prod.ext rfl h)
      dsimp [grid]
      split_ifs with hj₁ hj₂
      · exact hJ_disj n₁ (fun h ↦ hjne (congr_arg Fin.val h))
      · exact disjoint_empty _
      · exact empty_disjoint _
      · exact disjoint_empty _
    · refine Disjoint.mono (hgrid_sub n₁ j₁) (hgrid_sub n₂ j₂) ?_
      rw [Set.disjoint_left]
      intro x hx₁ hx₂
      let k₀ : Fin n₁ := ⟨n₂, hgt⟩
      exact hx₁.2 (mem_iUnion_of_mem k₀ hx₂.1)
  let e : ℕ × ℕ ≃ ℕ := Nat.pairEquiv
  let K : ℕ → Set ℝ := fun m ↦ grid (e.symm m).1 (e.symm m).2
  refine ⟨K, fun m ↦ hgrid_ord _ _, fun m₁ m₂ hm ↦ hgrid_disj (e.symm.injective.ne hm), ?_, ?_⟩
  · have hstep1 : (⋃ m, K m) = ⋃ n, (I n \ ⋃ k : Fin n, I k.1) := by
      ext x
      simp only [K, mem_iUnion]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨(e.symm m).1, hgrid_sub _ _ hm⟩
      · rintro ⟨n, hn⟩
        rw [hJ_eq n, mem_iUnion] at hn
        obtain ⟨j, hj⟩ := hn
        refine ⟨e (n, j.1), ?_⟩
        dsimp only [grid]
        rw [e.symm_apply_apply]
        dsimp only
        rw [dite_eq_left j.2]
        exact hj
    rw [hstep1]
    ext x
    simp only [mem_iUnion, mem_sdiff]
    constructor
    · rintro ⟨n, hx, _⟩; exact ⟨n, hx⟩
    · intro hex
      classical
      let n₀ := Nat.find hex
      have hn₀ : x ∈ I n₀ := Nat.find_spec hex
      refine ⟨n₀, hn₀, ?_⟩
      rintro ⟨k, hk⟩
      exact Nat.find_min hex k.2 hk
  · have hrow_sum (n : ℕ) : ∑' j, intervalLength (grid n j) ≤ intervalLength (I n) := by
      have hfin : ∑' j, intervalLength (grid n j) =
          ∑ j ∈ Finset.range (r n), intervalLength (grid n j) := by
        refine tsum_eq_sum fun j hj ↦ ?_
        have hge : ¬ j < r n := by simpa using hj
        dsimp only [grid]
        rw [dite_eq_right hge, intervalLength_empty]
      rw [hfin]
      calc
        ∑ j ∈ Finset.range (r n), intervalLength (grid n j)
            = ∑ j : Fin (r n), intervalLength (J n j) := by
              rw [← Fin.sum_univ_eq_sum_range]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              dsimp only [grid]
              rw [dite_eq_left j.2]
        _ ≤ intervalLength (I n) :=
              intervalLength_sum_le Finset.univ (hI n)
                (fun j _ ↦ (hJ_prop n j).1) (fun j _ ↦ (hJ_prop n j).2)
                (fun a _ b _ hab ↦ hJ_disj n hab)
    calc
      ∑' m, intervalLength (K m)
          = ∑' p : ℕ × ℕ, intervalLength (grid p.1 p.2) :=
            (e.symm.tsum_eq fun p : ℕ × ℕ ↦ intervalLength (grid p.1 p.2))
      _ = ∑' n, ∑' j, intervalLength (grid n j) := tsum_prod'
      _ ≤ ∑' n, intervalLength (I n) := tsum_le_tsum hrow_sum

/-- **Theorem 2.6 (`thm:propints-disj-count-union`, finite case)**: Every finite union of intervals
in `ℝ` can be written as a pairwise disjoint finite union of intervals whose sum of lengths does
not exceed the original sum of lengths. -/
theorem finite_union_intervals_eq_disjoint {N : ℕ} {I : Fin N → Set ℝ}
    (hI : ∀ n, (I n).OrdConnected) :
    ∃ (M : ℕ) (K : Fin M → Set ℝ),
      (∀ m, (K m).OrdConnected) ∧
      Pairwise (Disjoint on K) ∧
      (⋃ m, K m) = (⋃ n, I n) ∧
      ∑ m, intervalLength (K m) ≤ ∑ n, intervalLength (I n) := by
  have hrow (n : Fin N) : ∃ (r : ℕ) (J : Fin r → Set ℝ),
      (∀ j, (J j).OrdConnected ∧ J j ⊆ I n) ∧
      Pairwise (Disjoint on J) ∧
      I n \ (⋃ k : Fin n.1, I ⟨k.1, Nat.lt_trans k.2 n.2⟩) = ⋃ j, J j :=
    ordConnected_sdiff_finset_intervals (hI n)
      (fun k : Fin n.1 ↦ I ⟨k.1, Nat.lt_trans k.2 n.2⟩) (fun k ↦ hI _)
  choose r J hJ_prop hJ_disj hJ_eq using hrow
  let idxType := Σ n : Fin N, Fin (r n)
  let e : idxType ≃ Fin (Fintype.card idxType) := Fintype.equivFin idxType
  let K : Fin (Fintype.card idxType) → Set ℝ := fun m ↦ J (e.symm m).1 (e.symm m).2
  refine ⟨Fintype.card idxType, K, fun m ↦ (hJ_prop _ _).1, ?_, ?_, ?_⟩
  · intro m₁ m₂ hm
    have hne : e.symm m₁ ≠ e.symm m₂ := e.symm.injective.ne hm
    dsimp only [Function.onFun]
    rcases lt_trichotomy (e.symm m₁).1.1 (e.symm m₂).1.1 with hlt | heq1 | hgt
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₂' : x ∈ I (e.symm m₂).1 \
          ⋃ k : Fin (e.symm m₂).1.1, I ⟨k.1, Nat.lt_trans k.2 (e.symm m₂).1.2⟩ := by
        rw [hJ_eq]; exact mem_iUnion.mpr ⟨(e.symm m₂).2, hx₂⟩
      have hmem : x ∈ ⋃ k : Fin (e.symm m₂).1.1, I ⟨k.1, Nat.lt_trans k.2 (e.symm m₂).1.2⟩ :=
        mem_iUnion.mpr ⟨⟨(e.symm m₁).1.1, hlt⟩, (hJ_prop _ _).2 hx₁⟩
      exact hx₂'.2 hmem
    · have hn : (e.symm m₁).1 = (e.symm m₂).1 := Fin.ext heq1
      dsimp only [K]
      rcases h1 : e.symm m₁ with ⟨p₁, q₁⟩
      rcases h2 : e.symm m₂ with ⟨p₂, q₂⟩
      rw [h1, h2] at hn hne
      dsimp at hn
      subst hn
      have hq : q₁ ≠ q₂ := fun h ↦ hne (by subst h; rfl)
      exact hJ_disj p₁ hq
    · rw [Set.disjoint_left]
      intro x hx₁ hx₂
      have hx₁' : x ∈ I (e.symm m₁).1 \
          ⋃ k : Fin (e.symm m₁).1.1, I ⟨k.1, Nat.lt_trans k.2 (e.symm m₁).1.2⟩ := by
        rw [hJ_eq]; exact mem_iUnion.mpr ⟨(e.symm m₁).2, hx₁⟩
      have hmem : x ∈ ⋃ k : Fin (e.symm m₁).1.1, I ⟨k.1, Nat.lt_trans k.2 (e.symm m₁).1.2⟩ :=
        mem_iUnion.mpr ⟨⟨(e.symm m₂).1.1, hgt⟩, (hJ_prop _ _).2 hx₂⟩
      exact hx₁'.2 hmem
  · ext x
    simp only [K, mem_iUnion]
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨(e.symm m).1, (hJ_prop _ _).2 hm⟩
    · intro hex
      have hex' : ∃ n : ℕ, ∃ hn : n < N, x ∈ I ⟨n, hn⟩ := by
        obtain ⟨n, hn⟩ := hex; exact ⟨n.1, n.2, hn⟩
      classical
      let n₀ := Nat.find hex'
      obtain ⟨hn₀_lt, hn₀_mem⟩ := Nat.find_spec hex'
      have hx_diff : x ∈ I ⟨n₀, hn₀_lt⟩ \
          ⋃ k : Fin n₀, I ⟨k.1, Nat.lt_trans k.2 hn₀_lt⟩ := by
        refine ⟨hn₀_mem, ?_⟩
        intro hmem
        obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
        exact Nat.find_min hex' k.2 ⟨Nat.lt_trans k.2 hn₀_lt, hk⟩
      rw [hJ_eq ⟨n₀, hn₀_lt⟩, mem_iUnion] at hx_diff
      obtain ⟨j, hj⟩ := hx_diff
      refine ⟨e ⟨⟨n₀, hn₀_lt⟩, j⟩, ?_⟩
      rw [e.symm_apply_apply]
      exact hj
  · calc
      ∑ m, intervalLength (K m)
          = ∑ p : idxType, intervalLength (J p.1 p.2) :=
            Equiv.sum_comp e.symm (fun p : idxType ↦ intervalLength (J p.1 p.2))
      _ = ∑ n : Fin N, ∑ j : Fin (r n), intervalLength (J n j) :=
            Fintype.sum_sigma _
      _ ≤ ∑ n : Fin N, intervalLength (I n) :=
            Finset.sum_le_sum fun n _ ↦ intervalLength_sum_le Finset.univ (hI n)
              (fun j _ ↦ (hJ_prop n j).1) (fun j _ ↦ (hJ_prop n j).2)
              (fun a _ b _ hab ↦ hJ_disj n hab)

/-- **Corollary to Theorem 2.6**: A set belongs to the system of intervals $\mathcal{I}$ iff it
is a pairwise disjoint countable union of intervals in $\mathbb{R}$. -/
theorem mem_systemOfIntervals_iff_disjoint {A : Set ℝ} :
    A ∈ systemOfIntervals ↔
      ∃ K : ℕ → Set ℝ, (∀ n, (K n).OrdConnected) ∧ Pairwise (Disjoint on K) ∧ A = ⋃ n, K n := by
  constructor
  · rintro ⟨I, hI, rfl⟩
    obtain ⟨K, hK, hdisj, hunion, _⟩ := countable_union_intervals_eq_disjoint hI
    exact ⟨K, hK, hdisj, hunion.symm⟩
  · rintro ⟨K, hK, _, rfl⟩
    exact ⟨K, hK, rfl⟩

/-! ### Finite Additivity and Subadditivity on Intervals (Theorems 2.7 and 2.8) -/

/-- **Theorem 2.7 (`thm:propints-finite-disj-equal`)**: If `K_k` (`k ∈ s`) are pairwise disjoint
subintervals of an interval `I` whose union equals `I`, then
`∑ k ∈ s, intervalLength (K k) = intervalLength I`. -/
theorem intervalLength_sum_eq_of_iUnion_eq {ι : Type*} (s : Finset ι) {K : ι → Set ℝ} {I : Set ℝ}
    (hI : I.OrdConnected) (hK : ∀ k ∈ s, (K k).OrdConnected)
    (hdisj : (s : Set ι).PairwiseDisjoint K) (hunion : (⋃ k ∈ s, K k) = I) :
    ∑ k ∈ s, intervalLength (K k) = intervalLength I := by
  calc
    ∑ k ∈ s, intervalLength (K k) = ∑ k ∈ s, volume (K k) :=
      Finset.sum_congr rfl fun k hk ↦ intervalLength_eq_volume (hK k hk)
    _ = volume (⋃ k ∈ s, K k) :=
      (measure_biUnion_finset hdisj fun k hk ↦ ordConnected_measurableSet (hK k hk)).symm
    _ = volume I := by rw [hunion]
    _ = intervalLength I := (intervalLength_eq_volume hI).symm

/-- **Theorem 2.8 (`thm:propints-finite-disj-superset`)**: If an interval `I` is covered by
finitely many (not necessarily disjoint) intervals `I_0, …, I_{n-1}`, then
`intervalLength I ≤ ∑ k, intervalLength (I k)`. -/
theorem intervalLength_le_sum_of_subset_iUnion {n : ℕ} {I : Set ℝ} {K : Fin n → Set ℝ}
    (hI : I.OrdConnected) (hK : ∀ k, (K k).OrdConnected) (hcov : I ⊆ ⋃ k, K k) :
    intervalLength I ≤ ∑ k, intervalLength (K k) := by
  let K' : Fin n → Set ℝ := fun k ↦ I ∩ K k
  have hK' : ∀ k, (K' k).OrdConnected := fun k ↦ hI.inter (hK k)
  have hunion' : (⋃ k, K' k) = I := by
    ext x
    simp only [K', mem_iUnion, mem_inter_iff]
    refine ⟨fun ⟨_, hxI, _⟩ ↦ hxI, fun hxI ↦ ?_⟩
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hcov hxI)
    exact ⟨k, hxI, hxk⟩
  obtain ⟨m, J, hJ_ord, hJ_disj, hJ_eq, hJ_sum⟩ := finite_union_intervals_eq_disjoint hK'
  rw [hunion'] at hJ_eq
  calc
    intervalLength I = ∑ r, intervalLength (J r) :=
      (intervalLength_sum_eq_of_iUnion_eq Finset.univ hI (fun r _ ↦ hJ_ord r)
        (fun a _ b _ hab ↦ hJ_disj hab) (by simpa using hJ_eq)).symm
    _ ≤ ∑ k, intervalLength (K' k) := hJ_sum
    _ ≤ ∑ k, intervalLength (K k) :=
      Finset.sum_le_sum fun k _ ↦ intervalLength_mono inter_subset_right

end Papers.arxiv_2312_12440

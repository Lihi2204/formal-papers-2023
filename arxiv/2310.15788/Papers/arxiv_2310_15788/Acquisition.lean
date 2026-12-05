module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin Renganathan, Kade Carlson,
   "qPOTS: Efficient batch multiobjective Bayesian optimization via Pareto optimal Thompson
   sampling", arXiv:2310.15788, https://arxiv.org/abs/2310.15788. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_15788.Defs

import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Topology.MetricSpace.Basic

/-!
# Hypervolume Indicator and Sequential Maximin Batch Acquisition

This module formalizes the multiobjective hypervolume indicator and sequential maximin distance
batch selection from Sections 2.2 and 2.3 of Renganathan and Carlson, *qPOTS: Efficient Batch
Multiobjective Bayesian Optimization via Pareto Optimal Thompson Sampling* (`arXiv:2310.15788`):

- **Hypervolume indicator (Section 2.2)**: the dominated box union `dominatedRegion` and the
  $K$-dimensional Lebesgue hypervolume indicator `hypervolume` relative to a reference point
  `r : Fin K → ℝ`, with monotonicity in the frontier set and invariance under insertion of
  Pareto-dominated points.
- **Sequential maximin distance acquisition (Eq. (6))**: minimum Euclidean distance
  `minDistToSet` on `EuclideanSpace ℝ (Fin d)` to a finite nonempty set of observed sites,
  single-step maximin selection `IsMaximinSelection`, sequential batch maximin selection
  `IsSequentialMaximinBatch` for batch size `q`, and pairwise distinctness whenever unobserved
  candidates remain in the posterior Pareto set.

## Main declarations

- `Papers.arxiv_2310_15788.dominatedRegion`, `Papers.arxiv_2310_15788.hypervolume`,
  `Papers.arxiv_2310_15788.hypervolume_mono`,
  `Papers.arxiv_2310_15788.hypervolume_insert_of_dominated`,
  `Papers.arxiv_2310_15788.hypervolume_singleton`
- `Papers.arxiv_2310_15788.minDistToSet`, `Papers.arxiv_2310_15788.IsMaximinSelection`,
  `Papers.arxiv_2310_15788.batchAugmentedSet`,
  `Papers.arxiv_2310_15788.IsSequentialMaximinBatch`,
  `Papers.arxiv_2310_15788.IsMaximinSelection.not_mem_of_exists_not_mem`,
  `Papers.arxiv_2310_15788.IsSequentialMaximinBatch.injective_and_disjoint`,
  `Papers.arxiv_2310_15788.exists_nontrivial_pareto_and_maximin_witness`

## Source correspondence

All references are to `preprint.tex`:
- Section 2.2 (hypervolume $HV(\mathcal{Y}^* \mid \mathbf{r})$, line 264):
  `dominatedRegion`, `hypervolume`, `hypervolume_mono`, `hypervolume_insert_of_dominated`,
  `hypervolume_singleton`.
- Section 2.3 (Eq. (6), sequential maximin batch acquisition, lines 321–331):
  `minDistToSet`, `IsMaximinSelection`, `batchAugmentedSet`, `IsSequentialMaximinBatch`,
  `IsMaximinSelection.not_mem_of_exists_not_mem`,
  `IsSequentialMaximinBatch.injective_and_disjoint`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2310_15788

/-! ### Hypervolume Indicator -/

section Hypervolume

/-- The region in `Fin K → ℝ` dominated by a frontier `Y` and bounded below by a reference point
`r : Fin K → ℝ`: `⋃ y ∈ Y, Icc r y`. -/
def dominatedRegion {K : ℕ} (Y : Set (Fin K → ℝ)) (r : Fin K → ℝ) : Set (Fin K → ℝ) :=
  ⋃ y ∈ Y, Set.Icc r y

/-- Definitional unfolding of `dominatedRegion`. -/
theorem dominatedRegion_def {K : ℕ} (Y : Set (Fin K → ℝ)) (r : Fin K → ℝ) :
    dominatedRegion Y r = ⋃ y ∈ Y, Set.Icc r y := rfl

/-- Membership characterization for `dominatedRegion`. -/
@[simp, grind =]
theorem mem_dominatedRegion_iff {K : ℕ} {Y : Set (Fin K → ℝ)} {r z : Fin K → ℝ} :
    z ∈ dominatedRegion Y r ↔ ∃ y ∈ Y, r ≤ z ∧ z ≤ y := by
  simp only [dominatedRegion_def, Set.mem_iUnion, Set.mem_Icc, exists_prop]

/-- The dominated region is monotone in the frontier set `Y`. -/
theorem dominatedRegion_mono {K : ℕ} {Y₁ Y₂ : Set (Fin K → ℝ)} (h : Y₁ ⊆ Y₂) (r : Fin K → ℝ) :
    dominatedRegion Y₁ r ⊆ dominatedRegion Y₂ r :=
  Set.biUnion_subset_biUnion_left h

/-- Adding a point dominated (componentwise `≤`) by an existing point of `Y` leaves the dominated
region unchanged. -/
theorem dominatedRegion_insert_of_le {K : ℕ} {Y : Set (Fin K → ℝ)} {r y₀ : Fin K → ℝ}
    (hdom : ∃ y ∈ Y, y₀ ≤ y) :
    dominatedRegion (insert y₀ Y) r = dominatedRegion Y r := by
  apply Set.Subset.antisymm
  · intro z hz
    rcases mem_dominatedRegion_iff.mp hz with ⟨y, hy | hy, hrz, hzy⟩
    · subst hy
      rcases hdom with ⟨y', hy', hy₀y'⟩
      exact mem_dominatedRegion_iff.mpr ⟨y', hy', hrz, hzy.trans hy₀y'⟩
    · exact mem_dominatedRegion_iff.mpr ⟨y, hy, hrz, hzy⟩
  · exact dominatedRegion_mono (Set.subset_insert y₀ Y) r

/-- The $K$-dimensional Lebesgue hypervolume indicator `HV(Y | r) = λ_K(⋃ y ∈ Y, [r, y])`
(Section 2.2). -/
noncomputable def hypervolume {K : ℕ} (Y : Set (Fin K → ℝ)) (r : Fin K → ℝ) : ℝ≥0∞ :=
  volume (dominatedRegion Y r)

/-- Definitional unfolding of `hypervolume`. -/
theorem hypervolume_def {K : ℕ} (Y : Set (Fin K → ℝ)) (r : Fin K → ℝ) :
    hypervolume Y r = volume (dominatedRegion Y r) := rfl

/-- The hypervolume of the empty frontier is `0`. -/
@[simp, grind =]
theorem hypervolume_empty {K : ℕ} (r : Fin K → ℝ) :
    hypervolume (∅ : Set (Fin K → ℝ)) r = 0 := by
  simp [hypervolume_def, dominatedRegion_def]

/-- The hypervolume indicator is monotone in the frontier set `Y`. -/
theorem hypervolume_mono {K : ℕ} {Y₁ Y₂ : Set (Fin K → ℝ)} (h : Y₁ ⊆ Y₂) (r : Fin K → ℝ) :
    hypervolume Y₁ r ≤ hypervolume Y₂ r :=
  measure_mono (dominatedRegion_mono h r)

/-- Inserting a point dominated by an element of `Y` does not change the hypervolume. -/
theorem hypervolume_insert_of_dominated {K : ℕ} {Y : Set (Fin K → ℝ)} {r y₀ : Fin K → ℝ}
    (hdom : ∃ y ∈ Y, ParetoDominates y y₀) :
    hypervolume (insert y₀ Y) r = hypervolume Y r := by
  rcases hdom with ⟨y, hy, hle, _⟩
  rw [hypervolume_def, hypervolume_def, dominatedRegion_insert_of_le ⟨y, hy, hle⟩]

/-- Hypervolume of a single box `{y}` above `r` equals the product of side lengths
`∏ k, ENNReal.ofReal (y k - r k)`. -/
theorem hypervolume_singleton {K : ℕ} {r y : Fin K → ℝ} :
    hypervolume ({y} : Set (Fin K → ℝ)) r = ∏ k : Fin K, ENNReal.ofReal (y k - r k) := by
  rw [hypervolume_def, dominatedRegion_def, Set.biUnion_singleton, ← Set.pi_univ_Icc,
    volume_pi_pi]
  simp only [Real.volume_Icc]

end Hypervolume

/-! ### Sequential Maximin Distance Acquisition -/

section Maximin

variable {d : ℕ}

/-- Minimum Euclidean distance from a candidate point `x` in `ℝ^d` (`EuclideanSpace ℝ (Fin d)`) to
a nonempty finite set of observed sites `S`. -/
noncomputable def minDistToSet (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  S.inf' hS (fun s ↦ dist x s)

/-- Definitional unfolding of `minDistToSet`. -/
theorem minDistToSet_def (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) :
    minDistToSet S hS x = S.inf' hS (fun s ↦ dist x s) := rfl

/-- `minDistToSet S hS x` is always nonnegative. -/
theorem minDistToSet_nonneg (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ minDistToSet S hS x := by
  rw [minDistToSet_def, Finset.le_inf'_iff]
  intro s _
  exact dist_nonneg

/-- `minDistToSet S hS x ≤ dist x s` for every `s ∈ S`. -/
theorem minDistToSet_le_dist {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {x s : EuclideanSpace ℝ (Fin d)} (hs : s ∈ S) :
    minDistToSet S hS x ≤ dist x s :=
  Finset.inf'_le _ hs

/-- Lower bound characterization for `minDistToSet`. -/
theorem le_minDistToSet_iff {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {x : EuclideanSpace ℝ (Fin d)} {r : ℝ} :
    r ≤ minDistToSet S hS x ↔ ∀ s ∈ S, r ≤ dist x s :=
  Finset.le_inf'_iff hS _

/-- `minDistToSet` is antitone with respect to enlarging the observed set `S`. -/
theorem minDistToSet_anti {S₁ S₂ : Finset (EuclideanSpace ℝ (Fin d))}
    (hS₁ : S₁.Nonempty) (hS₂ : S₂.Nonempty) (hsub : S₁ ⊆ S₂) (x : EuclideanSpace ℝ (Fin d)) :
    minDistToSet S₂ hS₂ x ≤ minDistToSet S₁ hS₁ x := by
  rw [minDistToSet_def, minDistToSet_def, Finset.le_inf'_iff]
  intro s hs
  exact Finset.inf'_le _ (hsub hs)

/-- `minDistToSet S hS x = 0` if and only if `x ∈ S`. -/
@[simp, grind =]
theorem minDistToSet_eq_zero_iff {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {x : EuclideanSpace ℝ (Fin d)} :
    minDistToSet S hS x = 0 ↔ x ∈ S := by
  constructor
  · intro hzero
    obtain ⟨s, hs, hmin⟩ := Finset.exists_mem_eq_inf' hS (fun s ↦ dist x s)
    rw [minDistToSet_def] at hzero
    rw [hzero] at hmin
    have hxs : x = s := dist_eq_zero.mp hmin.symm
    exact hxs ▸ hs
  · intro hx
    exact le_antisymm ((minDistToSet_le_dist hx).trans_eq (dist_self x))
      (minDistToSet_nonneg S hS x)

/-- `0 < minDistToSet S hS x` if and only if `x ∉ S`. -/
theorem minDistToSet_pos_iff {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {x : EuclideanSpace ℝ (Fin d)} :
    0 < minDistToSet S hS x ↔ x ∉ S := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [minDistToSet_nonneg, true_and, ne_eq, minDistToSet_eq_zero_iff]

/-- Single-step maximin selection predicate (Eq. (6) with `q = 1`): `xNew` lies in the
candidate Pareto set `XStar` and maximizes `minDistToSet S hS` over `XStar`. -/
def IsMaximinSelection (XStar : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (xNew : EuclideanSpace ℝ (Fin d)) : Prop :=
  xNew ∈ XStar ∧ ∀ x ∈ XStar, minDistToSet S hS x ≤ minDistToSet S hS xNew

/-- Definitional unfolding of `IsMaximinSelection`. -/
theorem isMaximinSelection_def (XStar : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (xNew : EuclideanSpace ℝ (Fin d)) :
    IsMaximinSelection XStar S hS xNew =
      (xNew ∈ XStar ∧ ∀ x ∈ XStar, minDistToSet S hS x ≤ minDistToSet S hS xNew) := rfl

/-- Characterization of `IsMaximinSelection` via `IsMaxOn`. -/
@[simp, grind =]
theorem isMaximinSelection_iff {XStar : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {xNew : EuclideanSpace ℝ (Fin d)} :
    IsMaximinSelection XStar S hS xNew ↔
      xNew ∈ XStar ∧ IsMaxOn (minDistToSet S hS) XStar xNew := Iff.rfl

/-- If the candidate set `XStar` contains at least one point outside the observed set `S`, then
every maximin selection from `XStar` lies outside `S` (no duplicate point is chosen). -/
theorem IsMaximinSelection.not_mem_of_exists_not_mem {XStar : Set (EuclideanSpace ℝ (Fin d))}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {hS : S.Nonempty}
    {xNew : EuclideanSpace ℝ (Fin d)} (hmax : IsMaximinSelection XStar S hS xNew)
    (hfresh : ∃ x ∈ XStar, x ∉ S) : xNew ∉ S := by
  rcases hfresh with ⟨x, hxX, hxS⟩
  have hpos : 0 < minDistToSet S hS x := minDistToSet_pos_iff.mpr hxS
  exact minDistToSet_pos_iff.mp (hpos.trans_le (hmax.2 x hxX))

/-- Existence of a maximin selection from any nonempty finite candidate set `XStar`. -/
theorem exists_isMaximinSelection_of_finset {XStar : Finset (EuclideanSpace ℝ (Fin d))}
    (hX : XStar.Nonempty) (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty) :
    ∃ xNew, IsMaximinSelection (XStar : Set (EuclideanSpace ℝ (Fin d))) S hS xNew := by
  obtain ⟨xNew, hxNew, hmax⟩ := XStar.exists_max_image (minDistToSet S hS) hX
  exact ⟨xNew, hxNew, fun x hx ↦ hmax x hx⟩

/-- Observed site set augmented by the first `j` points of a batch `batch : Fin q → ℝ^d`. -/
noncomputable def batchAugmentedSet {q : ℕ} (S : Finset (EuclideanSpace ℝ (Fin d)))
    (batch : Fin q → EuclideanSpace ℝ (Fin d)) (j : Fin q) : Finset (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  S ∪ (Finset.univ.filter (fun i : Fin q ↦ i < j)).image batch

/-- `batchAugmentedSet` is nonempty whenever `S` is nonempty. -/
theorem batchAugmentedSet_nonempty {q : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    (hS : S.Nonempty) (batch : Fin q → EuclideanSpace ℝ (Fin d)) (j : Fin q) :
    (batchAugmentedSet S batch j).Nonempty := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  exact hS.mono Finset.subset_union_left

/-- Sequential batch maximin acquisition of size `q` (Eq. (6)): for each `j : Fin q`,
`batch j` maximizes the minimum Euclidean distance to `S ∪ {batch i | i < j}` over `XStar`. -/
def IsSequentialMaximinBatch {q : ℕ} (XStar : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (batch : Fin q → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ j : Fin q,
    IsMaximinSelection XStar (batchAugmentedSet S batch j)
      (batchAugmentedSet_nonempty hS batch j) (batch j)

/-- Definitional unfolding of `IsSequentialMaximinBatch`. -/
theorem isSequentialMaximinBatch_def {q : ℕ} (XStar : Set (EuclideanSpace ℝ (Fin d)))
    (S : Finset (EuclideanSpace ℝ (Fin d))) (hS : S.Nonempty)
    (batch : Fin q → EuclideanSpace ℝ (Fin d)) :
    IsSequentialMaximinBatch XStar S hS batch =
      ∀ j : Fin q,
        IsMaximinSelection XStar (batchAugmentedSet S batch j)
          (batchAugmentedSet_nonempty hS batch j) (batch j) := rfl

/-- Membership characterization for `batchAugmentedSet`. -/
@[simp, grind =]
theorem mem_batchAugmentedSet_iff {q : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {batch : Fin q → EuclideanSpace ℝ (Fin d)} {j : Fin q} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ batchAugmentedSet S batch j ↔ x ∈ S ∨ ∃ i : Fin q, i < j ∧ batch i = x := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin d))
  simp only [batchAugmentedSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- If every step of a sequential maximin batch sees at least one unobserved candidate in `XStar`,
then the batch points are pairwise distinct and all disjoint from `S`. -/
theorem IsSequentialMaximinBatch.injective_and_disjoint {q : ℕ}
    {XStar : Set (EuclideanSpace ℝ (Fin d))} {S : Finset (EuclideanSpace ℝ (Fin d))}
    {hS : S.Nonempty} {batch : Fin q → EuclideanSpace ℝ (Fin d)}
    (hbatch : IsSequentialMaximinBatch XStar S hS batch)
    (hfresh : ∀ j : Fin q, ∃ x ∈ XStar, x ∉ batchAugmentedSet S batch j) :
    Function.Injective batch ∧ ∀ j : Fin q, batch j ∉ S := by
  have hnotmem : ∀ j : Fin q, batch j ∉ batchAugmentedSet S batch j :=
    fun j ↦ (hbatch j).not_mem_of_exists_not_mem (hfresh j)
  refine ⟨fun i j hij ↦ ?_, fun j hj ↦ hnotmem j (mem_batchAugmentedSet_iff.mpr (Or.inl hj))⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hnotmem j (mem_batchAugmentedSet_iff.mpr (Or.inr ⟨i, hlt, hij⟩))
  · exact hnotmem i (mem_batchAugmentedSet_iff.mpr (Or.inr ⟨j, hgt, hij.symm⟩))

/-- Non-vacuity witness on `ℝ^2` (`d = 2, K = 2`): two non-dominating Pareto points `(2, 1)` and
`(1, 2)` under maximization with positive hypervolume `3` and a sequential maximin selection. -/
theorem exists_nontrivial_pareto_and_maximin_witness :
    ∃ (X : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ)
      (S : Finset (EuclideanSpace ℝ (Fin 2))) (hS : S.Nonempty)
      (xNew : EuclideanSpace ℝ (Fin 2)),
      xNew ∈ paretoSet X f ∧
      IsMaximinSelection (paretoSet X f) S hS xNew ∧
      xNew ∉ S ∧
      hypervolume (paretoFrontier X f) (fun _ ↦ (0 : ℝ)) = 3 := by
  let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  let x₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
  let X : Set (EuclideanSpace ℝ (Fin 2)) := {x₁, x₂}
  let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := fun x i ↦ x i
  let S : Finset (EuclideanSpace ℝ (Fin 2)) := {x₁}
  have hS : S.Nonempty := ⟨x₁, Finset.mem_singleton_self x₁⟩
  have hne : x₂ ≠ x₁ := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [x₁, x₂] at h0
  have hx₁P : x₁ ∈ paretoSet X f := by
    refine ⟨by simp [X], ?_⟩
    rintro x' (rfl | rfl) ⟨hle, k, hlt⟩
    · exact lt_irrefl _ hlt
    · have := hle 0
      norm_num [f, x₁, x₂] at this
  have hx₂P : x₂ ∈ paretoSet X f := by
    refine ⟨by simp [X], ?_⟩
    rintro x' (rfl | rfl) ⟨hle, k, hlt⟩
    · have := hle 1
      norm_num [f, x₁, x₂] at this
    · exact lt_irrefl _ hlt
  have hPeq : paretoSet X f = X := by
    ext x
    simp only [X, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun hx ↦ hx.1, ?_⟩
    rintro (rfl | rfl)
    · exact hx₁P
    · exact hx₂P
  have hmax : IsMaximinSelection (paretoSet X f) S hS x₂ := by
    refine ⟨hx₂P, ?_⟩
    rw [hPeq]
    rintro x (rfl | rfl)
    · rw [minDistToSet_eq_zero_iff.mpr (Finset.mem_singleton_self x₁)]
      exact minDistToSet_nonneg S hS x₂
    · exact le_rfl
  have hhv : hypervolume (paretoFrontier X f) (fun _ ↦ (0 : ℝ)) = 3 := by
    rw [hypervolume_def, paretoFrontier_def, hPeq, dominatedRegion_def]
    have hdom : (⋃ y ∈ f '' X, Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) y) =
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 1] ∪
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![1, 2] := by
      have hf1 : f x₁ = ![2, 1] := by ext i; fin_cases i <;> simp [f, x₁]
      have hf2 : f x₂ = ![1, 2] := by ext i; fin_cases i <;> simp [f, x₂]
      simp [X, hf1, hf2]
    rw [hdom]
    have hinter : Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 1] ∩
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![1, 2] =
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![1, 1] := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Icc, Pi.le_def, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      exact ⟨fun ⟨⟨h0, h1⟩, ⟨_, h2⟩⟩ ↦ ⟨h0, h2.1, h1.2⟩,
        fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, by linarith, h2⟩, ⟨h0, h1, by linarith⟩⟩⟩
    have hvol : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
        volume (Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![a, b]) =
          ENNReal.ofReal a * ENNReal.ofReal b := fun a b _ _ ↦ by
      rw [← Set.pi_univ_Icc, volume_pi_pi]
      simp [Fin.prod_univ_two, Real.volume_Icc]
    have hA_meas : MeasurableSet (Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![1, 2]) := measurableSet_Icc
    have hAB := measure_union_add_inter
      (Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 1]) hA_meas (μ := volume)
    rw [hinter, hvol 2 1 (by norm_num) (by norm_num), hvol 1 2 (by norm_num) (by norm_num),
      hvol 1 1 (by norm_num) (by norm_num)] at hAB
    have h2 : ENNReal.ofReal 2 * ENNReal.ofReal 1 = 2 := by norm_num
    have h1 : ENNReal.ofReal 1 * ENNReal.ofReal 2 = 2 := by norm_num
    have h11 : ENNReal.ofReal 1 * ENNReal.ofReal 1 = 1 := by norm_num
    rw [h2, h1, h11] at hAB
    have hsum : volume (Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 1] ∪
        Set.Icc (fun _ : Fin 2 ↦ (0 : ℝ)) ![1, 2]) + 1 = 3 + 1 := by
      simpa [show (2 : ℝ≥0∞) + 2 = 3 + 1 by norm_num] using hAB
    exact (ENNReal.add_left_inj (a := (1 : ℝ≥0∞)) (by simp)).mp hsum
  exact ⟨X, f, S, hS, x₂, hx₂P, hmax, by simpa [S] using hne, hhv⟩

end Maximin

end Papers.arxiv_2310_15788

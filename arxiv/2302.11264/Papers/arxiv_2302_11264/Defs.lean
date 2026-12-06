module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodo Manthey, Jesse van Rhijn,
   "Approximation Ineffectiveness of a Tour-Untangling Heuristic", arXiv:2302.11264 (v1),
   https://arxiv.org/abs/2302.11264. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.NoncrossingTour.Basic

/-!
# X-Opt Local Optima, Approximation Ratio, and Nice Point Configurations

This module formalizes the foundational definitions and basic inequalities from Section 1.1 of
Bodo Manthey and Jesse van Rhijn, *"Approximation Ineffectiveness of a Tour-Untangling Heuristic"*
(`arXiv:2302.11264v1`), in Lean with standard axioms:

* **X-opt local optima** (`isXOptLocalOptimum`): cyclic Hamiltonian tours on planar point sets
  whose closed line segments are pairwise noncrossing (`EuclideanGeometry.IsNoncrossingTour`).
* **Worst-case and optimal tour lengths** (`worstXOptLength`, `optimalTourLength`): the supremum
  length of noncrossing Hamiltonian tours and the minimum length of all closed Hamiltonian tours,
  together with positivity for injective configurations of at least three points.
* **Approximation ratio** (`xOptApproxRatio`): the ratio `worstXOptLength x / optimalTourLength x`
  and witness-based lower bounds (`xOptApproxRatio_ge_of_witness`).
* **Closest points and niceness for rectangles** (`rectClosestIndex`, `rectClosestPoint`,
  `isNiceForRect`): nearest points in a finite configuration to the four boundary edges of an
  axis-aligned rectangle and pairwise distinctness (`EuclideanGeometry.PlanarBox.IsNice`).

## Main declarations

* `Papers.arxiv_2302_11264.isXOptLocalOptimum`,
  `Papers.arxiv_2302_11264.isXOptLocalOptimum_def`,
  `Papers.arxiv_2302_11264.isXOptLocalOptimum_iff`.
* `Papers.arxiv_2302_11264.worstXOptLength`,
  `Papers.arxiv_2302_11264.worstXOptLength_def`,
  `Papers.arxiv_2302_11264.worstXOptLength_nonneg`,
  `Papers.arxiv_2302_11264.cycleTourLength_le_worstXOptLength`,
  `Papers.arxiv_2302_11264.worstXOptLength_le_mul_sqrt_two`.
* `Papers.arxiv_2302_11264.optimalTourLength`,
  `Papers.arxiv_2302_11264.optimalTourLength_def`,
  `Papers.arxiv_2302_11264.optimalTourLength_nonneg`,
  `Papers.arxiv_2302_11264.optimalTourLength_le_cycleTourLength`,
  `Papers.arxiv_2302_11264.optimalTourLength_pos_of_injective`.
* `Papers.arxiv_2302_11264.xOptApproxRatio`,
  `Papers.arxiv_2302_11264.xOptApproxRatio_def`,
  `Papers.arxiv_2302_11264.xOptApproxRatio_nonneg`,
  `Papers.arxiv_2302_11264.one_le_xOptApproxRatio`,
  `Papers.arxiv_2302_11264.xOptApproxRatio_ge_of_witness`.
* `Papers.arxiv_2302_11264.rectClosestIndex`,
  `Papers.arxiv_2302_11264.infDist_rectClosestIndex_le`,
  `Papers.arxiv_2302_11264.rectClosestPoint`,
  `Papers.arxiv_2302_11264.rectClosestPoint_def`,
  `Papers.arxiv_2302_11264.rectClosestPoint_mem_range`,
  `Papers.arxiv_2302_11264.infDist_rectClosestPoint_le`,
  `Papers.arxiv_2302_11264.isNiceForRect`,
  `Papers.arxiv_2302_11264.isNiceForRect_def`,
  `Papers.arxiv_2302_11264.isNiceForRect_iff`,
  `Papers.arxiv_2302_11264.isNiceForRect_iff_unique_and_injective`.

## Source correspondence

* `main.tex`, Section 1.1 (`Definitions and Notation`,
  lines 184–216, `arXiv:2302.11264v1`):
  - Noncrossing edge sets and X-opt local optima (lines 193–200): `isXOptLocalOptimum`,
    `worstXOptLength`, `optimalTourLength`, `xOptApproxRatio`.
  - Closest points to boundary edges and nice point sets in rectangular regions (lines 202–216):
    `rectClosestIndex`, `rectClosestPoint`, `isNiceForRect`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_11264

/-! ### 1. X-opt local optima and tour lengths -/

section TourLengths

/-- A cyclic permutation `σ : Equiv.Perm (Fin n)` is a local optimum of the X-opt tour-untangling
heuristic on `x : Fin n → EuclideanSpace ℝ (Fin 2)` if `x` is injective and every pair of
distinct tour edges is noncrossing. -/
@[expose] def isXOptLocalOptimum {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin n)) : Prop :=
  EuclideanGeometry.IsNoncrossingTour x σ

/-- Definitional unfolding of `isXOptLocalOptimum`. -/
theorem isXOptLocalOptimum_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (σ : Equiv.Perm (Fin n)) :
    isXOptLocalOptimum x σ ↔ EuclideanGeometry.IsNoncrossingTour x σ :=
  Iff.rfl

/-- Characterization of `isXOptLocalOptimum`. -/
@[simp, grind =]
theorem isXOptLocalOptimum_iff {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin n)} :
    isXOptLocalOptimum x σ ↔ EuclideanGeometry.IsNoncrossingTour x σ :=
  Iff.rfl

/-- The worst (supremum) Euclidean length among all X-opt local optima (noncrossing Hamiltonian
tours) on `x : Fin n → EuclideanSpace ℝ (Fin 2)` (defaulting to `0` when no noncrossing tour
exists). -/
@[expose] noncomputable def worstXOptLength {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  EuclideanGeometry.worstNoncrossingTourLength x

/-- Definitional unfolding of `worstXOptLength`. -/
theorem worstXOptLength_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    worstXOptLength x = EuclideanGeometry.worstNoncrossingTourLength x :=
  rfl

/-- The worst X-opt tour length is always nonnegative. -/
theorem worstXOptLength_nonneg {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ worstXOptLength x :=
  EuclideanGeometry.worstNoncrossingTourLength_nonneg x

/-- Every X-opt local optimum has Euclidean tour length at most `worstXOptLength x`. -/
theorem cycleTourLength_le_worstXOptLength {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} {σ : Equiv.Perm (Fin n)}
    (hσ : isXOptLocalOptimum x σ) :
    ProbabilityTheory.cycleTourLength x σ ≤ worstXOptLength x :=
  EuclideanGeometry.cycleTourLength_le_worstNoncrossingTourLength hσ

/-- Any `n`-point configuration in `[0, 1]^2` has worst X-opt tour length at most `n * √2`. -/
theorem worstXOptLength_le_mul_sqrt_two {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hx : ∀ i, x i ∈ EuclideanSpace.unitCube 2) :
    worstXOptLength x ≤ (n : ℝ) * Real.sqrt 2 :=
  EuclideanGeometry.worstNoncrossingTourLength_le_mul_sqrt_two hx

/-- The minimum Euclidean length of a closed Hamiltonian tour through
`x : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def optimalTourLength {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ProbabilityTheory.euclideanTourLength x

/-- Definitional unfolding of `optimalTourLength`. -/
theorem optimalTourLength_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    optimalTourLength x = ProbabilityTheory.euclideanTourLength x :=
  rfl

/-- The optimal Euclidean tour length is always nonnegative. -/
theorem optimalTourLength_nonneg {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ optimalTourLength x :=
  ProbabilityTheory.euclideanTourLength_nonneg x

/-- The optimal Euclidean tour length is at most the length of any cyclic tour. -/
theorem optimalTourLength_le_cycleTourLength {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) (σ : Equiv.Perm (Fin n)) :
    optimalTourLength x ≤ ProbabilityTheory.cycleTourLength x σ :=
  ProbabilityTheory.euclideanTourLength_le_cycleTourLength x σ

/-- Any injective configuration of `n ≥ 3` points in `ℝ²` has strictly positive optimal Euclidean
tour length. -/
theorem optimalTourLength_pos_of_injective {n : ℕ} (hn : 3 ≤ n)
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x) :
    0 < optimalTourLength x := by
  rw [optimalTourLength_def]
  obtain ⟨σ, hσ⟩ := ProbabilityTheory.exists_perm_euclideanTourLength_eq x
  rw [← hσ, ProbabilityTheory.cycleTourLength_def]
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hnext : (⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = i₁ := by
    ext
    dsimp only [i₀, i₁]
    exact Nat.mod_eq_of_lt (by omega)
  have hne : x (σ i₀) ≠ x (σ i₁) :=
    hx.ne (σ.injective.ne (by simp [i₀, i₁, Fin.ext_iff]))
  refine lt_of_lt_of_le (dist_pos.mpr hne) ?_
  have hterm : dist (x (σ i₀)) (x (σ i₁)) =
      dist (x (σ i₀)) (x (σ ⟨(i₀.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)) := by
    rw [hnext]
  rw [hterm]
  exact Finset.single_le_sum
    (f := fun i : Fin n ↦ dist (x (σ i)) (x (σ ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩)))
    (fun _ _ ↦ dist_nonneg) (Finset.mem_univ i₀)

end TourLengths

/-! ### 2. X-opt approximation ratio -/

section ApproxRatio

/-- The worst-case X-opt approximation ratio `worstXOptLength x / optimalTourLength x` on
`x : Fin n → EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def xOptApproxRatio {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  worstXOptLength x / optimalTourLength x

/-- Definitional unfolding of `xOptApproxRatio`. -/
theorem xOptApproxRatio_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    xOptApproxRatio x = worstXOptLength x / optimalTourLength x :=
  rfl

/-- The X-opt approximation ratio is always nonnegative. -/
theorem xOptApproxRatio_nonneg {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ xOptApproxRatio x :=
  div_nonneg (worstXOptLength_nonneg x) (optimalTourLength_nonneg x)

/-- Whenever `optimalTourLength x > 0` and `x` admits at least one X-opt local optimum, the X-opt
approximation ratio is at least `1`. -/
theorem one_le_xOptApproxRatio {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin n)} (hopt_pos : 0 < optimalTourLength x)
    (hσ : isXOptLocalOptimum x σ) :
    1 ≤ xOptApproxRatio x := by
  rw [xOptApproxRatio_def, one_le_div hopt_pos]
  exact (optimalTourLength_le_cycleTourLength x σ).trans (cycleTourLength_le_worstXOptLength hσ)

/-- Lower bound on `xOptApproxRatio x` from an upper bound `optUB` on `optimalTourLength x`
and an X-opt local optimum `σ` of length at least `wcLB`. -/
theorem xOptApproxRatio_ge_of_witness {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 2)}
    {σ : Equiv.Perm (Fin n)} {wcLB optUB : ℝ}
    (hopt_pos : 0 < optimalTourLength x)
    (hopt_ub : optimalTourLength x ≤ optUB)
    (hσ : isXOptLocalOptimum x σ)
    (hwc_lb : wcLB ≤ ProbabilityTheory.cycleTourLength x σ) :
    wcLB / optUB ≤ xOptApproxRatio x := by
  have hwc : wcLB ≤ worstXOptLength x :=
    hwc_lb.trans (cycleTourLength_le_worstXOptLength hσ)
  have hub_pos : 0 < optUB := hopt_pos.trans_le hopt_ub
  rw [xOptApproxRatio_def]
  exact (div_le_div_of_nonneg_right hwc hub_pos.le).trans
    (div_le_div_of_nonneg_left (worstXOptLength_nonneg x) hopt_pos hopt_ub)

end ApproxRatio

/-! ### 3. Closest points to rectangle edges and nice configurations -/

section NiceConfigurations

/-- Chosen index in `Fin n` minimizing Euclidean distance from `x i` to boundary edge `e`
of an axis-aligned rectangle `R`. -/
noncomputable def rectClosestIndex {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) : Fin n :=
  Classical.choose <|
    Finset.exists_min_image Finset.univ
      (fun i : Fin n ↦ Metric.infDist (x i) (R.edgeSet e))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩

/-- `rectClosestIndex hn R x e` attains the minimum distance to `R.edgeSet e` among all points
in `x`. -/
theorem infDist_rectClosestIndex_le {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) (j : Fin n) :
    Metric.infDist (x (rectClosestIndex hn R x e)) (R.edgeSet e) ≤
      Metric.infDist (x j) (R.edgeSet e) :=
  (Classical.choose_spec <|
    Finset.exists_min_image Finset.univ
      (fun i : Fin n ↦ Metric.infDist (x i) (R.edgeSet e))
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩).2 j (Finset.mem_univ j)

/-- A point in the configuration `x` minimizing Euclidean distance to boundary edge `e` of an
axis-aligned rectangle `R`. -/
@[expose] noncomputable def rectClosestPoint {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) : EuclideanSpace ℝ (Fin 2) :=
  x (rectClosestIndex hn R x e)

/-- Definitional unfolding of `rectClosestPoint`. -/
theorem rectClosestPoint_def {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) :
    rectClosestPoint hn R x e = x (rectClosestIndex hn R x e) :=
  rfl

/-- `rectClosestPoint hn R x e` belongs to the range of `x`. -/
theorem rectClosestPoint_mem_range {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) :
    rectClosestPoint hn R x e ∈ Set.range x :=
  ⟨rectClosestIndex hn R x e, rfl⟩

/-- `rectClosestPoint hn R x e` minimizes distance to `R.edgeSet e` over all points of `x`. -/
theorem infDist_rectClosestPoint_le {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2))
    (e : EuclideanGeometry.RectEdge) (j : Fin n) :
    Metric.infDist (rectClosestPoint hn R x e) (R.edgeSet e) ≤
      Metric.infDist (x j) (R.edgeSet e) :=
  infDist_rectClosestIndex_le hn R x e j

/-- A planar point configuration `x : Fin n → EuclideanSpace ℝ (Fin 2)` is *nice* for an
axis-aligned rectangle `R` if each boundary edge of `R` has a unique closest point in `x` and
these four closest points are pairwise distinct. -/
@[expose] def isNiceForRect {n : ℕ} (R : EuclideanGeometry.PlanarBox)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  R.IsNice x

/-- Definitional unfolding of `isNiceForRect`. -/
theorem isNiceForRect_def {n : ℕ} (R : EuclideanGeometry.PlanarBox)
    (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    isNiceForRect R x ↔ R.IsNice x :=
  Iff.rfl

/-- Characterization of `isNiceForRect`. -/
@[simp, grind =]
theorem isNiceForRect_iff {n : ℕ} {R : EuclideanGeometry.PlanarBox}
    {x : Fin n → EuclideanSpace ℝ (Fin 2)} :
    isNiceForRect R x ↔ R.IsNice x :=
  Iff.rfl

/-- `isNiceForRect R x` holds if and only if each edge `e` has `rectClosestIndex hn R x e` as its
strictly closest point index in `x` and `rectClosestPoint hn R x` is injective across edges. -/
theorem isNiceForRect_iff_unique_and_injective {n : ℕ} (hn : 0 < n)
    (R : EuclideanGeometry.PlanarBox) (x : Fin n → EuclideanSpace ℝ (Fin 2)) :
    isNiceForRect R x ↔
      (∀ e : EuclideanGeometry.RectEdge, ∀ j : Fin n, j ≠ rectClosestIndex hn R x e →
        Metric.infDist (rectClosestPoint hn R x e) (R.edgeSet e) <
          Metric.infDist (x j) (R.edgeSet e)) ∧
      Function.Injective (rectClosestPoint hn R x) := by
  rw [isNiceForRect_def, EuclideanGeometry.PlanarBox.isNice_def]
  constructor
  · rintro ⟨idx, hinj, hmin⟩
    have hidx_eq : ∀ e : EuclideanGeometry.RectEdge, rectClosestIndex hn R x e = idx e := by
      intro e
      by_contra hne
      have hlt := hmin e (rectClosestIndex hn R x e) hne
      have hle := infDist_rectClosestIndex_le hn R x e (idx e)
      linarith
    refine ⟨fun e j hje ↦ ?_, fun e₁ e₂ heq ↦ ?_⟩
    · rw [rectClosestPoint_def, hidx_eq e]
      exact hmin e j (hidx_eq e ▸ hje)
    · rw [rectClosestPoint_def, rectClosestPoint_def, hidx_eq e₁, hidx_eq e₂] at heq
      by_contra he
      have hne_idx : idx e₂ ≠ idx e₁ := hinj.ne (Ne.symm he)
      have hlt := hmin e₁ (idx e₂) hne_idx
      rw [heq] at hlt
      exact lt_irrefl _ hlt
  · rintro ⟨huniq, hinj⟩
    refine ⟨rectClosestIndex hn R x, fun e₁ e₂ heq ↦ hinj ?_, fun e j hje ↦ huniq e j hje⟩
    rw [rectClosestPoint_def, rectClosestPoint_def, heq]

end NiceConfigurations

end Papers.arxiv_2302_11264

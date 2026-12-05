module

public import Papers.arxiv_2302_12703.Classification

import Mathlib.Combinatorics.Hall.Finite

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Herzog, Takayuki Hibi, "Reflexive
   polytopes and discrete polymatroids", arXiv:2302.12703 (v1), https://arxiv.org/abs/2302.12703v1.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_12703/README.md.
-/

/-!
# Reflexive Non-Polymatroid Polytopes and Transversal Chain Polymatroids

Formalizes both examples in Section 2 of `arXiv:2302.12703v1`: a 3-dimensional reflexive lattice
polytope that is not the independence polytope of any discrete polymatroid, and the exact
coincidence between the discrete polymatroid associated to a maximal chain sublattice of
`Finset (Fin d)` and a transversal discrete polymatroid.

## Main declarations

- `Papers.arxiv_2302_12703.exampleAVertices`, `Papers.arxiv_2302_12703.exampleAPolytope`,
  `Papers.arxiv_2302_12703.exampleAFacetSet`,
  `Papers.arxiv_2302_12703.exampleAPolytope_eq_facetSet`,
  `Papers.arxiv_2302_12703.isFacet_exampleAPolytope_iff`,
  `Papers.arxiv_2302_12703.isReflexivePolytope_shifted_exampleAPolytope`,
  `Papers.arxiv_2302_12703.isReflexiveUpToShift_exampleAPolytope`, and
  `Papers.arxiv_2302_12703.not_exists_discretePolymatroid_exampleAPolytope`: 3-dimensional
  shift-reflexive lattice polytope, its 6 facets, and its maximal integer points `(0, 3, 0)` and
  `(1, 2, 1)` having unequal coordinate sums `3 < 4`, precluding any discrete polymatroid
  presentation.
- `Papers.arxiv_2302_12703.transversalPolymatroid`,
  `Papers.arxiv_2302_12703.mem_transversalPolymatroid_iff_hall`,
  `Papers.arxiv_2302_12703.mem_transversalPolymatroid_iff_le_sum`, and
  `Papers.arxiv_2302_12703.isDiscretePolymatroid_transversalPolymatroid`: transversal discrete
  polymatroids, Hall's marriage characterization, base-sum domination equivalence, and ground rank
  formula.
- `Papers.arxiv_2302_12703.chainSublattice`, `Papers.arxiv_2302_12703.chainTransversalFamily`,
  `Papers.arxiv_2302_12703.groundRank_ofSublattice_chainSublattice`,
  `Papers.arxiv_2302_12703.groundRank_transversal_chainTransversalFamily`, and
  `Papers.arxiv_2302_12703.ofSublattice_chainSublattice_eq_transversal`: equality of the chain
  sublattice polymatroid and the transversal polymatroid presented by
  `{[d], [d], [d - 1], ..., [2], [1]}`.

## Source correspondence

- `main.tex` (`arXiv:2302.12703v1`, Section 2, Example
   at lines 370–379 and Example  at lines 381–402), together
  with J. Herzog and T. Hibi, *Discrete polymatroids*, J. Algebraic Combin. 16 (2002), 239–268
  (Theorem 2.3 and p. 267).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_12703

open Set Finset Function
open scoped Pointwise RealInnerProductSpace

private lemma convex_combo4 {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E}
    (hS : Convex ℝ S) {p₀ p₁ p₂ p₃ : E} (hp₀ : p₀ ∈ S) (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hp₃ : p₃ ∈ S) {w₀ w₁ w₂ w₃ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw₃ : 0 ≤ w₃) (hsum : w₀ + w₁ + w₂ + w₃ = 1) :
    w₀ • p₀ + w₁ • p₁ + w₂ • p₂ + w₃ • p₃ ∈ S := by
  let p : Fin 4 → E := ![p₀, p₁, p₂, p₃]
  let w : Fin 4 → ℝ := ![w₀, w₁, w₂, w₃]
  have hmem := hS.sum_mem (t := Finset.univ) (w := w) (z := p)
    (fun i _ ↦ by fin_cases i <;> assumption)
    (by simp [w, Fin.sum_univ_four, hsum])
    (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [p, w, Fin.sum_univ_four, add_assoc] using hmem

/-! ### 1. A reflexive lattice polytope not arising from a discrete polymatroid -/

section ExampleA

/-- Vertices of the 3-dimensional lattice polytope `exampleAPolytope`. -/
def exampleAVertices : Finset (Fin 3 → ℤ) :=
  {![0, 0, 0], ![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![3, 0, 1], ![1, 0, 3], ![1, 2, 1]}

/-- The 3-dimensional lattice polytope defined as the convex hull of `exampleAVertices`. -/
noncomputable def exampleAPolytope : Set (EuclideanSpace ℝ (Fin 3)) :=
  AlgebraicGeometry.latticePolytope exampleAVertices

/-- Definitional unfolding of `exampleAPolytope`. -/
theorem exampleAPolytope_def :
    exampleAPolytope = AlgebraicGeometry.latticePolytope exampleAVertices := by rfl

/-- Facet H-representation `{x ∈ ℝ³ | x_i ≥ 0, x₀ + x₁ ≤ 3, x₁ + x₂ ≤ 3, x₀ + x₁ + x₂ ≤ 4}`. -/
def exampleAFacetSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 ≤ 3 ∧ x 1 + x 2 ≤ 3 ∧ x 0 + x 1 + x 2 ≤ 4}

/-- Membership characterization for `exampleAFacetSet`. -/
@[simp, grind =] theorem mem_exampleAFacetSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ exampleAFacetSet ↔
      (∀ i : Fin 3, 0 ≤ x i) ∧ x 0 + x 1 ≤ 3 ∧ x 1 + x 2 ≤ 3 ∧ x 0 + x 1 + x 2 ≤ 4 := by rfl

private lemma base2d_mem_exampleAPolytope {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hab4 : a + b ≤ 4) :
    WithLp.toLp 2 ![a, 0, b] ∈ exampleAPolytope := by
  have hconv := AlgebraicGeometry.convex_latticePolytope exampleAVertices
  have hv0 : AlgebraicGeometry.intToEuclidean 3 ![0, 0, 0] ∈ exampleAPolytope :=
    AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
  have hv300 : AlgebraicGeometry.intToEuclidean 3 ![3, 0, 0] ∈ exampleAPolytope :=
    AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
  have hv003 : AlgebraicGeometry.intToEuclidean 3 ![0, 0, 3] ∈ exampleAPolytope :=
    AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
  have hv301 : AlgebraicGeometry.intToEuclidean 3 ![3, 0, 1] ∈ exampleAPolytope :=
    AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
  have hv103 : AlgebraicGeometry.intToEuclidean 3 ![1, 0, 3] ∈ exampleAPolytope :=
    AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
  by_cases hab3 : a + b ≤ 3
  · have hsum : (1 - (a + b) / 3) + (a / 3) + (b / 3) + 0 = 1 := by ring
    have hmem := convex_combo4 hconv hv0 hv300 hv003 hv0
      (by linarith) (by positivity) (by positivity) le_rfl hsum
    refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hmem
    fin_cases i <;> simp
  · have hgt3 : 3 < a + b := lt_of_not_ge hab3
    let t : ℝ := a + b - 3
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_le1 : t ≤ 1 := by dsimp [t]; linarith
    let u : ℝ := max 0 (3 - a / t)
    have hu0 : 0 ≤ u := le_max_left _ _
    have hu2 : u ≤ 2 := by
      refine max_le (by norm_num) ?_
      have h1 : 1 ≤ a / t := (one_le_div ht_pos).mpr (by dsimp [t]; linarith)
      linarith
    have hua : t * (3 - u) ≤ a := by
      have h1 : 3 - a / t ≤ u := le_max_right _ _
      have h2 : 3 - u ≤ a / t := by linarith
      exact (le_div_iff₀ ht_pos).mp h2 |> fun h ↦ by linarith
    have hub : t * (1 + u) ≤ b := by
      have hu_le : u ≤ b / t - 1 := by
        refine max_le ?_ ?_
        · rw [le_sub_iff_add_le, zero_add, one_le_div ht_pos]
          dsimp [t]; linarith
        · rw [sub_le_sub_iff]
          have : 4 ≤ a / t + b / t := by
            rw [← add_div, le_div_iff₀ ht_pos]
            dsimp [t]; linarith
          linarith
      have h2 : 1 + u ≤ b / t := by linarith
      exact (le_div_iff₀ ht_pos).mp h2 |> fun h ↦ by linarith
    let w₁ : ℝ := t * (1 - u / 2)
    let w₂ : ℝ := t * (u / 2)
    let w₃ : ℝ := (a - t * (3 - u)) / 3
    let w₄ : ℝ := (b - t * (1 + u)) / 3
    have hsum : w₁ + w₂ + w₃ + w₄ = 1 := by dsimp [w₁, w₂, w₃, w₄, t]; ring
    have hmem := convex_combo4 hconv hv301 hv103 hv300 hv003
      (mul_nonneg ht_pos.le (by linarith)) (mul_nonneg ht_pos.le (by positivity))
      (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num)) hsum
    refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hmem
    dsimp [w₁, w₂, w₃, w₄, t]
    fin_cases i <;> simp <;> ring

/-- Exact H-representation of `exampleAPolytope`. -/
theorem exampleAPolytope_eq_facetSet : exampleAPolytope = exampleAFacetSet := by
  refine Subset.antisymm ?_ ?_
  · have hconv_fac : Convex ℝ exampleAFacetSet := fun x hx y hy a b ha hb hab ↦ by
      rw [mem_exampleAFacetSet_iff] at hx hy ⊢
      refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.1, hy.2.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.2.1, hy.2.2.1]
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith [hx.2.2.2, hy.2.2.2]
    refine convexHull_min (fun p hp ↦ ?_) hconv_fac
    obtain ⟨z, hz, rfl⟩ := hp
    simp only [Finset.mem_coe, exampleAVertices, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, by norm_num⟩
  · intro x hx
    rw [mem_exampleAFacetSet_iff] at hx
    obtain ⟨hx_nn, h01, h12, h012⟩ := hx
    have hx0 := hx_nn 0
    have hx1 := hx_nn 1
    have hx2 := hx_nn 2
    have hconv := AlgebraicGeometry.convex_latticePolytope exampleAVertices
    have hv0 : AlgebraicGeometry.intToEuclidean 3 ![0, 0, 0] ∈ exampleAPolytope :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
    have hv300 : AlgebraicGeometry.intToEuclidean 3 ![3, 0, 0] ∈ exampleAPolytope :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
    have hv030 : AlgebraicGeometry.intToEuclidean 3 ![0, 3, 0] ∈ exampleAPolytope :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
    have hv003 : AlgebraicGeometry.intToEuclidean 3 ![0, 0, 3] ∈ exampleAPolytope :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
    have hv121 : AlgebraicGeometry.intToEuclidean 3 ![1, 2, 1] ∈ exampleAPolytope :=
      AlgebraicGeometry.intToEuclidean_mem_latticePolytope (by simp [exampleAVertices])
    by_cases hsum3 : x 0 + x 1 + x 2 ≤ 3
    · have hsum : (1 - (x 0 + x 1 + x 2) / 3) + x 0 / 3 + x 1 / 3 + x 2 / 3 = 1 := by ring
      have hmem := convex_combo4 hconv hv0 hv300 hv030 hv003
        (by linarith) (by positivity) (by positivity) (by positivity) hsum
      refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hmem
      fin_cases i <;> simp
    · have hgt3 : 3 < x 0 + x 1 + x 2 := lt_of_not_ge hsum3
      let s : ℝ := x 0 + x 1 + x 2 - 3
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_le1 : s ≤ 1 := by dsimp [s]; linarith
      have hsx0 : s ≤ x 0 := by dsimp [s]; linarith
      have hsx2 : s ≤ x 2 := by dsimp [s]; linarith
      by_cases h2s : 2 * s ≤ x 1
      · have hsum : s + (x 0 - s) / 3 + (x 1 - 2 * s) / 3 + (x 2 - s) / 3 = 1 := by
          dsimp [s]; ring
        have hmem := convex_combo4 hconv hv121 hv300 hv030 hv003
          hs_pos.le (div_nonneg (by linarith) (by norm_num))
          (div_nonneg (by linarith) (by norm_num)) (div_nonneg (by linarith) (by norm_num)) hsum
        refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hmem
        fin_cases i <;> simp; ring
      · have hx1_lt : x 1 < 2 * s := lt_of_not_ge h2s
        let c : ℝ := x 1 / 2
        have hc0 : 0 ≤ c := by dsimp [c]; linarith
        have hc_lt1 : c < 1 := by dsimp [c]; linarith
        have h1mc_pos : 0 < 1 - c := by linarith
        let a : ℝ := (x 0 - c) / (1 - c)
        let b : ℝ := (x 2 - c) / (1 - c)
        have hca : c ≤ x 0 := by dsimp [c]; linarith
        have hcb : c ≤ x 2 := by dsimp [c]; linarith
        have hy := base2d_mem_exampleAPolytope (a := a) (b := b)
          (div_nonneg (by linarith) h1mc_pos.le) (div_nonneg (by linarith) h1mc_pos.le)
          ((div_le_iff₀ h1mc_pos).mpr (by dsimp [c]; linarith))
          ((div_le_iff₀ h1mc_pos).mpr (by dsimp [c]; linarith))
          (by dsimp [a, b]; rw [← add_div, div_le_iff₀ h1mc_pos]; dsimp [c]; linarith)
        have hc_seg : (1 - c) • WithLp.toLp 2 ![a, 0, b] +
            c • AlgebraicGeometry.intToEuclidean 3 ![1, 2, 1] ∈
            segment ℝ (WithLp.toLp 2 ![a, 0, b])
              (AlgebraicGeometry.intToEuclidean 3 ![1, 2, 1]) := by
          rw [segment_eq_image]
          exact ⟨c, ⟨hc0, hc_lt1.le⟩, rfl⟩
        have hseg := hconv.segment_subset hy hv121 hc_seg
        refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hseg
        have h2x1 : 2 - x 1 ≠ 0 := by dsimp [s] at hx1_lt; linarith
        dsimp [a, b, c]
        fin_cases i <;> simp <;> field_simp [h2x1] <;> ring

/-- Dual vertices of the `(-1, -1, -1)`-shifted polytope of `exampleAPolytope`. -/
def exampleAPolarVertices : Finset (Fin 3 → ℤ) :=
  {![-1, 0, 0], ![0, -1, 0], ![0, 0, -1], ![1, 1, 0], ![0, 1, 1], ![1, 1, 1]}

private lemma inner_intToEuclidean3 (z : Fin 3 → ℤ) (x : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (AlgebraicGeometry.intToEuclidean 3 z) x =
      (z 0 : ℝ) * x 0 + (z 1 : ℝ) * x 1 + (z 2 : ℝ) * x 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [AlgebraicGeometry.intToEuclidean_apply, mul_comm, add_assoc]

private lemma oneSidedPolar_shifted_exampleAPolytope :
    InnerProductSpace.oneSidedPolar
        (AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ)) +ᵥ exampleAPolytope) =
      AlgebraicGeometry.latticePolytope exampleAPolarVertices := by
  let v : EuclideanSpace ℝ (Fin 3) := AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ))
  change InnerProductSpace.oneSidedPolar (v +ᵥ exampleAPolytope) =
    AlgebraicGeometry.latticePolytope exampleAPolarVertices
  have hv_apply : ∀ i : Fin 3, v i = -1 := fun i ↦ by simp [v]
  have hpol_eq : InnerProductSpace.oneSidedPolar
      (AlgebraicGeometry.latticePolytope exampleAPolarVertices) = v +ᵥ exampleAPolytope := by
    ext x
    rw [AlgebraicGeometry.latticePolytope_def, InnerProductSpace.oneSidedPolar_convexHull,
      InnerProductSpace.mem_oneSidedPolar, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
      exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff]
    constructor
    · intro hx
      have hp0 := hx _ ⟨![-1, 0, 0], by simp [exampleAPolarVertices], rfl⟩
      have hp1 := hx _ ⟨![0, -1, 0], by simp [exampleAPolarVertices], rfl⟩
      have hp2 := hx _ ⟨![0, 0, -1], by simp [exampleAPolarVertices], rfl⟩
      have hp01 := hx _ ⟨![1, 1, 0], by simp [exampleAPolarVertices], rfl⟩
      have hp12 := hx _ ⟨![0, 1, 1], by simp [exampleAPolarVertices], rfl⟩
      have hp012 := hx _ ⟨![1, 1, 1], by simp [exampleAPolarVertices], rfl⟩
      rw [inner_intToEuclidean3] at hp0 hp1 hp2 hp01 hp12 hp012
      norm_num at hp0 hp1 hp2 hp01 hp12 hp012
      refine ⟨fun i ↦ by fin_cases i <;> simp [PiLp.add_apply, hv_apply] <;> linarith,
        by simp [PiLp.add_apply, hv_apply]; linarith,
        by simp [PiLp.add_apply, hv_apply]; linarith,
        by simp [PiLp.add_apply, hv_apply]; linarith⟩
    · rintro ⟨hnn, h01, h12, h012⟩ _ ⟨z, hz, rfl⟩
      simp only [Finset.mem_coe, exampleAPolarVertices, Finset.mem_insert,
        Finset.mem_singleton] at hz
      have hx0 : 0 ≤ (-v + x) 0 := hnn 0
      have hx1 : 0 ≤ (-v + x) 1 := hnn 1
      have hx2 : 0 ≤ (-v + x) 2 := hnn 2
      simp only [PiLp.add_apply, PiLp.neg_apply, hv_apply, neg_neg] at hx0 hx1 hx2 h01 h12 h012
      rw [inner_intToEuclidean3]
      rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> linarith
  have h0T : (0 : EuclideanSpace ℝ (Fin 3)) ∈
      AlgebraicGeometry.latticePolytope exampleAPolarVertices := by
    have hconv := AlgebraicGeometry.convex_latticePolytope exampleAPolarVertices
    have ha1 := AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (S := exampleAPolarVertices) (v := ![-1, 0, 0]) (by simp [exampleAPolarVertices])
    have ha2 := AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (S := exampleAPolarVertices) (v := ![0, -1, 0]) (by simp [exampleAPolarVertices])
    have ha3 := AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (S := exampleAPolarVertices) (v := ![0, 0, -1]) (by simp [exampleAPolarVertices])
    have ha4 := AlgebraicGeometry.intToEuclidean_mem_latticePolytope
      (S := exampleAPolarVertices) (v := ![1, 1, 1]) (by simp [exampleAPolarVertices])
    have hmem := convex_combo4 hconv ha1 ha2 ha3 ha4
      (w₀ := (1 : ℝ) / 4) (w₁ := 1 / 4) (w₂ := 1 / 4) (w₃ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    refine Set.mem_of_eq_of_mem (PiLp.ext fun i ↦ ?_) hmem
    fin_cases i <;> simp
  rw [← hpol_eq]
  exact InnerProductSpace.oneSidedPolar_oneSidedPolar_of_isClosed_of_convex
    (AlgebraicGeometry.isClosed_latticePolytope exampleAPolarVertices)
    (AlgebraicGeometry.convex_latticePolytope exampleAPolarVertices) h0T

/-- Shifting `exampleAPolytope` by `(-1, -1, -1)` gives a centered reflexive polytope. -/
theorem isReflexivePolytope_shifted_exampleAPolytope :
    AlgebraicGeometry.IsReflexivePolytope
      (AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ)) +ᵥ exampleAPolytope) := by
  let v₀ : Fin 3 → ℤ := fun _ ↦ -1
  let v : EuclideanSpace ℝ (Fin 3) := AlgebraicGeometry.intToEuclidean 3 v₀
  change AlgebraicGeometry.IsReflexivePolytope (v +ᵥ exampleAPolytope)
  have hv_apply : ∀ i : Fin 3, v i = -1 := fun i ↦ by simp [v, v₀]
  have hlat : AlgebraicGeometry.IsLatticePolytope (v +ᵥ exampleAPolytope) := by
    refine ⟨exampleAVertices.image (v₀ + ·), ?_⟩
    rw [AlgebraicGeometry.latticePolytope_def, Finset.coe_image, exampleAPolytope,
      AlgebraicGeometry.latticePolytope_def, ← convexHull_vadd]
    congr 1
    ext x
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Set.mem_image, Finset.mem_coe]
    refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, hz_eq⟩
      refine ⟨v₀ + z, ⟨z, hz, rfl⟩, ?_⟩
      rw [map_add, hz_eq]
      dsimp only [v]
      abel
    · rintro ⟨w, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨z, hz, ?_⟩
      rw [map_add]
      dsimp only [v]
      abel
  have h1_int : (-v) ∈ interior exampleAPolytope := by
    let U : Set (EuclideanSpace ℝ (Fin 3)) :=
      (⋂ i : Fin 3, {y | 0 < y i}) ∩ {y | y 0 + y 1 < 3} ∩
        {y | y 1 + y 2 < 3} ∩ {y | y 0 + y 1 + y 2 < 4}
    have hU_open : IsOpen U :=
      (((isOpen_iInter_of_finite fun i ↦
          isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
          continuous_const)).inter
        (isOpen_lt ((PiLp.continuous_apply 2 _ 1).add (PiLp.continuous_apply 2 _ 2))
          continuous_const)).inter
        (isOpen_lt (((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)).add
          (PiLp.continuous_apply 2 _ 2)) continuous_const)
    have hU_sub : U ⊆ exampleAPolytope := fun y hy ↦ by
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff]
      refine ⟨fun i ↦ ((Set.mem_iInter.mp hy.1.1.1) i).le, hy.1.1.2.le, hy.1.2.le, hy.2.le⟩
    have hmemU : (-v) ∈ U := ⟨⟨⟨Set.mem_iInter.mpr fun i ↦ by simp [hv_apply],
      by simp [hv_apply]; norm_num⟩, by simp [hv_apply]; norm_num⟩, by simp [hv_apply]; norm_num⟩
    exact interior_maximal hU_sub hU_open hmemU
  have h0_int : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior (v +ᵥ exampleAPolytope) := by
    have himg : (Homeomorph.addLeft v) '' interior exampleAPolytope =
        interior ((Homeomorph.addLeft v) '' exampleAPolytope) :=
      (Homeomorph.addLeft v).image_interior _
    have hset : (Homeomorph.addLeft v) '' exampleAPolytope = v +ᵥ exampleAPolytope := by
      ext x
      exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩, fun ⟨y, hy, hyx⟩ ↦ ⟨y, hy, hyx⟩⟩
    rw [hset] at himg
    rw [← himg]
    exact ⟨-v, h1_int, by simp⟩
  have hpol_lat : AlgebraicGeometry.IsLatticePolytope
      (InnerProductSpace.oneSidedPolar (v +ᵥ exampleAPolytope)) :=
    ⟨exampleAPolarVertices, oneSidedPolar_shifted_exampleAPolytope⟩
  refine ⟨hlat, h0_int, ?_⟩
  rw [AlgebraicGeometry.batyrevPolar_eq_neg_oneSidedPolar]
  obtain ⟨S', hS'⟩ := hpol_lat
  refine ⟨S'.image Neg.neg, ?_⟩
  rw [hS', AlgebraicGeometry.latticePolytope_def, AlgebraicGeometry.latticePolytope_def,
    Finset.coe_image]
  have himg : AlgebraicGeometry.intToEuclidean 3 '' (Neg.neg '' (S' : Set (Fin 3 → ℤ))) =
      -(AlgebraicGeometry.intToEuclidean 3 '' (S' : Set (Fin 3 → ℤ))) := by
    ext y; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨fun ⟨w, ⟨z, hz, hw⟩, hy⟩ ↦ ⟨z, hz, by rw [← hy, ← hw, map_neg, neg_neg]⟩,
      fun ⟨z, hz, hy⟩ ↦ ⟨-z, ⟨z, hz, rfl⟩, by rw [map_neg, hy, neg_neg]⟩⟩
  rw [himg]
  simpa [Set.image_neg_eq_neg] using AffineMap.image_convexHull
    (f := (-LinearMap.id : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _).toAffineMap)
    (AlgebraicGeometry.intToEuclidean 3 '' (S' : Set (Fin 3 → ℤ)))

/-- `exampleAPolytope` is a full-dimensional lattice polytope reflexive up to parallel shift. -/
theorem isReflexiveUpToShift_exampleAPolytope : IsReflexiveUpToShift exampleAPolytope := by
  let v : EuclideanSpace ℝ (Fin 3) := AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ))
  have hrefl : AlgebraicGeometry.IsReflexivePolytope (v +ᵥ exampleAPolytope) :=
    isReflexivePolytope_shifted_exampleAPolytope
  have hfull_v : Convex.IsFullDimensional (v +ᵥ exampleAPolytope) :=
    (isReflexivePolytope_iff_oneSidedPolar _).mp hrefl |>.2.1
  have hfull : Convex.IsFullDimensional exampleAPolytope := by
    rw [Convex.isFullDimensional_iff]
    let e := AffineEquiv.vaddConst ℝ (-v)
    have heimg : (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) ''
        (v +ᵥ exampleAPolytope) = exampleAPolytope := by
      ext x
      constructor
      · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
        have hweq : e (v +ᵥ y) = y := by
          change (v + y) + (-v) = y
          abel
        rwa [hweq]
      · intro hx
        refine ⟨v + x, ⟨x, hx, rfl⟩, ?_⟩
        change (v + x) + (-v) = x
        abel
    rw [← show e.toAffineMap '' (v +ᵥ exampleAPolytope) = exampleAPolytope from heimg,
      ← AffineSubspace.map_span, Convex.isFullDimensional_iff.mp hfull_v]
    exact AffineSubspace.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦
      ⟨e.symm x, trivial, e.apply_symm_apply x⟩⟩
  exact isReflexiveUpToShift_iff.mpr
    ⟨⟨exampleAVertices, rfl⟩, hfull, v, hrefl⟩

private lemma linearIndependent_vsub_intToEuclidean3 (p₀ p₁ p₂ : Fin 3 → ℤ)
    (h : ∀ a b : ℝ,
      a * ((p₁ 0 - p₀ 0 : ℤ) : ℝ) + b * ((p₂ 0 - p₀ 0 : ℤ) : ℝ) = 0 →
      a * ((p₁ 1 - p₀ 1 : ℤ) : ℝ) + b * ((p₂ 1 - p₀ 1 : ℤ) : ℝ) = 0 →
      a * ((p₁ 2 - p₀ 2 : ℤ) : ℝ) + b * ((p₂ 2 - p₀ 2 : ℤ) : ℝ) = 0 →
      a = 0 ∧ b = 0) :
    LinearIndependent ℝ
      ![AlgebraicGeometry.intToEuclidean 3 p₁ - AlgebraicGeometry.intToEuclidean 3 p₀,
        AlgebraicGeometry.intToEuclidean 3 p₂ - AlgebraicGeometry.intToEuclidean 3 p₀] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_two] at hg
  have hcoord (k : Fin 3) :
      g 0 * ((p₁ k - p₀ k : ℤ) : ℝ) + g 1 * ((p₂ k - p₀ k : ℤ) : ℝ) = 0 := by
    push_cast
    simpa [AlgebraicGeometry.intToEuclidean_apply] using
      congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x k) hg
  obtain ⟨h0, h1⟩ := h (g 0) (g 1) (hcoord 0) (hcoord 1) (hcoord 2)
  fin_cases i <;> assumption

private lemma isFacet_exampleAPolytope_of_normal (z : Fin 3 → ℤ) (hz0 : z ≠ 0) (c : ℝ)
    {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ x (AlgebraicGeometry.intToEuclidean 3 z) = c ↔ P x)
    (hmax : ∀ x ∈ exampleAPolytope, inner ℝ x (AlgebraicGeometry.intToEuclidean 3 z) ≤ c)
    (p₀ p₁ p₂ : Fin 3 → ℤ)
    (hp₀ : p₀ ∈ exampleAVertices) (hp₁ : p₁ ∈ exampleAVertices) (hp₂ : p₂ ∈ exampleAVertices)
    (hPp₀ : P (AlgebraicGeometry.intToEuclidean 3 p₀))
    (hPp₁ : P (AlgebraicGeometry.intToEuclidean 3 p₁))
    (hPp₂ : P (AlgebraicGeometry.intToEuclidean 3 p₂))
    (hlin : LinearIndependent ℝ
      ![AlgebraicGeometry.intToEuclidean 3 p₁ - AlgebraicGeometry.intToEuclidean 3 p₀,
        AlgebraicGeometry.intToEuclidean 3 p₂ - AlgebraicGeometry.intToEuclidean 3 p₀]) :
    Convex.IsFacet exampleAPolytope {x ∈ exampleAPolytope | P x} := by
  let u := AlgebraicGeometry.intToEuclidean 3 z
  let F : Set (EuclideanSpace ℝ (Fin 3)) := {x ∈ exampleAPolytope | P x}
  have hv₀ : AlgebraicGeometry.intToEuclidean 3 p₀ ∈ F :=
    ⟨AlgebraicGeometry.intToEuclidean_mem_latticePolytope hp₀, hPp₀⟩
  have hv₁ : AlgebraicGeometry.intToEuclidean 3 p₁ ∈ F :=
    ⟨AlgebraicGeometry.intToEuclidean_mem_latticePolytope hp₁, hPp₁⟩
  have hv₂ : AlgebraicGeometry.intToEuclidean 3 p₂ ∈ F :=
    ⟨AlgebraicGeometry.intToEuclidean_mem_latticePolytope hp₂, hPp₂⟩
  have hF_eq : F = Convex.supportFaceSet exampleAPolytope u := by
    ext x
    rw [Convex.mem_supportFaceSet_iff, Set.mem_sep_iff, ← hP]
    refine and_congr_right fun hx ↦ ⟨fun hxc y hy ↦ hxc ▸ hmax y hy, fun hle ↦ ?_⟩
    exact le_antisymm (hmax x hx)
      (((hP _).mpr hPp₀) ▸ hle _ (AlgebraicGeometry.intToEuclidean_mem_latticePolytope hp₀))
  rw [Convex.isFacet_iff_finrank_vectorSpan]
  have hface : Convex.IsFace exampleAPolytope F := by
    rw [hF_eq]; exact Convex.isFace_supportFaceSet _ _
  have hfull : Convex.IsFullDimensional exampleAPolytope :=
    (isReflexiveUpToShift_iff.mp isReflexiveUpToShift_exampleAPolytope).2.1
  have hdimP : Module.finrank ℝ (vectorSpan ℝ exampleAPolytope) = 3 := by
    rw [← direction_affineSpan, Convex.isFullDimensional_iff.mp hfull,
      AffineSubspace.direction_top, finrank_top, finrank_euclideanSpace_fin]
  have hu0 : u ≠ 0 := by simpa [u] using hz0
  have hle_orth : vectorSpan ℝ F ≤ (Submodule.span ℝ {u})ᗮ := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only
    rw [hF_eq, Convex.mem_supportFaceSet_iff] at hx hy
    have hxy : ⟪u, x⟫ = ⟪u, y⟫ := by
      simpa [real_inner_comm] using le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, vsub_eq_sub,
      inner_sub_right, hxy, sub_self]
  have hdim_orth := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u})
  rw [finrank_span_singleton hu0, finrank_euclideanSpace_fin] at hdim_orth
  have hdim_le : Module.finrank ℝ (vectorSpan ℝ F) ≤ 2 := by
    have hmono := Submodule.finrank_mono hle_orth
    omega
  let d₁ := AlgebraicGeometry.intToEuclidean 3 p₁ - AlgebraicGeometry.intToEuclidean 3 p₀
  let d₂ := AlgebraicGeometry.intToEuclidean 3 p₂ - AlgebraicGeometry.intToEuclidean 3 p₀
  have hspan_le : Submodule.span ℝ (Set.range ![d₁, d₂]) ≤ vectorSpan ℝ F := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact vsub_mem_vectorSpan ℝ hv₁ hv₀
    · exact vsub_mem_vectorSpan ℝ hv₂ hv₀
  have hdim_ge : 2 ≤ Module.finrank ℝ (vectorSpan ℝ F) := by
    have hmono := Submodule.finrank_mono hspan_le
    rw [finrank_span_eq_card hlin, Fintype.card_fin] at hmono
    exact hmono
  refine ⟨hface, ⟨_, hv₀⟩, ?_⟩
  change Module.finrank ℝ (vectorSpan ℝ F) + 1 = Module.finrank ℝ (vectorSpan ℝ exampleAPolytope)
  omega

private lemma eq_sep_of_vadd_eq_dualFace {F : Set (EuclideanSpace ℝ (Fin 3))}
    (z : Fin 3 → ℤ)
    (hFv : (AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ)) +ᵥ F) =
      Convex.dualFace
        (AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ)) +ᵥ exampleAPolytope)
        {AlgebraicGeometry.intToEuclidean 3 z})
    {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ x : EuclideanSpace ℝ (Fin 3),
      inner ℝ (AlgebraicGeometry.intToEuclidean 3 z)
        (AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ)) +ᵥ x) = 1 ↔ P x) :
    F = {x ∈ exampleAPolytope | P x} := by
  ext x
  rw [← Set.vadd_mem_vadd_set_iff (a := AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ))),
    hFv, Convex.mem_dualFace_iff, Set.vadd_mem_vadd_set_iff]
  simp only [Set.mem_singleton_iff, forall_eq, Set.mem_sep_iff, hP]

/-- Exact 6-facet characterization of `exampleAPolytope`: its facets are the three coordinate
hyperplanes `x_i = 0` together with `x₀ + x₁ = 3`, `x₁ + x₂ = 3`, and `x₀ + x₁ + x₂ = 4`. -/
theorem isFacet_exampleAPolytope_iff {F : Set (EuclideanSpace ℝ (Fin 3))} :
    Convex.IsFacet exampleAPolytope F ↔
      F = {x ∈ exampleAPolytope | x 0 = 0} ∨
      F = {x ∈ exampleAPolytope | x 1 = 0} ∨
      F = {x ∈ exampleAPolytope | x 2 = 0} ∨
      F = {x ∈ exampleAPolytope | x 0 + x 1 = 3} ∨
      F = {x ∈ exampleAPolytope | x 1 + x 2 = 3} ∨
      F = {x ∈ exampleAPolytope | x 0 + x 1 + x 2 = 4} := by
  constructor
  · intro hF
    let v : EuclideanSpace ℝ (Fin 3) := AlgebraicGeometry.intToEuclidean 3 (fun _ ↦ (-1 : ℤ))
    let Q : Set (EuclideanSpace ℝ (Fin 3)) := v +ᵥ exampleAPolytope
    have hrefl := isReflexivePolytope_shifted_exampleAPolytope
    have hpoly : Convex.IsPolytope Q :=
      (isLatticePolytope_iff_isPolytope_extremePoints Q).mp hrefl.isLatticePolytope |>.1
    have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior Q := hrefl.zero_mem_interior
    have hFv : Convex.IsFacet Q (v +ᵥ F) := (Convex.isFacet_vadd v exampleAPolytope F).mpr hF
    obtain ⟨w, hw_ext, hdual_eq⟩ :=
      Convex.exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hpoly h0 hFv
    rw [oneSidedPolar_shifted_exampleAPolytope, AlgebraicGeometry.latticePolytope_def] at hw_ext
    obtain ⟨z, hz_mem, rfl⟩ := extremePoints_convexHull_subset hw_ext
    have hFv_eq : v +ᵥ F = Convex.dualFace Q {AlgebraicGeometry.intToEuclidean 3 z} := by
      have hdd := Convex.dualFace_dualFace_of_zero_mem_interior hpoly h0 hFv.isFace
      rw [hdual_eq] at hdd
      exact hdd.symm
    simp only [Finset.mem_coe, exampleAPolarVertices, Finset.mem_insert,
      Finset.mem_singleton] at hz_mem
    rcases hz_mem with rfl | rfl | rfl | rfl | rfl | rfl
    · refine Or.inl (eq_sep_of_vadd_eq_dualFace ![-1, 0, 0] hFv_eq fun x ↦ ?_)
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      simp
    · refine Or.inr (Or.inl (eq_sep_of_vadd_eq_dualFace ![0, -1, 0] hFv_eq fun x ↦ ?_))
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      simp
    · refine Or.inr (Or.inr (Or.inl (eq_sep_of_vadd_eq_dualFace ![0, 0, -1] hFv_eq fun x ↦ ?_)))
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      simp
    · refine Or.inr (Or.inr (Or.inr (Or.inl
        (eq_sep_of_vadd_eq_dualFace ![1, 1, 0] hFv_eq fun x ↦ ?_))))
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      norm_num; constructor <;> intro h <;> linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (eq_sep_of_vadd_eq_dualFace ![0, 1, 1] hFv_eq fun x ↦ ?_)))))
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      norm_num; constructor <;> intro h <;> linarith
    · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (eq_sep_of_vadd_eq_dualFace ![1, 1, 1] hFv_eq fun x ↦ ?_)))))
      rw [vadd_eq_add, inner_add_right, inner_intToEuclidean3, inner_intToEuclidean3]
      norm_num; constructor <;> intro h <;> linarith
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · refine isFacet_exampleAPolytope_of_normal ![-1, 0, 0] (by decide) 0
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![0, 0, 0] ![0, 3, 0] ![0, 0, 3]
        (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      have hx0 := hx.1 0
      simp; linarith
    · refine isFacet_exampleAPolytope_of_normal ![0, -1, 0] (by decide) 0
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![0, 0, 0] ![3, 0, 0] ![0, 0, 3]
        (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      have hx1 := hx.1 1
      simp; linarith
    · refine isFacet_exampleAPolytope_of_normal ![0, 0, -1] (by decide) 0
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![0, 0, 0] ![3, 0, 0] ![0, 3, 0]
        (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      have hx2 := hx.1 2
      simp; linarith
    · refine isFacet_exampleAPolytope_of_normal ![1, 1, 0] (by decide) 3
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![3, 0, 0] ![0, 3, 0] ![3, 0, 1]
        (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      simp; linarith [hx.2.1]
    · refine isFacet_exampleAPolytope_of_normal ![0, 1, 1] (by decide) 3
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![0, 3, 0] ![0, 0, 3] ![1, 0, 3]
        (by decide) (by decide) (by decide) (by simp) (by simp) (by simp)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      simp; linarith [hx.2.2.1]
    · refine isFacet_exampleAPolytope_of_normal ![1, 1, 1] (by decide) 4
        (fun x ↦ by
          rw [real_inner_comm, inner_intToEuclidean3]; simp)
        (fun x hx ↦ ?_) ![3, 0, 1] ![1, 0, 3] ![1, 2, 1]
        (by decide) (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num)
        (linearIndependent_vsub_intToEuclidean3 _ _ _ fun a b h0 h1 h2 ↦ by
          norm_num at h0 h1 h2; exact ⟨by linarith, by linarith⟩)
      rw [exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hx
      rw [real_inner_comm, inner_intToEuclidean3]
      simp; linarith [hx.2.2.2]

/-- No discrete polymatroid on `Fin 3` has `exampleAPolytope` as its independence polytope: any
such polymatroid would have both `![0, 3, 0]` and `![1, 2, 1]` as maximal bases, contradicting
equal base cardinality `3 = 4`. -/
theorem not_exists_discretePolymatroid_exampleAPolytope :
    ¬ ∃ P : Finset (Fin 3 → ℕ),
      IsDiscretePolymatroid P ∧ independencePolytope P = exampleAPolytope := by
  rintro ⟨P, hP, heq⟩
  have hmemP : ∀ u : Fin 3 → ℕ, u ∈ P ↔ natToEuclidean u ∈ exampleAPolytope := fun u ↦ by
    rw [← heq]
    refine ⟨natToEuclidean_mem_independencePolytope, fun hx ↦ hP.mem_of_forall_sum_le_groundRank
      fun X ↦ ?_⟩
    have hrk := (hP.mem_independencePolytope_iff.mp hx).2 X
    simp only [natToEuclidean_apply] at hrk
    exact_mod_cast hrk
  have hu : ![0, 3, 0] ∈ P := by
    rw [hmemP, exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, by norm_num⟩
  have hv : ![1, 2, 1] ∈ P := by
    rw [hmemP, exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num, by norm_num, by norm_num, by norm_num⟩
  have hu_base : ![0, 3, 0] ∈ discreteBases P := by
    rw [hP.mem_discreteBases_iff_maximal hu]
    intro w hw hle
    funext i
    rw [hmemP, exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hw
    have hw0 : (w 0 : ℝ) + (w 1 : ℝ) ≤ 3 := by simpa [natToEuclidean_apply] using hw.2.1
    have hw2 : (w 1 : ℝ) + (w 2 : ℝ) ≤ 3 := by simpa [natToEuclidean_apply] using hw.2.2.1
    have hw1_ge : 3 ≤ w 1 := hle 1
    have hw0_nat : w 0 + w 1 ≤ 3 := by exact_mod_cast hw0
    have hw2_nat : w 1 + w 2 ≤ 3 := by exact_mod_cast hw2
    fin_cases i <;> simp <;> omega
  have hv_base : ![1, 2, 1] ∈ discreteBases P := by
    rw [hP.mem_discreteBases_iff_maximal hv]
    intro w hw hle
    funext i
    rw [hmemP, exampleAPolytope_eq_facetSet, mem_exampleAFacetSet_iff] at hw
    have hw012 : (w 0 : ℝ) + (w 1 : ℝ) + (w 2 : ℝ) ≤ 4 := by
      simpa [natToEuclidean_apply] using hw.2.2.2
    have hsum_le : w 0 + w 1 + w 2 ≤ 4 := by exact_mod_cast hw012
    have h0 : 1 ≤ w 0 := by simpa using hle 0
    have h1 : 2 ≤ w 1 := by simpa using hle 1
    have h2 : 1 ≤ w 2 := by simpa using hle 2
    fin_cases i <;> simp <;> omega
  have hu_sum := (mem_discreteBases_iff.mp hu_base).2
  have hv_sum := (mem_discreteBases_iff.mp hv_base).2
  simp [Fin.sum_univ_three] at hu_sum hv_sum
  omega

end ExampleA

/-! ### 2. Transversal polymatroids and maximal chain sublattices -/

section ExampleB

/-- The transversal discrete polymatroid presented by a finite family `B : Fin m → Finset (Fin d)`,
consisting of multiplicity vectors of partial selections `f : I → Fin d` (`I ⊆ Fin m`) with
`f j ∈ B j`. -/
noncomputable def transversalPolymatroid {d m : ℕ} (B : Fin m → Finset (Fin d)) :
    Finset (Fin d → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin d ↦ Finset.range (m + 1)).filter fun u ↦
    ∃ (I : Finset (Fin m)) (f : I → Fin d),
      (∀ j : I, f j ∈ B j.1) ∧ ∀ k : Fin d, u k = (I.attach.filter fun j ↦ f j = k).card

/-- Hall's-theorem characterization of membership in `transversalPolymatroid B`. -/
theorem mem_transversalPolymatroid_iff_hall {d m : ℕ} (B : Fin m → Finset (Fin d))
    {u : Fin d → ℕ} :
    u ∈ transversalPolymatroid B ↔
      ∀ X : Finset (Fin d), ∑ k ∈ X, u k ≤
        (Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty).card := by
  classical
  constructor
  · intro hu X
    simp only [transversalPolymatroid, Finset.mem_filter] at hu
    obtain ⟨I, f, hfB, huc⟩ := hu.2
    have hsum : ∑ k ∈ X, u k = (I.attach.filter fun j : I ↦ f j ∈ X).card := by
      calc ∑ k ∈ X, u k = ∑ k ∈ X, (I.attach.filter fun j : I ↦ f j = k).card :=
            Finset.sum_congr rfl fun k _ ↦ huc k
        _ = (I.attach.filter fun j : I ↦ f j ∈ X).card := by
            rw [← Finset.card_biUnion]
            · congr 1; ext j; simp [Finset.mem_biUnion, Finset.mem_filter]
            · intro a _ b _ hab
              rw [Function.onFun, Finset.disjoint_left]
              intro j hja hjb
              simp only [Finset.mem_filter] at hja hjb
              exact hab (hja.2.symm.trans hjb.2)
    rw [hsum]
    refine Finset.card_le_card_of_injOn (fun j : I ↦ j.1)
      (fun j hj ↦ by
        simp only [Finset.mem_coe, Finset.mem_filter] at hj ⊢
        exact ⟨Finset.mem_univ _, ⟨f j, Finset.mem_inter.mpr ⟨hfB j, hj.2⟩⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
  · intro hhall
    have hbound : ∀ i : Fin d, u i < m + 1 := fun i ↦ by
      have hi := hhall {i}
      simp only [Finset.sum_singleton] at hi
      have hc : (Finset.univ.filter fun j : Fin m ↦ (B j ∩ {i}).Nonempty).card ≤ m := by
        simpa using Finset.card_le_univ (Finset.univ.filter fun j : Fin m ↦ (B j ∩ {i}).Nonempty)
      omega
    refine Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (hbound i), ?_⟩
    let ι := Σ k : Fin d, Fin (u k)
    let t : ι → Finset (Fin m) := fun p ↦ Finset.univ.filter fun j : Fin m ↦ p.1 ∈ B j
    have hall_cond : ∀ s : Finset ι, s.card ≤ (s.biUnion t).card := fun s ↦ by
      let X : Finset (Fin d) := s.image Sigma.fst
      have hbi : s.biUnion t = Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, t, X,
          Finset.Nonempty, Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨p, hps, hpB⟩
          exact ⟨p.1, hpB, p, hps, rfl⟩
        · rintro ⟨k, hkB, p, hps, rfl⟩
          exact ⟨p, hps, hkB⟩
      have hcard_s : s.card ≤ ∑ k ∈ X, u k := by
        have hpart : s.card = ∑ k ∈ X, (s.filter fun p : ι ↦ p.1 = k).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext p; simp only [Finset.mem_biUnion, Finset.mem_filter, X, Finset.mem_image]
            exact ⟨fun hp ↦ ⟨p.1, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ ↦ hp⟩
          · intro a _ b _ hab
            rw [Function.onFun, Finset.disjoint_left]
            intro p hpa hpb
            simp only [Finset.mem_filter] at hpa hpb
            exact hab (hpa.2.symm.trans hpb.2)
        rw [hpart]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have hinj : Set.InjOn (fun p : ι ↦ p.2.1)
            ((s.filter fun p : ι ↦ p.1 = k) : Set ι) := by
          rintro ⟨k₁, r₁⟩ hp₁ ⟨k₂, r₂⟩ hp₂ hr
          simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
          rcases hp₁ with ⟨_, rfl⟩
          rcases hp₂ with ⟨_, hk⟩
          cases hk
          congr 1; exact Fin.ext hr
        have hle := Finset.card_le_card_of_injOn (fun p : ι ↦ p.2.1) (t := Finset.range (u k))
          (by
            rintro ⟨k', r⟩ hp
            simp only [Finset.mem_coe, Finset.mem_filter] at hp
            obtain ⟨_, rfl⟩ := hp
            exact Finset.mem_coe.mpr (Finset.mem_range.mpr r.2)) hinj
        simpa using hle
      rw [hbi]
      exact hcard_s.trans (hhall X)
    obtain ⟨g, hg_inj, hg_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall_cond
    let I : Finset (Fin m) := Finset.univ.image g
    let f : I → Fin d := fun j ↦ (Finset.mem_image.mp j.2).choose.1
    have hf_spec : ∀ p : ι,
        f ⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩ = p.1 := fun p ↦ by
      dsimp only [f]
      have hgp :=
        (Finset.mem_image.mp (Finset.mem_image_of_mem g (Finset.mem_univ p))).choose_spec.2
      exact congrArg Sigma.fst (hg_inj hgp)
    refine ⟨I, f, fun j ↦ ?_, fun k ↦ ?_⟩
    · obtain ⟨p, _, hp⟩ := Finset.mem_image.mp j.2
      let j' : I := ⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩
      have hjj' : j = j' := Subtype.ext hp.symm
      rw [hjj', hf_spec p]
      exact (Finset.mem_filter.mp (hg_mem p)).2
    · have hbij : (I.attach.filter fun j ↦ f j = k) =
          (Finset.univ.filter fun p : ι ↦ p.1 = k).image
            (fun p : ι ↦ (⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩ : I)) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_attach, true_and, Finset.mem_image,
          Finset.mem_univ]
        constructor
        · intro hfk
          obtain ⟨p, _, hp⟩ := Finset.mem_image.mp j.2
          have hjj' : j = ⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩ :=
            Subtype.ext hp.symm
          exact ⟨p, by rwa [hjj', hf_spec p] at hfk, hjj'.symm⟩
        · rintro ⟨p, hpk, rfl⟩
          rw [hf_spec p, hpk]
      have hinj_emb : Function.Injective
          (fun p : ι ↦ (⟨g p, Finset.mem_image_of_mem g (Finset.mem_univ p)⟩ : I)) :=
        fun _ _ h ↦ hg_inj (congrArg Subtype.val h)
      rw [hbij, Finset.card_image_of_injective _ hinj_emb]
      have hcard_k : (Finset.univ.filter fun p : ι ↦ p.1 = k).card = u k := by
        have hinj : (fun r : Fin (u k) ↦ (⟨k, r⟩ : ι)).Injective := fun _ _ h ↦ by
          cases h; rfl
        have himg : (Finset.univ : Finset (Fin (u k))).image (fun r : Fin (u k) ↦ (⟨k, r⟩ : ι)) =
            Finset.univ.filter fun p : ι ↦ p.1 = k := by
          ext ⟨k', r'⟩; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          exact ⟨fun ⟨r, hr⟩ ↦ (congrArg Sigma.fst hr).symm, fun h ↦ by
            subst h; exact ⟨r', rfl⟩⟩
        rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]
      exact hcard_k.symm

/-- Base-sum domination characterization of `transversalPolymatroid B`: when every `B j` is
nonempty, `u ∈ transversalPolymatroid B` if and only if `u` is componentwise bounded by a base sum
`∑ j : Fin m, unitVec d (g j)` with `g j ∈ B j` for all `j`. -/
theorem mem_transversalPolymatroid_iff_le_sum {d m : ℕ} {B : Fin m → Finset (Fin d)}
    (hB : ∀ j : Fin m, (B j).Nonempty) {u : Fin d → ℕ} :
    u ∈ transversalPolymatroid B ↔
      ∃ g : Fin m → Fin d, (∀ j : Fin m, g j ∈ B j) ∧
        ∀ k : Fin d, u k ≤ (∑ j : Fin m, unitVec d (g j)) k := by
  classical
  have hsum_card : ∀ (g : Fin m → Fin d) (k : Fin d),
      (∑ j : Fin m, unitVec d (g j)) k = (Finset.univ.filter fun j : Fin m ↦ g j = k).card :=
    fun g k ↦ by
      have happ : (∑ j : Fin m, unitVec d (g j)) k = ∑ j : Fin m, unitVec d (g j) k := by
        induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
        | empty => rfl
        | @insert a s has ih => rw [Finset.sum_insert has, Pi.add_apply, ih, Finset.sum_insert has]
      rw [happ]
      simp_rw [unitVec_apply, eq_comm (a := k), ← Finset.sum_filter, Finset.sum_const,
        smul_eq_mul, mul_one]
  constructor
  · intro hu
    simp only [transversalPolymatroid, Finset.mem_filter] at hu
    obtain ⟨I, f, hfB, huc⟩ := hu.2
    let g : Fin m → Fin d := fun j ↦ if hj : j ∈ I then f ⟨j, hj⟩ else (hB j).choose
    refine ⟨g, fun j ↦ ?_, fun k ↦ ?_⟩
    · dsimp only [g]
      split_ifs with hj
      · exact hfB ⟨j, hj⟩
      · exact (hB j).choose_spec
    · rw [huc k, hsum_card g k]
      refine Finset.card_le_card_of_injOn (fun j : I ↦ j.1)
        (fun j hj ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter] at hj ⊢
          exact ⟨Finset.mem_univ _, by simp [g, j.2, hj.2]⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
  · rintro ⟨g, hg, hle⟩
    rw [mem_transversalPolymatroid_iff_hall]
    intro X
    have hstep1 : ∑ k ∈ X, u k ≤ ∑ k ∈ X, (Finset.univ.filter fun j : Fin m ↦ g j = k).card :=
      Finset.sum_le_sum fun k _ ↦ by rw [← hsum_card g k]; exact hle k
    have hstep2 : ∑ k ∈ X, (Finset.univ.filter fun j : Fin m ↦ g j = k).card =
        (Finset.univ.filter fun j : Fin m ↦ g j ∈ X).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext j; simp [Finset.mem_biUnion, Finset.mem_filter]
      · intro a _ b _ hab
        rw [Function.onFun, Finset.disjoint_left]
        intro j hja hjb
        simp only [Finset.mem_filter] at hja hjb
        exact hab (hja.2.symm.trans hjb.2)
    have hstep3 : (Finset.univ.filter fun j : Fin m ↦ g j ∈ X).card ≤
        (Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty).card :=
      Finset.card_le_card fun j hj ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, g j, Finset.mem_inter.mpr ⟨hg j, (Finset.mem_filter.mp hj).2⟩⟩
    omega

/-- Every transversal polymatroid `transversalPolymatroid B` is a discrete polymatroid with
explicit ground rank `#{j | (B j ∩ X).Nonempty}`. -/
theorem isDiscretePolymatroid_transversalPolymatroid {d m : ℕ} (B : Fin m → Finset (Fin d)) :
    IsDiscretePolymatroid (transversalPolymatroid B) ∧
      ∀ X : Finset (Fin d), groundRank (transversalPolymatroid B) X =
        (Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty).card := by
  let ρf : Finset (Fin d) → ℕ := fun X ↦
    (Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty).card
  let ρ : Set (Fin d) → ℕ := fun X ↦ ρf X.toFinite.toFinset
  have hρ0 : ρ ∅ = 0 := by simp [ρ, ρf]
  have hρ_mono : ∀ ⦃X Y : Set (Fin d)⦄, X ⊆ Y → Y ⊆ Set.univ → ρ X ≤ ρ Y := fun X Y hXY _ ↦ by
    refine Finset.card_le_card fun j hj ↦ ?_
    obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
    obtain ⟨hkB, hkX⟩ := Finset.mem_inter.mp hk
    rw [Set.Finite.mem_toFinset] at hkX
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, k,
      Finset.mem_inter.mpr ⟨hkB, (Set.Finite.mem_toFinset _).mpr (hXY hkX)⟩⟩
  have hρ_submod : ∀ ⦃X Y : Set (Fin d)⦄, X ⊆ Set.univ → Y ⊆ Set.univ →
      ρ (X ∩ Y) + ρ (X ∪ Y) ≤ ρ X + ρ Y := fun X Y _ _ ↦ by
    let XF := X.toFinite.toFinset
    let YF := Y.toFinite.toFinset
    have hIF : (X ∩ Y).toFinite.toFinset = XF ∩ YF := by ext; simp [XF, YF]
    have hUF : (X ∪ Y).toFinite.toFinset = XF ∪ YF := by ext; simp [XF, YF]
    dsimp only [ρ]
    rw [hIF, hUF]
    let SX := Finset.univ.filter fun j : Fin m ↦ (B j ∩ XF).Nonempty
    let SY := Finset.univ.filter fun j : Fin m ↦ (B j ∩ YF).Nonempty
    have h1 : ρf (XF ∩ YF) ≤ (SX ∩ SY).card := by
      refine Finset.card_le_card fun j hj ↦ ?_
      obtain ⟨k, hk⟩ := (Finset.mem_filter.mp hj).2
      obtain ⟨hkB, hkXY⟩ := Finset.mem_inter.mp hk
      obtain ⟨hkX, hkY⟩ := Finset.mem_inter.mp hkXY
      exact Finset.mem_inter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, Finset.mem_inter.mpr ⟨hkB, hkX⟩⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, k, Finset.mem_inter.mpr ⟨hkB, hkY⟩⟩⟩
    have h2 : ρf (XF ∪ YF) = (SX ∪ SY).card := by
      dsimp only [ρf]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.Nonempty, Finset.mem_inter, SX, SY]
      exact ⟨fun ⟨k, hkB, hkXY⟩ ↦ hkXY.imp (fun hx ↦ ⟨k, hkB, hx⟩) (fun hy ↦ ⟨k, hkB, hy⟩),
        fun h ↦ h.elim (fun ⟨k, hkB, hx⟩ ↦ ⟨k, hkB, Or.inl hx⟩)
          (fun ⟨k, hkB, hy⟩ ↦ ⟨k, hkB, Or.inr hy⟩)⟩
    have h3 : (SX ∩ SY).card + (SX ∪ SY).card = ρf XF + ρf YF :=
      Finset.card_inter_add_card_union SX SY
    dsimp only [XF, YF] at h1 h2 h3 ⊢
    omega
  let pm := Polymatroid.ofSetRank Set.univ Set.finite_univ ρ hρ0 hρ_mono hρ_submod
  have hpm_rk : ∀ X : Finset (Fin d), pm.rk (X : Set (Fin d)) =
      (Finset.univ.filter fun j : Fin m ↦ (B j ∩ X).Nonempty).card := fun X ↦ by
    simp only [pm, Polymatroid.ofSetRank_rk, Set.inter_univ, ρ, ρf]
    congr 1; ext j
    have hcoe : ((X : Set (Fin d)).toFinite.toFinset) = X := by ext; simp
    rw [hcoe]
  have heq : ofPolymatroid pm = transversalPolymatroid B := by
    ext u
    rw [mem_ofPolymatroid_iff, Polymatroid.mem_discreteSet_iff, mem_transversalPolymatroid_iff_hall]
    simp only [pm, Polymatroid.ofSetRank_ground]
    refine ⟨fun ⟨_, hu⟩ X ↦ ?_, fun hu ↦ ⟨fun _ he ↦ (he (Set.mem_univ _)).elim, fun X ↦ ?_⟩⟩
    · have hle := hu X
      rw [← hpm_rk]
      exact hle
    · rw [hpm_rk]
      exact hu X
  have hE : pm.E = Set.univ := rfl
  rw [← heq]
  refine ⟨isDiscretePolymatroid_ofPolymatroid pm hE, fun X ↦ ?_⟩
  rw [groundRank_ofPolymatroid pm hE X, hpm_rk X]

/-- The maximal chain sublattice `L = {∅, {d - 1}, {d - 2, d - 1}, ..., Finset.univ}` of
`Finset (Fin d)`. -/
def chainSublattice (d : ℕ) : Sublattice (Finset (Fin d)) where
  carrier := {A | A = ∅ ∨ ∃ i : Fin d, A = Finset.univ.filter fun k : Fin d ↦ i ≤ k}
  supClosed' := by
    rintro A (rfl | ⟨i, rfl⟩) B (rfl | ⟨j, rfl⟩)
    · left; simp
    · right; exact ⟨j, by simp⟩
    · right; exact ⟨i, by simp⟩
    · right; refine ⟨min i j, ?_⟩
      ext k; simp [min_le_iff]
  infClosed' := by
    rintro A (rfl | ⟨i, rfl⟩) B (rfl | ⟨j, rfl⟩)
    · left; simp
    · left; simp
    · left; simp
    · right; refine ⟨max i j, ?_⟩
      ext k; simp [max_le_iff]

/-- Membership characterization for `chainSublattice d`. -/
@[simp, grind =] theorem mem_chainSublattice_iff {d : ℕ} {A : Finset (Fin d)} :
    A ∈ chainSublattice d ↔
      A = ∅ ∨ ∃ i : Fin d, A = Finset.univ.filter fun k : Fin d ↦ i ≤ k := by rfl

/-- `chainSublattice d` is a bounded sublattice whenever `0 < d`. -/
theorem isBoundedSublattice_chainSublattice (d : ℕ) [NeZero d] :
    IsBoundedSublattice (chainSublattice d) := by
  rw [isBoundedSublattice_iff]
  refine ⟨mem_chainSublattice_iff.mpr (Or.inl rfl),
    mem_chainSublattice_iff.mpr (Or.inr ⟨⟨0, NeZero.pos d⟩, ?_⟩)⟩
  ext k; simp

/-- The transversal presentation `B = {Finset.univ, Finset.univ, {0..d - 2}, ..., {0}}` of `d + 1`
subsets of `Fin d`. -/
def chainTransversalFamily (d : ℕ) : Fin (d + 1) → Finset (Fin d)
  | ⟨0, _⟩ => Finset.univ
  | ⟨j + 1, _⟩ => Finset.univ.filter fun k : Fin d ↦ k.1 ≤ d - 1 - j

/-- Every member of `chainTransversalFamily d` is nonempty when `0 < d`. -/
theorem nonempty_chainTransversalFamily (d : ℕ) [NeZero d] (j : Fin (d + 1)) :
    (chainTransversalFamily d j).Nonempty := by
  rcases j with ⟨_ | j, hj⟩
  · exact ⟨⟨0, NeZero.pos d⟩, Finset.mem_univ _⟩
  · exact ⟨⟨0, NeZero.pos d⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _⟩⟩

/-- Ground rank of `ofSublattice (chainSublattice d)` on a nonempty subset `X` equals
`d - (X.min' hXne).1 + 1` (`d + 2 - i` in 1-based indexing `i = min X`). -/
theorem groundRank_ofSublattice_chainSublattice (d : ℕ) [NeZero d] {X : Finset (Fin d)}
    (hXne : X.Nonempty) :
    groundRank (ofSublattice (chainSublattice d) (isBoundedSublattice_chainSublattice d)) X =
      d - (X.min' hXne).1 + 1 := by
  rw [groundRank_ofSublattice]
  let i₀ : Fin d := X.min' hXne
  have hi₀_mem : i₀ ∈ X := Finset.min'_mem X hXne
  have hi₀_le : ∀ k ∈ X, i₀ ≤ k := fun k hk ↦ Finset.min'_le X k hk
  let Ai₀ : Finset (Fin d) := Finset.univ.filter fun k : Fin d ↦ i₀ ≤ k
  have hAi₀_mem : Ai₀ ∈ chainSublattice d := mem_chainSublattice_iff.mpr (Or.inr ⟨i₀, rfl⟩)
  have hX_sub : X ⊆ Ai₀ := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hi₀_le k hk⟩
  have hcl_eq :
      sublatticeClosure (chainSublattice d) (isBoundedSublattice_chainSublattice d) X = Ai₀ := by
    refine Finset.Subset.antisymm (sublatticeClosure_le _ hAi₀_mem hX_sub) ?_
    have hM := mem_chainSublattice_iff.mp
      (sublatticeClosure_mem (chainSublattice d) (isBoundedSublattice_chainSublattice d) X)
    rcases hM with hM0 | ⟨m, hm_eq⟩
    · have hsub := subset_sublatticeClosure (chainSublattice d)
        (isBoundedSublattice_chainSublattice d) X
      rw [hM0] at hsub
      exact absurd (hsub hi₀_mem) (Finset.notMem_empty _)
    · intro k hk
      have hk' : i₀ ≤ k := (Finset.mem_filter.mp hk).2
      have hi₀_in : i₀ ∈ sublatticeClosure (chainSublattice d)
          (isBoundedSublattice_chainSublattice d) X :=
        subset_sublatticeClosure _ _ X hi₀_mem
      rw [hm_eq] at hi₀_in ⊢
      have hm_le : m ≤ i₀ := (Finset.mem_filter.mp hi₀_in).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hm_le.trans hk'⟩
  have hcard_Ai₀ : Ai₀.card = d - i₀.1 := by
    have hbij : Ai₀ = Finset.image (fun t : Fin (d - i₀.1) ↦
        (⟨i₀.1 + t.1, by have := i₀.2; have := t.2; omega⟩ : Fin d)) Finset.univ := by
      ext k
      simp only [Ai₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff, Fin.le_def]
      exact ⟨fun hk ↦ ⟨⟨k.1 - i₀.1, by have := k.2; omega⟩, by simp; omega⟩,
        fun ⟨t, hkt⟩ ↦ by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg Fin.val h; exact Fin.ext (by simp only at this; omega)),
      Finset.card_univ, Fintype.card_fin]
  rw [sublatticeRank_of_nonempty _ _ hXne, hcl_eq, hcard_Ai₀]

/-- Ground rank of `transversalPolymatroid (chainTransversalFamily d)` on a nonempty subset `X`
equals `d - (X.min' hXne).1 + 1` (`d + 2 - i` in 1-based indexing `i = min X`). -/
theorem groundRank_transversal_chainTransversalFamily (d : ℕ) {X : Finset (Fin d)}
    (hXne : X.Nonempty) :
    groundRank (transversalPolymatroid (chainTransversalFamily d)) X =
      d - (X.min' hXne).1 + 1 := by
  rw [(isDiscretePolymatroid_transversalPolymatroid _).2]
  let i₀ : Fin d := X.min' hXne
  have hi₀_mem : i₀ ∈ X := Finset.min'_mem X hXne
  have hi₀_le : ∀ k ∈ X, i₀ ≤ k := fun k hk ↦ Finset.min'_le X k hk
  have hright_set : (Finset.univ.filter fun j : Fin (d + 1) ↦
      (chainTransversalFamily d j ∩ X).Nonempty) =
      Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 ≤ d - i₀.1 := by
    ext ⟨j, hj⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.Nonempty, Finset.mem_inter]
    cases j with
    | zero =>
      simp only [chainTransversalFamily, Finset.mem_univ, true_and, Nat.zero_le, iff_true]
      exact ⟨i₀, hi₀_mem⟩
    | succ j' =>
      simp only [chainTransversalFamily, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨k, hk_le, hkX⟩
        have hik : i₀.1 ≤ k.1 := hi₀_le k hkX
        omega
      · intro hj_le
        exact ⟨i₀, by omega, hi₀_mem⟩
  have hright_card : (Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 ≤ d - i₀.1).card =
      d - i₀.1 + 1 := by
    have hbij : (Finset.univ.filter fun j : Fin (d + 1) ↦ j.1 ≤ d - i₀.1) =
        (Finset.range (d - i₀.1 + 1)).attach.image fun t ↦
          ⟨t.1, by have := Finset.mem_range.mp t.2; omega⟩ := by
      ext ⟨j, hj⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.mk.injEq]
      exact ⟨fun hle ↦ ⟨j, by omega, rfl⟩, fun ⟨t, ht, htj⟩ ↦ by omega⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by
        exact Subtype.ext (by simpa using h)), Finset.card_attach, Finset.card_range]
  rw [hright_set, hright_card]

/-- For `0 < d`, the discrete polymatroid constructed from `chainSublattice d` coincides with
`transversalPolymatroid (chainTransversalFamily d)`. -/
theorem ofSublattice_chainSublattice_eq_transversal (d : ℕ) [NeZero d] :
    ofSublattice (chainSublattice d) (isBoundedSublattice_chainSublattice d) =
      transversalPolymatroid (chainTransversalFamily d) := by
  have hrk_eq : ∀ X : Finset (Fin d),
      groundRank (ofSublattice (chainSublattice d) (isBoundedSublattice_chainSublattice d)) X =
        groundRank (transversalPolymatroid (chainTransversalFamily d)) X := fun X ↦ by
    rcases X.eq_empty_or_nonempty with rfl | hXne
    · simp
    · rw [groundRank_ofSublattice_chainSublattice d hXne,
        groundRank_transversal_chainTransversalFamily d hXne]
  have hP1 := isDiscretePolymatroid_ofSublattice (chainSublattice d)
    (isBoundedSublattice_chainSublattice d)
  have hP2 := (isDiscretePolymatroid_transversalPolymatroid (chainTransversalFamily d)).1
  ext u
  constructor
  · intro hu
    exact hP2.mem_of_forall_sum_le_groundRank fun X ↦ by
      rw [← hrk_eq X]; exact sum_le_groundRank hu X
  · intro hu
    exact hP1.mem_of_forall_sum_le_groundRank fun X ↦ by
      rw [hrk_eq X]; exact sum_le_groundRank hu X

end ExampleB

end Papers.arxiv_2302_12703

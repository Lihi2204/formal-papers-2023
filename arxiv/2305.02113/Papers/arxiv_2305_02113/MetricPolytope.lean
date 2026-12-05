module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raziel Gartsman, Nati Linial, "On the
   Löwner-John Ellipsoids of the Metric Polytope", arXiv:2305.02113,
   https://arxiv.org/abs/2305.02113, DOI: https://doi.org/10.1007/s00454-024-00703-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.Analysis.Convex.Extreme

/-!
# The Metric Cone, Metric Polytope, Cut Polytope, and Symmetric Group Action

This module establishes the ambient Euclidean space `PairSpace n` indexed by unordered pairs
`UnorderedPair n` of distinct vertices in `Fin n`, the metric cone `metricCone n`,
the metric polytope `metricPolytope n`, the cut metric `cutMetric n S`, the cut
polytope `cutPolytope n`, and the isometric `S_n`-action `permAction n σ`. We prove
that `metricPolytope n` is a full-dimensional convex body for `3 ≤ n`, characterize its
interior and frontier via triangle-inequality and diameter facets, establish the circumscribed and
inscribed ball inclusions centered at `(1/2, ..., 1/2)`, prove that every cut metric is an extreme
point of the metric polytope, and establish orbit transitivity of `S_n` on pairs, adjacent pairs,
disjoint pairs, and ordered triples.

## Main declarations

- **Unordered pairs & Euclidean space**: `UnorderedPair`, `PairSpace`,
  `mkPair`, `mkPair_def`, `mkPair_val`, `mkPair_comm`,
  `mkPair_eq_iff`, `mem_mkPair_iff`, `exists_mkPair`,
  `card_unorderedPair`, `finrank_pairSpace`, `nonempty_unorderedPair`,
  `nontrivial_pairSpace`, `card_inter_eq_two_iff`, `card_inter_eq_zero_iff`,
  `unorderedPair_inter_card_trichotomy`.
- **Constant vectors & triangle-facet normals**: `constVec`, `constVec_def`,
  `constVec_apply`, `constVec_zero`, `constVec_add`, `constVec_smul`,
  `norm_sq_constVec`, `norm_constVec`, `triVec`, `triVec_def`,
  `triVec_inner`, `triVec_inner_constVec`, `norm_sq_triVec`.
- **Metric cone & metric polytope**: `metricCone`, `metricCone_def`,
  `mem_metricCone_iff`, `metricPolytope`, `metricPolytope_def`,
  `mem_metricPolytope_iff`, `mem_metricPolytope_iff_tri_le_one`,
  `convex_metricPolytope`, `isClosed_metricPolytope`,
  `metricPolytope_subset_closedBall_half`, `isCompact_metricPolytope`,
  `closedBall_half_subset_metricPolytope`, `isConvexBody_metricPolytope`,
  `interior_metricPolytope_eq`, `mem_frontier_metricPolytope_iff`.
- **Cut metrics, cut polytope & vertices**: `cutMetric`, `cutMetric_def`,
  `cutMetric_apply`, `cutMetric_compl`, `cutMetric_mkPair`,
  `cutMetric_mem_metricPolytope`, `cutPolytope`, `cutPolytope_def`,
  `cutPolytope_subset_metricPolytope`, `cutMetric_mem_extremePoints_metricPolytope`.
- **Symmetric group action & transitivity**: `permPair`, `permPair_val`,
  `permPair_mkPair`, `permPair_refl`, `permPair_mul`, `permPair_symm`,
  `card_inter_permPair`, `disjoint_permPair_iff`, `permAction`,
  `permAction_apply`, `permAction_symm`, `permAction_constVec`,
  `permAction_single`, `permAction_triVec`,
  `permAction_image_metricPolytope`, `exists_permPair_eq`,
  `exists_permPair_eq_adj`, `exists_permPair_eq_disj`, `exists_perm_triple`.

## Source correspondence

Source paper: Raziel Gartsman and Nati Linial, *On the Löwner-John Ellipsoids of the Metric
Polytope* (`arXiv:2305.02113`, `templateArxiv.tex`).

- Ambient space, metric cone, and metric polytope (Section 1, lines 83–91): `UnorderedPair`,
  `PairSpace`, `metricCone`, `metricPolytope`,
  `isConvexBody_metricPolytope`.
- Cut metric and cut polytope (Section 2, lines 184–193): `cutMetric`, `cutPolytope`,
  `cutPolytope_subset_metricPolytope`.
- Cut metrics as vertices (`\label{th:cut_is_vertex}`, lines 195–201):
  `cutMetric_mem_extremePoints_metricPolytope`.
- Facet distances from `(1/2, ..., 1/2)` (Section 2, lines 230–234):
  `metricPolytope_subset_closedBall_half`, `closedBall_half_subset_metricPolytope`,
  `interior_metricPolytope_eq`, `mem_frontier_metricPolytope_iff`.
- Action of `S_n` on coordinates and invariance of `M_n` (Section 3, lines 276–279):
  `permPair`, `permAction`, `permAction_image_metricPolytope`,
  `exists_permPair_eq`, `exists_permPair_eq_adj`, `exists_permPair_eq_disj`,
  `exists_perm_triple`.

## Formalization Notes

None.
-/

public section

open Convex
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2305_02113

/-! ### Unordered Pairs and Ambient Euclidean Space -/

section UnorderedPairs

/-- The type of unordered pairs of distinct vertices in `Fin n`, modeled as `2`-element finsets. -/
abbrev UnorderedPair (n : ℕ) := {s : Finset (Fin n) // s.card = 2}

/-- The `n.choose 2`-dimensional real Euclidean space indexed by `UnorderedPair n`. -/
abbrev PairSpace (n : ℕ) := EuclideanSpace ℝ (UnorderedPair n)

/-- Construct an unordered pair `{i, j}` from distinct vertices `i ≠ j`. -/
def mkPair {n : ℕ} {i j : Fin n} (hij : i ≠ j) : UnorderedPair n :=
  ⟨{i, j}, Finset.card_pair hij⟩

/-- Definitional unfolding of `mkPair`. -/
theorem mkPair_def {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    mkPair hij = ⟨{i, j}, Finset.card_pair hij⟩ := by rfl

/-- The underlying `2`-element finset of `mkPair hij` is `{i, j}`. -/
@[simp, grind =]
theorem mkPair_val {n : ℕ} {i j : Fin n} (hij : i ≠ j) : (mkPair hij).1 = {i, j} := by rfl

/-- Unordered pair construction is symmetric in its two distinct endpoints. -/
theorem mkPair_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) : mkPair hij = mkPair hij.symm :=
  Subtype.ext (Finset.pair_comm i j)

/-- Two pairs `mkPair hij` and `mkPair hkl` coincide iff their endpoints match up to order. -/
theorem mkPair_eq_iff {n : ℕ} {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) :
    mkPair hij = mkPair hkl ↔ (i = k ∧ j = l) ∨ (i = l ∧ j = k) := by
  rw [Subtype.ext_iff, mkPair_val, mkPair_val]
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ by rw [h1, h2])
    (fun ⟨h1, h2⟩ ↦ by rw [h1, h2, Finset.pair_comm])⟩
  have hi : i ∈ ({k, l} : Finset (Fin n)) := h ▸ Finset.mem_insert_self i {j}
  have hj : j ∈ ({k, l} : Finset (Fin n)) :=
    h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact absurd rfl hij
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hij

/-- Membership in the underlying finset of `mkPair hij`. -/
@[grind =]
theorem mem_mkPair_iff {n : ℕ} {i j : Fin n} (hij : i ≠ j) {x : Fin n} :
    x ∈ (mkPair hij).1 ↔ x = i ∨ x = j := by simp [mkPair_val]

/-- Every unordered pair arises as `mkPair hij` for some distinct vertices `i ≠ j`. -/
theorem exists_mkPair {n : ℕ} (e : UnorderedPair n) :
    ∃ (i j : Fin n) (hij : i ≠ j), e = mkPair hij := by
  obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.1 e.2
  exact ⟨i, j, hij, Subtype.ext h⟩

/-- The number of unordered pairs in `Fin n` is `n.choose 2`. -/
theorem card_unorderedPair (n : ℕ) : Fintype.card (UnorderedPair n) = n.choose 2 := by
  let e : UnorderedPair n ≃ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)) :=
    { toFun := fun s ↦ ⟨s.1, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, s.2⟩⟩
      invFun := fun s ↦ ⟨s.1, (Finset.mem_powersetCard.1 s.2).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

/-- The real dimension of `PairSpace n` is `n.choose 2`. -/
theorem finrank_pairSpace (n : ℕ) : Module.finrank ℝ (PairSpace n) = n.choose 2 := by
  rw [finrank_euclideanSpace, card_unorderedPair]

/-- For `2 ≤ n`, the type `UnorderedPair n` is nonempty. -/
theorem nonempty_unorderedPair {n : ℕ} (hn : 2 ≤ n) : Nonempty (UnorderedPair n) :=
  ⟨mkPair (show (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff])⟩

/-- For `2 ≤ n`, the Euclidean space `PairSpace n` is nontrivial. -/
theorem nontrivial_pairSpace {n : ℕ} (hn : 2 ≤ n) : Nontrivial (PairSpace n) := by
  obtain ⟨e⟩ := nonempty_unorderedPair hn
  refine ⟨⟨0, WithLp.toLp 2 (fun _ ↦ (1 : ℝ)), fun h ↦ ?_⟩⟩
  have hcoord := congrArg (fun x : PairSpace n ↦ x.ofLp e) h
  norm_num at hcoord

/-- Two unordered pairs have intersection of cardinality `2` iff they are equal. -/
theorem card_inter_eq_two_iff {n : ℕ} (e f : UnorderedPair n) :
    (e.1 ∩ f.1).card = 2 ↔ e = f := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp [e.2]⟩
  have he : e.1 ∩ f.1 = e.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h, e.2])
  have hf : e.1 ∩ f.1 = f.1 :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h, f.2])
  exact Subtype.ext (he.symm.trans hf)

/-- Two unordered pairs have intersection of cardinality `0` iff they are disjoint. -/
theorem card_inter_eq_zero_iff {n : ℕ} (e f : UnorderedPair n) :
    (e.1 ∩ f.1).card = 0 ↔ Disjoint e.1 f.1 := by
  rw [Finset.card_eq_zero, Finset.disjoint_iff_inter_eq_empty]

/-- Intersection trichotomy: two unordered pairs are equal, share exactly one vertex, or are
disjoint. -/
theorem unorderedPair_inter_card_trichotomy {n : ℕ} (e f : UnorderedPair n) :
    e = f ∨ (e.1 ∩ f.1).card = 1 ∨ Disjoint e.1 f.1 := by
  have hle : (e.1 ∩ f.1).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_left).trans_eq e.2
  have hcases : (e.1 ∩ f.1).card = 2 ∨ (e.1 ∩ f.1).card = 1 ∨ (e.1 ∩ f.1).card = 0 := by omega
  rcases hcases with h2 | h1 | h0
  · exact Or.inl ((card_inter_eq_two_iff e f).1 h2)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ((card_inter_eq_zero_iff e f).1 h0))

end UnorderedPairs

/-! ### Constant Vectors and Triangle-Facet Normals -/

section ConstAndTriVec

/-- The constant vector `(c, ..., c)` in `PairSpace n`. -/
noncomputable def constVec (n : ℕ) (c : ℝ) : PairSpace n := WithLp.toLp 2 (fun _ ↦ c)

/-- Definitional unfolding of `constVec`. -/
theorem constVec_def (n : ℕ) (c : ℝ) : constVec n c = WithLp.toLp 2 (fun _ ↦ c) := by rfl

/-- Coordinate evaluation of `constVec`. -/
@[simp, grind =]
theorem constVec_apply (n : ℕ) (c : ℝ) (e : UnorderedPair n) : (constVec n c).ofLp e = c := by rfl

/-- The constant vector with entry `0` is `0`. -/
@[simp]
theorem constVec_zero (n : ℕ) : constVec n 0 = 0 := by ext e; simp

/-- Addition of constant vectors corresponds to addition of their entries. -/
theorem constVec_add (n : ℕ) (a b : ℝ) : constVec n (a + b) = constVec n a + constVec n b := by
  ext e; simp

/-- Scalar multiplication of a constant vector scales its entry. -/
theorem constVec_smul (n : ℕ) (r c : ℝ) : r • constVec n c = constVec n (r * c) := by
  ext e; simp

/-- The squared Euclidean norm of `constVec n c` is `n.choose 2 * c ^ 2`. -/
theorem norm_sq_constVec (n : ℕ) (c : ℝ) : ‖constVec n c‖ ^ 2 = (n.choose 2 : ℝ) * c ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Finset.sum_const]

/-- The Euclidean norm of `constVec n c` is `√(n.choose 2) * |c|`. -/
theorem norm_constVec (n : ℕ) (c : ℝ) : ‖constVec n c‖ = √(n.choose 2 : ℝ) * |c| := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_constVec, Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq_eq_abs]

/-- The outward normal vector `e_{ik} - e_{ij} - e_{jk}` of the triangle-inequality facet
`d_{ik} ≤ d_{ij} + d_{jk}` for distinct vertices `i, j, k`. -/
noncomputable def triVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    PairSpace n :=
  EuclideanSpace.single (mkPair hik) 1 - EuclideanSpace.single (mkPair hij) 1 -
    EuclideanSpace.single (mkPair hjk) 1

/-- Definitional unfolding of `triVec`. -/
theorem triVec_def {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    triVec hij hjk hik =
      EuclideanSpace.single (mkPair hik) 1 - EuclideanSpace.single (mkPair hij) 1 -
        EuclideanSpace.single (mkPair hjk) 1 := by rfl

/-- Inner product of `triVec hij hjk hik` with a vector `x : PairSpace n`. -/
theorem triVec_inner {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (x : PairSpace n) :
    ⟪triVec hij hjk hik, x⟫_ℝ =
      x.ofLp (mkPair hik) - x.ofLp (mkPair hij) - x.ofLp (mkPair hjk) := by
  rw [triVec_def, inner_sub_left, inner_sub_left, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
  simp

/-- Inner product of `triVec hij hjk hik` with a constant vector `constVec n c` is `-c`. -/
@[simp]
theorem triVec_inner_constVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (c : ℝ) : ⟪triVec hij hjk hik, constVec n c⟫_ℝ = -c := by
  rw [triVec_inner]; simp

/-- The squared Euclidean norm of every triangle-facet normal `triVec hij hjk hik` is `3`. -/
theorem norm_sq_triVec {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    ‖triVec hij hjk hik‖ ^ 2 = 3 := by
  have h1 : mkPair hik ≠ mkPair hij := fun h ↦
    ((mkPair_eq_iff hik hij).1 h).elim (fun h ↦ hjk h.2.symm) (fun h ↦ hij h.1)
  have h2 : mkPair hik ≠ mkPair hjk := fun h ↦
    ((mkPair_eq_iff hik hjk).1 h).elim (fun h ↦ hij h.1) (fun h ↦ hik h.1)
  have h3 : mkPair hij ≠ mkPair hjk := fun h ↦
    ((mkPair_eq_iff hij hjk).1 h).elim (fun h ↦ hij h.1) (fun h ↦ hik h.1)
  rw [← real_inner_self_eq_norm_sq, triVec_inner, triVec_def]
  simp only [PiLp.sub_apply, PiLp.single_apply, ite_true, h1, h2, h3, h1.symm, h2.symm, h3.symm,
    ite_false]
  norm_num

end ConstAndTriVec

/-! ### Metric Cone and Metric Polytope -/

section MetricPolytope

/-- The metric cone `MC_n ⊆ PairSpace n` of all nonnegative distance assignments on `Fin n`
satisfying all triangle inequalities `d_{ij} + d_{jk} - d_{ik} ≥ 0`. -/
def metricCone (n : ℕ) : Set (PairSpace n) :=
  {d | (∀ e, 0 ≤ d.ofLp e) ∧
    ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
      0 ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk) - d.ofLp (mkPair hik)}

/-- The metric polytope `M_n = MC_n ∩ [0, 1]^{C(n, 2)}` of all `n`-point metric spaces of diameter
at most `1`. -/
def metricPolytope (n : ℕ) : Set (PairSpace n) :=
  metricCone n ∩ {d | ∀ e, d.ofLp e ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `metricCone`. -/
theorem metricCone_def (n : ℕ) :
    metricCone n = {d | (∀ e, 0 ≤ d.ofLp e) ∧
      ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        0 ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk) - d.ofLp (mkPair hik)} := by rfl

/-- Membership characterization of `metricCone`. -/
@[simp, grind =]
theorem mem_metricCone_iff {n : ℕ} {d : PairSpace n} :
    d ∈ metricCone n ↔ (∀ e, 0 ≤ d.ofLp e) ∧
      ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        d.ofLp (mkPair hik) ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk) := by
  simp [metricCone_def]

/-- Definitional unfolding of `metricPolytope`. -/
theorem metricPolytope_def (n : ℕ) :
    metricPolytope n = metricCone n ∩ {d | ∀ e, d.ofLp e ∈ Set.Icc (0 : ℝ) 1} := by rfl

/-- Membership characterization of `metricPolytope`. -/
@[simp, grind =]
theorem mem_metricPolytope_iff {n : ℕ} {d : PairSpace n} :
    d ∈ metricPolytope n ↔ (∀ e, 0 ≤ d.ofLp e ∧ d.ofLp e ≤ 1) ∧
      ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        d.ofLp (mkPair hik) ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk) := by
  simp only [metricPolytope_def, Set.mem_inter_iff, mem_metricCone_iff, Set.mem_ofPred_eq,
    Set.mem_Icc]
  exact ⟨fun ⟨⟨_, htri⟩, hIcc⟩ ↦ ⟨hIcc, htri⟩,
    fun ⟨hIcc, htri⟩ ↦ ⟨⟨fun e ↦ (hIcc e).1, htri⟩, hIcc⟩⟩

/-- For `3 ≤ n`, the nonnegativity inequalities are redundant: `d ∈ metricPolytope n` iff
`⟪triVec hij hjk hik, d⟫_ℝ ≤ 0` for every distinct triple and `d.ofLp e ≤ 1` for every pair. -/
theorem mem_metricPolytope_iff_tri_le_one {n : ℕ} (hn : 3 ≤ n) {d : PairSpace n} :
    d ∈ metricPolytope n ↔
      (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        ⟪triVec hij hjk hik, d⟫_ℝ ≤ 0) ∧
      (∀ e, d.ofLp e ≤ 1) := by
  rw [mem_metricPolytope_iff]
  refine ⟨fun ⟨hIcc, htri⟩ ↦ ⟨fun i j k hij hjk hik ↦ ?_, fun e ↦ (hIcc e).2⟩,
    fun ⟨htri, hle1⟩ ↦ ?_⟩
  · rw [triVec_inner]; linarith [htri i j k hij hjk hik]
  · have htri' (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
        d.ofLp (mkPair hik) ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk) := by
      have h := htri i j k hij hjk hik; rw [triVec_inner] at h; linarith
    refine ⟨fun e ↦ ⟨?_, hle1 e⟩, htri'⟩
    obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
    have hcard : ({i, j} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_pair hij, Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have h1 := htri' i j k hij (Ne.symm hk.2) (Ne.symm hk.1)
    have h2 := htri' j i k hij.symm (Ne.symm hk.1) (Ne.symm hk.2)
    rw [mkPair_comm hij.symm] at h2; linarith

/-- The metric polytope `metricPolytope n` is convex. -/
theorem convex_metricPolytope (n : ℕ) : Convex ℝ (metricPolytope n) := by
  intro x hx y hy a b ha hb hab
  rw [mem_metricPolytope_iff] at hx hy ⊢
  refine ⟨fun e ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨by nlinarith [(hx.1 e).1, (hy.1 e).1], by nlinarith [(hx.1 e).2, (hy.1 e).2]⟩
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith [hx.2 i j k hij hjk hik, hy.2 i j k hij hjk hik]

/-- The metric polytope `metricPolytope n` is closed in `PairSpace n`. -/
theorem isClosed_metricPolytope (n : ℕ) : IsClosed (metricPolytope n) := by
  have heq : metricPolytope n =
      (⋂ e : UnorderedPair n, {d : PairSpace n | 0 ≤ d.ofLp e}) ∩
      (⋂ e : UnorderedPair n, {d : PairSpace n | d.ofLp e ≤ 1}) ∩
      (⋂ (i : Fin n) (j : Fin n) (k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        {d : PairSpace n | d.ofLp (mkPair hik) ≤ d.ofLp (mkPair hij) + d.ofLp (mkPair hjk)}) := by
    ext d
    simp only [mem_metricPolytope_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨fun e ↦ (h1 e).1, fun e ↦ (h1 e).2⟩, h2⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨fun e ↦ ⟨h1 e, h2 e⟩, h3⟩⟩
  rw [heq]
  refine ((isClosed_iInter fun e ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ e)).inter
    (isClosed_iInter fun e ↦ isClosed_le (PiLp.continuous_apply 2 _ e) continuous_const)).inter ?_
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun k ↦
    isClosed_iInter fun hij ↦ isClosed_iInter fun hjk ↦ isClosed_iInter fun hik ↦
      isClosed_le (PiLp.continuous_apply 2 _ (mkPair hik))
        ((PiLp.continuous_apply 2 _ (mkPair hij)).add (PiLp.continuous_apply 2 _ (mkPair hjk)))

/-- The metric polytope `metricPolytope n` is contained in the closed ball centered at
`constVec n (1 / 2)` of radius `√(n.choose 2) / 2`. -/
theorem metricPolytope_subset_closedBall_half (n : ℕ) :
    metricPolytope n ⊆ Metric.closedBall (constVec n (1 / 2)) (√(n.choose 2 : ℝ) / 2) := by
  intro d hd
  rw [mem_metricPolytope_iff] at hd
  rw [Metric.mem_closedBall, dist_eq_norm]
  have hr : 0 ≤ √(n.choose 2 : ℝ) / 2 := by positivity
  have hsq : ‖d - constVec n (1 / 2)‖ ^ 2 ≤ (√(n.choose 2 : ℝ) / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ e : UnorderedPair n, ‖(d - constVec n (1 / 2)).ofLp e‖ ^ 2
        ≤ ∑ _e : UnorderedPair n, (1 / 4 : ℝ) := Finset.sum_le_sum fun e _ ↦ by
          rw [PiLp.sub_apply, constVec_apply, Real.norm_eq_abs, sq_abs]
          nlinarith [(hd.1 e).1, (hd.1 e).2]
      _ = (n.choose 2 : ℝ) / 2 ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, card_unorderedPair, nsmul_eq_mul]; ring
  nlinarith [norm_nonneg (d - constVec n (1 / 2))]

/-- The metric polytope `metricPolytope n` is compact. -/
theorem isCompact_metricPolytope (n : ℕ) : IsCompact (metricPolytope n) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_metricPolytope n)
    (metricPolytope_subset_closedBall_half n)

/-- For `3 ≤ n`, the closed ball centered at `constVec n (1 / 2)` of radius `1 / (2 * √3)` is
contained in `metricPolytope n`. -/
theorem closedBall_half_subset_metricPolytope {n : ℕ} (hn : 3 ≤ n) :
    Metric.closedBall (constVec n (1 / 2)) (1 / (2 * √3)) ⊆ metricPolytope n := by
  intro d hd
  rw [Metric.mem_closedBall, dist_eq_norm] at hd
  rw [mem_metricPolytope_iff_tri_le_one hn]
  have hsqrt3_pos : (0 : ℝ) < √3 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨fun i j k hij hjk hik ↦ ?_, fun e ↦ ?_⟩
  · have hnorm_tri : ‖triVec hij hjk hik‖ = √3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_triVec]
    have hsplit : ⟪triVec hij hjk hik, d⟫_ℝ =
        ⟪triVec hij hjk hik, d - constVec n (1 / 2)⟫_ℝ +
          ⟪triVec hij hjk hik, constVec n (1 / 2)⟫_ℝ := by
      rw [← inner_add_right, sub_add_cancel]
    have hcs : ⟪triVec hij hjk hik, d - constVec n (1 / 2)⟫_ℝ ≤ 1 / 2 := by
      calc ⟪triVec hij hjk hik, d - constVec n (1 / 2)⟫_ℝ
          ≤ ‖triVec hij hjk hik‖ * ‖d - constVec n (1 / 2)‖ := real_inner_le_norm _ _
        _ ≤ √3 * (1 / (2 * √3)) := by
            rw [hnorm_tri]; exact mul_le_mul_of_nonneg_left hd (by positivity)
        _ = 1 / 2 := by field_simp
    rw [hsplit, triVec_inner_constVec]; linarith
  · have hcoord : (d - constVec n (1 / 2)).ofLp e ≤ ‖d - constVec n (1 / 2)‖ :=
      (le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ e))
    have h1le : (1 : ℝ) ≤ √3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have hrad : (1 : ℝ) / (2 * √3) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [PiLp.sub_apply, constVec_apply] at hcoord; linarith

/-- For `3 ≤ n`, the metric polytope `metricPolytope n` is a full-dimensional convex body. -/
theorem isConvexBody_metricPolytope {n : ℕ} (hn : 3 ≤ n) :
    Convex.IsConvexBody (metricPolytope n) := by
  refine ⟨convex_metricPolytope n, isCompact_metricPolytope n, ⟨constVec n (1 / 2), ?_⟩⟩
  refine mem_interior.2 ⟨Metric.ball (constVec n (1 / 2)) (1 / (2 * √3)),
    Metric.ball_subset_closedBall.trans (closedBall_half_subset_metricPolytope hn),
    Metric.isOpen_ball, Metric.mem_ball_self (by positivity)⟩

/-- For `3 ≤ n`, the interior of `metricPolytope n` consists precisely of points satisfying all
triangle and diameter inequalities strictly. -/
theorem interior_metricPolytope_eq {n : ℕ} (hn : 3 ≤ n) :
    interior (metricPolytope n) =
      {d | (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
          ⟪triVec hij hjk hik, d⟫_ℝ < 0) ∧
        (∀ e, d.ofLp e < 1)} := by
  set U : Set (PairSpace n) :=
    {d | (∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        ⟪triVec hij hjk hik, d⟫_ℝ < 0) ∧
      (∀ e, d.ofLp e < 1)}
  apply Set.Subset.antisymm
  · intro d hd
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior d hd
    have hsqrt3_lt : √3 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    refine ⟨fun i j k hij hjk hik ↦ ?_, fun e ↦ ?_⟩
    · set d' : PairSpace n := d + (r / 4) • triVec hij hjk hik
      have hd' : d' ∈ metricPolytope n := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        have hnt : ‖triVec hij hjk hik‖ = √3 := by
          rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_triVec]
        rw [hnt]; nlinarith
      have hle := ((mem_metricPolytope_iff_tri_le_one hn).1 hd').1 i j k hij hjk hik
      rw [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, norm_sq_triVec] at hle
      linarith
    · set d' : PairSpace n := d + (r / 2) • EuclideanSpace.single e 1
      have hd' : d' ∈ metricPolytope n := interior_subset <| hball <| by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity), PiLp.norm_single, norm_one, mul_one]
        linarith
      have hle := ((mem_metricPolytope_iff_tri_le_one hn).1 hd').2 e
      simp only [d', PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply,
        ite_true, mul_one] at hle
      linarith
  · refine interior_maximal (fun d hd ↦ (mem_metricPolytope_iff_tri_le_one hn).2
      ⟨fun i j k hij hjk hik ↦ (hd.1 i j k hij hjk hik).le, fun e ↦ (hd.2 e).le⟩) ?_
    have hU : U =
        (⋂ (i : Fin n) (j : Fin n) (k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
          {d : PairSpace n | ⟪triVec hij hjk hik, d⟫_ℝ < 0}) ∩
        (⋂ e : UnorderedPair n, {d : PairSpace n | d.ofLp e < 1}) := by
      ext d; simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    rw [hU]
    refine (isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun hij ↦
        isOpen_iInter_of_finite fun hjk ↦ isOpen_iInter_of_finite fun hik ↦
          isOpen_lt (continuous_const.inner continuous_id) continuous_const).inter ?_
    exact isOpen_iInter_of_finite fun e ↦
      isOpen_lt (PiLp.continuous_apply 2 _ e) continuous_const

/-- For `3 ≤ n`, a point `d ∈ metricPolytope n` lies on the frontier of `metricPolytope n` iff at
least one triangle inequality or diameter upper bound is tight at `d`. -/
theorem mem_frontier_metricPolytope_iff {n : ℕ} (hn : 3 ≤ n) {d : PairSpace n}
    (hd : d ∈ metricPolytope n) :
    d ∈ frontier (metricPolytope n) ↔
      (∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        ⟪triVec hij hjk hik, d⟫_ℝ = 0) ∨
      (∃ e, d.ofLp e = 1) := by
  rw [(isClosed_metricPolytope n).frontier_eq, Set.mem_sdiff, interior_metricPolytope_eq hn,
    and_iff_right hd, Set.mem_ofPred_eq]
  have hbounds := (mem_metricPolytope_iff_tri_le_one hn).1 hd
  push Not
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_cases htri : ∀ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k),
        ⟪triVec hij hjk hik, d⟫_ℝ < 0
    · obtain ⟨e, he⟩ := h htri
      exact Or.inr ⟨e, le_antisymm (hbounds.2 e) he⟩
    · push Not at htri
      obtain ⟨i, j, k, hij, hjk, hik, hge⟩ := htri
      exact Or.inl ⟨i, j, k, hij, hjk, hik, le_antisymm (hbounds.1 i j k hij hjk hik) hge⟩
  · rintro (⟨i, j, k, hij, hjk, hik, heq⟩ | ⟨e, heq⟩) htri
    · exact absurd (htri i j k hij hjk hik) (by linarith)
    · exact ⟨e, heq.ge⟩

end MetricPolytope

/-! ### Cut Metrics, Cut Polytope, and Extreme Points -/

section CutMetric

/-- The cut metric `δ(S) ∈ PairSpace n` associated to a subset `S ⊆ Fin n`, taking value `1` on
pairs crossing the cut `(S, Sᶜ)` and `0` otherwise. -/
noncomputable def cutMetric (n : ℕ) (S : Finset (Fin n)) : PairSpace n :=
  WithLp.toLp 2 (fun e ↦ if (e.1 ∩ S).card = 1 then (1 : ℝ) else 0)

/-- The cut polytope `C_n ⊆ PairSpace n`, defined as the convex hull of all cut metrics on
`Fin n`. -/
noncomputable def cutPolytope (n : ℕ) : Set (PairSpace n) :=
  convexHull ℝ (Set.range (cutMetric n))

/-- Definitional unfolding of `cutMetric`. -/
theorem cutMetric_def (n : ℕ) (S : Finset (Fin n)) :
    cutMetric n S = WithLp.toLp 2 (fun e ↦ if (e.1 ∩ S).card = 1 then (1 : ℝ) else 0) := by rfl

/-- Coordinate evaluation of `cutMetric`. -/
@[simp, grind =]
theorem cutMetric_apply (n : ℕ) (S : Finset (Fin n)) (e : UnorderedPair n) :
    (cutMetric n S).ofLp e = if (e.1 ∩ S).card = 1 then 1 else 0 := by rfl

/-- Taking the complement of `S` yields the same cut metric. -/
theorem cutMetric_compl (n : ℕ) (S : Finset (Fin n)) : cutMetric n Sᶜ = cutMetric n S := by
  ext e; simp only [cutMetric_apply]
  have hsum : (e.1 ∩ Sᶜ).card + (e.1 ∩ S).card = 2 := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_add_card_inter, e.2]
  simp [show (e.1 ∩ Sᶜ).card = 1 ↔ (e.1 ∩ S).card = 1 by omega]

/-- Evaluation of `cutMetric n S` on `mkPair hij` via endpoint membership in `S`. -/
theorem cutMetric_mkPair {n : ℕ} (S : Finset (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    (cutMetric n S).ofLp (mkPair hij) =
      if (i ∈ S ∧ j ∉ S) ∨ (i ∉ S ∧ j ∈ S) then 1 else 0 := by
  rw [cutMetric_apply, mkPair_val]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
  · simp [Finset.insert_inter_of_mem, Finset.card_pair hij, hi, hj]
  · simp [Finset.insert_inter_of_mem, Finset.singleton_inter_of_notMem, hi, hj]
  · simp [Finset.insert_inter_of_notMem, hi, hj]
  · simp [Finset.insert_inter_of_notMem, Finset.singleton_inter_of_notMem, hi, hj]

/-- Every cut metric lies in the metric polytope `metricPolytope n`. -/
theorem cutMetric_mem_metricPolytope (n : ℕ) (S : Finset (Fin n)) :
    cutMetric n S ∈ metricPolytope n := by
  rw [mem_metricPolytope_iff]
  refine ⟨fun e ↦ ?_, fun i j k hij hjk hik ↦ ?_⟩
  · rw [cutMetric_apply]; split_ifs <;> norm_num
  · rw [cutMetric_mkPair S hik, cutMetric_mkPair S hij, cutMetric_mkPair S hjk]
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hi, hj, hk]

/-- Definitional unfolding of `cutPolytope`. -/
theorem cutPolytope_def (n : ℕ) :
    cutPolytope n = convexHull ℝ (Set.range (cutMetric n)) := by rfl

/-- The cut polytope `cutPolytope n` is contained in the metric polytope `metricPolytope n`. -/
theorem cutPolytope_subset_metricPolytope (n : ℕ) : cutPolytope n ⊆ metricPolytope n :=
  convexHull_min (Set.range_subset_iff.2 (cutMetric_mem_metricPolytope n))
    (convex_metricPolytope n)

/-- Every cut metric `cutMetric n S` is an extreme point (vertex) of the metric polytope
`metricPolytope n`. -/
theorem cutMetric_mem_extremePoints_metricPolytope (n : ℕ) (S : Finset (Fin n)) :
    cutMetric n S ∈ (metricPolytope n).extremePoints ℝ := by
  refine ⟨cutMetric_mem_metricPolytope n S, fun x hx y hy hseg ↦ ?_⟩
  rw [mem_metricPolytope_iff] at hx hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
  refine PiLp.ext fun e ↦ ?_
  have hcoord : a * x.ofLp e + b * y.ofLp e = (cutMetric n S).ofLp e := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun z : PairSpace n ↦ z.ofLp e) hcomb
  rw [cutMetric_apply] at hcoord ⊢
  split_ifs at hcoord ⊢
  · nlinarith [(hx.1 e).2, (hy.1 e).2]
  · nlinarith [(hx.1 e).1, (hy.1 e).1]

end CutMetric

/-! ### Symmetric Group Action and Orbit Transitivity -/

section SymmetricAction

/-- Induced permutation of `UnorderedPair n` from a vertex permutation `σ : Equiv.Perm (Fin n)`. -/
def permPair {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (UnorderedPair n) where
  toFun e := ⟨e.1.map σ.toEmbedding, by rw [Finset.card_map, e.2]⟩
  invFun e := ⟨e.1.map σ.symm.toEmbedding, by rw [Finset.card_map, e.2]⟩
  left_inv e := Subtype.ext (by ext x; simp)
  right_inv e := Subtype.ext (by ext x; simp)

/-- The underlying finset of `permPair σ e` is the image of `e.1` under `σ`. -/
@[simp, grind =]
theorem permPair_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (e : UnorderedPair n) :
    (permPair σ e).1 = e.1.map σ.toEmbedding := by rfl

/-- Action of `permPair σ` on a pair `mkPair hij`. -/
@[simp, grind =]
theorem permPair_mkPair {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) :
    permPair σ (mkPair hij) = mkPair (σ.injective.ne hij) := by ext x; simp

/-- The identity permutation acts trivially on unordered pairs. -/
@[simp]
theorem permPair_refl (n : ℕ) : permPair (Equiv.refl (Fin n)) = Equiv.refl (UnorderedPair n) := by
  ext e x; simp

/-- `permPair` is a group homomorphism from `Equiv.Perm (Fin n)` to
`Equiv.Perm (UnorderedPair n)`. -/
theorem permPair_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permPair (σ * τ) = permPair σ * permPair τ := by
  ext e x
  simp only [permPair_val, Equiv.Perm.mul_apply, Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨τ a, ⟨a, ha, rfl⟩, h⟩, fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩

/-- `permPair` commutes with inversion. -/
@[simp]
theorem permPair_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permPair σ).symm = permPair σ.symm := by rfl

/-- `permPair σ` preserves intersection cardinalities of unordered pairs. -/
theorem card_inter_permPair {n : ℕ} (σ : Equiv.Perm (Fin n)) (e f : UnorderedPair n) :
    ((permPair σ e).1 ∩ (permPair σ f).1).card = (e.1 ∩ f.1).card := by
  rw [permPair_val, permPair_val, ← Finset.map_inter, Finset.card_map]

/-- `permPair σ` preserves disjointness of unordered pairs. -/
theorem disjoint_permPair_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (e f : UnorderedPair n) :
    Disjoint (permPair σ e).1 (permPair σ f).1 ↔ Disjoint e.1 f.1 := by
  rw [← card_inter_eq_zero_iff, card_inter_permPair, card_inter_eq_zero_iff]

/-- The orthogonal coordinate-permutation action of `σ : Equiv.Perm (Fin n)` on `PairSpace n`,
defined by `(permAction n σ x).ofLp e = x.ofLp (permPair σ e)`. -/
noncomputable def permAction (n : ℕ) (σ : Equiv.Perm (Fin n)) : PairSpace n ≃ₗᵢ[ℝ] PairSpace n where
  toFun x := WithLp.toLp 2 (fun e ↦ x.ofLp (permPair σ e))
  invFun x := WithLp.toLp 2 (fun e ↦ x.ofLp (permPair σ.symm e))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    ext e
    change x.ofLp (permPair σ (permPair σ.symm e)) = x.ofLp e
    rw [← permPair_symm, Equiv.apply_symm_apply]
  right_inv x := by
    ext e
    change x.ofLp (permPair σ.symm (permPair σ e)) = x.ofLp e
    rw [← permPair_symm, Equiv.symm_apply_apply]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun e ↦ x.ofLp (permPair σ e))‖ = ‖x‖
    have hsq : ‖WithLp.toLp 2 (fun e ↦ x.ofLp (permPair σ e))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      exact Equiv.sum_comp (permPair σ) (fun e ↦ ‖x.ofLp e‖ ^ 2)
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun e ↦ x.ofLp (permPair σ e))), norm_nonneg x]

/-- Coordinate evaluation of `permAction`. -/
@[simp, grind =]
theorem permAction_apply (n : ℕ) (σ : Equiv.Perm (Fin n)) (x : PairSpace n)
    (e : UnorderedPair n) : (permAction n σ x).ofLp e = x.ofLp (permPair σ e) := by rfl

/-- The inverse of `permAction n σ` is `permAction n σ.symm`. -/
@[simp]
theorem permAction_symm (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    (permAction n σ).symm = permAction n σ.symm := by ext x e; rfl

/-- Constant vectors are fixed by `permAction n σ`. -/
@[simp]
theorem permAction_constVec (n : ℕ) (σ : Equiv.Perm (Fin n)) (c : ℝ) :
    permAction n σ (constVec n c) = constVec n c := by ext e; simp

/-- Action of `permAction n σ` on a standard basis vector `EuclideanSpace.single e r`. -/
@[simp]
theorem permAction_single (n : ℕ) (σ : Equiv.Perm (Fin n)) (e : UnorderedPair n) (r : ℝ) :
    permAction n σ (EuclideanSpace.single e r) = EuclideanSpace.single (permPair σ.symm e) r := by
  ext f
  rw [permAction_apply, PiLp.single_apply, PiLp.single_apply]
  have hiff : permPair σ f = e ↔ f = permPair σ.symm e := by
    rw [← permPair_symm, ← Equiv.eq_symm_apply]
  simp [hiff]

/-- Action of `permAction n σ` on a triangle-facet normal `triVec hij hjk hik`. -/
theorem permAction_triVec {n : ℕ} (σ : Equiv.Perm (Fin n)) {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    permAction n σ (triVec hij hjk hik) =
      triVec (σ.symm.injective.ne hij) (σ.symm.injective.ne hjk) (σ.symm.injective.ne hik) := by
  rw [triVec_def, triVec_def, map_sub, map_sub, permAction_single, permAction_single,
    permAction_single, permPair_mkPair, permPair_mkPair, permPair_mkPair]

/-- The metric polytope `metricPolytope n` is invariant under `permAction n σ`. -/
theorem permAction_image_metricPolytope (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    permAction n σ '' metricPolytope n = metricPolytope n := by
  have hmem (τ : Equiv.Perm (Fin n)) {d : PairSpace n} (hd : d ∈ metricPolytope n) :
      permAction n τ d ∈ metricPolytope n := by
    rw [mem_metricPolytope_iff] at hd ⊢
    refine ⟨fun e ↦ hd.1 (permPair τ e), fun i j k hij hjk hik ↦ ?_⟩
    simp only [permAction_apply, permPair_mkPair]
    exact hd.2 (τ i) (τ j) (τ k) (τ.injective.ne hij) (τ.injective.ne hjk) (τ.injective.ne hik)
  ext d
  refine ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hmem σ hx, fun hd ↦ ⟨permAction n σ.symm d, hmem σ.symm hd, ?_⟩⟩
  rw [← permAction_symm]
  exact (permAction n σ).apply_symm_apply d

private theorem exists_perm_of_injective {n m : ℕ} (a b : Fin m → Fin n)
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ σ : Equiv.Perm (Fin n), ∀ r : Fin m, σ (a r) = b r := by
  induction m with
  | zero => exact ⟨1, fun r ↦ r.elim0⟩
  | succ m ih =>
    obtain ⟨τ, hτ⟩ := ih (a ∘ Fin.castSucc) (b ∘ Fin.castSucc)
      (ha.comp (Fin.castSucc_injective m)) (hb.comp (Fin.castSucc_injective m))
    refine ⟨Equiv.swap (τ (a (Fin.last m))) (b (Fin.last m)) * τ, fun r ↦ ?_⟩
    refine Fin.lastCases ?_ (fun q ↦ ?_) r
    · simp [Equiv.Perm.mul_apply]
    · have hq : τ (a q.castSucc) = b q.castSucc := hτ q
      have hne1 : b q.castSucc ≠ τ (a (Fin.last m)) := by
        rw [← hq]; exact τ.injective.ne (ha.ne (Fin.castSucc_ne_last q))
      have hne2 : b q.castSucc ≠ b (Fin.last m) := hb.ne (Fin.castSucc_ne_last q)
      rw [Equiv.Perm.mul_apply, hq, Equiv.swap_apply_of_ne_of_ne hne1 hne2]

/-- The symmetric group `Equiv.Perm (Fin n)` acts `3`-transitively on ordered distinct triples
in `Fin n`. -/
theorem exists_perm_triple {n : ℕ} {i₁ j₁ k₁ i₂ j₂ k₂ : Fin n}
    (hij₁ : i₁ ≠ j₁) (hjk₁ : j₁ ≠ k₁) (hik₁ : i₁ ≠ k₁)
    (hij₂ : i₂ ≠ j₂) (hjk₂ : j₂ ≠ k₂) (hik₂ : i₂ ≠ k₂) :
    ∃ σ : Equiv.Perm (Fin n), σ i₁ = i₂ ∧ σ j₁ = j₂ ∧ σ k₁ = k₂ := by
  have ha : Function.Injective ![i₁, j₁, k₁] := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
  have hb : Function.Injective ![i₂, j₂, k₂] := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective ![i₁, j₁, k₁] ![i₂, j₂, k₂] ha hb
  exact ⟨σ, hσ 0, hσ 1, hσ 2⟩

/-- `S_n` acts transitively on `UnorderedPair n`. -/
theorem exists_permPair_eq {n : ℕ} (e f : UnorderedPair n) :
    ∃ σ : Equiv.Perm (Fin n), permPair σ e = f := by
  obtain ⟨i, j, hij, rfl⟩ := exists_mkPair e
  obtain ⟨k, l, hkl, rfl⟩ := exists_mkPair f
  have ha : Function.Injective ![i, j] := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
  have hb : Function.Injective ![k, l] := fun r s hrs ↦ by
    fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective ![i, j] ![k, l] ha hb
  exact ⟨σ, by rw [permPair_mkPair, mkPair_eq_iff]; exact Or.inl ⟨hσ 0, hσ 1⟩⟩

private theorem exists_triple_of_card_inter_eq_one {n : ℕ} {e f : UnorderedPair n}
    (h : (e.1 ∩ f.1).card = 1) :
    ∃ (i j k : Fin n) (hij : i ≠ j) (hjk : j ≠ k),
      i ≠ k ∧ e = mkPair hij ∧ f = mkPair hjk := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
  have hj_inter : j ∈ e.1 ∩ f.1 := hj ▸ Finset.mem_singleton_self j
  have hje : j ∈ e.1 := (Finset.mem_inter.1 hj_inter).1
  have hjf : j ∈ f.1 := (Finset.mem_inter.1 hj_inter).2
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hje, e.2])
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 (by rw [Finset.card_erase_of_mem hjf, f.2])
  have hi_mem : i ∈ e.1.erase j := hi ▸ Finset.mem_singleton_self i
  have hk_mem : k ∈ f.1.erase j := hk ▸ Finset.mem_singleton_self k
  have hij : i ≠ j := (Finset.mem_erase.1 hi_mem).1
  have hkj : k ≠ j := (Finset.mem_erase.1 hk_mem).1
  have hik : i ≠ k := fun heq ↦ by
    have hmem : i ∈ e.1 ∩ f.1 :=
      Finset.mem_inter.2 ⟨(Finset.mem_erase.1 hi_mem).2, heq ▸ (Finset.mem_erase.1 hk_mem).2⟩
    rw [hj, Finset.mem_singleton] at hmem; exact hij hmem
  exact ⟨i, j, k, hij, hkj.symm, hik,
    Subtype.ext (by rw [mkPair_val, ← Finset.insert_erase hje, hi, Finset.pair_comm]),
    Subtype.ext (by rw [mkPair_val, ← Finset.insert_erase hjf, hk])⟩

/-- `S_n` acts transitively on ordered pairs of adjacent unordered pairs (intersection size `1`). -/
theorem exists_permPair_eq_adj {n : ℕ} {e₁ f₁ e₂ f₂ : UnorderedPair n}
    (h₁ : (e₁.1 ∩ f₁.1).card = 1) (h₂ : (e₂.1 ∩ f₂.1).card = 1) :
    ∃ σ : Equiv.Perm (Fin n), permPair σ e₁ = e₂ ∧ permPair σ f₁ = f₂ := by
  obtain ⟨i₁, j₁, k₁, hij₁, hjk₁, hik₁, rfl, rfl⟩ := exists_triple_of_card_inter_eq_one h₁
  obtain ⟨i₂, j₂, k₂, hij₂, hjk₂, hik₂, rfl, rfl⟩ := exists_triple_of_card_inter_eq_one h₂
  obtain ⟨σ, hi, hj, hk⟩ := exists_perm_triple hij₁ hjk₁ hik₁ hij₂ hjk₂ hik₂
  exact ⟨σ, by rw [permPair_mkPair, mkPair_eq_iff]; exact Or.inl ⟨hi, hj⟩,
    by rw [permPair_mkPair, mkPair_eq_iff]; exact Or.inl ⟨hj, hk⟩⟩

/-- `S_n` acts transitively on ordered pairs of disjoint unordered pairs. -/
theorem exists_permPair_eq_disj {n : ℕ} {e₁ f₁ e₂ f₂ : UnorderedPair n}
    (h₁ : Disjoint e₁.1 f₁.1) (h₂ : Disjoint e₂.1 f₂.1) :
    ∃ σ : Equiv.Perm (Fin n), permPair σ e₁ = e₂ ∧ permPair σ f₁ = f₂ := by
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := exists_mkPair e₁
  obtain ⟨c₁, d₁, hcd₁, rfl⟩ := exists_mkPair f₁
  obtain ⟨a₂, b₂, hab₂, rfl⟩ := exists_mkPair e₂
  obtain ⟨c₂, d₂, hcd₂, rfl⟩ := exists_mkPair f₂
  have hinj {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d)
      (hd : Disjoint (mkPair hab).1 (mkPair hcd).1) : Function.Injective ![a, b, c, d] := by
    rw [Finset.disjoint_left] at hd
    have hac : a ≠ c := fun h ↦ @hd a (by simp) (by simp [h])
    have had : a ≠ d := fun h ↦ @hd a (by simp) (by simp [h])
    have hbc : b ≠ c := fun h ↦ @hd b (by simp) (by simp [h])
    have hbd : b ≠ d := fun h ↦ @hd b (by simp) (by simp [h])
    intro r s hrs; fin_cases r <;> fin_cases s <;> simp_all [Ne.symm]
  obtain ⟨σ, hσ⟩ := exists_perm_of_injective ![a₁, b₁, c₁, d₁] ![a₂, b₂, c₂, d₂]
    (hinj hab₁ hcd₁ h₁) (hinj hab₂ hcd₂ h₂)
  exact ⟨σ, by rw [permPair_mkPair, mkPair_eq_iff]; exact Or.inl ⟨hσ 0, hσ 1⟩,
    by rw [permPair_mkPair, mkPair_eq_iff]; exact Or.inl ⟨hσ 2, hσ 3⟩⟩

end SymmetricAction

end Papers.arxiv_2305_02113

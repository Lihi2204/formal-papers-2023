/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu, "Two
   Finite Element Approaches for the Porous Medium Equation That Are Positivity Preserving and
   Energy Stable", arXiv:2303.14216v1, https://arxiv.org/abs/2303.14216v1, DOI:
   https://doi.org/10.1007/s10915-024-02642-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.TetrahedronCayleyMenger.DihedralStiffness

import Mathlib.Geometry.Euclidean.Volume.Basic
import Mathlib.Geometry.Euclidean.Volume.MeasureSimplex

/-!
# Simplicial Barycentric Coordinates and Xu–Zikatan Edge Weights

General $d$-dimensional simplicial geometry and Xu–Zikatan local edge-stiffness identities used by
the conforming $P_1$ finite element discretization in `arXiv:2303.14216`:
1. Barycentric affine reconstruction `eq_sum_barycentricAffine_smul` and characterization of
   `K.closedSimplex` and `interior K.closedSimplex` in barycentric coordinates.
2. Local $P_1$ gradient `localGrad` and edge-difference expansion
   `volume_mul_inner_localGrad_eq_sum_pairs`.
3. General-$d$ Xu–Zikatan formula `neg_volume_mul_inner_barycentricGrad_of_two_le` ($d \ge 2$) and
   its 1D counterpart, yielding the local edge weight `localEdgeWeight`.

## Main declarations

All declarations reside in `Papers.«arxiv-2303.14216»`:

- `eq_sum_barycentricAffine_smul`, `mem_closedSimplex_iff_barycentricAffine_nonneg`,
  `mem_interior_closedSimplex_iff_barycentricAffine_pos`, `interior_closedSimplex_nonempty`,
  `volume_real_closedSimplex`.
- `localGrad`, `localGrad_def`, `localGrad_const`, `volume_mul_inner_localGrad_eq_sum_pairs`.
- `neg_volume_mul_inner_barycentricGrad_of_two_le`, `opp_face_card`, `localEdgeWeight`,
  `localEdgeWeight_def`, `edge_pair_unique`, `localEdgeWeight_pair`,
  `localEdgeWeight_eq_cot_of_two_le`, `localEdgeWeight_dim_one`,
  `localEdgeWeight_eq_zero_of_not_edge`.

## Source correspondence

- `main.tex` (`\label{sec:notation}`, `\eqref{edgeint}`, lines
  268–296): local edge weight formula $\omega_E^K = \frac{1}{d(d-1)} |\kappa_E^K| \cot \theta_E^K$.

## Formalization notes

- The cotangent formula in `\eqref{edgeint}` assumes $d \ge 2$; in dimension $d = 1$ the opposite
  codimension-2 simplex $\kappa_E^K$ does not exist and $\omega_E^K = |K|^{-1}$ directly.
-/

@[expose] public section

namespace Papers.arxiv_2303_14216

open MeasureTheory
open scoped RealInnerProductSpace Matrix

section SimplexGeometryBasic

variable {d : ℕ}

/-- The Lebesgue real volume of `K.closedSimplex` equals `K.volume`. -/
theorem volume_real_closedSimplex (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    volume.real K.closedSimplex = K.volume := by
  rw [K.closedSimplex_eq_closedInterior,
    ← K.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]

/-- For `2 ≤ d` and distinct `i, j : Fin (d + 1)`, `{i, j}ᶜ` has cardinality `(d - 2) + 1`. -/
theorem opp_face_card (hd : 2 ≤ d) {i j : Fin (d + 1)} (hij : i ≠ j) :
    Finset.card ({i, j}ᶜ : Finset (Fin (d + 1))) = (d - 2) + 1 := by
  have hcard : ({i, j} : Finset (Fin (d + 1))).card = 2 := Finset.card_pair hij
  rw [Finset.card_compl, Fintype.card_fin, hcard]; omega

/-- Ordered edge indices `i < j` are uniquely determined by `s(K.points i, K.points j)`. -/
theorem edge_pair_unique {K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d}
    {i j i' j' : Fin (d + 1)} (hij : i < j) (hij' : i' < j')
    (heq : s(K.points i', K.points j') = s(K.points i, K.points j)) : i' = i ∧ j' = j := by
  rw [Sym2.eq_iff] at heq; rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨K.independent.injective h1, K.independent.injective h2⟩
  · have ha : i' = j := K.independent.injective h1
    have hb : j' = i := K.independent.injective h2; omega

end SimplexGeometryBasic

section SimplexGeometry

variable {d : ℕ} [NeZero d]

private lemma span_edgeVecs_sub_zero {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (s : Affine.Simplex ℝ V n) :
    Submodule.span ℝ (Set.range fun j : Fin n ↦ s.points j.succ - s.points 0) =
      vectorSpan ℝ (Set.range s.points) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨j, rfl⟩; exact vsub_mem_vectorSpan ℝ (Set.mem_range_self _) (Set.mem_range_self 0)
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    have hm : ∀ i : Fin (n + 1), s.points i - s.points 0 ∈
        Submodule.span ℝ (Set.range fun j : Fin n ↦ s.points j.succ - s.points 0) :=
      Fin.cases (by simp) fun j ↦ Submodule.subset_span ⟨j, rfl⟩
    simpa [vsub_eq_sub] using Submodule.sub_mem _ (hm a) (hm b)

private lemma sum_inner_barycentricGrad_smul_sub_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ V n)
    {v : V} (hv : v ∈ vectorSpan ℝ (Set.range s.points)) :
    ∑ j : Fin (n + 1), ⟪s.barycentricGrad j, v⟫ • (s.points j - s.points 0) = v := by
  rw [← span_edgeVecs_sub_zero s] at hv
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hv
  rw [Fin.sum_univ_succ]; simp only [sub_self, smul_zero, zero_add]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_; rw [inner_sum]
  refine (Finset.sum_eq_single j (fun i _ hij ↦ ?_) (by simp)).trans ?_
  · rw [real_inner_smul_right, ← vsub_eq_sub, s.inner_barycentricGrad_vsub_points]
    simp [Fin.succ_injective _ |>.ne hij, (Fin.succ_ne_zero j).symm]
  · rw [real_inner_smul_right, ← vsub_eq_sub, s.inner_barycentricGrad_vsub_points]
    simp [(Fin.succ_ne_zero j).symm]

/-- Every `x ∈ ℝᵈ` is the affine combination of `K.points` with `K.barycentricAffine`. -/
theorem eq_sum_barycentricAffine_smul (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin (d + 1), K.barycentricAffine i x • K.points i = x := by
  have htop : vectorSpan ℝ (Set.range K.points) = ⊤ := Submodule.eq_top_of_finrank_eq <| by
    rw [K.independent.finrank_vectorSpan (Fintype.card_fin (d + 1)), finrank_euclideanSpace_fin]
  have hsum := sum_inner_barycentricGrad_smul_sub_zero K (v := x - K.points 0)
    (htop ▸ Submodule.mem_top)
  have hsplit : ∀ i : Fin (d + 1), K.barycentricAffine i x • (K.points i - K.points 0) =
      ⟪K.barycentricGrad i, x - K.points 0⟫ • (K.points i - K.points 0) := fun i ↦ by
    by_cases hi : i = 0
    · subst hi; simp
    · congr 1
      have h0 : ⟪K.barycentricGrad i, K.points 0 -ᵥ K.altitudeFoot i⟫ = 0 := by
        simpa [Ne.symm hi] using K.inner_barycentricGrad_vsub_altitudeFoot i 0
      rw [vsub_eq_sub, inner_sub_right] at h0
      rw [K.barycentricAffine_apply, vsub_eq_sub, inner_sub_right, inner_sub_right]; linarith
  have hsum' : ∑ i : Fin (d + 1), K.barycentricAffine i x • (K.points i - K.points 0) =
      x - K.points 0 := by simpa only [hsplit] using hsum
  simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, K.sum_barycentricAffine,
    one_smul] at hsum'
  exact sub_left_injective hsum'

/-- Membership in `K.closedSimplex` iff all barycentric coordinates are nonnegative. -/
theorem mem_closedSimplex_iff_barycentricAffine_nonneg
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ K.closedSimplex ↔ ∀ i : Fin (d + 1), 0 ≤ K.barycentricAffine i x := by
  refine ⟨fun hx i ↦ ?_, fun hnonneg ↦ K.mem_closedSimplex_iff.mpr
      ⟨fun i ↦ K.barycentricAffine i x, hnonneg, K.sum_barycentricAffine x,
        eq_sum_barycentricAffine_smul K x⟩⟩
  obtain ⟨α, hα0, hα1, rfl⟩ := K.mem_closedSimplex_iff.mp hx
  rw [← K.affineCombination_univ_eq_sum_smul hα1, Finset.map_affineCombination _ _ _ hα1,
    Finset.affineCombination_eq_linear_combination _ _ _ hα1]
  simpa [Function.comp_def, K.barycentricAffine_points] using hα0 i

/-- Membership in `interior K.closedSimplex` iff all barycentric coordinates are positive. -/
theorem mem_interior_closedSimplex_iff_barycentricAffine_pos
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ interior K.closedSimplex ↔ ∀ i : Fin (d + 1), 0 < K.barycentricAffine i x := by
  refine ⟨fun hx i ↦ ?_, fun hpos ↦ ?_⟩
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    obtain ⟨j, hj⟩ : ∃ j : Fin (d + 1), j ≠ i := by
      rcases eq_or_ne i 0 with rfl | hi
      · exact ⟨⟨1, Nat.succ_lt_succ (Nat.pos_of_ne_zero (NeZero.ne d))⟩, by simp [Fin.ext_iff]⟩
      · exact ⟨0, hi.symm⟩
    have hdir : K.points i - K.points j ≠ 0 := sub_ne_zero.mpr (K.independent.injective.ne hj.symm)
    let t : ℝ := r / (2 * ‖K.points i - K.points j‖); have htpos : 0 < t := by positivity
    have hy : x - t • (K.points i - K.points j) ∈ K.closedSimplex := interior_subset <| hball <| by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg htpos.le]
      dsimp only [t]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_pos_iff.mpr hdir]
    have hy0 := (mem_closedSimplex_iff_barycentricAffine_nonneg K _).mp hy i
    have hlin : K.barycentricAffine i (x - t • (K.points i - K.points j)) =
        K.barycentricAffine i x - t := by
      rw [K.barycentricAffine_apply, K.barycentricAffine_apply, vsub_eq_sub, vsub_eq_sub,
        show x - t • (K.points i - K.points j) - K.altitudeFoot i =
          (x - K.altitudeFoot i) - t • (K.points i - K.points j) by abel,
        inner_sub_right, real_inner_smul_right]
      have hij := K.inner_barycentricGrad_vsub_points i i j
      simp only [vsub_eq_sub, ↓reduceIte, hj, sub_zero] at hij; rw [hij, mul_one]
    linarith
  · have hset : {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < K.barycentricAffine i y} =
        ⋂ i : Fin (d + 1), (K.barycentricAffine i) ⁻¹' Set.Ioi 0 := by ext y; simp
    have hsub : {y : EuclideanSpace ℝ (Fin d) | ∀ i, 0 < K.barycentricAffine i y} ⊆
        K.closedSimplex := fun y hy ↦
      (mem_closedSimplex_iff_barycentricAffine_nonneg K y).mpr fun i ↦ (hy i).le
    refine interior_maximal hsub ?_ hpos
    rw [hset]; refine isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage ?_
    change Continuous (fun y ↦ ⟪K.barycentricGrad i, y -ᵥ K.altitudeFoot i⟫)
    exact continuous_const.inner (continuous_id.sub continuous_const)

/-- The topological interior of a nondegenerate `d`-simplex (`d ≥ 1`) is nonempty. -/
theorem interior_closedSimplex_nonempty
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) : (interior K.closedSimplex).Nonempty := by
  refine ⟨K.centroid, (mem_interior_closedSimplex_iff_barycentricAffine_pos K _).mpr fun i ↦ ?_⟩
  have hw := Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ
    (Finset.univ_nonempty (α := Fin (d + 1)))
  rw [Affine.Simplex.centroid, Finset.univ.centroid_def (k := ℝ),
    Finset.map_affineCombination _ _ _ hw, Finset.affineCombination_eq_linear_combination _ _ _ hw]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin, Nat.cast_add,
    Nat.cast_one, Function.comp_apply, Affine.Simplex.barycentricAffine_points, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_pos]
  positivity

/-- Local $P_1$ gradient on simplex `K` for vertex values `c`. -/
noncomputable def localGrad (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) : EuclideanSpace ℝ (Fin d) :=
  ∑ i : Fin (d + 1), c (K.points i) • K.barycentricGrad i

/-- Definitional unfolding of `localGrad`. -/
theorem localGrad_def (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (c : EuclideanSpace ℝ (Fin d) → ℝ) :
    localGrad K c = ∑ i : Fin (d + 1), c (K.points i) • K.barycentricGrad i := rfl

/-- The local $P_1$ gradient of a constant function vanishes. -/
@[simp] theorem localGrad_const (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (a : ℝ) :
    localGrad K (fun _ ↦ a) = 0 := by
  rw [localGrad_def, ← Finset.smul_sum, K.sum_barycentricGrad, smul_zero]

/-- Edge-difference expansion of `K.volume * ⟪localGrad K α, localGrad K β⟫`. -/
theorem volume_mul_inner_localGrad_eq_sum_pairs
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (α β : EuclideanSpace ℝ (Fin d) → ℝ) :
    K.volume * ⟪localGrad K α, localGrad K β⟫ =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
        if i < j then (-K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫) *
          ((α (K.points i) - α (K.points j)) * (β (K.points i) - β (K.points j))) else 0 := by
  let w (i j : Fin (d + 1)) : ℝ := -K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫
  let a (i : Fin (d + 1)) : ℝ := α (K.points i); let b (i : Fin (d + 1)) : ℝ := β (K.points i)
  have hrow : ∀ i, ∑ j : Fin (d + 1), w i j = 0 := fun i ↦ by
    simp_rw [w, ← Finset.mul_sum, ← inner_sum, K.sum_barycentricGrad, inner_zero_right, mul_zero]
  have hcol : ∀ j, ∑ i : Fin (d + 1), w i j = 0 := fun j ↦ by
    simp_rw [w, ← Finset.mul_sum, ← sum_inner, K.sum_barycentricGrad, inner_zero_left, mul_zero]
  have hdouble : (2 : ℝ) * ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      (if i < j then w i j * ((a i - a j) * (b i - b j)) else 0) =
      ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * ((a i - a j) * (b i - b j)) := by
    rw [two_mul]; conv_lhs => rhs; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, h.not_gt]
    · simp
    · simp only [h.not_gt, ↓reduceIte, zero_add, h, w, real_inner_comm (K.barycentricGrad j)]; ring
  have hexpand : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * ((a i - a j) * (b i - b j)) =
      2 * (K.volume * ⟪localGrad K α, localGrad K β⟫) := by
    simp_rw [show ∀ i j, w i j * ((a i - a j) * (b i - b j)) =
        w i j * (a i * b i) + w i j * (a j * b j) - (w i j * (a i * b j) + w i j * (a j * b i))
      from fun i j ↦ by ring, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * (a i * b i)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by rw [← Finset.sum_mul, hrow i, zero_mul]
    have h2 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * (a j * b j)) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [← Finset.sum_mul, hcol j, zero_mul]
    have h3 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * (a i * b j)) =
        -(K.volume * ⟪localGrad K α, localGrad K β⟫) := by
      rw [← neg_inj, neg_neg, localGrad_def, localGrad_def, sum_inner]
      simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [w, a, b]; ring
    have h4 : (∑ i : Fin (d + 1), ∑ j : Fin (d + 1), w i j * (a j * b i)) =
        -(K.volume * ⟪localGrad K α, localGrad K β⟫) := by
      rw [Finset.sum_comm, ← h3]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
        simp only [w, real_inner_comm (K.barycentricGrad j)]
    rw [h1, h2, h3, h4]; ring
  linarith

private lemma neg_volume_mul_inner_dim_one (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1) :
    -K.volume * ⟪K.barycentricGrad 0, K.barycentricGrad 1⟫ = K.volume⁻¹ := by
  have hsum := K.sum_barycentricGrad; rw [Fin.sum_univ_two] at hsum
  have hg1 : K.barycentricGrad 1 = -K.barycentricGrad 0 := eq_neg_of_add_eq_zero_right hsum
  have hnorm : ‖K.barycentricGrad 0‖ = K.volume⁻¹ := by
    rw [K.norm_barycentricGrad_eq_faceOpposite_volume_div 0]; simp [Affine.Simplex.volume_eq_one]
  rw [hg1, inner_neg_right, mul_neg, neg_mul, neg_neg, real_inner_self_eq_norm_sq, hnorm]
  field_simp [K.volume_pos.ne']

private lemma volume_eq_two_div_dim_mul_face_mul_projTriangle (hd : 2 ≤ d)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : i ≠ j)
    {hS : Finset.card ({i, j}ᶜ : Finset (Fin (d + 1))) = (d - 2) + 1}
    {idx0 : Fin (d + 1)} (hidx0 : idx0 = ({i, j}ᶜ : Finset (Fin (d + 1))).orderEmbOfFin hS 0)
    (fIdx : Fin (d - 2) ⊕ Fin 2 → {k : Fin (d + 1) // k ≠ idx0})
    (hfIdx_inj : Function.Injective fIdx)
    (hfIdx_inl : ∀ r : Fin (d - 2),
      (fIdx (Sum.inl r)).1 = ({i, j}ᶜ : Finset (Fin (d + 1))).orderEmbOfFin hS r.succ)
    (hfIdx_inr0 : (fIdx (Sum.inr 0)).1 = i) (hfIdx_inr1 : (fIdx (Sum.inr 1)).1 = j)
    (T2 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) 2)
    (hT2_0 : T2.points 0 = 0)
    (hT2_1 : T2.points 1 =
      (vectorSpan ℝ (Set.range (K.face hS).points))ᗮ.starProjection
        (K.points i - (K.face hS).points 0))
    (hT2_2 : T2.points 2 =
      (vectorSpan ℝ (Set.range (K.face hS).points))ᗮ.starProjection
        (K.points j - (K.face hS).points 0)) :
    (d : ℝ) * ((d : ℝ) - 1) * K.volume = 2 * (K.face hS).volume * T2.volume := by
  let κ := K.face hS
  let p₀ : EuclideanSpace ℝ (Fin d) := κ.points 0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ (Set.range κ.points)
  let π := Wᗮ.starProjection
  let finEquiv : Fin (d - 2) ⊕ Fin 2 ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (by omega : d - 2 + 2 = d))
  let uVecs : Fin (d - 2) → EuclideanSpace ℝ (Fin d) := fun r ↦ κ.points r.succ - p₀
  let v2Vecs : Fin 2 → EuclideanSpace ℝ (Fin d) := ![K.points i - p₀, K.points j - p₀]
  let zVecs : Fin 2 → EuclideanSpace ℝ (Fin d) := ![π (K.points i - p₀), π (K.points j - p₀)]
  have hproj_W : ∀ k : Fin 2,
      W.starProjection (v2Vecs k) ∈ Submodule.span ℝ (Set.range uVecs) := fun k ↦ by
    rw [span_edgeVecs_sub_zero κ]; exact W.starProjection_apply_mem _
  choose C hC using fun k : Fin 2 ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hproj_W k)
  let L : Matrix (Fin (d - 2) ⊕ Fin 2) (Fin (d - 2) ⊕ Fin 2) ℝ :=
    Matrix.fromBlocks 1 0 (-Matrix.of fun k r ↦ C k r) 1
  have hL_eq : L * Matrix.gram ℝ (Sum.elim uVecs v2Vecs) * Lᵀ =
      Matrix.gram ℝ (Sum.elim uVecs zVecs) := by
    have hvec : ∀ p, ∑ q, L p q • Sum.elim uVecs v2Vecs q = Sum.elim uVecs zVecs p := by
      rintro (r | k)
      · rw [Fintype.sum_sum_type]
        have h1 : (∑ q : Fin (d - 2), L (Sum.inl r) (Sum.inl q) • uVecs q) = uVecs r :=
          (Finset.sum_eq_single r (fun q _ hqr ↦ by simp [L, hqr.symm]) (by simp)).trans
            (by simp [L])
        have h2 : (∑ q : Fin 2, L (Sum.inl r) (Sum.inr q) • v2Vecs q) = 0 :=
          Finset.sum_eq_zero fun q _ ↦ by simp [L]
        simp [h1, h2]
      · rw [Fintype.sum_sum_type, Fin.sum_univ_two]
        have h1 : (∑ q : Fin (d - 2), L (Sum.inr k) (Sum.inl q) • uVecs q) =
            -W.starProjection (v2Vecs k) := by
          simp [L, neg_smul, Finset.sum_neg_distrib, hC k]
        have h2 : L (Sum.inr k) (Sum.inr 0) • v2Vecs 0 +
            L (Sum.inr k) (Sum.inr 1) • v2Vecs 1 = v2Vecs k := by
          fin_cases k <;> simp [L]
        simp only [Sum.elim_inl, Sum.elim_inr] at h1 h2 ⊢; rw [h1, h2]
        have hdk :=
          sub_eq_of_eq_add' (W.starProjection_add_starProjection_orthogonal (v2Vecs k)).symm
        have hz : Wᗮ.starProjection (v2Vecs k) = zVecs k := by fin_cases k <;> rfl
        rw [← hz, ← hdk]; abel
    ext a b
    calc (L * Matrix.gram ℝ (Sum.elim uVecs v2Vecs) * Lᵀ) a b
        = ∑ q, (∑ r, L a r * ⟪Sum.elim uVecs v2Vecs r, Sum.elim uVecs v2Vecs q⟫) * L b q := by
            simp [Matrix.mul_apply, Matrix.transpose_apply]
      _ = ∑ r, ∑ q, L a r * L b q * ⟪Sum.elim uVecs v2Vecs r, Sum.elim uVecs v2Vecs q⟫ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
            simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ⟪∑ r, L a r • Sum.elim uVecs v2Vecs r, ∑ q, L b q • Sum.elim uVecs v2Vecs q⟫ := by
            simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
      _ = Matrix.gram ℝ (Sum.elim uVecs zVecs) a b := by rw [hvec a, hvec b]; rfl
  have hzW : ∀ k : Fin 2, zVecs k ∈ Wᗮ := fun k ↦ by
    fin_cases k <;> exact Wᗮ.starProjection_apply_mem _
  have huW : ∀ r : Fin (d - 2), uVecs r ∈ W := fun r ↦ by
    dsimp only [W]; rw [← span_edgeVecs_sub_zero κ]; exact Submodule.subset_span ⟨r, rfl⟩
  have hgram_block : Matrix.gram ℝ (Sum.elim uVecs zVecs) =
      Matrix.fromBlocks (Matrix.gram ℝ uVecs) 0 0 (Matrix.gram ℝ zVecs) := by
    ext (r₁ | k₁) (r₂ | k₂) <;> simp only [Matrix.gram_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    · exact Submodule.inner_right_of_mem_orthogonal (huW r₁) (hzW k₂)
    · exact Submodule.inner_left_of_mem_orthogonal (huW r₂) (hzW k₁)
  have hdet_sum : (Matrix.gram ℝ (Sum.elim uVecs v2Vecs)).det =
      (Matrix.gram ℝ uVecs).det * (Matrix.gram ℝ zVecs).det := by
    have hL_det : L.det = 1 := by
      rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
    have h1 := congrArg Matrix.det hL_eq
    rwa [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL_det, one_mul, mul_one,
      hgram_block, Matrix.det_fromBlocks_zero₁₂] at h1
  let f₀ : Fin d → {k : Fin (d + 1) // k ≠ idx0} := fun m ↦ fIdx (finEquiv.symm m)
  let eIdx : Fin d ≃ {k : Fin (d + 1) // k ≠ idx0} := Equiv.ofBijective f₀
    ((Fintype.bijective_iff_injective_and_card f₀).mpr
      ⟨hfIdx_inj.comp finEquiv.symm.injective, by simp⟩)
  let eFin : Fin d ≃ {b : Fin (d + 1) // b ≠ 0} := Equiv.ofBijective
    (fun m : Fin d ↦ ⟨m.succ, Fin.succ_ne_zero m⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Fin.succ_injective _ (congrArg Subtype.val h), by simp⟩)
  let e₂ : Fin (d + 1) ≃ Fin (d + 1) := (Equiv.optionSubtypeNe idx0).symm.trans
    ((Equiv.optionCongr (eIdx.symm.trans eFin)).trans (Equiv.optionSubtypeNe (0 : Fin (d + 1))))
  have hK_gram : (Matrix.gram ℝ (Sum.elim uVecs v2Vecs)).det =
      ((Nat.factorial d : ℝ) * K.volume) ^ 2 := by
    let K_re := K.reindex e₂
    have hK_re_gram := K_re.det_gram_eq_factorial_mul_volume_sq
    have hpts0 : K_re.points 0 = p₀ := by
      have he2_0 : e₂.symm 0 = idx0 := by
        rw [Equiv.symm_apply_eq]
        dsimp only [e₂, Equiv.trans_apply]
        rw [Equiv.optionSubtypeNe_symm_self, Equiv.optionCongr_apply, Option.map_none,
          Equiv.optionSubtypeNe_none]
      rw [Affine.Simplex.reindex_points, Function.comp_apply, he2_0, hidx0]
      rfl
    have he2_succ (m : Fin d) : e₂.symm m.succ = (f₀ m).1 := by
      rw [Equiv.symm_apply_eq]
      dsimp only [e₂, Equiv.trans_apply]
      rw [Equiv.optionSubtypeNe_symm_of_ne (f₀ m).2, Equiv.optionCongr_apply, Option.map_some,
        Equiv.trans_apply,
        show (⟨(f₀ m).1, (f₀ m).2⟩ : {k : Fin (d + 1) // k ≠ idx0}) = eIdx m from rfl,
        Equiv.symm_apply_apply, Equiv.optionSubtypeNe_some]
      rfl
    have hedge_eq : (fun m : Fin d ↦ K_re.points m.succ -ᵥ K_re.points 0) =
        (Sum.elim uVecs v2Vecs) ∘ finEquiv.symm := by
      funext m
      rw [vsub_eq_sub, show K_re.points m.succ = K.points (f₀ m).1 from
        congrArg K.points (he2_succ m), hpts0]
      rcases hmf : finEquiv.symm m with r | k
      · simp only [Function.comp_apply, f₀, hmf, Sum.elim_inl, hfIdx_inl r]
        rfl
      · have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
        rcases hk with rfl | rfl
        · simp [f₀, hmf, v2Vecs, hfIdx_inr0]
        · simp [f₀, hmf, v2Vecs, hfIdx_inr1]
    have hsubm : Matrix.gram ℝ (fun m : Fin d ↦ K_re.points m.succ -ᵥ K_re.points 0) =
        (Matrix.gram ℝ (Sum.elim uVecs v2Vecs)).submatrix finEquiv.symm finEquiv.symm := by
      rw [hedge_eq]; rfl
    rw [hsubm, Matrix.det_submatrix_equiv_self] at hK_re_gram
    simpa [K_re, K.volume_reindex e₂] using hK_re_gram
  have hκ_gram : (Matrix.gram ℝ uVecs).det = ((Nat.factorial (d - 2) : ℝ) * κ.volume) ^ 2 := by
    simpa [uVecs, p₀, vsub_eq_sub] using κ.det_gram_eq_factorial_mul_volume_sq
  have hT2_gram : (Matrix.gram ℝ zVecs).det = ((Nat.factorial 2 : ℝ) * T2.volume) ^ 2 := by
    have hz : (fun k : Fin 2 ↦ T2.points k.succ -ᵥ T2.points 0) = zVecs := by
      funext k
      have hk : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      rcases hk with rfl | rfl
      · simp [vsub_eq_sub, hT2_0, hT2_1, zVecs, π, W, κ, p₀]
      · simp [vsub_eq_sub, hT2_0, hT2_2, zVecs, π, W, κ, p₀]
    rw [← hz]; exact T2.det_gram_eq_factorial_mul_volume_sq
  rw [hK_gram, hκ_gram, hT2_gram, ← mul_pow] at hdet_sum
  have hlin := (sq_eq_sq₀ (by positivity) (by positivity)).mp hdet_sum
  have hfac : (Nat.factorial d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * (Nat.factorial (d - 2) : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, d = m + 2 := ⟨d - 2, by omega⟩
    simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
    ring
  have hfac_pos : (Nat.factorial (d - 2) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hfac, show (Nat.factorial 2 : ℝ) = 2 by norm_num] at hlin
  exact mul_left_cancel₀ hfac_pos (by linarith :
    (Nat.factorial (d - 2) : ℝ) * ((d : ℝ) * ((d : ℝ) - 1) * K.volume) =
      (Nat.factorial (d - 2) : ℝ) * (2 * κ.volume * T2.volume))

/-- General `d`-dimensional Xu–Zikatan identity (`d ≥ 2`). -/
theorem neg_volume_mul_inner_barycentricGrad_of_two_le (hd : 2 ≤ d)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : i ≠ j)
    {hS : Finset.card ({i, j}ᶜ : Finset (Fin (d + 1))) = (d - 2) + 1} :
    -K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫ =
      ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (K.face hS).volume * Real.cot (K.dihedralAngle i j) := by
  let S : Finset (Fin (d + 1)) := ({i, j} : Finset (Fin (d + 1)))ᶜ
  let κ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) (d - 2) := K.face hS
  let p₀ : EuclideanSpace ℝ (Fin d) := κ.points 0
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := vectorSpan ℝ (Set.range κ.points)
  have hWperp_finrank : Module.finrank ℝ Wᗮ = 2 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [κ.independent.finrank_vectorSpan (Fintype.card_fin (d - 2 + 1)),
      finrank_euclideanSpace_fin] at hsum; omega
  let idx0 : Fin (d + 1) := S.orderEmbOfFin hS 0
  have hS_ne : ∀ a : Fin (d - 2 + 1),
      S.orderEmbOfFin hS a ≠ i ∧ S.orderEmbOfFin hS a ≠ j := fun a ↦ by
    have ha := Finset.orderEmbOfFin_mem S hS a
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at ha; exact ha
  have hp₀_ne_i : idx0 ≠ i := (hS_ne 0).1; have hp₀_ne_j : idx0 ≠ j := (hS_ne 0).2
  let fIdx : Fin (d - 2) ⊕ Fin 2 → {k : Fin (d + 1) // k ≠ idx0} := Sum.elim
    (fun r ↦ ⟨S.orderEmbOfFin hS r.succ, fun h ↦
      Fin.succ_ne_zero r ((S.orderEmbOfFin hS).injective (Fin.ext (congrArg Fin.val h)))⟩)
    (fun k ↦ Fin.cases ⟨i, hp₀_ne_i.symm⟩ (fun _ ↦ ⟨j, hp₀_ne_j.symm⟩) k)
  have hfIdx_inj : Function.Injective fIdx := by
    rintro (r₁ | k₁) (r₂ | k₂) h
    · exact congrArg Sum.inl (Fin.succ_injective _ ((S.orderEmbOfFin hS).injective
        (by simpa [fIdx] using h)))
    · fin_cases k₂ <;> exact absurd (congrArg Subtype.val h)
        (by first | exact (hS_ne r₁.succ).1 | exact (hS_ne r₁.succ).2)
    · fin_cases k₁ <;> exact absurd (congrArg Subtype.val h).symm
        (by first | exact (hS_ne r₂.succ).1 | exact (hS_ne r₂.succ).2)
    · fin_cases k₁ <;> fin_cases k₂ <;> first | rfl |
        exact absurd (congrArg Subtype.val h) hij | exact absurd (congrArg Subtype.val h).symm hij
  let π := Wᗮ.starProjection
  let t2pts : Fin 3 → EuclideanSpace ℝ (Fin d) := ![0, π (K.points i - p₀), π (K.points j - p₀)]
  have ht2_li : LinearIndependent ℝ ![π (K.points i - p₀), π (K.points j - p₀)] := by
    refine Fintype.linearIndependent_iff.mpr fun c hc m ↦ ?_
    have hker : π (c 0 • (K.points i - p₀) + c 1 • (K.points j - p₀)) = 0 := by
      rw [map_add, map_smul, map_smul]; simpa [Fin.sum_univ_two] using hc
    have hmem_W : c 0 • (K.points i - p₀) + c 1 • (K.points j - p₀) ∈ W := by
      have hsub := W.starProjection_add_starProjection_orthogonal
        (c 0 • (K.points i - p₀) + c 1 • (K.points j - p₀))
      change _ + π _ = _ at hsub; rw [hker, add_zero] at hsub
      exact hsub ▸ W.starProjection_apply_mem _
    rw [show W = Submodule.span ℝ (Set.range fun r : Fin (d - 2) ↦ κ.points r.succ - p₀) from
      (span_edgeVecs_sub_zero κ).symm, Submodule.mem_span_range_iff_exists_fun] at hmem_W
    obtain ⟨a, ha⟩ := hmem_W
    have hli_f := ((affineIndependent_iff_linearIndependent_vsub ℝ K.points idx0).mp
      K.independent).comp fIdx hfIdx_inj
    have hcomb : ∑ x : Fin (d - 2) ⊕ Fin 2,
        (Sum.elim a (fun k ↦ -c k) x) • (K.points (fIdx x).1 -ᵥ K.points idx0) = 0 := by
      rw [Fintype.sum_sum_type, Fin.sum_univ_two]
      simp only [Sum.elim_inl, Sum.elim_inr, fIdx, Fin.cases_zero, neg_smul, vsub_eq_sub]
      change (∑ r : Fin (d - 2), a r • (κ.points r.succ - p₀)) +
          (-(c 0 • (K.points i - p₀)) + -(c 1 • (K.points j - p₀))) = 0
      rw [ha]; abel
    have hzero := Fintype.linearIndependent_iff.mp hli_f _ hcomb
    fin_cases m <;> simpa using neg_eq_zero.mp (hzero (Sum.inr _))
  have ht2_ind : AffineIndependent ℝ t2pts := by
    rw [affineIndependent_iff_linearIndependent_sub_zero]
    rwa [show (fun k : Fin 2 ↦ t2pts k.succ - t2pts 0) =
      ![π (K.points i - p₀), π (K.points j - p₀)] by ext k; fin_cases k <;> simp [t2pts]]
  let T2 : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) 2 := ⟨t2pts, ht2_ind⟩
  have hT2_span : vectorSpan ℝ (Set.range T2.points) = Wᗮ := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      have hm : ∀ q : Fin 3, T2.points q ∈ Wᗮ := fun q ↦ by
        fin_cases q <;> [exact Submodule.zero_mem _; exact Wᗮ.starProjection_apply_mem _;
          exact Wᗮ.starProjection_apply_mem _]
      exact Submodule.sub_mem _ (hm a) (hm b)
    · rw [T2.independent.finrank_vectorSpan (Fintype.card_fin 3), hWperp_finrank]
  have hκ_pt : ∀ a, κ.points a = K.points (S.orderEmbOfFin hS a) := fun a ↦ K.face_points hS a
  have hp₀_pt : p₀ = K.points idx0 := hκ_pt 0
  have hgrad_mem_Wperp : ∀ m : Fin (d + 1), m = i ∨ m = j → K.barycentricGrad m ∈ Wᗮ := by
    intro m hm; rw [Submodule.mem_orthogonal]; intro w hw
    have hw' : w ∈ Submodule.span ℝ (Set.range fun r : Fin (d - 2) ↦ κ.points r.succ - p₀) := by
      rwa [span_edgeVecs_sub_zero κ]
    refine Submodule.span_induction ?_ (inner_zero_left _)
      (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun _ _ _ hx ↦ by rw [real_inner_smul_left, hx, mul_zero]) hw'
    rintro _ ⟨r, rfl⟩
    have h1 : S.orderEmbOfFin hS r.succ ≠ m := by
      rcases hm with rfl | rfl <;> [exact (hS_ne r.succ).1; exact (hS_ne r.succ).2]
    have h2 : idx0 ≠ m := by rcases hm with rfl | rfl <;> [exact hp₀_ne_i; exact hp₀_ne_j]
    change ⟪κ.points r.succ - p₀, K.barycentricGrad m⟫ = 0
    rw [real_inner_comm, hκ_pt r.succ, hp₀_pt, ← vsub_eq_sub, K.inner_barycentricGrad_vsub_points]
    simp [h1, h2]
  have hgrad_inner : ∀ {m : Fin (d + 1)} (hm : m = i ∨ m = j) (q : Fin 3),
      ⟪K.barycentricGrad m, T2.points q⟫ =
        if q = 1 then (if i = m then 1 else 0)
        else if q = 2 then (if j = m then 1 else 0) else 0 := by
    intro m hm q
    have hproj : ∀ v, ⟪K.barycentricGrad m, π v⟫ = ⟪K.barycentricGrad m, v⟫ := fun v ↦ by
      nth_rw 2 [← Wᗮ.starProjection_eq_self_iff.mpr (hgrad_mem_Wperp m hm)]
      exact (Wᗮ.inner_starProjection_left_eq_right _ _).symm
    have hp0m : idx0 ≠ m := by rcases hm with rfl | rfl <;> [exact hp₀_ne_i; exact hp₀_ne_j]
    fin_cases q
    · simp [T2, t2pts]
    · change ⟪K.barycentricGrad m, π (K.points i - p₀)⟫ = _
      rw [hproj, hp₀_pt, ← vsub_eq_sub, K.inner_barycentricGrad_vsub_points]; simp [hp0m]
    · change ⟪K.barycentricGrad m, π (K.points j - p₀)⟫ = _
      rw [hproj, hp₀_pt, ← vsub_eq_sub, K.inner_barycentricGrad_vsub_points]; simp [hp0m]
  have hgrad_i : K.barycentricGrad i = T2.barycentricGrad 1 := by
    refine T2.barycentricGrad_eq_of_inner_vsub 1 (hT2_span.symm ▸ hgrad_mem_Wperp i (.inl rfl))
      fun a b ↦ ?_
    rw [vsub_eq_sub, inner_sub_right, hgrad_inner (.inl rfl) a, hgrad_inner (.inl rfl) b]
    fin_cases a <;> fin_cases b <;> simp [hij.symm]
  have hgrad_j : K.barycentricGrad j = T2.barycentricGrad 2 := by
    refine T2.barycentricGrad_eq_of_inner_vsub 2 (hT2_span.symm ▸ hgrad_mem_Wperp j (.inr rfl))
      fun a b ↦ ?_
    rw [vsub_eq_sub, inner_sub_right, hgrad_inner (.inr rfl) a, hgrad_inner (.inr rfl) b]
    fin_cases a <;> fin_cases b <;> simp [hij]
  have hangle : K.dihedralAngle i j =
      EuclideanGeometry.angle (T2.points 1) (T2.points 0) (T2.points 2) := by
    rw [← T2.triangle_dihedralAngle_eq_angle (by decide : (1 : Fin 3) ≠ 2)
      (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)]
    simp [Affine.Simplex.dihedralAngle_def, hgrad_i, hgrad_j]
  have hvol_eq := volume_eq_two_div_dim_mul_face_mul_projTriangle hd K hij rfl fIdx hfIdx_inj
    (fun _ ↦ rfl) rfl rfl T2 rfl rfl rfl
  have hT2_stiff := T2.triangle_volume_mul_inner_barycentricGrad
    (by decide : (1 : Fin 3) ≠ 2) (by decide : (1 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 0)
  rw [← hangle] at hT2_stiff; rw [hgrad_i, hgrad_j]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  calc -K.volume * ⟪T2.barycentricGrad 1, T2.barycentricGrad 2⟫
      = -(((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (2 * κ.volume * T2.volume)) *
          ⟪T2.barycentricGrad 1, T2.barycentricGrad 2⟫ := by rw [← hvol_eq]; field_simp [hd0, hd1]
    _ = -(((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (2 * κ.volume)) *
          (-(1 / 2) * Real.cot (K.dihedralAngle i j)) := by rw [← hT2_stiff]; ring
    _ = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * κ.volume * Real.cot (K.dihedralAngle i j) := by ring

/-- Xu–Zikatan local edge weight `ω_E^K` of an unordered vertex pair `e` on simplex `K`. -/
noncomputable def localEdgeWeight (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) : ℝ :=
  if hd : 2 ≤ d then
    ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if hij : i < j ∧ s(K.points i, K.points j) = e then
        ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (K.face (opp_face_card hd hij.1.ne)).volume *
          Real.cot (K.dihedralAngle i j)
      else 0
  else
    if s(K.points ⟨0, Nat.zero_lt_succ d⟩,
        K.points ⟨min 1 d, Nat.lt_succ_of_le (min_le_right 1 d)⟩) = e then K.volume⁻¹ else 0

/-- Definitional unfolding of `localEdgeWeight`. -/
theorem localEdgeWeight_def (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    (e : Sym2 (EuclideanSpace ℝ (Fin d))) :
    localEdgeWeight K e = if hd : 2 ≤ d then ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
      if hij : i < j ∧ s(K.points i, K.points j) = e then ((d : ℝ) * ((d : ℝ) - 1))⁻¹ *
        (K.face (opp_face_card hd hij.1.ne)).volume * Real.cot (K.dihedralAngle i j) else 0
    else if s(K.points ⟨0, Nat.zero_lt_succ d⟩,
      K.points ⟨min 1 d, Nat.lt_succ_of_le (min_le_right 1 d)⟩) = e then K.volume⁻¹ else 0 := rfl

/-- On an edge `s(K.points i, K.points j)` (`i ≠ j`), `localEdgeWeight` equals
`-K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫`. -/
theorem localEdgeWeight_pair (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {i j : Fin (d + 1)} (hij : i ≠ j) :
    localEdgeWeight K s(K.points i, K.points j) =
      -K.volume * ⟪K.barycentricGrad i, K.barycentricGrad j⟫ := by
  by_cases hd : 2 ≤ d
  · rw [localEdgeWeight_def, dite_eq_left hd]
    wlog hijlt : i < j generalizing i j
    · rw [Sym2.eq_swap, real_inner_comm]
      exact this hij.symm (lt_of_le_of_ne (not_lt.mp hijlt) hij.symm)
    have hsum : (∑ i' : Fin (d + 1), ∑ j' : Fin (d + 1),
        if hij' : i' < j' ∧ s(K.points i', K.points j') = s(K.points i, K.points j) then
          ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (K.face (opp_face_card hd hij'.1.ne)).volume *
            Real.cot (K.dihedralAngle i' j')
        else 0) = ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (K.face (opp_face_card hd hij)).volume *
          Real.cot (K.dihedralAngle i j) := by
      rw [Finset.sum_eq_single i _ (by simp)]
      · rw [Finset.sum_eq_single j _ (by simp)]
        · simp [hijlt]
        · intro j' _ hjj'; split_ifs with hc
          · exact absurd (edge_pair_unique hijlt hc.1 hc.2).2 hjj'
          · rfl
      · intro i' _ hii'; refine Finset.sum_eq_zero fun j' _ ↦ ?_
        split_ifs with hc
        · exact absurd (edge_pair_unique hijlt hc.1 hc.2).1 hii'
        · rfl
    rw [hsum]; exact (neg_volume_mul_inner_barycentricGrad_of_two_le hd K hij).symm
  · have hd1 : d = 1 := by have hpos := Nat.pos_of_ne_zero (NeZero.ne d); omega
    subst hd1; rw [localEdgeWeight_def, dite_eq_right (by omega)]
    have h01 : s(K.points ⟨0, by decide⟩, K.points ⟨min 1 1, by decide⟩) =
        s(K.points i, K.points j) := by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl | exact Sym2.eq_swap
    simp only [h01, ↓reduceIte]
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij |
      exact (neg_volume_mul_inner_dim_one K).symm |
      (rw [real_inner_comm]; exact (neg_volume_mul_inner_dim_one K).symm)

/-- For `2 ≤ d` and `i ≠ j`, `localEdgeWeight K s(K.points i, K.points j)` equals
`((d : ℝ) * (d - 1))⁻¹ * (K.face hS).volume * Real.cot (K.dihedralAngle i j)`. -/
theorem localEdgeWeight_eq_cot_of_two_le (hd : 2 ≤ d)
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {i j : Fin (d + 1)} (hij : i ≠ j)
    {hS : Finset.card ({i, j}ᶜ : Finset (Fin (d + 1))) = (d - 2) + 1} :
    localEdgeWeight K s(K.points i, K.points j) =
      ((d : ℝ) * ((d : ℝ) - 1))⁻¹ * (K.face hS).volume * Real.cot (K.dihedralAngle i j) := by
  rw [localEdgeWeight_pair K hij, neg_volume_mul_inner_barycentricGrad_of_two_le hd K hij]

/-- In dimension `1`, the local edge weight of `s(K.points 0, K.points 1)` equals `K.volume⁻¹`. -/
theorem localEdgeWeight_dim_one (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 1)) 1) :
    localEdgeWeight K s(K.points 0, K.points 1) = K.volume⁻¹ := by
  rw [localEdgeWeight_pair K (by decide : (0 : Fin 2) ≠ 1), neg_volume_mul_inner_dim_one]

/-- If `e` is not an edge of `K`, then `localEdgeWeight K e = 0`. -/
theorem localEdgeWeight_eq_zero_of_not_edge
    (K : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) {e : Sym2 (EuclideanSpace ℝ (Fin d))}
    (he : ∀ i j : Fin (d + 1), i ≠ j → s(K.points i, K.points j) ≠ e) :
    localEdgeWeight K e = 0 := by
  by_cases hd : 2 ≤ d
  · rw [localEdgeWeight_def, dite_eq_left hd]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hij
    · exact absurd hij.2 (he i j hij.1.ne)
    · rfl
  · have hd1 : d = 1 := by have hpos := Nat.pos_of_ne_zero (NeZero.ne d); omega
    subst hd1; rw [localEdgeWeight_def, dite_eq_right (by omega)]
    have h01 : s(K.points ⟨0, by decide⟩, K.points ⟨min 1 1, by decide⟩) =
        s(K.points 0, K.points 1) := rfl
    rw [h01, ite_eq_right_iff]
    intro h
    exact absurd h (he 0 1 (by decide : (0 : Fin 2) ≠ 1))

end SimplexGeometry

end Papers.arxiv_2303_14216

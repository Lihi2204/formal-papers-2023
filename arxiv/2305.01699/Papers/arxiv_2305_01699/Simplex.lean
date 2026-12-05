module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, "On the Growth of Lebesgue
   Constants for Degree One Fekete Points in terms of the Dimension", arXiv:2305.01699,
   https://arxiv.org/abs/2305.01699. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01699.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard

/-!
# Degree-One Interpolation on a Simplex (`K` a Simplex)

This module formalizes Section 1 (*"$K$ a Simplex"*, `Degree1.tex:205-211`) of Len Bos,
*"On the Growth of Lebesgue Constants for Degree One Fekete Points in terms of the Dimension"*
(`arXiv:2305.01699`).

## Main declarations

* `vdmDet_simplex_ne_zero`: the degree-one Vandermonde determinant of the `d + 1` vertices of a
  `d`-simplex in `ℝ^d` is nonzero.
* `lagrangePoly_simplex_affineCombination`: for any barycentric weights `w` with `∑ i, w i = 1`,
  `ℓ_i(∑ j, w_j x_j) = w_i`.
* `lagrangePoly_simplex_eq_zero_of_mem_faceOpposite`: `ℓ_i` vanishes identically on the face
  opposite vertex `i`.
* `lagrangePoly_simplex_nonneg` and `lagrangePoly_simplex_le_one`: `0 ≤ ℓ_i(x) ≤ 1` for every
  `x` in the closed simplex.
* `lebesgueFunction_simplex_eq_one`: `Λ_1(x; X) = ∑ i, |ℓ_i(x)| = ∑ i, ℓ_i(x) = 1` on the
  closed simplex.
* `lebesgueConstant_simplex_eq_one`: `Λ_1(X; K) = 1` for every `d`-simplex `K`.
* `isFejerSet_simplex` and `isFeketeSet_simplex`: the vertices of a simplex form both a degree-one
  Fejér set and a degree-one Fekete set in the closed simplex.

## Source correspondence

`Degree1.tex`:
* Section 1 (`Degree1.tex:205-211`): `vdmDet_simplex_ne_zero`,
  `lagrangePoly_simplex_affineCombination`, `lagrangePoly_simplex_eq_zero_of_mem_faceOpposite`,
  `lagrangePoly_simplex_nonneg`, `lebesgueFunction_simplex_eq_one`,
  `lebesgueConstant_simplex_eq_one`, `isFejerSet_simplex`, and `isFeketeSet_simplex`.
-/

public section

namespace Papers.arxiv_2305_01699

open Finset Matrix
open scoped Affine BigOperators InnerProductSpace

section SimplexInterpolation

variable {d : ℕ}

/-- The degree-one Vandermonde determinant `vdmDet s.points` of the vertices of any `d`-simplex
`s` in `EuclideanSpace ℝ (Fin d)` is nonzero (`Degree1.tex:207`). -/
theorem vdmDet_simplex_ne_zero (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    vdmDet s.points ≠ 0 := by
  rw [vdmDet_def]
  intro hdet
  obtain ⟨c, hc_ne, hc_mul⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  have hsum_zero : ∑ i : Fin (d + 1), c i = 0 := by
    have h0 := congrFun hc_mul 0
    simpa [Matrix.vecMul, dotProduct, vdmMatrix_apply, augVec_zero] using h0
  have hvsub_zero : Finset.univ.weightedVSub s.points c = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ c s.points
      hsum_zero (0 : EuclideanSpace ℝ (Fin d))]
    ext r
    have hr := congrFun hc_mul r.succ
    have hcoord : (∑ i : Fin (d + 1), c i • (s.points i -ᵥ (0 : EuclideanSpace ℝ (Fin d)))) r =
        ∑ i : Fin (d + 1), c i * s.points i r := by
      simp [vsub_eq_sub, smul_eq_mul]
    rw [Finset.weightedVSubOfPoint_apply, hcoord]
    simpa [Matrix.vecMul, dotProduct, vdmMatrix_apply, augVec_succ] using hr
  have hc_all : ∀ i : Fin (d + 1), c i = 0 :=
    (affineIndependent_iff_of_fintype ℝ s.points).mp s.independent c hsum_zero hvsub_zero
  exact hc_ne (funext hc_all)

/-- On the affine span of a `d`-simplex `s`, the degree-one fundamental Lagrange polynomials
recover the barycentric coordinates: `ℓ_i(∑ j, w_j x_j) = w_i` whenever `∑ j, w_j = 1`
(`Degree1.tex:207`). -/
theorem lagrangePoly_simplex_affineCombination
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {w : Fin (d + 1) → ℝ} (hw : ∑ i : Fin (d + 1), w i = 1) (i : Fin (d + 1)) :
    lagrangePoly s.points i (Finset.univ.affineCombination ℝ s.points w) = w i := by
  have hdet := vdmDet_simplex_ne_zero s
  set x : EuclideanSpace ℝ (Fin d) := Finset.univ.affineCombination ℝ s.points w
  have hsum1 : ∑ j : Fin (d + 1), lagrangePoly s.points j x = 1 :=
    sum_lagrangePoly hdet x
  have hcomb : Finset.univ.affineCombination ℝ s.points (fun j ↦ lagrangePoly s.points j x) =
      Finset.univ.affineCombination ℝ s.points w := by
    calc
      Finset.univ.affineCombination ℝ s.points (fun j ↦ lagrangePoly s.points j x)
          = ∑ j : Fin (d + 1), lagrangePoly s.points j x • s.points j :=
            Finset.affineCombination_eq_linear_combination Finset.univ s.points _ hsum1
      _ = x := sum_lagrangePoly_smul_node hdet x
      _ = Finset.univ.affineCombination ℝ s.points w := rfl
  have huniq :=
    (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).mp
      s.independent (fun j ↦ lagrangePoly s.points j x) w hsum1 hw hcomb
  exact congrFun huniq i

/-- Each degree-one fundamental Lagrange polynomial `ℓ_i` vanishes identically on the face of
`s` opposite vertex `i` (`Degree1.tex:207`). -/
theorem lagrangePoly_simplex_eq_zero_of_mem_faceOpposite [NeZero d]
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) (i : Fin (d + 1))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ (s.faceOpposite i).closedInterior) :
    lagrangePoly s.points i x = 0 := by
  have hx_span : x ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) :=
    (s.faceOpposite i).closedInterior_subset_affineSpan hx
  have hx_top : x ∈ affineSpan ℝ (Set.range s.points) :=
    s.affineSpan_faceOpposite_le i hx_span
  obtain ⟨w, hw1, rfl⟩ := eq_affineCombination_of_mem_affineSpan_of_fintype hx_top
  rw [lagrangePoly_simplex_affineCombination s hw1 i]
  exact (s.affineCombination_mem_affineSpan_faceOpposite_iff hw1).mp hx_span

/-- Every degree-one fundamental Lagrange polynomial `ℓ_i` is nonnegative on the closed
simplex `s.closedInterior` (`Degree1.tex:207`). -/
theorem lagrangePoly_simplex_nonneg
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s.closedInterior) (i : Fin (d + 1)) :
    0 ≤ lagrangePoly s.points i x := by
  obtain ⟨w, hw1, hwIcc, rfl⟩ := hx
  rw [lagrangePoly_simplex_affineCombination s hw1 i]
  exact (hwIcc i).1

/-- Every degree-one fundamental Lagrange polynomial `ℓ_i` is bounded above by `1` on the
closed simplex `s.closedInterior` (`Degree1.tex:207`). -/
theorem lagrangePoly_simplex_le_one
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s.closedInterior) (i : Fin (d + 1)) :
    lagrangePoly s.points i x ≤ 1 := by
  obtain ⟨w, hw1, hwIcc, rfl⟩ := hx
  rw [lagrangePoly_simplex_affineCombination s hw1 i]
  exact (hwIcc i).2

/-- On the closed simplex `s.closedInterior`, the degree-one Lebesgue function is identically `1`:
`Λ_1(x; X) = ∑ i, |ℓ_i(x)| = ∑ i, ℓ_i(x) = 1` (`Degree1.tex:208`). -/
theorem lebesgueFunction_simplex_eq_one
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s.closedInterior) :
    lebesgueFunction s.points x = 1 := by
  rw [lebesgueFunction_def]
  have hnorm : ∀ i : Fin (d + 1), ‖lagrangePoly s.points i x‖ = lagrangePoly s.points i x :=
    fun i ↦ Real.norm_of_nonneg (lagrangePoly_simplex_nonneg s hx i)
  simp_rw [hnorm]
  exact sum_lagrangePoly (vdmDet_simplex_ne_zero s) x

/-- The degree-one Lebesgue constant of the vertices of any `d`-simplex `s` on its closed
interior equals `1` (`Degree1.tex:210`). -/
theorem lebesgueConstant_simplex_eq_one
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    lebesgueConstant s.closedInterior s.points = 1 := by
  refine le_antisymm ?_ ?_
  · exact lebesgueConstant_le_of_forall s.nonempty_closedInterior
      fun x hx ↦ (lebesgueFunction_simplex_eq_one s hx).le
  · have h0 : s.points 0 ∈ s.closedInterior := s.point_mem_closedInterior 0
    have hbdd : BddAbove (lebesgueFunction s.points '' s.closedInterior) :=
      ⟨1, by rintro _ ⟨x, hx, rfl⟩; exact (lebesgueFunction_simplex_eq_one s hx).le⟩
    exact (lebesgueFunction_simplex_eq_one s h0).ge.trans (le_lebesgueConstant_of_mem hbdd h0)

/-- Corollary in positive dimension `d + 1 ≥ 1` matching `Λ_1(X; K) = 1` for all `d ≥ 1`
(`Degree1.tex:210`). -/
theorem lebesgueConstant_simplex_eq_one_succ (d : ℕ)
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin (d + 1))) (d + 1)) :
    lebesgueConstant s.closedInterior s.points = 1 :=
  lebesgueConstant_simplex_eq_one s

/-- The vertices of a `d`-simplex form a degree-one Fejér set on `s.closedInterior`. -/
theorem isFejerSet_simplex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsFejerSet s.closedInterior s.points := by
  refine isFejerSet_iff_forall_sum_sq_le_one.mpr
    ⟨s.point_mem_closedInterior, vdmDet_simplex_ne_zero s, fun x hx ↦ ?_⟩
  have hsq_le : ∀ i : Fin (d + 1),
      ‖lagrangePoly s.points i x‖ ^ 2 ≤ lagrangePoly s.points i x := fun i ↦ by
    have h0 : 0 ≤ lagrangePoly s.points i x := lagrangePoly_simplex_nonneg s hx i
    have h1 : lagrangePoly s.points i x ≤ 1 := lagrangePoly_simplex_le_one s hx i
    rw [Real.norm_of_nonneg h0]
    nlinarith
  calc
    ∑ i : Fin (d + 1), ‖lagrangePoly s.points i x‖ ^ 2
        ≤ ∑ i : Fin (d + 1), lagrangePoly s.points i x :=
          Finset.sum_le_sum fun i _ ↦ hsq_le i
    _ = 1 := sum_lagrangePoly (vdmDet_simplex_ne_zero s) x

/-- The vertices of a `d`-simplex are degree-one Fekete points for `s.closedInterior`
(`Degree1.tex:207`). -/
theorem isFeketeSet_simplex
    (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) :
    IsFeketeSet s.closedInterior s.points := by
  refine ⟨s.point_mem_closedInterior, injective_of_vdmDet_ne_zero (vdmDet_simplex_ne_zero s), ?_⟩
  intro Y hY
  choose W hW_sum hW_Icc hW_comb using hY
  let Wmat : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of W
  have hVY : vdmMatrix Y = Wmat * vdmMatrix s.points := by
    ext i k
    refine Fin.cases ?_ (fun r ↦ ?_) k
    · simp [Wmat, Matrix.mul_apply, vdmMatrix_apply, augVec_zero, hW_sum i]
    · have hcoord : (Finset.univ.affineCombination ℝ s.points (W i)) r =
          ∑ j : Fin (d + 1), W i j * s.points j r := by
        rw [Finset.affineCombination_eq_linear_combination Finset.univ s.points (W i) (hW_sum i)]
        simp [smul_eq_mul]
      simp only [vdmMatrix_apply, augVec_succ, Wmat, Matrix.mul_apply, Matrix.of_apply]
      rw [← hcoord, hW_comb i]
  have hdetY : ‖vdmDet Y‖ = ‖Wmat.det‖ * ‖vdmDet s.points‖ := by
    rw [vdmDet_def, vdmDet_def, hVY, Matrix.det_mul, norm_mul]
  rw [hdetY]
  suffices hWdet : ‖Wmat.det‖ ≤ 1 by
    simpa using mul_le_mul_of_nonneg_right hWdet (norm_nonneg (vdmDet s.points))
  let b := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let v : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun i ↦ WithLp.toLp 2 (fun j ↦ Wmat i j)
  have hbdet : b.toBasis.det v = Wmat.det := by
    rw [← Matrix.det_transpose, Module.Basis.det_apply]
    congr 1
  have hhad := b.norm_det_le_prod_norm v
  rw [hbdet] at hhad
  have hrow_norm : ∀ i : Fin (d + 1), ‖v i‖ ≤ 1 := by
    intro i
    rw [← sq_le_one_iff₀ (norm_nonneg _), PiLp.norm_sq_eq_of_L2]
    have hsq_le : ∀ j : Fin (d + 1), ‖v i j‖ ^ 2 ≤ W i j := fun j ↦ by
      have h0 : 0 ≤ W i j := (hW_Icc i j).1
      have h1 : W i j ≤ 1 := (hW_Icc i j).2
      have hvij : v i j = W i j := rfl
      rw [hvij, Real.norm_of_nonneg h0]
      nlinarith
    calc
      ∑ j : Fin (d + 1), ‖v i j‖ ^ 2 ≤ ∑ j : Fin (d + 1), W i j :=
        Finset.sum_le_sum fun j _ ↦ hsq_le j
      _ = 1 := hW_sum i
  refine hhad.trans ?_
  have hprod_le : ∀ t : Finset (Fin (d + 1)), ∏ i ∈ t, ‖v i‖ ≤ 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha]
      exact (mul_le_mul_of_nonneg_right (hrow_norm a)
        (Finset.prod_nonneg fun i _ ↦ norm_nonneg _)).trans (by simpa using ih)
  exact hprod_le Finset.univ

end SimplexInterpolation

end Papers.arxiv_2305_01699

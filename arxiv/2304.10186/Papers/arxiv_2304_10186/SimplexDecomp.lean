module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minho Kim, "Algebraic Characterization of
   the Voronoi Cell Structure of the $A_n$ Lattice", arXiv:2304.10186 (v1),
   https://arxiv.org/abs/2304.10186v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10186.KuhnAndRootGroup

import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Analysis.Convex.Measure

/-!
# Decomposition of the $A_n$ Voronoi Cell into Congruent Simplices

This module formalizes Section 5 (`p.tex:694-831`) of `arXiv:2304.10186v1`:

1. **Fundamental simplex coordinates & linear independence (`eq:verts.simplex.0`,
   `eq:simplex.0`)**: explicit coordinates of `fundVertex n j`, identification with
   `matrixLinearMap (xiMatrix n)` applied to `EuclideanSpace.kuhnVertex (n + 1) j.castSucc`,
   linear independence of any proper subset of columns `{ξ_i | i ∉ J}`, affine independence of
   `fundVertex n`, and the inequality characterization of `permToLinearIsometry σ '' fundSimplex n`.
2. **Simplex decomposition of $V(0)$ (`lem:V.decomp.simplex`)**: the Voronoi cell
   `voronoiCellAn n 0` is characterized by `{x ∈ ℍ₁ | ∀ i j, x i - x j ≤ 1}`, equals the union
   of the `(n + 1)!` congruent simplices `permToLinearIsometry σ '' fundSimplex n` (and over
   `symmMatrixGroup (n + 1)`), with pairwise disjoint subspace interiors inside
   `EuclideanSpace.zeroSumHyperplane (n + 1)` and distinct images.
3. **Roof face and vertex enumeration (`p.tex:764-830`)**: characterization of `fundRoof n` for
   `1 ≤ n`, exact enumeration of the `2 ^ (n + 1) - 2` extreme points of `voronoiCellAn n 0`
   for `1 ≤ n`, and explicit vertex sets for `n = 2` (`6` vertices) and `n = 3` (`14` vertices).

## Main declarations

- `fundVertex_apply`, `fundVertex_eq_xiMatrix_kuhnVertex`, `affineIndependent_fundVertex`:
  vertex coordinates and affine independence (`p.tex:727-743`).
- `linearIndependent_xiVec_subtype`, `voronoiCellAn_zero_iff_sub_le_one`: linear independence of
  proper subsets of `ξ_i` and coordinate characterization of `V(0)`.
- `voronoiCellAn_zero_eq_iUnion_fundSimplex`, `disjoint_interior_subspace_fundSimplex`,
  `injective_perm_image_fundSimplex`, `aeDisjoint_subspace_fundSimplex`: `lem:V.decomp.simplex`
  (`p.tex:721-777`).
- `extremePoints_voronoiCellAn_zero`, `ncard_extremePoints_voronoiCellAn_zero`,
  `extremePoints_voronoiCellAn_two`, `extremePoints_voronoiCellAn_three`: vertex enumeration
  (`p.tex:783-830`).

## Formalization Notes

None for Section 5.
-/

public section

open Finset Function MeasureTheory Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_10186

/-! ### 1. Subspace preimage helper, vertex coordinates, and linear independence -/

section FundamentalSimplex

/-- Preimage of a set `s ⊆ ℝ^{n+1}` inside `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
def subspacePreimage (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    Set (EuclideanSpace.zeroSumHyperplane (n + 1)) :=
  (Subtype.val : EuclideanSpace.zeroSumHyperplane (n + 1) → EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' s

/-- Definitional unfolding of `subspacePreimage`. -/
theorem subspacePreimage_def (n : ℕ) (s : Set (EuclideanSpace ℝ (Fin (n + 1)))) :
    subspacePreimage n s =
      (Subtype.val : EuclideanSpace.zeroSumHyperplane (n + 1) →
        EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' s := by
  rfl

/-- Membership characterization for `subspacePreimage`. -/
@[simp, grind =]
theorem mem_subspacePreimage_iff {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    {x : EuclideanSpace.zeroSumHyperplane (n + 1)} :
    x ∈ subspacePreimage n s ↔ (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ s :=
  Iff.rfl

/-- `subspacePreimage` preserves convexity. -/
theorem convex_subspacePreimage {n : ℕ} {s : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hs : Convex ℝ s) : Convex ℝ (subspacePreimage n s) :=
  hs.linear_preimage (EuclideanSpace.zeroSumHyperplane (n + 1)).subtype

/-- Every column `xiVec n i` equals `EuclideanSpace.single i 1 - (n + 1)⁻¹ • allOnesVec (n + 1)`. -/
theorem xiVec_eq_single_sub_smul_allOnesVec (n : ℕ) (i : Fin (n + 1)) :
    xiVec n i =
      EuclideanSpace.single i (1 : ℝ) - ((n : ℝ) + 1)⁻¹ • allOnesVec (n + 1) := by
  ext k
  simp [xiVec_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, eq_comm]

/-- Any proper subset of `{xiVec n i | i : Fin (n + 1)}` (excluding a nonempty `J`) is
linearly independent over `ℝ` (`p.tex:881`). -/
theorem linearIndependent_xiVec_subtype (n : ℕ) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    LinearIndependent ℝ (fun i : {i : Fin (n + 1) // i ∉ J} ↦ xiVec n i.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  obtain ⟨j₀, hj₀⟩ := hJ
  have hcoord (k : Fin (n + 1)) :
      (∑ r : {i : Fin (n + 1) // i ∉ J}, c r • xiVec n r.1) k = 0 := by
    rw [hc]; rfl
  have hsum_c : ∑ r : {i : Fin (n + 1) // i ∉ J}, c r = 0 := by
    have h0 := hcoord j₀
    rw [WithLp.ofLp_sum] at h0
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, xiVec_apply] at h0
    have hneq (r : {i : Fin (n + 1) // i ∉ J}) : j₀ ≠ r.1 := fun h ↦ r.2 (h ▸ hj₀)
    simp_rw [hneq, ite_false, zero_sub, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul,
      neg_eq_zero, mul_eq_zero] at h0
    rcases h0 with hsum0 | hinv
    · exact hsum0
    · exfalso
      have hpos : ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
      exact hpos hinv
  have hk := hcoord i.1
  rw [WithLp.ofLp_sum] at hk
  simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, xiVec_apply, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_c, zero_mul, sub_zero] at hk
  have hsingle : ∑ r : {i : Fin (n + 1) // i ∉ J},
      c r * (if i.1 = r.1 then (1 : ℝ) else 0) = c i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro r _ hr
      have hne : i.1 ≠ r.1 := fun h ↦ hr (Subtype.ext h.symm)
      simp [hne]
    · intro hi; exact False.elim (hi (Finset.mem_univ _))
  rw [hsingle] at hk
  exact hk

/-- Explicit coordinate formula for the vertices `fundVertex n j` of `σ₀` (`eq:verts.simplex.0`,
`p.tex:727-743`). -/
theorem fundVertex_apply (n : ℕ) (j i : Fin (n + 1)) :
    fundVertex n j i =
      if (i : ℕ) < (j : ℕ) then ((n + 1 - (j : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1)
      else -((j : ℕ) : ℝ) / ((n : ℝ) + 1) := by
  have hsum_eval : fundVertex n j i =
      ∑ k : Fin (n + 1), if (k : ℕ) < (j : ℕ) then xiVec n k i else 0 := by
    rw [fundVertex_def, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> simp
  rw [hsum_eval]
  simp only [xiVec_apply]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hcard : (Finset.univ.filter fun k : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)).card = (j : ℕ) := by
    have hfilt : (Finset.univ.filter fun k : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)) = Finset.Iio j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact Fin.lt_def.symm
    rw [hfilt, Fin.card_Iio]
  have hterm : ∑ k : Fin (n + 1),
      (if (k : ℕ) < (j : ℕ) then (if i = k then (1 : ℝ) else 0) - ((n : ℝ) + 1)⁻¹ else 0) =
      (if (i : ℕ) < (j : ℕ) then (1 : ℝ) else 0) -
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ (k : ℕ) < (j : ℕ)),
          ((n : ℝ) + 1)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_sub_distrib]
    congr 1
    by_cases hij : (i : ℕ) < (j : ℕ)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, Finset.sum_eq_single i]
      · simp
      · intro k _ hk; simp [hk.symm]
      · intro hi; exfalso; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, Finset.sum_eq_zero]
      intro k hk
      have hkj : (k : ℕ) < (j : ℕ) := (Finset.mem_filter.mp hk).2
      have hik : i ≠ k := fun h ↦ hij (h ▸ hkj)
      simp [hik]
  rw [hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  by_cases hij : (i : ℕ) < (j : ℕ)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hij h, ite_eq_left_iff.mpr fun h ↦ absurd hij h]
    have hjle : (j : ℕ) ≤ n + 1 := j.isLt.le
    rw [Nat.cast_sub hjle]
    push_cast
    field_simp [hne]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij, ite_eq_right_iff.mpr fun h ↦ absurd h hij]
    field_simp [hne]
    ring

/-- Projection formula `v_j = Ξ u_j` (`p.tex:729`, `p.tex:1510-1514`). -/
theorem fundVertex_eq_xiMatrix_kuhnVertex (n : ℕ) (j : Fin (n + 1)) :
    fundVertex n j =
      matrixLinearMap (xiMatrix n) (EuclideanSpace.kuhnVertex (n + 1) j.castSucc) := by
  ext i
  rw [fundVertex_def, WithLp.ofLp_sum, matrixLinearMap_apply, Matrix.mulVec, dotProduct]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change (if (k : ℕ) < (j : ℕ) then xiVec n k else 0) i =
    xiMatrix n i k * EuclideanSpace.kuhnVertex (n + 1) j.castSucc k
  rw [EuclideanSpace.kuhnVertex_apply, Fin.val_castSucc, xiMatrix_apply]
  by_cases hkj : (k : ℕ) < (j : ℕ)
  · simp only [hkj, ↓reduceIte, xiVec_apply]
    ring
  · simp only [hkj, ↓reduceIte]
    change (0 : EuclideanSpace ℝ (Fin (n + 1))) i = _
    simp

/-- Projection of the top Kuhn vertex `u_{n+1} = 𝟏` via `Ξ` is `0` (`p.tex:1512`). -/
theorem xiMatrix_kuhnVertex_last (n : ℕ) :
    matrixLinearMap (xiMatrix n) (EuclideanSpace.kuhnVertex (n + 1) (Fin.last (n + 1))) = 0 := by
  ext i
  rw [matrixLinearMap_apply, EuclideanSpace.kuhnVertex_last]
  change (xiMatrix n *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ))) i = 0
  rw [xiMatrix_mulVec_one, Pi.zero_apply]

/-- Every vertex `fundVertex n j` lies in `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem fundVertex_mem_zeroSumHyperplane (n : ℕ) (j : Fin (n + 1)) :
    fundVertex n j ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
  rw [fundVertex_eq_xiMatrix_kuhnVertex]
  exact matrixLinearMap_xiMatrix_mem_zeroSumHyperplane n _

/-- The fundamental simplex `fundSimplex n` is contained in
`EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem fundSimplex_subset_zeroSumHyperplane (n : ℕ) :
    fundSimplex n ⊆ (EuclideanSpace.zeroSumHyperplane (n + 1) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  rw [fundSimplex_def]
  refine convexHull_min (fun x hx ↦ ?_) (EuclideanSpace.zeroSumHyperplane (n + 1)).convex
  obtain ⟨j, rfl⟩ := hx
  exact fundVertex_mem_zeroSumHyperplane n j

/-- Successive differences of `fundVertex n` recover `xiVec n k.castSucc`. -/
@[simp]
theorem fundVertex_succ_sub_castSucc (n : ℕ) (k : Fin n) :
    fundVertex n k.succ - fundVertex n k.castSucc = xiVec n k.castSucc := by
  rw [fundVertex_eq_xiMatrix_kuhnVertex, fundVertex_eq_xiMatrix_kuhnVertex, ← map_sub]
  have hcast : k.succ.castSucc = k.castSucc.succ := rfl
  rw [hcast, EuclideanSpace.kuhnVertex_succ_sub_castSucc]
  ext i
  rw [matrixLinearMap_apply, Matrix.mulVec, dotProduct, xiVec_apply]
  simp [PiLp.single_apply, xiMatrix_apply]

/-- The `n + 1` vertices `fundVertex n` are affinely independent over `ℝ`. -/
theorem affineIndependent_fundVertex (n : ℕ) : AffineIndependent ℝ (fundVertex n) := by
  rw [affineIndependent_iff_linearIndependent_vsub ℝ (fundVertex n) 0]
  have hlin0 : LinearIndependent ℝ (fun j : Fin n ↦ fundVertex n j.succ - fundVertex n 0) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hexpand : ∀ j : Fin n,
        fundVertex n j.succ - fundVertex n 0 =
          ∑ k : Fin n, if (k : ℕ) ≤ (j : ℕ) then xiVec n k.castSucc else 0 := by
      intro j
      rw [fundVertex_zero, sub_zero, fundVertex_def]
      rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last n : Fin (n + 1)).1 < j.succ.1 := by
        simp only [Fin.val_last, Fin.val_succ]; omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [Fin.val_castSucc, Fin.val_succ]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; omega
      · exfalso; omega
      · rfl
    have hsum_xi : ∑ k : Fin n, (∑ j : Fin n, if (k : ℕ) ≤ (j : ℕ) then c j else 0) •
        xiVec n k.castSucc = 0 := by
      calc ∑ k : Fin n, (∑ j : Fin n, if (k : ℕ) ≤ (j : ℕ) then c j else 0) •
            xiVec n k.castSucc
          = ∑ k : Fin n, ∑ j : Fin n,
              (if (k : ℕ) ≤ (j : ℕ) then c j else 0) • xiVec n k.castSucc := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_smul]
        _ = ∑ j : Fin n, ∑ k : Fin n,
              (if (k : ℕ) ≤ (j : ℕ) then c j else 0) • xiVec n k.castSucc := Finset.sum_comm
        _ = ∑ j : Fin n, c j • (fundVertex n j.succ - fundVertex n 0) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [hexpand j, Finset.smul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs <;> simp
        _ = 0 := hc
    have hxi_ind : LinearIndependent ℝ (fun k : Fin n ↦ xiVec n k.castSucc) := by
      have hJ : ({Fin.last n} : Finset (Fin (n + 1))).Nonempty := Finset.singleton_nonempty _
      have hsub := linearIndependent_xiVec_subtype n hJ
      let e : Fin n ≃ {i : Fin (n + 1) // i ∉ ({Fin.last n} : Finset (Fin (n + 1)))} :=
        { toFun := fun k ↦ ⟨k.castSucc, Finset.notMem_singleton.mpr (Fin.castSucc_lt_last k).ne⟩
          invFun := fun r ↦
            ⟨r.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.1.isLt)
              (fun heq ↦ r.2 (Finset.mem_singleton.mpr (Fin.ext (by simp [heq]))))⟩
          left_inv := fun k ↦ Fin.ext rfl
          right_inv := fun r ↦ Subtype.ext (Fin.ext rfl) }
      exact hsub.comp e e.injective
    have hcoeff := (Fintype.linearIndependent_iff.mp hxi_ind) _ hsum_xi
    rcases n with _ | m
    · exact Fin.elim0 i
    · induction i using Fin.reverseInduction with
      | last =>
        have h0 := hcoeff (Fin.last m)
        have hsub : (∑ j : Fin (m + 1), if (Fin.last m : ℕ) ≤ (j : ℕ) then c j else 0) =
            c (Fin.last m) := by
          rw [Finset.sum_eq_single (Fin.last m)]
          · simp
          · intro j _ hj
            have hle : ¬ (Fin.last m : ℕ) ≤ (j : ℕ) := by
              have hlt := j.isLt
              have hne : j.1 ≠ m := Fin.val_ne_of_ne hj
              simp only [Fin.val_last]; omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
        rw [hsub] at h0
        exact h0
      | cast k ih =>
        have hk1 := hcoeff k.castSucc
        have hk2 := hcoeff k.succ
        have hsplit : (∑ j : Fin (m + 1), if (k.castSucc : ℕ) ≤ (j : ℕ) then c j else 0) =
            c k.castSucc +
              ∑ j : Fin (m + 1), if (k.succ : ℕ) ≤ (j : ℕ) then c j else 0 := by
          have hterm (j : Fin (m + 1)) :
              (if (k.castSucc : ℕ) ≤ (j : ℕ) then c j else 0) =
                (if j = k.castSucc then c k.castSucc else 0) +
                  (if (k.succ : ℕ) ≤ (j : ℕ) then c j else 0) := by
            simp only [Fin.val_castSucc, Fin.val_succ]
            by_cases hj : j = k.castSucc
            · subst hj; simp
            · have hne : j.1 ≠ k.1 := Fin.val_ne_of_ne hj
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj, zero_add]
              by_cases hle : k.1 ≤ j.1
              · have hle' : k.1 + 1 ≤ j.1 := by omega
                simp [hle, hle']
              · have hle' : ¬ k.1 + 1 ≤ j.1 := by omega
                simp [hle, hle']
          simp_rw [hterm, Finset.sum_add_distrib]
          simp
        rw [hsplit, hk2, add_zero] at hk1
        exact hk1
  let f : {x : Fin (n + 1) // x ≠ 0} → Fin n := fun j ↦
    ⟨j.1.1 - 1, by have h1 := j.1.isLt; have h0 := Fin.pos_iff_ne_zero.mpr j.2; omega⟩
  have heq : (fun j : {x : Fin (n + 1) // x ≠ 0} ↦ fundVertex n j.1 -ᵥ fundVertex n 0) =
      (fun i : Fin n ↦ fundVertex n i.succ - fundVertex n 0) ∘ f := by
    ext ⟨j, hj⟩ m
    have hjpos : 0 < j.1 := Fin.pos_iff_ne_zero.mpr hj
    have hsucc : (f ⟨j, hj⟩).succ = j := Fin.ext (by dsimp [f]; omega)
    simp [vsub_eq_sub, hsucc]
  rw [heq]
  refine hlin0.comp f fun a b hab ↦ Subtype.ext (Fin.ext ?_)
  have ha : 0 < a.1.1 := Fin.pos_iff_ne_zero.mpr a.2
  have hb : 0 < b.1.1 := Fin.pos_iff_ne_zero.mpr b.2
  have hval := congrArg Fin.val hab
  dsimp only [f] at hval
  omega

/-- Every element of `fundSimplex n` is the `Ξ`-projection of `kuhnSimplex (n + 1)`. -/
theorem fundSimplex_eq_xiMatrix_image_kuhnSimplex (n : ℕ) :
    fundSimplex n = matrixLinearMap (xiMatrix n) '' EuclideanSpace.kuhnSimplex (n + 1) := by
  rw [fundSimplex_def, EuclideanSpace.kuhnSimplex_def, LinearMap.image_convexHull]
  congr 1
  ext y
  simp only [Set.mem_range, Set.mem_image]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨EuclideanSpace.kuhnVertex (n + 1) j.castSucc, ⟨j.castSucc, rfl⟩,
      (fundVertex_eq_xiMatrix_kuhnVertex n j).symm⟩
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    by_cases hj : j = Fin.last (n + 1)
    · subst hj
      exact ⟨0, by rw [xiMatrix_kuhnVertex_last, fundVertex_zero]⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
      exact ⟨k, fundVertex_eq_xiMatrix_kuhnVertex n k⟩

/-- Coordinate inequality characterization of `fundSimplex n`. -/
theorem mem_fundSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ fundSimplex n ↔
      x ∈ EuclideanSpace.zeroSumHyperplane (n + 1) ∧
        Antitone (fun i : Fin (n + 1) ↦ x i) ∧
        x 0 - x (Fin.last n) ≤ 1 := by
  constructor
  · intro hx
    rw [fundSimplex_def] at hx
    refine convexHull_min (t := {y : EuclideanSpace ℝ (Fin (n + 1)) |
      y ∈ EuclideanSpace.zeroSumHyperplane (n + 1) ∧
        Antitone (fun i : Fin (n + 1) ↦ y i) ∧
        y 0 - y (Fin.last n) ≤ 1}) ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      refine ⟨fundVertex_mem_zeroSumHyperplane n j, fun i₁ i₂ hi ↦ ?_, ?_⟩
      · dsimp only
        rw [fundVertex_apply, fundVertex_apply]
        have hi' : (i₁ : ℕ) ≤ (i₂ : ℕ) := hi
        split_ifs with h2 h1 h1
        · exact le_rfl
        · exfalso; exact h1 (lt_of_le_of_lt hi' h2)
        · have hpos : 0 ≤ ((n + 1 - (j : ℕ) : ℕ) : ℝ) / ((n : ℝ) + 1) := by positivity
          have hneg : -((j : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 0 :=
            div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg _)) (by positivity)
          exact hneg.trans hpos
        · exact le_rfl
      · rw [fundVertex_apply, fundVertex_apply]
        have hlast : ¬ (Fin.last n : ℕ) < (j : ℕ) := by
          have hj := j.isLt; simp only [Fin.val_last]; omega
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
        by_cases hj0 : (0 : ℕ) < (j : ℕ)
        · simp only [Fin.val_zero, hj0, ↓reduceIte]
          have hjle : (j : ℕ) ≤ n + 1 := j.isLt.le
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          rw [Nat.cast_sub hjle]
          push_cast
          have h1 : (((n : ℝ) + 1 - (j : ℝ)) / ((n : ℝ) + 1)) -
              (-((j : ℝ) / ((n : ℝ) + 1))) = 1 := by
            field_simp [hne]; ring
          rw [neg_div, h1]
        · simp only [Fin.val_zero, hj0, ↓reduceIte]
          norm_num
    · intro a ha b hb s t hs ht hst
      refine ⟨(EuclideanSpace.zeroSumHyperplane (n + 1)).convex ha.1 hb.1 hs ht hst,
        fun i₁ i₂ hi ↦ ?_, ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (ha.2.1 hi) hs)
          (mul_le_mul_of_nonneg_left (hb.2.1 hi) ht)
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hdiff :
            (s * a 0 + t * b 0) - (s * a (Fin.last n) + t * b (Fin.last n)) =
              s * (a 0 - a (Fin.last n)) + t * (b 0 - b (Fin.last n)) := by
          ring
        rw [hdiff]
        calc s * (a 0 - a (Fin.last n)) + t * (b 0 - b (Fin.last n))
            ≤ s * 1 + t * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left ha.2.2 hs)
                (mul_le_mul_of_nonneg_left hb.2.2 ht)
          _ = 1 := by linarith
  · rintro ⟨hxSum, hxAnti, hxSpan⟩
    rw [fundSimplex_eq_xiMatrix_image_kuhnSimplex]
    let y : EuclideanSpace ℝ (Fin (n + 1)) := x - x (Fin.last n) • allOnesVec (n + 1)
    have hy : y ∈ EuclideanSpace.kuhnSimplex (n + 1) := by
      rw [EuclideanSpace.mem_kuhnSimplex_iff, EuclideanSpace.mem_unitCube_iff]
      refine ⟨fun i ↦ ?_, fun i₁ i₂ hi ↦ ?_⟩
      · have hle1 : x (Fin.last n) ≤ x i := hxAnti (Fin.le_last i)
        have hle2 : x i ≤ x 0 := hxAnti (Fin.zero_le i)
        simp only [y, PiLp.sub_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one,
          Set.mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · simp only [y, PiLp.sub_apply, PiLp.smul_apply, allOnesVec_apply, smul_eq_mul, mul_one]
        linarith [hxAnti hi]
    refine ⟨y, hy, ?_⟩
    have hones : matrixLinearMap (xiMatrix n) (allOnesVec (n + 1)) = 0 := by
      ext i
      rw [matrixLinearMap_apply, allOnesVec_def]
      change (xiMatrix n *ᵥ (fun _ : Fin (n + 1) ↦ (1 : ℝ))) i = 0
      rw [xiMatrix_mulVec_one, Pi.zero_apply]
    rw [map_sub, map_smul, matrixLinearMap_xiMatrix_eq_self hxSum, hones, smul_zero, sub_zero]

/-- Coordinate inequality characterization of permuted fundamental simplices
`permToLinearIsometry σ '' fundSimplex n` (`p.tex:756-763`). -/
theorem mem_image_perm_fundSimplex_iff {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ permToLinearIsometry σ '' fundSimplex n ↔
      x ∈ EuclideanSpace.zeroSumHyperplane (n + 1) ∧
        Antitone (fun i : Fin (n + 1) ↦ x (σ i)) ∧
        x (σ 0) - x (σ (Fin.last n)) ≤ 1 := by
  have himg : x ∈ permToLinearIsometry σ '' fundSimplex n ↔
      permToLinearIsometry σ⁻¹ x ∈ fundSimplex n := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hinv : permToLinearIsometry σ⁻¹ (permToLinearIsometry σ y) = y := by
        ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
      rwa [hinv]
    · intro hx
      refine ⟨permToLinearIsometry σ⁻¹ x, hx, ?_⟩
      ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
  rw [himg, mem_fundSimplex_iff]
  have hsum : (permToLinearIsometry σ⁻¹ x ∈ EuclideanSpace.zeroSumHyperplane (n + 1)) ↔
      (x ∈ EuclideanSpace.zeroSumHyperplane (n + 1)) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff, EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp only [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
    rw [Equiv.sum_comp σ fun i ↦ x i]
  have hcoord : ∀ i : Fin (n + 1), permToLinearIsometry σ⁻¹ x i = x (σ i) := fun i ↦ by
    simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
  simp_rw [hcoord, hsum]

end FundamentalSimplex

/-! ### 2. Voronoi cell characterization and `lem:V.decomp.simplex` -/

section VoronoiSimplexDecomp

private lemma abs_le_sq_of_int (z : ℤ) : |(z : ℝ)| ≤ (z : ℝ) ^ 2 := by
  rcases eq_or_ne z 0 with rfl | hz
  · norm_num
  · have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz
    calc |(z : ℝ)| = 1 * |(z : ℝ)| := (one_mul _).symm
      _ ≤ |(z : ℝ)| * |(z : ℝ)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ = (z : ℝ) ^ 2 := by rw [← sq, sq_abs]

/-- **Coordinate characterization of $V(0)$**: a vector `x ∈ ℝ^{n+1}` belongs to
`voronoiCellAn n 0` iff `∑ x_i = 0` and `x i - x j ≤ 1` for all `i, j` (`p.tex:704-777`). -/
theorem voronoiCellAn_zero_iff_sub_le_one {n : ℕ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ voronoiCellAn n 0 ↔
      x ∈ EuclideanSpace.zeroSumHyperplane (n + 1) ∧ ∀ i j : Fin (n + 1), x i - x j ≤ 1 := by
  rw [mem_voronoiCellAn_iff, EuclideanSpace.mem_zeroSumHyperplane_iff]
  constructor
  · rintro ⟨hdist, hxSum⟩
    refine ⟨hxSum, fun i j ↦ ?_⟩
    by_cases hij : i = j
    · subst hij; norm_num
    · let r : EuclideanSpace ℝ (Fin (n + 1)) :=
        EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)
      have hr_mem : r ∈ anLattice n := by
        rw [anLattice_eq_span_anRoots]
        exact Submodule.subset_span (mem_anRoots_iff.mpr ⟨i, j, hij, rfl⟩)
      have hr := hdist r hr_mem
      rw [dist_zero_right, dist_eq_norm] at hr
      have hsq : ‖x‖ ^ 2 ≤ ‖x - r‖ ^ 2 := by
        nlinarith [norm_nonneg x, norm_nonneg (x - r)]
      have hnr : ‖r‖ ^ 2 = 2 := by
        rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single]
        have hperp : ⟪EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
          rw [PiLp.inner_apply]
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          by_cases hki : k = i
          · subst hki; simp [hij]
          · simp [PiLp.single_apply, hki]
        rw [hperp]; norm_num
      have hinner : ⟪x, r⟫ = x i - x j := by
        dsimp only [r]
        rw [inner_sub_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
        simp
      rw [norm_sub_sq_real, hnr, hinner] at hsq
      linarith
  · rintro ⟨hxSum, hxDiff⟩
    refine ⟨fun q hq ↦ ?_, hxSum⟩
    rw [dist_zero_right, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_sq_real]
    suffices h : 2 * ⟪x, q⟫ ≤ ‖q‖ ^ 2 by linarith
    rw [mem_anLattice_iff] at hq
    choose z hz using hq.1
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty x
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty x
    let c : ℝ := (m + M) / 2
    obtain ⟨im, _, him⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
    obtain ⟨iM, _, hiM⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
    have hMm : M - m ≤ 1 := by
      dsimp [M, m]
      rw [hiM, him]
      exact hxDiff iM im
    have hxc (i : Fin (n + 1)) : |x i - c| ≤ 1 / 2 := by
      have hle : x i ≤ M := Finset.le_sup' x (Finset.mem_univ i)
      have hge : m ≤ x i := Finset.inf'_le x (Finset.mem_univ i)
      rw [abs_le]
      exact ⟨by dsimp [c]; linarith, by dsimp [c]; linarith⟩
    have hdot : ⟪x, q⟫ = ∑ i : Fin (n + 1), (x i - c) * q i := by
      rw [PiLp.inner_apply]
      simp_rw [RCLike.inner_apply, conj_trivial, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        hq.2, mul_zero, sub_zero]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    have hnormq : ‖q‖ ^ 2 = ∑ i : Fin (n + 1), q i ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, sq]
    rw [hdot, hnormq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 2 * ((x i - c) * q i) ≤ 2 * (|x i - c| * |q i|) := by
      have hab : (x i - c) * q i ≤ |x i - c| * |q i| := by
        rw [← abs_mul]; exact le_abs_self _
      linarith
    have h2 : 2 * (|x i - c| * |q i|) ≤ |q i| := by
      have hqnonneg : 0 ≤ |q i| := abs_nonneg _
      nlinarith [hxc i]
    have h3 : |q i| ≤ q i ^ 2 := by
      rw [hz i]
      exact abs_le_sq_of_int (z i)
    linarith

/-- **Simplex decomposition (`lem:V.decomp.simplex`, `p.tex:721-777`)**: `voronoiCellAn n 0` is
the union of the `(n + 1)!` images of `fundSimplex n` under `Equiv.Perm (Fin (n + 1))`. -/
theorem voronoiCellAn_zero_eq_iUnion_fundSimplex (n : ℕ) :
    voronoiCellAn n 0 =
      ⋃ σ : Equiv.Perm (Fin (n + 1)), permToLinearIsometry σ '' fundSimplex n := by
  ext x
  rw [voronoiCellAn_zero_iff_sub_le_one, Set.mem_iUnion]
  constructor
  · rintro ⟨hxSum, hxDiff⟩
    refine ⟨Tuple.sortDesc x.ofLp, (mem_image_perm_fundSimplex_iff _).mpr ?_⟩
    exact ⟨hxSum, Tuple.antitone_sortDesc x.ofLp, hxDiff _ _⟩
  · rintro ⟨σ, hx⟩
    rw [mem_image_perm_fundSimplex_iff] at hx
    refine ⟨hx.1, fun i j ↦ ?_⟩
    have hi : x i ≤ x (σ 0) := by
      have h0 : x (σ (σ.symm i)) ≤ x (σ 0) := hx.2.1 (Fin.zero_le _)
      simpa using h0
    have hj : x (σ (Fin.last n)) ≤ x j := by
      have hl : x (σ (Fin.last n)) ≤ x (σ (σ.symm j)) := hx.2.1 (Fin.le_last _)
      simpa using hl
    linarith [hx.2.2]

/-- **Matrix-group form of `lem:V.decomp.simplex`**: `voronoiCellAn n 0` is the union over
`symmMatrixGroup (n + 1)`. -/
theorem voronoiCellAn_zero_eq_iUnion_symmMatrixGroup (n : ℕ) :
    voronoiCellAn n 0 =
      ⋃ M : symmMatrixGroup (n + 1),
        matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n := by
  rw [voronoiCellAn_zero_eq_iUnion_fundSimplex n]
  let e := permMulEquivSymmMatrixGroup (n + 1)
  rw [← e.surjective.iUnion_comp]
  refine Set.iUnion_congr fun σ ↦ ?_
  rw [permMulEquivSymmMatrixGroup_coe, matrixLinearMap_permMatrix_eq]

private lemma strictAnti_of_mem_interior_subspace_fundSimplex {n : ℕ}
    (σ : Equiv.Perm (Fin (n + 1))) {y : EuclideanSpace.zeroSumHyperplane (n + 1)}
    (hy : y ∈ interior (subspacePreimage n (permToLinearIsometry σ '' fundSimplex n))) :
    StrictAnti (fun i : Fin (n + 1) ↦ (y : EuclideanSpace ℝ (Fin (n + 1))) (σ i)) := by
  have hy_mem :=
    (mem_image_perm_fundSimplex_iff σ).mp (mem_subspacePreimage_iff.mp (interior_subset hy))
  rw [mem_interior] at hy
  obtain ⟨U, hUsub, hUopen, hyU⟩ := hy
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen y hyU
  intro i j hij
  refine lt_of_le_of_ne (hy_mem.2.1 hij.le) fun heq ↦ ?_
  let d : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single (σ j) (1 : ℝ) - EuclideanSpace.single (σ i) (1 : ℝ)
  have hd_mem : d ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp [d, PiLp.sub_apply, PiLp.single_apply, Finset.sum_sub_distrib]
  have hd_norm : ‖d‖ ≤ 2 := by
    calc ‖d‖ ≤ ‖EuclideanSpace.single (σ j) (1 : ℝ)‖ + ‖EuclideanSpace.single (σ i) (1 : ℝ)‖ :=
          norm_sub_le _ _
      _ = 1 + 1 := by rw [PiLp.norm_single, PiLp.norm_single]; norm_num
      _ = 2 := by norm_num
  let z : EuclideanSpace.zeroSumHyperplane (n + 1) := y + (r / 4) • ⟨d, hd_mem⟩
  have hz_ball : z ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    change ‖(r / 4) • d‖ < r
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r / 4) * ‖d‖ ≤ (r / 4) * 2 := mul_le_mul_of_nonneg_left hd_norm (by positivity)
      _ = r / 2 := by ring
      _ < r := half_lt_self hrpos
  have hz_anti :=
    ((mem_image_perm_fundSimplex_iff σ).mp
      (mem_subspacePreimage_iff.mp (hUsub (hrball hz_ball)))).2.1
  have hle : (z : EuclideanSpace ℝ (Fin (n + 1))) (σ j) ≤
      (z : EuclideanSpace ℝ (Fin (n + 1))) (σ i) := hz_anti hij.le
  have hne : σ j ≠ σ i := σ.injective.ne hij.ne'
  have hzj : (z : EuclideanSpace ℝ (Fin (n + 1))) (σ j) =
      (y : EuclideanSpace ℝ (Fin (n + 1))) (σ j) + r / 4 := by
    change y.1 (σ j) + (r / 4) * (EuclideanSpace.single (σ j) (1 : ℝ) (σ j) -
      EuclideanSpace.single (σ i) (1 : ℝ) (σ j)) = y.1 (σ j) + r / 4
    simp [hne]
  have hzi : (z : EuclideanSpace ℝ (Fin (n + 1))) (σ i) =
      (y : EuclideanSpace ℝ (Fin (n + 1))) (σ i) - r / 4 := by
    change y.1 (σ i) + (r / 4) * (EuclideanSpace.single (σ j) (1 : ℝ) (σ i) -
      EuclideanSpace.single (σ i) (1 : ℝ) (σ i)) = y.1 (σ i) - r / 4
    simp [hne.symm]
    ring
  linarith

private lemma interior_subspace_fundSimplex_nonempty (n : ℕ) :
    (interior (subspacePreimage n (fundSimplex n))).Nonempty := by
  let y0 : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 fun i : Fin (n + 1) ↦ ((n : ℝ) - 2 * (i : ℝ)) / (2 * ((n : ℝ) + 1))
  have hy0_sum : y0 ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    have hsum_id : ∑ i : Fin (n + 1), (i : ℝ) = ((n : ℝ) * ((n : ℝ) + 1)) / 2 := by
      have hnat : (∑ i ∈ Finset.range (n + 1), i) * 2 = (n + 1) * n := by
        simpa [Nat.add_sub_cancel] using Finset.sum_range_id_mul_two (n + 1)
      have hfin : ∑ i : Fin (n + 1), (i : ℕ) = ∑ i ∈ Finset.range (n + 1), i :=
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) (n + 1)
      have hcast : ((∑ i : Fin (n + 1), (i : ℕ) : ℕ) : ℝ) * 2 = ((n + 1 : ℕ) : ℝ) * n := by
        exact_mod_cast (hfin.symm ▸ hnat)
      push_cast at hcast
      linarith
    have hmul : ∑ i : Fin (n + 1), ((n : ℝ) - 2 * (i : ℝ)) = 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, hsum_id]
      push_cast; ring
    simp only [y0, div_eq_mul_inv, ← Finset.sum_mul, hmul, zero_mul]
  let y : EuclideanSpace.zeroSumHyperplane (n + 1) := ⟨y0, hy0_sum⟩
  let r : ℝ := 1 / (4 * ((n : ℝ) + 1))
  have hrpos : 0 < r := by positivity
  refine ⟨y, mem_interior.mpr ⟨Metric.ball y r, fun z hz ↦ ?_, Metric.isOpen_ball,
    Metric.mem_ball_self hrpos⟩⟩
  rw [mem_subspacePreimage_iff, mem_fundSimplex_iff]
  have hdist (k : Fin (n + 1)) : |z.1 k - y.1 k| < r := by
    have hz_norm : ‖z.1 - y.1‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z.1 - y.1) k)
      hz_norm
  refine ⟨z.2, fun i₁ i₂ hi ↦ ?_, ?_⟩
  · rcases eq_or_lt_of_le hi with rfl | hlt
    · exact le_rfl
    · have hi' : ((i₁ : ℝ) + 1) ≤ (i₂ : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hy_gap : y.1 i₂ + 1 / ((n : ℝ) + 1) ≤ y.1 i₁ := by
        dsimp [y, y0]
        have h1 : (((n : ℝ) - 2 * (i₂ : ℝ)) / (2 * ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)) =
            ((n : ℝ) - 2 * (i₂ : ℝ) + 2) / (2 * ((n : ℝ) + 1)) := by
          field_simp [hpos.ne']
        rw [h1]
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      have h1 := (abs_lt.mp (hdist i₁)).1
      have h2 := (abs_lt.mp (hdist i₂)).2
      have hgap2 : 2 * r < 1 / ((n : ℝ) + 1) := by
        dsimp [r]
        rw [← sub_pos]
        have heq : 1 / ((n : ℝ) + 1) - 2 * (1 / (4 * ((n : ℝ) + 1))) =
            1 / (2 * ((n : ℝ) + 1)) := by
          field_simp [hpos.ne']; ring
        rw [heq]
        positivity
      linarith
  · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hy_diff : y.1 0 - y.1 (Fin.last n) = (n : ℝ) / ((n : ℝ) + 1) := by
      dsimp [y, y0]
      change ((n : ℝ) - 2 * ((0 : Fin (n + 1)) : ℕ)) / (2 * ((n : ℝ) + 1)) -
        ((n : ℝ) - 2 * ((Fin.last n : Fin (n + 1)) : ℕ)) / (2 * ((n : ℝ) + 1)) = _
      rw [Fin.val_zero, Fin.val_last]
      push_cast
      field_simp [hpos.ne']; ring
    have h0 := (abs_lt.mp (hdist 0)).2
    have hl := (abs_lt.mp (hdist (Fin.last n))).1
    have hsum_bd : 2 * r + (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      dsimp [r]
      have hle : ((2 * ((n : ℝ) + 1))⁻¹ + (n : ℝ) / ((n : ℝ) + 1)) ≤ 1 := by
        field_simp [hpos.ne']
        linarith
      calc 2 * (1 / (4 * ((n : ℝ) + 1))) + (n : ℝ) / ((n : ℝ) + 1)
          = (2 * ((n : ℝ) + 1))⁻¹ + (n : ℝ) / ((n : ℝ) + 1) := by
            field_simp [hpos.ne']; ring
        _ ≤ 1 := hle
    linarith

/-- **Pairwise disjointness of simplex interiors (`lem:V.decomp.simplex`)**: distinct permutations
`σ₁ ≠ σ₂` yield disjoint interiors inside `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem disjoint_interior_subspace_fundSimplex {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (n + 1))}
    (hne : σ₁ ≠ σ₂) :
    Disjoint
      (interior (subspacePreimage n (permToLinearIsometry σ₁ '' fundSimplex n)))
      (interior (subspacePreimage n (permToLinearIsometry σ₂ '' fundSimplex n))) := by
  classical
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hs₁ := strictAnti_of_mem_interior_subspace_fundSimplex σ₁ hx₁
  have hs₂ := strictAnti_of_mem_interior_subspace_fundSimplex σ₂ hx₂
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ σ₁ i ≠ σ₂ i
  have hSne : S.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hS
    apply hne
    ext i
    by_contra hi
    have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun h ↦ hi (congrArg Fin.val h)⟩
    rw [hS] at hmem
    exact Finset.notMem_empty i hmem
  let i₀ : Fin (n + 1) := S.min' hSne
  have hi₀_ne : σ₁ i₀ ≠ σ₂ i₀ := (Finset.mem_filter.mp (S.min'_mem hSne)).2
  have hlt_eq : ∀ j : Fin (n + 1), j < i₀ → σ₁ j = σ₂ j := by
    intro j hj
    by_contra hjne
    exact (not_le_of_gt hj) (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩))
  let k₂ : Fin (n + 1) := σ₂.symm (σ₁ i₀)
  have hk₂_gt : i₀ < k₂ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h := hlt_eq k₂ hlt
      rw [Equiv.apply_symm_apply] at h
      exact hlt.ne (σ₁.injective h)
    · exact hi₀_ne ((Equiv.apply_symm_apply σ₂ (σ₁ i₀)).symm.trans (congrArg σ₂ heq))
  let k₁ : Fin (n + 1) := σ₁.symm (σ₂ i₀)
  have hk₁_gt : i₀ < k₁ := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hlt | heq
    · have h := (hlt_eq k₁ hlt).symm
      rw [Equiv.apply_symm_apply] at h
      exact hlt.ne (σ₂.injective h)
    · exact hi₀_ne ((congrArg σ₁ heq).symm.trans (Equiv.apply_symm_apply σ₁ (σ₂ i₀)))
  have hlt1 : (x : EuclideanSpace ℝ (Fin (n + 1))) (σ₁ i₀) <
      (x : EuclideanSpace ℝ (Fin (n + 1))) (σ₂ i₀) := by
    have h := hs₂ hk₂_gt
    simpa [k₂] using h
  have hlt2 : (x : EuclideanSpace ℝ (Fin (n + 1))) (σ₂ i₀) <
      (x : EuclideanSpace ℝ (Fin (n + 1))) (σ₁ i₀) := by
    have h := hs₁ hk₁_gt
    simpa [k₁] using h
  linarith

/-- Distinct permutations yield distinct simplex cells `(n + 1)!` in total
(`lem:V.decomp.simplex`). -/
theorem injective_perm_image_fundSimplex (n : ℕ) :
    Function.Injective fun σ : Equiv.Perm (Fin (n + 1)) ↦
      permToLinearIsometry σ '' fundSimplex n := by
  intro σ₁ σ₂ heq
  dsimp only at heq
  by_contra hne
  have hdisj := disjoint_interior_subspace_fundSimplex hne
  rw [← heq, disjoint_self] at hdisj
  obtain ⟨y, hy⟩ := interior_subspace_fundSimplex_nonempty n
  have hmem₁ : ∀ z : EuclideanSpace.zeroSumHyperplane (n + 1),
      permToLinearIsometry σ₁ z.1 ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := fun z ↦ by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp_rw [permToLinearIsometry_apply]
    rw [Equiv.sum_comp σ₁.symm fun i ↦ z.1 i]
    exact (EuclideanSpace.mem_zeroSumHyperplane_iff z.1).mp z.2
  have hmem₂ : ∀ z : EuclideanSpace.zeroSumHyperplane (n + 1),
      permToLinearIsometry σ₁⁻¹ z.1 ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := fun z ↦ by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp_rw [permToLinearIsometry_apply]
    rw [Equiv.sum_comp σ₁⁻¹.symm fun i ↦ z.1 i]
    exact (EuclideanSpace.mem_zeroSumHyperplane_iff z.1).mp z.2
  let e : EuclideanSpace.zeroSumHyperplane (n + 1) ≃ₜ
      EuclideanSpace.zeroSumHyperplane (n + 1) :=
    { toFun := fun z ↦ ⟨permToLinearIsometry σ₁ z.1, hmem₁ z⟩
      invFun := fun z ↦ ⟨permToLinearIsometry σ₁⁻¹ z.1, hmem₂ z⟩
      left_inv := fun z ↦ Subtype.ext (by
        ext i; simp [permToLinearIsometry_apply, show σ₁⁻¹.symm = σ₁ from rfl])
      right_inv := fun z ↦ Subtype.ext (by
        ext i; simp [permToLinearIsometry_apply, show σ₁⁻¹.symm = σ₁ from rfl])
      continuous_toFun := Continuous.subtype_mk
        ((permToLinearIsometry σ₁).continuous.comp continuous_subtype_val) hmem₁
      continuous_invFun := Continuous.subtype_mk
        ((permToLinearIsometry σ₁⁻¹).continuous.comp continuous_subtype_val) hmem₂ }
  have himg : e '' subspacePreimage n (fundSimplex n) =
      subspacePreimage n (permToLinearIsometry σ₁ '' fundSimplex n) := by
    ext z
    simp only [Set.mem_image, mem_subspacePreimage_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w.1, hw, rfl⟩
    · rintro ⟨w, hw, hweq⟩
      have hwsum : w ∈ EuclideanSpace.zeroSumHyperplane (n + 1) :=
        fundSimplex_subset_zeroSumHyperplane n hw
      exact ⟨⟨w, hwsum⟩, hw, Subtype.ext hweq⟩
  have hy' : e y ∈ interior (subspacePreimage n (permToLinearIsometry σ₁ '' fundSimplex n)) := by
    rw [← himg, ← e.image_interior]
    exact ⟨y, hy, rfl⟩
  rw [hdisj] at hy'
  exact hy'

/-- Almost-everywhere disjointness of the `(n + 1)!` simplices inside
`EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem aeDisjoint_subspace_fundSimplex {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin (n + 1))}
    (hne : σ₁ ≠ σ₂) :
    AEDisjoint volume
      (subspacePreimage n (permToLinearIsometry σ₁ '' fundSimplex n))
      (subspacePreimage n (permToLinearIsometry σ₂ '' fundSimplex n)) := by
  have hconv : Convex ℝ (fundSimplex n) := by
    rw [fundSimplex_def]; exact convex_convexHull ℝ _
  have hc₁ : Convex ℝ (subspacePreimage n (permToLinearIsometry σ₁ '' fundSimplex n)) :=
    convex_subspacePreimage (hconv.linear_image (permToLinearIsometry σ₁).toLinearEquiv.toLinearMap)
  have hc₂ : Convex ℝ (subspacePreimage n (permToLinearIsometry σ₂ '' fundSimplex n)) :=
    convex_subspacePreimage (hconv.linear_image (permToLinearIsometry σ₂).toLinearEquiv.toLinearMap)
  exact hc₁.aedisjoint_of_disjoint_interior hc₂ (disjoint_interior_subspace_fundSimplex hne)

/-- All `(n + 1)!` fundamental simplices are pairwise congruent (`lem:V.decomp.simplex`). -/
theorem areCongruent_perm_fundSimplex (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) :
    Set.AreCongruent (fundSimplex n) (permToLinearIsometry σ '' fundSimplex n) :=
  Set.AreCongruent.of_isometry (permToLinearIsometry σ).isometry
    (permToLinearIsometry σ).injective

end VoronoiSimplexDecomp

/-! ### 3. Roof face and extreme-point vertex enumeration (`p.tex:764-830`) -/

section RoofAndVertices

/-- The roof `fundRoof n` is contained in `fundSimplex n`. -/
theorem fundRoof_subset_fundSimplex (n : ℕ) : fundRoof n ⊆ fundSimplex n := by
  rw [fundRoof_def, fundSimplex_def]
  exact convexHull_mono (Set.image_subset_range _ _)

/-- `fundRoof n` equals `{x ∈ fundSimplex n | x 0 - x (Fin.last n) = 1}`
(`p.tex:703-712, 764-772`). -/
theorem fundRoof_eq_inter_hyperplane (n : ℕ) :
    fundRoof n = {x ∈ fundSimplex n | x 0 - x (Fin.last n) = 1} := by
  have hvert_diff (j : Fin (n + 1)) :
      fundVertex n j 0 - fundVertex n j (Fin.last n) = if 0 < (j : ℕ) then 1 else 0 := by
    rw [fundVertex_apply, fundVertex_apply]
    have hlast : ¬ (Fin.last n : ℕ) < (j : ℕ) := by
      have hj := j.isLt; simp only [Fin.val_last]; omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlast]
    by_cases hj : 0 < (j : ℕ)
    · simp only [Fin.val_zero, hj, ↓reduceIte]
      have hjle : (j : ℕ) ≤ n + 1 := j.isLt.le
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      rw [Nat.cast_sub hjle]
      push_cast; field_simp [hne]; ring
    · simp [hj]
  refine Subset.antisymm (fun x hx ↦ ⟨fundRoof_subset_fundSimplex n hx, ?_⟩) (fun x hx ↦ ?_)
  · rw [fundRoof_def] at hx
    refine convexHull_min
      (t := {y : EuclideanSpace ℝ (Fin (n + 1)) | y 0 - y (Fin.last n) = 1}) ?_ ?_ hx
    · rintro _ ⟨j, hj, rfl⟩
      rw [Set.mem_ofPred_eq, hvert_diff j]
      simp [Set.mem_ofPred_eq.mp hj]
    · intro a ha b hb s t _ _ hst
      rw [Set.mem_ofPred_eq] at ha hb ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc (s * a 0 + t * b 0) - (s * a (Fin.last n) + t * b (Fin.last n))
          = s * (a 0 - a (Fin.last n)) + t * (b 0 - b (Fin.last n)) := by ring
        _ = 1 := by rw [ha, hb]; linarith
  · rcases hx with ⟨hxS, hxeq⟩
    rw [fundSimplex_def, mem_convexHull_iff_exists_fintype] at hxS
    obtain ⟨ι, _instFin, w, z, hw0, hw1, hzmem, hxw⟩ := hxS
    choose idx hidx using hzmem
    let α : Fin (n + 1) → ℝ := fun j ↦ ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = j), w k
    have hα0 (j : Fin (n + 1)) : 0 ≤ α j := Finset.sum_nonneg fun k _ ↦ hw0 k
    have hα1 : ∑ j : Fin (n + 1), α j = 1 := by
      rw [← hw1, Finset.sum_fiberwise Finset.univ idx w]
    have hxα : ∑ j : Fin (n + 1), α j • fundVertex n j = x := by
      rw [← hxw]
      have hsum_k : ∀ j : Fin (n + 1), α j • fundVertex n j =
          ∑ k ∈ Finset.univ.filter (fun k ↦ idx k = j), w k • z k := fun j ↦ by
        rw [Finset.sum_smul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkidx : idx k = j := (Finset.mem_filter.mp hk).2
        rw [← hkidx, hidx k]
      simp_rw [hsum_k]
      exact Finset.sum_fiberwise Finset.univ idx (fun k ↦ w k • z k)
    have hdiff_calc : x 0 - x (Fin.last n) =
        ∑ j : Fin (n + 1), if 0 < (j : ℕ) then α j else 0 := by
      rw [← hxα]
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_sub, hvert_diff j]
      split_ifs <;> ring
    have hα_pos_sum : ∑ j : Fin (n + 1), (if 0 < (j : ℕ) then α j else 0) = 1 := by
      linarith
    have hα_zero : α 0 = 0 := by
      have hsplit : ∑ j : Fin (n + 1), α j =
          α 0 + ∑ j : Fin (n + 1), (if 0 < (j : ℕ) then α j else 0) := by
        have hzero : α 0 = ∑ j : Fin (n + 1), if (j : ℕ) = 0 then α j else 0 := by
          rw [Finset.sum_eq_single 0]
          · simp
          · intro j _ hj
            have h0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
            simp [h0]
          · intro h0; exact False.elim (h0 (Finset.mem_univ _))
        rw [hzero, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : j.1 = 0 <;> simp [hj, Nat.pos_iff_ne_zero]
      linarith
    let S : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ 0 < (j : ℕ)
    have hx_sub : ∑ j ∈ S, α j • fundVertex n j = x := by
      rw [← hxα, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin (n + 1) ↦ 0 < (j : ℕ))]
      have hrest : Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ 0 < (j : ℕ)) = {0} := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff, Fin.val_zero]; omega
      rw [hrest, Finset.sum_singleton, hα_zero, zero_smul, add_zero]
    have hαS : ∑ j ∈ S, α j = 1 := by
      rw [← hα_pos_sum, Finset.sum_filter]
    rw [fundRoof_def, ← hx_sub]
    exact (convex_convexHull ℝ _).sum_mem (fun j _ ↦ hα0 j) hαS fun j hj ↦
      subset_convexHull ℝ _ ⟨j, (Finset.mem_filter.mp hj).2, rfl⟩

/-- Coordinate formula for subset sums `∑ j ∈ S, xiVec n j`. -/
theorem sum_xiVec_apply (n : ℕ) (S : Finset (Fin (n + 1))) (k : Fin (n + 1)) :
    (∑ j ∈ S, xiVec n j) k =
      (if k ∈ S then (1 : ℝ) else 0) - (S.card : ℝ) / ((n : ℝ) + 1) := by
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, xiVec_apply, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  · by_cases hk : k ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [hjk.symm]
      · intro hk'; exact False.elim (hk' hk)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, Finset.sum_eq_zero]
      intro j hj
      have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
      simp [hne]

private lemma sum_xiVec_mem_voronoiCellAn_zero (n : ℕ) (S : Finset (Fin (n + 1))) :
    ∑ j ∈ S, xiVec n j ∈ voronoiCellAn n 0 := by
  rw [voronoiCellAn_zero_iff_sub_le_one]
  refine ⟨Submodule.sum_mem _ fun j _ ↦ xiVec_mem_zeroSumHyperplane n j, fun i j ↦ ?_⟩
  rw [sum_xiVec_apply, sum_xiVec_apply]
  split_ifs <;> linarith

/-- For `1 ≤ n`, `voronoiCellAn n 0` is the convex hull of the `2 ^ (n + 1) - 2` nonempty
proper subset sums `∑ j ∈ S, xiVec n j` (`p.tex:783-802, 1535-1536`). -/
theorem voronoiCellAn_zero_eq_convexHull {n : ℕ} (hn : 1 ≤ n) :
    voronoiCellAn n 0 =
      convexHull ℝ {x : EuclideanSpace ℝ (Fin (n + 1)) |
        ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ x = ∑ j ∈ S, xiVec n j} := by
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ x = ∑ j ∈ S, xiVec n j}
  refine Subset.antisymm ?_ (convexHull_min (fun x ⟨S, _, _, hx⟩ ↦
    hx ▸ sum_xiVec_mem_voronoiCellAn_zero n S) ?_)
  · rw [voronoiCellAn_zero_eq_iUnion_fundSimplex n]
    refine Set.iUnion_subset fun σ ↦ ?_
    have hV_perm : (permToLinearIsometry σ) '' V ⊆ V := by
      rintro _ ⟨_, ⟨S, hSne, hSuniv, rfl⟩, rfl⟩
      rw [map_sum]
      refine ⟨S.image σ, hSne.image σ, ?_, ?_⟩
      · intro himg
        apply hSuniv
        ext k
        simp only [Finset.mem_univ, iff_true]
        have hk : σ k ∈ S.image σ := himg ▸ Finset.mem_univ (σ k)
        rcases Finset.mem_image.mp hk with ⟨a, ha, haeq⟩
        exact σ.injective haeq ▸ ha
      · rw [Finset.sum_image (fun a _ b _ h ↦ σ.injective h)]
        refine Finset.sum_congr rfl fun j _ ↦ permToLinearIsometry_xiVec n σ j
    have hfund : fundSimplex n ⊆ convexHull ℝ V := by
      rw [fundSimplex_def]
      refine convexHull_min ?_ (convex_convexHull ℝ V)
      rintro _ ⟨j, rfl⟩
      by_cases hj : (j : ℕ) = 0
      · have hj0 : j = 0 := Fin.ext hj
        rw [hj0, fundVertex_zero]
        have hzero : (0 : EuclideanSpace ℝ (Fin (n + 1))) =
            ∑ k : Fin (n + 1), (((n : ℝ) + 1)⁻¹) • xiVec n k := by
          rw [← Finset.smul_sum, sum_xiVec_eq_zero, smul_zero]
        rw [hzero]
        refine (convex_convexHull ℝ V).sum_mem (fun _ _ ↦ by positivity) ?_ fun k _ ↦
          subset_convexHull ℝ V ⟨{k}, Finset.singleton_nonempty k, ?_, by simp⟩
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
          push_cast; field_simp [hne]
        · intro heq
          have hcard := congrArg Finset.card heq
          simp only [Finset.card_singleton, Finset.card_univ, Fintype.card_fin] at hcard
          omega
      · refine subset_convexHull ℝ V ⟨Finset.univ.filter (fun i : Fin (n + 1) ↦
          (i : ℕ) < (j : ℕ)), ?_, ?_, ?_⟩
        · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hj⟩⟩
        · intro heq
          have hmem :
              Fin.last n ∈ Finset.univ.filter (fun i : Fin (n + 1) ↦ (i : ℕ) < (j : ℕ)) := by
            rw [heq]; exact Finset.mem_univ (Fin.last n)
          have hlt := (Finset.mem_filter.mp hmem).2
          have hjlt := j.isLt
          simp only [Fin.val_last] at hlt
          omega
        · rw [fundVertex_def, Finset.sum_filter]
    calc permToLinearIsometry σ '' fundSimplex n
        ⊆ permToLinearIsometry σ '' convexHull ℝ V := Set.image_mono hfund
      _ = convexHull ℝ (permToLinearIsometry σ '' V) :=
          (permToLinearIsometry σ).toLinearEquiv.toLinearMap.image_convexHull V
      _ ⊆ convexHull ℝ V := convexHull_mono hV_perm
  · intro x hx y hy a b ha hb hab
    rw [voronoiCellAn_zero_iff_sub_le_one] at hx hy ⊢
    refine ⟨(EuclideanSpace.zeroSumHyperplane (n + 1)).convex hx.1 hy.1 ha hb hab, fun i j ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - (a * x j + b * y j)
        = a * (x i - x j) + b * (y i - y j) := by ring
      _ ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.2 i j) ha)
            (mul_le_mul_of_nonneg_left (hy.2 i j) hb)
      _ = 1 := by linarith

/-- **Extreme points of $V(0)$ (`p.tex:783-794`)**: for `1 ≤ n`, the extreme points of
`voronoiCellAn n 0` are precisely the sums `∑ j ∈ S, xiVec n j` over nonempty proper subsets
`S ⊂ Fin (n + 1)`. -/
theorem extremePoints_voronoiCellAn_zero {n : ℕ} (hn : 1 ≤ n) :
    (voronoiCellAn n 0).extremePoints ℝ =
      {x : EuclideanSpace ℝ (Fin (n + 1)) |
        ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ x = ∑ j ∈ S, xiVec n j} := by
  let V : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
    {x | ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ x = ∑ j ∈ S, xiVec n j}
  refine Subset.antisymm ?_ ?_
  · rw [voronoiCellAn_zero_eq_convexHull hn]
    exact extremePoints_convexHull_subset
  · rintro v ⟨S, hSne, hSuniv, rfl⟩
    rw [mem_extremePoints]
    refine ⟨sum_xiVec_mem_voronoiCellAn_zero n S, fun x hx y hy hmem ↦ ?_⟩
    rw [voronoiCellAn_zero_iff_sub_le_one] at hx hy
    obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hmem
    have hcompl_ne : ∃ j₀ : Fin (n + 1), j₀ ∉ S := by
      by_contra hnone
      apply hSuniv
      ext k
      simp only [Finset.mem_univ, iff_true]
      by_contra hk
      exact hnone ⟨k, hk⟩
    obtain ⟨i₀, hi₀⟩ := hSne
    obtain ⟨j₀, hj₀⟩ := hcompl_ne
    have hdiff_eq (i j : Fin (n + 1)) (hi : i ∈ S) (hj : j ∉ S) :
        x i - x j = 1 ∧ y i - y j = 1 := by
      have hv : (∑ r ∈ S, xiVec n r) i - (∑ r ∈ S, xiVec n r) j = 1 := by
        rw [sum_xiVec_apply, sum_xiVec_apply]
        simp [hi, hj]
      have hlin : a * (x i - x j) + b * (y i - y j) = 1 := by
        have hci := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z i) hcomb
        have hcj := congrArg (fun z : EuclideanSpace ℝ (Fin (n + 1)) ↦ z j) hcomb
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hci hcj
        linarith [hv]
      have hxi : x i - x j ≤ 1 := hx.2 i j
      have hyi : y i - y j ≤ 1 := hy.2 i j
      exact ⟨by nlinarith, by nlinarith⟩
    have hx_eq : x = ∑ r ∈ S, xiVec n r := by
      have hin (i : Fin (n + 1)) (hi : i ∈ S) : x i = x j₀ + 1 := by
        linarith [(hdiff_eq i j₀ hi hj₀).1]
      have hout (j : Fin (n + 1)) (hj : j ∉ S) : x j = x j₀ := by
        have h1 := (hdiff_eq i₀ j₀ hi₀ hj₀).1
        have h2 := (hdiff_eq i₀ j hi₀ hj).1
        linarith
      have hsum_x : ((n : ℝ) + 1) * x j₀ + (S.card : ℝ) = 0 := by
        have hsum0 := (EuclideanSpace.mem_zeroSumHyperplane_iff x).mp hx.1
        have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun k ↦ k ∈ S) x
        have hf1 : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∈ S), x k =
            (S.card : ℝ) * (x j₀ + 1) := by
          have hfeq : Finset.univ.filter (fun k ↦ k ∈ S) = S := by ext k; simp
          rw [hfeq]
          calc ∑ k ∈ S, x k = ∑ _k ∈ S, (x j₀ + 1) := Finset.sum_congr rfl hin
            _ = (S.card : ℝ) * (x j₀ + 1) := by rw [Finset.sum_const, nsmul_eq_mul]
        have hf2 : ∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ S), x k =
            ((n + 1 - S.card : ℕ) : ℝ) * x j₀ := by
          calc ∑ k ∈ Finset.univ.filter (fun k ↦ k ∉ S), x k
              = ∑ _k ∈ Finset.univ.filter (fun k ↦ k ∉ S), x j₀ :=
                Finset.sum_congr rfl fun k hk ↦ hout k (Finset.mem_filter.mp hk).2
            _ = ((Finset.univ.filter (fun k : Fin (n + 1) ↦ k ∉ S)).card : ℝ) * x j₀ := by
                simp [nsmul_eq_mul]
            _ = ((n + 1 - S.card : ℕ) : ℝ) * x j₀ := by
                congr 2
                have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
                  (p := fun k : Fin (n + 1) ↦ k ∈ S)
                have hfS : (Finset.univ.filter fun k : Fin (n + 1) ↦ k ∈ S) = S := by
                  ext k; simp
                rw [hfS, Finset.card_univ, Fintype.card_fin] at hc
                omega
        have hle : S.card ≤ n + 1 := by
          simpa using Finset.card_le_univ S
        rw [hsum0, hf1, hf2, Nat.cast_sub hle] at hsplit
        push_cast at hsplit
        linarith
      have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hj0_val : x j₀ = -(S.card : ℝ) / ((n : ℝ) + 1) := by
        exact eq_div_of_mul_eq hne (by linarith)
      ext k
      rw [sum_xiVec_apply]
      by_cases hk : k ∈ S
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hin k hk, hj0_val]
        field_simp [hne]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk, hout k hk, hj0_val]
        ring
    have hy_eq : y = ∑ r ∈ S, xiVec n r := by
      have hsum : a • x + b • y = (a + b) • ∑ r ∈ S, xiVec n r := by
        rw [hab, one_smul]; exact hcomb
      rw [hx_eq, add_smul] at hsum
      have hby : b • y = b • ∑ r ∈ S, xiVec n r := add_left_cancel hsum
      exact smul_right_injective _ hb.ne' hby
    exact ⟨hx_eq, hy_eq⟩

private lemma sum_xiVec_injOn_properNonempty (n : ℕ) :
    Set.InjOn (fun S : Finset (Fin (n + 1)) ↦ ∑ j ∈ S, xiVec n j)
      {S : Finset (Fin (n + 1)) | S.Nonempty ∧ S ≠ Finset.univ} := by
  rintro S₁ ⟨hS₁ne, hS₁u⟩ S₂ ⟨hS₂ne, hS₂u⟩ hEq
  by_contra hne
  have hcoord (k : Fin (n + 1)) :
      (if k ∈ S₁ then (1 : ℝ) else 0) - (S₁.card : ℝ) / ((n : ℝ) + 1) =
        (if k ∈ S₂ then (1 : ℝ) else 0) - (S₂.card : ℝ) / ((n : ℝ) + 1) := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦ v k) hEq
    simpa only [sum_xiVec_apply] using h
  have exists_not_mem (S : Finset (Fin (n + 1))) (hSu : S ≠ Finset.univ) :
      ∃ k : Fin (n + 1), k ∉ S := by
    by_contra hnone
    apply hSu
    ext k; simp only [Finset.mem_univ, iff_true]; by_contra hk; exact hnone ⟨k, hk⟩
  by_cases hsub12 : S₁ ⊆ S₂
  · have hlt : S₁.card < S₂.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub12, hne⟩)
    obtain ⟨k, hk2⟩ := exists_not_mem S₂ hS₂u
    have hk1 : k ∉ S₁ := fun h ↦ hk2 (hsub12 h)
    have hk := hcoord k
    simp only [hk1, hk2, ↓reduceIte, zero_sub, neg_inj] at hk
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcard : (S₁.card : ℝ) = (S₂.card : ℝ) := by
      exact (div_left_inj₀ hpos.ne').mp hk
    have : S₁.card = S₂.card := by exact_mod_cast hcard
    omega
  · by_cases hsub21 : S₂ ⊆ S₁
    · have hlt : S₂.card < S₁.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub21, Ne.symm hne⟩)
      obtain ⟨k, hk1⟩ := exists_not_mem S₁ hS₁u
      have hk2 : k ∉ S₂ := fun h ↦ hk1 (hsub21 h)
      have hk := hcoord k
      simp only [hk1, hk2, ↓reduceIte, zero_sub, neg_inj] at hk
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hcard : (S₁.card : ℝ) = (S₂.card : ℝ) := (div_left_inj₀ hpos.ne').mp hk
      have : S₁.card = S₂.card := by exact_mod_cast hcard
      omega
    · obtain ⟨k₁, hk₁S₁, hk₁S₂⟩ := Finset.not_subset.mp hsub12
      obtain ⟨k₂, hk₂S₂, hk₂S₁⟩ := Finset.not_subset.mp hsub21
      have h1 := hcoord k₁
      have h2 := hcoord k₂
      simp only [hk₁S₁, hk₁S₂, hk₂S₁, hk₂S₂, ↓reduceIte] at h1 h2
      linarith

/-- **Vertex count of $V(0)$ (`p.tex:795-802`)**: for `1 ≤ n`, `voronoiCellAn n 0` has
`2 ^ (n + 1) - 2` extreme points. -/
theorem ncard_extremePoints_voronoiCellAn_zero {n : ℕ} (hn : 1 ≤ n) :
    ((voronoiCellAn n 0).extremePoints ℝ).ncard = 2 ^ (n + 1) - 2 := by
  rw [extremePoints_voronoiCellAn_zero hn]
  let F : Finset (Finset (Fin (n + 1))) := (Finset.univ.powerset.erase ∅).erase Finset.univ
  have hset :
      {x : EuclideanSpace ℝ (Fin (n + 1)) |
        ∃ S : Finset (Fin (n + 1)), S.Nonempty ∧ S ≠ Finset.univ ∧ x = ∑ j ∈ S, xiVec n j} =
      ((F.image fun S : Finset (Fin (n + 1)) ↦ ∑ j ∈ S, xiVec n j :
        Finset (EuclideanSpace ℝ (Fin (n + 1)))) : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, F, Finset.mem_erase,
      Finset.mem_powerset, Finset.subset_univ, and_true, ne_eq]
    constructor
    · rintro ⟨S, h1, h2, rfl⟩; exact ⟨S, ⟨h2, h1.ne_empty⟩, rfl⟩
    · rintro ⟨S, ⟨h2, h1⟩, rfl⟩; exact ⟨S, Finset.nonempty_iff_ne_empty.mpr h1, h2, rfl⟩
  rw [hset, Set.ncard_coe_finset]
  have hinj : Set.InjOn (fun S : Finset (Fin (n + 1)) ↦ ∑ j ∈ S, xiVec n j)
      (F : Set (Finset (Fin (n + 1)))) := by
    refine (sum_xiVec_injOn_properNonempty n).mono fun S hS ↦ ?_
    simp only [Finset.mem_coe, F, Finset.mem_erase, Finset.mem_powerset, Finset.subset_univ,
      and_true] at hS
    exact ⟨Finset.nonempty_iff_ne_empty.mpr hS.2, hS.1⟩
  rw [Finset.card_image_of_injOn hinj]
  have hu : (Finset.univ : Finset (Fin (n + 1))) ∈ Finset.univ.powerset.erase ∅ := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr Finset.Subset.rfl⟩
    intro heq
    have hc := congrArg Finset.card heq
    simp at hc
  have he : (∅ : Finset (Fin (n + 1))) ∈ Finset.univ.powerset :=
    Finset.mem_powerset.mpr (Finset.empty_subset _)
  rw [Finset.card_erase_of_mem hu, Finset.card_erase_of_mem he, Finset.card_powerset,
    Finset.card_univ, Fintype.card_fin]
  rfl

/-- Explicit `6` vertices of `voronoiCellAn 2 0` (`p.tex:805-815`). -/
theorem extremePoints_voronoiCellAn_two :
    (voronoiCellAn 2 0).extremePoints ℝ =
      {x | ∃ i : Fin 3, x = xiVec 2 i ∨ x = -xiVec 2 i} := by
  rw [extremePoints_voronoiCellAn_zero (by decide)]
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hSne, hSuniv, rfl⟩
    have hcard : S.card = 1 ∨ S.card = 2 := by
      have hpos : 0 < S.card := hSne.card_pos
      have hlt : S.card < 3 := by
        have hle : S.card ≤ 3 := by simpa using Finset.card_le_univ S
        refine Nat.lt_of_le_of_ne hle fun heq ↦ hSuniv (Finset.eq_univ_of_card S (by simpa))
      omega
    rcases hcard with h1 | h2
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact ⟨i, Or.inl (by simp)⟩
    · have hc1 : Sᶜ.card = 1 := by
        rw [Finset.card_compl, Fintype.card_fin, h2]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      refine ⟨i, Or.inr ?_⟩
      have htot : ∑ j ∈ S, xiVec 2 j + ∑ j ∈ Sᶜ, xiVec 2 j = 0 := by
        rw [Finset.sum_add_sum_compl, sum_xiVec_eq_zero]
      rw [hi, Finset.sum_singleton] at htot
      exact eq_neg_of_add_eq_zero_left htot
  · rintro ⟨i, rfl | rfl⟩
    · refine ⟨{i}, Finset.singleton_nonempty i, ?_, by simp⟩
      intro heq
      have hc := congrArg Finset.card heq
      simp at hc
    · have hcard : ({i} : Finset (Fin 3))ᶜ.card = 2 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      refine ⟨({i} : Finset (Fin 3))ᶜ, Finset.card_pos.mp (by omega), ?_, ?_⟩
      · intro heq
        have hc := congrArg Finset.card heq
        rw [hcard, Finset.card_univ, Fintype.card_fin] at hc
        omega
      · have h := Finset.sum_add_sum_compl ({i} : Finset (Fin 3)) (fun j ↦ xiVec 2 j)
        rw [sum_xiVec_eq_zero, Finset.sum_singleton] at h
        exact (eq_neg_of_add_eq_zero_right h).symm

/-- Explicit `14` vertices of `voronoiCellAn 3 0` (`p.tex:816-830`). -/
theorem extremePoints_voronoiCellAn_three :
    (voronoiCellAn 3 0).extremePoints ℝ =
      {x | ∃ i : Fin 4, x = xiVec 3 i ∨ x = -xiVec 3 i} ∪
        {x | ∃ i : Fin 4, i ≠ 0 ∧
          (x = xiVec 3 0 + xiVec 3 i ∨ x = -(xiVec 3 0 + xiVec 3 i))} := by
  rw [extremePoints_voronoiCellAn_zero (by decide)]
  ext x
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hSne, hSuniv, rfl⟩
    have hcard : S.card = 1 ∨ S.card = 2 ∨ S.card = 3 := by
      have hpos : 0 < S.card := hSne.card_pos
      have hlt : S.card < 4 := by
        have hle : S.card ≤ 4 := by simpa using Finset.card_le_univ S
        exact Nat.lt_of_le_of_ne hle fun heq ↦ hSuniv (Finset.eq_univ_of_card S (by simpa))
      omega
    rcases hcard with h1 | h2 | h3
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
      exact Or.inl ⟨i, Or.inl (by simp)⟩
    · by_cases h0 : (0 : Fin 4) ∈ S
      · have he1 : (S.erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem h0, h2]
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he1
        have hi0 : i ≠ 0 := by
          intro h; subst h
          have hmem : (0 : Fin 4) ∈ S.erase 0 := hi ▸ Finset.mem_singleton_self 0
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hSeq : S = {0, i} := by
          rw [← Finset.insert_erase h0, hi]
        rw [hSeq, Finset.sum_pair hi0.symm]
        exact Or.inr ⟨i, hi0, Or.inl rfl⟩
      · have hc2 : Sᶜ.card = 2 := by rw [Finset.card_compl, Fintype.card_fin, h2]
        have hc0 : (0 : Fin 4) ∈ Sᶜ := Finset.mem_compl.mpr h0
        have he1 : ((Sᶜ).erase 0).card = 1 := by
          rw [Finset.card_erase_of_mem hc0, hc2]
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp he1
        have hi0 : i ≠ 0 := by
          intro h; subst h
          have hmem : (0 : Fin 4) ∈ (Sᶜ).erase 0 := hi ▸ Finset.mem_singleton_self 0
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hSeq : Sᶜ = {0, i} := by rw [← Finset.insert_erase hc0, hi]
        have htot : ∑ j ∈ S, xiVec 3 j + ∑ j ∈ Sᶜ, xiVec 3 j = 0 := by
          rw [Finset.sum_add_sum_compl, sum_xiVec_eq_zero]
        rw [hSeq, Finset.sum_pair hi0.symm] at htot
        exact Or.inr ⟨i, hi0, Or.inr (eq_neg_of_add_eq_zero_left htot)⟩
    · have hc1 : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, h3]
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc1
      have htot : ∑ j ∈ S, xiVec 3 j + ∑ j ∈ Sᶜ, xiVec 3 j = 0 := by
        rw [Finset.sum_add_sum_compl, sum_xiVec_eq_zero]
      rw [hi, Finset.sum_singleton] at htot
      exact Or.inl ⟨i, Or.inr (eq_neg_of_add_eq_zero_left htot)⟩
  · rintro (⟨i, rfl | rfl⟩ | ⟨i, hne, rfl | rfl⟩)
    · refine ⟨{i}, Finset.singleton_nonempty i, ?_, by simp⟩
      intro heq; have hc := congrArg Finset.card heq; simp at hc
    · have hc3 : ({i} : Finset (Fin 4))ᶜ.card = 3 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
      refine ⟨({i} : Finset (Fin 4))ᶜ, Finset.card_pos.mp (by omega), ?_, ?_⟩
      · intro heq; have hc := congrArg Finset.card heq
        rw [hc3, Finset.card_univ, Fintype.card_fin] at hc; omega
      · have h := Finset.sum_add_sum_compl ({i} : Finset (Fin 4)) (fun j ↦ xiVec 3 j)
        rw [sum_xiVec_eq_zero, Finset.sum_singleton] at h
        exact (eq_neg_of_add_eq_zero_right h).symm
    · refine ⟨{0, i}, ⟨0, Finset.mem_insert_self _ _⟩, ?_, (Finset.sum_pair hne.symm).symm⟩
      intro heq
      have hc := congrArg Finset.card heq
      rw [Finset.card_pair hne.symm, Finset.card_univ, Fintype.card_fin] at hc
      omega
    · have hc2 : ({0, i} : Finset (Fin 4))ᶜ.card = 2 := by
        rw [Finset.card_compl, Fintype.card_fin, Finset.card_pair hne.symm]
      refine ⟨({0, i} : Finset (Fin 4))ᶜ, Finset.card_pos.mp (by omega), ?_, ?_⟩
      · intro heq; have hc := congrArg Finset.card heq
        rw [hc2, Finset.card_univ, Fintype.card_fin] at hc; omega
      · have h := Finset.sum_add_sum_compl ({0, i} : Finset (Fin 4)) (fun j ↦ xiVec 3 j)
        rw [sum_xiVec_eq_zero, Finset.sum_pair hne.symm] at h
        exact (eq_neg_of_add_eq_zero_right h).symm

end RoofAndVertices

end Papers.arxiv_2304_10186

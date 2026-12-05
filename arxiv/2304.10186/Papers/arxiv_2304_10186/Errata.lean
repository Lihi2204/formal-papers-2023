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

public import Papers.arxiv_2304_10186.DnSection
public import Papers.arxiv_2304_10186.HyperRhombusDecomp

/-!
# Formalization Notes Counterexamples for `arXiv:2304.10186v1`

This module formalizes genuine-carrier counterexamples proving `False` from four literal claims
printed in `p.tex` (`arXiv:2304.10186v1`), under standard Lean
axioms:

1. **Unit-cube face indexing (`p.tex:220-235` vs `p.tex:1570`)**:
   `erratum_unitCubeFaceLiteral_ne_rhombCell`, `erratum_affineDim_unitCubeFaceLiteral`, and
   `erratum_unitCubeFaceLiteral_forall_false`.
2. **Literal facet shift index `i - j - 1` (`p.tex:1388-1396, 1433-1444`)**:
   `erratum_literal_facetShift_ne` and `erratum_literal_facetShift_forall_false`.
3. **$D_3$ section hexagon scaling `2/3` (`p.tex:1763-1769`)**:
   `erratum_dnThree_twoThirds_notMem` and `erratum_dnThree_twoThirds_section_false`.
4. **Proof-internal last-row `1ᵀ` and hyperplane embeddings (`p.tex:1058-1072, 1273-1292`)**:
   `erratum_xiMatrix_last_row_ne_one`, `erratum_rhombCell_last_not_in_eLast_hyperplane`,
   `erratum_xiMatrix_first_row_ne_one`, `erratum_rhombCell_zero_last_not_in_hyperplanes`, and
   `erratum_vadd_rhombCell_zero_last_not_in_hyperplanes`.
-/

public section

open Finset Function Set
open scoped BigOperators InnerProductSpace Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_10186

/-! ### 1. Unit-cube face indexing (`p.tex:220-235` vs `p.tex:1570`) -/

section UnitCubeFaceErratum

private lemma zero_mem_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    (0 : EuclideanSpace ℝ (Fin (n + 1))) ∈ rhombCell n J := by
  rw [rhombCell_def]
  exact Convex.zero_mem_zonotope (Finset.univ \ J) (xiVec n)

private lemma matrixLinearMap_xiMatrix_image_unitCubeFaceLiteral_two :
    matrixLinearMap (xiMatrix 2) '' unitCubeFaceLiteral 3 {0} =
      {x : EuclideanSpace ℝ (Fin 3) | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • xiVec 2 0 = x} := by
  ext x
  simp only [Set.mem_image, mem_unitCubeFaceLiteral_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, ⟨hy0, hyRest⟩, rfl⟩
    refine ⟨y 0, hy0 0 (Finset.mem_singleton_self 0), ?_⟩
    have hy1 : y 1 = 0 := hyRest 1 (by decide)
    have hy2 : y 2 = 0 := hyRest 2 (by decide)
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, matrixLinearMap_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, hy1, hy2, mul_zero, mul_zero, add_zero, add_zero, xiVec_apply,
      xiMatrix_apply]
    ring
  · rintro ⟨t, ht, rfl⟩
    refine ⟨EuclideanSpace.single (0 : Fin 3) t, ⟨?_, ?_⟩, ?_⟩
    · intro i hi
      rw [Finset.mem_singleton] at hi
      subst hi
      simpa using ht
    · intro i hi
      rw [Finset.mem_singleton] at hi
      simp [hi]
    · ext i
      rw [matrixLinearMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, PiLp.smul_apply,
        smul_eq_mul, xiVec_apply, xiMatrix_apply]
      simp only [PiLp.single_apply, Fin.isValue]
      have h10 : (1 : Fin 3) ≠ 0 := by decide
      have h20 : (2 : Fin 3) ≠ 0 := by decide
      simp only [↓reduceIte, h10, h20, mul_zero, add_zero]
      ring

/-- **Erratum 1a (`p.tex:220-235` vs `p.tex:1570`)**: for `n = 2, j = 0`, the image of the
literal face `unitCubeFaceLiteral 3 {0}` under `Ξ` does not equal `rhombCell 2 {0}`. -/
theorem erratum_unitCubeFaceLiteral_ne_rhombCell :
    matrixLinearMap (xiMatrix 2) '' unitCubeFaceLiteral 3 {0} ≠ rhombCell 2 {0} := by
  intro heq
  have hmem : xiVec 2 1 ∈ rhombCell 2 {0} := by
    rw [rhombCell_def]
    exact Convex.apply_mem_zonotope (v := xiVec 2) (by decide)
  rw [← heq, matrixLinearMap_xiMatrix_image_unitCubeFaceLiteral_two] at hmem
  obtain ⟨t, _, ht⟩ := hmem
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) ht
  have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) ht
  simp only [PiLp.smul_apply, smul_eq_mul, xiVec_apply] at h1 h2
  norm_num at h1 h2
  linarith

/-- **Erratum 1b (`p.tex:220-235` vs `p.tex:1570`)**: `matrixLinearMap (xiMatrix 2) ''
unitCubeFaceLiteral 3 {0}` has affine dimension `1`, whereas `rhombCell 2 {0}` has affine
dimension `2`. -/
theorem erratum_affineDim_unitCubeFaceLiteral :
    Convex.affineDim (matrixLinearMap (xiMatrix 2) '' unitCubeFaceLiteral 3 {0}) = 1 ∧
      Convex.affineDim (rhombCell 2 {0}) = 2 := by
  refine ⟨?_, ?_⟩
  · let S : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x : EuclideanSpace ℝ (Fin 3) | ∃ t ∈ Set.Icc (0 : ℝ) 1, t • xiVec 2 0 = x}
    have hspan : vectorSpan ℝ S = Submodule.span ℝ ({xiVec 2 0} : Set _) := by
      refine le_antisymm ?_ ?_
      · rw [vectorSpan_def, Submodule.span_le]
        rintro _ ⟨x, ⟨t₁, _, rfl⟩, y, ⟨t₂, _, rfl⟩, rfl⟩
        change t₁ • xiVec 2 0 - t₂ • xiVec 2 0 ∈ Submodule.span ℝ ({xiVec 2 0} : Set _)
        rw [← sub_smul]
        exact Submodule.smul_mem _ (t₁ - t₂) (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        have h1 : xiVec 2 0 ∈ S := ⟨1, ⟨zero_le_one, le_rfl⟩, one_smul _ _⟩
        have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ S := ⟨0, ⟨le_rfl, zero_le_one⟩, zero_smul _ _⟩
        simpa [vsub_eq_sub] using vsub_mem_vectorSpan ℝ h1 h0
    have hne : xiVec 2 0 ≠ 0 := by
      intro h
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
      simp only [xiVec_apply, ↓reduceIte, PiLp.zero_apply] at h0
      norm_num at h0
    rw [matrixLinearMap_xiMatrix_image_unitCubeFaceLiteral_two, Convex.affineDim_def, hspan,
      finrank_span_singleton hne]
  · simpa using affineDim_rhombCell 2 (Finset.singleton_nonempty (0 : Fin 3))

/-- **Erratum 1c (`p.tex:220-235` vs `p.tex:1570`)**: refutation of the universal claim that
`rhombCell n {j} = matrixLinearMap (xiMatrix n) '' unitCubeFaceLiteral (n + 1) {j}` for all
`n` and `j`. -/
theorem erratum_unitCubeFaceLiteral_forall_false :
    (∀ (n : ℕ) (j : Fin (n + 1)),
      rhombCell n {j} = matrixLinearMap (xiMatrix n) '' unitCubeFaceLiteral (n + 1) {j}) →
      False := by
  intro h
  exact erratum_unitCubeFaceLiteral_ne_rhombCell (h 2 0).symm

end UnitCubeFaceErratum

/-! ### 2. Literal facet shift index `i - j - 1` (`p.tex:1388-1396, 1433-1444`) -/

section FacetShiftErratum

private lemma circularShiftPerm_three_neg_two_zero :
    circularShiftPerm 3 (-2) 0 = 1 := by
  rw [circularShiftPerm_succ, show (-2 : ℤ) = -((2 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast,
    Equiv.Perm.inv_eq_iff_eq, pow_two, Equiv.Perm.mul_apply,
    show finRotate 3 (1 : Fin 3) = 2 by simp, show finRotate 3 (2 : Fin 3) = 0 by simp]

private lemma circularShiftPerm_four_two_one :
    circularShiftPerm 4 2 1 = 3 := by
  rw [circularShiftPerm_succ, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, pow_two,
    Equiv.Perm.mul_apply,
    show finRotate 4 (1 : Fin 4) = 2 by simp, show finRotate 4 (2 : Fin 4) = 3 by simp]

/-- **Erratum 2a (`p.tex:1388-1396, 1433-1444`)**: for `n = 3`, `i = 0`, `j = 1`, the literal
shift transformation with exponent `i - j - 1 = -2` maps `ξ₀ + ◇_{0,3}` to a face containing
`ξ₃` rather than `ξ₀ + ◇_{0,1}`. -/
theorem erratum_literal_facetShift_ne :
    matrixLinearMap
        (circularShiftMatrix 4 2 *
          permMatrix 4 (embedUpperPerm (circularShiftPerm 3 (-2)))) ''
        (xiVec 3 0 +ᵥ rhombCell 3 {0, Fin.last 3}) ≠
      xiVec 3 0 +ᵥ rhombCell 3 {0, 1} := by
  intro heq
  let σ : Equiv.Perm (Fin 4) :=
    circularShiftPerm 4 2 * embedUpperPerm (circularShiftPerm 3 (-2))
  have hxi0_mem : xiVec 3 0 ∈ xiVec 3 0 +ᵥ rhombCell 3 {0, Fin.last 3} :=
    ⟨0, zero_mem_rhombCell 3 {0, Fin.last 3}, by simp⟩
  have himg_eq :
      matrixLinearMap
          (circularShiftMatrix 4 2 *
            permMatrix 4 (embedUpperPerm (circularShiftPerm 3 (-2)))) (xiVec 3 0) =
        xiVec 3 3 := by
    rw [circularShiftMatrix_def, ← permMatrix_mul]
    change matrixLinearMap (permMatrix 4 σ) (xiVec 3 0) = xiVec 3 3
    rw [matrixLinearMap_permMatrix_eq, permToLinearIsometry_xiVec]
    congr 1
    change circularShiftPerm 4 2
      (embedUpperPerm (circularShiftPerm 3 (-2)) (0 : Fin 3).castSucc) = 3
    rw [embedUpperPerm_castSucc, circularShiftPerm_three_neg_two_zero]
    exact circularShiftPerm_four_two_one
  have hmem_rhs : xiVec 3 3 ∈ xiVec 3 0 +ᵥ rhombCell 3 {0, 1} :=
    heq ▸ ⟨xiVec 3 0, hxi0_mem, himg_eq⟩
  obtain ⟨y, hy, hy_eq⟩ := Set.mem_vadd_set.mp hmem_rhs
  obtain ⟨t, _, hsum⟩ := mem_rhombCell_iff.mp hy
  have hy_diff : y 0 - y 1 = 0 := by
    rw [← hsum, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_not : k ∉ ({0, 1} : Finset (Fin 4)) := (Finset.mem_sdiff.mp hk).2
    have hk0 : (0 : Fin 4) ≠ k := fun h ↦ hk_not (by simp [h])
    have hk1 : (1 : Fin 4) ≠ k := fun h ↦ hk_not (by simp [h])
    simp [xiVec_apply, hk0, hk1]
  have hdiff_lhs : (xiVec 3 0 +ᵥ y) 0 - (xiVec 3 0 +ᵥ y) 1 = 1 := by
    simp only [vadd_eq_add, PiLp.add_apply, xiVec_apply]
    norm_num
    linarith
  have hdiff_rhs : xiVec 3 3 0 - xiVec 3 3 1 = 0 := by simp [xiVec_apply]
  rw [hy_eq, hdiff_rhs] at hdiff_lhs
  norm_num at hdiff_lhs

/-- **Erratum 2b (`p.tex:1388-1396, 1433-1444`)**: refutation of the literal facet-shift formula
when `i < j`. -/
theorem erratum_literal_facetShift_forall_false :
    (∀ {n : ℕ} (i j : Fin (n + 1)), 1 ≤ n → i ≠ j →
      matrixLinearMap
          (circularShiftMatrix (n + 1) ((j : ℕ) + 1) *
            permMatrix (n + 1)
              (embedUpperPerm (circularShiftPerm n ((i : ℤ) - (j : ℤ) - 1)))) ''
          (xiVec n 0 +ᵥ rhombCell n {0, Fin.last n}) =
        xiVec n i +ᵥ rhombCell n {i, j}) →
      False := by
  intro h
  have h3 := h (n := 3) (0 : Fin 4) (1 : Fin 4) (by decide) (by decide)
  have h_shift : (((1 : Fin 4) : ℕ) + 1 : ℤ) = 2 := by norm_num
  have h_exp : ((0 : Fin 4) : ℤ) - ((1 : Fin 4) : ℤ) - 1 = -2 := by norm_num
  rw [h_shift, h_exp] at h3
  exact erratum_literal_facetShift_ne h3

end FacetShiftErratum

/-! ### 3. $D_3$ section hexagon scaling `2/3` (`p.tex:1763-1769`) -/

section DnSectionErratum

/-- **Erratum 3a (`p.tex:1763-1769`)**: the printed vertex `(2/3) • (2, -1, -1)` lies on
`zeroSumHyperplane 3` yet outside both `voronoiCellDn 3 0` and `voronoiCellAn 2 0`, witnessed by
the lattice point `q = e₀ - e₁`. -/
theorem erratum_dnThree_twoThirds_notMem :
    let v : EuclideanSpace ℝ (Fin 3) := (2 / 3 : ℝ) • WithLp.toLp 2 ![(2 : ℝ), -1, -1]
    v ∈ EuclideanSpace.zeroSumHyperplane 3 ∧ v ∉ voronoiCellDn 3 0 ∧ v ∉ voronoiCellAn 2 0 := by
  intro v
  have hvH : v ∈ EuclideanSpace.zeroSumHyperplane 3 := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff, Fin.sum_univ_three]
    simp [v]; norm_num
  let q : EuclideanSpace ℝ (Fin 3) :=
    EuclideanSpace.single 0 (1 : ℝ) - EuclideanSpace.single 1 (1 : ℝ)
  have hq_an : q ∈ anLattice 2 := by
    rw [mem_anLattice_iff]
    refine ⟨fun i ↦ ?_, by rw [Fin.sum_univ_three]; simp [q]⟩
    fin_cases i
    · exact ⟨1, by simp [q]⟩
    · exact ⟨-1, by simp [q]⟩
    · exact ⟨0, by simp [q]⟩
  have hq_dn : q ∈ dnLattice 3 := anLattice_le_dnLattice 2 hq_an
  have hdist : dist v q < dist v 0 := by
    rw [dist_eq_norm, dist_zero_right]
    have hsq : ‖v - q‖ ^ 2 < ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
        PiLp.inner_apply, Fin.sum_univ_three, Fin.sum_univ_three]
      simp [v, q]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq
  refine ⟨hvH, fun hvD ↦ ?_, fun hvA ↦ ?_⟩
  · rw [mem_voronoiCellDn_iff] at hvD; linarith [hvD q hq_dn]
  · rw [mem_voronoiCellAn_iff] at hvA; linarith [hvA.1 q hq_an]

/-- **Erratum 3b (`p.tex:1763-1769`)**: refutation of the literal `p.tex:1763-1769` formula with
prefactor `2 / 3`. -/
theorem erratum_dnThree_twoThirds_section_false :
    (voronoiCellDn 3 0 ∩
        (EuclideanSpace.zeroSumHyperplane 3 : Set (EuclideanSpace ℝ (Fin 3))) =
      convexHull ℝ {x : EuclideanSpace ℝ (Fin 3) |
        ∃ σ : Equiv.Perm (Fin 3),
          x = permToLinearIsometry σ ((2 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1]) ∨
            x = -permToLinearIsometry σ ((2 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1])}) →
      False := by
  intro h
  obtain ⟨_, hvD, _⟩ := erratum_dnThree_twoThirds_notMem
  have hv_rhs :
      (2 / 3 : ℝ) • WithLp.toLp 2 ![(2 : ℝ), -1, -1] ∈
        convexHull ℝ {x : EuclideanSpace ℝ (Fin 3) |
          ∃ σ : Equiv.Perm (Fin 3),
            x = permToLinearIsometry σ ((2 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1]) ∨
              x = -permToLinearIsometry σ ((2 / 3 : ℝ) • WithLp.toLp 2 ![2, -1, -1])} := by
    refine subset_convexHull ℝ _ ⟨1, Or.inl ?_⟩
    ext i
    simp [permToLinearIsometry_apply, show (1 : Equiv.Perm (Fin 3)).symm = 1 from rfl]
  rw [← h] at hv_rhs
  exact hvD hv_rhs.1

end DnSectionErratum

/-! ### 4. Proof-internal last-row `1ᵀ` and hyperplanes (`p.tex:1058-1072, 1273-1292`) -/

section MatrixRowAndHyperplaneErratum

/-- **Erratum 4a (`p.tex:1058-1065`)**: for `n = 2`, every entry of the last row of `Ξ₃` equals
`-1 / 3 ≠ 1`, refuting the printed bottom row `1ᵀ`. -/
theorem erratum_xiMatrix_last_row_ne_one :
    ∀ j : Fin 2,
      xiMatrix 2 (Fin.last 2) j.castSucc = -(1 / 3 : ℝ) ∧
        xiMatrix 2 (Fin.last 2) j.castSucc ≠ 1 := by
  intro j
  have hne : Fin.last 2 ≠ j.castSucc := (Fin.castSucc_lt_last j).ne'
  rw [xiMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact ⟨by norm_num, by norm_num⟩

/-- **Erratum 4b (`p.tex:1069-1072`)**: `rhombCell 2 {Fin.last 2}` is not embedded in the
hyperplane `{x | ⟪x, e₂⟫ = 1}`, since `0 ∈ rhombCell 2 {Fin.last 2}`. -/
theorem erratum_rhombCell_last_not_in_eLast_hyperplane :
    ¬ (rhombCell 2 {Fin.last 2} ⊆
      {x | ⟪x, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ = 1}) := by
  intro hsub
  have hmem := hsub (zero_mem_rhombCell 2 {Fin.last 2})
  simp only [Set.mem_ofPred_eq, inner_zero_left] at hmem
  norm_num at hmem

/-- **Erratum 4c (`p.tex:1273-1278`)**: for `n = 2`, the `(0, 1)` entry of `Ξ` equals
`-1 / 3 ≠ 1`, refuting the printed top row `1ᵀ` in `Ξ_{1,3}`. -/
theorem erratum_xiMatrix_first_row_ne_one :
    xiMatrix 2 0 1 = -(1 / 3 : ℝ) ∧ xiMatrix 2 0 1 ≠ 1 := by
  have hne : (0 : Fin 3) ≠ 1 := by decide
  rw [xiMatrix_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
  exact ⟨by norm_num, by norm_num⟩

/-- **Erratum 4d (`p.tex:1280-1292`)**: `rhombCell 2 {0, Fin.last 2}` is not contained in
`{x | ⟪x, e₀⟫ = 1} ∩ {x | ⟪x, e₂⟫ = 1}`, since `0 ∈ rhombCell 2 {0, Fin.last 2}`. -/
theorem erratum_rhombCell_zero_last_not_in_hyperplanes :
    ¬ (rhombCell 2 {0, Fin.last 2} ⊆
      {x | ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = 1} ∩
        {x | ⟪x, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ = 1}) := by
  intro hsub
  have hmem := hsub (zero_mem_rhombCell 2 {0, Fin.last 2})
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, inner_zero_left] at hmem
  norm_num at hmem

/-- **Erratum 4e (`p.tex:1280-1297`)**: even the shifted boundary cell `ξ₀ +ᵥ rhombCell 2 {0, 2}`
contains `ξ₀`, which fails both `x 0 = 1` and `x 2 = 1`. -/
theorem erratum_vadd_rhombCell_zero_last_not_in_hyperplanes :
    xiVec 2 0 ∈ xiVec 2 0 +ᵥ rhombCell 2 {0, Fin.last 2} ∧
      xiVec 2 0 0 ≠ 1 ∧ xiVec 2 0 (Fin.last 2) ≠ 1 ∧
      ¬ (xiVec 2 0 +ᵥ rhombCell 2 {0, Fin.last 2} ⊆
        {x | ⟪x, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ = 1} ∩
          {x | ⟪x, EuclideanSpace.single (Fin.last 2) (1 : ℝ)⟫_ℝ = 1}) := by
  have hmem : xiVec 2 0 ∈ xiVec 2 0 +ᵥ rhombCell 2 {0, Fin.last 2} :=
    ⟨0, zero_mem_rhombCell 2 {0, Fin.last 2}, by simp⟩
  have hx0 : xiVec 2 0 0 ≠ 1 := by rw [xiVec_apply]; norm_num
  have hx2 : xiVec 2 0 (Fin.last 2) ≠ 1 := by
    have hne : Fin.last 2 ≠ (0 : Fin 3) := by decide
    rw [xiVec_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne]; norm_num
  refine ⟨hmem, hx0, hx2, fun hsub ↦ ?_⟩
  have hpt := (hsub hmem).1
  simp only [Set.mem_ofPred_eq, EuclideanSpace.inner_single_right, one_mul, conj_trivial] at hpt
  exact hx0 hpt

end MatrixRowAndHyperplaneErratum

end Papers.arxiv_2304_10186

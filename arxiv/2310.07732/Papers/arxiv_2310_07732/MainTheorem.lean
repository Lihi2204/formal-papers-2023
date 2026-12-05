module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shelby Cox, Mark Curiel, "The tropical
   polytope is the set of all weighted tropical Fermat-Weber points", arXiv:2310.07732v1,
   https://arxiv.org/abs/2310.07732. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.CenteredLogRatio
public import Papers.arxiv_2310_07732.Defs
public import Papers.arxiv_2310_07732.NormalComplex
public import Papers.arxiv_2310_07732.SimplexWeights
public import TauCeti.Analysis.Convex.StdSimplex

import Mathlib.Analysis.Convex.Extreme

/-!
# Weighted Tropical Fermat–Weber Sets Coincide with Covector Cells of the Tropical Polytope

This module formalizes the main results (`thm:main`, `sec:main`) of Shelby Cox and Mark Curiel,
*The tropical polytope is the set of all weighted tropical Fermat–Weber points*
(`arXiv:2310.07732v1`, under standard Lean axioms):
`tropPolytopeCovectorCells`, `vectorSpan_range_stdSimplex_eq_zeroSumHyperplane`,
`activeBipartiteEdges`, `cayleyVec_image_simplexProductCell_activeBipartiteEdges`,
`mem_intrinsicInterior_simplexProductCell_activeBipartiteEdges_iff`,
`covectorCell_activeCovector_tfae`, `minTropConv_eq_sUnion_tropPolytopeCovectorCells`,
`mem_tropPolytopeCovectorCells_iff_bounded`,
`mem_tropPolytopeCovectorCells_iff_bounded_zeroSumHyperplane`,
`barycenter_mem_intrinsicInterior_range_stdSimplex`, `thm_containment` (`thm:containment`),
`thm_containment_posWeights`, `isCompactPolyhedron_fermatWeberSetH0`, `isPolytope_fermatWeberSet`,
`finite_extremePoints_fermatWeberSet`, `nonempty_extremePoints_fermatWeberSet`,
`convexHull_extremePoints_fermatWeberSet`, `thm_main_2` (`thm:main-2`), `thm_main` (`thm:main`),
`minTropConv_eq_iUnion_fermatWeberSet`, `mem_fermatWeberSet_iff_activeCovector_subset_of_cayley`,
`fermatWeberSet_runningEx_uniformWeights`, and `fermatWeberSet_runningEx_weights`.
-/

public section

namespace Papers.arxiv_2310_07732

/-! ### 1. Covector cells of the tropical polytope and interior-cell / boundedness equivalence -/

section CovectorCellsAndBoundedness

/-- Covector cells of $\mathrm{tconv}(V)$: cells of $\mathrm{CD}(V)$ contained in
$\mathrm{tconv}(V)$. -/
def tropPolytopeCovectorCells {m n : ℕ} (V : Fin m → TropProjTorus n) :
    Set (Set (TropProjTorus n)) := {P ∈ covectorDecomposition V | P ⊆ minTropConv V}
lemma tropPolytopeCovectorCells_def {m n : ℕ} (V : Fin m → TropProjTorus n) :
    tropPolytopeCovectorCells V = {P ∈ covectorDecomposition V | P ⊆ minTropConv V} := by rfl
@[simp, grind =] lemma mem_tropPolytopeCovectorCells_iff {m n : ℕ}
    {V : Fin m → TropProjTorus n} {P : Set (TropProjTorus n)} :
    P ∈ tropPolytopeCovectorCells V ↔ P ∈ covectorDecomposition V ∧ P ⊆ minTropConv V := Iff.rfl

/-- For `0 < n`, the `vectorSpan ℝ` of the canonical standard simplex
`Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)` equals
`Convexity.zeroSumHyperplane (Fin n)`. -/
theorem vectorSpan_range_stdSimplex_eq_zeroSumHyperplane {n : ℕ} (hn : 0 < n) :
    vectorSpan ℝ (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) =
      Convexity.zeroSumHyperplane (Fin n) := by
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [SetLike.mem_coe, Convexity.mem_zeroSumHyperplane]; change ∑ i, (x - y) i = 0
    rw [Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hx hy
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hx.2, hy.2, sub_self]
  · rw [Convexity.mem_zeroSumHyperplane] at hx; let j₀ : Fin n := ⟨0, hn⟩
    have hsingle : ∀ j : Fin n,
        Pi.single j (1 : ℝ) ∈ Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights :=
      fun j ↦ Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.mpr
        ⟨fun i ↦ by by_cases h : i = j <;> simp [h], by simp⟩
    have hdecomp : x = ∑ j : Fin n,
        x j • ((Pi.single j (1 : ℝ) : Fin n → ℝ) - Pi.single j₀ (1 : ℝ)) := by
      ext k; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hx, zero_mul, sub_zero]
      simp [Pi.single_apply]
    rw [hdecomp]; exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ (x j)
      (vsub_mem_vectorSpan ℝ (hsingle j) (hsingle j₀))

/-- For `0 < n` and `IsWeightVector w`, `vectorSpan ℝ (weightedFWSignomial Vrep w).newtonPolytope`
equals `Convexity.zeroSumHyperplane (Fin n)`. -/
theorem vectorSpan_newtonPolytope_weightedFWSignomial {m n : ℕ} (hn : 0 < n)
    (Vrep : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : IsWeightVector w) :
    vectorSpan ℝ (weightedFWSignomial Vrep w).newtonPolytope =
      Convexity.zeroSumHyperplane (Fin n) := by
  rw [newtonPolytope_weightedFWSignomial Vrep hw]
  exact vectorSpan_range_stdSimplex_eq_zeroSumHyperplane hn

/-- Active bipartite edge set $\{(i, j) \in [m] \times [n] \mid j \in B_i(x_0)\}$ at `x₀`. -/
noncomputable def activeBipartiteEdges {m n : ℕ} (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    Finset (Fin m × Fin n) := by
  classical exact Finset.univ.filter fun p : Fin m × Fin n ↦ p.2 ∈ activeCovector Vrep x₀ p.1
lemma activeBipartiteEdges_def {m n : ℕ} (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    activeBipartiteEdges Vrep x₀ = by
      classical exact Finset.univ.filter fun p : Fin m × Fin n ↦
        p.2 ∈ activeCovector Vrep x₀ p.1 := by rfl
@[simp, grind =] lemma mem_activeBipartiteEdges_iff {m n : ℕ} {Vrep : Fin m → Fin n → ℝ}
    {x₀ : Fin n → ℝ} {p : Fin m × Fin n} :
    p ∈ activeBipartiteEdges Vrep x₀ ↔ p.2 ∈ activeCovector Vrep x₀ p.1 := by
  classical simp [activeBipartiteEdges]

private lemma activeMonomials_cayleyPoly_tropLinearForm_eq_image {m n : ℕ}
    (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    ((TropicalPolynomial.cayleyPoly (fun i ↦ tropLinearForm (Vrep i))).activeMonomials
        (TropicalPolynomial.cayleyLiftVec (fun i ↦ tropLinearForm (Vrep i)) x₀) :
      Set (Fin (m + n) → ℝ)) = TropicalPolynomial.cayleyVec ''
        (simplexProductVertex m n '' (activeBipartiteEdges Vrep x₀ : Set (Fin m × Fin n))) := by
  ext z; simp only [Finset.mem_coe,
    TropicalPolynomial.mem_activeMonomials_cayleyPoly_cayleyLiftVec_iff,
    activeMonomials_tropLinearForm_eq_image_activeCovector, Finset.mem_image, Set.mem_image,
    mem_activeBipartiteEdges_iff]
  refine ⟨by rintro ⟨i, _, ⟨j, hj, rfl⟩, rfl⟩; exact ⟨simplexProductVertex m n (i, j),
    ⟨(i, j), hj, rfl⟩, by rw [simplexProductVertex_def, TropicalPolynomial.cayleyPoint_def]⟩,
    by rintro ⟨_, ⟨⟨i, j⟩, hj, rfl⟩, rfl⟩; exact ⟨i, Pi.single j 1, ⟨j, hj, rfl⟩,
      by rw [simplexProductVertex_def, TropicalPolynomial.cayleyPoint_def]⟩⟩

/-- `TropicalPolynomial.cayleyVec` maps `simplexProductCell (activeBipartiteEdges Vrep x₀)` onto
the Cayley dual cell polytope at `cayleyLiftVec (fun i ↦ tropLinearForm (Vrep i)) x₀`. -/
theorem cayleyVec_image_simplexProductCell_activeBipartiteEdges {m n : ℕ}
    (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    TropicalPolynomial.cayleyVec '' simplexProductCell (activeBipartiteEdges Vrep x₀) =
      (TropicalPolynomial.cayleyPoly (fun i ↦ tropLinearForm (Vrep i))).dualCellPolytope
        (TropicalPolynomial.cayleyLiftVec (fun i ↦ tropLinearForm (Vrep i)) x₀) := by
  have himg := (TropicalPolynomial.cayleyLinearEquiv m n).toLinearMap.image_convexHull
    ((activeBipartiteEdges Vrep x₀ : Set (Fin m × Fin n)).image (simplexProductVertex m n))
  simp only [LinearEquiv.coe_coe, TropicalPolynomial.cayleyLinearEquiv_def] at himg
  rw [simplexProductCell_def, himg, ← activeMonomials_cayleyPoly_tropLinearForm_eq_image,
    TropicalPolynomial.dualCellPolytope_eq]

/-- Relative-interior bridge between `simplexProductCell (activeBipartiteEdges Vrep x₀)` and the
Cayley dual cell polytope of `fun i ↦ tropLinearForm (Vrep i)` at `x₀`. -/
theorem mem_intrinsicInterior_simplexProductCell_activeBipartiteEdges_iff {m n : ℕ}
    (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) (w : Fin m → ℝ) (u : Fin n → ℝ) :
    (w, u) ∈ intrinsicInterior ℝ (simplexProductCell (activeBipartiteEdges Vrep x₀)) ↔
      TropicalPolynomial.cayleyVec (w, u) ∈ intrinsicInterior ℝ
        ((TropicalPolynomial.cayleyPoly (fun i ↦ tropLinearForm (Vrep i))).dualCellPolytope
          (TropicalPolynomial.cayleyLiftVec (fun i ↦ tropLinearForm (Vrep i)) x₀)) := by
  have himg := (TropicalPolynomial.cayleyLinearEquiv m n).toAffineEquiv.intrinsicInterior_image
    (simplexProductCell (activeBipartiteEdges Vrep x₀))
  simp only [LinearEquiv.coe_toAffineEquiv, TropicalPolynomial.cayleyLinearEquiv_def,
    cayleyVec_image_simplexProductCell_activeBipartiteEdges] at himg
  rw [himg, TropicalPolynomial.cayleyVec_injective.mem_set_image]

/-- For `0 < n`, `(n : ℝ)⁻¹ • (1 : Fin n → ℝ)` belongs to
`intrinsicInterior ℝ (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights)`. -/
theorem barycenter_mem_intrinsicInterior_range_stdSimplex {n : ℕ} (hn : 0 < n) :
    (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
      intrinsicInterior ℝ (Set.range fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have heq : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) = fun _ : Fin n ↦ (Fintype.card (Fin n) : ℝ)⁻¹ := by
    ext; simp
  rw [intrinsicInterior_range_stdSimplex, heq]
  exact Convexity.uniform_mem_openSimplex

private lemma covectorCell_activeCovector_mem_tropPolytope_iff_cover {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) (x₀ : Fin n → ℝ) :
    covectorCell V (activeCovector Vrep x₀) ∈ tropPolytopeCovectorCells V ↔
      ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCovector Vrep x₀ i := by
  rw [mem_tropPolytopeCovectorCells_iff]
  simp only [mem_covectorDecomposition_iff.mpr ⟨Vrep, hV, x₀, rfl⟩, true_and]
  refine ⟨fun hsub ↦ ?_, fun hcov p hp ↦ ?_⟩
  · have hx₀_cell := (toTropProjTorus_mem_covectorCell_iff hV _ x₀).mpr
      (mem_covectorCellVec_iff.mpr fun _ _ hj k ↦ mem_activeCovector_iff.mp hj k)
    have hx₀_conv := (toTropProjTorus_mem_minTropConv_iff hV x₀).mp (hsub hx₀_cell)
    simpa only [mem_activeCovector_iff] using (mem_minTropConvVec_iff hm hn Vrep x₀).mp hx₀_conv
  · rw [minTropConv_eq_iUnion_covectorCell hm hn V]
    exact Set.mem_iUnion₂.mpr ⟨activeCovector Vrep x₀, hcov, hp⟩

private lemma isInteriorProductCell_activeBipartiteEdges_iff_cover {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (Vrep : Fin m → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    IsInteriorProductCell m n (simplexProductCell (activeBipartiteEdges Vrep x₀)) ↔
      ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCovector Vrep x₀ i := by
  rw [isInteriorProductCell_simplexProductCell_iff hm]; simp only [mem_activeBipartiteEdges_iff]
  exact and_iff_right (fun i ↦ activeCovector_nonempty hn Vrep x₀ i)

private lemma isBounded_covectorCellVec_inter_zeroSumHyperplane_iff {m n : ℕ}
    (hn : 0 < n) (Vrep : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : IsWeightVector w)
    (x₀ : Fin n → ℝ) :
    Bornology.IsBounded
      (covectorCellVec Vrep (activeCovector Vrep x₀) ∩
        (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      (weightedFWSignomial Vrep w).IsInteriorDualCell
        ((weightedFWSignomial Vrep w).dualCellPolytope x₀) := by
  rw [← closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw.isPosWeights x₀]
  exact TropicalPolynomial.isBounded_closedCell_activeMonomials_inter_zeroSumHyperplane_iff
    (support_weightedFWSignomial_nonempty hn Vrep w)
    (vectorSpan_newtonPolytope_weightedFWSignomial hn Vrep hw) x₀

open TropicalPolynomial in
private lemma isCompactPolyhedron_covectorCellVec_inter_zeroSumHyperplane_iff {m n : ℕ}
    (hn : 0 < n) (Vrep : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : IsWeightVector w)
    (x₀ : Fin n → ℝ) :
    Convex.IsCompactPolyhedron
      (covectorCellVec Vrep (activeCovector Vrep x₀) ∩
        (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))) ↔
      (weightedFWSignomial Vrep w).IsInteriorDualCell
        ((weightedFWSignomial Vrep w).dualCellPolytope x₀) := by
  rw [← closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw.isPosWeights x₀]
  exact isCompactPolyhedron_closedCell_activeMonomials_inter_zeroSumHyperplane_iff
    (support_weightedFWSignomial_nonempty hn Vrep w)
    (vectorSpan_newtonPolytope_weightedFWSignomial hn Vrep hw) x₀

private lemma isInteriorDualCell_weightedFWSignomial_iff_cover {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (Vrep : Fin m → Fin n → ℝ) {w : Fin m → ℝ} (hw : IsWeightVector w)
    (x₀ : Fin n → ℝ) :
    (weightedFWSignomial Vrep w).IsInteriorDualCell
      ((weightedFWSignomial Vrep w).dualCellPolytope x₀) ↔
      ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCovector Vrep x₀ i := by
  obtain ⟨hw_pos, -⟩ := isWeightVector_iff.mp hw
  refine ⟨fun hint j₀ ↦ ?_, fun hcov ↦ ?_⟩
  · rw [TropicalPolynomial.isInteriorDualCell_iff_newtonPolytope,
      newtonPolytope_weightedFWSignomial Vrep hw, intrinsicInterior_range_stdSimplex] at hint
    simp only [Set.Nonempty, Set.mem_inter_iff, Convexity.mem_openSimplex_iff] at hint
    obtain ⟨u, hu_dual, hu_pos, -⟩ := hint
    rw [weightedFWSignomial_def,
      TropicalPolynomial.dualCellPolytope_weightedProd hw_pos x₀] at hu_dual
    obtain ⟨q, hq, rfl⟩ := hu_dual; by_contra hno; push Not at hno
    have hq_zero : ∀ i : Fin m, q i j₀ = 0 := fun i ↦ by
      have hqi := hq i; rw [TropicalPolynomial.dualCellPolytope_eq,
        activeMonomials_tropLinearForm_eq_image_activeCovector] at hqi
      refine convexHull_min (t := {v : Fin n → ℝ | v j₀ = 0})
        (fun v hv ↦ ?_) (fun x hx y hy a b _ _ _ ↦ ?_) hqi
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv)
        have hne : j ≠ j₀ := fun h ↦ hno i (h ▸ hj); simp [hne.symm]
      · simp only [Set.mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hx hy ⊢
        rw [hx, hy, mul_zero, mul_zero, add_zero]
    exact (hu_pos j₀).ne' (by simp [Finset.sum_apply, hq_zero])
  · obtain ⟨wP, hwP, hwP_int⟩ := exists_weightVector_mem_intrinsicInterior_simplexProductCell hm hn
      ((isInteriorProductCell_activeBipartiteEdges_iff_cover hm hn Vrep x₀).mpr hcov)
    have hcay :=
      (mem_intrinsicInterior_simplexProductCell_activeBipartiteEdges_iff Vrep x₀ wP _).mp hwP_int
    have hcentral : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
        intrinsicInterior ℝ ((weightedFWSignomial Vrep wP).dualCellPolytope x₀) := by
      rw [weightedFWSignomial_def]
      exact (thm_cayley_trick_intrinsicInterior_iff (fun i ↦ tropLinearForm (Vrep i))
        hwP x₀ ((n : ℝ)⁻¹ • (1 : Fin n → ℝ))).mp hcay
    have hint_wP : (weightedFWSignomial Vrep wP).IsInteriorDualCell
        ((weightedFWSignomial Vrep wP).dualCellPolytope x₀) := by
      rw [TropicalPolynomial.isInteriorDualCell_iff_newtonPolytope,
        newtonPolytope_weightedFWSignomial Vrep hwP]
      exact ⟨(n : ℝ)⁻¹ • (1 : Fin n → ℝ), intrinsicInterior_subset hcentral,
        barycenter_mem_intrinsicInterior_range_stdSimplex hn⟩
    exact (isBounded_covectorCellVec_inter_zeroSumHyperplane_iff hn Vrep hw x₀).mp
      ((isBounded_covectorCellVec_inter_zeroSumHyperplane_iff hn Vrep hwP x₀).mpr hint_wP)

/-- Six-way equivalence characterizing when `covectorCell V (activeCovector Vrep x₀)` lies in
`tropPolytopeCovectorCells V`. -/
theorem covectorCell_activeCovector_tfae {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) {w : Fin m → ℝ} (hw : IsWeightVector w)
    (x₀ : Fin n → ℝ) :
    [ covectorCell V (activeCovector Vrep x₀) ∈ tropPolytopeCovectorCells V,
      ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCovector Vrep x₀ i,
      IsInteriorProductCell m n (simplexProductCell (activeBipartiteEdges Vrep x₀)),
      (weightedFWSignomial Vrep w).IsInteriorDualCell
        ((weightedFWSignomial Vrep w).dualCellPolytope x₀),
      Bornology.IsBounded
        (covectorCellVec Vrep (activeCovector Vrep x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))),
      Convex.IsCompactPolyhedron
        (covectorCellVec Vrep (activeCovector Vrep x₀) ∩
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)))
    ].TFAE := by
  tfae_have 1 ↔ 2 := covectorCell_activeCovector_mem_tropPolytope_iff_cover hm hn hV x₀
  tfae_have 3 ↔ 2 := isInteriorProductCell_activeBipartiteEdges_iff_cover hm hn Vrep x₀
  tfae_have 4 ↔ 2 := isInteriorDualCell_weightedFWSignomial_iff_cover hm hn Vrep hw x₀
  tfae_have 5 ↔ 4 := isBounded_covectorCellVec_inter_zeroSumHyperplane_iff hn Vrep hw x₀
  tfae_have 6 ↔ 4 := isCompactPolyhedron_covectorCellVec_inter_zeroSumHyperplane_iff hn Vrep hw x₀
  tfae_finish

/-- For `0 < m` and `0 < n`, `⋃₀ tropPolytopeCovectorCells V = minTropConv V`. -/
theorem minTropConv_eq_sUnion_tropPolytopeCovectorCells {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) : ⋃₀ tropPolytopeCovectorCells V = minTropConv V := by
  refine Set.Subset.antisymm (Set.sUnion_subset fun _ hP ↦ hP.2) fun p hp ↦ ?_
  obtain ⟨x, rfl⟩ := toTropProjTorus_surjective n p
  let Vrep : Fin m → Fin n → ℝ := fun i ↦ zeroSumRep hn (V i)
  have hV : ∀ i, toTropProjTorus n (Vrep i) = V i := fun i ↦ toTropProjTorus_zeroSumRep hn (V i)
  have hcov : ∀ j : Fin n, ∃ i : Fin m, j ∈ activeCovector Vrep x i := by
    simpa only [mem_activeCovector_iff, Vrep] using (mem_minTropConv_iff hm hn V x).mp hp
  exact ⟨covectorCell V (activeCovector Vrep x),
    (covectorCell_activeCovector_mem_tropPolytope_iff_cover hm hn hV x).mpr hcov,
    (toTropProjTorus_mem_covectorCell_iff hV _ x).mpr
      (mem_covectorCellVec_iff.mpr fun _ _ hj k ↦ mem_activeCovector_iff.mp hj k)⟩

private lemma subtype_image_tropProjTorusEquivZeroSum {n : ℕ} (hn : 0 < n)
    (P : Set (TropProjTorus n)) :
    (Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ''
        (tropProjTorusEquivZeroSum hn '' P) =
      {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧ toTropProjTorus n x ∈ P} := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨(tropProjTorusEquivZeroSum hn p).2,
    by simpa only [← zeroSumRep_def hn p, toTropProjTorus_zeroSumRep] using hp⟩,
    fun ⟨hx, hp⟩ ↦ ⟨⟨x, hx⟩, ⟨toTropProjTorus n x, hp, Subtype.ext <|
      (zeroSumRep_def hn _).symm.trans (zeroSumRep_toTropProjTorus_of_mem hn hx)⟩, rfl⟩⟩

private lemma subtype_image_tropProjTorusEquivZeroSum_covectorCell {m n : ℕ} (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) (B : Fin m → Finset (Fin n)) :
    (Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ''
        (tropProjTorusEquivZeroSum hn '' covectorCell V B) =
      covectorCellVec Vrep B ∩ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) := by
  rw [subtype_image_tropProjTorusEquivZeroSum hn]; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, SetLike.mem_coe,
    toTropProjTorus_mem_covectorCell_iff hV, and_comm]

private lemma isBounded_subtype_image_zeroSumHyperplane_iff {n : ℕ}
    (S : Set (Convexity.zeroSumHyperplane (Fin n))) :
    Bornology.IsBounded ((Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) '' S) ↔
      Bornology.IsBounded S := by
  simp only [Metric.isBounded_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Subtype.dist_eq]

/-- A cell `P` belongs to `tropPolytopeCovectorCells V` iff `P ∈ covectorDecomposition V` and its
image in `Convexity.zeroSumHyperplane (Fin n)` under `tropProjTorusEquivZeroSum hn` is bounded. -/
theorem mem_tropPolytopeCovectorCells_iff_bounded {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {P : Set (TropProjTorus n)} :
    P ∈ tropPolytopeCovectorCells V ↔
      P ∈ covectorDecomposition V ∧ Bornology.IsBounded (tropProjTorusEquivZeroSum hn '' P) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hw : IsWeightVector (fun _ : Fin m ↦ (m : ℝ)⁻¹) := isWeightVector_iff.mpr
    ⟨fun _ ↦ inv_pos.mpr hm_pos, by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_inv_cancel₀ hm_pos.ne']⟩
  by_cases hPCD : P ∈ covectorDecomposition V
  · simp only [hPCD, true_and]
    obtain ⟨Vrep, hV, x₀, rfl⟩ := mem_covectorDecomposition_iff.mp hPCD
    rw [covectorCell_activeCovector_mem_tropPolytope_iff_cover hm hn hV x₀,
      ← isInteriorDualCell_weightedFWSignomial_iff_cover hm hn Vrep hw x₀,
      ← isBounded_covectorCellVec_inter_zeroSumHyperplane_iff hn Vrep hw x₀,
      ← subtype_image_tropProjTorusEquivZeroSum_covectorCell hn hV,
      isBounded_subtype_image_zeroSumHyperplane_iff]
  · simp [mem_tropPolytopeCovectorCells_iff, hPCD]

/-- Zero-sum hyperplane formulation of `mem_tropPolytopeCovectorCells_iff_bounded`. -/
theorem mem_tropPolytopeCovectorCells_iff_bounded_zeroSumHyperplane {m n : ℕ} (hm : 0 < m)
    (hn : 0 < n) {V : Fin m → TropProjTorus n} {P : Set (TropProjTorus n)} :
    P ∈ tropPolytopeCovectorCells V ↔ P ∈ covectorDecomposition V ∧
      Bornology.IsBounded
        {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧ toTropProjTorus n x ∈ P} := by
  rw [mem_tropPolytopeCovectorCells_iff_bounded hm hn,
    ← isBounded_subtype_image_zeroSumHyperplane_iff, subtype_image_tropProjTorusEquivZeroSum hn]

end CovectorCellsAndBoundedness

/-! ### 2. Containment (`thm:containment`) and compact polytope structure of `fermatWeberSet` -/

section ContainmentAndPolytope

private lemma weightedFWSignomialFun_sub_eq_of_toTropProjTorus_eq {m n : ℕ} (hn : 0 < n)
    {V₁ V₂ : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (V₁ i) = toTropProjTorus n (V₂ i))
    (w : Fin m → ℝ) : ∃ C : ℝ, ∀ x : Fin n → ℝ,
      weightedFWSignomialFun V₁ w x = weightedFWSignomialFun V₂ w x + C := by
  choose μ hμ using fun i ↦ toTropProjTorus_eq_iff.mp (hV i)
  refine ⟨-(∑ i : Fin m, w i * μ i), fun x ↦ ?_⟩
  have heval : ∀ i : Fin m,
      (tropLinearForm (V₁ i)).eval x = (tropLinearForm (V₂ i)).eval x - μ i := fun i ↦ by
    have harg : (fun j ↦ x j - V₁ i j) = fun j ↦ (x + (-μ i) • (1 : Fin n → ℝ)) j - V₂ i j := by
      ext j; have hj := congrFun (hμ i) j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
        mul_one] at hj ⊢; linarith
    rw [eval_tropLinearForm hn, harg, ← eval_tropLinearForm hn,
      eval_tropLinearForm_add_smul_one hn, sub_eq_add_neg]
  simp only [weightedFWSignomialFun_apply, heval]
  simp_rw [fun i : Fin m ↦ mul_sub (w i) ((tropLinearForm (V₂ i)).eval x) (μ i),
    Finset.sum_sub_distrib, sub_eq_add_neg]

private lemma fermatWeberSet_eq_image_isMinOn_weightedFWSignomial {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) {V : Fin m → TropProjTorus n}
    {Vrep : Fin m → Fin n → ℝ} (hV : ∀ i, toTropProjTorus n (Vrep i) = V i)
    {w : Fin m → ℝ} (hw : IsPosWeights w) :
    fermatWeberSet V w = toTropProjTorus n ''
      {x : Fin n → ℝ | x ∈ Convexity.zeroSumHyperplane (Fin n) ∧
        IsMinOn (weightedFWSignomial Vrep w).eval
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x} := by
  have hw_pos : ∀ i, 0 < w i := isPosWeights_iff.mp hw
  let V₀ : Fin m → Convexity.zeroSumHyperplane (Fin n) := fun i ↦ tropProjTorusEquivZeroSum hn (V i)
  have hV₀_coe : ∀ i, (V₀ i : Fin n → ℝ) = zeroSumRep hn (V i) :=
    fun i ↦ (zeroSumRep_def hn (V i)).symm
  have hV₀_proj : (fun i ↦ toTropProjTorus n (V₀ i : Fin n → ℝ)) = V :=
    funext fun i ↦ by rw [hV₀_coe, toTropProjTorus_zeroSumRep]
  obtain ⟨C, hC⟩ := weightedFWSignomialFun_sub_eq_of_toTropProjTorus_eq hn
    (V₁ := Vrep) (V₂ := fun i ↦ (V₀ i : Fin n → ℝ))
    (fun i ↦ by rw [hV i, hV₀_coe, toTropProjTorus_zeroSumRep]) w
  have heval : ∀ z : Fin n → ℝ, (weightedFWSignomial Vrep w).eval z =
      weightedFWSignomialFun (fun i ↦ (V₀ i : Fin n → ℝ)) w z + C := fun z ↦ by
    rw [eval_weightedFWSignomial hn Vrep (fun i ↦ (hw_pos i).le), hC z]
  have hmin_iff : ∀ {x : Fin n → ℝ}, x ∈ Convexity.zeroSumHyperplane (Fin n) →
      (toTropProjTorus n x ∈ fermatWeberSet V w ↔
        IsMinOn (weightedFWSignomial Vrep w).eval
          (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)) x) :=
    fun {x} hx ↦ by
      rw [← hV₀_proj, prop_trop_sig hm hn V₀ w hx, isMinOn_iff]
      exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ by
        rw [heval x, heval y]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  ext p; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨fun hp ↦ ⟨zeroSumRep hn p, ⟨zeroSumRep_mem_zeroSumHyperplane hn p,
    (hmin_iff (zeroSumRep_mem_zeroSumHyperplane hn p)).mp
      (by simpa only [toTropProjTorus_zeroSumRep] using hp)⟩,
    toTropProjTorus_zeroSumRep hn p⟩, ?_⟩
  rintro ⟨x, ⟨hx, hmin⟩, rfl⟩; exact (hmin_iff hx).mpr hmin

/-- If `(n : ℝ)⁻¹ • (1 : Fin n → ℝ)` lies in the relative interior of
`(weightedFWSignomial Vrep w).dualCellPolytope x₀` (`0 < m`, `0 < n`, `IsWeightVector w`), then
`fermatWeberSet V w` equals `covectorCell V (activeCovector Vrep x₀)`. -/
theorem fermatWeberSet_eq_covectorCell_of_central {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) {w : Fin m → ℝ} (hw : IsWeightVector w)
    {x₀ : Fin n → ℝ} (hcentral : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
      intrinsicInterior ℝ ((weightedFWSignomial Vrep w).dualCellPolytope x₀)) :
    fermatWeberSet V w = covectorCell V (activeCovector Vrep x₀) := by
  rw [fermatWeberSet_eq_image_isMinOn_weightedFWSignomial hm hn hV hw.isPosWeights,
    (lem_barycenter hn (support_weightedFWSignomial_nonempty hn Vrep w)
      (isHomogeneous_one_weightedFWSignomial hw Vrep) hcentral).1,
    closedCell_weightedFWSignomial_eq_covectorCellVec hn Vrep hw.isPosWeights x₀,
    covectorCell_eq_image hV]

/-- Central-cell containment theorem (`thm:containment`): given data `V` in `TropProjTorus n`
(`0 < m`, `0 < n`), any lift `Vrep` of `V`, and `IsWeightVector w`, `fermatWeberSet V w` is the
covector cell of `minTropConv V` dual to the central cell of `dualSubdivision` of
`weightedFWSignomial Vrep w`. -/
theorem thm_containment {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) {w : Fin m → ℝ} (hw : IsWeightVector w) :
    ∃ x₀ : Fin n → ℝ,
      (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
        intrinsicInterior ℝ ((weightedFWSignomial Vrep w).dualCellPolytope x₀) ∧
      (weightedFWSignomial Vrep w).IsInteriorDualCell
        ((weightedFWSignomial Vrep w).dualCellPolytope x₀) ∧
      fermatWeberSet V w = covectorCell V (activeCovector Vrep x₀) ∧
      fermatWeberSet V w ∈ tropPolytopeCovectorCells V ∧
      fermatWeberSet V w ⊆ minTropConv V := by
  let f := weightedFWSignomial Vrep w
  have hf : f.support.Nonempty := support_weightedFWSignomial_nonempty hn Vrep w
  have hnewt : f.newtonPolytope =
      Set.range (fun t : Convexity.StdSimplex ℝ (Fin n) ↦ ⇑t.weights) :=
    newtonPolytope_weightedFWSignomial Vrep hw
  have hbary_int : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ f.newtonPolytope :=
    hnewt ▸ barycenter_mem_intrinsicInterior_range_stdSimplex hn
  obtain ⟨x₀, hx₀⟩ := exists_mem_intrinsicInterior_dualCellPolytope_of_mem_newtonPolytope hf
    (intrinsicInterior_subset hbary_int)
  have hint_dual : f.IsInteriorDualCell (f.dualCellPolytope x₀) :=
    TropicalPolynomial.isInteriorDualCell_iff_newtonPolytope.mpr
      ⟨(n : ℝ)⁻¹ • (1 : Fin n → ℝ), intrinsicInterior_subset hx₀, hbary_int⟩
  have hfw_eq := fermatWeberSet_eq_covectorCell_of_central hm hn hV hw hx₀
  have hcell_mem := (covectorCell_activeCovector_mem_tropPolytope_iff_cover hm hn hV x₀).mpr
    ((isInteriorDualCell_weightedFWSignomial_iff_cover hm hn Vrep hw x₀).mp hint_dual)
  exact ⟨x₀, hx₀, hint_dual, hfw_eq, hfw_eq ▸ hcell_mem, hfw_eq ▸ hcell_mem.2⟩

/-- Positive-weights extension of `thm_containment` for arbitrary `IsPosWeights w`. -/
theorem thm_containment_posWeights {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    ∃ x₀ : Fin n → ℝ,
      (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈ intrinsicInterior ℝ
        ((weightedFWSignomial Vrep (normalizeWeights w)).dualCellPolytope x₀) ∧
      (weightedFWSignomial Vrep (normalizeWeights w)).IsInteriorDualCell
        ((weightedFWSignomial Vrep (normalizeWeights w)).dualCellPolytope x₀) ∧
      fermatWeberSet V w = covectorCell V (activeCovector Vrep x₀) ∧
      fermatWeberSet V w ∈ tropPolytopeCovectorCells V ∧
      fermatWeberSet V w ⊆ minTropConv V := by
  obtain ⟨x₀, hx₀, hint, hfw, hmem, hsub⟩ :=
    thm_containment hm hn hV (isWeightVector_normalizeWeights hm hw)
  rw [fermatWeberSet_normalizeWeights hm V hw] at hfw hmem hsub
  exact ⟨x₀, hx₀, hint, hfw, hmem, hsub⟩

private lemma isCompactPolyhedron_preimage_zeroSumHyperplane {n : ℕ} {K : Set (Fin n → ℝ)}
    (hKsub : K ⊆ (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ)))
    (hK : Convex.IsCompactPolyhedron K) :
    Convex.IsCompactPolyhedron
      ((Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ⁻¹' K) := by
  classical
  obtain ⟨⟨z₀, hz₀⟩, S, hSK⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp hK
  have hS_sub : ∀ s ∈ S, s ∈ Convexity.zeroSumHyperplane (Fin n) := fun s hs ↦
    hKsub (hSK ▸ subset_convexHull ℝ (S : Set (Fin n → ℝ)) (Finset.mem_coe.mpr hs))
  let S₀ : Finset (Convexity.zeroSumHyperplane (Fin n)) :=
    S.attach.image fun s ↦ ⟨s.1, hS_sub s.1 s.2⟩
  have himg_S₀ : (Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ''
      (S₀ : Set (Convexity.zeroSumHyperplane (Fin n))) = (S : Set (Fin n → ℝ)) := by
    ext x; simp only [Set.mem_image, Finset.mem_coe, S₀, Finset.mem_image, Finset.mem_attach,
      true_and]
    exact ⟨by rintro ⟨_, ⟨⟨a, ha⟩, rfl⟩, rfl⟩; exact ha,
      fun hx ↦ ⟨⟨x, hS_sub x hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩⟩
  have hconv_eq : convexHull ℝ (S₀ : Set (Convexity.zeroSumHyperplane (Fin n))) =
      (Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ⁻¹' K := by
    apply Set.image_injective.mpr Subtype.coe_injective
    have hlin := (Convexity.zeroSumHyperplane (Fin n)).subtype.image_convexHull
      (S₀ : Set (Convexity.zeroSumHyperplane (Fin n)))
    simp only [Submodule.coe_subtype] at hlin
    exact (hlin.trans (himg_S₀.symm ▸ hSK)).trans
      (Set.image_preimage_eq_iff.mpr (fun x hx ↦ ⟨⟨x, hKsub hx⟩, rfl⟩)).symm
  exact Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mpr
    ⟨⟨⟨z₀, hKsub hz₀⟩, hz₀⟩, S₀, hconv_eq⟩

/-- For `0 < m`, `0 < n`, data `V : Fin m → Convexity.zeroSumHyperplane (Fin n)`, and
`IsPosWeights w`, `fermatWeberSetH0 V w` is a compact convex polyhedron in
`Convexity.zeroSumHyperplane (Fin n)`. -/
theorem isCompactPolyhedron_fermatWeberSetH0 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → Convexity.zeroSumHyperplane (Fin n)) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    Convex.IsCompactPolyhedron (fermatWeberSetH0 V w) := by
  let Vproj : Fin m → TropProjTorus n := fun i ↦ toTropProjTorus n (V i : Fin n → ℝ)
  have hV : ∀ i, toTropProjTorus n (V i : Fin n → ℝ) = Vproj i := fun _ ↦ rfl
  obtain ⟨x₀, -, hint, hfw, -, -⟩ := thm_containment_posWeights hm hn hV hw
  let K : Set (Fin n → ℝ) := covectorCellVec (fun i ↦ (V i : Fin n → ℝ))
    (activeCovector (fun i ↦ (V i : Fin n → ℝ)) x₀) ∩
      (Convexity.zeroSumHyperplane (Fin n) : Set (Fin n → ℝ))
  have hK : Convex.IsCompactPolyhedron K :=
    (isCompactPolyhedron_covectorCellVec_inter_zeroSumHyperplane_iff hn _
      (isWeightVector_normalizeWeights hm hw) x₀).mpr hint
  have hV_rep : (fun i ↦ tropProjTorusEquivZeroSum hn (Vproj i)) = V :=
    funext fun i ↦ Subtype.ext ((zeroSumRep_def hn (Vproj i)).symm.trans
      (zeroSumRep_toTropProjTorus_of_mem hn (V i).2))
  have hH0_eq : fermatWeberSetH0 V w =
      (Subtype.val : Convexity.zeroSumHyperplane (Fin n) → Fin n → ℝ) ⁻¹' K := by
    rw [← hV_rep, ← image_fermatWeberSet_tropProjTorusEquivZeroSum hn Vproj w, hfw]
    apply Set.image_injective.mpr Subtype.coe_injective
    rw [subtype_image_tropProjTorusEquivZeroSum_covectorCell hn hV,
      Set.image_preimage_eq_iff.mpr (fun x hx ↦ ⟨⟨x, hx.2⟩, rfl⟩)]
  exact hH0_eq ▸ isCompactPolyhedron_preimage_zeroSumHyperplane Set.inter_subset_right hK

/-- For `0 < m`, `0 < n`, and `IsPosWeights w`, `fermatWeberSet V w` is nonempty. -/
theorem fermatWeberSet_nonempty {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    (fermatWeberSet V w).Nonempty := by
  have hH0 := (isCompactPolyhedron_fermatWeberSetH0 hm hn
    (fun i ↦ tropProjTorusEquivZeroSum hn (V i)) hw).nonempty
  rw [← image_fermatWeberSet_tropProjTorusEquivZeroSum hn V w] at hH0; exact hH0.of_image

/-- For `0 < m`, `0 < n`, and `IsPosWeights w`, `fermatWeberSet V w` is a convex polytope. -/
theorem isPolytope_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    Convex.IsPolytope (fermatWeberSet V w) := by
  classical
  let V₀ : Fin m → Convexity.zeroSumHyperplane (Fin n) :=
    fun i ↦ tropProjTorusEquivZeroSum hn (V i)
  obtain ⟨-, S₀, hS₀⟩ := Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
    (isCompactPolyhedron_fermatWeberSetH0 hm hn V₀ hw)
  let e := (tropProjTorusEquivZeroSum hn).symm
  have hlin := e.toLinearMap.image_convexHull (S₀ : Set (Convexity.zeroSumHyperplane (Fin n)))
  simp only [LinearEquiv.coe_coe] at hlin; refine ⟨S₀.image e, ?_⟩
  rw [Finset.coe_image, ← hlin, hS₀, ← image_fermatWeberSet_tropProjTorusEquivZeroSum hn V w]
  ext p; simp only [Set.mem_image, exists_exists_and_eq_and, e, LinearEquiv.symm_apply_apply,
    exists_eq_right]

/-- For `0 < m`, `0 < n`, and `IsPosWeights w`, `fermatWeberSet V w` has finitely many extreme
points. -/
theorem finite_extremePoints_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    ((fermatWeberSet V w).extremePoints ℝ).Finite :=
  (isPolytope_fermatWeberSet hm hn V hw).extremePoints_finite

/-- For `0 < m`, `0 < n`, and `IsPosWeights w`, `fermatWeberSet V w` equals the convex hull of its
extreme points. -/
theorem convexHull_extremePoints_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    convexHull ℝ ((fermatWeberSet V w).extremePoints ℝ) = fermatWeberSet V w := by
  let V₀ : Fin m → Convexity.zeroSumHyperplane (Fin n) :=
    fun i ↦ tropProjTorusEquivZeroSum hn (V i)
  have hpoly₀ : Convex.IsPolytope (fermatWeberSetH0 V₀ w) :=
    (Convex.isCompactPolyhedron_iff_nonempty_and_isPolytope.mp
      (isCompactPolyhedron_fermatWeberSetH0 hm hn V₀ hw)).2
  let e := (tropProjTorusEquivZeroSum hn).symm
  have he_img : e '' fermatWeberSetH0 V₀ w = fermatWeberSet V w := by
    rw [← image_fermatWeberSet_tropProjTorusEquivZeroSum hn V w]; ext p
    simp only [Set.mem_image, exists_exists_and_eq_and, e, LinearEquiv.symm_apply_apply,
      exists_eq_right]
  have hlin := e.toLinearMap.image_convexHull ((fermatWeberSetH0 V₀ w).extremePoints ℝ)
  simp only [LinearEquiv.coe_coe] at hlin
  rw [← he_img, ← image_extremePoints e (fermatWeberSetH0 V₀ w), ← hlin,
    ← hpoly₀.convexHull_extremePoints]

/-- For `0 < m`, `0 < n`, and `IsPosWeights w`, `((fermatWeberSet V w).extremePoints ℝ)` is
nonempty. -/
theorem nonempty_extremePoints_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {w : Fin m → ℝ} (hw : IsPosWeights w) :
    ((fermatWeberSet V w).extremePoints ℝ).Nonempty := by
  rw [← convexHull_nonempty_iff (𝕜 := ℝ), convexHull_extremePoints_fermatWeberSet hm hn V hw]
  exact fermatWeberSet_nonempty hm hn V hw

end ContainmentAndPolytope

/-! ### 3. Realizing every covector cell of `minTropConv V` (`thm:main-2`) -/

section RealizingCovectorCells

/-- Covector-cell realization theorem (`thm:main-2`): for `0 < m`, `0 < n`, data `V`, and every
`P ∈ tropPolytopeCovectorCells V`, there exists `IsWeightVector wP` with
`fermatWeberSet V wP = P`. -/
theorem thm_main_2 {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) {P : Set (TropProjTorus n)}
    (hP : P ∈ tropPolytopeCovectorCells V) :
    ∃ wP : Fin m → ℝ, IsWeightVector wP ∧ fermatWeberSet V wP = P := by
  obtain ⟨Vrep, hV, x₀, rfl⟩ := mem_covectorDecomposition_iff.mp hP.1
  have hCint := (isInteriorProductCell_activeBipartiteEdges_iff_cover hm hn Vrep x₀).mpr
    ((covectorCell_activeCovector_mem_tropPolytope_iff_cover hm hn hV x₀).mp hP)
  obtain ⟨wP, hwP, hwP_int⟩ :=
    exists_weightVector_mem_intrinsicInterior_simplexProductCell hm hn hCint
  have hcay_int := (mem_intrinsicInterior_simplexProductCell_activeBipartiteEdges_iff Vrep x₀ wP
    ((n : ℝ)⁻¹ • (1 : Fin n → ℝ))).mp hwP_int
  have hcentral : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
      intrinsicInterior ℝ ((weightedFWSignomial Vrep wP).dualCellPolytope x₀) := by
    rw [weightedFWSignomial_def]
    exact (thm_cayley_trick_intrinsicInterior_iff (fun i ↦ tropLinearForm (Vrep i))
      hwP x₀ ((n : ℝ)⁻¹ • (1 : Fin n → ℝ))).mp hcay_int
  exact ⟨wP, hwP, fermatWeberSet_eq_covectorCell_of_central hm hn hV hwP hcentral⟩

end RealizingCovectorCells

/-! ### 4. Main theorem (`thm:main`) and the title identity -/

section MainTheoremAndTitleIdentity

/-- Main characterization theorem (`thm:main`): for `0 < m`, `0 < n`, and data `V`, every positive
weight vector gives a covector cell of `minTropConv V` and every covector cell of `minTropConv V`
arises from some positive weight vector. -/
theorem thm_main {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (V : Fin m → TropProjTorus n) :
    (∀ w : Fin m → ℝ, IsPosWeights w →
      fermatWeberSet V w ⊆ minTropConv V ∧ fermatWeberSet V w ∈ tropPolytopeCovectorCells V) ∧
    (∀ P ∈ tropPolytopeCovectorCells V,
      ∃ w : Fin m → ℝ, IsPosWeights w ∧ fermatWeberSet V w = P) := by
  refine ⟨fun w hw ↦ ?_, fun P hP ↦ ?_⟩
  · obtain ⟨_, -, -, -, hmem, hsub⟩ :=
      thm_containment_posWeights hm hn (fun i ↦ toTropProjTorus_zeroSumRep hn (V i)) hw
    exact ⟨hsub, hmem⟩
  · obtain ⟨wP, hwP, rfl⟩ := thm_main_2 hm hn V hP; exact ⟨wP, hwP.isPosWeights, rfl⟩

/-- Normalized-weight formulation of `thm_main` with `IsWeightVector w`. -/
theorem thm_main_weightVector {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (V : Fin m → TropProjTorus n) :
    (∀ w : Fin m → ℝ, IsWeightVector w →
      fermatWeberSet V w ⊆ minTropConv V ∧ fermatWeberSet V w ∈ tropPolytopeCovectorCells V) ∧
    (∀ P ∈ tropPolytopeCovectorCells V,
      ∃ w : Fin m → ℝ, IsWeightVector w ∧ fermatWeberSet V w = P) :=
  ⟨fun w hw ↦ (thm_main hm hn V).1 w hw.isPosWeights, fun _ hP ↦ thm_main_2 hm hn V hP⟩

/-- The family of weighted Fermat–Weber sets over positive weight vectors equals
`tropPolytopeCovectorCells V`. -/
theorem setOf_fermatWeberSet_posWeights_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    {C | ∃ w : Fin m → ℝ, IsPosWeights w ∧ fermatWeberSet V w = C} =
      tropPolytopeCovectorCells V := by
  ext C; simp only [Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact ((thm_main hm hn V).1 w hw).2,
    fun hC ↦ (thm_main hm hn V).2 C hC⟩

/-- The family of weighted Fermat–Weber sets over normalized weight vectors equals
`tropPolytopeCovectorCells V`. -/
theorem setOf_fermatWeberSet_weightVector_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    {C | ∃ w : Fin m → ℝ, IsWeightVector w ∧ fermatWeberSet V w = C} =
      tropPolytopeCovectorCells V := by
  ext C; simp only [Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨w, hw, rfl⟩; exact ((thm_main_weightVector hm hn V).1 w hw).2,
    fun hC ↦ (thm_main_weightVector hm hn V).2 C hC⟩

/-- Title identity: `minTropConv V` equals the union of all weighted tropical Fermat–Weber sets
(`0 < m`, `0 < n`). -/
theorem minTropConv_eq_iUnion_fermatWeberSet {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    minTropConv V = ⋃ (w : Fin m → ℝ) (_ : IsPosWeights w), fermatWeberSet V w := by
  refine Set.Subset.antisymm ?_ (Set.iUnion₂_subset fun w hw ↦ ((thm_main hm hn V).1 w hw).1)
  rw [← minTropConv_eq_sUnion_tropPolytopeCovectorCells hm hn V]; intro p ⟨P, hP, hpP⟩
  obtain ⟨w, hw, rfl⟩ := (thm_main hm hn V).2 P hP; exact Set.mem_iUnion₂.mpr ⟨w, hw, hpP⟩

/-- Normalized-weight version of `minTropConv_eq_iUnion_fermatWeberSet`. -/
theorem minTropConv_eq_iUnion_fermatWeberSet_weightVector {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (V : Fin m → TropProjTorus n) :
    minTropConv V = ⋃ (w : Fin m → ℝ) (_ : IsWeightVector w), fermatWeberSet V w := by
  rw [minTropConv_eq_iUnion_fermatWeberSet hm hn V]
  refine Set.Subset.antisymm (Set.iUnion₂_subset fun w hw ↦ ?_)
    (Set.iUnion₂_subset fun w hw ↦ Set.subset_iUnion₂_of_subset w hw.isPosWeights Set.Subset.rfl)
  rw [← fermatWeberSet_normalizeWeights hm V hw]
  exact Set.subset_iUnion₂_of_subset (normalizeWeights w)
    (isWeightVector_normalizeWeights hm hw) Set.Subset.rfl

end MainTheoremAndTitleIdentity

/-! ### 5. Explicit Cayley recovery and running-example witnesses -/

section CayleyRecoveryAndWitnesses

/-- Explicit Cayley recovery (`sec:main`): if `IsWeightVector w` and
`cayleyVec (w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ))` belongs to the relative interior of the Cayley dual
cell at `x₀` for a lift `Vrep` of `V`, then `toTropProjTorus n x ∈ fermatWeberSet V w` iff
`∀ i, activeCovector Vrep x₀ i ⊆ activeCovector Vrep x i`. -/
theorem mem_fermatWeberSet_iff_activeCovector_subset_of_cayley {m n : ℕ}
    {V : Fin m → TropProjTorus n} {Vrep : Fin m → Fin n → ℝ}
    (hV : ∀ i, toTropProjTorus n (Vrep i) = V i) {w : Fin m → ℝ} (hw : IsWeightVector w)
    {x₀ : Fin n → ℝ} (hcay : TropicalPolynomial.cayleyVec (w, (n : ℝ)⁻¹ • (1 : Fin n → ℝ)) ∈
      intrinsicInterior ℝ
        ((TropicalPolynomial.cayleyPoly (fun i ↦ tropLinearForm (Vrep i))).dualCellPolytope
          (TropicalPolynomial.cayleyLiftVec (fun i ↦ tropLinearForm (Vrep i)) x₀)))
    (x : Fin n → ℝ) :
    toTropProjTorus n x ∈ fermatWeberSet V w ↔
      ∀ i : Fin m, activeCovector Vrep x₀ i ⊆ activeCovector Vrep x i := by
  rcases m with _ | m
  · have hsum := hw.sum_eq_one; simp at hsum
  have hcentral : (n : ℝ)⁻¹ • (1 : Fin n → ℝ) ∈
      intrinsicInterior ℝ ((weightedFWSignomial Vrep w).dualCellPolytope x₀) := by
    rw [weightedFWSignomial_def]
    exact (thm_cayley_trick_intrinsicInterior_iff (fun i ↦ tropLinearForm (Vrep i))
      hw x₀ ((n : ℝ)⁻¹ • (1 : Fin n → ℝ))).mp hcay
  rcases n with _ | n
  · have hmem := (weightedFWSignomial Vrep w).dualCellPolytope_subset_newtonPolytope x₀
      (intrinsicInterior_subset hcentral)
    rw [newtonPolytope_weightedFWSignomial Vrep hw,
      Convexity.StdSimplex.mem_range_toFun_comp_weights_iff] at hmem
    have h01 : (0 : ℝ) = 1 := by simpa using hmem.2
    norm_num at h01
  rw [fermatWeberSet_eq_covectorCell_of_central (Nat.succ_pos m) (Nat.succ_pos n) hV hw hcentral,
    toTropProjTorus_mem_covectorCell_iff hV]
  simp only [mem_covectorCellVec_iff, Finset.subset_iff, mem_activeCovector_iff]

private lemma forall_fin3_main {P : Fin 3 → Prop} : (∀ k, P k) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ k ↦ by fin_cases k <;> assumption⟩

private lemma covectorCell_runningEx_unif_eq :
    covectorCell runningExTorus (activeCovector runningExData ![0, -1, 0]) =
      {toTropProjTorus 3 ![0, -1, 0]} := by
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i :=
    fun i ↦ (runningExTorus_apply i).symm
  have hvec : ∀ x : Fin 3 → ℝ,
      x ∈ covectorCellVec runningExData (activeCovector runningExData ![0, -1, 0]) ↔
        x 0 = x 2 ∧ x 1 = x 2 - 1 := fun x ↦ by
    simp only [mem_covectorCellVec_iff, mem_activeCovector_iff, Fin.forall_fin_two,
      forall_fin3_main, runningExData_def]; norm_num
    exact ⟨fun h ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ by (repeat' constructor) <;> linarith⟩
  ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p
  rw [Set.mem_singleton_iff, toTropProjTorus_mem_covectorCell_iff hlift, hvec,
    toTropProjTorus_eq_iff]
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨x 2, funext fun j ↦ by fin_cases j <;> simp [h0, h1]⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
  change x 2 - 0 = c at h2; exact ⟨by linarith, by linarith⟩

private lemma covectorCell_runningEx_wt_eq :
    covectorCell runningExTorus (activeCovector runningExData ![1 / 2, -1, 0]) =
      segment ℝ (toTropProjTorus 3 ![0, -1, 0]) (toTropProjTorus 3 ![1, -1, 0]) := by
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i :=
    fun i ↦ (runningExTorus_apply i).symm
  have hvec : ∀ x : Fin 3 → ℝ,
      x ∈ covectorCellVec runningExData (activeCovector runningExData ![1 / 2, -1, 0]) ↔
        x 1 = x 2 - 1 ∧ x 2 ≤ x 0 ∧ x 0 ≤ x 2 + 1 := fun x ↦ by
    simp only [mem_covectorCellVec_iff, mem_activeCovector_iff, Fin.forall_fin_two,
      forall_fin3_main, runningExData_def]; norm_num
    exact ⟨fun h ↦ ⟨by linarith, by linarith, by linarith⟩,
      fun ⟨h1, hlo, hhi⟩ ↦ by (repeat' constructor) <;> linarith⟩
  ext p; obtain ⟨x, rfl⟩ := toTropProjTorus_surjective 3 p
  rw [toTropProjTorus_mem_covectorCell_iff hlift, hvec, segment_eq_image]
  simp only [Set.mem_image, Set.mem_Icc]
  refine ⟨fun ⟨h1, hlo, hhi⟩ ↦ ⟨x 0 - x 2, ⟨by linarith, by linarith⟩, ?_⟩,
    fun ⟨t, ⟨ht0, ht1⟩, hpt⟩ ↦ ?_⟩
  · rw [← map_smul, ← map_smul, ← map_add, toTropProjTorus_eq_iff]
    exact ⟨-(x 2), funext fun j ↦ by (fin_cases j <;> simp); linarith⟩
  · rw [← map_smul, ← map_smul, ← map_add, toTropProjTorus_eq_iff] at hpt; obtain ⟨c, hc⟩ := hpt
    have h0 := congrFun hc 0; have h1 := congrFun hc 1; have h2 := congrFun hc 2
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h2
    have h2' : (1 - t) * 0 + t * 0 - x 2 = c := h2; exact ⟨by linarith, by linarith, by linarith⟩

/-- For `runningExTorus` (`m = 2`, `n = 3`), uniform weights `(1/2, 1/2)` select the singleton
central covector cell `runningExCovectorCells 1 = {toTropProjTorus 3 ![0, -1, 0]}`. -/
theorem fermatWeberSet_runningEx_uniformWeights :
    fermatWeberSet runningExTorus runningExUniformWeights = runningExCovectorCells 1 ∧
      fermatWeberSet runningExTorus runningExUniformWeights =
        {toTropProjTorus 3 ![0, -1, 0]} := by
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i :=
    fun i ↦ (runningExTorus_apply i).symm
  have hcentral : ((3 : ℕ) : ℝ)⁻¹ • (1 : Fin 3 → ℝ) ∈ intrinsicInterior ℝ
      ((weightedFWSignomial runningExData runningExUniformWeights).dualCellPolytope
        ![0, -1, 0]) := by
    simpa only [show ((3 : ℕ) : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] using ex_cayley_trick.2.1
  have hfw := (fermatWeberSet_eq_covectorCell_of_central (by decide : 0 < 2) (by decide : 0 < 3)
    hlift isWeightVector_runningExUniformWeights hcentral).trans covectorCell_runningEx_unif_eq
  exact ⟨hfw.trans runningExCovectorCells_eq.2.1.symm, hfw⟩

/-- For `runningExTorus` (`m = 2`, `n = 3`), weights `(1/3, 2/3)` select the non-singleton
1-dimensional line-segment covector cell `runningExCovectorCells 4`. -/
theorem fermatWeberSet_runningEx_weights :
    fermatWeberSet runningExTorus runningExWeights = runningExCovectorCells 4 ∧
      fermatWeberSet runningExTorus runningExWeights =
        segment ℝ (toTropProjTorus 3 ![0, -1, 0]) (toTropProjTorus 3 ![1, -1, 0]) ∧
      ¬ (fermatWeberSet runningExTorus runningExWeights).Subsingleton := by
  have hlift : ∀ i, toTropProjTorus 3 (runningExData i) = runningExTorus i :=
    fun i ↦ (runningExTorus_apply i).symm
  have hcentral : ((3 : ℕ) : ℝ)⁻¹ • (1 : Fin 3 → ℝ) ∈ intrinsicInterior ℝ
      ((weightedFWSignomial runningExData runningExWeights).dualCellPolytope ![1 / 2, -1, 0]) := by
    simpa only [show ((3 : ℕ) : ℝ)⁻¹ = (1 / 3 : ℝ) by norm_num] using ex_cayley_trick.2.2
  have hseg := (fermatWeberSet_eq_covectorCell_of_central (by decide : 0 < 2) (by decide : 0 < 3)
    hlift isWeightVector_runningExWeights hcentral).trans covectorCell_runningEx_wt_eq
  have hcell := hseg.trans runningExCovectorCells_eq.2.2.2.2.symm
  exact ⟨hcell, hseg, hcell.symm ▸ ex_tconv.2.2.2.2.2.2.1⟩

end CayleyRecoveryAndWitnesses

end Papers.arxiv_2310_07732

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Per Berglund, Yang-Hui He, Elli Heyes,
   Edward Hirst, Vishnu Jejjala, Andre Lukas, "New Calabi-Yau Manifolds from Genetic
   Algorithms", arXiv:2306.06159 (v1), https://arxiv.org/abs/2306.06159, DOI:
   https://doi.org/10.1016/j.physletb.2024.138504. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06159.EquivalenceAndBounds
public import Papers.arxiv_2306_06159.NormalFormAlgorithm

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Normal Form Equivalence, 3D Polytope Helpers, and Step 4 Counterexample

Formalizes the lattice-equivalence characterization of `canonicalNormalForm`, reusable
3-dimensional polytope reflexivity and facet-normal helpers, and the explicit `3 × 4` reflexive
simplex counterexample demonstrating non-uniqueness of Appendix B Step 4 from Berglund–He–Heyes–
Hirst–Jejjala–Lukas (`arXiv:2306.06159v1`) under standard Lean axioms.

## Main declarations

* `canonicalNormalForm_eq_iff_isLatticeEquivReflexive`: characterization of integral lattice
  equivalence via `canonicalNormalForm` (`appendices.tex:52`).
* `colDualFn`, `isReflexivePolytope_pair_of_dotPolar`,
  `canonicalFacetNormals_eq_of_dotPolar_extreme`, `cross3`, `dot3`, `det3`, `det3_cramer`,
  `convex_dot_ge`, `rowHNF_eq_of_gl_mul`, `zero_mem_interior_of_pos_combo3`,
  `isCanonicalFacetNormal_of_witnesses3`, `facetFinEquiv`: reusable 3D polytope helpers.
* `ceStep4Matrix`, `ceStep4Matrix_def`, `isReflexivePolytope_ceStep4`,
  `step4_non_unique_counterexample`: explicit Step 4 non-uniqueness counterexample
  (`appendices.tex:79`).

## Source correspondence

Formalizes `appendices.tex`, Section `\label{sec:NF}` (Appendix B,
`appendices.tex:52, 79`) of `arXiv:2306.06159v1`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2306.06159/README.md` for Appendix B Step 4
non-uniqueness (`appendices.tex:79`, verified by `step4_non_unique_counterexample`).
-/

public section

open Set Toric.Duality Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding IsExposed.eq_latticePolytope_filter IsLatticeEquivReflexive
  isIntegralLattice_stdIncl stdIncl stdIncl_apply

namespace Papers.arxiv_2306_06159

/-! ### 1. Lattice Equivalence Characterization of Canonical Normal Form -/

section LatticeEquivalence

/-- For vertex matrices `V₁, V₂`, equality of canonical normal forms characterizes integral
lattice equivalence `IsLatticeEquivReflexive` (`appendices.tex:52`). -/
theorem canonicalNormalForm_eq_iff_isLatticeEquivReflexive {n Nv : ℕ}
    {V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ} (hV₁ : IsVertexMatrix V₁) (hV₂ : IsVertexMatrix V₂) :
    canonicalNormalForm V₁ = canonicalNormalForm V₂ ↔
      IsLatticeEquivReflexive (stdIncl n) (polytopeOfMatrix V₁)
        (stdIncl n) (polytopeOfMatrix V₂) :=
  (canonicalNormalForm_eq_iff_matrixEquiv V₁ V₂).trans
    (isVertexMatrix_matrixEquiv_iff_isLatticeEquivReflexive hV₁ hV₂)

end LatticeEquivalence

/-! ### 2. Reusable 3D Polytope Helpers and Step 4 Non-Uniqueness Counterexample -/

section Step4Counterexample

/-- Linear functional evaluating the dot product with column `j` of `V`. -/
def colDualFn {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) :
    Fin Nv → Module.Dual ℝ (Fin n → ℝ) := fun j ↦
  { toFun := fun u ↦ ∑ k : Fin n, (V k j : ℝ) * u k,
    map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib],
    map_smul' := fun _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Evaluation of `colDualFn V j` on `u`. -/
@[simp]
theorem colDualFn_apply {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ) (j : Fin Nv)
    (u : Fin n → ℝ) :
    colDualFn V j u = ∑ k : Fin n, (V k j : ℝ) * u k := by rfl

/-- Pairwise polar duality criterion establishing `IsReflexivePolytope` for `polytopeOfMatrix V`
together with `dualPolar (polytopeOfMatrix V) = latticePolytope (stdIncl n) T`. -/
theorem isReflexivePolytope_pair_of_dotPolar {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (T : Finset (Fin n → ℤ)) (h0P : (0 : Fin n → ℝ) ∈ interior (primalPolytopeOfMatrix V))
    (h0Q : (0 : Fin n → ℝ) ∈ interior (latticePolytope (stdIncl n) T))
    (hpol : ∀ y : Fin n → ℝ, (∀ z ∈ columnFinset V, -1 ≤ ∑ k : Fin n, (z k : ℝ) * y k) ↔
        y ∈ latticePolytope (stdIncl n) T) :
    IsReflexivePolytope (isIntegralLattice_stdIncl n) (polytopeOfMatrix V) ∧
      dualPolar (polytopeOfMatrix V) = latticePolytope (stdIncl n) T := by
  classical
  let hi := isIntegralLattice_stdIncl n
  let P := primalPolytopeOfMatrix V; let Q := latticePolytope (stdIncl n) T
  have himg_lat : ∀ U : Finset (Fin n → ℤ), stdDotEquiv n '' latticePolytope (stdIncl n) U =
      latticePolytope (dualCharacter hi) (U.image stdDotChar) := fun U ↦ by
    rw [latticePolytope_def, latticePolytope_def]
    change (stdDotEquiv n).toLinearEquiv.toLinearMap '' convexHull ℝ (stdIncl n '' ↑U) = _
    rw [(stdDotEquiv n).toLinearEquiv.toLinearMap.image_convexHull, Set.image_image]
    congr 1; ext f; simp only [Finset.coe_image, mem_image, Finset.mem_coe]
    exact ⟨fun ⟨w, hw, hwf⟩ ↦ ⟨stdDotChar w, ⟨w, hw, rfl⟩, hwf ▸ (stdDotEquiv_stdIncl n w).symm⟩,
      fun ⟨_, ⟨w, hw, rfl⟩, hwf⟩ ↦ ⟨w, hw, hwf ▸ stdDotEquiv_stdIncl n w⟩⟩
  have hQ_pol : primalPolar Q = polytopeOfMatrix V := by
    have hP_bip : dualPolar (primalPolar P) = P := by
      dsimp [P]; rw [primalPolytopeOfMatrix_def]
      exact dualPolar_primalPolar
        (isCompact_latticePolytope (stdIncl n) (columnFinset V)).isClosed
        (convex_latticePolytope (stdIncl n) (columnFinset V))
        (by rw [← primalPolytopeOfMatrix_def]; exact interior_subset h0P)
    have hP_pol : primalPolar P = stdDotEquiv n '' Q := by
      ext f; obtain ⟨y, rfl⟩ : ∃ y, stdDotEquiv n y = f := ⟨(stdDotEquiv n).symm f, by simp⟩
      rw [(stdDotEquiv n).injective.mem_set_image]
      dsimp [P]; rw [primalPolytopeOfMatrix_def, latticePolytope_def, primalPolar_convexHull]
      simp only [mem_primalPolar, mem_image, Finset.mem_coe, forall_exists_index, and_imp,
        forall_apply_eq_imp_iff₂]; rw [← hpol y]
      refine forall₂_congr fun z _ ↦ ?_; rw [stdDotEquiv_apply]; simp [stdIncl_apply, mul_comm]
    rw [polytopeOfMatrix_def]; ext f
    obtain ⟨x, rfl⟩ : ∃ x, stdDotEquiv n x = f := ⟨(stdDotEquiv n).symm f, by simp⟩
    rw [(stdDotEquiv n).injective.mem_set_image]; change _ ↔ x ∈ P
    rw [← hP_bip, mem_dualPolar, hP_pol]
    simp only [mem_primalPolar, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine forall₂_congr fun y _ ↦ ?_; rw [stdDotEquiv_apply, stdDotEquiv_apply]; simp [mul_comm]
  have hQ_refl : IsPrimalReflexivePolytope hi Q :=
    ⟨⟨T, rfl⟩, h0Q, ⟨(columnFinset V).image stdDotChar, by
      rw [hQ_pol, polytopeOfMatrix_def, primalPolytopeOfMatrix_def, himg_lat]⟩⟩
  exact ⟨hQ_pol ▸ hQ_refl.polar, by rw [← hQ_pol, hQ_refl.dualPolar_primalPolar]⟩

/-- Identifies `canonicalFacetNormals V` with `T.image (fun w ↦ (w, 1))` from polar duality and
witnessed facet normals for each `w ∈ T`. -/
theorem canonicalFacetNormals_eq_of_dotPolar_extreme {n Nv : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (T : Finset (Fin n → ℤ)) (h0P : (0 : Fin n → ℝ) ∈ interior (primalPolytopeOfMatrix V))
    (hpol : ∀ y : Fin n → ℝ, (∀ z ∈ columnFinset V, -1 ≤ ∑ k : Fin n, (z k : ℝ) * y k) ↔
        y ∈ latticePolytope (stdIncl n) T)
    (hT_canon : ∀ w ∈ T, IsCanonicalFacetNormal V (w, 1)) :
    canonicalFacetNormals V = T.image (fun w ↦ (w, 1)) := by
  classical
  ext ⟨w, c⟩; rw [mem_canonicalFacetNormals, Finset.mem_image]
  refine ⟨fun hcanon ↦ ?_, fun ⟨w', hw', hweq⟩ ↦ hweq ▸ hT_canon w' hw'⟩
  obtain ⟨hw_prim, hge, hne, hdim, _⟩ := (isCanonicalFacetNormal_def V (w, c)).mp hcanon
  have hc_pos : 0 < c := by
    by_contra hle; push Not at hle
    have hw_ne : stdIncl n w ≠ 0 := fun h0 ↦ hw_prim.ne_zero (funext fun k ↦ by
      have hk := congrFun h0 k; simp only [stdIncl_apply, Pi.zero_apply] at hk; exact_mod_cast hk)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0P)
    let t : ℝ := (r / 2) / ‖stdIncl n w‖; have ht : 0 < t := by positivity
    have hbad := hge (-(t • stdIncl n w)) (hball (by
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
      dsimp [t]; rw [div_mul_cancel₀ _ (norm_pos_iff.mpr hw_ne).ne']; linarith))
    obtain ⟨k₀, hk₀⟩ : ∃ k, w k ≠ 0 := by
      by_contra h; push Not at h; exact hw_prim.ne_zero (funext h)
    have hns : 0 < ∑ k : Fin n, (w k : ℝ) * (w k : ℝ) := Finset.sum_pos'
      (fun _ _ ↦ mul_self_nonneg _)
      ⟨k₀, Finset.mem_univ k₀, mul_self_pos.mpr (by exact_mod_cast hk₀)⟩
    have hcalc : (∑ k : Fin n, (w k : ℝ) * ((-(t • stdIncl n w)) k)) + (c : ℝ) =
        -t * (∑ k : Fin n, (w k : ℝ) * (w k : ℝ)) + (c : ℝ) := by
      congr 1; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [stdIncl_apply]; ring
    rw [hcalc] at hbad; have hcR : (c : ℝ) ≤ 0 := Int.cast_nonpos.mpr hle
    linarith [mul_pos ht hns]
  let y : Fin n → ℝ := (c : ℝ)⁻¹ • stdIncl n w
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc_pos
  have hdot_c : ∀ u : Fin n → ℝ,
      ∑ k : Fin n, u k * y k = (c : ℝ)⁻¹ * ∑ k : Fin n, (w k : ℝ) * u k := fun u ↦ by
    simp only [y, Pi.smul_apply, smul_eq_mul, stdIncl_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hyQ : y ∈ latticePolytope (stdIncl n) T := (hpol y).mp fun z hz ↦ by
    have hzge := hge (stdIncl n z) (primalPolytopeOfMatrix_def V ▸ mem_latticePolytope_of_mem hz)
    simp only [stdIncl_apply] at hzge
    rw [show ∑ k, (z k : ℝ) * y k = (c : ℝ)⁻¹ * ∑ k, (w k : ℝ) * (z k : ℝ) from by
      simpa [stdIncl_apply] using hdot_c (stdIncl n z), le_inv_mul_iff₀ hcR]; linarith
  have hQ_poly : latticePolytope (stdIncl n) T =
      TauCeti.polyhedron (colDualFn V) (fun _ ↦ (-1 : ℝ)) := by
    ext u; rw [TauCeti.mem_polyhedron, ← hpol u]
    simp only [mem_columnFinset, forall_exists_index, forall_apply_eq_imp_iff, colDualFn,
      columnVec_apply]; rfl
  have hy_ext : y ∈ (latticePolytope (stdIncl n) T).extremePoints ℝ := by
    rw [hQ_poly, TauCeti.mem_extremePoints_polyhedron_iff]; refine ⟨hQ_poly ▸ hyQ, fun u hu ↦ ?_⟩
    let F := primalHyperplaneFace V w c
    let SF := (columnFinset V).filter (fun v ↦ stdIncl n v ∈ F)
    have hF_eq : F = latticePolytope (stdIncl n) SF :=
      IsExposed.eq_latticePolytope_filter (stdIncl n) (columnFinset V)
        (primalPolytopeOfMatrix_def V ▸ isExposed_primalHyperplaneFace hge hne)
    obtain ⟨v₀, hv₀⟩ : SF.Nonempty := by
      by_contra hS0; rw [Finset.not_nonempty_iff_eq_empty] at hS0; obtain ⟨x, hx⟩ := hne
      exact Set.notMem_empty x ((by rw [hF_eq, hS0, latticePolytope_empty] : F = ∅) ▸ hx)
    have hv_active : ∀ v ∈ SF, ∑ k : Fin n, (v k : ℝ) * y k = -1 := fun v hv ↦ by
      have hv_face : stdIncl n v ∈ primalHyperplaneFace V w c := (Finset.mem_filter.mp hv).2
      rw [primalHyperplaneFace_def] at hv_face
      rw [show ∑ k, (v k : ℝ) * y k = (c : ℝ)⁻¹ * ∑ k, (w k : ℝ) * (v k : ℝ) from by
          simpa [stdIncl_apply] using hdot_c (stdIncl n v),
        show ∑ k, (w k : ℝ) * (v k : ℝ) = -(c : ℝ) from
          eq_neg_of_add_eq_zero_left (by simpa [stdIncl_apply] using hv_face.2),
        mul_neg, inv_mul_cancel₀ hcR.ne']
    have hu_SF : ∀ v ∈ SF, ∑ k : Fin n, (v k : ℝ) * u k = 0 := fun v hv ↦ by
      obtain ⟨j, hj⟩ := mem_columnFinset.mp (Finset.mem_filter.mp hv).1
      have hj_act : j ∈ TauCeti.activeSet (colDualFn V) (fun _ ↦ (-1 : ℝ)) y := by
        rw [TauCeti.mem_activeSet]; change ∑ k, (V k j : ℝ) * y k = -1
        simpa [← hj, columnVec_apply] using hv_active v hv
      have huj := hu j hj_act; change ∑ k, (V k j : ℝ) * u k = 0 at huj
      simpa [← hj, columnVec_apply] using huj
    let φ_u := (stdDotEquiv n u).toLinearMap
    have hpt_u : ∀ x ∈ F, φ_u x = 0 := fun x hx ↦ by
      rw [hF_eq, latticePolytope_def] at hx
      have hconv : Convex ℝ {x : Fin n → ℝ | φ_u x = 0} := fun x₁ hx₁ x₂ hx₂ a b _ _ _ ↦ by
        simp only [Set.mem_ofPred_eq, map_add, map_smul, smul_eq_mul] at hx₁ hx₂ ⊢
        rw [hx₁, hx₂]; ring
      refine convexHull_min ?_ hconv hx; rintro _ ⟨v, hv, rfl⟩
      simp only [Set.mem_ofPred_eq, φ_u, ContinuousLinearMap.coe_coe, stdDotEquiv_apply,
        stdIncl_apply]; simpa [mul_comm] using hu_SF v (Finset.mem_coe.mp hv)
    have hV_ker : vectorSpan ℝ F ≤ LinearMap.ker φ_u := vectorSpan_le_ker_of_const hpt_u
    have hv₀_ker : stdIncl n v₀ ∈ LinearMap.ker φ_u := by
      rw [LinearMap.mem_ker]; simp only [φ_u, ContinuousLinearMap.coe_coe, stdDotEquiv_apply,
        stdIncl_apply]; simpa [mul_comm] using hu_SF v₀ hv₀
    have hy_v₀ : (stdDotEquiv n y) (stdIncl n v₀) = -1 := by
      rw [stdDotEquiv_apply]; simp_rw [mul_comm (y _)]; exact hv_active v₀ hv₀
    have hv₀_ne : stdIncl n v₀ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hy_v₀; norm_num at hy_v₀
    have hle_y : vectorSpan ℝ F ≤ LinearMap.ker (stdDotEquiv n y).toLinearMap :=
      vectorSpan_le_ker_of_const (c := -1) fun x hx ↦ by
        have hx' : x ∈ primalHyperplaneFace V w c := hx
        rw [primalHyperplaneFace_def] at hx'
        rw [ContinuousLinearMap.coe_coe, stdDotEquiv_apply]; simp_rw [mul_comm (y _)]
        rw [hdot_c x, eq_neg_of_add_eq_zero_left hx'.2, mul_neg, inv_mul_cancel₀ hcR.ne']
    have hdisj : Disjoint (vectorSpan ℝ F) (Submodule.span ℝ {stdIncl n v₀}) := by
      rw [Submodule.disjoint_def]; intro z hzV hzS
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hzS
      have hzy := LinearMap.mem_ker.mp (hle_y hzV)
      change (stdDotEquiv n y) (r • stdIncl n v₀) = 0 at hzy
      rw [map_smul, smul_eq_mul, hy_v₀] at hzy; simp [show r = 0 by linarith]
    have hspan_top : vectorSpan ℝ F ⊔ Submodule.span ℝ {stdIncl n v₀} = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hfin := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ F)
        (Submodule.span ℝ {stdIncl n v₀})
      rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv₀_ne,
        ← affineDim_def] at hfin; rw [hfin, hdim, Module.finrank_fin_fun]
    have hker_top : LinearMap.ker φ_u = ⊤ :=
      top_le_iff.mp (hspan_top ▸ sup_le hV_ker (Submodule.span_le.mpr (by simpa using hv₀_ker)))
    ext k; have hk := LinearMap.congr_fun (LinearMap.ker_eq_top.mp hker_top)
      (stdIncl n (Pi.basisFun ℤ (Fin n) k))
    change (stdDotEquiv n u) (stdIncl n (Pi.basisFun ℤ (Fin n) k)) = 0 at hk
    rwa [basis_eval_stdDot_real] at hk
  obtain ⟨w', hw', hwy⟩ := IsLatticePolytope.extremePoints_subset hy_ext
  have hw_eq : w = c.toNat • w' := funext fun k ↦ by
    have hk := congrFun hwy k; simp only [y, Pi.smul_apply, smul_eq_mul, stdIncl_apply] at hk
    have hmul : (w k : ℝ) = (c : ℝ) * (w' k : ℝ) := by
      calc (w k : ℝ) = (c : ℝ) * ((c : ℝ)⁻¹ * (w k : ℝ)) := by rw [mul_inv_cancel_left₀ hcR.ne']
        _ = (c : ℝ) * (w' k : ℝ) := by rw [← hk]
    simp only [Pi.smul_apply, nsmul_eq_mul, Int.toNat_of_nonneg hc_pos.le]; exact_mod_cast hmul
  have hc_one : c = 1 := by have := hw_prim.eq_one_of_eq_nsmul hw_eq; omega
  subst hc_one; exact ⟨w', hw', by ext <;> simp [hw_eq]⟩

/-- Cross product of two `3`-vectors over a ring `R`. -/
@[expose] def cross3 {R : Type*} [Ring R] (a b : Fin 3 → R) : Fin 3 → R :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem cross3_def {R : Type*} [Ring R] (a b : Fin 3 → R) :
    cross3 a b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by rfl

/-- Standard dot product of two `3`-vectors over a ring `R`. -/
@[expose] def dot3 {R : Type*} [Ring R] (a b : Fin 3 → R) : R :=
  a 0 * b 0 + a 1 * b 1 + a 2 * b 2

theorem dot3_def {R : Type*} [Ring R] (a b : Fin 3 → R) :
    dot3 a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by rfl

/-- Scalar triple product `a · (b × c)` of three `3`-vectors over a ring `R`. -/
@[expose] def det3 {R : Type*} [Ring R] (a b c : Fin 3 → R) : R :=
  dot3 a (cross3 b c)

theorem det3_def {R : Type*} [Ring R] (a b c : Fin 3 → R) :
    det3 a b c = dot3 a (cross3 b c) := by rfl

/-- Three-dimensional Cramer identity for `det3 a b c • y`. -/
theorem det3_cramer {R : Type*} [CommRing R] (a b c y : Fin 3 → R) :
    det3 a b c • y = dot3 a y • cross3 b c + dot3 b y • cross3 c a + dot3 c y • cross3 a b := by
  ext k; fin_cases k <;> simp [det3, dot3, cross3] <;> ring

/-- Convexity of the half-space `{x : Fin n → ℝ | c ≤ ∑ k, w k * x k}`. -/
theorem convex_dot_ge {n : ℕ} (w : Fin n → ℝ) (c : ℝ) :
    Convex ℝ {x : Fin n → ℝ | c ≤ ∑ k : Fin n, w k * x k} := fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ by
  change c ≤ ∑ k, w k * (a * x₁ k + b * x₂ k)
  have hs : ∀ x : Fin n → ℝ, ∀ s : ℝ, ∑ k, w k * (s * x k) = s * ∑ k, w k * x k := fun x s ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib, hs]
  have h1 : c ≤ ∑ k, w k * x₁ k := hx₁; have h2 : c ≤ ∑ k, w k * x₂ k := hx₂
  calc c = a * c + b * c := by linear_combination -c * hab
    _ ≤ a * (∑ k, w k * x₁ k) + b * (∑ k, w k * x₂ k) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- Computes `A.rowHermiteNormalForm = H` from a `GL(n, ℤ)` witness `U.val * A = H` and
`H.IsRowHNF`. -/
theorem rowHNF_eq_of_gl_mul {n m : ℕ} {A H : Matrix (Fin n) (Fin m) ℤ} (U : GL (Fin n) ℤ)
    (hmul : U.val * A = H) (hH : H.IsRowHNF) : A.rowHermiteNormalForm = H :=
  (Matrix.rowHermiteNormalForm_eq_of_unit_mul hmul).trans hH.rowHermiteNormalForm_eq

/-- Places `0` in the interior of `latticePolytope (stdIncl 3) S` from a positively weighted
vanishing combination of `4` points of `S` whose first `3` have nonzero determinant. -/
theorem zero_mem_interior_of_pos_combo3 (S : Finset (Fin 3 → ℤ))
    (u : Fin 4 → Fin 3 → ℤ) (hu : ∀ i, u i ∈ S)
    (c : Fin 4 → ℕ) (hc : ∀ i, 0 < c i) (hsum0 : ∑ i : Fin 4, (c i : ℤ) • u i = 0)
    (hdet : det3 (u 0) (u 1) (u 2) ≠ 0) :
    (0 : Fin 3 → ℝ) ∈ interior (latticePolytope (stdIncl 3) S) := by
  classical
  let ur : Fin 4 → Fin 3 → ℝ := fun i ↦ stdIncl 3 (u i)
  let D : ℝ := det3 (ur 0) (ur 1) (ur 2)
  have hD : D ≠ 0 := by
    have hd : D = ((det3 (u 0) (u 1) (u 2) : ℤ) : ℝ) := by
      dsimp [D, ur, det3, dot3, cross3, stdIncl_apply]; push_cast; rfl
    rw [hd]; exact_mod_cast hdet
  let t₀ : (Fin 3 → ℝ) → ℝ := fun y ↦ det3 y (ur 1) (ur 2) / D
  let t₁ : (Fin 3 → ℝ) → ℝ := fun y ↦ det3 (ur 0) y (ur 2) / D
  let t₂ : (Fin 3 → ℝ) → ℝ := fun y ↦ det3 (ur 0) (ur 1) y / D
  let C : ℝ := ∑ i : Fin 4, (c i : ℝ)
  have hC : 0 < C := Finset.sum_pos (fun i _ ↦ Nat.cast_pos.mpr (hc i)) Finset.univ_nonempty
  let wt : Fin 4 → (Fin 3 → ℝ) → ℝ := fun i y ↦
    (1 - (t₀ y + t₁ y + t₂ y)) * ((c i : ℝ) / C) +
      match i with | 0 => t₀ y | 1 => t₁ y | 2 => t₂ y | 3 => 0
  have hcont : ∀ i : Fin 4, Continuous (wt i) := fun i ↦ by
    have : Continuous t₀ := by dsimp [t₀, det3, dot3, cross3]; fun_prop
    have : Continuous t₁ := by dsimp [t₁, det3, dot3, cross3]; fun_prop
    have : Continuous t₂ := by dsimp [t₂, det3, dot3, cross3]; fun_prop
    fin_cases i <;> exact Continuous.add
      (Continuous.mul (by fun_prop) continuous_const) (by fun_prop)
  have hpos0 : ∀ i : Fin 4, 0 < wt i 0 := fun i ↦ by
    have h0 : t₀ 0 = 0 := by simp [t₀, det3, dot3, cross3]
    have h1 : t₁ 0 = 0 := by simp [t₁, det3, dot3, cross3]
    have h2 : t₂ 0 = 0 := by simp [t₂, det3, dot3, cross3]
    fin_cases i <;> simp only [wt, h0, h1, h2, sub_zero, add_zero, one_mul] <;>
      exact div_pos (Nat.cast_pos.mpr (hc _)) hC
  have hopen : IsOpen {y : Fin 3 → ℝ | ∀ i : Fin 4, 0 < wt i y} := by
    rw [show {y : Fin 3 → ℝ | ∀ i : Fin 4, 0 < wt i y} =
      ⋂ i : Fin 4, {y : Fin 3 → ℝ | 0 < wt i y} from by ext y; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (hcont i)
  refine mem_interior.mpr ⟨_, fun y hy ↦ ?_, hopen, hpos0⟩
  have hy_sum : ∑ i : Fin 4, wt i y = 1 := by
    simp only [Fin.sum_univ_four, wt]
    have hC_sum : (c 0 : ℝ) / C + (c 1 : ℝ) / C + (c 2 : ℝ) / C + (c 3 : ℝ) / C = 1 := by
      rw [← add_div, ← add_div, ← add_div, show (c 0 : ℝ) + (c 1 : ℝ) + (c 2 : ℝ) + (c 3 : ℝ) = C
        from by dsimp [C]; rw [Fin.sum_univ_four], div_self hC.ne']
    linear_combination (1 - (t₀ y + t₁ y + t₂ y)) * hC_sum
  have hy_comb : ∑ i : Fin 4, wt i y • ur i = y := by
    have h0vec : ∑ i : Fin 4, (c i : ℝ) • ur i = 0 := by
      ext k; simpa [ur, stdIncl_apply, Finset.sum_apply] using
        (by exact_mod_cast congrFun hsum0 k : ((∑ i : Fin 4, (c i : ℤ) • u i) k : ℝ) = 0)
    have hrep : t₀ y • ur 0 + t₁ y • ur 1 + t₂ y • ur 2 = y := by
      have hcr := det3_cramer (ur 0) (ur 1) (ur 2) y; ext k; have hck := congrFun hcr k
      have hid : (t₀ y • ur 0 + t₁ y • ur 1 + t₂ y • ur 2) k =
          (det3 y (ur 1) (ur 2) * ur 0 k + det3 (ur 0) y (ur 2) * ur 1 k +
            det3 (ur 0) (ur 1) y * ur 2 k) / D := by simp [t₀, t₁, t₂]; ring
      rw [hid, div_eq_iff hD]; dsimp [D] at hck ⊢
      fin_cases k <;> simp [ur, det3, dot3, cross3] at hck ⊢ <;> linear_combination hck
    calc ∑ i : Fin 4, wt i y • ur i
        = ((1 - (t₀ y + t₁ y + t₂ y)) / C) • (∑ i : Fin 4, (c i : ℝ) • ur i) +
            (t₀ y • ur 0 + t₁ y • ur 1 + t₂ y • ur 2) := by
          ext k; simp only [Fin.sum_univ_four, wt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_apply]; ring
      _ = y := by rw [h0vec, smul_zero, zero_add, hrep]
  rw [← hy_comb, latticePolytope_def]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ (hy i).le) hy_sum
    (fun i _ ↦ subset_convexHull ℝ _ ⟨u i, hu i, rfl⟩)

/-- Verifies `IsCanonicalFacetNormal V (w, 1)` for a `3`-row matrix `V` from a `±1` entry
witness, nonnegativity on columns, `0 ∈ primalPolytopeOfMatrix V`, and three non-collinear active
columns. -/
theorem isCanonicalFacetNormal_of_witnesses3 {Nv : ℕ} (V : Matrix (Fin 3) (Fin Nv) ℤ)
    (w : Fin 3 → ℤ) (k₀ : Fin 3) (hk₀ : w k₀ = 1 ∨ w k₀ = -1)
    (hge : ∀ j : Fin Nv, 0 ≤ (∑ k : Fin 3, w k * V k j) + 1)
    (h0P : (0 : Fin 3 → ℝ) ∈ primalPolytopeOfMatrix V) (j₀ j₁ j₂ : Fin Nv)
    (h0 : (∑ k : Fin 3, w k * V k j₀) + 1 = 0)
    (h1 : (∑ k : Fin 3, w k * V k j₁) + 1 = 0) (h2 : (∑ k : Fin 3, w k * V k j₂) + 1 = 0)
    (hdet : det3 (columnVec V j₁ - columnVec V j₀) (columnVec V j₂ - columnVec V j₀) w ≠ 0) :
    IsCanonicalFacetNormal V (w, 1) := by
  have hprim : TauCeti.IsPrimitive w := by
    rw [TauCeti.isPrimitive_def]
    let φ : (Fin 3 → ℤ) →ₗ[ℤ] ℤ :=
      { toFun := fun z ↦ w k₀ * z k₀, map_add' := fun _ _ ↦ by simp [mul_add],
        map_smul' := fun _ _ ↦ by simp; ring }
    exact ⟨φ, by rcases hk₀ with h | h <;> simp [φ, h]⟩
  have hgeR : ∀ x ∈ primalPolytopeOfMatrix V,
      0 ≤ (∑ k : Fin 3, (w k : ℝ) * x k) + 1 := fun x hx ↦ by
    have hconv : Convex ℝ {x : Fin 3 → ℝ | 0 ≤ (∑ k : Fin 3, (w k : ℝ) * x k) + 1} := by
      convert convex_dot_ge (fun k ↦ (w k : ℝ)) (-1) using 1
      ext y; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
    rw [primalPolytopeOfMatrix_def, latticePolytope_def] at hx; refine convexHull_min ?_ hconv hx
    rintro _ ⟨v, hv, rfl⟩; obtain ⟨j, rfl⟩ := mem_columnFinset.mp (Finset.mem_coe.mp hv)
    simpa [stdIncl_apply, columnVec_apply] using (by exact_mod_cast hge j : (0 : ℝ) ≤ _)
  have hon : ∀ j, (∑ k : Fin 3, w k * V k j) + 1 = 0 →
      stdIncl 3 (columnVec V j) ∈ primalHyperplaneFace V w 1 := fun j hj ↦ by
    rw [primalHyperplaneFace_def]
    refine ⟨primalPolytopeOfMatrix_def V ▸
      mem_latticePolytope_of_mem (mem_columnFinset.mpr ⟨j, rfl⟩), ?_⟩
    simpa [stdIncl_apply, columnVec_apply] using (by exact_mod_cast hj : (_ : ℝ) = 0)
  have hface0 := hon j₀ h0; have hface1 := hon j₁ h1; have hface2 := hon j₂ h2
  have hdim : affineDim (primalHyperplaneFace V w 1) + 1 = 3 := by
    let d₁ := stdIncl 3 (columnVec V j₁) - stdIncl 3 (columnVec V j₀)
    let d₂ := stdIncl 3 (columnVec V j₂) - stdIncl 3 (columnVec V j₀)
    have hli : LinearIndependent ℝ ![d₁, d₂] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have hdR : det3 d₁ d₂ (stdIncl 3 w) ≠ 0 := by
        have hc : det3 d₁ d₂ (stdIncl 3 w) = ((det3 (columnVec V j₁ - columnVec V j₀)
            (columnVec V j₂ - columnVec V j₀) w : ℤ) : ℝ) := by
          dsimp [d₁, d₂, det3, dot3, cross3, stdIncl_apply]; push_cast; rfl
        rw [hc]; exact_mod_cast hdet
      have hg0 : g 0 • d₁ + g 1 • d₂ = 0 := by simpa [Fin.sum_univ_two] using hg
      have h0d : g 0 * det3 d₁ d₂ (stdIncl 3 w) = 0 := by
        rw [← show det3 (g 0 • d₁ + g 1 • d₂) d₂ (stdIncl 3 w) = g 0 * det3 d₁ d₂ (stdIncl 3 w)
            from by simp [det3, dot3, cross3]; ring, hg0]; simp [det3, dot3, cross3]
      have h1d : g 1 * det3 d₁ d₂ (stdIncl 3 w) = 0 := by
        rw [← show det3 d₁ (g 0 • d₁ + g 1 • d₂) (stdIncl 3 w) = g 1 * det3 d₁ d₂ (stdIncl 3 w)
            from by simp [det3, dot3, cross3]; ring, hg0]; simp [det3, dot3, cross3]
      intro i; fin_cases i <;> exact (mul_eq_zero.mp (by assumption)).resolve_right hdR
    have h2le : 2 ≤ affineDim (primalHyperplaneFace V w 1) := by
      rw [affineDim_def, ← Fintype.card_fin 2, ← finrank_span_eq_card hli]
      exact Submodule.finrank_mono (Submodule.span_le.mpr fun _ ⟨i, hi⟩ ↦ by
        subst hi; fin_cases i <;>
          [exact vsub_mem_vectorSpan ℝ hface1 hface0; exact vsub_mem_vectorSpan ℝ hface2 hface0])
    have hle_ker : vectorSpan ℝ (primalHyperplaneFace V w 1) ≤
        LinearMap.ker (stdDotEquiv 3 (stdIncl 3 w)).toLinearMap :=
      vectorSpan_le_ker_of_const fun x hx ↦ by
        have hx' := hx; rw [primalHyperplaneFace_def] at hx'
        simpa [stdDotEquiv_apply, stdIncl_apply] using eq_neg_of_add_eq_zero_left hx'.2
    have hlt3 : affineDim (primalHyperplaneFace V w 1) < 3 := by
      rw [affineDim_def]; calc
        Module.finrank ℝ (vectorSpan ℝ (primalHyperplaneFace V w 1))
          ≤ Module.finrank ℝ (LinearMap.ker (stdDotEquiv 3 (stdIncl 3 w)).toLinearMap) :=
            Submodule.finrank_mono hle_ker
        _ < Module.finrank ℝ (Fin 3 → ℝ) := Submodule.finrank_lt
            (fun htop ↦ stdDot_ne_zero_of_ne hprim.ne_zero (LinearMap.ker_eq_top.mp htop))
        _ = 3 := Module.finrank_fin_fun ℝ
    omega
  exact (isCanonicalFacetNormal_def V (w, 1)).mpr
    ⟨hprim, by simpa using hgeR, ⟨_, hface0⟩, hdim, 0, h0P, by simp⟩

private lemma step3SortPerm_cast {K K' Nv : ℕ} (h : K = K') (A : Matrix (Fin K') (Fin Nv) ℤ) :
    step3SortPerm (A.submatrix (Fin.castOrderIso h) id) = step3SortPerm A := by
  subst h; congr 1

private lemma pairingMatrix_row_bridge {Nf K Nv n : ℕ}
    (W : Fin Nf → (Fin n → ℤ) × ℤ) (W₀ : Fin K → (Fin n → ℤ) × ℤ)
    (V : Matrix (Fin n) (Fin Nv) ℤ) (hcard : Nf = K) (e : Fin K ≃ Fin Nf)
    (hW : ∀ i, W (e i) = W₀ i) :
    let e₀ : Fin Nf ≃o Fin K := Fin.castOrderIso hcard
    let p : Equiv.Perm (Fin K) := e₀.symm.toEquiv.trans e.symm
    let liftτ : Equiv.Perm (Fin K) → Equiv.Perm (Fin Nf) :=
      fun τ₀ ↦ e₀.toEquiv.trans ((p⁻¹ * τ₀).trans e₀.symm.toEquiv)
    ∀ (τ₀ : Equiv.Perm (Fin K)) (σ : Equiv.Perm (Fin Nv)),
      ((pairingMatrix W V).submatrix (liftτ τ₀) σ =
        ((pairingMatrix W₀ V).submatrix τ₀ σ).submatrix e₀ id) ∧
      (IsLexMaxPairing (pairingMatrix W V) (liftτ τ₀) σ ↔
        IsLexMaxPairing (pairingMatrix W₀ V) τ₀ σ) ∧
      step3SortPerm ((pairingMatrix W V).submatrix (liftτ τ₀) σ) =
        step3SortPerm ((pairingMatrix W₀ V).submatrix τ₀ σ) ∧
      step3SortMat ((pairingMatrix W V).submatrix (liftτ τ₀) σ) =
        (step3SortMat ((pairingMatrix W₀ V).submatrix τ₀ σ)).submatrix e₀ id := by
  intro e₀ p liftτ τ₀ σ
  have hlift : ∀ τ_arg (i : Fin Nf), liftτ τ_arg i = e (τ_arg (e₀ i)) := fun _ _ ↦ by
    simp [liftτ, p]
  have hsub : ∀ (τ_arg : Equiv.Perm (Fin K)) (σ_arg : Equiv.Perm (Fin Nv)),
      (pairingMatrix W V).submatrix (liftτ τ_arg) σ_arg =
        ((pairingMatrix W₀ V).submatrix τ_arg σ_arg).submatrix e₀ id := fun _ _ ↦ by
    ext i j; simp only [Matrix.submatrix_apply, pairingMatrix_apply, hlift, hW]; rfl
  have hlex_iff : ∀ A B : Matrix (Fin K) (Fin Nv) ℤ,
      MatLexLE (A.submatrix e₀ id) (B.submatrix e₀ id) ↔ MatLexLE A B := fun A B ↦ by
    have heq : A.submatrix e₀ id = B.submatrix e₀ id ↔ A = B :=
      ⟨fun h ↦ Matrix.ext fun i j ↦ by simpa using congrFun (congrFun h (e₀.symm i)) j,
       fun h ↦ h ▸ rfl⟩
    have hlt : MatLexLT (A.submatrix e₀ id) (B.submatrix e₀ id) ↔ MatLexLT A B := by
      rw [matLexLT_def, matLexLT_def]
      exact ⟨fun ⟨i, j, hi, hj, hlt⟩ ↦ ⟨e₀ i, j,
          fun i' hi' j' ↦ by
            simpa using hi (e₀.symm i') (e₀.lt_iff_lt.mp (by simpa using hi')) j',
          fun j' hj' ↦ by simpa using hj j' hj', hlt⟩,
        fun ⟨i, j, hi, hj, hlt⟩ ↦ ⟨e₀.symm i, j,
          fun i' hi' j' ↦ hi (e₀ i') (e₀.lt_iff_lt.mpr (by simpa using hi')) j',
          fun j' hj' ↦ hj j' hj', by simpa using hlt⟩⟩
    simp only [matLexLE_def, heq, hlt]
  have hperm : step3SortPerm ((pairingMatrix W V).submatrix (liftτ τ₀) σ) =
      step3SortPerm ((pairingMatrix W₀ V).submatrix τ₀ σ) := by
    rw [hsub τ₀ σ]; exact step3SortPerm_cast hcard ((pairingMatrix W₀ V).submatrix τ₀ σ)
  refine ⟨hsub τ₀ σ, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, hperm, ?_⟩
  · rw [isLexMaxPairing_def] at h ⊢; intro τ' σ'
    have h' := h (liftτ τ') σ'; rwa [hsub τ' σ', hsub τ₀ σ, hlex_iff] at h'
  · rw [isLexMaxPairing_def] at h ⊢; intro τ' σ'
    let τ'₀ : Equiv.Perm (Fin K) := p * (e₀.symm.toEquiv.trans (τ'.trans e₀.toEquiv))
    have hτ' : liftτ τ'₀ = τ' := Equiv.ext fun i ↦ by simp [liftτ, τ'₀, p]
    rw [← hτ', hsub τ'₀ σ', hsub τ₀ σ, hlex_iff]; exact h τ'₀ σ'
  · rw [step3SortMat_def, step3SortMat_def, hperm, hsub τ₀ σ]; ext i j; rfl

/-- Equivalence between `Fin K` and `(canonicalFacetNormals V).card` matching `W₀` with
`canonicalFacetList V`. -/
noncomputable def facetFinEquiv {n Nv K : ℕ} (V : Matrix (Fin n) (Fin Nv) ℤ)
    (W₀ : Fin K → (Fin n → ℤ) × ℤ) (hinj : Function.Injective W₀)
    (hS : canonicalFacetNormals V = Finset.univ.image W₀) :
    { e : Fin K ≃ Fin (canonicalFacetNormals V).card //
        ∀ i : Fin K, canonicalFacetList V (e i) = W₀ i } := by
  classical
  have hmem : ∀ k : Fin (canonicalFacetNormals V).card,
      ∃ i : Fin K, W₀ i = ((canonicalFacetNormals V).equivFin.symm k).1 := fun k ↦ by
    let v := ((canonicalFacetNormals V).equivFin.symm k).1
    have hk : v ∈ canonicalFacetNormals V := ((canonicalFacetNormals V).equivFin.symm k).2
    rw [hS] at hk; obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hk; exact ⟨i, hi⟩
  let e : Fin K ≃ Fin (canonicalFacetNormals V).card :=
    { toFun := fun i ↦ (canonicalFacetNormals V).equivFin
        ⟨W₀ i, hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
      invFun := fun k ↦ (hmem k).choose
      left_inv := fun i ↦ by
        dsimp only
        have hs := (hmem ((canonicalFacetNormals V).equivFin
          ⟨W₀ i, hS ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)).choose_spec
        exact hinj (hs.trans (congrArg Subtype.val
          ((canonicalFacetNormals V).equivFin.symm_apply_apply _)))
      right_inv := fun k ↦ (canonicalFacetNormals V).equivFin.symm.injective (Subtype.ext (by
        dsimp only; rw [Equiv.symm_apply_apply]; exact (hmem k).choose_spec)) }
  exact ⟨e, fun i ↦ by simp [canonicalFacetList_apply, e]⟩

/-- Explicit `3 × 4` reflexive simplex demonstrating non-uniqueness of Appendix B Step 4
(`appendices.tex:79`). -/
def ceStep4Matrix : Matrix (Fin 3) (Fin 4) ℤ :=
  Matrix.of ![![1, -1, 0, 0], ![0, 2, -1, -1], ![0, 0, 2, -2]]

/-- Definitional unfolding of `ceStep4Matrix`. -/
theorem ceStep4Matrix_def :
    ceStep4Matrix = Matrix.of ![![1, -1, 0, 0], ![0, 2, -1, -1], ![0, 0, 2, -2]] := by rfl
private def ceCol (j : Fin 4) : Fin 3 → ℤ := fun i ↦ ceStep4Matrix i j
private def ceDualVec (i : Fin 4) : Fin 3 → ℤ :=
  ![![-1, -1, -1], ![-1, -1, 1], ![-1, 1, 0], ![3, 1, 0]] i
private def ceDualFinset : Finset (Fin 3 → ℤ) := Finset.univ.image ceDualVec

private lemma isReflexiveAndFacets_ceStep4 :
    IsReflexivePolytope (isIntegralLattice_stdIncl 3) (polytopeOfMatrix ceStep4Matrix) ∧
      canonicalFacetNormals ceStep4Matrix = ceDualFinset.image (fun w ↦ (w, 1)) := by
  have h0P : (0 : Fin 3 → ℝ) ∈ interior (primalPolytopeOfMatrix ceStep4Matrix) := by
    rw [primalPolytopeOfMatrix_def]
    exact zero_mem_interior_of_pos_combo3 (columnFinset ceStep4Matrix) ceCol
      (fun j ↦ mem_columnFinset.mpr ⟨j, by ext i; rw [columnVec_apply]; rfl⟩)
      (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (by decide) (by decide)
  have h0Q : (0 : Fin 3 → ℝ) ∈ interior (latticePolytope (stdIncl 3) ceDualFinset) :=
    zero_mem_interior_of_pos_combo3 ceDualFinset ceDualVec
      (fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (fun _ ↦ 1) (fun _ ↦ Nat.one_pos) (by decide) (by decide)
  have hpol : ∀ y : Fin 3 → ℝ,
      (∀ z ∈ columnFinset ceStep4Matrix, -1 ≤ ∑ k : Fin 3, (z k : ℝ) * y k) ↔
        y ∈ latticePolytope (stdIncl 3) ceDualFinset := fun y ↦ by
    refine ⟨fun hy ↦ ?_, fun hy z hz ↦ ?_⟩
    · let a : Fin 4 → ℝ := fun j ↦ (1 + ∑ k : Fin 3, (ceStep4Matrix k j : ℝ) * y k) / 4
      have hsum : ∑ j : Fin 4, a j = 1 := by
        simp [Fin.sum_univ_four, Fin.sum_univ_three, a, ceStep4Matrix]; ring
      have hcomb : ∑ j : Fin 4, a j • stdIncl 3 (ceDualVec (Fin.rev j)) = y := by
        ext k; fin_cases k <;>
          simp [Fin.sum_univ_four, Fin.sum_univ_three, a, ceStep4Matrix, ceDualVec,
            stdIncl_apply] <;> ring
      rw [← hcomb, latticePolytope_def]
      refine (convex_convexHull ℝ _).sum_mem (fun j _ ↦ ?_) hsum
        (fun j _ ↦ subset_convexHull ℝ _ ⟨ceDualVec (Fin.rev j),
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩)
      have hj := hy (columnVec ceStep4Matrix j) (mem_columnFinset.mpr ⟨j, rfl⟩)
      simp only [columnVec_apply] at hj; dsimp only [a]; linarith
    · rw [latticePolytope_def] at hy
      refine convexHull_min ?_ (convex_dot_ge (fun k ↦ (z k : ℝ)) (-1)) hy
      rintro _ ⟨w, hw, rfl⟩; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      obtain ⟨j, rfl⟩ := mem_columnFinset.mp hz
      change (-1 : ℝ) ≤ ∑ k, (columnVec ceStep4Matrix j k : ℝ) * (stdIncl 3 (ceDualVec i) k)
      simp only [columnVec_apply, stdIncl_apply]
      exact_mod_cast (by fin_cases i <;> fin_cases j <;> decide :
        (-1 : ℤ) ≤ ∑ k : Fin 3, ceStep4Matrix k j * ceDualVec i k)
  have hT_canon : ∀ w ∈ ceDualFinset, IsCanonicalFacetNormal ceStep4Matrix (w, 1) := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine isCanonicalFacetNormal_of_witnesses3 ceStep4Matrix (ceDualVec i) (![0, 2, 1, 1] i)
      (by fin_cases i <;> decide) (fun j ↦ by fin_cases i <;> fin_cases j <;> decide)
      (interior_subset h0P) (![0, 0, 0, 1] i) (![1, 1, 2, 2] i) (![2, 3, 3, 3] i)
      (by fin_cases i <;> decide) (by fin_cases i <;> decide) (by fin_cases i <;> decide) ?_
    simp only [det3, dot3, cross3, Pi.sub_apply, columnVec_apply]; fin_cases i <;> decide
  exact ⟨(isReflexivePolytope_pair_of_dotPolar ceStep4Matrix ceDualFinset h0P h0Q hpol).1,
    canonicalFacetNormals_eq_of_dotPolar_extreme ceStep4Matrix ceDualFinset h0P hpol hT_canon⟩

/-- `ceStep4Matrix` defines a 3-dimensional reflexive polytope. -/
theorem isReflexivePolytope_ceStep4 :
    IsReflexivePolytope (isIntegralLattice_stdIncl 3) (polytopeOfMatrix ceStep4Matrix) :=
  isReflexiveAndFacets_ceStep4.1

private lemma ce_diag_unique_lexMax {PM : Matrix (Fin 4) (Fin 4) ℤ}
    (hsub : ∃ τ₀ σ₀ : Equiv.Perm (Fin 4),
      PM.submatrix τ₀ σ₀ = 4 • (1 : Matrix (Fin 4) (Fin 4) ℤ))
    {τ σ : Equiv.Perm (Fin 4)}
    (heq : PM.submatrix τ σ = 4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) : IsLexMaxPairing PM τ σ := by
  obtain ⟨τ₀, σ₀, h0⟩ := hsub; rw [isLexMaxPairing_def]; intro τ' σ'
  let p := τ₀⁻¹ * τ'; let q := σ₀⁻¹ * σ'
  let B := (4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)).submatrix p q
  have hpq : PM.submatrix τ' σ' = B := by dsimp only [B]; rw [← h0]; ext i j; simp [p, q]
  rw [heq, hpq, matLexLE_iff_not_lt, matLexLT_def]; rintro ⟨i, j, hi, hj, hlt⟩
  have hB_entry : ∀ a b : Fin 4, B a b = if p a = q b then 4 else 0 := fun a b ↦ by
    by_cases h : p a = q b <;>
      simp only [B, Matrix.submatrix_apply, Matrix.smul_apply, Matrix.one_apply, h,
        ↓reduceIte] <;> norm_num
  have hB4 : ∀ a b : Fin 4, B a b ≤ 4 := fun a b ↦ by rw [hB_entry]; split_ifs <;> norm_num
  have hij : i ≠ j := by
    rintro rfl; have h4 : ((4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i i : ℤ) = 4 := by simp
    linarith [hB4 i i]
  have hpq_of : ∀ a b : Fin 4, B a b = 4 → p a = q b := fun a b hab ↦ by
    by_contra hne; simp [hB_entry, hne] at hab
  have hpq_ij : p i = q j := hpq_of i j (by
    have hnn : (0 : ℤ) ≤ (4 • (1 : Matrix (Fin 4) (Fin 4) ℤ)) i j := by simp [hij]
    rw [hB_entry] at hlt ⊢; split_ifs at hlt ⊢ <;> [rfl; omega])
  rcases lt_or_gt_of_ne hij with hij_lt | hji_lt
  · exact hij
      (q.injective (hpq_ij.symm.trans (hpq_of i i (by simpa using (hj i hij_lt).symm)))).symm
  · exact hij (p.injective (hpq_ij.trans (hpq_of j j (by simpa using (hi j hji_lt j).symm)).symm))

/-- **Appendix B Step 4 Non-Uniqueness Counterexample**: two valid Step-2/3 maximizing
permutations on `canonicalPairingMatrix ceStep4Matrix` produce the identical sorted pairing matrix
`4 • I₄` yet yield distinct row Hermite normal forms (`appendices.tex:79`). -/
theorem step4_non_unique_counterexample :
    let PM := canonicalPairingMatrix ceStep4Matrix
    ∃ (τ₁ τ₂ : Equiv.Perm (Fin (canonicalFacetNormals ceStep4Matrix).card))
      (σ₁ σ₂ : Equiv.Perm (Fin 4)),
      IsLexMaxPairing PM τ₁ σ₁ ∧
      IsLexMaxPairing PM τ₂ σ₂ ∧
      step3SortMat (PM.submatrix τ₁ σ₁) = step3SortMat (PM.submatrix τ₂ σ₂) ∧
      (ceStep4Matrix.submatrix id
          ⇑(σ₁ * step3SortPerm (PM.submatrix τ₁ σ₁))).rowHermiteNormalForm ≠
        (ceStep4Matrix.submatrix id
          ⇑(σ₂ * step3SortPerm (PM.submatrix τ₂ σ₂))).rowHermiteNormalForm := by
  classical
  let W₀ : Fin 4 → (Fin 3 → ℤ) × ℤ := fun i ↦ (ceDualVec i, 1)
  have hW₀_inj : Function.Injective W₀ := fun a b h ↦ by
    have h1 : ceDualVec a = ceDualVec b := congrArg Prod.fst h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)
  have hS : canonicalFacetNormals ceStep4Matrix = Finset.univ.image W₀ := by
    rw [isReflexiveAndFacets_ceStep4.2, ceDualFinset, Finset.image_image]; rfl
  have hcard : (canonicalFacetNormals ceStep4Matrix).card = 4 := by
    rw [hS, Finset.card_image_of_injective _ hW₀_inj, Finset.card_fin]
  obtain ⟨e, hW⟩ := facetFinEquiv ceStep4Matrix W₀ hW₀_inj hS
  let ceTau1 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
  let ceTau2 : Equiv.Perm (Fin 4) := ⟨![3, 1, 2, 0], ![3, 1, 2, 0], by decide, by decide⟩
  let σ₁ : Equiv.Perm (Fin 4) := 1; let σ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hPM₁ : (pairingMatrix W₀ ceStep4Matrix).submatrix ceTau1 σ₁ =
      4 • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j; simp only [Matrix.submatrix_apply, pairingMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  have hPM₂ : (pairingMatrix W₀ ceStep4Matrix).submatrix ceTau2 σ₂ =
      4 • (1 : Matrix (Fin 4) (Fin 4) ℤ) := by
    ext i j; simp only [Matrix.submatrix_apply, pairingMatrix_apply]
    fin_cases i <;> fin_cases j <;> decide
  let e₀ := Fin.castOrderIso hcard; let p := e₀.symm.toEquiv.trans e.symm
  let liftτ := fun τ₀ ↦ e₀.toEquiv.trans ((p⁻¹ * τ₀).trans e₀.symm.toEquiv)
  obtain ⟨-, h1_max, h1_perm, h1_mat⟩ := pairingMatrix_row_bridge
    (canonicalFacetList ceStep4Matrix) W₀ ceStep4Matrix hcard e hW ceTau1 σ₁
  obtain ⟨-, h2_max, h2_perm, h2_mat⟩ := pairingMatrix_row_bridge
    (canonicalFacetList ceStep4Matrix) W₀ ceStep4Matrix hcard e hW ceTau2 σ₂
  refine ⟨liftτ ceTau1, liftτ ceTau2, σ₁, σ₂,
    by rw [canonicalPairingMatrix_def]
       exact h1_max.mpr (ce_diag_unique_lexMax ⟨ceTau1, σ₁, hPM₁⟩ hPM₁),
    by rw [canonicalPairingMatrix_def]
       exact h2_max.mpr (ce_diag_unique_lexMax ⟨ceTau2, σ₂, hPM₂⟩ hPM₂),
    by rw [canonicalPairingMatrix_def, h1_mat, h2_mat, hPM₁, hPM₂], ?_⟩
  · have hs_eq :
        step3SortPerm ((canonicalPairingMatrix ceStep4Matrix).submatrix (liftτ ceTau1) σ₁) =
          step3SortPerm ((canonicalPairingMatrix ceStep4Matrix).submatrix (liftτ ceTau2) σ₂) :=
      by rw [canonicalPairingMatrix_def, h1_perm, h2_perm, hPM₁, hPM₂]
    rw [← hs_eq]
    generalize step3SortPerm
      ((canonicalPairingMatrix ceStep4Matrix).submatrix (liftτ ceTau1) σ₁) = π₃
    intro heq
    obtain ⟨U, hU⟩ := Matrix.rowHermiteNormalForm_eq_iff_exists_unit_mul.mp heq
    have hU' : U.val * ceStep4Matrix.submatrix id ⇑σ₁ = ceStep4Matrix.submatrix id ⇑σ₂ := by
      ext i j
      simpa [Matrix.mul_apply, Matrix.submatrix_apply, Equiv.Perm.mul_apply] using
        congrFun (congrFun hU i) (π₃⁻¹ j)
    have hhnf_eq := Matrix.rowHermiteNormalForm_eq_of_unit_mul hU'
    let U₁ : GL (Fin 3) ℤ :=
      { val := Matrix.of ![![1, 1, 1], ![0, 1, 1], ![0, 0, 1]],
        inv := Matrix.of ![![1, -1, 0], ![0, 1, -1], ![0, 0, 1]],
        val_inv := by decide, inv_val := by decide }
    let U₂ : GL (Fin 3) ℤ :=
      { val := Matrix.of ![![1, 2, 1], ![0, 1, 1], ![0, 2, 1]],
        inv := Matrix.of ![![1, 0, -1], ![0, -1, 1], ![0, 2, -1]],
        val_inv := by decide, inv_val := by decide }
    let H₁ : Matrix (Fin 3) (Fin 4) ℤ :=
      Matrix.of ![![1, 1, 1, -3], ![0, 2, 1, -3], ![0, 0, 2, -2]]
    let H₂ : Matrix (Fin 3) (Fin 4) ℤ :=
      Matrix.of ![![1, 0, 3, -4], ![0, 1, 2, -3], ![0, 0, 4, -4]]
    rw [rowHNF_eq_of_gl_mul U₁ (by decide : U₁.val * _ = H₁) (by decide),
      rowHNF_eq_of_gl_mul U₂ (by decide : U₂.val * _ = H₂) (by decide)] at hhnf_eq
    exact (by decide : H₁ ≠ H₂) hhnf_eq

end Step4Counterexample

end Papers.arxiv_2306_06159

end

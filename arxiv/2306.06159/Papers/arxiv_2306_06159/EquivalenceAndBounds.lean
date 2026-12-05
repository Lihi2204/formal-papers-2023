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

public import Papers.arxiv_2306_06159.Reflexivity

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Matrix Equivalence, Vertex/Lattice-Point Bounds, and Spanning Fan Completeness

Formalizes unimodular matrix equivalence, polytope vertex and lattice-point lower/upper bounds
(including the `4`- and `5`-dimensional search minima), and normal-spanning fan duality from
Sections 2.1, 3.2, 4, and Appendix A of Berglund–He–Heyes–Hirst–Jejjala–Lukas,
*New Calabi--Yau Manifolds from Genetic Algorithms* (`arXiv:2306.06159v1`), under standard Lean
axioms:

* `matrixEquiv_implies_isLatticeEquivReflexive`,
  `isVertexMatrix_matrixEquiv_iff_isLatticeEquivReflexive`: `Eq. (2.1)` equivalence between
  `MatrixEquiv V₁ V₂` and `IsLatticeEquivReflexive` for vertex matrices.
* `numVertices_le_generator_cols`, `numVertices_le_numLatticePoints_sub_one`,
  `latticeRank_add_one_le_numVertices`, `latticeRank_add_one_le_numVertices_of_pos`,
  `latticeRank_add_two_le_numLatticePoints`, `numVertices_ge_five_of_four_dim`,
  `numLatticePoints_ge_six_of_four_dim`, `numVertices_ge_six_of_five_dim`,
  `numLatticePoints_ge_seven_of_five_dim`: vertex and lattice-point bounds (`main.tex:147, 274,
  303, 336, 349`).
* `reflexive_faceNormalCone_eq_spanningCone`, `reflexive_spanningFan_isComplete`: normal-spanning
  fan duality and completeness (`appendices.tex:22-28`).
-/

public section

open Set Toric.Duality Toric.SpanningFan Toric.BatyrevHodge Toric.Examples
open TauCeti.Toric hiding IsLatticeEquivReflexive dualFace faceNormalCone
  faceNormalCone_eq_spanningCone finite_preimage_lattice_of_isBounded isComplete_spanningFan
  isIntegralLattice_stdIncl isLatticeEquivReflexive_iff latticePointCount_def spanningCone
  spanningFan stdIncl stdIncl_apply

namespace Papers.arxiv_2306_06159

section EquivalenceAndBounds

private noncomputable def dualCLE {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) :
    StrongDual ℝ (Fin n → ℝ) ≃L[ℝ] StrongDual ℝ (Fin n → ℝ) :=
  let eC := e.toContinuousLinearEquiv
  { toLinearEquiv :=
      { toFun := fun x ↦ x.comp eC.toContinuousLinearMap
        invFun := fun x ↦ x.comp eC.symm.toContinuousLinearMap
        map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp
        left_inv := fun x ↦ by ext v; simp
        right_inv := fun x ↦ by ext v; simp }
    continuous_toFun := ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ).flip
      eC.toContinuousLinearMap).continuous
    continuous_invFun := ((ContinuousLinearMap.compL ℝ (Fin n → ℝ) (Fin n → ℝ) ℝ).flip
      eC.symm.toContinuousLinearMap).continuous }

private theorem dualCLE_set {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ))
    (Δ : Set (StrongDual ℝ (Fin n → ℝ))) :
    {x₁ : StrongDual ℝ (Fin n → ℝ) | ∃ x₂ ∈ Δ, ∀ v₁, x₁ v₁ = x₂ (e v₁)} = dualCLE e '' Δ := by
  ext x₁; simp only [mem_ofPred_eq, mem_image]
  exact ⟨fun ⟨x₂, hx₂, hx⟩ ↦ ⟨x₂, hx₂, by ext v₁; exact (hx v₁).symm⟩,
    fun ⟨x₂, hx₂, hx⟩ ↦ ⟨x₂, hx₂, fun v₁ ↦ by rw [← hx]; rfl⟩⟩

/-- `Eq. (2.1)`: unimodular matrix equivalence `MatrixEquiv V₁ V₂` implies integral lattice
equivalence of the induced polytopes `polytopeOfMatrix V₁` and `polytopeOfMatrix V₂`. -/
theorem matrixEquiv_implies_isLatticeEquivReflexive {n Nv : ℕ}
    {V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ} (h : MatrixEquiv V₁ V₂) :
    IsLatticeEquivReflexive (stdIncl n) (polytopeOfMatrix V₁)
      (stdIncl n) (polytopeOfMatrix V₂) := by
  rw [matrixEquiv_def] at h; obtain ⟨G, π, hG⟩ := h; let hi := isIntegralLattice_stdIncl n
  let f : (Fin n → ℤ) ≃+ (Fin n → ℤ) :=
    { toFun := fun z ↦ G.inv.transpose.mulVec z, invFun := fun z ↦ G.val.transpose.mulVec z
      left_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, G.inv_val,
          Matrix.transpose_one, Matrix.one_mulVec]
      right_inv := fun z ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, G.val_inv,
          Matrix.transpose_one, Matrix.one_mulVec]
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _ }
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun v ↦ (G.inv.transpose.map (Int.castRingHom ℝ)).mulVec v
      invFun := fun v ↦ (G.val.transpose.map (Int.castRingHom ℝ)).mulVec v
      left_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.transpose_mul,
          G.inv_val, Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.one_mulVec]
      right_inv := fun v ↦ by
        dsimp only; rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, ← Matrix.transpose_mul,
          G.val_inv, Matrix.transpose_one, Matrix.map_one _ (map_zero _) (map_one _),
          Matrix.one_mulVec]
      map_add' := fun _ _ ↦ Matrix.mulVec_add _ _ _
      map_smul' := fun r v ↦ by simp only [RingHom.id_apply, Matrix.mulVec_smul] }
  have hfe : ∀ z, e (stdIncl n z) = stdIncl n (f z) := fun z ↦ by
    ext i; simp [e, f, stdIncl_apply, Matrix.mulVec, dotProduct]
  rw [isLatticeEquivReflexive_iff]; refine ⟨f, e, hfe, ?_⟩
  rw [dualCLE_set, polytopeOfMatrix_eq_convexHull, polytopeOfMatrix_eq_convexHull]
  have himg_conv : ∀ s, dualCLE e '' convexHull ℝ s = convexHull ℝ (dualCLE e '' s) :=
    fun s ↦ (dualCLE e).toLinearEquiv.image_convexHull s
  rw [himg_conv, Set.image_image]
  have hcol : ∀ a : Fin Nv, dualCLE e (dualCharacter hi (stdDotChar (columnVec V₂ (π a)))) =
      dualCharacter hi (stdDotChar (columnVec V₁ a)) := fun a ↦ by
    ext v; refine LinearMap.congr_fun (hi.isBaseChange.algHom_ext _ _ fun z ↦ ?_) v
    change (dualCharacter hi (stdDotChar (columnVec V₂ (π a)))) (e (stdIncl n z)) =
      (dualCharacter hi (stdDotChar (columnVec V₁ a))) (stdIncl n z)
    rw [hfe z, dualCharacter_apply_lattice, dualCharacter_apply_lattice]; congr 1
    simp only [stdDotChar_apply, f, columnVec_apply]
    have hV2 : ∀ i, V₂ i (π a) = ∑ k, G.val i k * V₁ k a := fun i ↦ by
      simpa [Matrix.mul_apply, Matrix.submatrix_apply] using (congrFun (congrFun hG i) a).symm
    calc ∑ i, V₂ i (π a) * ∑ j, G.inv j i * z j
        = ∑ i, (∑ k, G.val i k * V₁ k a) * ∑ j, G.inv j i * z j :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hV2 i]
      _ = ∑ j, ∑ k, (∑ i, G.inv j i * G.val i k) * (V₁ k a * z j) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j, ∑ k, (1 : Matrix (Fin n) (Fin n) ℤ) j k * (V₁ k a * z j) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          have hinv : (G.inv * G.val) j k = (1 : Matrix (Fin n) (Fin n) ℤ) j k := by
            rw [G.inv_val]
          simpa [Matrix.mul_apply] using congrArg (· * (V₁ k a * z j)) hinv
      _ = ∑ j, V₁ j a * z j := Finset.sum_congr rfl fun j _ ↦ by
          rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm])
            (fun hj ↦ absurd (Finset.mem_univ j) hj)]; simp
  congr 1; ext x; simp only [mem_image, Finset.mem_coe, mem_columnFinset]
  exact ⟨by rintro ⟨_, ⟨a, rfl⟩, rfl⟩; exact ⟨_, ⟨π a, rfl⟩, hcol a⟩,
    by rintro ⟨_, ⟨b, rfl⟩, rfl⟩; exact ⟨_, ⟨π⁻¹ b, rfl⟩, by simpa using (hcol (π⁻¹ b)).symm⟩⟩

/-- For vertex matrices `V₁, V₂`, unimodular matrix equivalence `MatrixEquiv V₁ V₂` (`Eq. (2.1)`)
holds iff `IsLatticeEquivReflexive` holds on `polytopeOfMatrix V₁` and `polytopeOfMatrix V₂`. -/
theorem isVertexMatrix_matrixEquiv_iff_isLatticeEquivReflexive {n Nv : ℕ}
    {V₁ V₂ : Matrix (Fin n) (Fin Nv) ℤ} (hV₁ : IsVertexMatrix V₁) (hV₂ : IsVertexMatrix V₂) :
    MatrixEquiv V₁ V₂ ↔
      IsLatticeEquivReflexive (stdIncl n) (polytopeOfMatrix V₁)
        (stdIncl n) (polytopeOfMatrix V₂) := by
  refine ⟨matrixEquiv_implies_isLatticeEquivReflexive, fun heq ↦ ?_⟩
  rw [isLatticeEquivReflexive_iff] at heq; obtain ⟨f, e, hfe, hΔ⟩ := heq
  let hi := isIntegralLattice_stdIncl n
  have himg : polytopeOfMatrix V₁ = dualCLE e '' polytopeOfMatrix V₂ := hΔ.trans (dualCLE_set e _)
  have hext_eq : (polytopeOfMatrix V₁).extremePoints ℝ =
      dualCLE e '' (polytopeOfMatrix V₂).extremePoints ℝ := by
    rw [himg, ← image_extremePoints (dualCLE e)]
  have hext_range : ∀ V : Matrix (Fin n) (Fin Nv) ℤ, IsVertexMatrix V →
      (polytopeOfMatrix V).extremePoints ℝ =
        Set.range (fun a ↦ dualCharacter hi (stdDotChar (columnVec V a))) := fun V hV ↦ by
    rw [isVertexMatrix_def] at hV
    refine Subset.antisymm (fun x hx ↦ ?_) (by rintro _ ⟨a, rfl⟩; exact hV.2 a)
    rw [polytopeOfMatrix_eq_convexHull] at hx
    have hmem := extremePoints_convexHull_subset hx
    simp only [mem_image, Finset.mem_coe, mem_columnFinset, exists_exists_eq_and] at hmem
    exact hmem
  have hex_b : ∀ a : Fin Nv, ∃ b : Fin Nv,
      dualCLE e (dualCharacter hi (stdDotChar (columnVec V₂ b))) =
        dualCharacter hi (stdDotChar (columnVec V₁ a)) := fun a ↦ by
    have ha : dualCharacter hi (stdDotChar (columnVec V₁ a)) ∈
        (polytopeOfMatrix V₁).extremePoints ℝ :=
      hext_range V₁ hV₁ ▸ ⟨a, rfl⟩
    rw [hext_eq, hext_range V₂ hV₂] at ha; obtain ⟨_, ⟨b, rfl⟩, hb⟩ := ha; exact ⟨b, hb⟩
  let πFun := fun a ↦ (hex_b a).choose
  have hπ_inj : Function.Injective πFun := fun a₁ a₂ heq ↦ by
    have h1 := (hex_b a₁).choose_spec; have h2 := (hex_b a₂).choose_spec
    change dualCLE e (dualCharacter hi (stdDotChar (columnVec V₂ (πFun a₁)))) = _ at h1
    change dualCLE e (dualCharacter hi (stdDotChar (columnVec V₂ (πFun a₂)))) = _ at h2
    rw [heq, h2] at h1
    have hchar := dualCharacter_injective hi h1
    rw [← stdDotCharEquiv_apply n, ← stdDotCharEquiv_apply n] at hchar
    exact (isVertexMatrix_def V₁ |>.mp hV₁).1 ((stdDotCharEquiv n).injective hchar.symm)
  let π := Equiv.ofBijective πFun (Finite.injective_iff_bijective.mp hπ_inj)
  let fLin : (Fin n → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) :=
    { toFun := f, invFun := f.symm, left_inv := f.left_inv, right_inv := f.right_inv,
      map_add' := f.map_add, map_smul' := fun r x ↦ map_zsmul f r x }
  let B := Pi.basisFun ℤ (Fin n)
  let Mf := LinearMap.toMatrix B B fLin.toLinearMap
  let MfInv := LinearMap.toMatrix B B fLin.symm.toLinearMap
  have hmul₁ : Mf * MfInv = 1 := by
    rw [← LinearMap.toMatrix_mul, show fLin.toLinearMap * fLin.symm.toLinearMap = 1 from
      LinearMap.ext fun x ↦ fLin.apply_symm_apply x, LinearMap.toMatrix_one]
  have hmul₂ : MfInv * Mf = 1 := by
    rw [← LinearMap.toMatrix_mul, show fLin.symm.toLinearMap * fLin.toLinearMap = 1 from
      LinearMap.ext fun x ↦ fLin.symm_apply_apply x, LinearMap.toMatrix_one]
  let G : GL (Fin n) ℤ :=
    ⟨MfInv.transpose, Mf.transpose, by rw [← Matrix.transpose_mul, hmul₁, Matrix.transpose_one],
      by rw [← Matrix.transpose_mul, hmul₂, Matrix.transpose_one]⟩
  rw [matrixEquiv_def]; refine ⟨G, π, ?_⟩
  have hV₁_eq : V₁ = Mf.transpose * V₂.submatrix id π := by
    ext k a
    have hpt := congrArg (· (stdIncl n (B k))) (hex_b a).choose_spec
    change (dualCharacter hi (stdDotChar (columnVec V₂ (π a)))) (e (stdIncl n (B k))) =
      (dualCharacter hi (stdDotChar (columnVec V₁ a))) (stdIncl n (B k)) at hpt
    rw [hfe (B k), dualCharacter_apply_lattice, dualCharacter_apply_lattice] at hpt
    have hrhs : stdDotChar (columnVec V₁ a) (B k) = V₁ k a := by
      simp [stdDotChar_apply, B, Pi.basisFun_apply, Pi.single_apply]
    have hlhs : stdDotChar (columnVec V₂ (π a)) (f (B k)) =
        (Mf.transpose * V₂.submatrix id π) k a := by
      simp only [stdDotChar_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.submatrix_apply, id_eq, columnVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hMf : Mf i k = (f (B k)) i := LinearMap.toMatrix_apply B B fLin.toLinearMap i k
      rw [hMf, mul_comm]
    rw [hlhs, hrhs] at hpt; exact_mod_cast hpt.symm
  rw [hV₁_eq]; change MfInv.transpose * (Mf.transpose * V₂.submatrix id π) = _
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hmul₁, Matrix.transpose_one, Matrix.one_mul]

/-- The number of vertices of `polytopeOfMatrix X` is at most the number of generator columns `m`
(`main.tex:147`). -/
theorem numVertices_le_generator_cols {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ) :
    numVertices (polytopeOfMatrix X) ≤ m := by
  rw [numVertices_def, polytopeOfMatrix_eq_convexHull]
  let φ : Fin m → StrongDual ℝ (Fin n → ℝ) :=
    fun a ↦ dualCharacter (isIntegralLattice_stdIncl n) (stdDotChar (columnVec X a))
  have hsub : (convexHull ℝ ((fun v ↦ dualCharacter (isIntegralLattice_stdIncl n)
      (stdDotChar v)) '' (columnFinset X : Set (Fin n → ℤ)))).extremePoints ℝ ⊆
      φ '' Set.univ := fun x hx ↦ by
    have hmem := extremePoints_convexHull_subset hx
    simp only [mem_image, Finset.mem_coe, mem_columnFinset] at hmem
    obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hmem; exact ⟨a, mem_univ _, rfl⟩
  calc Set.ncard _ ≤ Set.ncard (φ '' Set.univ) :=
        Set.ncard_le_ncard hsub (Set.finite_univ.image φ)
    _ ≤ Set.ncard (Set.univ : Set (Fin m)) := Set.ncard_image_le Set.finite_univ
    _ = m := by simp

/-- For `1 ≤ n`, a lattice polytope `Δ` with `0 ∈ interior Δ` satisfies
`numVertices Δ ≤ numLatticePoints Δ - 1` (`main.tex:303`). -/
theorem numVertices_le_numLatticePoints_sub_one {n : ℕ} (hn : 1 ≤ n)
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ)
    (h0 : (0 : StrongDual ℝ (Fin n → ℝ)) ∈ interior Δ) :
    numVertices Δ ≤ numLatticePoints Δ - 1 := by
  have _ : NeZero n := ⟨by omega⟩; let hi := isIntegralLattice_stdIncl n
  have hbd := hlat.isBounded; obtain ⟨T, hT⟩ := hlat
  have hfin_lat : {m : (Fin n → ℤ) →+ ℤ | dualCharacter hi m ∈ Δ}.Finite :=
    finite_preimage_lattice_of_isBounded (isIntegralLattice_dualCharacter hi) hbd
  have h0_not := zero_notMem_extremePoints_of_mem_interior h0
  have hsub : Δ.extremePoints ℝ ⊆
      dualCharacter hi '' ({m : (Fin n → ℤ) →+ ℤ | dualCharacter hi m ∈ Δ} \ {0}) :=
    fun x hx ↦ by
      obtain ⟨m, hmT, rfl⟩ :=
        extremePoints_convexHull_subset (by simpa [hT, latticePolytope_def] using hx)
      refine ⟨m, ⟨hT ▸ mem_latticePolytope_of_mem hmT, fun hm0 ↦ h0_not ?_⟩, rfl⟩
      rwa [hm0, map_zero] at hx
  have h0_mem : (0 : (Fin n → ℤ) →+ ℤ) ∈ {m | dualCharacter hi m ∈ Δ} := by
    simpa using interior_subset h0
  rw [numVertices_def, numLatticePoints_def, latticePointCount_def]
  calc Set.ncard (Δ.extremePoints ℝ)
      ≤ Set.ncard (dualCharacter hi '' ({m | dualCharacter hi m ∈ Δ} \ {0})) :=
        Set.ncard_le_ncard hsub ((hfin_lat.subset Set.sdiff_subset).image _)
    _ = Set.ncard ({m | dualCharacter hi m ∈ Δ} \ {0}) :=
        Set.ncard_image_of_injective _ (dualCharacter_injective hi)
    _ = Set.ncard {m | dualCharacter hi m ∈ Δ} - 1 := Set.ncard_sdiff_singleton_of_mem h0_mem

/-- A nonempty `n`-dimensional lattice polytope has at least `n + 1` vertices. -/
theorem latticeRank_add_one_le_numVertices {n : ℕ}
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ)
    (hne : Δ.Nonempty) (hdim : affineDim Δ = n) :
    n + 1 ≤ numVertices Δ := by
  have hfin := hlat.finite_extremePoints; have heq_conv := hlat.eq_convexHull_extremePoints
  have hext_ne : (Δ.extremePoints ℝ).Nonempty := by
    by_contra h; rw [not_nonempty_iff_eq_empty] at h
    rw [h, convexHull_empty] at heq_conv; exact Set.not_nonempty_iff_eq_empty.mpr heq_conv hne
  obtain ⟨x₀, hx₀⟩ := hext_ne
  let s : Set (StrongDual ℝ (Fin n → ℝ)) := (fun x ↦ x - x₀) '' (Δ.extremePoints ℝ \ {x₀})
  have hspan_le : vectorSpan ℝ Δ ≤ Submodule.span ℝ s := by
    rw [← direction_affineSpan, heq_conv, affineSpan_convexHull, direction_affineSpan,
      vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    dsimp only; rw [vsub_eq_sub, show x₁ - x₂ = (x₁ - x₀) - (x₂ - x₀) by abel]
    have hmem : ∀ x ∈ Δ.extremePoints ℝ, x - x₀ ∈ Submodule.span ℝ s := fun x hx ↦ by
      by_cases hxx₀ : x = x₀
      · subst hxx₀; simp
      · exact Submodule.subset_span ⟨x, ⟨hx, hxx₀⟩, rfl⟩
    exact Submodule.sub_mem _ (hmem x₁ hx₁) (hmem x₂ hx₂)
  have hs_fin : s.Finite := (hfin.subset Set.sdiff_subset).image _
  have hfin_le : n ≤ (Δ.extremePoints ℝ \ {x₀}).ncard := by
    calc n = Module.finrank ℝ (vectorSpan ℝ Δ) := by rw [← affineDim_def, hdim]
      _ ≤ Module.finrank ℝ (Submodule.span ℝ s) := Submodule.finrank_mono hspan_le
      _ ≤ s.ncard := finrank_span_le_ncard s hs_fin
      _ ≤ (Δ.extremePoints ℝ \ {x₀}).ncard := Set.ncard_image_le (hfin.subset Set.sdiff_subset)
  rw [Set.ncard_sdiff_singleton_of_mem hx₀] at hfin_le
  have hpos := (Set.ncard_pos hfin).mpr ⟨x₀, hx₀⟩; rw [numVertices_def]; omega

/-- For `1 ≤ n`, any `n`-dimensional lattice polytope has at least `n + 1` vertices. -/
theorem latticeRank_add_one_le_numVertices_of_pos {n : ℕ} (hn : 1 ≤ n)
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ)
    (hdim : affineDim Δ = n) :
    n + 1 ≤ numVertices Δ :=
  latticeRank_add_one_le_numVertices hlat (by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    rw [h, affineDim_empty] at hdim
    omega) hdim

/-- For `1 ≤ n`, a lattice polytope `Δ` with `0 ∈ interior Δ` has at least `n + 2` lattice
points (`main.tex:274, 336`). -/
theorem latticeRank_add_two_le_numLatticePoints {n : ℕ} (hn : 1 ≤ n)
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl n)) Δ)
    (h0 : (0 : StrongDual ℝ (Fin n → ℝ)) ∈ interior Δ) :
    n + 2 ≤ numLatticePoints Δ := by
  have hv := latticeRank_add_one_le_numVertices hlat ⟨0, interior_subset h0⟩
    (affineDim_eq_of_zero_int h0)
  have hp := numVertices_le_numLatticePoints_sub_one hn hlat h0
  omega

/-- In dimension `4`, every `4`-dimensional lattice polytope has at least `5` vertices
(`main.tex:274`). -/
theorem numVertices_ge_five_of_four_dim {Δ : Set (StrongDual ℝ (Fin 4 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 4)) Δ)
    (hdim : affineDim Δ = 4) : 5 ≤ numVertices Δ :=
  latticeRank_add_one_le_numVertices_of_pos (by decide) hlat hdim

/-- In dimension `4`, every lattice polytope with `0 ∈ interior Δ` has at least `6` lattice points
(`main.tex:274`). -/
theorem numLatticePoints_ge_six_of_four_dim {Δ : Set (StrongDual ℝ (Fin 4 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 4)) Δ)
    (h0 : (0 : StrongDual ℝ (Fin 4 → ℝ)) ∈ interior Δ) : 6 ≤ numLatticePoints Δ :=
  latticeRank_add_two_le_numLatticePoints (by decide) hlat h0

/-- In dimension `5`, every `5`-dimensional lattice polytope has at least `6` vertices
(`main.tex:336`). -/
theorem numVertices_ge_six_of_five_dim {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 5)) Δ)
    (hdim : affineDim Δ = 5) : 6 ≤ numVertices Δ :=
  latticeRank_add_one_le_numVertices_of_pos (by decide) hlat hdim

/-- In dimension `5`, every lattice polytope with `0 ∈ interior Δ` has at least `7` lattice points
(`main.tex:349`). -/
theorem numLatticePoints_ge_seven_of_five_dim {Δ : Set (StrongDual ℝ (Fin 5 → ℝ))}
    (hlat : IsLatticePolytope (dualCharacter (isIntegralLattice_stdIncl 5)) Δ)
    (h0 : (0 : StrongDual ℝ (Fin 5 → ℝ)) ∈ interior Δ) : 7 ≤ numLatticePoints Δ :=
  latticeRank_add_two_le_numLatticePoints (by decide) hlat h0

/-- Normal-spanning cone duality (`appendices.tex:22-28`) for reflexive polytopes in `ℝ^n`. -/
theorem reflexive_faceNormalCone_eq_spanningCone {n : ℕ}
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ)
    {F : Set (StrongDual ℝ (Fin n → ℝ))} (hF : IsExposed ℝ Δ F) (hne : F.Nonempty) :
    faceNormalCone Δ F = spanningCone (dualFace (dualPolar Δ) F) :=
  faceNormalCone_eq_spanningCone hΔ hF hne

/-- Completeness of the spanning/normal fan (`appendices.tex:22-28`) for a reflexive polytope in
`ℝ^n`. -/
theorem reflexive_spanningFan_isComplete {n : ℕ}
    {Δ : Set (StrongDual ℝ (Fin n → ℝ))}
    (hΔ : IsReflexivePolytope (isIntegralLattice_stdIncl n) Δ) :
    (spanningFan hΔ.polar).IsComplete :=
  isComplete_spanningFan hΔ.polar

end EquivalenceAndBounds

end Papers.arxiv_2306_06159

end

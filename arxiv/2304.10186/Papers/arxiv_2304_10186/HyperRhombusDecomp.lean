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

public import Papers.arxiv_2304_10186.SimplexDecomp
public import PaperLib.Analysis.PolyhedralBanach.FacePoly

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Measure
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Decomposition of the $A_n$ Voronoi Cell into Congruent Hyper-Rhombi

This module formalizes Section 6.1 (`p.tex:841-1121`) of `arXiv:2304.10186v1`:

1. **Parallelepiped structure, affine dimension, faces, and congruence of `rhombCell`**:
   identification of `rhombCell n J` with `parallelepiped`, its affine dimension
   `n + 1 - J.card`, characterization of codimension-1 faces of translates of `rhombCell n J`,
   permutation equivariance, and congruence of cells with equal index-set cardinality.
2. **Hyper-rhombus theorem (`lem:rhombi`, `cor:Xi.rhomb`)**: unified inductive proof that every
   `rhombCell n J` (`J.Nonempty`, `J.card ≤ n`) is an `(n + 1 - J.card)`-dimensional
   hyper-rhombus, specializing to `rhombCell n {j}` (`1 ≤ n`) and `2 ≤ J.card ≤ n`.
3. **Hyper-rhombic decompositions of $V(0)$ (`lem:V.decomp.rhombi`, `eq:V.decomp.rhomb.2`)**:
   decomposition of `rhombCell n {Fin.last n}` into the `n!` simplices under `groupG1 n`,
   circular-shift generation of `rhombCell n {j}`, decomposition of `voronoiCellAn n 0` into
   the `n + 1` congruent hyper-rhombi `rhombCell n {j}` with pairwise disjoint subspace interiors,
   and the dual decomposition `voronoiCellAn n 0 = ⋃ j, xiVec n j +ᵥ rhombCell n {j}`.
4. **Volume corollary (`p.tex:1108-1121`)**: Gram determinant of `{ξ_0, …, ξ_{n-1}}`, volume
   of `rhombCell n {j}` inside `EuclideanSpace.zeroSumHyperplane (n + 1)`, and
   `volume (subspacePreimage n (voronoiCellAn n 0)) = ENNReal.ofReal √(n + 1)`.

## Main declarations

- `rhombCell_eq_parallelepiped`, `rhombCell_eq_parallelepiped_singleton`,
  `isParallelepiped_rhombCell`, `affineDim_rhombCell`, `areCongruent_rhombCell_of_card_eq`.
- `isHyperRhombus_rhombCell`, `isHyperRhombus_rhombCell_singleton`,
  `isHyperRhombus_rhombCell_of_two_le`: `lem:rhombi` and `cor:Xi.rhomb` (`p.tex:884-939`).
- `rhombCell_last_eq_iUnion_groupG1`, `circularShiftMatrix_image_rhombCell_last`,
  `voronoiCellAn_zero_eq_iUnion_rhombCell`, `voronoiCellAn_zero_eq_iUnion_circularShiftGroup`,
  `disjoint_interior_subspace_rhombCell`, `aeDisjoint_subspace_rhombCell`,
  `injective_rhombCell_singleton`: `lem:V.decomp.rhombi` (`p.tex:989-1045`).
- `voronoiCellAn_zero_eq_iUnion_xiVec_vadd_rhombCell`,
  `disjoint_interior_subspace_vadd_rhombCell`, `aeDisjoint_subspace_vadd_rhombCell`:
  dual decomposition (`eq:V.decomp.rhomb.2`, `p.tex:1098-1105`).
- `finrank_zeroSumHyperplane`, `det_gram_xiVec`, `volume_subspacePreimage_rhombCell_last`,
  `volume_subspacePreimage_rhombCell_singleton`, `volume_subspacePreimage_voronoiCellAn_zero`:
  volume corollary (`p.tex:1108-1121`).

## Formalization Notes

None for Section 6.1 (`p.tex:841-1121`).
-/

public section

open Finset Function MeasureTheory Set
open scoped BigOperators Matrix Pointwise RealInnerProductSpace

namespace Papers.arxiv_2304_10186

/-! ### 1. Parallelepiped structure, affine dimension, faces, and congruence of `rhombCell` -/

section ParallelepipedAndCongruence

/-- `rhombCell n J` equals the parallelepiped spanned by `{xiVec n i | i ∉ J}`. -/
theorem rhombCell_eq_parallelepiped (n : ℕ) (J : Finset (Fin (n + 1))) :
    rhombCell n J = parallelepiped (fun i : {i : Fin (n + 1) // i ∉ J} ↦ xiVec n i.1) := by
  classical
  ext x
  rw [mem_rhombCell_iff, mem_parallelepiped_iff]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨fun i ↦ t i.1, ⟨fun i ↦ (ht i.1 i.2).1, fun i ↦ (ht i.1 i.2).2⟩, ?_⟩
    refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_sdiff.mp hi).2⟩ :
        {k : Fin (n + 1) // k ∉ J})) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro a _ b _ h; exact congrArg Subtype.val h
    · intro ⟨i, hi⟩ _
      exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
    · intro i _; rfl
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    refine ⟨fun i ↦ if hi : i ∉ J then t ⟨i, hi⟩ else 0, fun i hi ↦ ?_, ?_⟩
    · simp only [hi]
      exact ⟨ht0 ⟨i, hi⟩, ht1 ⟨i, hi⟩⟩
    · refine Finset.sum_bij (fun i hi ↦ (⟨i, (Finset.mem_sdiff.mp hi).2⟩ :
        {k : Fin (n + 1) // k ∉ J})) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_univ _
      · intro a _ b _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _
        exact ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
      · intro i hi
        have hnot : i ∉ J := (Finset.mem_sdiff.mp hi).2
        simp [hnot]

/-- `rhombCell n {Fin.last n}` equals the parallelepiped spanned by `xiVec n i.castSucc`
(`i : Fin n`). -/
theorem rhombCell_eq_parallelepiped_singleton (n : ℕ) :
    rhombCell n {Fin.last n} = parallelepiped (fun i : Fin n ↦ xiVec n i.castSucc) := by
  rw [rhombCell_eq_parallelepiped]
  let e : Fin n ≃ {i : Fin (n + 1) // i ∉ ({Fin.last n} : Finset (Fin (n + 1)))} :=
    { toFun := fun k ↦ ⟨k.castSucc, Finset.notMem_singleton.mpr (Fin.castSucc_lt_last k).ne⟩
      invFun := fun r ↦
        ⟨r.1.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.1.isLt)
          (fun heq ↦ r.2 (Finset.mem_singleton.mpr (Fin.ext (by simp [heq]))))⟩
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Subtype.ext (Fin.ext rfl) }
  exact (parallelepiped_comp_equiv (fun i : {i : Fin (n + 1) // i ∉ ({Fin.last n} :
    Finset (Fin (n + 1)))} ↦ xiVec n i.1) e).symm

/-- For nonempty `J`, `rhombCell n J` is an `(n + 1 - J.card)`-dimensional parallelepiped
(`p.tex:865-881`). -/
theorem isParallelepiped_rhombCell (n : ℕ) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    IsParallelepiped (n + 1 - J.card) (rhombCell n J) := by
  classical
  have hcard : Fintype.card {i : Fin (n + 1) // i ∉ J} = n + 1 - J.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  let e : Fin (n + 1 - J.card) ≃ {i : Fin (n + 1) // i ∉ J} :=
    (Fintype.equivFinOfCardEq hcard).symm
  rw [isParallelepiped_iff]
  refine ⟨0, fun k ↦ xiVec n (e k).1, (linearIndependent_xiVec_subtype n hJ).comp e e.injective,
    ?_⟩
  rw [zero_vadd, rhombCell_eq_parallelepiped]
  exact (parallelepiped_comp_equiv (fun i : {i : Fin (n + 1) // i ∉ J} ↦ xiVec n i.1) e).symm

/-- `rhombCell n J` is a convex polytope. -/
theorem isPolytope_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    Convex.IsPolytope (rhombCell n J) := by
  rw [rhombCell_def]
  exact Convex.isPolytope_zonotope (Finset.univ \ J) (xiVec n)

/-- `rhombCell n J` is convex. -/
theorem convex_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    Convex ℝ (rhombCell n J) := by
  rw [rhombCell_def]
  exact Convex.convex_zonotope (Finset.univ \ J) (xiVec n)

/-- `rhombCell n J` is compact. -/
theorem isCompact_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    IsCompact (rhombCell n J) :=
  (isPolytope_rhombCell n J).isCompact

/-- `rhombCell n J` is closed. -/
theorem isClosed_rhombCell (n : ℕ) (J : Finset (Fin (n + 1))) :
    IsClosed (rhombCell n J) :=
  (isCompact_rhombCell n J).isClosed

/-- Every `rhombCell n J` lies in `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem rhombCell_subset_zeroSumHyperplane (n : ℕ) (J : Finset (Fin (n + 1))) :
    rhombCell n J ⊆ (EuclideanSpace.zeroSumHyperplane (n + 1) :
      Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
  intro x hx
  obtain ⟨t, _, rfl⟩ := mem_rhombCell_iff.mp hx
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (t i) (xiVec_mem_zeroSumHyperplane n i)

private lemma vectorSpan_zonotope_xiVec (n : ℕ) (S : Finset (Fin (n + 1))) :
    vectorSpan ℝ (Convex.zonotope S (xiVec n)) =
      Submodule.span ℝ (xiVec n '' (S : Set (Fin (n + 1)))) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨c, _, rfl⟩ := Convex.mem_zonotope_iff.mp hx
    obtain ⟨d, _, rfl⟩ := Convex.mem_zonotope_iff.mp hy
    change (∑ i ∈ S, c i • xiVec n i) - (∑ i ∈ S, d i • xiVec n i) ∈ _
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun i hi ↦ ?_
    rw [← sub_smul]
    exact Submodule.smul_mem _ (c i - d i) (Submodule.subset_span ⟨i, hi, rfl⟩)
  · rintro _ ⟨i, hi, rfl⟩
    have hmem := vsub_mem_vectorSpan ℝ (Convex.apply_mem_zonotope (v := xiVec n) hi)
      (Convex.zero_mem_zonotope S (xiVec n))
    simpa [vsub_eq_sub] using hmem

private lemma affineDim_zonotope_xiVec (n : ℕ) {S : Finset (Fin (n + 1))} (hS : S ≠ Finset.univ) :
    Convex.affineDim (Convex.zonotope S (xiVec n)) = S.card := by
  classical
  have hSc : Sᶜ.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hS
    ext k
    simp only [Finset.mem_univ, iff_true]
    by_contra hk
    have hmem : k ∈ Sᶜ := Finset.mem_compl.mpr hk
    rw [h] at hmem
    exact Finset.notMem_empty k hmem
  have hli0 := linearIndependent_xiVec_subtype n hSc
  let e : {i : Fin (n + 1) // i ∈ S} ≃ {i : Fin (n + 1) // i ∉ Sᶜ} :=
    { toFun := fun x ↦ ⟨x.1, by simp [x.2]⟩
      invFun := fun x ↦ ⟨x.1, by simpa using x.2⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hli : LinearIndependent ℝ (fun i : {i : Fin (n + 1) // i ∈ S} ↦ xiVec n i.1) :=
    hli0.comp e e.injective
  have hrange : Set.range (fun i : {i : Fin (n + 1) // i ∈ S} ↦ xiVec n i.1) =
      xiVec n '' (S : Set (Fin (n + 1))) := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Finset.mem_coe, Subtype.exists, exists_prop]
  rw [Convex.affineDim_def, vectorSpan_zonotope_xiVec, ← hrange,
    finrank_span_eq_card hli, Fintype.card_coe]

/-- For nonempty `J`, the affine dimension of `rhombCell n J` is `n + 1 - J.card`. -/
theorem affineDim_rhombCell (n : ℕ) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty) :
    Convex.affineDim (rhombCell n J) = n + 1 - J.card := by
  rw [rhombCell_def]
  have hne : Finset.univ \ J ≠ Finset.univ := by
    intro h
    obtain ⟨j, hj⟩ := hJ
    have hmem : j ∈ Finset.univ \ J := h.symm ▸ Finset.mem_univ j
    exact (Finset.mem_sdiff.mp hmem).2 hj
  rw [affineDim_zonotope_xiVec n hne, Finset.card_sdiff, Finset.card_univ, Fintype.card_fin,
    Finset.inter_univ]

/-- Every codimension-`1` face of a translate `x₀ +ᵥ rhombCell n J` (`J.Nonempty`) is a translate
of `rhombCell n (insert i₀ J)` for some `i₀ ∉ J`. -/
theorem exists_translate_rhombCell_of_isKFace_vadd {n m : ℕ} {J : Finset (Fin (n + 1))}
    (hJ : J.Nonempty) (hm : m + 1 = n + 1 - J.card)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {F : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hF : Convex.IsKFace (x₀ +ᵥ rhombCell n J) m F) :
    ∃ (y₀ : EuclideanSpace ℝ (Fin (n + 1))) (i₀ : Fin (n + 1)),
      i₀ ∉ J ∧ F = y₀ +ᵥ rhombCell n (insert i₀ J) := by
  classical
  let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (n + 1))) x₀
  have he_img (S : Set (EuclideanSpace ℝ (Fin (n + 1)))) : e '' S = x₀ +ᵥ S := by
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, e, AffineEquiv.constVAdd_apply]
  let F' : Set (EuclideanSpace ℝ (Fin (n + 1))) := e.symm '' F
  have hF_eq : e '' F' = F := by
    ext y
    exact ⟨by rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz,
      fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
  have hF'_kface : Convex.IsKFace (rhombCell n J) m F' := by
    rw [← Convex.isKFace_image_affineEquiv_iff e, he_img, hF_eq]
    exact hF
  obtain ⟨hface, hF'ne, hF'dim⟩ := Convex.isKFace_iff.mp hF'_kface
  rw [Convex.isFace_iff, rhombCell_def] at hface
  obtain ⟨φ, hF'trans⟩ := Convex.exists_eq_translate_zonotope_of_isExposed hface hF'ne
  let T : Finset (Fin (n + 1)) := Convex.zonotopeZeroIndices (Finset.univ \ J) (xiVec n) φ
  let a : EuclideanSpace ℝ (Fin (n + 1)) :=
    ∑ i ∈ Convex.zonotopePosIndices (Finset.univ \ J) (xiVec n) φ, xiVec n i
  have hT_sub : T ⊆ Finset.univ \ J :=
    Convex.zonotopeZeroIndices_subset (Finset.univ \ J) (xiVec n) φ
  have hF'_vadd : F' = AffineEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin (n + 1))) a ''
      Convex.zonotope T (xiVec n) := by
    rw [hF'trans]
    ext y
    simp only [Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add, add_comm, a, T]
  have hT_ne : T ≠ Finset.univ := by
    intro h
    obtain ⟨j, hj⟩ := hJ
    have hmem : j ∈ Finset.univ \ J := hT_sub (h ▸ Finset.mem_univ j)
    exact (Finset.mem_sdiff.mp hmem).2 hj
  have hT_card : T.card = m := by
    rw [← affineDim_zonotope_xiVec n hT_ne,
      ← Convex.affineDim_image_affineEquiv (AffineEquiv.constVAdd ℝ _ a), ← hF'_vadd, hF'dim]
  have hdiff_card : ((Finset.univ \ J) \ T).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hT_sub, hT_card, Finset.card_sdiff,
      Finset.card_univ, Fintype.card_fin, Finset.inter_univ]
    omega
  obtain ⟨i₀, hi₀_eq⟩ := Finset.card_eq_one.mp hdiff_card
  have hi₀_mem : i₀ ∈ (Finset.univ \ J) \ T := hi₀_eq ▸ Finset.mem_singleton_self i₀
  have hi₀_notJ : i₀ ∉ J := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi₀_mem).1).2
  have hT_eq : T = Finset.univ \ insert i₀ J := by
    ext k
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or]
    constructor
    · intro hk
      have hk_notJ : k ∉ J := (Finset.mem_sdiff.mp (hT_sub hk)).2
      have hk_ne : k ≠ i₀ := fun heq ↦ (Finset.mem_sdiff.mp hi₀_mem).2 (heq ▸ hk)
      exact ⟨hk_ne, hk_notJ⟩
    · rintro ⟨hk_ne, hk_notJ⟩
      by_contra hkT
      have hk_in : k ∈ (Finset.univ \ J) \ T :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk_notJ⟩, hkT⟩
      rw [hi₀_eq, Finset.mem_singleton] at hk_in
      exact hk_ne hk_in
  refine ⟨x₀ + a, i₀, hi₀_notJ, ?_⟩
  rw [← hF_eq, he_img, hF'_vadd, hT_eq, ← rhombCell_def]
  ext y
  simp only [Set.mem_vadd_set, Set.mem_image, AffineEquiv.constVAdd_apply, vadd_eq_add]
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨z, hz, by abel⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨a + z, ⟨z, hz, rfl⟩, by abel⟩

/-- Permutation action on `rhombCell n J`: `permToLinearIsometry σ '' rhombCell n J =
rhombCell n (J.image σ)`. -/
theorem permToLinearIsometry_image_rhombCell (n : ℕ) (σ : Equiv.Perm (Fin (n + 1)))
    (J : Finset (Fin (n + 1))) :
    permToLinearIsometry σ '' rhombCell n J = rhombCell n (J.image σ) := by
  classical
  rw [rhombCell_def, rhombCell_def]
  change (permToLinearIsometry σ).toLinearEquiv.toLinearMap ''
      Convex.zonotope (Finset.univ \ J) (xiVec n) = _
  rw [Convex.image_linearMap_zonotope]
  have hcomp : ((permToLinearIsometry σ).toLinearEquiv.toLinearMap ∘ xiVec n) =
      xiVec n ∘ σ.toEmbedding := by
    ext k i
    change (permToLinearIsometry σ (xiVec n k)) i = xiVec n (σ k) i
    rw [permToLinearIsometry_xiVec]
  rw [hcomp, ← Convex.zonotope_map σ.toEmbedding]
  congr 1
  ext k
  simp only [Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_sdiff, Finset.mem_univ,
    true_and, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    exact ha (σ.injective hab ▸ hb)
  · intro hk
    refine ⟨σ.symm k, fun hmem ↦ hk ⟨σ.symm k, hmem, σ.apply_symm_apply k⟩,
      σ.apply_symm_apply k⟩

/-- Translation preserves congruence. -/
private lemma areCongruent_vadd {E : Type*} [NormedAddCommGroup E] (a : E) (S : Set E) :
    S.AreCongruent (a +ᵥ S) := by
  have hisom : Isometry (fun x : E ↦ a + x) := Isometry.of_dist_eq fun x y ↦ by simp
  have himg : (fun x : E ↦ a + x) '' S = a +ᵥ S := rfl
  rw [← himg]
  exact Set.AreCongruent.of_isometry hisom (add_right_injective a)

/-- Any two cells `rhombCell n J₁` and `rhombCell n J₂` with `J₁.card = J₂.card` are congruent
(`p.tex:899-915`). -/
theorem areCongruent_rhombCell_of_card_eq {n : ℕ} {J₁ J₂ : Finset (Fin (n + 1))}
    (hcard : J₁.card = J₂.card) :
    (rhombCell n J₁).AreCongruent (rhombCell n J₂) := by
  classical
  have hc1 : Fintype.card {i : Fin (n + 1) // i ∈ J₁} =
      Fintype.card {i : Fin (n + 1) // i ∈ J₂} := by
    simp [hcard]
  have hc2 : Fintype.card {i : Fin (n + 1) // i ∉ J₁} =
      Fintype.card {i : Fin (n + 1) // i ∉ J₂} := by
    simp [Fintype.card_subtype_compl, hcard]
  let e₁ : {i : Fin (n + 1) // i ∈ J₁} ≃ {i : Fin (n + 1) // i ∈ J₂} :=
    Fintype.equivOfCardEq hc1
  let e₂ : {i : Fin (n + 1) // i ∉ J₁} ≃ {i : Fin (n + 1) // i ∉ J₂} :=
    Fintype.equivOfCardEq hc2
  let σ : Equiv.Perm (Fin (n + 1)) :=
    (Equiv.sumCompl (· ∈ J₁)).symm.trans ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ J₂)))
  have hJimg : J₁.image σ = J₂ := by
    ext k
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hval : σ a = (e₁ ⟨a, ha⟩).1 := by
        simp [σ, Equiv.sumCompl_symm_apply_of_pos ha]
      rw [hval]
      exact (e₁ ⟨a, ha⟩).2
    · intro hk
      refine ⟨(e₁.symm ⟨k, hk⟩).1, (e₁.symm ⟨k, hk⟩).2, ?_⟩
      simp [σ, Equiv.sumCompl_symm_apply_of_pos (e₁.symm ⟨k, hk⟩).2]
  rw [← hJimg, ← permToLinearIsometry_image_rhombCell n σ J₁]
  exact Set.AreCongruent.of_isometry (permToLinearIsometry σ).isometry
    (permToLinearIsometry σ).injective

end ParallelepipedAndCongruence

/-! ### 2. Hyper-rhombus theorem (`lem:rhombi`, `cor:Xi.rhomb`, `p.tex:884-939`) -/

section HyperRhombus

private lemma isHyperRhombus_vadd_rhombCell_aux (n : ℕ) :
    ∀ k : ℕ, 1 ≤ k →
      ∀ (J : Finset (Fin (n + 1))) (x₀ : EuclideanSpace ℝ (Fin (n + 1))),
        J.Nonempty → n + 1 - J.card = k →
        IsHyperRhombus k (x₀ +ᵥ rhombCell n J)
  | 0, hk, _, _, _, _ => by omega
  | 1, _, J, x₀, hJ, hdim => by
    rw [isHyperRhombus_one_iff, isParallelepiped_iff]
    have hpar : IsParallelepiped 1 (rhombCell n J) :=
      (congrArg (fun d ↦ IsParallelepiped d (rhombCell n J)) hdim).mp
        (isParallelepiped_rhombCell n hJ)
    obtain ⟨y₀, v, hli, hP⟩ := isParallelepiped_iff.mp hpar
    refine ⟨x₀ + y₀, v, hli, ?_⟩
    rw [hP, vadd_vadd]
  | 2, _, J, x₀, hJ, hdim => by
    classical
    rw [isHyperRhombus_two_iff]
    have hcard : Fintype.card {i : Fin (n + 1) // i ∉ J} = 2 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hdim]
    let e : Fin 2 ≃ {i : Fin (n + 1) // i ∉ J} := (Fintype.equivFinOfCardEq hcard).symm
    refine ⟨x₀, fun k ↦ xiVec n (e k).1,
      (linearIndependent_xiVec_subtype n hJ).comp e e.injective, ?_, ?_⟩
    · have hsq : ‖xiVec n (e 0).1‖ ^ 2 = ‖xiVec n (e 1).1‖ ^ 2 := by
        rw [norm_sq_xiVec, norm_sq_xiVec]
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · rw [rhombCell_eq_parallelepiped,
        ← parallelepiped_comp_equiv (fun i : {i : Fin (n + 1) // i ∉ J} ↦ xiVec n i.1) e]
      rfl
  | m + 3, _, J, x₀, hJ, hdim => by
    rw [isHyperRhombus_succ_succ_succ_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [isParallelepiped_iff]
      have hpar : IsParallelepiped (m + 3) (rhombCell n J) :=
        hdim ▸ isParallelepiped_rhombCell n hJ
      obtain ⟨y₀, v, hli, hP⟩ := isParallelepiped_iff.mp hpar
      exact ⟨x₀ + y₀, v, hli, by rw [hP, vadd_vadd]⟩
    · intro F hF
      have hm : (m + 2) + 1 = n + 1 - J.card := by omega
      obtain ⟨y₀, i₀, hi₀, rfl⟩ := exists_translate_rhombCell_of_isKFace_vadd hJ hm hF
      have hcard_ins : n + 1 - (insert i₀ J).card = m + 2 := by
        rw [Finset.card_insert_of_notMem hi₀]
        omega
      exact isHyperRhombus_vadd_rhombCell_aux n (m + 2) (by omega) (insert i₀ J) y₀
        (Finset.insert_nonempty i₀ J) hcard_ins
    · intro F₁ F₂ hF₁ hF₂
      have hm : (m + 2) + 1 = n + 1 - J.card := by omega
      obtain ⟨y₁, i₁, hi₁, rfl⟩ := exists_translate_rhombCell_of_isKFace_vadd hJ hm hF₁
      obtain ⟨y₂, i₂, hi₂, rfl⟩ := exists_translate_rhombCell_of_isKFace_vadd hJ hm hF₂
      have hcard_eq : (insert i₁ J).card = (insert i₂ J).card := by
        rw [Finset.card_insert_of_notMem hi₁, Finset.card_insert_of_notMem hi₂]
      exact ((areCongruent_vadd y₁ _).symm.trans
        (areCongruent_rhombCell_of_card_eq hcard_eq)).trans (areCongruent_vadd y₂ _)

/-- Unified hyper-rhombus theorem: every `rhombCell n J` with `J.Nonempty` and `J.card ≤ n` is an
`(n + 1 - J.card)`-dimensional hyper-rhombus (`lem:rhombi`, `cor:Xi.rhomb`). -/
theorem isHyperRhombus_rhombCell (n : ℕ) {J : Finset (Fin (n + 1))} (hJ : J.Nonempty)
    (hcard : J.card ≤ n) :
    IsHyperRhombus (n + 1 - J.card) (rhombCell n J) := by
  have hk : 1 ≤ n + 1 - J.card := by omega
  simpa using isHyperRhombus_vadd_rhombCell_aux n (n + 1 - J.card) hk J 0 hJ rfl

/-- **Lemma (`lem:rhombi`, `p.tex:884-889`)**: for `1 ≤ n`, each `rhombCell n {j}` is an
`n`-dimensional hyper-rhombus. -/
theorem isHyperRhombus_rhombCell_singleton {n : ℕ} (hn : 1 ≤ n) (j : Fin (n + 1)) :
    IsHyperRhombus n (rhombCell n {j}) := by
  have h := isHyperRhombus_rhombCell n (Finset.singleton_nonempty j) (by simpa using hn)
  simpa [Finset.card_singleton] using h

/-- **Corollary (`cor:Xi.rhomb`, `p.tex:932-939`)**: for `2 ≤ J.card ≤ n`, `rhombCell n J` is an
`(n + 1 - J.card)`-dimensional hyper-rhombus. -/
theorem isHyperRhombus_rhombCell_of_two_le {n : ℕ} {J : Finset (Fin (n + 1))}
    (h2 : 2 ≤ J.card) (hn : J.card ≤ n) :
    IsHyperRhombus (n + 1 - J.card) (rhombCell n J) :=
  isHyperRhombus_rhombCell n (Finset.card_pos.mp (by omega)) hn

end HyperRhombus

/-! ### 3. Hyper-rhombic decompositions (`lem:V.decomp.rhombi`, `eq:V.decomp.rhomb.2`) -/

section RhombicDecomp

/-- Coordinate characterization of `rhombCell n {j}`: `x ∈ rhombCell n {j}` iff `∑ x_i = 0` and
`0 ≤ x k - x j ≤ 1` for all `k`. -/
theorem mem_rhombCell_singleton_iff {n : ℕ} (j : Fin (n + 1))
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ rhombCell n {j} ↔
      x ∈ EuclideanSpace.zeroSumHyperplane (n + 1) ∧
        ∀ k : Fin (n + 1), x j ≤ x k ∧ x k - x j ≤ 1 := by
  constructor
  · intro hx
    refine ⟨rhombCell_subset_zeroSumHyperplane n {j} hx, fun k ↦ ?_⟩
    obtain ⟨t, ht, rfl⟩ := mem_rhombCell_iff.mp hx
    have hcoord (r : Fin (n + 1)) :
        (∑ i ∈ Finset.univ \ {j}, t i • xiVec n i) r =
          (if r ≠ j then t r else 0) -
            (∑ i ∈ Finset.univ \ {j}, t i) * ((n : ℝ) + 1)⁻¹ := by
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, xiVec_apply, mul_sub,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      congr 1
      by_cases hrj : r = j
      · subst hrj
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_zero]
        intro i hi
        have hne : r ≠ i := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h.symm)
        simp [hne]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrj h), Finset.sum_eq_single r]
        · simp
        · intro i _ hir; simp [hir.symm]
        · intro hr; exact False.elim (hr (Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ r, Finset.notMem_singleton.mpr hrj⟩))
    rw [hcoord j, hcoord k]
    simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_sub]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp only [hkj, not_false_eq_true, ↓reduceIte]
      have htk := ht k (Finset.notMem_singleton.mpr hkj)
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨hxSum, hxBnd⟩
    rw [mem_rhombCell_iff]
    refine ⟨fun i ↦ x i - x j, fun i _ ↦ ⟨by linarith [(hxBnd i).1], (hxBnd i).2⟩, ?_⟩
    ext k
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, xiVec_apply, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hsum_all : ∑ i ∈ Finset.univ \ {j}, (x i - x j) = -(((n : ℝ) + 1) * x j) := by
      have h0 : ∑ i : Fin (n + 1), (x i - x j) =
          (∑ i ∈ Finset.univ \ {j}, (x i - x j)) + (x j - x j) := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun i ↦ x i - x j) (Finset.mem_univ j)
        have herase : Finset.univ.erase j = Finset.univ \ {j} := by ext i; simp [Finset.mem_erase]
        rw [herase] at hsplit
        linarith
      have h1 : ∑ i : Fin (n + 1), (x i - x j) = -(((n : ℝ) + 1) * x j) := by
        rw [Finset.sum_sub_distrib, (EuclideanSpace.mem_zeroSumHyperplane_iff x).mp hxSum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
      linarith
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hterm2 : (∑ i ∈ Finset.univ \ {j}, (x i - x j)) * ((n : ℝ) + 1)⁻¹ = -x j := by
      rw [hsum_all]
      field_simp [hne]
    rw [← Finset.sum_sub_distrib, hterm2, sub_neg_eq_add]
    by_cases hkj : k = j
    · subst hkj
      have h0 : ∑ i ∈ Finset.univ \ {k}, (x i - x k) * (if k = i then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hne' : k ≠ i := fun h ↦ (Finset.mem_sdiff.mp hi).2 (Finset.mem_singleton.mpr h.symm)
        simp [hne']
      rw [h0, zero_add]
    · have hk_mem : k ∈ Finset.univ \ {j} :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, Finset.notMem_singleton.mpr hkj⟩
      have h1 : ∑ i ∈ Finset.univ \ {j}, (x i - x j) * (if k = i then (1 : ℝ) else 0) =
          x k - x j := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik.symm]
        · intro hk; exact False.elim (hk hk_mem)
      rw [h1, sub_add_cancel]

/-- `embedUpperPerm` is injective. -/
theorem embedUpperPerm_injective (n : ℕ) : Function.Injective (@embedUpperPerm n) := by
  intro σ τ h
  ext k
  have hk := congrArg (fun p : Equiv.Perm (Fin (n + 1)) ↦ p k.castSucc) h
  simp only [embedUpperPerm_castSucc] at hk
  exact congrArg Fin.val (Fin.castSucc_injective n hk)

/-- Decomposition of `rhombCell n {Fin.last n}` into the `n!` simplices under
`Equiv.Perm (Fin n)`. -/
theorem rhombCell_last_eq_iUnion_embedUpperPerm (n : ℕ) :
    rhombCell n {Fin.last n} =
      ⋃ π : Equiv.Perm (Fin n), permToLinearIsometry (embedUpperPerm π) '' fundSimplex n := by
  ext x
  rw [mem_rhombCell_singleton_iff, Set.mem_iUnion]
  constructor
  · rintro ⟨hxSum, hxBnd⟩
    let f : Fin n → ℝ := fun k ↦ x k.castSucc
    let π : Equiv.Perm (Fin n) := Tuple.sortDesc f
    refine ⟨π, (mem_image_perm_fundSimplex_iff (embedUpperPerm π)).mpr ⟨hxSum, ?_, ?_⟩⟩
    · intro i₁ i₂ hi
      induction i₂ using Fin.lastCases with
      | last =>
        simp only [embedUpperPerm_last]
        exact (hxBnd _).1
      | cast k₂ =>
        have hi1_ne : i₁ ≠ Fin.last n := by
          intro h; subst h
          exact not_lt_of_ge hi (Fin.castSucc_lt_last k₂)
        obtain ⟨k₁, rfl⟩ := Fin.exists_castSucc_eq.mpr hi1_ne
        simp only [embedUpperPerm_castSucc]
        have hk : k₁ ≤ k₂ := by exact_mod_cast hi
        exact Tuple.antitone_sortDesc f hk
    · rw [embedUpperPerm_last]
      exact (hxBnd _).2
  · rintro ⟨π, hx⟩
    rw [mem_image_perm_fundSimplex_iff] at hx
    refine ⟨hx.1, fun k ↦ ?_⟩
    have hle_last : x (embedUpperPerm π (Fin.last n)) ≤
        x (embedUpperPerm π ((embedUpperPerm π).symm k)) := hx.2.1 (Fin.le_last _)
    have hle_zero : x (embedUpperPerm π ((embedUpperPerm π).symm k)) ≤
        x (embedUpperPerm π 0) := hx.2.1 (Fin.zero_le _)
    rw [embedUpperPerm_last, Equiv.apply_symm_apply] at hle_last
    rw [Equiv.apply_symm_apply] at hle_zero
    have hspan := hx.2.2
    rw [embedUpperPerm_last] at hspan
    exact ⟨hle_last, by linarith⟩

/-- **First part of `lem:V.decomp.rhombi` (`p.tex:1031-1043`)**: `rhombCell n {Fin.last n}` is the
union of the `n!` images of `fundSimplex n` under `groupG1 n`. -/
theorem rhombCell_last_eq_iUnion_groupG1 (n : ℕ) :
    rhombCell n {Fin.last n} =
      ⋃ M : groupG1 n,
        matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n := by
  rw [rhombCell_last_eq_iUnion_embedUpperPerm n]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨π, hx⟩
    refine ⟨⟨permGLHom (n + 1) (embedUpperPerm π), mem_groupG1_iff.mpr ⟨π, rfl⟩⟩, ?_⟩
    simpa [permGLHom_coe, matrixLinearMap_permMatrix_eq] using hx
  · rintro ⟨⟨M, hM⟩, hx⟩
    obtain ⟨π, rfl⟩ := mem_groupG1_iff.mp hM
    refine ⟨π, ?_⟩
    simpa [permGLHom_coe, matrixLinearMap_permMatrix_eq] using hx

/-- Pairwise disjointness of subspace interiors of the `n!` simplices in
`rhombCell n {Fin.last n}` (`lem:V.decomp.rhombi`). -/
theorem disjoint_interior_subspace_groupG1_fundSimplex {n : ℕ} {M₁ M₂ : groupG1 n}
    (hne : M₁ ≠ M₂) :
    Disjoint
      (interior (subspacePreimage n
        (matrixLinearMap ((M₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n)))
      (interior (subspacePreimage n
        (matrixLinearMap ((M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n))) := by
  obtain ⟨π₁, hπ₁⟩ := mem_groupG1_iff.mp M₁.2
  obtain ⟨π₂, hπ₂⟩ := mem_groupG1_iff.mp M₂.2
  have hne' : embedUpperPerm π₁ ≠ embedUpperPerm π₂ := by
    intro h
    apply hne
    exact Subtype.ext (by rw [← hπ₁, ← hπ₂, h])
  have h1 : ((M₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permMatrix (n + 1) (embedUpperPerm π₁) := by
    rw [← hπ₁, permGLHom_coe]
  have h2 : ((M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permMatrix (n + 1) (embedUpperPerm π₂) := by
    rw [← hπ₂, permGLHom_coe]
  rw [h1, h2, matrixLinearMap_permMatrix_eq, matrixLinearMap_permMatrix_eq]
  exact disjoint_interior_subspace_fundSimplex hne'

/-- All `n!` simplices in `rhombCell n {Fin.last n}` are congruent to `fundSimplex n`. -/
theorem areCongruent_groupG1_fundSimplex (n : ℕ) (M : groupG1 n) :
    Set.AreCongruent (fundSimplex n)
      (matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n) := by
  obtain ⟨π, hπ⟩ := mem_groupG1_iff.mp M.2
  have hmat : ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permMatrix (n + 1) (embedUpperPerm π) := by
    rw [← hπ, permGLHom_coe]
  rw [hmat, matrixLinearMap_permMatrix_eq]
  exact areCongruent_perm_fundSimplex n (embedUpperPerm π)

/-- Distinct elements of `groupG1 n` yield distinct simplex cells. -/
theorem injective_groupG1_image_fundSimplex (n : ℕ) :
    Function.Injective fun M : groupG1 n ↦
      matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' fundSimplex n := by
  intro M₁ M₂ heq
  obtain ⟨π₁, hπ₁⟩ := mem_groupG1_iff.mp M₁.2
  obtain ⟨π₂, hπ₂⟩ := mem_groupG1_iff.mp M₂.2
  have h1 : ((M₁ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permMatrix (n + 1) (embedUpperPerm π₁) := by
    rw [← hπ₁, permGLHom_coe]
  have h2 : ((M₂ : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = permMatrix (n + 1) (embedUpperPerm π₂) := by
    rw [← hπ₂, permGLHom_coe]
  dsimp only at heq
  rw [h1, h2, matrixLinearMap_permMatrix_eq, matrixLinearMap_permMatrix_eq] at heq
  have hp := injective_perm_image_fundSimplex n heq
  exact Subtype.ext (by rw [← hπ₁, ← hπ₂, hp])

private lemma finRotate_pow_zero (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n + 1), ((finRotate (n + 1)) ^ k) (0 : Fin (n + 1)) = ⟨k, hk⟩
  | 0, _ => by simp
  | k + 1, hk => by
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_pow_zero n k (by omega)]
    exact finRotate_of_lt (by omega)

private lemma circularShiftPerm_last (n : ℕ) (j : Fin (n + 1)) :
    circularShiftPerm (n + 1) ((j : ℕ) + 1) (Fin.last n) = j := by
  rw [circularShiftPerm_succ]
  have hnat : ((j : ℕ) + 1 : ℤ) = (((j : ℕ) + 1 : ℕ) : ℤ) := by push_cast; rfl
  rw [hnat, zpow_natCast, pow_succ, Equiv.Perm.mul_apply, finRotate_last,
    finRotate_pow_zero n j.1 j.isLt]

/-- **Circular-shift generation (`lem:V.decomp.rhombi`, `p.tex:1025-1029, 1080-1085`)**:
`circularShiftMatrix (n + 1) (j + 1)` maps `rhombCell n {Fin.last n}` onto `rhombCell n {j}`. -/
theorem circularShiftMatrix_image_rhombCell_last (n : ℕ) (j : Fin (n + 1)) :
    matrixLinearMap (circularShiftMatrix (n + 1) ((j : ℕ) + 1)) '' rhombCell n {Fin.last n} =
      rhombCell n {j} := by
  rw [circularShiftMatrix_def, matrixLinearMap_permMatrix_eq,
    permToLinearIsometry_image_rhombCell, Finset.image_singleton, circularShiftPerm_last]

/-- **Hyper-rhombic decomposition of $V(0)$ (`lem:V.decomp.rhombi`, `p.tex:1018-1029`)**:
`voronoiCellAn n 0 = ⋃ j : Fin (n + 1), rhombCell n {j}`. -/
theorem voronoiCellAn_zero_eq_iUnion_rhombCell (n : ℕ) :
    voronoiCellAn n 0 = ⋃ j : Fin (n + 1), rhombCell n {j} := by
  ext x
  rw [voronoiCellAn_zero_iff_sub_le_one, Set.mem_iUnion]
  constructor
  · rintro ⟨hxSum, hxDiff⟩
    obtain ⟨j, _, hjmin⟩ := Finset.exists_min_image Finset.univ (fun k : Fin (n + 1) ↦ x k)
      Finset.univ_nonempty
    exact ⟨j, (mem_rhombCell_singleton_iff j).mpr
      ⟨hxSum, fun k ↦ ⟨hjmin k (Finset.mem_univ k), hxDiff k j⟩⟩⟩
  · rintro ⟨j, hx⟩
    obtain ⟨hxSum, hxBnd⟩ := (mem_rhombCell_singleton_iff j).mp hx
    refine ⟨hxSum, fun a b ↦ ?_⟩
    linarith [(hxBnd a).2, (hxBnd b).1]

/-- **Circular-shift group form of `lem:V.decomp.rhombi` (`p.tex:1018-1029`)**:
`voronoiCellAn n 0` is the union of images of `rhombCell n {Fin.last n}` under
`circularShiftGroup (n + 1)`. -/
theorem voronoiCellAn_zero_eq_iUnion_circularShiftGroup (n : ℕ) :
    voronoiCellAn n 0 =
      ⋃ M : circularShiftGroup (n + 1),
        matrixLinearMap ((M : Matrix.GeneralLinearGroup (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) '' rhombCell n {Fin.last n} := by
  rw [voronoiCellAn_zero_eq_iUnion_rhombCell n]
  ext x
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨j, hx⟩
    refine ⟨⟨permGLHom (n + 1) (circularShiftPerm (n + 1) ((j : ℕ) + 1)),
      mem_circularShiftGroup_iff.mpr ⟨(j : ℕ) + 1, rfl⟩⟩, ?_⟩
    rw [permGLHom_coe, ← circularShiftMatrix_def, circularShiftMatrix_image_rhombCell_last]
    exact hx
  · rintro ⟨⟨M, hM⟩, hx⟩
    obtain ⟨k, rfl⟩ := mem_circularShiftGroup_iff.mp hM
    rw [permGLHom_coe, matrixLinearMap_permMatrix_eq, permToLinearIsometry_image_rhombCell,
      Finset.image_singleton] at hx
    exact ⟨circularShiftPerm (n + 1) k (Fin.last n), hx⟩

private lemma lt_of_mem_interior_subspace_rhombCell {n : ℕ} (j : Fin (n + 1))
    {y : EuclideanSpace.zeroSumHyperplane (n + 1)}
    (hy : y ∈ interior (subspacePreimage n (rhombCell n {j})))
    {k : Fin (n + 1)} (hk : k ≠ j) :
    (y : EuclideanSpace ℝ (Fin (n + 1))) j < (y : EuclideanSpace ℝ (Fin (n + 1))) k := by
  have hy_mem :=
    (mem_rhombCell_singleton_iff j).mp (mem_subspacePreimage_iff.mp (interior_subset hy))
  rw [mem_interior] at hy
  obtain ⟨U, hUsub, hUopen, hyU⟩ := hy
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hUopen y hyU
  refine lt_of_le_of_ne (hy_mem.2 k).1 fun heq ↦ ?_
  let d : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single j (1 : ℝ) - EuclideanSpace.single k (1 : ℝ)
  have hd_mem : d ∈ EuclideanSpace.zeroSumHyperplane (n + 1) := by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp [d, PiLp.sub_apply, PiLp.single_apply, Finset.sum_sub_distrib]
  have hd_norm : ‖d‖ ≤ 2 := by
    calc ‖d‖ ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ + ‖EuclideanSpace.single k (1 : ℝ)‖ :=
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
  have hz_bnd := ((mem_rhombCell_singleton_iff j).mp
    (mem_subspacePreimage_iff.mp (hUsub (hrball hz_ball)))).2 k
  have hzj : (z : EuclideanSpace ℝ (Fin (n + 1))) j =
      (y : EuclideanSpace ℝ (Fin (n + 1))) j + r / 4 := by
    change y.1 j + (r / 4) * (EuclideanSpace.single j (1 : ℝ) j -
      EuclideanSpace.single k (1 : ℝ) j) = y.1 j + r / 4
    simp [hk.symm]
  have hzk : (z : EuclideanSpace ℝ (Fin (n + 1))) k =
      (y : EuclideanSpace ℝ (Fin (n + 1))) k - r / 4 := by
    change y.1 k + (r / 4) * (EuclideanSpace.single j (1 : ℝ) k -
      EuclideanSpace.single k (1 : ℝ) k) = y.1 k - r / 4
    simp [hk]
    ring
  linarith [hz_bnd.1]

/-- **Pairwise disjointness of hyper-rhombus interiors (`lem:V.decomp.rhombi`)**: distinct
`j₁ ≠ j₂` give disjoint interiors inside `EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem disjoint_interior_subspace_rhombCell {n : ℕ} {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂) :
    Disjoint
      (interior (subspacePreimage n (rhombCell n {j₁})))
      (interior (subspacePreimage n (rhombCell n {j₂}))) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have h1 := lt_of_mem_interior_subspace_rhombCell j₁ hy₁ hne.symm
  have h2 := lt_of_mem_interior_subspace_rhombCell j₂ hy₂ hne
  linarith

/-- Almost-everywhere disjointness of the `n + 1` hyper-rhombi inside
`EuclideanSpace.zeroSumHyperplane (n + 1)`. -/
theorem aeDisjoint_subspace_rhombCell {n : ℕ} {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂) :
    AEDisjoint volume
      (subspacePreimage n (rhombCell n {j₁}))
      (subspacePreimage n (rhombCell n {j₂})) :=
  (convex_subspacePreimage (convex_rhombCell n {j₁})).aedisjoint_of_disjoint_interior
    (convex_subspacePreimage (convex_rhombCell n {j₂}))
    (disjoint_interior_subspace_rhombCell hne)

/-- All `n + 1` hyper-rhombi `rhombCell n {j}` are mutually congruent (`lem:V.decomp.rhombi`). -/
theorem areCongruent_rhombCell_singleton (n : ℕ) (j₁ j₂ : Fin (n + 1)) :
    (rhombCell n {j₁}).AreCongruent (rhombCell n {j₂}) :=
  areCongruent_rhombCell_of_card_eq (by simp)

/-- Distinct indices `j : Fin (n + 1)` give distinct hyper-rhombi `rhombCell n {j}`. -/
theorem injective_rhombCell_singleton (n : ℕ) :
    Function.Injective fun j : Fin (n + 1) ↦ rhombCell n {j} := by
  intro j₁ j₂ heq
  by_contra hne
  have hdisj := disjoint_interior_subspace_rhombCell hne
  dsimp only at heq
  rw [← heq, disjoint_self] at hdisj
  let y0 : EuclideanSpace ℝ (Fin (n + 1)) := (-((1 / 2 : ℝ))) • xiVec n j₁
  have hy0_sum : y0 ∈ EuclideanSpace.zeroSumHyperplane (n + 1) :=
    Submodule.smul_mem _ _ (xiVec_mem_zeroSumHyperplane n j₁)
  let y : EuclideanSpace.zeroSumHyperplane (n + 1) := ⟨y0, hy0_sum⟩
  have hy_int : y ∈ interior (subspacePreimage n (rhombCell n {j₁})) := by
    refine mem_interior.mpr ⟨Metric.ball y (1 / 8), fun z hz ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [mem_subspacePreimage_iff, mem_rhombCell_singleton_iff]
    have hdist (k : Fin (n + 1)) : |z.1 k - y.1 k| < 1 / 8 := by
      have hz_norm : ‖z.1 - y.1‖ < 1 / 8 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      exact lt_of_le_of_lt (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (z.1 - y.1) k)
        hz_norm
    refine ⟨z.2, fun k ↦ ?_⟩
    by_cases hkj : k = j₁
    · subst hkj; exact ⟨le_rfl, by norm_num⟩
    · have hydiff : y.1 k - y.1 j₁ = 1 / 2 := by
        change (-(1 / 2 : ℝ)) * xiVec n j₁ k - (-(1 / 2 : ℝ)) * xiVec n j₁ j₁ = 1 / 2
        rw [xiVec_apply, xiVec_apply]
        simp only [hkj, ↓reduceIte]
        ring
      have h1 := abs_lt.mp (hdist k)
      have h2 := abs_lt.mp (hdist j₁)
      exact ⟨by linarith, by linarith⟩
  rw [hdisj] at hy_int
  exact hy_int

/-- Negation identity `-(rhombCell n {j}) = xiVec n j +ᵥ rhombCell n {j}` (`p.tex:1098-1106`). -/
theorem neg_rhombCell_singleton (n : ℕ) (j : Fin (n + 1)) :
    -(rhombCell n {j}) = xiVec n j +ᵥ rhombCell n {j} := by
  have hsum : ∑ i ∈ Finset.univ \ {j}, xiVec n i = -xiVec n j := by
    have hadd := Finset.add_sum_erase Finset.univ (xiVec n) (Finset.mem_univ j)
    have herase : Finset.univ.erase j = Finset.univ \ {j} := by ext i; simp [Finset.mem_erase]
    rw [herase, sum_xiVec_eq_zero] at hadd
    exact eq_neg_of_add_eq_zero_right hadd
  ext x
  rw [Set.mem_neg, Set.mem_vadd_set, rhombCell_def, ← Convex.sub_mem_zonotope_iff, hsum,
    ← rhombCell_def]
  constructor
  · intro hx
    exact ⟨-xiVec n j - (-x), hx, by rw [vadd_eq_add]; abel⟩
  · rintro ⟨y, hy, rfl⟩
    have heq : -xiVec n j - -(xiVec n j +ᵥ y) = y := by
      rw [vadd_eq_add]; abel
    rwa [heq]

/-- **Dual hyper-rhombic decomposition (`eq:V.decomp.rhomb.2`, `p.tex:1098-1105`)**:
`voronoiCellAn n 0 = ⋃ j : Fin (n + 1), xiVec n j +ᵥ rhombCell n {j}`. -/
theorem voronoiCellAn_zero_eq_iUnion_xiVec_vadd_rhombCell (n : ℕ) :
    voronoiCellAn n 0 = ⋃ j : Fin (n + 1), xiVec n j +ᵥ rhombCell n {j} := by
  have hneg : -(voronoiCellAn n 0) = voronoiCellAn n 0 := by
    ext x
    rw [Set.mem_neg, voronoiCellAn_zero_iff_sub_le_one, voronoiCellAn_zero_iff_sub_le_one]
    constructor
    · rintro ⟨hsum, hdiff⟩
      refine ⟨by simpa using Submodule.neg_mem _ hsum, fun i j ↦ ?_⟩
      have h := hdiff j i
      simp only [PiLp.neg_apply] at h
      linarith
    · rintro ⟨hsum, hdiff⟩
      refine ⟨Submodule.neg_mem _ hsum, fun i j ↦ ?_⟩
      simp only [PiLp.neg_apply]
      linarith [hdiff j i]
  rw [← hneg, voronoiCellAn_zero_eq_iUnion_rhombCell n]
  ext x
  simp only [Set.mem_neg, Set.mem_iUnion, ← neg_rhombCell_singleton n]

/-- Pairwise disjointness of subspace interiors for the dual decomposition
(`eq:V.decomp.rhomb.2`). -/
theorem disjoint_interior_subspace_vadd_rhombCell {n : ℕ} {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂) :
    Disjoint
      (interior (subspacePreimage n (xiVec n j₁ +ᵥ rhombCell n {j₁})))
      (interior (subspacePreimage n (xiVec n j₂ +ᵥ rhombCell n {j₂}))) := by
  let e : EuclideanSpace.zeroSumHyperplane (n + 1) ≃ₜ
      EuclideanSpace.zeroSumHyperplane (n + 1) := Homeomorph.neg _
  have himg (j : Fin (n + 1)) :
      e '' subspacePreimage n (rhombCell n {j}) =
        subspacePreimage n (xiVec n j +ᵥ rhombCell n {j}) := by
    rw [← neg_rhombCell_singleton n j]
    ext z
    simp only [Set.mem_image, mem_subspacePreimage_iff, Set.mem_neg]
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [e] using hw
    · intro hz
      exact ⟨-z, hz, neg_neg z⟩
  rw [← himg j₁, ← himg j₂, ← e.image_interior, ← e.image_interior]
  exact Set.disjoint_image_of_injective e.injective (disjoint_interior_subspace_rhombCell hne)

/-- Almost-everywhere disjointness for the dual hyper-rhombic decomposition
(`eq:V.decomp.rhomb.2`). -/
theorem aeDisjoint_subspace_vadd_rhombCell {n : ℕ} {j₁ j₂ : Fin (n + 1)} (hne : j₁ ≠ j₂) :
    AEDisjoint volume
      (subspacePreimage n (xiVec n j₁ +ᵥ rhombCell n {j₁}))
      (subspacePreimage n (xiVec n j₂ +ᵥ rhombCell n {j₂})) :=
  (convex_subspacePreimage
      ((convex_rhombCell n {j₁}).vadd (xiVec n j₁))).aedisjoint_of_disjoint_interior
    (convex_subspacePreimage ((convex_rhombCell n {j₂}).vadd (xiVec n j₂)))
    (disjoint_interior_subspace_vadd_rhombCell hne)

end RhombicDecomp

/-! ### 4. Volume corollary (`p.tex:1108-1121`) -/

section VolumeCorollary

/-- The zero-sum hyperplane `EuclideanSpace.zeroSumHyperplane (n + 1)` has real dimension `n`. -/
theorem finrank_zeroSumHyperplane (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace.zeroSumHyperplane (n + 1)) = n := by
  rcases n with _ | m
  · have : Subsingleton (EuclideanSpace.zeroSumHyperplane 1) := by
      refine ⟨fun x y ↦ Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
      have hx := (EuclideanSpace.mem_zeroSumHyperplane_iff x.1).mp x.2
      have hy := (EuclideanSpace.mem_zeroSumHyperplane_iff y.1).mp y.2
      fin_cases i
      simp only [Fin.sum_univ_one] at hx hy
      exact hx.trans hy.symm
    exact Module.finrank_zero_of_subsingleton
  · rw [(projLinearIsometry (m + 1) (Nat.succ_pos m)).toLinearEquiv.finrank_eq,
      finrank_euclideanSpace_fin]

/-- Gram determinant of the `n` spanning vectors `{ξ_0, …, ξ_{n-1}}` inside
`EuclideanSpace.zeroSumHyperplane (n + 1)` equals `(n + 1)⁻¹` (`p.tex:1115-1117`). -/
theorem det_gram_xiVec (n : ℕ) :
    (Matrix.gram ℝ (fun j : Fin n ↦
      (⟨xiVec n j.castSucc, xiVec_mem_zeroSumHyperplane n j.castSucc⟩ :
        EuclideanSpace.zeroSumHyperplane (n + 1)))).det = ((n : ℝ) + 1)⁻¹ := by
  let A : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun _ _ ↦ -((n : ℝ) + 1)⁻¹
  let B : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
  have hgram : Matrix.gram ℝ (fun j : Fin n ↦
      (⟨xiVec n j.castSucc, xiVec_mem_zeroSumHyperplane n j.castSucc⟩ :
        EuclideanSpace.zeroSumHyperplane (n + 1))) = 1 + A * B := by
    ext i j
    rw [Matrix.gram_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply]
    change ⟪xiVec n i.castSucc, xiVec n j.castSucc⟫ = _
    rw [inner_xiVec_xiVec]
    simp only [Fin.castSucc_inj, Fin.sum_univ_one, Matrix.of_apply, A, B, mul_one]
    have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte]
      field_simp [hne]; ring
    · simp only [hij, ↓reduceIte]
      ring
  rw [hgram, Matrix.det_one_add_mul_comm, Matrix.det_fin_one]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.of_apply, A, B,
    one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  field_simp [hne]; ring

private noncomputable def permSubspaceIsometry {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    EuclideanSpace.zeroSumHyperplane (n + 1) ≃ₗᵢ[ℝ] EuclideanSpace.zeroSumHyperplane (n + 1) where
  toFun z := ⟨permToLinearIsometry σ z.1, by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp_rw [permToLinearIsometry_apply]
    rw [Equiv.sum_comp σ.symm fun i ↦ z.1 i]
    exact (EuclideanSpace.mem_zeroSumHyperplane_iff z.1).mp z.2⟩
  invFun z := ⟨permToLinearIsometry σ⁻¹ z.1, by
    rw [EuclideanSpace.mem_zeroSumHyperplane_iff]
    simp_rw [permToLinearIsometry_apply]
    rw [Equiv.sum_comp σ⁻¹.symm fun i ↦ z.1 i]
    exact (EuclideanSpace.mem_zeroSumHyperplane_iff z.1).mp z.2⟩
  map_add' _ _ := Subtype.ext (map_add (permToLinearIsometry σ) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (permToLinearIsometry σ) _ _)
  left_inv z := Subtype.ext (by
    ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl])
  right_inv z := Subtype.ext (by
    ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl])
  norm_map' z := (permToLinearIsometry σ).norm_map z.1

/-- Volume of `rhombCell n {Fin.last n}` inside `EuclideanSpace.zeroSumHyperplane (n + 1)` equals
`(n + 1)⁻¹ * √(n + 1)` (`p.tex:1113-1117`). -/
theorem volume_subspacePreimage_rhombCell_last (n : ℕ) :
    volume (subspacePreimage n (rhombCell n {Fin.last n})) =
      ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1)) := by
  let v : Fin n → EuclideanSpace.zeroSumHyperplane (n + 1) :=
    fun j ↦ ⟨xiVec n j.castSucc, xiVec_mem_zeroSumHyperplane n j.castSucc⟩
  have hpre : subspacePreimage n (rhombCell n {Fin.last n}) = parallelepiped v := by
    ext z
    rw [mem_subspacePreimage_iff, rhombCell_eq_parallelepiped_singleton, mem_parallelepiped_iff,
      mem_parallelepiped_iff]
    constructor
    · rintro ⟨t, ht, hz⟩
      exact ⟨t, ht, Subtype.ext (by simpa [v] using hz)⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, by simp [v]⟩
  rw [hpre, TauCeti.volume_parallelepiped v (by simp [finrank_zeroSumHyperplane]),
    det_gram_xiVec n]
  congr 1
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hpos
  rw [Real.sqrt_inv]
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt hpos.le
  field_simp [hpos.ne', hsqrt_pos.ne']
  linarith

/-- Volume of every `rhombCell n {j}` inside `EuclideanSpace.zeroSumHyperplane (n + 1)` equals
`(n + 1)⁻¹ * √(n + 1)` (`p.tex:1113-1117`). -/
theorem volume_subspacePreimage_rhombCell_singleton (n : ℕ) (j : Fin (n + 1)) :
    volume (subspacePreimage n (rhombCell n {j})) =
      ENNReal.ofReal (((n : ℝ) + 1)⁻¹ * Real.sqrt ((n : ℝ) + 1)) := by
  let σ : Equiv.Perm (Fin (n + 1)) := circularShiftPerm (n + 1) ((j : ℕ) + 1)
  let e := permSubspaceIsometry σ
  have hpre : e.symm.toAffineIsometryEquiv ⁻¹' subspacePreimage n (rhombCell n {Fin.last n}) =
      subspacePreimage n (rhombCell n {j}) := by
    ext z
    simp only [Set.mem_preimage, mem_subspacePreimage_iff]
    have himg : permToLinearIsometry σ '' rhombCell n {Fin.last n} = rhombCell n {j} := by
      rw [← matrixLinearMap_permMatrix_eq, ← circularShiftMatrix_def,
        circularShiftMatrix_image_rhombCell_last]
    rw [← himg]
    constructor
    · intro hz
      refine ⟨(e.symm z).1, hz, ?_⟩
      change permToLinearIsometry σ (permToLinearIsometry σ⁻¹ z.1) = z.1
      ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
    · rintro ⟨w, hw, hwz⟩
      have hinv : (e.symm.toAffineIsometryEquiv z).1 = w := by
        change permToLinearIsometry σ⁻¹ z.1 = w
        rw [← hwz]
        ext i; simp [permToLinearIsometry_apply, show σ⁻¹.symm = σ from rfl]
      rwa [hinv]
  have hmp := e.symm.toAffineIsometryEquiv.measurePreserving
  rw [← hpre, hmp.measure_preimage_emb e.symm.toHomeomorph.isOpenEmbedding.measurableEmbedding,
    volume_subspacePreimage_rhombCell_last]

/-- **Volume Corollary (`p.tex:1108-1121`)**: the `n`-dimensional volume of `voronoiCellAn n 0`
inside `EuclideanSpace.zeroSumHyperplane (n + 1)` is `√(n + 1)`. -/
theorem volume_subspacePreimage_voronoiCellAn_zero (n : ℕ) :
    volume (subspacePreimage n (voronoiCellAn n 0)) =
      ENNReal.ofReal (Real.sqrt ((n : ℝ) + 1)) := by
  have hunion : subspacePreimage n (voronoiCellAn n 0) =
      ⋃ j : Fin (n + 1), subspacePreimage n (rhombCell n {j}) := by
    rw [voronoiCellAn_zero_eq_iUnion_rhombCell n, subspacePreimage_def, Set.preimage_iUnion]
    simp_rw [← subspacePreimage_def]
  rw [hunion, TauCeti.addHaar_iUnion_of_convex
      (fun j ↦ convex_subspacePreimage (convex_rhombCell n {j}))
      (fun _ _ hne ↦ disjoint_interior_subspace_rhombCell hne)]
  simp_rw [tsum_fintype, volume_subspacePreimage_rhombCell_singleton, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hnonneg : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [show ((n + 1 : ℕ) : ENNReal) = ENNReal.ofReal ((n : ℝ) + 1) by
    rw [ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one, ENNReal.ofReal_natCast,
      ENNReal.ofReal_one, Nat.cast_add, Nat.cast_one]]
  rw [← ENNReal.ofReal_mul hnonneg, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end VolumeCorollary

end Papers.arxiv_2304_10186

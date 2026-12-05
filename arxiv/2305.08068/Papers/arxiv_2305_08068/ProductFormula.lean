module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredric D. Ancel, "A Pythagorean Theorem for Volume", arXiv:2305.08068,
https://arxiv.org/abs/2305.08068. Original paper copyright (c) 2023 Fredric D. Ancel, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2305_08068.Parallelepiped

import TauCeti.Data.Set.PowersetCard

/-!
# The Product Formula and Pythagorean Theorem for Volume

This module completes the formalization of Fredric D. Ancel, *A Pythagorean Theorem for Volume*
(`arXiv:2305.08068`), covering the completion $\sigma$-algebra clause of Uniqueness Theorem 3.2,
coordinate projection measurability and volume comparisons, the full Product Formula for Volume and
Pythagorean Theorem for Volume on arbitrary Lebesgue measurable subsets of parallel $k$-dimensional
affine subspaces of $\mathbb{E}^n$ (Section 5 and Abstract), and their one-dimensional
specializations for length and line segments (Section 1).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2305.08068»`:

* `nullMeasurableSet_iff_of_isAddLeftInvariant_ne_zero`: completion $\sigma$-algebra agreement for
  nonzero translation-invariant Borel measures finite on a nonempty open set (Uniqueness
  Theorem 3.2).
* `nullMeasurableSet_coordProj_image`, `isAffineLebesgueMeasurable_coordProjAmbient_image`,
  `volume_coordProj_eq_affineVol_coordProjAmbient`,
  `euclideanHausdorffMeasure_coordProjAmbient_eq_volume`: Lebesgue measurability and
  intrinsic/ambient volume agreement under `coordProj` and `coordProjAmbient`.
* `uBox_eq_translation_image_parallelepiped`, `affineVol_isAffineUBox_ne_top`,
  `product_formula_affine_uBox`, `product_formula_affine_uBox_real`: Step 1 of Section 5, proving
  the Product Formula for `u`-boxes in parallel affine subspaces.
* `product_formula_isAlmostDisjointAffineBoxFamily`,
  `product_formula_isAlmostDisjointAffineBoxFamily_real`: Step 2 of Section 5, extending the
  Product Formula to countable unions of almost-disjoint affine `u`-box families.
* `product_formula_volume_real`: Step 3 of Section 5, proving the Product Formula for
  finite-measure Lebesgue measurable subsets via continuity of $\Psi$ in `symmDiffEDist` and
  density of almost-disjoint `u`-box unions.
* `product_formula_volume`, `product_formula_volume_ambient`,
  `product_formula_volume_euclideanHausdorff`, `pythagorean_theorem_volume`,
  `pythagorean_theorem_volume_ambient`, `pythagorean_theorem_volume_euclideanHausdorff`,
  `pythagorean_theorem_volume_real`: Step 4 & Abstract, the Product Formula and Pythagorean Theorem
  for Volume across all Lebesgue measurable subsets (with values in `[0, ∞]` and in `ℝ` under
  finite volume).
* `product_formula_length_euclideanHausdorff`, `pythagorean_theorem_length_euclideanHausdorff`,
  `product_formula_length_segment`, `pythagorean_theorem_length_segment`: Section 1, the Product
  Formula and Pythagorean Theorem for Length in `μH[1]` and Euclidean distance forms.
* `exists_nondegenerate_product_formula_witness`: unconditional non-degenerate joint witness on
  two distinct strictly parallel 2-dimensional affine planes in `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* Abstract (`Pythag-volume.tex`, lines 56–73): `product_formula_volume`,
  `product_formula_volume_ambient`, `product_formula_volume_euclideanHausdorff`,
  `pythagorean_theorem_volume`, `pythagorean_theorem_volume_ambient`,
  `pythagorean_theorem_volume_euclideanHausdorff`, `pythagorean_theorem_volume_real`.
* Section 1 (`Pythag-volume.tex`, lines 85–95): `product_formula_length_euclideanHausdorff`,
  `pythagorean_theorem_length_euclideanHausdorff`, `product_formula_length_segment`,
  `pythagorean_theorem_length_segment`.
* Section 3, Uniqueness Theorem 3.2 completion $\sigma$-algebra clause (`Pythag-volume.tex`,
  line 354): `nullMeasurableSet_iff_of_isAddLeftInvariant_ne_zero`.
* Section 5 (`Pythag-volume.tex`, lines 750–866):
  - Step 1 (lines 751–799, equations ($\theta$), ($\kappa$)):
    `uBox_eq_translation_image_parallelepiped`, `affineVol_isAffineUBox_ne_top`,
    `product_formula_affine_uBox`, `product_formula_affine_uBox_real`.
  - Step 2 (lines 801–822): `product_formula_isAlmostDisjointAffineBoxFamily`,
    `product_formula_isAlmostDisjointAffineBoxFamily_real`.
  - Step 3 (lines 824–864): `product_formula_volume_real`.
  - Step 4 (lines 865–866): `product_formula_volume`, `pythagorean_theorem_volume`, and their
    ambient/Hausdorff formulations.
-/

@[expose] public section

namespace Papers.arxiv_2305_08068

open Filter Function MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped Affine ENNReal InnerProductSpace Matrix NNReal symmDiff Topology

/-! ### 1. Completion $\sigma$-Algebra Clause of Uniqueness Theorem 3.2 -/

section CompletionSigmaAlgebra

/-- Completion $\sigma$-algebra clause of Uniqueness Theorem 3.2: if `μ` is a Lebesgue
`u`-measure on a finite-dimensional real inner product space `V` and `μ'` is any nonzero
translation-invariant Borel measure on `V` finite on some nonempty open set `U₀`, then `μ'` and `μ`
have the exact same null-measurable subsets. -/
theorem nullMeasurableSet_iff_of_isAddLeftInvariant_ne_zero {V : Type*} {k : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (u : OrthonormalBasis (Fin k) ℝ V)
    {μ μ' : Measure V} (hμ : IsLebesgueUMeasure u μ) (hμ'inv : μ'.IsAddLeftInvariant)
    (hμ'ne : μ' ≠ 0) (hU₀ : ∃ U₀ : Set V, IsOpen U₀ ∧ U₀.Nonempty ∧ μ' U₀ ≠ ⊤)
    (A : Set V) :
    NullMeasurableSet A μ' ↔ NullMeasurableSet A μ := by
  rcases uniqueness_lebesgueUMeasure u hμ hμ'inv hU₀ with h0 | ⟨κ, hκpos, hκeq⟩
  · exact absurd h0 hμ'ne
  · rw [hκeq]
    have hκ0 : (κ : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hκpos.ne'
    exact ⟨fun hA ↦ hA.mono_ac (Measure.absolutelyContinuous_smul hκ0),
      fun hA ↦ hA.mono_ac Measure.smul_absolutelyContinuous⟩

end CompletionSigmaAlgebra

/-! ### 2. Measurability and Volume Comparisons under Coordinate Projections -/

section CoordinateProjectionMeasure

private lemma affineTranslate_injective' {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    Injective (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) :=
  fun _ _ h ↦ Subtype.ext (add_right_cancel h)

private lemma affineTranslate_image_preimage {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ (V : Set _)) :
    A = (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ''
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (image_preimage_subset _ A)
  have hxp : x - p ∈ V.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hA hx) hp
  exact ⟨⟨x - p, hxp⟩, by simpa using hx, by simp⟩

private lemma linearMap_image_affineTranslate' {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ (V : Set _)) :
    L '' A = (fun y ↦ y + L p) '' ((L.comp V.direction.subtype) ''
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A)) := by
  conv_lhs => rw [affineTranslate_image_preimage hp hA]
  rw [← image_comp, ← image_comp]
  refine congrArg (· '' _) (funext fun v ↦ ?_)
  simp [map_add]

private lemma volume_image_add_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (p : V) (A : Set V) :
    (volume : Measure V) ((fun x ↦ x + p) '' A) = (volume : Measure V) A := by
  have himg : (fun x ↦ x + p) '' A = (fun x ↦ x + (-p)) ⁻¹' A := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by simpa [← hxy] using hx, fun hy ↦ ⟨y + (-p), hy, by simp⟩⟩
  rw [himg]
  exact (measurePreserving_add_right volume (-p)).measure_preimage_emb
    (Homeomorph.addRight (-p)).measurableEmbedding A

private lemma volume_translation_image {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (p : V) (A : Set V) :
    (volume : Measure V) (translation p '' A) = (volume : Measure V) A :=
  volume_image_add_right p A

private lemma coordProj_image_subset_coordSubspace {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    coordProjAmbient J '' A ⊆ ((coordSubspace J).toAffineSubspace : Set _) := by
  rintro _ ⟨x, _, rfl⟩
  rw [Submodule.coe_toAffineSubspace, coordProjAmbient_eq_coe_coordProj]
  exact (coordProj J x).2

private lemma coordProjAmbient_image_eq_subtype_coordProj {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    coordProjAmbient J '' A = (coordSubspace J).subtype '' (coordProj J '' A) := by
  rw [← image_comp]
  rfl

private lemma preimage_coordSubspace_add_zero {n k : ℕ} (J : Set.powersetCard (Fin n) k)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    let e : (coordSubspace J).toAffineSubspace.direction ≃ₗᵢ[ℝ] coordSubspace J :=
      LinearIsometryEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction (coordSubspace J))
    ((fun v : (coordSubspace J).toAffineSubspace.direction ↦
      (v : EuclideanSpace ℝ (Fin n)) + 0) ⁻¹' (coordProjAmbient J '' A)) =
      e ⁻¹' (coordProj J '' A) := by
  intro e
  ext v
  rw [mem_preimage, mem_preimage, coordProjAmbient_image_eq_subtype_coordProj J A]
  have hval : (v : EuclideanSpace ℝ (Fin n)) + 0 =
      ((e v : coordSubspace J) : EuclideanSpace ℝ (Fin n)) := by
    simp [e]
  rw [hval]
  exact Subtype.val_injective.mem_set_image

/-- If `A` is Lebesgue measurable in a `k`-dimensional affine subspace `V` of
`EuclideanSpace ℝ (Fin n)`, then its coordinate projection `coordProj J '' A` is null-measurable
with respect to `volume` on `coordSubspace J`. -/
theorem nullMeasurableSet_coordProj_image {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A)
    (J : Set.powersetCard (Fin n) k) :
    NullMeasurableSet (coordProj J '' A) (volume : Measure (coordSubspace J)) := by
  obtain ⟨hAsub, p, hp, hpA⟩ := hA
  let uV : OrthonormalBasis (Fin k) ℝ V.direction :=
    (stdOrthonormalBasis ℝ V.direction).reindex (finCongr hk)
  let L : V.direction →ₗ[ℝ] coordSubspace J := (coordProj J).comp V.direction.subtype
  have hLimg : NullMeasurableSet
      (L '' ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A))
      (volume : Measure (coordSubspace J)) :=
    linearMap_nullMeasurableSet_image uV (coordSubspaceBasis J) L hpA
  have himg : coordProj J '' A =
      (fun y : coordSubspace J ↦ y + -(coordProj J p)) ⁻¹'
        (L '' ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A)) := by
    rw [linearMap_image_affineTranslate' hp (coordProj J) hAsub]
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      simpa [L, add_assoc] using hz
    · intro hy
      exact ⟨y + -(coordProj J p), hy, by simp⟩
  rw [himg]
  exact hLimg.preimage
    (measurePreserving_add_right (volume : Measure (coordSubspace J))
      (-(coordProj J p))).quasiMeasurePreserving

/-- If `A` is Lebesgue measurable in a `k`-dimensional affine subspace `V` of
`EuclideanSpace ℝ (Fin n)`, then `coordProjAmbient J '' A` is Lebesgue measurable in the
coordinate affine subspace `(coordSubspace J).toAffineSubspace`. -/
theorem isAffineLebesgueMeasurable_coordProjAmbient_image {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A)
    (J : Set.powersetCard (Fin n) k) :
    IsAffineLebesgueMeasurable (coordSubspace J).toAffineSubspace (coordProjAmbient J '' A) := by
  have hsub : coordProjAmbient J '' A ⊆ ((coordSubspace J).toAffineSubspace : Set _) :=
    coordProj_image_subset_coordSubspace J A
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (coordSubspace J).toAffineSubspace := by
    rw [Submodule.mem_toAffineSubspace]
    exact (coordSubspace J).zero_mem
  refine (isAffineLebesgueMeasurable_iff_of_mem (coordSubspace J).toAffineSubspace h0 _).mpr
    ⟨hsub, ?_⟩
  let e : (coordSubspace J).toAffineSubspace.direction ≃ₗᵢ[ℝ] coordSubspace J :=
    LinearIsometryEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction (coordSubspace J))
  rw [preimage_coordSubspace_add_zero J A]
  exact (nullMeasurableSet_coordProj_image hk hA J).preimage
    e.measurePreserving.quasiMeasurePreserving

/-- For any subset `A` of `EuclideanSpace ℝ (Fin n)`, the `volume` of `coordProj J '' A` in
`coordSubspace J` equals the intrinsic affine volume of `coordProjAmbient J '' A` along
`(coordSubspace J).toAffineSubspace`. -/
theorem volume_coordProj_eq_affineVol_coordProjAmbient {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (volume : Measure (coordSubspace J)) (coordProj J '' A) =
      affineVol (coordSubspace J).toAffineSubspace (coordProjAmbient J '' A) := by
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ (coordSubspace J).toAffineSubspace := by
    rw [Submodule.mem_toAffineSubspace]
    exact (coordSubspace J).zero_mem
  rw [affineVol_eq_volume_preimage (coordSubspace J).toAffineSubspace h0,
    preimage_coordSubspace_add_zero J A]
  let e : (coordSubspace J).toAffineSubspace.direction ≃ₗᵢ[ℝ] coordSubspace J :=
    LinearIsometryEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction (coordSubspace J))
  exact (e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding _).symm

/-- For any subset `A` of `EuclideanSpace ℝ (Fin n)`, the `k`-dimensional Euclidean Hausdorff
measure of `coordProjAmbient J '' A` agrees with the `volume` of `coordProj J '' A` in
`coordSubspace J`. -/
theorem euclideanHausdorffMeasure_coordProjAmbient_eq_volume {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    μHE[k] (coordProjAmbient J '' A) =
      (volume : Measure (coordSubspace J)) (coordProj J '' A) := by
  rw [volume_coordProj_eq_affineVol_coordProjAmbient J A,
    affineVol_eq_euclideanHausdorffMeasure (coordSubspace J).toAffineSubspace
      (coordProj_image_subset_coordSubspace J A),
    Submodule.toAffineSubspace_direction, coordSubspace_finrank J]

end CoordinateProjectionMeasure

/-! ### 3. Step 1: Product Formula for `u`-Boxes in Parallel Affine Subspaces -/

section Step1UBox

/-- A coordinate `u`-box `uBox u b b'` with strict coordinate bounds `∀ i, b i < b' i` is the
translate by `∑ i, b i • u i` of the parallelepiped spanned by `(b' i - b i) • u i`. -/
theorem uBox_eq_translation_image_parallelepiped {V : Type*} {k : ℕ}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (u : OrthonormalBasis (Fin k) ℝ V)
    {b b' : Fin k → ℝ} (hb : ∀ i, b i < b' i) :
    uBox u b b' =
      translation (∑ i, b i • u i) '' parallelepiped (fun i ↦ (b' i - b i) • u i) := by
  ext x
  rw [mem_uBox_iff_exists_sum, mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    refine ⟨∑ i, ((t i - b i) / (b' i - b i)) • ((b' i - b i) • u i), ?_, ?_⟩
    · rw [mem_parallelepiped_iff]
      refine ⟨fun i ↦ (t i - b i) / (b' i - b i), ⟨fun i ↦ ?_, fun i ↦ ?_⟩, rfl⟩
      · exact div_nonneg (sub_nonneg.mpr (ht i).1) (sub_pos.mpr (hb i)).le
      · exact (div_le_one (sub_pos.mpr (hb i))).mpr (sub_le_sub_right (ht i).2 (b i))
    · rw [translation_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : b' i - b i ≠ 0 := (sub_pos.mpr (hb i)).ne'
      rw [smul_smul, div_mul_cancel₀ _ hne, ← add_smul, sub_add_cancel]
  · rintro ⟨y, hy, rfl⟩
    rw [mem_parallelepiped_iff] at hy
    obtain ⟨s, hs, rfl⟩ := hy
    refine ⟨fun i ↦ b i + s i * (b' i - b i), fun i ↦ ?_, ?_⟩
    · have h0 : 0 ≤ b' i - b i := (sub_pos.mpr (hb i)).le
      constructor
      · linarith [mul_nonneg (hs.1 i) h0]
      · have hmul : s i * (b' i - b i) ≤ 1 * (b' i - b i) :=
          mul_le_mul_of_nonneg_right (hs.2 i) h0
        linarith
    · rw [translation_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, add_smul, add_comm ((s i * (b' i - b i)) • u i)]

private lemma affineUBox_eq_parallelepiped_data {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsAffineUBox V u B) :
    ∃ (p : EuclideanSpace ℝ (Fin n)) (x : Fin k → V.direction),
      B = translation p '' (V.direction.subtype '' parallelepiped x) ∧
      affineVol V B = (volume : Measure V.direction) (parallelepiped x) ∧
      affineVol V B ≠ ⊤ ∧
      (∀ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' B) =
          (volume : Measure (coordSubspace J))
            (coordProj J '' (V.direction.subtype '' parallelepiped x))) := by
  obtain ⟨q, hq, B₀, ⟨b, b', hb, rfl⟩, rfl⟩ := hB
  let p' : V.direction := ∑ i, b i • u i
  let x : Fin k → V.direction := fun i ↦ (b' i - b i) • u i
  have hB₀ : uBox u b b' = translation p' '' parallelepiped x :=
    uBox_eq_translation_image_parallelepiped u hb
  have hBeq : (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + q) '' uBox u b b' =
      translation (q + (p' : EuclideanSpace ℝ (Fin n))) ''
        (V.direction.subtype '' parallelepiped x) := by
    rw [hB₀, ← image_comp, ← image_comp]
    refine congrArg (· '' parallelepiped x) (funext fun v ↦ ?_)
    change (v : EuclideanSpace ℝ (Fin n)) + (p' : EuclideanSpace ℝ (Fin n)) + q =
      (v : EuclideanSpace ℝ (Fin n)) + (q + (p' : EuclideanSpace ℝ (Fin n)))
    abel
  have hvol : affineVol V
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + q) '' uBox u b b') =
      (volume : Measure V.direction) (parallelepiped x) := by
    rw [affineVol_eq_volume_preimage V hq,
      preimage_image_eq _ (affineTranslate_injective' V q), hB₀, volume_translation_image]
  have hfin : affineVol V
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + q) '' uBox u b b') ≠ ⊤ := by
    rw [hvol]
    exact volume_parallelepiped_lt_top x
  refine ⟨q + p', x, hBeq, hvol, hfin, fun J ↦ ?_⟩
  rw [hBeq, ← image_comp, linearMap_comp_translation (coordProj J), image_comp]
  exact volume_translation_image _ _

/-- Every affine `u`-box `B` in an affine subspace `V` of `EuclideanSpace ℝ (Fin n)` has finite
intrinsic affine volume. -/
theorem affineVol_isAffineUBox_ne_top {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : IsAffineUBox V u B) :
    affineVol V B ≠ ⊤ :=
  let ⟨_, _, _, _, hfin, _⟩ := affineUBox_eq_parallelepiped_data u hB
  hfin

/-- **Section 5, Step 1 (Product Formula for `u`-boxes in parallel affine subspaces)**:
for identical or parallel `k`-dimensional affine subspaces `V` and `W` of
`EuclideanSpace ℝ (Fin n)`, any `uV`-box `B` in `V` and any `uW`-box `C` in `W` satisfy the
Product Formula for Volume. -/
theorem product_formula_affine_uBox {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (uV : OrthonormalBasis (Fin k) ℝ V.direction)
    (uW : OrthonormalBasis (Fin k) ℝ W.direction)
    {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAffineUBox V uV B) (hC : IsAffineUBox W uW C) :
    affineVol V B * affineVol W C =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' B) *
          (volume : Measure (coordSubspace J)) (coordProj J '' C) := by
  obtain ⟨_, x, _, hxvol, _, hxproj⟩ := affineUBox_eq_parallelepiped_data uV hB
  obtain ⟨_, y, _, hyvol, _, hyproj⟩ := affineUBox_eq_parallelepiped_data uW hC
  obtain ⟨p, hp, _⟩ := hB
  obtain ⟨q, hq, _⟩ := hC
  have hdir : V.direction = W.direction := (parallel_iff_direction_eq ⟨p, hp⟩ ⟨q, hq⟩).mp hpar
  let e : W.direction ≃ₗᵢ[ℝ] V.direction := LinearIsometryEquiv.ofEq _ _ hdir.symm
  let y' : Fin k → V.direction := fun i ↦ e (y i)
  have hy_vol : (volume : Measure W.direction) (parallelepiped y) =
      (volume : Measure V.direction) (parallelepiped y') := by
    have himg : (e : W.direction → V.direction) '' parallelepiped y = parallelepiped y' :=
      image_parallelepiped e.toLinearMap y
    rw [← himg]
    have hpre : (e : W.direction → V.direction) '' parallelepiped y =
        e.symm ⁻¹' parallelepiped y := Equiv.image_eq_preimage_symm e.toEquiv _
    rw [hpre]
    exact (e.symm.measurePreserving.measure_preimage_emb
      e.symm.toHomeomorph.measurableEmbedding _).symm
  have hy_proj : ∀ J : Set.powersetCard (Fin n) k,
      coordProj J '' (W.direction.subtype '' parallelepiped y) =
        coordProj J '' (V.direction.subtype '' parallelepiped y') := fun J ↦ by
    have hsub : W.direction.subtype '' parallelepiped y =
        V.direction.subtype '' parallelepiped y' := by
      rw [image_parallelepiped, image_parallelepiped]
      congr 1
    rw [hsub]
  have hk : Module.finrank ℝ V.direction = k := by
    rw [Module.finrank_eq_card_basis uV.toBasis, Fintype.card_fin]
  rw [hxvol, hyvol, hy_vol, volume_parallelepiped_mul_eq_sum hk x y']
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [hxproj J, hyproj J, hy_proj J]

/-- Real-valued version of `product_formula_affine_uBox`. -/
theorem product_formula_affine_uBox_real {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (uV : OrthonormalBasis (Fin k) ℝ V.direction)
    (uW : OrthonormalBasis (Fin k) ℝ W.direction)
    {B C : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsAffineUBox V uV B) (hC : IsAffineUBox W uW C) :
    (affineVol V B).toReal * (affineVol W C).toReal =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' B) *
          (volume : Measure (coordSubspace J)).real (coordProj J '' C) := by
  have hJfin : ∀ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)) (coordProj J '' B) *
        (volume : Measure (coordSubspace J)) (coordProj J '' C) ≠ ⊤ := fun J ↦ by
    obtain ⟨_, x, _, _, _, hxproj⟩ := affineUBox_eq_parallelepiped_data uV hB
    obtain ⟨_, y, _, _, _, hyproj⟩ := affineUBox_eq_parallelepiped_data uW hC
    rw [hxproj J, hyproj J]
    have hBx : (volume : Measure (coordSubspace J))
        (coordProj J '' (V.direction.subtype '' parallelepiped x)) ≠ ⊤ := by
      rw [← image_comp]
      change (volume : Measure (coordSubspace J))
        (((coordProj J).comp V.direction.subtype) '' parallelepiped x) ≠ ⊤
      rw [image_parallelepiped]
      exact volume_parallelepiped_lt_top _
    have hCy : (volume : Measure (coordSubspace J))
        (coordProj J '' (W.direction.subtype '' parallelepiped y)) ≠ ⊤ := by
      rw [← image_comp]
      change (volume : Measure (coordSubspace J))
        (((coordProj J).comp W.direction.subtype) '' parallelepiped y) ≠ ⊤
      rw [image_parallelepiped]
      exact volume_parallelepiped_lt_top _
    exact ENNReal.mul_ne_top hBx hCy
  have h := congrArg ENNReal.toReal (product_formula_affine_uBox hpar uV uW hB hC)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun J _ ↦ hJfin J)] at h
  refine h.trans (Finset.sum_congr rfl fun J _ ↦ ?_)
  rw [ENNReal.toReal_mul]
  rfl

end Step1UBox

/-! ### 4. Step 2: Almost-Disjoint Families of Affine `u`-Boxes -/

section Step2AlmostDisjointFamilies

private lemma affineVol_sUnion_isAlmostDisjointAffineBoxFamily {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {𝓑 : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (h𝓑 : IsAlmostDisjointAffineBoxFamily V u 𝓑) :
    affineVol V (⋃₀ 𝓑) = ∑' B : 𝓑, affineVol V B.1 := by
  obtain ⟨p, hp⟩ := hV
  obtain ⟨𝓑₀, h𝓑₀, rfl⟩ := (isAlmostDisjointAffineBoxFamily_iff_of_mem V u hp 𝓑).mp h𝓑
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
  have hτ_inj : Injective τ := affineTranslate_injective' V p
  have hsUnion_pre : τ ⁻¹' (⋃₀ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀)) = ⋃₀ 𝓑₀ := by
    have hsU : ⋃₀ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀) = τ '' (⋃₀ 𝓑₀) := by
      rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion]
    rw [hsU, preimage_image_eq _ hτ_inj]
  let e : 𝓑₀ ≃ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀) :=
    Equiv.Set.image (fun B₀ : Set V.direction ↦ τ '' B₀) 𝓑₀ (image_injective.mpr hτ_inj)
  rw [affineVol_eq_volume_preimage V hp, hsUnion_pre,
    volume_sUnion_of_isAlmostDisjointBoxFamily u h𝓑₀, ← e.tsum_eq]
  refine tsum_congr fun b₀ ↦ ?_
  rw [affineVol_eq_volume_preimage V hp]
  change volume b₀.1 = volume (τ ⁻¹' (τ '' b₀.1))
  rw [preimage_image_eq _ hτ_inj]

/-- **Section 5, Step 2 (Product Formula for unions of almost-disjoint affine `u`-box families)**:
for parallel or identical `k`-dimensional affine subspaces `V` and `W` of `EuclideanSpace ℝ (Fin n)`
and almost-disjoint countable collections `𝓑` of `uV`-boxes in `V` and `𝓒` of `uW`-boxes in `W`,
the Product Formula for Volume holds for `⋃₀ 𝓑` and `⋃₀ 𝓒`. -/
theorem product_formula_isAlmostDisjointAffineBoxFamily {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (uV : OrthonormalBasis (Fin k) ℝ V.direction)
    (uW : OrthonormalBasis (Fin k) ℝ W.direction)
    {𝓑 𝓒 : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (h𝓑 : IsAlmostDisjointAffineBoxFamily V uV 𝓑)
    (h𝓒 : IsAlmostDisjointAffineBoxFamily W uW 𝓒) :
    affineVol V (⋃₀ 𝓑) * affineVol W (⋃₀ 𝓒) =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓑)) *
          (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓒)) := by
  have h𝓑_box : ∀ B ∈ 𝓑, IsAffineUBox V uV B := h𝓑.2.1
  have h𝓒_box : ∀ C ∈ 𝓒, IsAffineUBox W uW C := h𝓒.2.1
  rw [affineVol_sUnion_isAlmostDisjointAffineBoxFamily V hV uV h𝓑,
    affineVol_sUnion_isAlmostDisjointAffineBoxFamily W hW uW h𝓒]
  have hLHS : (∑' B : 𝓑, affineVol V B.1) * (∑' C : 𝓒, affineVol W C.1) =
      ∑' B : 𝓑, ∑' C : 𝓒, affineVol V B.1 * affineVol W C.1 := by
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun B ↦ ?_
    rw [← ENNReal.tsum_mul_left]
  rw [hLHS]
  have hterm : ∀ (B : 𝓑) (C : 𝓒),
      affineVol V B.1 * affineVol W C.1 =
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)) (coordProj J '' B.1) *
            (volume : Measure (coordSubspace J)) (coordProj J '' C.1) :=
    fun B C ↦ product_formula_affine_uBox hpar uV uW (h𝓑_box B.1 B.2) (h𝓒_box C.1 C.2)
  simp_rw [hterm]
  have hswapC : ∀ B : 𝓑,
      (∑' C : 𝓒, ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' B.1) *
          (volume : Measure (coordSubspace J)) (coordProj J '' C.1)) =
      ∑ J : Set.powersetCard (Fin n) k,
        ∑' C : 𝓒,
          (volume : Measure (coordSubspace J)) (coordProj J '' B.1) *
            (volume : Measure (coordSubspace J)) (coordProj J '' C.1) :=
    fun B ↦ Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable
  simp_rw [hswapC]
  rw [Summable.tsum_finsetSum fun _ _ ↦ CompleteLattice.summable]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [volume_linearMap_sUnion_affineBoxFamily V hV uV (coordSubspaceBasis J) (coordProj J) h𝓑,
    volume_linearMap_sUnion_affineBoxFamily W hW uW (coordSubspaceBasis J) (coordProj J) h𝓒,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun B ↦ ?_
  rw [← ENNReal.tsum_mul_left]

/-- Real-valued version of `product_formula_isAlmostDisjointAffineBoxFamily` for finite-measure
unions of almost-disjoint affine `u`-box families. -/
theorem product_formula_isAlmostDisjointAffineBoxFamily_real {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hW : (W : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (uV : OrthonormalBasis (Fin k) ℝ V.direction)
    (uW : OrthonormalBasis (Fin k) ℝ W.direction)
    {𝓑 𝓒 : Set (Set (EuclideanSpace ℝ (Fin n)))}
    (h𝓑 : IsAlmostDisjointAffineBoxFamily V uV 𝓑)
    (h𝓒 : IsAlmostDisjointAffineBoxFamily W uW 𝓒)
    (h𝓑fin : affineVol V (⋃₀ 𝓑) ≠ ⊤) (h𝓒fin : affineVol W (⋃₀ 𝓒) ≠ ⊤) :
    (affineVol V (⋃₀ 𝓑)).toReal * (affineVol W (⋃₀ 𝓒)).toReal =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) *
          (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓒)) := by
  have hJfin : ∀ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓑)) *
        (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓒)) ≠ ⊤ := fun J ↦ by
    have hsubB : ⋃₀ 𝓑 ⊆ (V : Set _) := by
      rintro x ⟨B, hB, hx⟩
      obtain ⟨p, hp, B₀, _, rfl⟩ := h𝓑.2.1 B hB
      obtain ⟨v, _, rfl⟩ := hx
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hp
    have hsubC : ⋃₀ 𝓒 ⊆ (W : Set _) := by
      rintro x ⟨C, hC, hx⟩
      obtain ⟨q, hq, C₀, _, rfl⟩ := h𝓒.2.1 C hC
      obtain ⟨w, _, rfl⟩ := hx
      simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction w.2 hq
    have h1 : (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓑)) ≠ ⊤ := by
      rw [volume_image_linearMap_affine V uV (coordSubspaceBasis J) (coordProj J) hsubB]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h𝓑fin
    have h2 : (volume : Measure (coordSubspace J)) (coordProj J '' (⋃₀ 𝓒)) ≠ ⊤ := by
      rw [volume_image_linearMap_affine W uW (coordSubspaceBasis J) (coordProj J) hsubC]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h𝓒fin
    exact ENNReal.mul_ne_top h1 h2
  have h := congrArg ENNReal.toReal
    (product_formula_isAlmostDisjointAffineBoxFamily hpar hV hW uV uW h𝓑 h𝓒)
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun J _ ↦ hJfin J)] at h
  refine h.trans (Finset.sum_congr rfl fun J _ ↦ ?_)
  rw [ENNReal.toReal_mul]
  rfl

end Step2AlmostDisjointFamilies

/-! ### 5. Step 3: Continuity of `Ψ` and Finite-Measure Product Formula -/

section Step3FiniteMeasure

private noncomputable def projLipConst {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    (J : Set.powersetCard (Fin n) k) : ℝ :=
  |(LinearMap.toMatrix u.toBasis (coordSubspaceBasis J).toBasis
    ((coordProj J).comp V.direction.subtype)).det|

private lemma projLipConst_nonneg {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    (J : Set.powersetCard (Fin n) k) :
    0 ≤ projLipConst V u J :=
  abs_nonneg _

private lemma volume_coordProj_ne_top_of_affineVol_ne_top {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hAsub : A ⊆ (V : Set _)) (hAfin : affineVol V A ≠ ⊤)
    (J : Set.powersetCard (Fin n) k) :
    (volume : Measure (coordSubspace J)) (coordProj J '' A) ≠ ⊤ := by
  rw [volume_image_linearMap_affine V u (coordSubspaceBasis J) (coordProj J) hAsub]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin

private lemma abs_affineVol_toReal_sub_le {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAsub : A ⊆ (V : Set _)) (hBsub : B ⊆ (V : Set _))
    (hAfin : affineVol V A ≠ ⊤) (hBfin : affineVol V B ≠ ⊤) :
    |(affineVol V A).toReal - (affineVol V B).toReal| ≤
      (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A B).toReal := by
  rw [affineVol_eq_euclideanHausdorffMeasure V hAsub,
    affineVol_eq_euclideanHausdorffMeasure V hBsub]
  rw [affineVol_eq_euclideanHausdorffMeasure V hAsub] at hAfin
  rw [affineVol_eq_euclideanHausdorffMeasure V hBsub] at hBfin
  exact abs_measureReal_sub_le_symmDiff (μHE[Module.finrank ℝ V.direction]) hAfin hBfin

private lemma abs_volumeReal_coordProj_sub_le {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    (J : Set.powersetCard (Fin n) k) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hAsub : A ⊆ (V : Set _)) (hBsub : B ⊆ (V : Set _))
    (hAfin : affineVol V A ≠ ⊤) (hBfin : affineVol V B ≠ ⊤) :
    |(volume : Measure (coordSubspace J)).real (coordProj J '' A) -
        (volume : Measure (coordSubspace J)).real (coordProj J '' B)| ≤
      projLipConst V u J * (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A B).toReal := by
  have h1 : (volume : Measure (coordSubspace J)) (coordProj J '' A) ≠ ⊤ :=
    volume_coordProj_ne_top_of_affineVol_ne_top V u hAsub hAfin J
  have h2 : (volume : Measure (coordSubspace J)) (coordProj J '' B) ≠ ⊤ :=
    volume_coordProj_ne_top_of_affineVol_ne_top V u hBsub hBfin J
  have hle := abs_measureReal_sub_le_symmDiff (volume : Measure (coordSubspace J)) h1 h2
  have hdil := symmDiffEDist_image_linearMap_affine V u (coordSubspaceBasis J) (coordProj J)
    hAsub hBsub
  rw [hdil, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)] at hle
  exact hle

/-- The discrepancy functional `Ψ(A, B)` of Section 5:
`affineVol.toReal V A * affineVol.toReal W B - ∑ J, vol_real(π_J A) * vol_real(π_J B)`. -/
private noncomputable def productDiscrepancy {n k : ℕ}
    (V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (A B : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (affineVol V A).toReal * (affineVol W B).toReal -
    ∑ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)).real (coordProj J '' A) *
        (volume : Measure (coordSubspace J)).real (coordProj J '' B)

private lemma abs_productDiscrepancy_sub_le {n k : ℕ}
    (V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (uV : OrthonormalBasis (Fin k) ℝ V.direction)
    (uW : OrthonormalBasis (Fin k) ℝ W.direction)
    {A A' B B' : Set (EuclideanSpace ℝ (Fin n))}
    (hAsub : A ⊆ (V : Set _)) (hA'sub : A' ⊆ (V : Set _))
    (hBsub : B ⊆ (W : Set _)) (hB'sub : B' ⊆ (W : Set _))
    (hAfin : affineVol V A ≠ ⊤) (hA'fin : affineVol V A' ≠ ⊤)
    (hBfin : affineVol W B ≠ ⊤) (hB'fin : affineVol W B' ≠ ⊤) :
    |productDiscrepancy (k := k) V W A B - productDiscrepancy (k := k) V W A' B'| ≤
      ((affineVol W B).toReal +
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
        (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A A').toReal +
      ((affineVol V A').toReal +
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') * projLipConst W uW J) *
        (symmDiffEDist (μHE[Module.finrank ℝ W.direction]) B B').toReal := by
  let dA : ℝ := (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A A').toReal
  let dB : ℝ := (symmDiffEDist (μHE[Module.finrank ℝ W.direction]) B B').toReal
  have hmain :
      |(affineVol V A).toReal * (affineVol W B).toReal -
        (affineVol V A').toReal * (affineVol W B').toReal| ≤
        (affineVol W B).toReal * dA + (affineVol V A').toReal * dB := by
    have hsplit : (affineVol V A).toReal * (affineVol W B).toReal -
        (affineVol V A').toReal * (affineVol W B').toReal =
        ((affineVol V A).toReal - (affineVol V A').toReal) * (affineVol W B).toReal +
          (affineVol V A').toReal * ((affineVol W B).toReal - (affineVol W B').toReal) := by ring
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (affineVol W B).toReal),
      abs_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ (affineVol V A').toReal)]
    have h1 := mul_le_mul_of_nonneg_right
      (abs_affineVol_toReal_sub_le V hAsub hA'sub hAfin hA'fin)
      (ENNReal.toReal_nonneg : 0 ≤ (affineVol W B).toReal)
    have h2 := mul_le_mul_of_nonneg_left
      (abs_affineVol_toReal_sub_le W hBsub hB'sub hBfin hB'fin)
      (ENNReal.toReal_nonneg : 0 ≤ (affineVol V A').toReal)
    linarith
  have hsum :
      |∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A) *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) -
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B')| ≤
        (∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
          dA +
        (∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') * projLipConst W uW J) *
          dB := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ J : Set.powersetCard (Fin n) k,
        |(volume : Measure (coordSubspace J)).real (coordProj J '' A) *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) -
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B')| ≤
          ((volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
            dA +
          ((volume : Measure (coordSubspace J)).real (coordProj J '' A') * projLipConst W uW J) *
            dB := fun J ↦ by
      have hsplit :
          (volume : Measure (coordSubspace J)).real (coordProj J '' A) *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) -
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B') =
          ((volume : Measure (coordSubspace J)).real (coordProj J '' A) -
            (volume : Measure (coordSubspace J)).real (coordProj J '' A')) *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) +
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
            ((volume : Measure (coordSubspace J)).real (coordProj J '' B) -
            (volume : Measure (coordSubspace J)).real (coordProj J '' B')) := by ring
      rw [hsplit]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg MeasureTheory.measureReal_nonneg,
        abs_of_nonneg MeasureTheory.measureReal_nonneg]
      have h1 := mul_le_mul_of_nonneg_right
        (abs_volumeReal_coordProj_sub_le V uV J hAsub hA'sub hAfin hA'fin)
        (MeasureTheory.measureReal_nonneg :
          0 ≤ (volume : Measure (coordSubspace J)).real (coordProj J '' B))
      have h2 := mul_le_mul_of_nonneg_left
        (abs_volumeReal_coordProj_sub_le W uW J hBsub hB'sub hBfin hB'fin)
        (MeasureTheory.measureReal_nonneg :
          0 ≤ (volume : Measure (coordSubspace J)).real (coordProj J '' A'))
      nlinarith
    calc
      ∑ J : Set.powersetCard (Fin n) k,
          |(volume : Measure (coordSubspace J)).real (coordProj J '' A) *
              (volume : Measure (coordSubspace J)).real (coordProj J '' B) -
            (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
              (volume : Measure (coordSubspace J)).real (coordProj J '' B')|
        ≤ ∑ J : Set.powersetCard (Fin n) k,
            (((volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
              dA +
            ((volume : Measure (coordSubspace J)).real (coordProj J '' A') * projLipConst W uW J) *
              dB) := Finset.sum_le_sum fun J _ ↦ hterm J
      _ = (∑ J : Set.powersetCard (Fin n) k,
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
            dA +
          (∑ J : Set.powersetCard (Fin n) k,
            (volume : Measure (coordSubspace J)).real (coordProj J '' A') * projLipConst W uW J) *
            dB := by
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
  have hdiff : productDiscrepancy (k := k) V W A B - productDiscrepancy (k := k) V W A' B' =
      ((affineVol V A).toReal * (affineVol W B).toReal -
        (affineVol V A').toReal * (affineVol W B').toReal) -
      (∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A) *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) -
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' A') *
            (volume : Measure (coordSubspace J)).real (coordProj J '' B')) := by
    simp only [productDiscrepancy]
    ring
  rw [hdiff]
  refine (abs_sub _ _).trans ?_
  linarith

/-- **Section 5, Step 3 (Product Formula for finite-measure Lebesgue measurable subsets)**:
if `V` and `W` are identical or parallel `k`-dimensional affine subspaces of
`EuclideanSpace ℝ (Fin n)`, and `A` and `B` are finite-measure Lebesgue measurable subsets of `V`
and `W` respectively, then their real volumes satisfy the Product Formula for Volume. -/
theorem product_formula_volume_real {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hk : Module.finrank ℝ V.direction = k)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B)
    (hAfin : affineVol V A ≠ ⊤) (hBfin : affineVol W B ≠ ⊤) :
    (affineVol V A).toReal * (affineVol W B).toReal =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' A) *
          (volume : Measure (coordSubspace J)).real (coordProj J '' B) := by
  have hAsub : A ⊆ (V : Set _) := hA.1
  have hBsub : B ⊆ (W : Set _) := hB.1
  obtain ⟨pV, hpV, _⟩ := hA.2
  obtain ⟨pW, hpW, _⟩ := hB.2
  have hVne : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨pV, hpV⟩
  have hWne : (W : Set (EuclideanSpace ℝ (Fin n))).Nonempty := ⟨pW, hpW⟩
  have hdir : V.direction = W.direction := (parallel_iff_direction_eq hVne hWne).mp hpar
  have hkW : Module.finrank ℝ W.direction = k := hdir ▸ hk
  let uV : OrthonormalBasis (Fin k) ℝ V.direction :=
    (stdOrthonormalBasis ℝ V.direction).reindex (finCongr hk)
  let uW : OrthonormalBasis (Fin k) ℝ W.direction :=
    (stdOrthonormalBasis ℝ W.direction).reindex (finCongr hkW)
  suffices hzero : productDiscrepancy (k := k) V W A B = 0 from sub_eq_zero.mp hzero
  refine abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  rw [zero_add]
  let cV : ℝ := (affineVol W B).toReal +
    ∑ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J + 1
  have hcV : 0 < cV := by
    have h1 : 0 ≤ (affineVol W B).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J :=
      Finset.sum_nonneg fun J _ ↦
        mul_nonneg MeasureTheory.measureReal_nonneg (projLipConst_nonneg V uV J)
    linarith
  let δV : ℝ := ε / (2 * cV)
  have hδV : 0 < δV := div_pos hε (by positivity)
  obtain ⟨𝓑, h𝓑, _, hA_lt⟩ := exists_isAlmostDisjointAffineBoxFamily_symmDiff_lt V uV hA
    (ENNReal.ofReal_pos.mpr hδV)
  have h𝓑sub : ⋃₀ 𝓑 ⊆ (V : Set _) := by
    rintro x ⟨B₀, hB₀, hx⟩
    obtain ⟨p, hp, _, _, rfl⟩ := h𝓑.2.1 B₀ hB₀
    obtain ⟨v, _, rfl⟩ := hx
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hp
  have h𝓑_symm_fin : μHE[Module.finrank ℝ V.direction] (A ∆ ⋃₀ 𝓑) ≠ ⊤ :=
    (hA_lt.trans_le le_top).ne
  have h𝓑fin : affineVol V (⋃₀ 𝓑) ≠ ⊤ := by
    rw [affineVol_eq_euclideanHausdorffMeasure V h𝓑sub]
    have hle : μHE[Module.finrank ℝ V.direction] (⋃₀ 𝓑) ≤
        μHE[Module.finrank ℝ V.direction] A + μHE[Module.finrank ℝ V.direction] (A ∆ ⋃₀ 𝓑) := by
      refine (measure_mono (fun x hx ↦ ?_)).trans (measure_union_le A (A ∆ ⋃₀ 𝓑))
      by_cases hxA : x ∈ A
      · exact Or.inl hxA
      · exact Or.inr (Or.inr ⟨hx, hxA⟩)
    rw [affineVol_eq_euclideanHausdorffMeasure V hAsub] at hAfin
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hAfin, h𝓑_symm_fin⟩) hle
  let cW : ℝ := (affineVol V (⋃₀ 𝓑)).toReal +
    ∑ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) * projLipConst W uW J + 1
  have hcW : 0 < cW := by
    have h1 : 0 ≤ (affineVol V (⋃₀ 𝓑)).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) *
          projLipConst W uW J :=
      Finset.sum_nonneg fun J _ ↦
        mul_nonneg MeasureTheory.measureReal_nonneg (projLipConst_nonneg W uW J)
    linarith
  let δW : ℝ := ε / (2 * cW)
  have hδW : 0 < δW := div_pos hε (by positivity)
  obtain ⟨𝓒, h𝓒, _, hB_lt⟩ := exists_isAlmostDisjointAffineBoxFamily_symmDiff_lt W uW hB
    (ENNReal.ofReal_pos.mpr hδW)
  have h𝓒sub : ⋃₀ 𝓒 ⊆ (W : Set _) := by
    rintro x ⟨C₀, hC₀, hx⟩
    obtain ⟨q, hq, _, _, rfl⟩ := h𝓒.2.1 C₀ hC₀
    obtain ⟨w, _, rfl⟩ := hx
    simpa [vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction w.2 hq
  have h𝓒_symm_fin : μHE[Module.finrank ℝ W.direction] (B ∆ ⋃₀ 𝓒) ≠ ⊤ :=
    (hB_lt.trans_le le_top).ne
  have h𝓒fin : affineVol W (⋃₀ 𝓒) ≠ ⊤ := by
    rw [affineVol_eq_euclideanHausdorffMeasure W h𝓒sub]
    have hle : μHE[Module.finrank ℝ W.direction] (⋃₀ 𝓒) ≤
        μHE[Module.finrank ℝ W.direction] B + μHE[Module.finrank ℝ W.direction] (B ∆ ⋃₀ 𝓒) := by
      refine (measure_mono (fun x hx ↦ ?_)).trans (measure_union_le B (B ∆ ⋃₀ 𝓒))
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr (Or.inr ⟨hx, hxB⟩)
    rw [affineVol_eq_euclideanHausdorffMeasure W hBsub] at hBfin
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hBfin, h𝓒_symm_fin⟩) hle
  have hzero_box : productDiscrepancy (k := k) V W (⋃₀ 𝓑) (⋃₀ 𝓒) = 0 :=
    sub_eq_zero.mpr
      (product_formula_isAlmostDisjointAffineBoxFamily_real hpar hVne hWne uV uW h𝓑 h𝓒 h𝓑fin h𝓒fin)
  have hbound := abs_productDiscrepancy_sub_le V W uV uW hAsub h𝓑sub hBsub h𝓒sub
    hAfin h𝓑fin hBfin h𝓒fin
  rw [hzero_box, sub_zero] at hbound
  have hdA_lt : (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A (⋃₀ 𝓑)).toReal < δV := by
    rw [symmDiffEDist_def, ← ENNReal.ofReal_toReal h𝓑_symm_fin] at hA_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hδV).mp hA_lt
  have hdB_lt : (symmDiffEDist (μHE[Module.finrank ℝ W.direction]) B (⋃₀ 𝓒)).toReal < δW := by
    rw [symmDiffEDist_def, ← ENNReal.ofReal_toReal h𝓒_symm_fin] at hB_lt
    exact (ENNReal.ofReal_lt_ofReal_iff hδW).mp hB_lt
  have hterm1 : ((affineVol W B).toReal +
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
      (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A (⋃₀ 𝓑)).toReal ≤ ε / 2 := by
    have hcoef_le : (affineVol W B).toReal +
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' B) *
            projLipConst V uV J ≤ cV := by
      dsimp [cV]; linarith
    calc
      ((affineVol W B).toReal +
          ∑ J : Set.powersetCard (Fin n) k,
            (volume : Measure (coordSubspace J)).real (coordProj J '' B) * projLipConst V uV J) *
          (symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A (⋃₀ 𝓑)).toReal
        ≤ cV * δV := mul_le_mul hcoef_le hdA_lt.le ENNReal.toReal_nonneg hcV.le
      _ = ε / 2 := by
          dsimp [δV]
          field_simp [hcV.ne']
  have hterm2 : ((affineVol V (⋃₀ 𝓑)).toReal +
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) *
          projLipConst W uW J) *
      (symmDiffEDist (μHE[Module.finrank ℝ W.direction]) B (⋃₀ 𝓒)).toReal ≤ ε / 2 := by
    have hcoef_le : (affineVol V (⋃₀ 𝓑)).toReal +
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) *
            projLipConst W uW J ≤ cW := by
      dsimp [cW]; linarith
    calc
      ((affineVol V (⋃₀ 𝓑)).toReal +
          ∑ J : Set.powersetCard (Fin n) k,
            (volume : Measure (coordSubspace J)).real (coordProj J '' (⋃₀ 𝓑)) *
              projLipConst W uW J) *
          (symmDiffEDist (μHE[Module.finrank ℝ W.direction]) B (⋃₀ 𝓒)).toReal
        ≤ cW * δW := mul_le_mul hcoef_le hdB_lt.le ENNReal.toReal_nonneg hcW.le
      _ = ε / 2 := by
          dsimp [δW]
          field_simp [hcW.ne']
  linarith

end Step3FiniteMeasure

/-! ### 6. Step 4 & Abstract: Full Product Formula and Pythagorean Theorem for Volume -/

section Step4FullVolume

private lemma isAffineLebesgueMeasurable_inter_ball {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (m : ℕ) :
    IsAffineLebesgueMeasurable V (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) := by
  obtain ⟨hAsub, p, hp, hpA⟩ := hA
  refine (isAffineLebesgueMeasurable_iff_of_mem V hp _).mpr ⟨inter_subset_left.trans hAsub, ?_⟩
  rw [preimage_inter]
  have hball : MeasurableSet
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹'
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) :=
    Metric.isOpen_ball.preimage (continuous_subtype_val.add continuous_const) |>.measurableSet
  exact hpA.inter hball.nullMeasurableSet

private lemma affineVol_inter_ball_ne_top {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    (A : Set (EuclideanSpace ℝ (Fin n))) (m : ℕ) :
    affineVol V (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) ≠ ⊤ := by
  rw [affineVol_eq_volume_preimage V hp]
  have hpre : ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹'
      (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m)) ⊆
      Metric.ball (0 : V.direction) (m + ‖p‖) := by
    intro v hv
    rw [mem_preimage, mem_inter_iff, Metric.mem_ball, dist_zero_right] at hv
    rw [Metric.mem_ball, dist_zero_right]
    have hnorm : ‖(v : EuclideanSpace ℝ (Fin n))‖ ≤
        ‖(v : EuclideanSpace ℝ (Fin n)) + p‖ + ‖p‖ := by
      have hsub : (v : EuclideanSpace ℝ (Fin n)) =
          ((v : EuclideanSpace ℝ (Fin n)) + p) - p := by abel
      calc
        ‖(v : EuclideanSpace ℝ (Fin n))‖ = ‖((v : EuclideanSpace ℝ (Fin n)) + p) - p‖ :=
          congrArg norm hsub
        _ ≤ ‖(v : EuclideanSpace ℝ (Fin n)) + p‖ + ‖p‖ := norm_sub_le _ _
    change ‖(v : EuclideanSpace ℝ (Fin n))‖ < m + ‖p‖
    linarith [hv.2]
  exact ((measure_mono hpre).trans_lt measure_ball_lt_top).ne

private lemma product_formula_volume_of_finite {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hk : Module.finrank ℝ V.direction = k)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B)
    (hAfin : affineVol V A ≠ ⊤) (hBfin : affineVol W B ≠ ⊤) :
    affineVol V A * affineVol W B =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' A) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B) := by
  obtain ⟨pV, hpV, _⟩ := hA.2
  obtain ⟨pW, hpW, _⟩ := hB.2
  have hdir : V.direction = W.direction :=
    (parallel_iff_direction_eq ⟨pV, hpV⟩ ⟨pW, hpW⟩).mp hpar
  have hkW : Module.finrank ℝ W.direction = k := hdir ▸ hk
  let uV : OrthonormalBasis (Fin k) ℝ V.direction :=
    (stdOrthonormalBasis ℝ V.direction).reindex (finCongr hk)
  let uW : OrthonormalBasis (Fin k) ℝ W.direction :=
    (stdOrthonormalBasis ℝ W.direction).reindex (finCongr hkW)
  have hJfin : ∀ J : Set.powersetCard (Fin n) k,
      (volume : Measure (coordSubspace J)) (coordProj J '' A) *
        (volume : Measure (coordSubspace J)) (coordProj J '' B) ≠ ⊤ := fun J ↦
    ENNReal.mul_ne_top
      (volume_coordProj_ne_top_of_affineVol_ne_top V uV hA.1 hAfin J)
      (volume_coordProj_ne_top_of_affineVol_ne_top W uW hB.1 hBfin J)
  have hreal := congrArg ENNReal.ofReal (product_formula_volume_real hpar hk hA hB hAfin hBfin)
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hAfin, ENNReal.ofReal_toReal hBfin,
    ENNReal.ofReal_sum_of_nonneg (fun J _ ↦
      mul_nonneg MeasureTheory.measureReal_nonneg MeasureTheory.measureReal_nonneg)] at hreal
  refine hreal.trans (Finset.sum_congr rfl fun J _ ↦ ?_)
  rw [ENNReal.ofReal_mul MeasureTheory.measureReal_nonneg,
    MeasureTheory.ofReal_measureReal
      (volume_coordProj_ne_top_of_affineVol_ne_top V uV hA.1 hAfin J),
    MeasureTheory.ofReal_measureReal
      (volume_coordProj_ne_top_of_affineVol_ne_top W uW hB.1 hBfin J)]

private lemma monotone_affineVol_inter_ball {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Monotone fun m : ℕ ↦ affineVol V (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) := by
  intro m₁ m₂ hm
  exact measure_mono (inter_subset_inter_left _
    (inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr hm))))

private lemma iSup_affineVol_inter_ball {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (⨆ m : ℕ, affineVol V (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m)) = affineVol V A := by
  have hunion : (⋃ m : ℕ, (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) ∩ (V : Set _)) =
      A ∩ (V : Set _) := by
    rw [← iUnion_inter]
    congr 1
    rw [← inter_iUnion, Metric.iUnion_ball_nat (0 : EuclideanSpace ℝ (Fin n)), inter_univ]
  have hmono : Monotone fun m : ℕ ↦
      (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) ∩ (V : Set _) := fun m₁ m₂ hm ↦
    inter_subset_inter_left _ (inter_subset_inter_right _
      (Metric.ball_subset_ball (Nat.cast_le.mpr hm)))
  have hmeas :=
    Monotone.measure_iUnion (μ := (μHE[Module.finrank ℝ V.direction] : Measure _)) hmono
  rw [hunion] at hmeas
  simp_rw [affineVol_def]
  exact hmeas.symm

private lemma monotone_volume_coordProj_inter_ball {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    Monotone fun m : ℕ ↦
      (volume : Measure (coordSubspace J))
        (coordProj J '' (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m)) := by
  intro m₁ m₂ hm
  exact measure_mono (image_mono (inter_subset_inter_right _
    (Metric.ball_subset_ball (Nat.cast_le.mpr hm))))

private lemma iSup_volume_coordProj_inter_ball {n k : ℕ}
    (J : Set.powersetCard (Fin n) k) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (⨆ m : ℕ, (volume : Measure (coordSubspace J))
        (coordProj J '' (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m))) =
      (volume : Measure (coordSubspace J)) (coordProj J '' A) := by
  have hunion : (⋃ m : ℕ, coordProj J '' (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m)) =
      coordProj J '' A := by
    rw [← image_iUnion, ← inter_iUnion, Metric.iUnion_ball_nat (0 : EuclideanSpace ℝ (Fin n)),
      inter_univ]
  have hmono : Monotone fun m : ℕ ↦
      coordProj J '' (A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m) := fun m₁ m₂ hm ↦
    image_mono (inter_subset_inter_right _ (Metric.ball_subset_ball (Nat.cast_le.mpr hm)))
  have hmeas := Monotone.measure_iUnion (μ := (volume : Measure (coordSubspace J))) hmono
  rw [hunion] at hmeas
  exact hmeas.symm

/-- **The Product Formula for Volume** (Abstract & Section 5, `ℝ≥0∞`-valued intrinsic affine
volume): for any two identical or parallel `k`-dimensional affine subspaces `V` and `W` of
`EuclideanSpace ℝ (Fin n)` and any Lebesgue measurable subsets `A ⊆ V` and `B ⊆ W`,
`affineVol V A * affineVol W B = ∑ J, volume (coordProj J '' A) * volume (coordProj J '' B)`. -/
theorem product_formula_volume {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hk : Module.finrank ℝ V.direction = k)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B) :
    affineVol V A * affineVol W B =
      ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' A) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B) := by
  obtain ⟨pV, hpV, _⟩ := hA.2
  obtain ⟨pW, hpW, _⟩ := hB.2
  let A_m : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    A ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m
  let B_m : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    B ∩ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) m
  have hstep : ∀ m l : ℕ,
      affineVol V (A_m m) * affineVol W (B_m l) =
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)) (coordProj J '' A_m m) *
            (volume : Measure (coordSubspace J)) (coordProj J '' B_m l) := fun m l ↦
    product_formula_volume_of_finite hpar hk
      (isAffineLebesgueMeasurable_inter_ball hA m)
      (isAffineLebesgueMeasurable_inter_ball hB l)
      (affineVol_inter_ball_ne_top hpV A m)
      (affineVol_inter_ball_ne_top hpW B l)
  have hdiag : ∀ m : ℕ,
      affineVol V (A_m m) * affineVol W (B_m m) =
        ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)) (coordProj J '' A_m m) *
            (volume : Measure (coordSubspace J)) (coordProj J '' B_m m) := fun m ↦ hstep m m
  have hLHS : affineVol V A * affineVol W B =
      ⨆ m : ℕ, affineVol V (A_m m) * affineVol W (B_m m) := by
    rw [← iSup_affineVol_inter_ball V A, ← iSup_affineVol_inter_ball W B, ENNReal.iSup_mul]
    simp_rw [ENNReal.mul_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun m ↦ iSup_le fun l ↦ ?_
      refine le_iSup_of_le (max m l) ?_
      exact mul_le_mul'
        (monotone_affineVol_inter_ball V A (le_max_left m l))
        (monotone_affineVol_inter_ball W B (le_max_right m l))
    · exact iSup_le fun m ↦ le_iSup_of_le m (le_iSup_of_le m le_rfl)
  have hRHS : (∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' A) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B)) =
      ⨆ m : ℕ, ∑ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' A_m m) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B_m m) := by
    have hterm : ∀ J : Set.powersetCard (Fin n) k,
        (volume : Measure (coordSubspace J)) (coordProj J '' A) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B) =
        ⨆ m : ℕ, (volume : Measure (coordSubspace J)) (coordProj J '' A_m m) *
          (volume : Measure (coordSubspace J)) (coordProj J '' B_m m) := fun J ↦ by
      rw [← iSup_volume_coordProj_inter_ball J A, ← iSup_volume_coordProj_inter_ball J B,
        ENNReal.iSup_mul]
      simp_rw [ENNReal.mul_iSup]
      refine le_antisymm ?_ ?_
      · refine iSup_le fun m ↦ iSup_le fun l ↦ ?_
        refine le_iSup_of_le (max m l) ?_
        exact mul_le_mul'
          (monotone_volume_coordProj_inter_ball J A (le_max_left m l))
          (monotone_volume_coordProj_inter_ball J B (le_max_right m l))
      · exact iSup_le fun m ↦ le_iSup_of_le m (le_iSup_of_le m le_rfl)
    simp_rw [hterm]
    refine ENNReal.finsetSum_iSup fun m l ↦ ⟨max m l, fun J ↦ ⟨?_, ?_⟩⟩
    · exact mul_le_mul'
        (monotone_volume_coordProj_inter_ball J A (le_max_left m l))
        (monotone_volume_coordProj_inter_ball J B (le_max_left m l))
    · exact mul_le_mul'
        (monotone_volume_coordProj_inter_ball J A (le_max_right m l))
        (monotone_volume_coordProj_inter_ball J B (le_max_right m l))
  rw [hLHS, hRHS]
  exact iSup_congr hdiag

/-- **The Product Formula for Volume (intrinsic affine volume on coordinate subspaces)**:
equivalent formulation of `product_formula_volume` with the projections measured via `affineVol`
on `(coordSubspace J).toAffineSubspace` under `coordProjAmbient J`. -/
theorem product_formula_volume_ambient {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hk : Module.finrank ℝ V.direction = k)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B) :
    affineVol V A * affineVol W B =
      ∑ J : Set.powersetCard (Fin n) k,
        affineVol (coordSubspace J).toAffineSubspace (coordProjAmbient J '' A) *
          affineVol (coordSubspace J).toAffineSubspace (coordProjAmbient J '' B) := by
  rw [product_formula_volume hpar hk hA hB]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  rw [volume_coordProj_eq_affineVol_coordProjAmbient J A,
    volume_coordProj_eq_affineVol_coordProjAmbient J B]

/-- **The Product Formula for Volume (`k`-dimensional Euclidean Hausdorff measure)**:
ambient `μHE[k]` formulation of `product_formula_volume` for Lebesgue measurable subsets `A ⊆ V`
and `B ⊆ W` of parallel or identical `k`-dimensional affine subspaces of `EuclideanSpace ℝ (Fin n)`.
-/
theorem product_formula_volume_euclideanHausdorff {n k : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hk : Module.finrank ℝ V.direction = k)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B) :
    μHE[k] A * μHE[k] B =
      ∑ J : Set.powersetCard (Fin n) k,
        μHE[k] (coordProjAmbient J '' A) * μHE[k] (coordProjAmbient J '' B) := by
  obtain ⟨pV, hpV, _⟩ := hA.2
  obtain ⟨pW, hpW, _⟩ := hB.2
  have hdir : V.direction = W.direction :=
    (parallel_iff_direction_eq ⟨pV, hpV⟩ ⟨pW, hpW⟩).mp hpar
  have hkW : Module.finrank ℝ W.direction = k := hdir ▸ hk
  have hAvol := affineVol_eq_euclideanHausdorffMeasure V hA.1
  rw [hk] at hAvol
  have hBvol := affineVol_eq_euclideanHausdorffMeasure W hB.1
  rw [hkW] at hBvol
  calc
    μHE[k] A * μHE[k] B = affineVol V A * affineVol W B := by
      rw [hAvol, hBvol]
    _ = ∑ J : Set.powersetCard (Fin n) k,
          (volume : Measure (coordSubspace J)) (coordProj J '' A) *
            (volume : Measure (coordSubspace J)) (coordProj J '' B) :=
        product_formula_volume hpar hk hA hB
    _ = ∑ J : Set.powersetCard (Fin n) k,
          μHE[k] (coordProjAmbient J '' A) * μHE[k] (coordProjAmbient J '' B) := by
        refine Finset.sum_congr rfl fun J _ ↦ ?_
        rw [euclideanHausdorffMeasure_coordProjAmbient_eq_volume J A,
          euclideanHausdorffMeasure_coordProjAmbient_eq_volume J B]

/-- **The Pythagorean Theorem for Volume** (`ℝ≥0∞`-valued intrinsic affine volume): for any
Lebesgue measurable subset `A` of a `k`-dimensional affine subspace `V` of
`EuclideanSpace ℝ (Fin n)`,
`(affineVol V A) ^ 2 = ∑ J, ((volume : Measure (coordSubspace J)) (coordProj J '' A)) ^ 2`. -/
theorem pythagorean_theorem_volume {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A) :
    (affineVol V A) ^ 2 =
      ∑ J : Set.powersetCard (Fin n) k,
        ((volume : Measure (coordSubspace J)) (coordProj J '' A)) ^ 2 := by
  have hpar : V ∥ V := AffineSubspace.Parallel.refl V
  simpa only [sq] using product_formula_volume hpar hk hA hA

/-- **The Pythagorean Theorem for Volume (intrinsic affine volume on coordinate subspaces)**:
ambient projection formulation of `pythagorean_theorem_volume`. -/
theorem pythagorean_theorem_volume_ambient {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A) :
    (affineVol V A) ^ 2 =
      ∑ J : Set.powersetCard (Fin n) k,
        (affineVol (coordSubspace J).toAffineSubspace (coordProjAmbient J '' A)) ^ 2 := by
  have hpar : V ∥ V := AffineSubspace.Parallel.refl V
  simpa only [sq] using product_formula_volume_ambient hpar hk hA hA

/-- **The Pythagorean Theorem for Volume (`k`-dimensional Euclidean Hausdorff measure)**:
`(μHE[k] A) ^ 2 = ∑ J, (μHE[k] (coordProjAmbient J '' A)) ^ 2`. -/
theorem pythagorean_theorem_volume_euclideanHausdorff {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A) :
    (μHE[k] A) ^ 2 =
      ∑ J : Set.powersetCard (Fin n) k, (μHE[k] (coordProjAmbient J '' A)) ^ 2 := by
  have hpar : V ∥ V := AffineSubspace.Parallel.refl V
  simpa only [sq] using product_formula_volume_euclideanHausdorff hpar hk hA hA

/-- **The Pythagorean Theorem for Volume (real-valued)** for finite-measure Lebesgue measurable
subsets `A` of a `k`-dimensional affine subspace `V` of `EuclideanSpace ℝ (Fin n)`. -/
theorem pythagorean_theorem_volume_real {n k : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hk : Module.finrank ℝ V.direction = k)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A)
    (hAfin : affineVol V A ≠ ⊤) :
    ((affineVol V A).toReal) ^ 2 =
      ∑ J : Set.powersetCard (Fin n) k,
        ((volume : Measure (coordSubspace J)).real (coordProj J '' A)) ^ 2 := by
  have hpar : V ∥ V := AffineSubspace.Parallel.refl V
  simpa only [sq] using product_formula_volume_real hpar hk hA hA hAfin hAfin

end Step4FullVolume

/-! ### 7. Section 1: Product Formula and Pythagorean Theorem for Length -/

section LengthFormulas

/-- **Section 1, Product Formula for Length (`μH[1]`)**: specialization of
`product_formula_volume_euclideanHausdorff` to `k = 1`, summing over `j : Fin n` via
`Set.powersetCard.ofSingleton j` and using `μHE[1] = μH[1]`. -/
theorem product_formula_length_euclideanHausdorff {n : ℕ}
    {V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hpar : V ∥ W)
    (hV : Module.finrank ℝ V.direction = 1)
    {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : IsAffineLebesgueMeasurable V A) (hB : IsAffineLebesgueMeasurable W B) :
    μH[1] A * μH[1] B =
      ∑ j : Fin n,
        μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' A) *
          μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' B) := by
  have h := product_formula_volume_euclideanHausdorff hpar hV hA hB
  simp only [MeasureTheory.Measure.euclideanHausdorffMeasure_one] at h
  rw [h]
  exact (Fintype.sum_equiv (Set.powersetCard.ofSingleton : Fin n ≃ Set.powersetCard (Fin n) 1)
    _ _ fun _ ↦ rfl).symm

/-- **Section 1, Pythagorean Theorem for Length (`μH[1]`)**: specialization of
`pythagorean_theorem_volume_euclideanHausdorff` to `k = 1`. -/
theorem pythagorean_theorem_length_euclideanHausdorff {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} (hV : Module.finrank ℝ V.direction = 1)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A) :
    (μH[1] A) ^ 2 =
      ∑ j : Fin n, (μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' A)) ^ 2 := by
  have hpar : V ∥ V := AffineSubspace.Parallel.refl V
  simpa only [sq] using product_formula_length_euclideanHausdorff hpar hV hA hA

private lemma isAffineLebesgueMeasurable_segment_mk' {n : ℕ}
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin n)) {c : ℝ}
    (hdiff : a₂ - a₁ = c • u) :
    IsAffineLebesgueMeasurable (AffineSubspace.mk' a₁ (ℝ ∙ u)) (segment ℝ a₁ a₂) := by
  let V := AffineSubspace.mk' a₁ (ℝ ∙ u)
  have hsub : segment ℝ a₁ a₂ ⊆ (V : Set _) := by
    rintro x hx
    rw [segment_eq_image_lineMap] at hx
    rcases hx with ⟨t, _, rfl⟩
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, AffineMap.lineMap_apply_module]
    have hlin : (1 - t) • a₁ + t • a₂ - a₁ = (t * c) • u := by
      have h1 : (1 - t) • a₁ + t • a₂ - a₁ = t • (a₂ - a₁) := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [h1, hdiff, smul_smul]
    rw [hlin]
    exact Submodule.smul_mem _ (t * c) (Submodule.subset_span rfl)
  have ha1 : a₁ ∈ V := AffineSubspace.self_mem_mk' a₁ _
  refine (isAffineLebesgueMeasurable_iff_of_mem V ha1 _).mpr ⟨hsub, ?_⟩
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + a₁
  have hcomp : IsCompact (segment ℝ a₁ a₂) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (AffineMap.lineMap_continuous (p := a₁) (q := a₂))
  have hcont : Continuous τ := continuous_subtype_val.add continuous_const
  exact (hcomp.isClosed.preimage hcont).measurableSet.nullMeasurableSet

private lemma hausdorffMeasure_one_coordProjAmbient_segment {n : ℕ}
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ a₁ a₂) =
      edist (coordProjAmbient (Set.powersetCard.ofSingleton j) a₁)
        (coordProjAmbient (Set.powersetCard.ofSingleton j) a₂) := by
  have himg : coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ a₁ a₂ =
      segment ℝ (coordProjAmbient (Set.powersetCard.ofSingleton j) a₁)
        (coordProjAmbient (Set.powersetCard.ofSingleton j) a₂) := by
    simpa using image_segment ℝ
      ((coordProjAmbient (Set.powersetCard.ofSingleton j)).toAffineMap) a₁ a₂
  rw [himg, hausdorffMeasure_segment]

/-- **Section 1, Product Formula for Length on parallel or identical line segments**:
for parallel or identical line segments `segment ℝ a₁ a₂` and `segment ℝ b₁ b₂` in
`EuclideanSpace ℝ (Fin n)`, both the `μH[1]` length identity and the Euclidean `dist` product
formula hold. -/
theorem product_formula_length_segment {n : ℕ}
    {a₁ a₂ b₁ b₂ : EuclideanSpace ℝ (Fin n)}
    (hpar : ∃ u : EuclideanSpace ℝ (Fin n), ∃ c d : ℝ, a₂ - a₁ = c • u ∧ b₂ - b₁ = d • u) :
    μH[1] (segment ℝ a₁ a₂) * μH[1] (segment ℝ b₁ b₂) =
      ∑ j : Fin n,
        μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ a₁ a₂) *
          μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ b₁ b₂) ∧
    dist a₁ a₂ * dist b₁ b₂ =
      ∑ j : Fin n,
        dist (coordProjAmbient (Set.powersetCard.ofSingleton j) a₁)
            (coordProjAmbient (Set.powersetCard.ofSingleton j) a₂) *
          dist (coordProjAmbient (Set.powersetCard.ofSingleton j) b₁)
            (coordProjAmbient (Set.powersetCard.ofSingleton j) b₂) := by
  have hH1 : μH[1] (segment ℝ a₁ a₂) * μH[1] (segment ℝ b₁ b₂) =
      ∑ j : Fin n,
        μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ a₁ a₂) *
          μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ b₁ b₂) := by
    obtain ⟨u, c, d, ha, hb⟩ := hpar
    by_cases hu : u = 0
    · have haeq : a₁ = a₂ := by
        have : a₂ - a₁ = 0 := by rw [ha, hu, smul_zero]
        exact (sub_eq_zero.mp this).symm
      rw [haeq, hausdorffMeasure_segment, edist_self, zero_mul]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hausdorffMeasure_one_coordProjAmbient_segment, edist_self, zero_mul]
    · let V := AffineSubspace.mk' a₁ (ℝ ∙ u)
      let W := AffineSubspace.mk' b₁ (ℝ ∙ u)
      have hVdir : V.direction = ℝ ∙ u := AffineSubspace.direction_mk' a₁ (ℝ ∙ u)
      have hWdir : W.direction = ℝ ∙ u := AffineSubspace.direction_mk' b₁ (ℝ ∙ u)
      have hV1 : Module.finrank ℝ V.direction = 1 := by
        rw [hVdir]
        exact finrank_span_singleton hu
      have hparVW : V ∥ W :=
        (parallel_iff_direction_eq
          ⟨a₁, AffineSubspace.self_mem_mk' a₁ _⟩
          ⟨b₁, AffineSubspace.self_mem_mk' b₁ _⟩).mpr (hVdir.trans hWdir.symm)
      have hA : IsAffineLebesgueMeasurable V (segment ℝ a₁ a₂) :=
        isAffineLebesgueMeasurable_segment_mk' a₁ a₂ u ha
      have hB : IsAffineLebesgueMeasurable W (segment ℝ b₁ b₂) :=
        isAffineLebesgueMeasurable_segment_mk' b₁ b₂ u hb
      exact product_formula_length_euclideanHausdorff hparVW hV1 hA hB
  refine ⟨hH1, ?_⟩
  have hH1' := hH1
  simp_rw [hausdorffMeasure_segment, hausdorffMeasure_one_coordProjAmbient_segment] at hH1'
  have hreal := congrArg ENNReal.toReal hH1'
  rw [ENNReal.toReal_mul, edist_dist, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg,
    ENNReal.toReal_sum (fun j _ ↦ ENNReal.mul_ne_top (edist_ne_top _ _) (edist_ne_top _ _))]
    at hreal
  refine hreal.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [ENNReal.toReal_mul, edist_dist, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg, ENNReal.toReal_ofReal dist_nonneg]

/-- **Section 1, Pythagorean Theorem for Length on a line segment**:
for any line segment `segment ℝ a₁ a₂` in `EuclideanSpace ℝ (Fin n)`, both the `μH[1]` length
identity and the Euclidean `dist` squared identity hold. -/
theorem pythagorean_theorem_length_segment {n : ℕ}
    (a₁ a₂ : EuclideanSpace ℝ (Fin n)) :
    (μH[1] (segment ℝ a₁ a₂)) ^ 2 =
      ∑ j : Fin n,
        (μH[1] (coordProjAmbient (Set.powersetCard.ofSingleton j) '' segment ℝ a₁ a₂)) ^ 2 ∧
    (dist a₁ a₂) ^ 2 =
      ∑ j : Fin n,
        (dist (coordProjAmbient (Set.powersetCard.ofSingleton j) a₁)
          (coordProjAmbient (Set.powersetCard.ofSingleton j) a₂)) ^ 2 := by
  have hpar : ∃ u : EuclideanSpace ℝ (Fin n), ∃ c d : ℝ,
      a₂ - a₁ = c • u ∧ a₂ - a₁ = d • u := ⟨a₂ - a₁, 1, 1, (one_smul ℝ _).symm, (one_smul ℝ _).symm⟩
  simpa only [sq] using product_formula_length_segment hpar

end LengthFormulas

/-! ### 8. Non-Degenerate Joint-Hypothesis Witness -/

section NondegenerateWitness

/-- Unconditional non-degenerate joint-hypothesis witness for the Product Formula for Volume on two
distinct strictly parallel 2-dimensional affine planes in `EuclideanSpace ℝ (Fin 3)` carrying
non-degenerate 2-dimensional parallelepipeds of strictly positive finite intrinsic affine volume. -/
theorem exists_nondegenerate_product_formula_witness :
    ∃ (V W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)))
      (A B : Set (EuclideanSpace ℝ (Fin 3))),
      V ≠ W ∧ V ∥ W ∧ Module.finrank ℝ V.direction = 2 ∧
      IsAffineLebesgueMeasurable V A ∧ IsAffineLebesgueMeasurable W B ∧
      0 < affineVol V A ∧ affineVol V A ≠ ⊤ ∧
      0 < affineVol W B ∧ affineVol W B ≠ ⊤ := by
  let v₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 1, 0]
  let v₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(0 : ℝ), 1, 1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![v₁, v₂]
  let q : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), 0, 0]
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : c 0 = 0 := by
      simpa [v, v₁, v₂, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hc
    have h1 : c 1 = 0 := by
      simpa [v, v₁, v₂, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hc
    intro i; fin_cases i <;> assumption
  let V₀ : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := Submodule.span ℝ (Set.range v)
  let V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) := V₀.toAffineSubspace
  let W : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 3)) :=
    V.map (AffineEquiv.vaddConst ℝ q).toAffineMap
  have hV₀_rank : Module.finrank ℝ V₀ = 2 := by simpa [V₀] using finrank_span_eq_card hv_li
  have hV_rank : Module.finrank ℝ V.direction = 2 := by
    rw [Submodule.toAffineSubspace_direction]; exact hV₀_rank
  have hq_not_V₀ : q ∉ V₀ := by
    intro hq
    rw [Submodule.mem_span_range_iff_exists_fun] at hq
    obtain ⟨c, hc⟩ := hq
    have h0 : c 0 = 1 := by
      simpa [v, v₁, v₂, q, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 0) hc
    have h1 : c 0 + c 1 = 0 := by
      simpa [v, v₁, v₂, q, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 1) hc
    have h2 : c 1 = 0 := by
      simpa [v, v₁, v₂, q, Fin.sum_univ_two] using
        congrArg (fun z : EuclideanSpace ℝ (Fin 3) ↦ z 2) hc
    linarith
  have hqW : q ∈ W := by
    change q ∈ (W : Set _)
    rw [AffineSubspace.coe_map]
    exact ⟨0, by rw [Submodule.coe_toAffineSubspace]; exact V₀.zero_mem, zero_add q⟩
  have hVW_ne : V ≠ W := fun h ↦ hq_not_V₀ (by simpa [V] using (h ▸ hqW : q ∈ V))
  have hVW_par : V ∥ W := ⟨q, congrArg (V.map ·) (AffineMap.ext fun z ↦ add_comm z q)⟩
  let x : Fin 2 → V₀ := fun i ↦ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩
  let A : Set (EuclideanSpace ℝ (Fin 3)) := parallelepiped v
  let B : Set (EuclideanSpace ℝ (Fin 3)) := (fun z ↦ z + q) '' A
  have hA_eq : V₀.subtype '' parallelepiped x = A := image_parallelepiped V₀.subtype x
  have hA_sub : A ⊆ (V : Set _) := by
    rw [← hA_eq, Submodule.coe_toAffineSubspace]; rintro _ ⟨y, _, rfl⟩; exact y.2
  have h0V : (0 : EuclideanSpace ℝ (Fin 3)) ∈ V := by
    rw [Submodule.mem_toAffineSubspace]; exact V₀.zero_mem
  have hA_meas : IsAffineLebesgueMeasurable V A := by
    refine (isAffineLebesgueMeasurable_iff_of_mem V h0V A).mpr ⟨hA_sub, ?_⟩
    let e : V.direction ≃ₗᵢ[ℝ] V₀ :=
      LinearIsometryEquiv.ofEq _ _ (Submodule.toAffineSubspace_direction V₀)
    have hpre : ((fun w : V.direction ↦ (w : EuclideanSpace ℝ (Fin 3)) + 0) ⁻¹' A) =
        e ⁻¹' parallelepiped x := by
      ext w; rw [mem_preimage, mem_preimage, ← hA_eq]
      have hval : (w : EuclideanSpace ℝ (Fin 3)) + 0 =
          ((e w : V₀) : EuclideanSpace ℝ (Fin 3)) := by simp [e]
      rw [hval]; exact Subtype.val_injective.mem_set_image
    rw [hpre]
    exact (nullMeasurableSet_parallelepiped x).preimage e.measurePreserving.quasiMeasurePreserving
  have hB_meas : IsAffineLebesgueMeasurable W B := by
    refine (isAffineLebesgueMeasurable_iff_of_mem W hqW B).mpr ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      rw [AffineSubspace.coe_map]; exact ⟨z, hA_sub hz, rfl⟩
    · have hdir : W.direction = V.direction := by
        rw [AffineSubspace.map_direction]; simp [AffineEquiv.vaddConst]
      let e : W.direction ≃ₗᵢ[ℝ] V.direction := LinearIsometryEquiv.ofEq _ _ hdir
      have hpre : ((fun w : W.direction ↦ (w : EuclideanSpace ℝ (Fin 3)) + q) ⁻¹' B) =
          e ⁻¹' ((fun w : V.direction ↦ (w : EuclideanSpace ℝ (Fin 3)) + 0) ⁻¹' A) := by
        ext w; simp only [B, mem_preimage, add_zero]
        exact ⟨fun ⟨z, hz, hzq⟩ ↦ (add_right_cancel hzq) ▸ hz, fun hw ↦ ⟨_, hw, rfl⟩⟩
      rw [hpre]
      exact ((isAffineLebesgueMeasurable_iff_of_mem V h0V A).mp hA_meas).2.preimage
        e.measurePreserving.quasiMeasurePreserving
  let u : OrthonormalBasis (Fin 2) ℝ V₀ :=
    (stdOrthonormalBasis ℝ V₀).reindex (finCongr hV₀_rank)
  have hA_vol : affineVol V A = ENNReal.ofReal |(coordMatrixTuple u.toBasis x).det| := by
    simpa [V, A, x] using
      (affineVol_parallelepiped_eq x).trans (volume_parallelepiped_eq_abs_det u x)
  have hx_li : LinearIndependent ℝ x := hv_li.of_comp V₀.subtype
  have hdet_ne : (coordMatrixTuple u.toBasis x).det ≠ 0 := by
    intro hdet
    obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    refine hc0 (funext fun i ↦ Fintype.linearIndependent_iff.mp hx_li c ?_ i)
    calc
      ∑ i : Fin 2, c i • x i =
          ∑ i : Fin 2, c i • ∑ j : Fin 2, coordMatrixTuple u.toBasis x i j • u.toBasis j :=
        Finset.sum_congr rfl fun i _ ↦
          congrArg (c i • ·) (sum_coordMatrixTuple_smul u.toBasis x i).symm
      _ = ∑ j : Fin 2,
            (∑ i : Fin 2, c i * coordMatrixTuple u.toBasis x i j) • u.toBasis j := by
        simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_smul.symm
      _ = 0 := Finset.sum_eq_zero fun j _ ↦ by
        have hj : (Matrix.vecMul c (coordMatrixTuple u.toBasis x)) j = 0 := congrFun hc j
        simpa [Matrix.vecMul, dotProduct] using congrArg (· • u.toBasis j) hj
  have hA_pos : 0 < affineVol V A := by
    rw [hA_vol]; exact ENNReal.ofReal_pos.mpr (abs_pos.mpr hdet_ne)
  have hA_fin : affineVol V A ≠ ⊤ := by rw [hA_vol]; exact ENNReal.ofReal_ne_top
  have hB_vol : affineVol W B = affineVol V A := affineVol_translation_eq V q A
  exact ⟨V, W, A, B, hVW_ne, hVW_par, hV_rank, hA_meas, hB_meas,
    hA_pos, hA_fin, hB_vol ▸ hA_pos, hB_vol ▸ hA_fin⟩

end NondegenerateWitness

end Papers.arxiv_2305_08068

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fredric D. Ancel, "A Pythagorean Theorem for Volume", arXiv:2305.08068,
https://arxiv.org/abs/2305.08068. Original paper copyright (c) 2023 Fredric D. Ancel, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.Analysis.Normed.Affine.MazurUlam
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.EMetricSpace.Weak
public import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube
import TauCeti.MeasureTheory.OuterMeasure.SymmDiff

/-!
# Measure-Theoretic Preliminaries for Volume in Inner Product and Affine Spaces

This module formalizes the measure-theoretic foundations for $k$-dimensional volume on real inner
product spaces and affine subspaces of Euclidean $n$-space, corresponding to Section 3 of
Fredric D. Ancel, *A Pythagorean Theorem for Volume*.

## Main declarations

All declarations live in `namespace Papers.«arxiv-2305.08068»`:

* `IsLebesgueUMeasure`, `exists_isLebesgueUMeasure`, `uniqueness_lebesgueUMeasure`,
  `isLebesgueUMeasure_unique`, `isLebesgueUMeasure_eq_volume`, and
  `nullMeasurableSet_iff_of_isLebesgueUMeasure`: existence and uniqueness of Lebesgue $u$-measure
  on an inner product space $V$.
* `isometry_nullMeasurableSet_and_measure_eq`, `isLebesgueUMeasure_eq_of_orthonormalBasis`,
  `linearMap_nullMeasurableSet_image`, and `volume_image_linearMap_eq_abs_det`: isometry
  invariance, basis independence, and $|\det C_{v, w}(L)|$ scaling under linear maps.
* `symmDiffEDist`, `symmDiffEDist_self`, `symmDiffEDist_comm`, `symmDiffEDist_triangle`,
  `edist_measure_le_symmDiffEDist`, `abs_measureReal_sub_le_symmDiff`,
  `surjective_image_nullMeasurableSet_of_isometry`, `symmDiffEDist_image_isometry`, and
  `symmDiffEDist_image_linearMap`: the symmetric-difference extended pseudometric
  $\rho(A, B) = \mu(A \mathbin{\Delta} B)$ and its continuity, isometry, surjectivity, and
  dilation properties.
* `uBox`, `uBoxInt`, `uBoxVol`, `IsUBox`, `IsAlmostDisjointBoxFamily`,
  `volume_eq_iInf_uBox_cover`, `volume_sUnion_of_isAlmostDisjointBoxFamily`,
  `exists_isAlmostDisjointBoxFamily_sUnion_eq_of_isOpen`, and
  `exists_isAlmostDisjointBoxFamily_symmDiff_lt`: coordinate $u$-boxes, outer measure via $u$-box
  covers, dyadic open-set exhaustion, and density in $\rho$.
* `affineVol`, `IsAffineLebesgueMeasurable`,
  `isAffineLebesgueMeasurable_iff_nullMeasurableSet_euclideanHausdorff`, `IsAffineUBox`,
  `IsAlmostDisjointAffineBoxFamily`, `exists_isAlmostDisjointAffineBoxFamily_symmDiff_lt`,
  `volume_image_linearMap_affine`, `symmDiffEDist_image_linearMap_affine`, and
  `volume_linearMap_sUnion_affineBoxFamily`: intrinsic Lebesgue measure, equivalence with
  Euclidean Hausdorff null-measurability, and almost-disjoint $u$-box approximations on affine
  subspaces of $\mathbb{E}^n$.

## Source correspondence

* Section 3 (`\section{Measure theoretic preliminaries}`, lines 273–626 of `Pythag-volume.tex`):
  Existence Theorem 3.1, Uniqueness Theorem 3.2, Theorem 3.3, Corollary 3.4, Theorem 3.5,
  Corollary 3.6, Theorem 3.7, Lemma 3.8, Lemma 3.9, Theorem 3.10, Corollary 3.10', and
  Proposition 3.11.
-/

@[expose] public section

namespace Papers.arxiv_2305_08068

open Filter Function MeasureTheory MeasureTheory.Measure Metric Module Set
open scoped ENNReal NNReal symmDiff Topology

/-! ### 1. Lebesgue `u`-Measure, Existence, Uniqueness, and Isometry Invariance -/

section LebesgueUMeasureDef

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]

/-- A Borel measure `μ` on a real inner product space `V` with ordered orthonormal basis `u` is a
**$k$-dimensional Lebesgue `u`-measure** if it is translation invariant, regular, and assigns
measure `1` to the unit parallelepiped spanned by `u`. Completion of the domain is represented
canonically via `NullMeasurableSet · μ`. -/
def IsLebesgueUMeasure {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (μ : Measure V) : Prop :=
  μ.IsAddLeftInvariant ∧ μ.Regular ∧ μ (parallelepiped u) = 1

theorem isLebesgueUMeasure_def {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (μ : Measure V) :
    IsLebesgueUMeasure u μ ↔ μ.IsAddLeftInvariant ∧ μ.Regular ∧ μ (parallelepiped u) = 1 := Iff.rfl

@[simp]
theorem isLebesgueUMeasure_iff {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (μ : Measure V) :
    IsLebesgueUMeasure u μ ↔ μ.IsAddLeftInvariant ∧ μ.Regular ∧ μ (parallelepiped u) = 1 := Iff.rfl

private lemma isAddHaarMeasure_of_isLebesgueUMeasure [BorelSpace V] {k : ℕ}
    {u : OrthonormalBasis (Fin k) ℝ V} {μ : Measure V} (hμ : IsLebesgueUMeasure u μ) :
    μ.IsAddHaarMeasure :=
  have hne : μ ≠ 0 := fun h0 ↦ by simp [h0] at hμ
  { toIsFiniteMeasureOnCompacts := hμ.2.1.toIsFiniteMeasureOnCompacts
    toIsAddLeftInvariant := hμ.1
    open_pos := fun U hU hUne ↦
      have := hμ.1; have := hμ.2.1
      (measure_isOpen_pos_of_vaddInvariant_of_ne_zero V hne hU hUne).ne' }

end LebesgueUMeasureDef

section LebesgueUMeasure

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Canonical `volume` on a finite-dimensional real inner product space is a Lebesgue `u`-measure
for every ordered orthonormal basis `u`. -/
theorem isLebesgueUMeasure_volume {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) :
    IsLebesgueUMeasure u (volume : Measure V) :=
  ⟨inferInstance, inferInstance, u.volume_parallelepiped⟩

/-- Existence of a $k$-dimensional Lebesgue `u`-measure on a finite-dimensional real inner product
space `V` with ordered orthonormal basis `u`. -/
theorem exists_isLebesgueUMeasure {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) :
    ∃ μ : Measure V, IsLebesgueUMeasure u μ :=
  ⟨volume, isLebesgueUMeasure_volume u⟩

/-- Uniqueness up to scalar multiple for translation-invariant Borel measures: if `μ` is a
Lebesgue `u`-measure on `V` and `μ'` is a translation-invariant Borel measure on `V` that is finite
on some nonempty open set `U₀`, then either `μ' = 0` or `μ' = κ • μ` for a positive scalar
`κ : ℝ≥0`. -/
theorem uniqueness_lebesgueUMeasure {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    {μ μ' : Measure V} (hμ : IsLebesgueUMeasure u μ) (hμ'inv : μ'.IsAddLeftInvariant)
    (hU₀ : ∃ U₀ : Set V, IsOpen U₀ ∧ U₀.Nonempty ∧ μ' U₀ ≠ ⊤) :
    μ' = 0 ∨ ∃ κ : ℝ≥0, 0 < κ ∧ μ' = (κ : ℝ≥0∞) • μ := by
  have : μ.IsAddHaarMeasure := isAddHaarMeasure_of_isLebesgueUMeasure hμ
  obtain ⟨U₀, hU₀open, hU₀ne, hU₀fin⟩ := hU₀
  have : IsLocallyFiniteMeasure μ' := isLocallyFiniteMeasure_of_vaddInvariant V hU₀open hU₀ne hU₀fin
  have heq : μ' = addHaarScalarFactor μ' μ • μ := isAddLeftInvariant_eq_smul μ' μ
  set κ := addHaarScalarFactor μ' μ
  rcases eq_or_ne κ 0 with hκ | hκ
  · exact Or.inl (by rw [heq, hκ, zero_smul])
  · exact Or.inr ⟨κ, pos_iff_ne_zero.mpr hκ, by rw [heq, ENNReal.smul_def]⟩

/-- Every Lebesgue `u`-measure on `V` coincides with the canonical `volume` measure. -/
theorem isLebesgueUMeasure_eq_volume {k : ℕ} {u : OrthonormalBasis (Fin k) ℝ V} {μ : Measure V}
    (hμ : IsLebesgueUMeasure u μ) : μ = volume := by
  have : μ.IsAddHaarMeasure := isAddHaarMeasure_of_isLebesgueUMeasure hμ
  have hU₀ : ∃ U₀ : Set V, IsOpen U₀ ∧ U₀.Nonempty ∧ μ U₀ ≠ ⊤ :=
    ⟨ball 0 1, isOpen_ball, nonempty_ball.mpr zero_lt_one, measure_ball_lt_top.ne⟩
  rcases uniqueness_lebesgueUMeasure u (isLebesgueUMeasure_volume u) hμ.1 hU₀ with
    h0 | ⟨κ, _, hκeq⟩
  · exact absurd hμ.2.2 (by simp [h0])
  · have hpar := hμ.2.2
    rw [hκeq, smul_apply, u.volume_parallelepiped, smul_eq_mul, mul_one] at hpar
    rw [hκeq, hpar, one_smul]

/-- For a fixed ordered orthonormal basis `u`, there is at most one Lebesgue `u`-measure on `V`. -/
theorem isLebesgueUMeasure_unique {k : ℕ} {u : OrthonormalBasis (Fin k) ℝ V} {μ μ' : Measure V}
    (hμ : IsLebesgueUMeasure u μ) (hμ' : IsLebesgueUMeasure u μ') : μ = μ' :=
  (isLebesgueUMeasure_eq_volume hμ).trans (isLebesgueUMeasure_eq_volume hμ').symm

/-- Any two Lebesgue measures associated with (possibly distinct) ordered orthonormal bases of `V`
have the same completion $\sigma$-algebra of null-measurable subsets. -/
theorem nullMeasurableSet_iff_of_isLebesgueUMeasure {k : ℕ}
    {u u' : OrthonormalBasis (Fin k) ℝ V} {μ μ' : Measure V}
    (hμ : IsLebesgueUMeasure u μ) (hμ' : IsLebesgueUMeasure u' μ') (A : Set V) :
    NullMeasurableSet A μ ↔ NullMeasurableSet A μ' := by
  rw [isLebesgueUMeasure_eq_volume hμ, isLebesgueUMeasure_eq_volume hμ']

private noncomputable def isometryEquivOfSurjective {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] {f : X → Y} (hf : Isometry f) (hsurj : Surjective f) : X ≃ᵢ Y where
  toEquiv := Equiv.ofBijective f ⟨hf.injective, hsurj⟩
  isometry_toFun := hf

private lemma coe_isometryEquivOfSurjective {X Y : Type*} [EMetricSpace X]
    [EMetricSpace Y] {f : X → Y} (hf : Isometry f) (hsurj : Surjective f) :
    ⇑(isometryEquivOfSurjective hf hsurj) = f :=
  funext fun x ↦ Equiv.ofBijective_apply f ⟨hf.injective, hsurj⟩ x

private lemma measurePreserving_isometryEquiv (e : V ≃ᵢ W) :
    MeasurePreserving e volume volume := by
  have hdecomp : (e : V → W) = (fun y : W ↦ y + e 0) ∘ e.toRealLinearIsometryEquiv := by
    ext x; simp
  rw [hdecomp]
  exact (measurePreserving_add_right volume (e 0)).comp
    e.toRealLinearIsometryEquiv.measurePreserving

private lemma volume_image_surjective_isometry {f : V → W} (hf : Isometry f)
    (hsurj : Surjective f) (A : Set V) :
    (volume : Measure W) (f '' A) = (volume : Measure V) A := by
  let e : V ≃ᵢ W := isometryEquivOfSurjective hf hsurj
  have himg : f '' A = e.symm ⁻¹' A :=
    coe_isometryEquivOfSurjective hf hsurj ▸ Equiv.image_eq_preimage_symm e.toEquiv A
  rw [himg]
  exact (measurePreserving_isometryEquiv e.symm).measure_preimage_emb
    e.symm.toHomeomorph.measurableEmbedding A

/-- Surjective isometries between $k$-dimensional real inner product spaces send Lebesgue
measurable subsets to Lebesgue measurable subsets and preserve Lebesgue measure. -/
theorem isometry_nullMeasurableSet_and_measure_eq {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    {μV : Measure V} {μW : Measure W}
    (hμV : IsLebesgueUMeasure v μV) (hμW : IsLebesgueUMeasure w μW)
    {f : V → W} (hf : Isometry f) (hsurj : Surjective f)
    {A : Set V} (hA : NullMeasurableSet A μV) :
    NullMeasurableSet (f '' A) μW ∧ μW (f '' A) = μV A := by
  rw [isLebesgueUMeasure_eq_volume hμV] at hA ⊢
  rw [isLebesgueUMeasure_eq_volume hμW]
  let e : V ≃ᵢ W := isometryEquivOfSurjective hf hsurj
  have himg : f '' A = e.symm ⁻¹' A :=
    coe_isometryEquivOfSurjective hf hsurj ▸ Equiv.image_eq_preimage_symm e.toEquiv A
  exact ⟨himg ▸ hA.preimage (measurePreserving_isometryEquiv e.symm).quasiMeasurePreserving,
    volume_image_surjective_isometry hf hsurj A⟩

/-- Basis independence of $k$-dimensional Lebesgue measure: for any two ordered orthonormal bases
`u` and `u'` of `V`, the corresponding Lebesgue measures coincide. -/
theorem isLebesgueUMeasure_eq_of_orthonormalBasis {k : ℕ}
    (u u' : OrthonormalBasis (Fin k) ℝ V) {μ μ' : Measure V}
    (hμ : IsLebesgueUMeasure u μ) (hμ' : IsLebesgueUMeasure u' μ') : μ = μ' := by
  ext A hA
  simpa using (isometry_nullMeasurableSet_and_measure_eq u u' hμ hμ' isometry_id surjective_id
    hA.nullMeasurableSet).2.symm

end LebesgueUMeasure

/-! ### 2. Linear Maps and Lebesgue Measure -/

section LinearMapMatrix

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

private lemma toMatrix_repr_trans_symm {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W) :
    LinearMap.toMatrix v.toBasis w.toBasis (v.repr.trans w.repr.symm).toLinearMap = 1 := by
  ext i j; rw [LinearMap.toMatrix_apply, Matrix.one_apply]
  change w.toBasis.repr (w.repr.symm (v.repr (v.toBasis j))) i = if i = j then 1 else 0
  rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.repr_self,
    OrthonormalBasis.repr_symm_single, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_self]
  simp [EuclideanSpace.single]

private lemma det_toMatrix_eq_det_comp_symm {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W) (L : V →ₗ[ℝ] W) :
    (LinearMap.toMatrix v.toBasis w.toBasis L).det =
      LinearMap.det ((v.repr.trans w.repr.symm).symm.toLinearMap.comp L) := by
  let g : V ≃ₗᵢ[ℝ] W := v.repr.trans w.repr.symm
  let L₀ : V →ₗ[ℝ] V := g.symm.toLinearMap.comp L
  have hL : L = g.toLinearMap.comp L₀ := by ext x; simp [g, L₀]
  conv_lhs => rw [hL]
  rw [LinearMap.toMatrix_comp v.toBasis v.toBasis w.toBasis, toMatrix_repr_trans_symm v w,
    one_mul, LinearMap.det_toMatrix]

end LinearMapMatrix

section LinearMapVolume

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- For a linear map `L : V →ₗ[ℝ] W` between $k$-dimensional inner product spaces with ordered
orthonormal bases `v` and `w`, the volume of `L '' A` scales by `|det(toMatrix v w L)|` for every
subset `A : Set V` (both when `L` is nonsingular and when `L` is singular). -/
theorem volume_image_linearMap_eq_abs_det {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    (L : V →ₗ[ℝ] W) (A : Set V) :
    volume (L '' A) =
      ENNReal.ofReal |(LinearMap.toMatrix v.toBasis w.toBasis L).det| * volume A := by
  let g : V ≃ₗᵢ[ℝ] W := v.repr.trans w.repr.symm
  let L₀ : V →ₗ[ℝ] V := g.symm.toLinearMap.comp L
  have himg : L '' A = g '' (L₀ '' A) := by rw [← image_comp]; ext y; simp [L₀]
  rw [himg, volume_image_surjective_isometry g.isometry g.surjective,
    addHaar_image_linearMap volume L₀ A, det_toMatrix_eq_det_comp_symm v w L]

/-- Every linear map `L : V →ₗ[ℝ] W` between $k$-dimensional real inner product spaces preserves
Lebesgue null-measurability. -/
theorem linearMap_nullMeasurableSet_image {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    (L : V →ₗ[ℝ] W) {A : Set V} (hA : NullMeasurableSet A volume) :
    NullMeasurableSet (L '' A) volume := by
  rcases eq_or_ne (LinearMap.toMatrix v.toBasis w.toBasis L).det 0 with hd | hd
  · refine NullMeasurableSet.of_null ?_
    rw [volume_image_linearMap_eq_abs_det v w L A, hd, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · let g : V ≃ₗᵢ[ℝ] W := v.repr.trans w.repr.symm
    let L₀ : V →ₗ[ℝ] V := g.symm.toLinearMap.comp L
    have hdet : LinearMap.det L₀ ≠ 0 := by rwa [← det_toMatrix_eq_det_comp_symm v w L]
    let eL₀ : V ≃L[ℝ] V := (L₀.equivOfDetNeZero hdet).toContinuousLinearEquiv
    have himg : L '' A = g '' (eL₀ '' A) := by rw [← image_comp]; ext y; simp [eL₀, L₀]
    have hsymm_det : LinearMap.det (eL₀.symm : V →ₗ[ℝ] V) ≠ 0 :=
      (LinearEquiv.isUnit_det' eL₀.symm.toLinearEquiv).ne_zero
    have hA₁ : NullMeasurableSet (eL₀ '' A) volume :=
      ContinuousLinearEquiv.image_eq_preimage_symm eL₀ A ▸
        hA.preimage (LinearMap.quasiMeasurePreserving volume _ hsymm_det)
    exact himg ▸ (isometry_nullMeasurableSet_and_measure_eq v w
      (isLebesgueUMeasure_volume v) (isLebesgueUMeasure_volume w)
      g.isometry g.surjective hA₁).1

end LinearMapVolume

/-! ### 3. Symmetric Difference Pseudometric and Corollary 3.6 -/

section SymmDiffEDist

variable {X : Type*} [MeasurableSpace X]

/-- The **symmetric-difference extended pseudometric** associated with a measure `μ`, sending two
sets `A, B` to `μ (A ∆ B)`. -/
def symmDiffEDist (μ : Measure X) (A B : Set X) : ℝ≥0∞ := μ (A ∆ B)

theorem symmDiffEDist_def (μ : Measure X) (A B : Set X) : symmDiffEDist μ A B = μ (A ∆ B) := rfl

@[simp]
theorem symmDiffEDist_self (μ : Measure X) (A : Set X) : symmDiffEDist μ A A = 0 := by
  simp [symmDiffEDist]

/-- Symmetry of the symmetric-difference extended pseudometric. -/
theorem symmDiffEDist_comm (μ : Measure X) (A B : Set X) :
    symmDiffEDist μ A B = symmDiffEDist μ B A := by
  rw [symmDiffEDist, symmDiffEDist, symmDiff_comm]

/-- Triangle inequality for the symmetric-difference extended pseudometric. -/
theorem symmDiffEDist_triangle (μ : Measure X) (A B C : Set X) :
    symmDiffEDist μ A C ≤ symmDiffEDist μ A B + symmDiffEDist μ B C :=
  measure_symmDiff_le A B C

/-- Continuity inequality for a measure with respect to the symmetric-difference extended
pseudometric: `edist (μ A) (μ B) ≤ symmDiffEDist μ A B`. -/
theorem edist_measure_le_symmDiffEDist (μ : Measure X) (A B : Set X) :
    edist (μ A) (μ B) ≤ symmDiffEDist μ A B := by
  rw [ENNReal.edist_le_iff_le_add_right, symmDiffEDist]
  refine ⟨?_, ?_⟩
  · exact (measure_mono fun x hx ↦ by
      by_cases hB : x ∈ B
      · exact Or.inl hB
      · exact Or.inr (Or.inl ⟨hx, hB⟩)).trans (measure_union_le B (A ∆ B))
  · exact (measure_mono fun x hx ↦ by
      by_cases hA : x ∈ A
      · exact Or.inl hA
      · exact Or.inr (Or.inr ⟨hx, hA⟩)).trans (measure_union_le A (A ∆ B))

/-- Continuity inequality for finite-measure sets with respect to the symmetric-difference
pseudometric: `|μ.real A - μ.real B| ≤ (symmDiffEDist μ A B).toReal`. -/
theorem abs_measureReal_sub_le_symmDiff (μ : Measure X) {A B : Set X}
    (hA : μ A ≠ ⊤) (hB : μ B ≠ ⊤) :
    |μ.real A - μ.real B| ≤ (symmDiffEDist μ A B).toReal := by
  simpa only [Measure.real, symmDiffEDist] using
    TauCeti.MeasureTheory.abs_toReal_sub_le_toReal_symmDiff hA hB

end SymmDiffEDist

section SymmDiffTransforms

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Surjectivity of the pushforward `A ↦ f '' A` on Lebesgue null-measurable sets for a surjective
isometry `f : V → W` between $k$-dimensional real inner product spaces. -/
theorem surjective_image_nullMeasurableSet_of_isometry {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    {f : V → W} (hf : Isometry f) (hsurj : Surjective f)
    {B : Set W} (hB : NullMeasurableSet B volume) :
    ∃ A : Set V, NullMeasurableSet A volume ∧ f '' A = B := by
  set e : V ≃ᵢ W := isometryEquivOfSurjective hf hsurj
  refine ⟨e.symm '' B, (isometry_nullMeasurableSet_and_measure_eq w v
    (isLebesgueUMeasure_volume w) (isLebesgueUMeasure_volume v)
    e.symm.isometry e.symm.surjective hB).1, ?_⟩
  rw [← coe_isometryEquivOfSurjective hf hsurj]
  change e '' (e.symm '' B) = B
  ext y
  simp only [mem_image, exists_exists_and_eq_and, e.apply_symm_apply, exists_eq_right]

/-- Pushforward along a surjective isometry between finite-dimensional real inner product spaces
is an isometry with respect to `symmDiffEDist volume`. -/
theorem symmDiffEDist_image_isometry {f : V → W} (hf : Isometry f) (hsurj : Surjective f)
    (A B : Set V) :
    symmDiffEDist volume (f '' A) (f '' B) = symmDiffEDist volume A B := by
  rw [symmDiffEDist, symmDiffEDist, ← image_symmDiff hf.injective]
  exact volume_image_surjective_isometry hf hsurj (A ∆ B)

/-- Pushforward along a linear map `L : V →ₗ[ℝ] W` between $k$-dimensional real inner product
spaces is a dilation with dilation constant `|det(toMatrix v w L)|` with respect to
`symmDiffEDist volume`. -/
theorem symmDiffEDist_image_linearMap {k : ℕ}
    (v : OrthonormalBasis (Fin k) ℝ V) (w : OrthonormalBasis (Fin k) ℝ W)
    (L : V →ₗ[ℝ] W) (A B : Set V) :
    symmDiffEDist volume (L '' A) (L '' B) =
      ENNReal.ofReal |(LinearMap.toMatrix v.toBasis w.toBasis L).det| *
        symmDiffEDist volume A B := by
  rcases eq_or_ne (LinearMap.toMatrix v.toBasis w.toBasis L).det 0 with hd | hd
  · have hsub : (L '' A) ∆ (L '' B) ⊆ L '' (A ∆ B) := by
      rintro y (⟨⟨x, hxA, rfl⟩, hxB⟩ | ⟨⟨x, hxB, rfl⟩, hxA⟩)
      · exact ⟨x, Or.inl ⟨hxA, fun h ↦ hxB ⟨x, h, rfl⟩⟩, rfl⟩
      · exact ⟨x, Or.inr ⟨hxB, fun h ↦ hxA ⟨x, h, rfl⟩⟩, rfl⟩
    have hzero : volume (L '' (A ∆ B)) = 0 := by
      rw [volume_image_linearMap_eq_abs_det v w L (A ∆ B), hd, abs_zero, ENNReal.ofReal_zero,
        zero_mul]
    rw [symmDiffEDist, measure_mono_null hsub hzero, hd, abs_zero, ENNReal.ofReal_zero, zero_mul]
  · have hinj : Injective L := by
      let g : V ≃ₗᵢ[ℝ] W := v.repr.trans w.repr.symm
      let L₀ : V →ₗ[ℝ] V := g.symm.toLinearMap.comp L
      have hdet : LinearMap.det L₀ ≠ 0 := by rwa [← det_toMatrix_eq_det_comp_symm v w L]
      intro x y hxy
      exact (L₀.equivOfDetNeZero hdet).injective (congrArg g.symm hxy : L₀ x = L₀ y)
    rw [symmDiffEDist, symmDiffEDist, ← image_symmDiff hinj]
    exact volume_image_linearMap_eq_abs_det v w L (A ∆ B)

end SymmDiffTransforms

/-! ### 4. Coordinate `u`-Boxes, Almost-Disjoint Box Families, and Density -/

section UBoxPure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The closed **`u`-box** in a real inner product space `V` with ordered orthonormal basis `u`
determined by coordinate bounds `b, b' : Fin k → ℝ`. -/
def uBox {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) : Set V :=
  {x | ∀ i, b i ≤ u.repr x i ∧ u.repr x i ≤ b' i}

/-- The open coordinate interior of a `u`-box in `V` determined by `b, b' : Fin k → ℝ`. -/
def uBoxInt {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) : Set V :=
  {x | ∀ i, b i < u.repr x i ∧ u.repr x i < b' i}

/-- The coordinate volume `∏ i, ofReal (b' i - b i)` of the `u`-box with bounds `b` and `b'`. -/
noncomputable def uBoxVol {k : ℕ} (b b' : Fin k → ℝ) : ℝ≥0∞ :=
  ∏ i, ENNReal.ofReal (b' i - b i)

theorem uBox_def {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    uBox u b b' = {x | ∀ i, b i ≤ u.repr x i ∧ u.repr x i ≤ b' i} := rfl

theorem uBoxInt_def {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    uBoxInt u b b' = {x | ∀ i, b i < u.repr x i ∧ u.repr x i < b' i} := rfl

theorem uBoxVol_def {k : ℕ} (b b' : Fin k → ℝ) :
    uBoxVol b b' = ∏ i, ENNReal.ofReal (b' i - b i) := rfl

@[simp]
theorem mem_uBox_iff {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) (x : V) :
    x ∈ uBox u b b' ↔ ∀ i, b i ≤ u.repr x i ∧ u.repr x i ≤ b' i := Iff.rfl

@[simp]
theorem mem_uBoxInt_iff {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) (x : V) :
    x ∈ uBoxInt u b b' ↔ ∀ i, b i < u.repr x i ∧ u.repr x i < b' i := Iff.rfl

private noncomputable def coordHomeomorph {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) :
    V ≃ₜ (Fin k → ℝ) :=
  u.repr.toHomeomorph.trans (PiLp.homeomorph 2 fun _ : Fin k ↦ ℝ)

private lemma coordHomeomorph_apply {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (x : V)
    (i : Fin k) : coordHomeomorph u x i = u.repr x i := rfl

private lemma uBox_eq_preimage_pi_Icc {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    (b b' : Fin k → ℝ) :
    uBox u b b' = coordHomeomorph u ⁻¹' (univ.pi fun i ↦ Icc (b i) (b' i)) := by
  ext x; simp only [uBox, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Icc, coordHomeomorph_apply]

private lemma uBoxInt_eq_preimage_pi_Ioo {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    (b b' : Fin k → ℝ) :
    uBoxInt u b b' = coordHomeomorph u ⁻¹' (univ.pi fun i ↦ Ioo (b i) (b' i)) := by
  ext x
  simp only [uBoxInt, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, coordHomeomorph_apply]

/-- Spanning-sum characterization of a `u`-box: `x ∈ uBox u b b'` if and only if
`x = ∑ i, t i • u i` for scalars `t i ∈ [b i, b' i]`. -/
theorem mem_uBox_iff_exists_sum {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    (b b' : Fin k → ℝ) (x : V) :
    x ∈ uBox u b b' ↔ ∃ t : Fin k → ℝ, (∀ i, b i ≤ t i ∧ t i ≤ b' i) ∧ x = ∑ i, t i • u i := by
  refine ⟨fun hx ↦ ⟨fun i ↦ u.repr x i, hx, (u.sum_repr x).symm⟩, ?_⟩
  rintro ⟨t, ht, rfl⟩ i
  have hsum : ∑ j, t j • u j = u.repr.symm (WithLp.toLp 2 t) := by
    simpa using OrthonormalBasis.sum_repr_symm u (WithLp.toLp 2 t)
  rw [hsum, LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
  exact ht i

/-- Topological interior of a `u`-box coincides with `uBoxInt u b b'`. -/
theorem interior_uBox_eq {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    interior (uBox u b b') = uBoxInt u b b' := by
  rw [uBox_eq_preimage_pi_Icc, uBoxInt_eq_preimage_pi_Ioo,
    ← (coordHomeomorph u).preimage_interior, interior_pi_set finite_univ]
  exact congrArg (coordHomeomorph u ⁻¹' ·) (pi_congr rfl fun _ _ ↦ interior_Icc)

/-- For strict bounds `b i < b' i`, the open coordinate box `uBoxInt u b b'` is nonempty. -/
theorem uBoxInt_nonempty {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) {b b' : Fin k → ℝ}
    (hb : ∀ i, b i < b' i) : (uBoxInt u b b').Nonempty := by
  refine ⟨u.repr.symm (WithLp.toLp 2 fun i ↦ (b i + b' i) / 2), fun i ↦ ?_⟩
  simp only [LinearIsometryEquiv.apply_symm_apply, WithLp.ofLp_toLp]
  constructor <;> linarith [hb i]

/-- Every `u`-box is a closed subset of `V`. -/
theorem isClosed_uBox {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    IsClosed (uBox u b b') :=
  uBox_eq_preimage_pi_Icc u b b' ▸
    (isClosed_set_pi fun _ _ ↦ isClosed_Icc).preimage (coordHomeomorph u).continuous

/-- Every `u`-box is Borel measurable. -/
theorem measurableSet_uBox [MeasurableSpace V] [BorelSpace V] {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) : MeasurableSet (uBox u b b') :=
  (isClosed_uBox u b b').measurableSet

/-- A subset `B` of `V` is a **`u`-box** if `B = uBox u b b'` for coordinate bounds satisfying
`b i < b' i` for all `i`. -/
def IsUBox {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (B : Set V) : Prop :=
  ∃ b b' : Fin k → ℝ, (∀ i, b i < b' i) ∧ B = uBox u b b'

theorem isUBox_def {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (B : Set V) :
    IsUBox u B ↔ ∃ b b' : Fin k → ℝ, (∀ i, b i < b' i) ∧ B = uBox u b b' := Iff.rfl

@[simp]
theorem isUBox_iff {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (B : Set V) :
    IsUBox u B ↔ ∃ b b' : Fin k → ℝ, (∀ i, b i < b' i) ∧ B = uBox u b b' := Iff.rfl

/-- A countable collection `𝓑` of `u`-boxes in `V` is **almost disjoint** if the interiors of
distinct boxes in `𝓑` are disjoint. -/
def IsAlmostDisjointBoxFamily {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (𝓑 : Set (Set V)) : Prop :=
  𝓑.Countable ∧ (∀ B ∈ 𝓑, IsUBox u B) ∧ 𝓑.PairwiseDisjoint interior

theorem isAlmostDisjointBoxFamily_def {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    (𝓑 : Set (Set V)) : IsAlmostDisjointBoxFamily u 𝓑 ↔
      𝓑.Countable ∧ (∀ B ∈ 𝓑, IsUBox u B) ∧ 𝓑.PairwiseDisjoint interior := Iff.rfl

@[simp]
theorem isAlmostDisjointBoxFamily_iff {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    (𝓑 : Set (Set V)) : IsAlmostDisjointBoxFamily u 𝓑 ↔
      𝓑.Countable ∧ (∀ B ∈ 𝓑, IsUBox u B) ∧ 𝓑.PairwiseDisjoint interior := Iff.rfl

private lemma closure_dyadicCube_eq_pi_Icc {k : ℕ} (p : ℤ × (Fin k → ℤ)) :
    closure (TauCeti.dyadicCube p.1 p.2) =
      univ.pi fun i ↦ Icc ((p.2 i : ℝ) * 2 ^ p.1) (((p.2 i : ℝ) + 1) * 2 ^ p.1) := by
  have h2 : (0 : ℝ) < 2 ^ p.1 := zpow_pos two_pos p.1
  rw [TauCeti.dyadicCube_eq_pi, closure_pi_set]
  exact pi_congr rfl fun i _ ↦ closure_Ico (mul_lt_mul_of_pos_right (lt_add_one _) h2).ne

/-- Every open subset `U` of `V` is the union of an almost-disjoint countable collection of
`u`-boxes. -/
theorem exists_isAlmostDisjointBoxFamily_sUnion_eq_of_isOpen {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V) {U : Set V} (hU : IsOpen U) :
    ∃ 𝓑 : Set (Set V), IsAlmostDisjointBoxFamily u 𝓑 ∧ ⋃₀ 𝓑 = U := by
  let φ : V ≃ₜ (Fin k → ℝ) := coordHomeomorph u
  let U' : Set (Fin k → ℝ) := φ.symm ⁻¹' U
  have hU' : IsOpen U' := hU.preimage φ.symm.continuous
  let T : Set (ℤ × (Fin k → ℤ)) := {p | p.1 ≤ 0 ∧ closure (TauCeti.dyadicCube p.1 p.2) ⊆ U'}
  obtain ⟨T', hT'sub, hT'disj, hT'max⟩ :=
    TauCeti.exists_subset_pairwiseDisjoint_forall_dyadicCube_subset (T := T) (N := 0) fun _ hp ↦
      hp.1
  let boxOf : ℤ × (Fin k → ℤ) → Set V := fun p ↦ φ ⁻¹' closure (TauCeti.dyadicCube p.1 p.2)
  refine ⟨boxOf '' T', ⟨(Set.to_countable T').image boxOf, ?_, ?_⟩, Subset.antisymm ?_ ?_⟩
  · rintro B ⟨p, _, rfl⟩
    have h2 : (0 : ℝ) < 2 ^ p.1 := zpow_pos two_pos p.1
    refine ⟨fun i ↦ (p.2 i : ℝ) * 2 ^ p.1, fun i ↦ ((p.2 i : ℝ) + 1) * 2 ^ p.1,
      fun i ↦ mul_lt_mul_of_pos_right (lt_add_one _) h2, ?_⟩
    rw [uBox_eq_preimage_pi_Icc]; dsimp [boxOf, φ]; rw [closure_dyadicCube_eq_pi_Icc p]
  · rintro B₁ ⟨p₁, hp₁, rfl⟩ B₂ ⟨p₂, hp₂, rfl⟩ hne
    have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrArg boxOf h)
    have hsub_int : ∀ p : ℤ × (Fin k → ℤ),
        interior (boxOf p) ⊆ φ ⁻¹' TauCeti.dyadicCube p.1 p.2 := fun p ↦ by
      dsimp [boxOf]
      rw [← φ.preimage_interior, closure_dyadicCube_eq_pi_Icc p, interior_pi_set finite_univ,
        TauCeti.dyadicCube_eq_pi]
      exact preimage_mono (pi_mono fun i _ ↦ interior_Icc.subset.trans Ioo_subset_Ico_self)
    exact ((hT'disj hp₁ hp₂ hpne).preimage φ).mono (hsub_int p₁) (hsub_int p₂)
  · rintro x ⟨B, ⟨p, hpT', rfl⟩, hxB⟩; simpa [U'] using (hT'sub hpT').2 hxB
  · intro x hxU
    have hxU' : φ x ∈ U' := by simpa [U'] using hxU
    obtain ⟨r, hr0, hrball⟩ := Metric.isOpen_iff.mp hU' (φ x) hxU'
    have hlim : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (-(n : ℤ))) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)).congr fun n ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hr0)).exists
    set j : ℤ := -(n : ℤ)
    set m : Fin k → ℤ := TauCeti.dyadicIndex j (φ x)
    have hxj : φ x ∈ TauCeti.dyadicCube j m := TauCeti.mem_dyadicCube_dyadicIndex j (φ x)
    have hcl_sub : closure (TauCeti.dyadicCube j m) ⊆ U' :=
      (closure_minimal (fun y hy ↦ mem_closedBall.mpr
        (TauCeti.dist_lt_of_mem_dyadicCube hy hxj).le) isClosed_closedBall).trans
        ((closedBall_subset_ball hn).trans hrball)
    obtain ⟨p', hp'T', hsub⟩ := hT'max (j, m) ⟨by omega, hcl_sub⟩
    exact ⟨boxOf p', ⟨p', hp'T', rfl⟩, subset_closure (hsub hxj)⟩

end UBoxPure

section UBoxMeasure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

private noncomputable def coordMeasurableEquiv {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) :
    V ≃ᵐ (Fin k → ℝ) := u.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin k → ℝ)).symm

private lemma measurePreserving_coordMeasurableEquiv {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) :
    MeasurePreserving (coordMeasurableEquiv u) volume volume :=
  u.measurePreserving_measurableEquiv.trans
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k))

/-- The Lebesgue volume of `uBox u b b'` equals `uBoxVol b b' = ∏ i, ofReal (b' i - b i)`. -/
theorem volume_uBox {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    volume (uBox u b b') = uBoxVol b b' := by
  have happ : ∀ (x : V) (i : Fin k), coordMeasurableEquiv u x i = u.repr x i := fun _ _ ↦ rfl
  have heq : uBox u b b' = coordMeasurableEquiv u ⁻¹' Icc b b' := by
    ext x; simp only [uBox, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, forall_and, happ]
  rw [heq, (measurePreserving_coordMeasurableEquiv u).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi, uBoxVol]

/-- The open coordinate box `uBoxInt u b b'` has the same Lebesgue volume as `uBox u b b'`. -/
theorem volume_uBoxInt_eq {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (b b' : Fin k → ℝ) :
    volume (uBoxInt u b b') = volume (uBox u b b') := by
  have happ : ∀ (x : V) (i : Fin k), coordMeasurableEquiv u x i = u.repr x i := fun _ _ ↦ rfl
  have heq : uBoxInt u b b' = coordMeasurableEquiv u ⁻¹' (univ.pi fun i ↦ Ioo (b i) (b' i)) := by
    ext x; simp only [uBoxInt, mem_ofPred_eq, mem_preimage, mem_univ_pi, mem_Ioo, happ]
  rw [heq, (measurePreserving_coordMeasurableEquiv u).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet,
    Real.volume_pi_Ioo, volume_uBox, uBoxVol]

private lemma ae_eq_interior_of_isUBox {k : ℕ} {u : OrthonormalBasis (Fin k) ℝ V} {B : Set V}
    (hB : IsUBox u B) : interior B =ᵐ[volume] B := by
  obtain ⟨b, b', _, rfl⟩ := hB
  have hsub : interior (uBox u b b') ⊆ uBox u b b' := interior_subset
  have hfin : volume (interior (uBox u b b')) ≠ ⊤ := by
    rw [interior_uBox_eq u b b', volume_uBoxInt_eq, volume_uBox, uBoxVol]
    exact ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  have hsdiff : volume (uBox u b b' \ interior (uBox u b b')) = 0 := by
    rw [measure_sdiff hsub isOpen_interior.measurableSet.nullMeasurableSet hfin,
      interior_uBox_eq u b b', volume_uBoxInt_eq, tsub_self]
  exact ae_eq_set.mpr
    ⟨measure_mono_null (sdiff_eq_empty.mpr hsub).subset (measure_empty (μ := volume)), hsdiff⟩

/-- Additivity of Lebesgue volume over any almost-disjoint countable family of `u`-boxes. -/
theorem volume_sUnion_of_isAlmostDisjointBoxFamily {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V) {𝓑 : Set (Set V)} (h𝓑 : IsAlmostDisjointBoxFamily u 𝓑) :
    volume (⋃₀ 𝓑) = ∑' B : 𝓑, volume B.1 := by
  obtain ⟨hcnt, hbox, hdisj⟩ := h𝓑
  have hae : 𝓑.Pairwise (AEDisjoint volume) := fun B₁ hB₁ B₂ hB₂ hne ↦
    (hdisj hB₁ hB₂ hne).aedisjoint.congr
      (ae_eq_interior_of_isUBox (hbox B₁ hB₁)).symm
      (ae_eq_interior_of_isUBox (hbox B₂ hB₂)).symm
  refine measure_sUnion₀ hcnt hae fun B hB ↦ ?_
  obtain ⟨b, b', _, rfl⟩ := hbox B hB; exact (measurableSet_uBox u b b').nullMeasurableSet

/-- Carathéodory outer-measure characterization: for every subset `A` of `V`, `volume A` is the
infimum of `∑' B : 𝓑, volume B.1` over countable coverings of `A` by `u`-boxes. -/
theorem volume_eq_iInf_uBox_cover {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V) (A : Set V) :
    volume A = ⨅ (𝓑 : Set (Set V)) (_ : 𝓑.Countable) (_ : ∀ B ∈ 𝓑, IsUBox u B)
      (_ : A ⊆ ⋃₀ 𝓑), ∑' B : 𝓑, volume B.1 := by
  apply le_antisymm
  · refine le_iInf fun 𝓑 ↦ le_iInf fun hcnt ↦ le_iInf fun _ ↦ le_iInf fun hcov ↦ ?_
    have := hcnt.toEncodable
    exact (measure_mono hcov).trans (sUnion_eq_iUnion ▸ measure_iUnion_le _)
  · rw [A.measure_eq_iInf_isOpen volume]
    refine le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hUopen ↦ ?_
    obtain ⟨𝓑, ⟨hcnt, hbox, hdisj⟩, hUeq⟩ :=
      exists_isAlmostDisjointBoxFamily_sUnion_eq_of_isOpen u hUopen
    have hcov : A ⊆ ⋃₀ 𝓑 := hUeq ▸ hAU
    rw [← hUeq, volume_sUnion_of_isAlmostDisjointBoxFamily u ⟨hcnt, hbox, hdisj⟩]
    exact iInf_le_of_le 𝓑 (iInf_le_of_le hcnt (iInf_le_of_le hbox (iInf_le _ hcov)))

/-- Unions of almost-disjoint countable families of `u`-boxes are dense in the space of Lebesgue
measurable subsets of `V` under `symmDiffEDist volume` (moreover, the approximating union can be
chosen to contain `A`). -/
theorem exists_isAlmostDisjointBoxFamily_symmDiff_lt {k : ℕ} (u : OrthonormalBasis (Fin k) ℝ V)
    {A : Set V} (hA : NullMeasurableSet A volume) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ 𝓑 : Set (Set V), IsAlmostDisjointBoxFamily u 𝓑 ∧ A ⊆ ⋃₀ 𝓑 ∧
      symmDiffEDist volume A (⋃₀ 𝓑) < ε := by
  obtain ⟨δ, hδpos, hδsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
  let A_part : ℕ → Set V := fun n ↦ A ∩ spanningSets (volume : Measure V) n
  have hA_union : ⋃ n, A_part n = A := by rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hU_ex : ∀ n, ∃ U : Set V, A_part n ⊆ U ∧ IsOpen U ∧ volume (U \ A_part n) < δ n := fun n ↦ by
    have hfin : volume (A_part n) ≠ ⊤ :=
      ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top volume n)).ne
    have hnm : NullMeasurableSet (A_part n) volume :=
      hA.inter (measurableSet_spanningSets volume n).nullMeasurableSet
    obtain ⟨U, hsub, hopen, hlt⟩ := (A_part n).exists_isOpen_lt_add hfin (hδpos n).ne'
    exact ⟨U, hsub, hopen, measure_sdiff_lt_of_lt_add hnm hsub hfin hlt⟩
  choose U hAU hUopen hUdiff using hU_ex
  let U_tot : Set V := ⋃ n, U n
  have hA_sub_Utot : A ⊆ U_tot := hA_union ▸ iUnion_mono hAU
  have hsdiff_sub : U_tot \ A ⊆ ⋃ n, (U n \ A_part n) := fun x ⟨hxU, hxA⟩ ↦
    let ⟨n, hxn⟩ := mem_iUnion.mp hxU
    mem_iUnion.mpr ⟨n, hxn, fun h ↦ hxA h.1⟩
  have hsymm_lt : symmDiffEDist volume A U_tot < ε := by
    rw [symmDiffEDist, symmDiff_of_le hA_sub_Utot]
    exact ((measure_mono hsdiff_sub).trans (measure_iUnion_le _)).trans_lt
      ((tsum_le_tsum fun n ↦ (hUdiff n).le).trans_lt hδsum)
  obtain ⟨𝓑, h𝓑, h𝓑eq⟩ :=
    exists_isAlmostDisjointBoxFamily_sUnion_eq_of_isOpen u (isOpen_iUnion hUopen)
  exact ⟨𝓑, h𝓑, h𝓑eq.symm ▸ hA_sub_Utot, h𝓑eq.symm ▸ hsymm_lt⟩

end UBoxMeasure

/-! ### 5. Affine Subspaces of Euclidean Space, Corollary 3.10', and Proposition 3.11 -/

section AffineSubspaces

/-- Intrinsic Lebesgue volume of a subset `A` along an affine subspace `V` of
`EuclideanSpace ℝ (Fin n)`, defined via `μHE[finrank ℝ V.direction] (A ∩ V)`. -/
noncomputable def affineVol {n : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  μHE[Module.finrank ℝ V.direction] (A ∩ (V : Set _))

theorem affineVol_def {n : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    affineVol V A = μHE[Module.finrank ℝ V.direction] (A ∩ (V : Set _)) := rfl

/-- When `A ⊆ V`, `affineVol V A` coincides with `μHE[finrank ℝ V.direction] A`. -/
theorem affineVol_eq_euclideanHausdorffMeasure {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) {A : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ (V : Set _)) :
    affineVol V A = μHE[Module.finrank ℝ V.direction] A := by
  rw [affineVol, inter_eq_self_of_subset_left hA]

/-- Independence of base point: for any `p ∈ V`, `affineVol V A` equals the `volume` on
`V.direction` of the pullback of `A` under `v ↦ (v : EuclideanSpace ℝ (Fin n)) + p`. -/
theorem affineVol_eq_volume_preimage {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    affineVol V A = volume ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) := by
  have : Nonempty V := ⟨⟨p, hp⟩⟩
  rw [affineVol, ← V.volume_preimage_coe_vadd ⟨p, hp⟩ A]; rfl

/-- Ambient translation invariance of `affineVol`: translating both `V` and `A` by `q` preserves
intrinsic affine volume. -/
theorem affineVol_translation_eq {n : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (q : EuclideanSpace ℝ (Fin n)) (A : Set (EuclideanSpace ℝ (Fin n))) :
    affineVol (V.map (AffineEquiv.vaddConst ℝ q).toAffineMap) ((fun x ↦ x + q) '' A) =
      affineVol V A := by
  have hdir : (V.map (AffineEquiv.vaddConst ℝ q).toAffineMap).direction = V.direction := by
    rw [AffineSubspace.map_direction]; simp [AffineEquiv.vaddConst]
  have hinter : ((fun x ↦ x + q) '' A) ∩ (V.map (AffineEquiv.vaddConst ℝ q).toAffineMap : Set _) =
      (IsometryEquiv.addRight q) '' (A ∩ (V : Set _)) := by
    rw [AffineSubspace.coe_map]
    have hfn : ((AffineEquiv.vaddConst ℝ q).toAffineMap :
        EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = fun x ↦ x + q := by
      ext x i; change (x +ᵥ q) i = (x + q) i; simp
    rw [hfn, ← image_inter (add_left_injective q)]; rfl
  rw [affineVol, affineVol, hdir, hinter]
  exact (IsometryEquiv.addRight q).isometry.euclideanHausdorffMeasure_image (A ∩ (V : Set _))

private lemma affineTranslate_injective {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (p : EuclideanSpace ℝ (Fin n)) :
    Injective (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) :=
  fun _ _ h ↦ Subtype.ext (add_right_cancel h)

private lemma subset_affineTranslate_image_preimage {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ (V : Set _)) :
    A = (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ''
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (image_preimage_subset _ A)
  have hxp : x - p ∈ V.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hA hx) hp
  exact ⟨⟨x - p, hxp⟩, by simpa using hx, by simp⟩

/-- A subset `A` of a nonempty affine subspace `V` of `EuclideanSpace ℝ (Fin n)` is **Lebesgue
measurable in `V`** if `A ⊆ V` and its pullback to `V.direction` via some base point `p ∈ V` is
null-measurable with respect to `volume`. -/
def IsAffineLebesgueMeasurable {n : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  A ⊆ (V : Set _) ∧ ∃ p ∈ V,
    NullMeasurableSet ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) volume

theorem isAffineLebesgueMeasurable_def {n : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineLebesgueMeasurable V A ↔ A ⊆ (V : Set _) ∧ ∃ p ∈ V,
      NullMeasurableSet
        ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) volume := Iff.rfl

/-- Base-point independence of `IsAffineLebesgueMeasurable`: for any fixed `p ∈ V`, `A` is
Lebesgue measurable in `V` if and only if `A ⊆ V` and the pullback at `p` is null-measurable. -/
theorem isAffineLebesgueMeasurable_iff_of_mem {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineLebesgueMeasurable V A ↔ A ⊆ (V : Set _) ∧
      NullMeasurableSet
        ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) volume := by
  refine ⟨?_, fun ⟨hsub, hpA⟩ ↦ ⟨hsub, p, hp, hpA⟩⟩
  rintro ⟨hsub, q, hq, hqA⟩
  have hpq : p - q ∈ V.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hp hq
  let w : V.direction := ⟨p - q, hpq⟩
  have hpre : ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A) =
      (fun v : V.direction ↦ v + w) ⁻¹'
        ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + q) ⁻¹' A) := by
    ext v; simp only [mem_preimage, w, Submodule.coe_add]
    have hadd : (v : EuclideanSpace ℝ (Fin n)) + (p - q) + q =
        (v : EuclideanSpace ℝ (Fin n)) + p := by abel
    rw [hadd]
  exact ⟨hsub, hpre ▸ hqA.preimage (measurePreserving_add_right volume w).quasiMeasurePreserving⟩

/-- Canonical equivalence between intrinsic affine Lebesgue measurability in `V` and
null-measurability with respect to the `finrank ℝ V.direction`-dimensional Euclidean Hausdorff
measure `μHE[finrank ℝ V.direction]`. -/
theorem isAffineLebesgueMeasurable_iff_nullMeasurableSet_euclideanHausdorff {n : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineLebesgueMeasurable V A ↔
      A ⊆ (V : Set _) ∧ NullMeasurableSet A (μHE[Module.finrank ℝ V.direction]) := by
  obtain ⟨p, hp⟩ := hV
  have hpV : p ∈ V := hp
  rw [isAffineLebesgueMeasurable_iff_of_mem V hpV A]
  refine and_congr_right fun hAsub ↦ ?_
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
  have hτ_iso : Isometry τ := (isometry_add_right p).comp isometry_subtype_coe
  have hτ_emb : MeasurableEmbedding τ := hτ_iso.isClosedEmbedding.measurableEmbedding
  have hmap : (volume : Measure V.direction).map τ =
      (μHE[Module.finrank ℝ V.direction]).restrict (V : Set _) := by
    ext S hS
    rw [Measure.map_apply hτ_emb.measurable hS, Measure.restrict_apply hS, ← affineVol_def,
      affineVol_eq_volume_preimage V hpV S]
  refine ⟨fun hpre ↦ ?_, fun hA ↦ ?_⟩
  · obtain ⟨T, hTmeas, hTeq⟩ := hpre
    refine ⟨τ '' T, hτ_emb.measurableSet_image.mpr hTmeas, ?_⟩
    rw [ae_eq_set] at hTeq ⊢
    have hA_eq : A = τ '' (τ ⁻¹' A) := subset_affineTranslate_image_preimage hpV hAsub
    have hmap_apply : ∀ S : Set V.direction,
        μHE[Module.finrank ℝ V.direction] (τ '' S) = volume S := fun S ↦ by
      have hSsub : τ '' S ⊆ (V : Set _) := by
        rintro x ⟨v, _, rfl⟩
        simpa [τ, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hpV
      rw [← affineVol_eq_euclideanHausdorffMeasure V hSsub, affineVol_eq_volume_preimage V hpV]
      exact congrArg volume (preimage_image_eq S hτ_emb.injective)
    constructor
    · rw [hA_eq, ← image_sdiff hτ_emb.injective, hmap_apply]; exact hTeq.1
    · rw [hA_eq, ← image_sdiff hτ_emb.injective, hmap_apply]; exact hTeq.2
  · have hA_rest : NullMeasurableSet A ((volume : Measure V.direction).map τ) :=
      hmap.symm ▸ hA.mono_ac Measure.restrict_le_self.absolutelyContinuous
    exact hA_rest.preimage (MeasurePreserving.quasiMeasurePreserving ⟨hτ_emb.measurable, rfl⟩)

/-- A subset `B` of an affine subspace `V` is a **`u`-box in `V`** if `B` is the translate by some
`p ∈ V` of a `u`-box `B₀` in `V.direction`. -/
def IsAffineUBox {n k : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin k) ℝ V.direction) (B : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ p ∈ V, ∃ B₀ : Set V.direction, IsUBox u B₀ ∧
    B = (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) '' B₀

theorem isAffineUBox_def {n k : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin k) ℝ V.direction) (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineUBox V u B ↔ ∃ p ∈ V, ∃ B₀ : Set V.direction, IsUBox u B₀ ∧
      B = (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) '' B₀ := Iff.rfl

private lemma uBox_add_eq {V₀ : Type*} [NormedAddCommGroup V₀] [InnerProductSpace ℝ V₀] {k : ℕ}
    (u : OrthonormalBasis (Fin k) ℝ V₀) (b b' : Fin k → ℝ) (w : V₀) :
    (fun v : V₀ ↦ v + w) '' uBox u b b' =
      uBox u (fun i ↦ b i + u.repr w i) (fun i ↦ b' i + u.repr w i) := by
  ext x; simp only [mem_image, mem_uBox_iff]
  refine ⟨?_, fun hx ↦ ⟨x - w, ?_, sub_add_cancel x w⟩⟩
  · rintro ⟨v, hv, rfl⟩ i
    simp only [map_add, PiLp.add_apply]; constructor <;> linarith [(hv i).1, (hv i).2]
  · intro i
    simp only [map_sub, PiLp.sub_apply]; constructor <;> linarith [(hx i).1, (hx i).2]

/-- Base-point independence of `IsAffineUBox`: for any fixed `p ∈ V`, `B` is a `u`-box in `V` if
and only if `B` is the translate by `p` of a `u`-box `B₀` in `V.direction`. -/
theorem isAffineUBox_iff_of_mem {n k : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin k) ℝ V.direction) {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    (B : Set (EuclideanSpace ℝ (Fin n))) :
    IsAffineUBox V u B ↔ ∃ B₀ : Set V.direction, IsUBox u B₀ ∧
      B = (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) '' B₀ := by
  refine ⟨?_, fun ⟨B₀, hB₀, hBeq⟩ ↦ ⟨p, hp, B₀, hB₀, hBeq⟩⟩
  rintro ⟨q, hq, B₁, ⟨b, b', hb, rfl⟩, rfl⟩
  have hqp : q - p ∈ V.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hq hp
  let w : V.direction := ⟨q - p, hqp⟩
  refine ⟨(fun v : V.direction ↦ v + w) '' uBox u b b', ?_, ?_⟩
  · rw [uBox_add_eq]
    exact ⟨fun i ↦ b i + u.repr w i, fun i ↦ b' i + u.repr w i, fun i ↦ by linarith [hb i], rfl⟩
  · rw [← image_comp]
    refine congrArg (· '' uBox u b b') (funext fun v ↦ ?_)
    simp only [Function.comp_apply, Submodule.coe_add, w]; abel

/-- A countable collection `𝓑` of `u`-boxes in an affine subspace `V` is **almost disjoint** if
`𝓑` is countable, every `B ∈ 𝓑` is a `u`-box in `V`, and their relative interiors in the subspace
topology of `V` are pairwise disjoint. -/
def IsAlmostDisjointAffineBoxFamily {n k : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin k) ℝ V.direction)
    (𝓑 : Set (Set (EuclideanSpace ℝ (Fin n)))) : Prop :=
  𝓑.Countable ∧ (∀ B ∈ 𝓑, IsAffineUBox V u B) ∧
    𝓑.PairwiseDisjoint (fun B ↦ interior ((Subtype.val : V → EuclideanSpace ℝ (Fin n)) ⁻¹' B))

theorem isAlmostDisjointAffineBoxFamily_def {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    (𝓑 : Set (Set (EuclideanSpace ℝ (Fin n)))) :
    IsAlmostDisjointAffineBoxFamily V u 𝓑 ↔ 𝓑.Countable ∧ (∀ B ∈ 𝓑, IsAffineUBox V u B) ∧
      𝓑.PairwiseDisjoint
        (fun B ↦ interior ((Subtype.val : V → EuclideanSpace ℝ (Fin n)) ⁻¹' B)) := Iff.rfl

/-- Base-point transfer between almost-disjoint box families in `V.direction` and almost-disjoint
affine box families in `V`: for any `p ∈ V`, `𝓑` is an almost-disjoint affine `u`-box family in `V`
if and only if `𝓑` is the image under translation by `p` of an almost-disjoint `u`-box family `𝓑₀`
in `V.direction`. -/
theorem isAlmostDisjointAffineBoxFamily_iff_of_mem {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V) (𝓑 : Set (Set (EuclideanSpace ℝ (Fin n)))) :
    IsAlmostDisjointAffineBoxFamily V u 𝓑 ↔
      ∃ 𝓑₀ : Set (Set V.direction), IsAlmostDisjointBoxFamily u 𝓑₀ ∧
        𝓑 = (fun B₀ : Set V.direction ↦
          (fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) '' B₀) '' 𝓑₀ := by
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
  have : Nonempty V := ⟨⟨p, hp⟩⟩
  let eV : V.direction ≃ₜ V := (IsometryEquiv.vaddConst (⟨p, hp⟩ : V)).toHomeomorph
  have hτ_eq : τ = Subtype.val ∘ eV := funext fun _ ↦ rfl
  have hτ_inj : Injective τ := affineTranslate_injective V p
  have hpre_coe : ∀ B₀ : Set V.direction,
      (Subtype.val : V → EuclideanSpace ℝ (Fin n)) ⁻¹' (τ '' B₀) = eV '' B₀ := fun B₀ ↦ by
    rw [hτ_eq, image_comp, preimage_image_eq _ Subtype.val_injective]
  refine ⟨?_, ?_⟩
  · rintro ⟨hcnt, hbox, hdisj⟩
    let 𝓑₀ : Set (Set V.direction) := (fun B ↦ τ ⁻¹' B) '' 𝓑
    have hinv : ∀ C ∈ 𝓑, τ '' (τ ⁻¹' C) = C := fun C hC ↦ by
      obtain ⟨D, _, rfl⟩ := (isAffineUBox_iff_of_mem V u hp C).mp (hbox C hC)
      exact congrArg (fun E ↦ τ '' E) (preimage_image_eq D hτ_inj)
    have h𝓑_eq : 𝓑 = (fun B₀ ↦ τ '' B₀) '' 𝓑₀ := by
      ext B; simp only [𝓑₀, mem_image, exists_exists_and_eq_and]
      refine ⟨fun hB ↦ ⟨B, hB, hinv B hB⟩, ?_⟩
      rintro ⟨B', hB', rfl⟩; rw [hinv B' hB']; exact hB'
    refine ⟨𝓑₀, ⟨hcnt.image _, ?_, ?_⟩, h𝓑_eq⟩
    · rintro B₀ ⟨B, hB, rfl⟩
      obtain ⟨B₁, hB₁, hBeq⟩ := (isAffineUBox_iff_of_mem V u hp B).mp (hbox B hB)
      change IsUBox u (τ ⁻¹' B); rw [hBeq]
      exact (preimage_image_eq B₁ hτ_inj).symm ▸ hB₁
    · rintro B₁ ⟨C₁, hC₁, rfl⟩ B₂ ⟨C₂, hC₂, rfl⟩ hne
      have hCne : C₁ ≠ C₂ := fun h ↦ hne (congrArg (fun C ↦ τ ⁻¹' C) h)
      have hd : Disjoint (interior ((Subtype.val : V → _) ⁻¹' C₁))
          (interior ((Subtype.val : V → _) ⁻¹' C₂)) := hdisj hC₁ hC₂ hCne
      rw [← hinv C₁ hC₁, ← hinv C₂ hC₂, hpre_coe, hpre_coe,
        ← eV.image_interior, ← eV.image_interior] at hd
      exact hd.of_image
  · rintro ⟨𝓑₀, ⟨hcnt₀, hbox₀, hdisj₀⟩, rfl⟩
    refine ⟨hcnt₀.image _, ?_, ?_⟩
    · rintro B ⟨B₀, hB₀, rfl⟩
      exact (isAffineUBox_iff_of_mem V u hp _).mpr ⟨B₀, hbox₀ B₀ hB₀, rfl⟩
    · rintro B₁ ⟨D₁, hD₁, rfl⟩ B₂ ⟨D₂, hD₂, rfl⟩ hne
      have hDne : D₁ ≠ D₂ := fun h ↦ hne (congrArg (fun D ↦ τ '' D) h)
      change Disjoint (interior ((Subtype.val : V → _) ⁻¹' (τ '' D₁)))
        (interior ((Subtype.val : V → _) ⁻¹' (τ '' D₂)))
      rw [hpre_coe, hpre_coe, ← eV.image_interior, ← eV.image_interior]
      exact Set.disjoint_image_of_injective eV.injective (hdisj₀ hD₁ hD₂ hDne)

/-- Density of unions of almost-disjoint affine `u`-box collections in the space of subsets
satisfying `IsAffineLebesgueMeasurable V` under `symmDiffEDist (μHE[finrank ℝ V.direction])`. -/
theorem exists_isAlmostDisjointAffineBoxFamily_symmDiff_lt {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : IsAffineLebesgueMeasurable V A)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ 𝓑 : Set (Set (EuclideanSpace ℝ (Fin n))),
      IsAlmostDisjointAffineBoxFamily V u 𝓑 ∧ A ⊆ ⋃₀ 𝓑 ∧
        symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A (⋃₀ 𝓑) < ε := by
  obtain ⟨hAsub, p, hp, hpA⟩ := hA
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
  have hτ_inj : Injective τ := affineTranslate_injective V p
  have hA_eq : A = τ '' (τ ⁻¹' A) := subset_affineTranslate_image_preimage hp hAsub
  obtain ⟨𝓑₀, h𝓑₀, hcov₀, hlt₀⟩ := exists_isAlmostDisjointBoxFamily_symmDiff_lt u hpA hε
  let 𝓑 : Set (Set (EuclideanSpace ℝ (Fin n))) := (fun B₀ ↦ τ '' B₀) '' 𝓑₀
  have h𝓑 : IsAlmostDisjointAffineBoxFamily V u 𝓑 :=
    (isAlmostDisjointAffineBoxFamily_iff_of_mem V u hp 𝓑).mpr ⟨𝓑₀, h𝓑₀, rfl⟩
  have hsUnion_eq : ⋃₀ 𝓑 = τ '' (⋃₀ 𝓑₀) := by
    rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion]
  have hcov : A ⊆ ⋃₀ 𝓑 := by rw [hA_eq, hsUnion_eq]; exact image_mono hcov₀
  have hsubV : (A ∆ ⋃₀ 𝓑) ⊆ (V : Set _) := by
    refine symmDiff_subset_union.trans (union_subset hAsub ?_)
    rw [hsUnion_eq]; rintro x ⟨v, _, rfl⟩
    simpa [τ, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hp
  have hdist_eq : symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A (⋃₀ 𝓑) =
      symmDiffEDist volume (τ ⁻¹' A) (⋃₀ 𝓑₀) := by
    rw [symmDiffEDist, ← affineVol_eq_euclideanHausdorffMeasure V hsubV,
      affineVol_eq_volume_preimage V hp]
    change volume (τ ⁻¹' (A ∆ ⋃₀ 𝓑)) = symmDiffEDist volume (τ ⁻¹' A) (⋃₀ 𝓑₀)
    rw [hsUnion_eq, preimage_symmDiff, preimage_image_eq _ hτ_inj, symmDiffEDist]
  exact ⟨𝓑, h𝓑, hcov, hdist_eq.trans_lt hlt₀⟩

private lemma linearMap_image_affineTranslate {n : ℕ}
    {V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))} {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ V)
    {W : Type*} [AddCommGroup W] [Module ℝ W] (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ (V : Set _)) :
    L '' A = (fun y ↦ y + L p) '' ((L.comp V.direction.subtype) ''
      ((fun v : V.direction ↦ (v : EuclideanSpace ℝ (Fin n)) + p) ⁻¹' A)) := by
  conv_lhs => rw [subset_affineTranslate_image_preimage hp hA]
  rw [← image_comp, ← image_comp]; congr 1; ext v; simp [map_add]

/-- Scaling formula for the image of a subset `A ⊆ V` of an affine subspace `V` of
`EuclideanSpace ℝ (Fin n)` under a linear map `L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W` into a
$k$-dimensional inner product space `W`. -/
theorem volume_image_linearMap_affine {n k : ℕ} (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (u : OrthonormalBasis (Fin k) ℝ V.direction) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (w : OrthonormalBasis (Fin k) ℝ W) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W)
    {A : Set (EuclideanSpace ℝ (Fin n))} (hA : A ⊆ (V : Set _)) :
    volume (L '' A) = ENNReal.ofReal |(LinearMap.toMatrix u.toBasis w.toBasis
      (L.comp V.direction.subtype)).det| * affineVol V A := by
  rcases V.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · rw [subset_empty_iff.mp hA]; simp [affineVol]
  · rw [linearMap_image_affineTranslate hp L hA,
      volume_image_surjective_isometry (isometry_add_right (L p)) (add_right_surjective (L p)),
      volume_image_linearMap_eq_abs_det u w (L.comp V.direction.subtype),
      affineVol_eq_volume_preimage V hp A]

/-- Dilation property on an affine subspace `V`: for subsets `A, B ⊆ V`, the symmetric-difference
distance of `L '' A` and `L '' B` in `W` equals `|det(toMatrix u w (L ∘ subtype))|` times the
intrinsic symmetric-difference distance of `A` and `B` on `V`. -/
theorem symmDiffEDist_image_linearMap_affine {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n))) (u : OrthonormalBasis (Fin k) ℝ V.direction)
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    [MeasurableSpace W] [BorelSpace W] (w : OrthonormalBasis (Fin k) ℝ W)
    (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W) {A B : Set (EuclideanSpace ℝ (Fin n))}
    (hA : A ⊆ (V : Set _)) (hB : B ⊆ (V : Set _)) :
    symmDiffEDist volume (L '' A) (L '' B) =
      ENNReal.ofReal |(LinearMap.toMatrix u.toBasis w.toBasis
        (L.comp V.direction.subtype)).det| *
        symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A B := by
  rcases V.eq_bot_or_nonempty with rfl | ⟨p, hp⟩
  · rw [subset_empty_iff.mp hA, subset_empty_iff.mp hB]; simp
  · let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
    have hsubV : A ∆ B ⊆ (V : Set _) := symmDiff_subset_union.trans (union_subset hA hB)
    have hdist_V : symmDiffEDist (μHE[Module.finrank ℝ V.direction]) A B =
        symmDiffEDist volume (τ ⁻¹' A) (τ ⁻¹' B) := by
      rw [symmDiffEDist, ← affineVol_eq_euclideanHausdorffMeasure V hsubV,
        affineVol_eq_volume_preimage V hp]
      change volume (τ ⁻¹' (A ∆ B)) = symmDiffEDist volume (τ ⁻¹' A) (τ ⁻¹' B)
      rw [preimage_symmDiff, symmDiffEDist]
    rw [linearMap_image_affineTranslate hp L hA, linearMap_image_affineTranslate hp L hB,
      symmDiffEDist_image_isometry (isometry_add_right (L p)) (add_right_surjective (L p)),
      symmDiffEDist_image_linearMap u w (L.comp V.direction.subtype), hdist_V]

/-- Countable additivity of `volume` on images of almost-disjoint affine `u`-box families in `V`
under any linear map `L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W` into a $k$-dimensional inner product
space `W`. -/
theorem volume_linearMap_sUnion_affineBoxFamily {n k : ℕ}
    (V : AffineSubspace ℝ (EuclideanSpace ℝ (Fin n)))
    (hV : (V : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (u : OrthonormalBasis (Fin k) ℝ V.direction) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (w : OrthonormalBasis (Fin k) ℝ W) (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] W)
    {𝓑 : Set (Set (EuclideanSpace ℝ (Fin n)))} (h𝓑 : IsAlmostDisjointAffineBoxFamily V u 𝓑) :
    volume (L '' (⋃₀ 𝓑)) = ∑' B : 𝓑, volume (L '' B.1) := by
  obtain ⟨p, hp⟩ := hV
  have hpV : p ∈ V := hp
  obtain ⟨𝓑₀, h𝓑₀, rfl⟩ := (isAlmostDisjointAffineBoxFamily_iff_of_mem V u hpV 𝓑).mp h𝓑
  let τ : V.direction → EuclideanSpace ℝ (Fin n) := fun v ↦ (v : EuclideanSpace ℝ (Fin n)) + p
  have hτ_inj : Injective τ := affineTranslate_injective V p
  have hsubB : ∀ B ∈ (fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀, B ⊆ (V : Set _) := by
    rintro B ⟨B₀, _, rfl⟩ x ⟨v, _, rfl⟩
    simpa [τ, vadd_eq_add] using AffineSubspace.vadd_mem_of_mem_direction v.2 hpV
  have hsUnion_pre : τ ⁻¹' (⋃₀ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀)) = ⋃₀ 𝓑₀ := by
    have hsU : ⋃₀ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀) = τ '' (⋃₀ 𝓑₀) := by
      rw [sUnion_image, ← image_iUnion₂, ← sUnion_eq_biUnion]
    rw [hsU, preimage_image_eq _ hτ_inj]
  let e : 𝓑₀ ≃ ((fun B₀ : Set V.direction ↦ τ '' B₀) '' 𝓑₀) :=
    Equiv.Set.image (fun B₀ : Set V.direction ↦ τ '' B₀) 𝓑₀ (image_injective.mpr hτ_inj)
  have he_vol : ∀ b₀ : 𝓑₀, affineVol V (e b₀).1 = volume b₀.1 := fun b₀ ↦ by
    have heval : (e b₀).1 = τ '' b₀.1 := rfl
    rw [heval, affineVol_eq_volume_preimage V hpV]
    change volume (τ ⁻¹' (τ '' b₀.1)) = volume b₀.1
    rw [preimage_image_eq _ hτ_inj]
  rw [volume_image_linearMap_affine V u w L (sUnion_subset hsubB),
    affineVol_eq_volume_preimage V hpV, hsUnion_pre,
    volume_sUnion_of_isAlmostDisjointBoxFamily u h𝓑₀, ← ENNReal.tsum_mul_left, ← e.tsum_eq]
  exact tsum_congr fun b₀ ↦ by
    rw [volume_image_linearMap_affine V u w L (hsubB (e b₀).1 (e b₀).2), he_vol b₀]

end AffineSubspaces

end Papers.arxiv_2305_08068

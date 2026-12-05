module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, Martin
   Rathmair, "Phase retrieval in Fock space and perturbation of Liouville sets",
   arXiv:2308.00385, https://arxiv.org/abs/2308.00385, DOI: https://doi.org/10.4171/rmi/1517.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00385.Defs
public import Papers.arxiv_2308_00385.DeterministicPhaseRetrieval
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Papers.arxiv_2308_00385.BargmannSymmetries
import Papers.arxiv_2308_00385.RandomAngleBounds
import Papers.arxiv_2308_00385.RandomPhaseRetrieval
import Papers.arxiv_2308_00385.SymmetricPhaseRetrieval
import Papers.arxiv_2308_00385.UniformDensityInvariance

/-!
# Core Random Gabor Phase Retrieval Reductions from Fock Liouville Sets

This module establishes the probabilistic and reflection-symmetry reductions for random Gabor
phase retrieval on `L²(ℝ)`, `L²(ℝ, ℝ)`, and `L²_e(ℝ, ℝ)` from arbitrary Fock Liouville sets
`IsFockLiouvilleSet (4 * Real.pi)` (and reflection-invariant lattices in
`reflectionInvariantLattices`) for Philipp Grohs, Lukas Liehr, and Martin Rathmair's *"Phase
retrieval in Fock space and perturbation of Liouville sets"* (`arXiv:2308.00385`,
DOI `10.4171/rmi/1517`), proved under standard Lean axioms.

## Main declarations

- Isometric pushforwards of planar uniform laws and almost-sure injectivity:
  `isUniform_conj`, `isUniform_neg`, `isUniform_const_mul`, `isUniform_mul_neg_I`,
  `ae_injective_of_countable_indep_isUniform`.
- Half-plane and first-quadrant Liouville decompositions of reflection-invariant lattices:
  `upperHalf_union_conj_of_mem_reflectionInvariantLattices`,
  `isFockHalfLiouvilleSet_upperHalf_of_liouville`,
  `firstQuadrant_orbit_of_mem_reflectionInvariantLattices`,
  `isFockQuarterLiouvilleSet_firstQuadrant_of_liouville`.
- Symmetric Fock random phase retrieval reductions:
  `ae_isFockPhaseRetrievalSet_symConj_upperHalf_of_liouville`,
  `ae_isFockPhaseRetrievalSet_symEvenConj_of_liouville`.
- Core random Gabor phase retrieval reductions:
  `ae_isGaborPhaseRetrievalSet_univ_of_liouville`,
  `ae_isGaborPhaseRetrievalSet_realL2_upperHalf_of_liouville`,
  `ae_isGaborPhaseRetrievalSet_realL2_of_liouville`,
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_liouville`.

## Source correspondence

From `main.tex` (`arXiv:2308.00385`, dated 2025-03-06):

- Section 2.5 (`main.tex:338-346`, `\label{thm:Main5}`):
  `ae_isGaborPhaseRetrievalSet_univ_of_liouville`.
- Section 2.5 and Section 6.4 (`main.tex:370-376`, `1409-1477`, `\label{thm:Main6}` and
  subsequent upper-half-plane density remark):
  `ae_isGaborPhaseRetrievalSet_realL2_upperHalf_of_liouville`,
  `ae_isGaborPhaseRetrievalSet_realL2_of_liouville`.
- Section 2.5 and Section 6.4 (`main.tex:380-386`, `1484-1553`, `\label{thm:Main7}`):
  `ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_liouville`.

## Formalization notes

None.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ComplexConjugate ENNReal Real

namespace Papers.arxiv_2308_00385

/-! ### 1. Isometric Pushforwards of Uniform Laws and Almost-Sure Injectivity -/

private def conjLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  map_add' := map_add (starRingEnd ℂ)
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' := Complex.norm_conj

private def negLIE : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := -z
  invFun z := -z
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' x y := neg_add x y
  map_smul' r z := by simp [Complex.real_smul]
  norm_map' := norm_neg

private def unitMulLIE {w : ℂ} (hw : ‖w‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun z := w * z
  invFun z := starRingEnd ℂ w * z
  left_inv z := by
    have h : starRingEnd ℂ w * w = 1 := by
      rw [Complex.conj_mul', ← Complex.ofReal_pow, hw, one_pow, Complex.ofReal_one]
    calc starRingEnd ℂ w * (w * z) = (starRingEnd ℂ w * w) * z := by ring
      _ = 1 * z := by rw [h]
      _ = z := one_mul z
  right_inv z := by
    have h : w * starRingEnd ℂ w = 1 := by
      rw [Complex.mul_conj', ← Complex.ofReal_pow, hw, one_pow, Complex.ofReal_one]
    calc w * (starRingEnd ℂ w * z) = (w * starRingEnd ℂ w) * z := by ring
      _ = 1 * z := by rw [h]
      _ = z := one_mul z
  map_add' x y := mul_add w x y
  map_smul' r z := by
    simp [Complex.real_smul]
    ring
  norm_map' z := by
    dsimp
    rw [norm_mul, hw, one_mul]

private lemma isUniform_linearIsometryEquiv {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (φ : ℂ ≃ₗᵢ[ℝ] ℂ) {z₀ : ℂ} {r : ℝ} {X : Ω → ℂ}
    (hX : MeasureTheory.pdf.IsUniform X (Metric.closedBall z₀ r) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ φ (X ω)) (Metric.closedBall (φ z₀) r) P := by
  refine ⟨φ.continuous.measurable.comp_aemeasurable hX.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
  have hpre_ball : φ ⁻¹' Metric.closedBall (φ z₀) r = Metric.closedBall z₀ r := by
    ext z
    simp only [Set.mem_preimage, Metric.mem_closedBall, φ.isometry.dist_eq]
  have hpre_inter :
      φ ⁻¹' (Metric.closedBall (φ z₀) r ∩ A) = Metric.closedBall z₀ r ∩ φ ⁻¹' A := by
    rw [Set.preimage_inter, hpre_ball]
  have hvol_ball :
      volume (Metric.closedBall z₀ r) = volume (Metric.closedBall (φ z₀) r) := by
    rw [← hpre_ball]
    exact φ.measurePreserving.measure_preimage isClosed_closedBall.measurableSet.nullMeasurableSet
  have hvol_inter : volume (Metric.closedBall z₀ r ∩ φ ⁻¹' A) =
      volume (Metric.closedBall (φ z₀) r ∩ A) := by
    rw [← hpre_inter]
    exact φ.measurePreserving.measure_preimage
      (isClosed_closedBall.measurableSet.inter hA).nullMeasurableSet
  change (P.map (φ ∘ X)) A = _
  rw [Measure.map_apply_of_aemeasurable
      (φ.continuous.measurable.comp_aemeasurable hX.aemeasurable) hA,
    Set.preimage_comp, hX.measure_preimage (hA.preimage φ.continuous.measurable),
    hvol_inter, hvol_ball, ProbabilityTheory.cond_apply' hA, ENNReal.div_eq_inv_mul]

/-- Complex conjugation maps a uniform random variable on `Metric.closedBall z₀ r` to a uniform
random variable on `Metric.closedBall (starRingEnd ℂ z₀) r`. -/
theorem isUniform_conj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z₀ : ℂ} {r : ℝ} {X : Ω → ℂ}
    (hX : MeasureTheory.pdf.IsUniform X (Metric.closedBall z₀ r) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ starRingEnd ℂ (X ω))
      (Metric.closedBall (starRingEnd ℂ z₀) r) P :=
  isUniform_linearIsometryEquiv conjLIE hX

/-- Negation maps a uniform random variable on `Metric.closedBall z₀ r` to a uniform random
variable on `Metric.closedBall (-z₀) r`. -/
theorem isUniform_neg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z₀ : ℂ} {r : ℝ} {X : Ω → ℂ}
    (hX : MeasureTheory.pdf.IsUniform X (Metric.closedBall z₀ r) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ -X ω) (Metric.closedBall (-z₀) r) P :=
  isUniform_linearIsometryEquiv negLIE hX

/-- Multiplication by any unimodular complex number `w` (`‖w‖ = 1`) maps a uniform random
variable on `Metric.closedBall z₀ r` to a uniform random variable on
`Metric.closedBall (w * z₀) r`. -/
theorem isUniform_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {w z₀ : ℂ} (hw : ‖w‖ = 1) {r : ℝ} {X : Ω → ℂ}
    (hX : MeasureTheory.pdf.IsUniform X (Metric.closedBall z₀ r) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ w * X ω) (Metric.closedBall (w * z₀) r) P :=
  isUniform_linearIsometryEquiv (unitMulLIE hw) hX

/-- Multiplication by `-Complex.I` maps a uniform random variable on `Metric.closedBall z₀ r` to
a uniform random variable on `Metric.closedBall ((-Complex.I) * z₀) r`. -/
theorem isUniform_mul_neg_I {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {z₀ : ℂ} {r : ℝ} {X : Ω → ℂ}
    (hX : MeasureTheory.pdf.IsUniform X (Metric.closedBall z₀ r) P) :
    MeasureTheory.pdf.IsUniform (fun ω ↦ (-Complex.I) * X ω)
      (Metric.closedBall ((-Complex.I) * z₀) r) P :=
  isUniform_const_mul (by simp) hX

private lemma ae_ne_of_indep_uniform {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A B : Ω → ℂ} {s : Set ℂ}
    (hA : AEMeasurable A P) (hB : MeasureTheory.pdf.IsUniform B s P)
    (hAB : ProbabilityTheory.IndepFun A B P) :
    ∀ᵐ ω ∂P, A ω ≠ B ω := by
  rw [ae_iff]
  let diag : Set (ℂ × ℂ) := {p : ℂ × ℂ | p.1 = p.2}
  have hdiag_meas : MeasurableSet diag :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpre : {ω : Ω | ¬ A ω ≠ B ω} = (fun ω ↦ (A ω, B ω)) ⁻¹' diag := by
    ext ω
    simp [diag]
  rw [hpre, ← Measure.map_apply_of_aemeasurable (hA.prodMk hB.aemeasurable) hdiag_meas,
    hAB.map_prod_eq_prod_map_map hA hB.aemeasurable, Measure.prod_apply hdiag_meas]
  have hzero : ∀ a : ℂ, (P.map B) (Prod.mk a ⁻¹' diag) = 0 := fun a ↦ by
    have heq : Prod.mk a ⁻¹' diag = ({a} : Set ℂ) := by
      ext b
      simp [diag, eq_comm]
    rw [heq]
    exact hB.absolutelyContinuous (measure_singleton a)
  simp [hzero]

/-- Any countable family of independent planar uniform random variables is almost surely
injective. -/
theorem ae_injective_of_countable_indep_isUniform
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {Λ : Set ℂ} (hΛ : Λ.Countable) {s : Λ → Set ℂ} {Z : Λ → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ z : Λ, MeasureTheory.pdf.IsUniform (Z z) (s z) P) :
    ∀ᵐ ω ∂P, Function.Injective (fun z : Λ ↦ Z z ω) := by
  have : Countable Λ := hΛ.to_subtype
  have hall : ∀ p : {p : Λ × Λ // p.1 ≠ p.2}, ∀ᵐ ω ∂P, Z p.1.1 ω ≠ Z p.1.2 ω := fun p ↦
    ae_ne_of_indep_uniform (hUnif p.1.1).aemeasurable (hUnif p.1.2) (hIndep.indepFun p.2)
  filter_upwards [ae_all_iff.mpr hall] with ω hω z₁ z₂ heq
  by_contra hne
  exact hω ⟨(z₁, z₂), hne⟩ heq

/-! ### 2. Half-Plane and First-Quadrant Decompositions of Reflection-Invariant Lattices -/

/-- Every lattice `Λ ∈ reflectionInvariantLattices` is the union of its closed upper-half-plane
part `{z ∈ Λ | 0 ≤ z.im}` and its complex conjugate. -/
theorem upperHalf_union_conj_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) :
    {z ∈ Λ | 0 ≤ z.im} ∪ (starRingEnd ℂ '' {z ∈ Λ | 0 ≤ z.im}) = Λ := by
  ext z
  constructor
  · rintro (hz | ⟨w, hw, rfl⟩)
    · exact hz.1
    · exact conj_mem_of_mem_reflectionInvariantLattices hΛ hw.1
  · intro hz
    rcases le_or_gt 0 z.im with him | him
    · exact Or.inl ⟨hz, him⟩
    · refine Or.inr ⟨starRingEnd ℂ z, ⟨conj_mem_of_mem_reflectionInvariantLattices hΛ hz, ?_⟩,
        Complex.conj_conj z⟩
      simp only [Complex.conj_im]
      linarith

/-- If `Λ ∈ reflectionInvariantLattices` is a Liouville set for `BargmannFockSpace α`, then
`{z ∈ Λ | 0 ≤ z.im}` is a `1/2`-Liouville set for `BargmannFockSpace α`. -/
theorem isFockHalfLiouvilleSet_upperHalf_of_liouville {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) (hΛ_liouv : IsFockLiouvilleSet α Λ) :
    IsFockHalfLiouvilleSet α {z ∈ Λ | 0 ≤ z.im} := by
  rw [isFockHalfLiouvilleSet_iff, upperHalf_union_conj_of_mem_reflectionInvariantLattices hΛ]
  exact hΛ_liouv

/-- For every `Λ ∈ reflectionInvariantLattices`, the Klein-four reflection orbit of the punctured
closed first quadrant `{z ∈ Λ \ {0} | 0 ≤ z.re ∧ 0 ≤ z.im}` equals `Λ \ {0}`. -/
theorem firstQuadrant_orbit_of_mem_reflectionInvariantLattices {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) :
    let Λ₀ := {z ∈ Λ \ {0} | 0 ≤ z.re ∧ 0 ≤ z.im}
    Λ₀ ∪ (starRingEnd ℂ '' Λ₀) ∪ (Neg.neg '' Λ₀) ∪ (Neg.neg '' (starRingEnd ℂ '' Λ₀)) =
      Λ \ {0} := by
  intro Λ₀
  ext z
  constructor
  · rintro (((hz | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨_, ⟨w, hw, rfl⟩, rfl⟩)
    · exact hz.1
    · exact ⟨conj_mem_of_mem_reflectionInvariantLattices hΛ hw.1.1,
        by simpa using hw.1.2⟩
    · exact ⟨neg_mem_of_mem_reflectionInvariantLattices hΛ hw.1.1,
        neg_ne_zero.mpr hw.1.2⟩
    · exact ⟨neg_mem_of_mem_reflectionInvariantLattices hΛ
        (conj_mem_of_mem_reflectionInvariantLattices hΛ hw.1.1),
        neg_ne_zero.mpr (by simpa using hw.1.2)⟩
  · rintro ⟨hz, hz0⟩
    rcases le_total 0 z.re with hre | hre <;> rcases le_total 0 z.im with him | him
    · exact Or.inl (Or.inl (Or.inl ⟨⟨hz, hz0⟩, hre, him⟩))
    · refine Or.inl (Or.inl (Or.inr ⟨starRingEnd ℂ z,
        ⟨⟨conj_mem_of_mem_reflectionInvariantLattices hΛ hz, by simpa using hz0⟩, ?_, ?_⟩,
        Complex.conj_conj z⟩))
      · simpa using hre
      · simp only [Complex.conj_im]
        linarith
    · refine Or.inr ⟨starRingEnd ℂ (-starRingEnd ℂ z),
        ⟨-starRingEnd ℂ z, ⟨⟨neg_mem_of_mem_reflectionInvariantLattices hΛ
          (conj_mem_of_mem_reflectionInvariantLattices hΛ hz),
          neg_ne_zero.mpr (by simpa using hz0)⟩, ?_, ?_⟩, rfl⟩, ?_⟩
      · simp only [Complex.neg_re, Complex.conj_re]
        linarith
      · simpa using him
      · simp
    · refine Or.inl (Or.inr ⟨-z, ⟨⟨neg_mem_of_mem_reflectionInvariantLattices hΛ hz,
        neg_ne_zero.mpr hz0⟩, ?_, ?_⟩, neg_neg z⟩)
      · simp only [Complex.neg_re]
        linarith
      · simp only [Complex.neg_im]
        linarith

/-- If `Λ ∈ reflectionInvariantLattices` is a Liouville set for `BargmannFockSpace α`, then
`{z ∈ Λ \ {0} | 0 ≤ z.re ∧ 0 ≤ z.im}` is a `1/4`-Liouville set for `BargmannFockSpace α`. -/
theorem isFockQuarterLiouvilleSet_firstQuadrant_of_liouville {α : ℝ} [Fact (0 < α)] {Λ : Set ℂ}
    (hΛ : Λ ∈ reflectionInvariantLattices) (hΛ_liouv : IsFockLiouvilleSet α Λ) :
    IsFockQuarterLiouvilleSet α {z ∈ Λ \ {0} | 0 ≤ z.re ∧ 0 ≤ z.im} := by
  rw [isFockQuarterLiouvilleSet_iff, firstQuadrant_orbit_of_mem_reflectionInvariantLattices hΛ]
  simpa only [Metric.closedBall_zero] using hΛ_liouv.diff_closedBall 0

/-! ### 3. Random Gabor Phase Retrieval on `L²(ℝ)` from Three Perturbations -/

/-- Core random Gabor phase retrieval reduction on `L²(ℝ)`: if `2 * π < γ`, `Λ ⊆ ℂ` has bounded
closed-disk counts, `starRingEnd ℂ '' Λ` is a Liouville set for `BargmannFockSpace (4 * π)`, and
`(Z (z, ℓ))_{(z, ℓ) ∈ Λ × Fin 3}` are independent complex random variables uniformly distributed
on `Metric.closedBall z (exp (-γ ‖z‖²))`, then `{Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)}` is a
uniqueness set for Gabor phase retrieval in `L²(ℝ)` almost surely. -/
theorem ae_isGaborPhaseRetrievalSet_univ_of_liouville
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ_fin : Complex.HasBoundedDiskCounts Λ)
    (hΛ_liouv : IsFockLiouvilleSet (4 * Real.pi) (starRingEnd ℂ '' Λ))
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 3 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet Set.univ {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} := by
  let Λ' : Set ℂ := starRingEnd ℂ '' Λ
  have hΛ'_fin : Complex.HasBoundedDiskCounts Λ' :=
    Complex.hasBoundedDiskCounts_image_conj hΛ_fin
  have hw_mem : ∀ w : Λ', starRingEnd ℂ (w : ℂ) ∈ Λ := by
    rintro ⟨_, ⟨z, hz, rfl⟩⟩
    simpa only [Complex.conj_conj] using hz
  let g : Λ' × Fin 3 → Λ × Fin 3 := fun p ↦ (⟨starRingEnd ℂ p.1.1, hw_mem p.1⟩, p.2)
  have hg_inj : Function.Injective g := by
    rintro ⟨w₁, ℓ₁⟩ ⟨w₂, ℓ₂⟩ h
    have h1 : starRingEnd ℂ (w₁ : ℂ) = starRingEnd ℂ (w₂ : ℂ) :=
      congrArg (Subtype.val ∘ Prod.fst) h
    have h2 : ℓ₁ = ℓ₂ := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext ((starRingEnd ℂ).injective h1)) h2
  let W : Λ' × Fin 3 → Ω → ℂ := fun p ω ↦ starRingEnd ℂ (Z (g p) ω)
  have hIndep_W : ProbabilityTheory.iIndepFun W P :=
    (hIndep.precomp hg_inj).comp (fun _ ↦ starRingEnd ℂ)
      (fun _ ↦ Complex.continuous_conj.measurable)
  have hUnif_W : ∀ (w : Λ') (ℓ : Fin 3),
      MeasureTheory.pdf.IsUniform (W (w, ℓ))
        (Metric.closedBall (w : ℂ) (Real.exp (-γ * ‖(w : ℂ)‖ ^ 2))) P := fun w ℓ ↦ by
    simpa only [W, g, Complex.conj_conj, Complex.norm_conj] using
      isUniform_conj (hUnif ⟨starRingEnd ℂ w.1, hw_mem w⟩ ℓ)
  filter_upwards [ae_isFockPhaseRetrievalSet_of_hasBoundedDiskCounts_prod hγ hΛ_liouv hΛ'_fin
    hIndep_W hUnif_W] with ω hω
  refine isGaborPhaseRetrievalSet_univ_of_fock ?_
  have hset : starRingEnd ℂ '' {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 3)} =
      {W (w, ℓ) ω | (w : Λ') (ℓ : Fin 3)} := by
    ext v
    constructor
    · rintro ⟨_, ⟨z, ℓ, rfl⟩, rfl⟩
      refine ⟨⟨starRingEnd ℂ (z : ℂ), ⟨z.1, z.2, rfl⟩⟩, ℓ, ?_⟩
      have hsub : (⟨starRingEnd ℂ (starRingEnd ℂ (z : ℂ)),
          hw_mem ⟨starRingEnd ℂ (z : ℂ), ⟨z.1, z.2, rfl⟩⟩⟩ : Λ) = z :=
        Subtype.ext (Complex.conj_conj (z : ℂ))
      simp only [W, g, hsub]
    · rintro ⟨w, ℓ, rfl⟩
      exact ⟨Z (g (w, ℓ)) ω, ⟨⟨starRingEnd ℂ w.1, hw_mem w⟩, ℓ, rfl⟩, rfl⟩
  rwa [hset]

/-! ### 4. Random Gabor Phase Retrieval on `L²(ℝ, ℝ)` from Reflection-Invariant Lattices -/

private lemma injective_vec3 {α : Type*} {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a, b, c] := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · rfl
  · exact absurd hij hab
  · exact absurd hij hac
  · exact absurd hij hab.symm
  · rfl
  · exact absurd hij hbc
  · exact absurd hij hac.symm
  · exact absurd hij hbc.symm
  · rfl

/-- Random phase retrieval in `BargmannFockSpace α ∩ symConj` from one full perturbation and one
upper-half-plane perturbation of a reflection-invariant lattice `Λ` that is a Liouville set for
`BargmannFockSpace (4 * α)`. -/
theorem ae_isFockPhaseRetrievalSet_symConj_upperHalf_of_liouville
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symConj → (H : ℂ → ℂ) ∈ symConj →
      (∀ u ∈ {Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | (z : Λ) (_ : 0 ≤ (z : ℂ).im)},
        ‖F u‖ = ‖H u‖) →
      Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  let Λpos : Set ℂ := {z ∈ Λ | 0 ≤ z.im}
  have hΛpos_half : IsFockHalfLiouvilleSet (4 * α) Λpos :=
    isFockHalfLiouvilleSet_upperHalf_of_liouville hΛ hΛ_liouv
  have hΛpos_fin : Complex.HasBoundedDiskCounts Λpos :=
    (hasBoundedDiskCounts_of_mem_reflectionInvariantLattices hΛ).subset fun _ hz ↦ hz.1
  let β : ℝ := (γ - 2 * α) / 2
  have hβ_mem : β ∈ Set.Ioo 0 (γ - 2 * α) :=
    ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
  obtain ⟨hΛpos_count, hsum⟩ :=
    summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts hΛpos_fin hβ_mem.1
  let zMem : Λpos → Λ := fun z ↦ ⟨z.1, z.2.1⟩
  let zConjMem : Λpos → Λ := fun z ↦
    ⟨starRingEnd ℂ z.1, conj_mem_of_mem_reflectionInvariantLattices hΛ z.2.1⟩
  let A : Λpos → Ω → ℂ := fun z ω ↦ Z (zMem z, 0) ω
  let B : Λpos → Ω → ℂ := fun z ω ↦ Z (zMem z, 1) ω
  let C : Λpos → Ω → ℂ := fun z ω ↦ starRingEnd ℂ (Z (zConjMem z, 0) ω)
  have hA_unif : ∀ z : Λpos, MeasureTheory.pdf.IsUniform (A z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P :=
    fun z ↦ hUnif (zMem z) 0
  have hB_unif : ∀ z : Λpos, MeasureTheory.pdf.IsUniform (B z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P :=
    fun z ↦ hUnif (zMem z) 1
  have hC_unif : ∀ z : Λpos, MeasureTheory.pdf.IsUniform (C z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P := fun z ↦ by
    simpa only [C, zConjMem, Complex.conj_conj, Complex.norm_conj] using
      isUniform_conj (hUnif (zConjMem z) 0)
  have hprob : ∀ (z : Λpos) (ε : ℝ), 0 < ε →
      P {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} ≤ ENNReal.ofReal (4 * ε) := by
    intro z ε hε
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rcases eq_or_lt_of_le z.2.2 with hz_im | hz_im
    · have hz_im' : (z : ℂ).im = 0 := hz_im.symm
      have hconj_eq : zConjMem z = zMem z :=
        Subtype.ext (Complex.conj_eq_iff_im.mpr hz_im')
      have hC_eq : ∀ ω, C z ω = starRingEnd ℂ (A z ω) := fun ω ↦ by
        simp only [C, A, hconj_eq]
      have hAB_indep : ProbabilityTheory.IndepFun (A z) (B z) P :=
        hIndep.indepFun fun h ↦ h01 (congrArg Prod.snd h)
      have hset : {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} =
          {ω | triMiddleAngle (A z ω) (B z ω) (starRingEnd ℂ (A z ω)) < ε} := by
        ext ω
        simp only [Set.mem_ofPred_eq, hC_eq]
      rw [hset]
      exact prob_triMiddleAngle_conj_lt hz_im' (Real.exp_pos _) hAB_indep (hA_unif z)
        (hB_unif z) ε hε
    · have hz_ne : zConjMem z ≠ zMem z := by
        intro h
        have him := congrArg (Complex.im ∘ Subtype.val) h
        simp only [Function.comp_apply, zConjMem, zMem, Complex.conj_im] at him
        linarith
      let idx : Fin 3 → Λ × Fin 2 := ![(zMem z, 0), (zMem z, 1), (zConjMem z, 0)]
      have hidx_inj : Function.Injective idx :=
        injective_vec3 (fun h ↦ h01 (congrArg Prod.snd h))
          (fun h ↦ hz_ne.symm (congrArg Prod.fst h))
          (fun h ↦ h01.symm (congrArg Prod.snd h))
      let ψ : Fin 3 → ℂ → ℂ := ![id, id, starRingEnd ℂ]
      have hψ_meas : ∀ i : Fin 3, Measurable (ψ i) := fun i ↦ by
        fin_cases i
        · exact measurable_id
        · exact measurable_id
        · exact Complex.continuous_conj.measurable
      have hABC_indep : ProbabilityTheory.iIndepFun ![A z, B z, C z] P := by
        have hcomp := (hIndep.precomp hidx_inj).comp ψ hψ_meas
        have heq : (fun i : Fin 3 ↦ ψ i ∘ Z (idx i)) = ![A z, B z, C z] := by
          ext i ω
          fin_cases i <;> rfl
        rwa [heq] at hcomp
      exact prob_triMiddleAngle_lt_three_uniform (Real.exp_pos _) hABC_indep (hA_unif z)
        (hB_unif z) (hC_unif z) ε hε
  filter_upwards [ae_isFClose_of_countable_isUniform hΛpos_count hA_unif,
    ae_isFClose_of_countable_isUniform hΛpos_count hB_unif,
    ae_isFClose_of_countable_isUniform hΛpos_count hC_unif,
    ae_isAngleCondition_of_countable_mem hΛpos_count hβ_mem hsum hprob] with ω haω hbω hcω hangω
  let U : Set ℂ := {Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | (z : Λ) (_ : 0 ≤ (z : ℂ).im)}
  have hsub : Set.range (fun z ↦ A z ω) ∪ Set.range (fun z ↦ B z ω) ∪ Set.range (fun z ↦ C z ω) ⊆
      U ∪ (starRingEnd ℂ '' U) := by
    rintro _ ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩)
    · exact Or.inl (Or.inl ⟨zMem z, rfl⟩)
    · exact Or.inl (Or.inr ⟨zMem z, z.2.2, rfl⟩)
    · exact Or.inr ⟨Z (zConjMem z, 0) ω, Or.inl ⟨zConjMem z, rfl⟩, rfl⟩
  exact isFockPhaseRetrievalSet_symConj_of_halfLiouville hγ hΛpos_half haω hbω hcω hangω hsub

/-- Stronger upper-half-plane random Gabor phase retrieval reduction on `L²(ℝ, ℝ)`: for
`2 * π < γ`, `Λ ∈ reflectionInvariantLattices`, `IsFockLiouvilleSet (4 * π) Λ`, and independent
uniform perturbations `Z : Λ × Fin 2 → Ω → ℂ` on `Metric.closedBall z (exp (-γ ‖z‖²))`, the
three-quarter sample set `{Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | 0 ≤ z.im}` is a Gabor phase
retrieval uniqueness set in `realL2` almost surely. -/
theorem ae_isGaborPhaseRetrievalSet_realL2_upperHalf_of_liouville
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hΛ_liouv : IsFockLiouvilleSet (4 * Real.pi) Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet realL2
      ({Z (z, 0) ω | z : Λ} ∪ {Z (z, 1) ω | (z : Λ) (_ : 0 ≤ (z : ℂ).im)}) := by
  filter_upwards [ae_isFockPhaseRetrievalSet_symConj_upperHalf_of_liouville hγ hΛ hΛ_liouv
    hIndep hUnif] with ω hω
  refine isGaborPhaseRetrievalSet_realL2_of_fock_symConj fun F H hF hH heq ↦ hω F H hF hH ?_
  intro u hu
  rw [← norm_apply_conj_of_mem_symConj hF u, ← norm_apply_conj_of_mem_symConj hH u]
  exact heq (starRingEnd ℂ u) ⟨u, hu, rfl⟩

/-- Core random Gabor phase retrieval reduction on `L²(ℝ, ℝ)`: for `2 * π < γ`,
`Λ ∈ reflectionInvariantLattices`, `IsFockLiouvilleSet (4 * π) Λ`, and independent uniform
perturbations `Z : Λ × Fin 2 → Ω → ℂ` on `Metric.closedBall z (exp (-γ ‖z‖²))`, the two-branch
sample set `{Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 2)}` is a Gabor phase retrieval uniqueness set in
`realL2` almost surely. -/
theorem ae_isGaborPhaseRetrievalSet_realL2_of_liouville
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hΛ_liouv : IsFockLiouvilleSet (4 * Real.pi) Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ × Fin 2 → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ (z : Λ) (ℓ : Fin 2),
      MeasureTheory.pdf.IsUniform (Z (z, ℓ))
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, IsGaborPhaseRetrievalSet realL2 {Z (z, ℓ) ω | (z : Λ) (ℓ : Fin 2)} := by
  filter_upwards [ae_isGaborPhaseRetrievalSet_realL2_upperHalf_of_liouville hγ hΛ hΛ_liouv
    hIndep hUnif] with ω hω
  refine hω.mono ?_
  rintro _ (⟨z, rfl⟩ | ⟨z, -, rfl⟩)
  · exact ⟨z, 0, rfl⟩
  · exact ⟨z, 1, rfl⟩

/-! ### 5. Separated Single-Perturbation Random Gabor Phase Retrieval on `L²_e(ℝ, ℝ)` -/

/-- Random phase retrieval in `BargmannFockSpace α ∩ symEvenConj` from a single independent
uniform perturbation of `Λ ∈ reflectionInvariantLattices` when `Λ` is a Liouville set for
`BargmannFockSpace (4 * α)`. -/
theorem ae_isFockPhaseRetrievalSet_symEvenConj_of_liouville
    {α γ : ℝ} [Fact (0 < α)] (hγ : 2 * α < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hΛ_liouv : IsFockLiouvilleSet (4 * α) Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ z : Λ,
      MeasureTheory.pdf.IsUniform (Z z)
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, ∀ F H : Complex.BargmannFockSpace α,
      (F : ℂ → ℂ) ∈ symEvenConj → (H : ℂ → ℂ) ∈ symEvenConj →
      (∀ u ∈ Set.range (fun z : Λ ↦ Z z ω), ‖F u‖ = ‖H u‖) →
      Gabor.PhaseEquiv (F : ℂ → ℂ) (H : ℂ → ℂ) := by
  let Λ₀ : Set ℂ := {z ∈ Λ \ {0} | 0 ≤ z.re ∧ 0 ≤ z.im}
  have hΛ₀_quarter : IsFockQuarterLiouvilleSet (4 * α) Λ₀ :=
    isFockQuarterLiouvilleSet_firstQuadrant_of_liouville hΛ hΛ_liouv
  have hΛ₀_fin : Complex.HasBoundedDiskCounts Λ₀ :=
    (hasBoundedDiskCounts_of_mem_reflectionInvariantLattices hΛ).subset fun _ hz ↦ hz.1.1
  let β : ℝ := (γ - 2 * α) / 2
  have hβ_mem : β ∈ Set.Ioo 0 (γ - 2 * α) :=
    ⟨by dsimp only [β]; linarith, by dsimp only [β]; linarith⟩
  obtain ⟨hΛ₀_count, hsum⟩ :=
    summable_norm_mul_exp_neg_sq_of_hasBoundedDiskCounts hΛ₀_fin hβ_mem.1
  let zMem : Λ₀ → Λ := fun z ↦ ⟨z.1, z.2.1.1⟩
  let zConjMem : Λ₀ → Λ := fun z ↦
    ⟨starRingEnd ℂ z.1, conj_mem_of_mem_reflectionInvariantLattices hΛ z.2.1.1⟩
  let zNegMem : Λ₀ → Λ := fun z ↦
    ⟨-z.1, neg_mem_of_mem_reflectionInvariantLattices hΛ z.2.1.1⟩
  let A : Λ₀ → Ω → ℂ := fun z ω ↦ Z (zMem z) ω
  let B : Λ₀ → Ω → ℂ := fun z ω ↦ starRingEnd ℂ (Z (zConjMem z) ω)
  let C : Λ₀ → Ω → ℂ := fun z ω ↦ -Z (zNegMem z) ω
  have hA_unif : ∀ z : Λ₀, MeasureTheory.pdf.IsUniform (A z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P :=
    fun z ↦ hUnif (zMem z)
  have hB_unif : ∀ z : Λ₀, MeasureTheory.pdf.IsUniform (B z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P := fun z ↦ by
    simpa only [B, zConjMem, Complex.conj_conj, Complex.norm_conj] using
      isUniform_conj (hUnif (zConjMem z))
  have hC_unif : ∀ z : Λ₀, MeasureTheory.pdf.IsUniform (C z)
      (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P := fun z ↦ by
    simpa only [C, zNegMem, neg_neg, norm_neg] using isUniform_neg (hUnif (zNegMem z))
  have hprob : ∀ (z : Λ₀) (ε : ℝ), 0 < ε →
      P {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} ≤ ENNReal.ofReal (4 * ε) := by
    intro z ε hε
    have hz_ne0 : (z : ℂ) ≠ 0 := z.2.1.2
    rcases eq_or_lt_of_le z.2.2.1 with hz_re | hz_re
    · have hz_re' : (z : ℂ).re = 0 := hz_re.symm
      have hz_im : 0 < (z : ℂ).im :=
        lt_of_le_of_ne z.2.2.2 fun h ↦ hz_ne0 (Complex.ext hz_re' h.symm)
      have hconj_eq_neg : zConjMem z = zNegMem z :=
        Subtype.ext (by apply Complex.ext <;> simp [zConjMem, zNegMem, hz_re'])
      have hz_neg_ne : zNegMem z ≠ zMem z := fun h ↦ by
        have him := congrArg (Complex.im ∘ Subtype.val) h
        simp only [Function.comp_apply, zNegMem, zMem, Complex.neg_im] at him; linarith
      let U₁ : Ω → ℂ := fun ω ↦ (-Complex.I) * B z ω
      let U₂ : Ω → ℂ := fun ω ↦ (-Complex.I) * A z ω
      let w₀ : ℂ := (-Complex.I) * (z : ℂ)
      have hw₀_im : w₀.im = 0 := by simp [w₀, hz_re']
      have hconj_U₁ : ∀ ω, starRingEnd ℂ (U₁ ω) = (-Complex.I) * C z ω := fun ω ↦ by
        simp only [U₁, B, C, hconj_eq_neg, map_mul, map_neg, Complex.conj_I, Complex.conj_conj]
        ring
      have htri_eq : ∀ ω, triMiddleAngle (A z ω) (B z ω) (C z ω) =
          triMiddleAngle (U₁ ω) (U₂ ω) (starRingEnd ℂ (U₁ ω)) := fun ω ↦ by
        rw [← triMiddleAngle_const_mul (A z ω) (B z ω) (C z ω)
            (neg_ne_zero.mpr Complex.I_ne_zero),
          ← hconj_U₁ ω, triMiddleAngle_comm_12]
      have hU₁₂_indep : ProbabilityTheory.IndepFun U₁ U₂ P := by
        have h1 : Measurable (fun w : ℂ ↦ (-Complex.I) * starRingEnd ℂ w) :=
          (continuous_const.mul Complex.continuous_conj).measurable
        have h2 : Measurable (fun w : ℂ ↦ (-Complex.I) * w) :=
          (continuous_const.mul continuous_id).measurable
        simpa only [Function.comp_def, U₁, U₂, B, A, hconj_eq_neg] using
          (hIndep.indepFun hz_neg_ne).comp h1 h2
      have hset : {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} =
          {ω | triMiddleAngle (U₁ ω) (U₂ ω) (starRingEnd ℂ (U₁ ω)) < ε} := by
        ext ω; simp only [Set.mem_ofPred_eq]; rw [htri_eq ω]
      rw [hset]
      exact prob_triMiddleAngle_conj_lt hw₀_im (Real.exp_pos _) hU₁₂_indep
        (isUniform_mul_neg_I (hB_unif z)) (isUniform_mul_neg_I (hA_unif z)) ε hε
    · rcases eq_or_lt_of_le z.2.2.2 with hz_im | hz_im
      · have hz_im' : (z : ℂ).im = 0 := hz_im.symm
        have hconj_eq : zConjMem z = zMem z :=
          Subtype.ext (Complex.conj_eq_iff_im.mpr hz_im')
        have hB_eq : ∀ ω, B z ω = starRingEnd ℂ (A z ω) := fun ω ↦ by simp only [B, A, hconj_eq]
        have hz_ne_neg : zMem z ≠ zNegMem z := fun h ↦ by
          have hre := congrArg (Complex.re ∘ Subtype.val) h
          simp only [Function.comp_apply, zMem, zNegMem, Complex.neg_re] at hre; linarith
        have hAC_indep : ProbabilityTheory.IndepFun (A z) (C z) P :=
          (hIndep.indepFun hz_ne_neg).neg_right
        have hset : {ω | triMiddleAngle (A z ω) (B z ω) (C z ω) < ε} =
            {ω | triMiddleAngle (A z ω) (C z ω) (starRingEnd ℂ (A z ω)) < ε} := by
          ext ω; simp only [Set.mem_ofPred_eq]; rw [hB_eq ω, triMiddleAngle_comm_23]
        rw [hset]
        exact prob_triMiddleAngle_conj_lt hz_im' (Real.exp_pos _) hAC_indep (hA_unif z)
          (hC_unif z) ε hε
      · have h12 : zMem z ≠ zConjMem z := fun h ↦ by
          have him := congrArg (Complex.im ∘ Subtype.val) h
          simp only [Function.comp_apply, zMem, zConjMem, Complex.conj_im] at him; linarith
        have h13 : zMem z ≠ zNegMem z := fun h ↦ by
          have hre := congrArg (Complex.re ∘ Subtype.val) h
          simp only [Function.comp_apply, zMem, zNegMem, Complex.neg_re] at hre; linarith
        have h23 : zConjMem z ≠ zNegMem z := fun h ↦ by
          have hre := congrArg (Complex.re ∘ Subtype.val) h
          simp only [Function.comp_apply, zConjMem, zNegMem, Complex.conj_re,
            Complex.neg_re] at hre; linarith
        let idx : Fin 3 → Λ := ![zMem z, zConjMem z, zNegMem z]
        let ψ : Fin 3 → ℂ → ℂ := ![id, starRingEnd ℂ, Neg.neg]
        have hψ_meas : ∀ i : Fin 3, Measurable (ψ i) := fun i ↦ by
          fin_cases i
          · exact measurable_id
          · exact Complex.continuous_conj.measurable
          · exact measurable_neg
        have hABC_indep : ProbabilityTheory.iIndepFun ![A z, B z, C z] P := by
          have hcomp := (hIndep.precomp (injective_vec3 h12 h13 h23)).comp ψ hψ_meas
          have heq : (fun i : Fin 3 ↦ ψ i ∘ Z (idx i)) = ![A z, B z, C z] := by
            ext i ω; fin_cases i <;> rfl
          rwa [heq] at hcomp
        exact prob_triMiddleAngle_lt_three_uniform (Real.exp_pos _) hABC_indep (hA_unif z)
          (hB_unif z) (hC_unif z) ε hε
  filter_upwards [ae_isFClose_of_countable_isUniform hΛ₀_count hA_unif,
    ae_isFClose_of_countable_isUniform hΛ₀_count hB_unif,
    ae_isFClose_of_countable_isUniform hΛ₀_count hC_unif,
    ae_isAngleCondition_of_countable_mem hΛ₀_count hβ_mem hsum hprob] with ω haω hbω hcω hangω
  let U : Set ℂ := Set.range fun z : Λ ↦ Z z ω
  have hsub : Set.range (fun z ↦ A z ω) ∪ Set.range (fun z ↦ B z ω) ∪ Set.range (fun z ↦ C z ω) ⊆
      U ∪ (starRingEnd ℂ '' U) ∪ (Neg.neg '' U) ∪ (Neg.neg '' (starRingEnd ℂ '' U)) := by
    rintro _ ((⟨z, rfl⟩ | ⟨z, rfl⟩) | ⟨z, rfl⟩)
    · exact Or.inl (Or.inl (Or.inl ⟨zMem z, rfl⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨Z (zConjMem z) ω, ⟨zConjMem z, rfl⟩, rfl⟩))
    · exact Or.inl (Or.inr ⟨Z (zNegMem z) ω, ⟨zNegMem z, rfl⟩, rfl⟩)
  exact isFockPhaseRetrievalSet_symEvenConj_of_quarterLiouville hγ hΛ₀_quarter haω hbω hcω hangω
    hsub

/-- Core random Gabor phase retrieval and separation reduction on `L²_e(ℝ, ℝ)`: for `2 * π < γ`,
`Λ ∈ reflectionInvariantLattices`, `IsFockLiouvilleSet (4 * π) Λ`, and independent uniform
perturbations `Z : Λ → Ω → ℂ` on `Metric.closedBall z (exp (-γ ‖z‖²))`, the single perturbed
point set `Set.range (fun z : Λ ↦ Z z ω)` is both separated (`Metric.IsUniformlyDiscrete`) and a
uniqueness set for Gabor phase retrieval in `evenRealL2` almost surely. -/
theorem ae_separated_and_isGaborPhaseRetrievalSet_evenRealL2_of_liouville
    {γ : ℝ} (hγ : 2 * Real.pi < γ)
    {Λ : Set ℂ} (hΛ : Λ ∈ reflectionInvariantLattices)
    (hΛ_liouv : IsFockLiouvilleSet (4 * Real.pi) Λ)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : Λ → Ω → ℂ}
    (hIndep : ProbabilityTheory.iIndepFun Z P)
    (hUnif : ∀ z : Λ,
      MeasureTheory.pdf.IsUniform (Z z)
        (Metric.closedBall (z : ℂ) (Real.exp (-γ * ‖(z : ℂ)‖ ^ 2))) P) :
    ∀ᵐ ω ∂P, Metric.IsUniformlyDiscrete (Set.range fun z : Λ ↦ Z z ω) ∧
      IsGaborPhaseRetrievalSet evenRealL2 (Set.range fun z : Λ ↦ Z z ω) := by
  have hΛ_count : Λ.Countable := countable_of_mem_reflectionInvariantLattices hΛ
  have hΛ_ud : Metric.IsUniformlyDiscrete Λ :=
    isUniformlyDiscrete_of_mem_reflectionInvariantLattices hΛ
  have hγ_pos : 0 < γ := by linarith [Real.pi_pos]
  filter_upwards [ae_isFClose_of_countable_isUniform hΛ_count hUnif,
    ae_isFockPhaseRetrievalSet_symEvenConj_of_liouville hγ hΛ hΛ_liouv hIndep hUnif] with
      ω hclose hFock
  refine ⟨isUniformlyDiscrete_range_of_fClose_exp hΛ_ud hγ_pos hclose, ?_⟩
  refine isGaborPhaseRetrievalSet_evenRealL2_of_fock_symEvenConj fun F H hF hH heq ↦
    hFock F H hF hH ?_
  intro u hu
  rw [← (norm_apply_neg_conj_of_mem_symEvenConj hF u).1,
    ← (norm_apply_neg_conj_of_mem_symEvenConj hH u).1]
  exact heq (starRingEnd ℂ u) ⟨u, hu, rfl⟩

end Papers.arxiv_2308_00385

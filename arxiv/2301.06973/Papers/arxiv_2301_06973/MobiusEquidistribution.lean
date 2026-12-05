module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Angst, Dominique Malicet, Guillaume
   Poly, "Almost sure behavior of the critical points of random polynomials", arXiv:2301.06973v1,
   https://arxiv.org/abs/2301.06973v1, DOI: https://doi.org/10.1112/blms.12963. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Topology.Metrizable.Basic
public import Papers.arxiv_2301_06973.JensenInequality

import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Regular
import TauCeti.Topology.Instances.Matrix

/-!
# Möbius Parameter Spaces, Generic-Matrix Properties, and Equidistribution Lemmas

This module formalizes the parameter spaces and Lebesgue-type measures on the invertible affine
group $\mathcal{A}$ and Möbius group $\mathcal{M} = \mathrm{GL}_2(\mathbb{C})$ from Section 2.4
of Angst–Malicet–Poly, establishes quasi-measure-preserving properties of generic Möbius circle
parametrizations and affine left-multiplication, and proves the affine and Möbius uniqueness /
equidistribution lemmas on $\mathbb{C}$ and the Riemann sphere `OnePoint ℂ`, all in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2301.06973».instMeasurableSpaceUnitsComplex`,
  `Papers.«arxiv-2301.06973».instBorelSpaceUnitsComplex`: scoped Borel measurable space on
  $\mathbb{C}^\times$.
* `Papers.«arxiv-2301.06973».affineToPair`, `Papers.«arxiv-2301.06973».affineToGL`,
  `Papers.«arxiv-2301.06973».glToQuad`, `Papers.«arxiv-2301.06973».affineMeasure`,
  `Papers.«arxiv-2301.06973».mobiusMeasure`: open embeddings of $\mathcal{A} = \mathbb{C}^\times
  \times \mathbb{C}$ into $\mathbb{C}^2$ and $\mathcal{M} = \mathrm{GL}_2(\mathbb{C})$ into
  $\mathbb{C}^4$, together with their pullback Lebesgue measures $\lambda_{\mathcal{A}}$ and
  $\lambda_{\mathcal{M}}$, $\sigma$-finiteness, pushforward identities, and positivity on
  nonempty open sets.
* `Papers.«arxiv-2301.06973».ae_mobiusMeasure_entry00_ne_zero`,
  `Papers.«arxiv-2301.06973».ae_mobiusMeasure_entry10_ne_zero`,
  `Papers.«arxiv-2301.06973».ae_mobiusMeasure_norm_ne`: generic nonvanishing and circle-norm
  separation for $\lambda_{\mathcal{M}}$-almost every $u \in \mathrm{GL}_2(\mathbb{C})$.
* `Papers.«arxiv-2301.06973».mobiusInvZero`, `Papers.«arxiv-2301.06973».mobiusInvInfty`,
  `Papers.«arxiv-2301.06973».ae_mobiusMeasure_inv_smul_infty_not_atom`: formulas and
  quasi-measure-preserving properties for $u \mapsto u^{-1}(0)$ and $u \mapsto u^{-1}(\infty)$,
  and non-atomicity of $u^{-1}(\infty)$ for finite Borel measures on `OnePoint ℂ`.
* `Papers.«arxiv-2301.06973».mobiusCircleCenter`,
  `Papers.«arxiv-2301.06973».mobiusCircleRadius`,
  `Papers.«arxiv-2301.06973».inv_smul_unitCircle_eq_sphere`,
  `Papers.«arxiv-2301.06973».inv_smul_unitCircle_mem_sphere`,
  `Papers.«arxiv-2301.06973».quasiMeasurePreserving_mobiusCircleParam`: generic circle
  correspondence $u^{-1}(C) = C(a, r)$ and its quasi-measure-preserving transport to
  $\lambda_{\mathbb{C}} \otimes \lambda_{\mathbb{R}_+}$.
* `Papers.«arxiv-2301.06973».quasiMeasurePreserving_affine_mul_mobius`: left multiplication by
  any affine transformation is quasi-measure-preserving for $\lambda_{\mathcal{M}}$.
* `Papers.«arxiv-2301.06973».measure_le_of_forall_lintegral_le`,
  `Papers.«arxiv-2301.06973».le_of_ae_lintegral_negLogOnePoint_affine_le`,
  `Papers.«arxiv-2301.06973».eq_of_ae_lintegral_negLogOnePoint_affine_le_of_isProbabilityMeasure`,
  `Papers.«arxiv-2301.06973».le_of_ae_lintegral_negLogOnePoint_mobius_le`,
  `Papers.«arxiv-2301.06973».eq_of_ae_lintegral_negLogOnePoint_mobius_le_of_isProbabilityMeasure`:
  measure domination and equality criteria from $\log^- |u|$ expectations over generic affine
  and Möbius transformations.

## Source correspondence

* `main.tex`, Section 2.4 (`\mathcal{A}`, `\mathcal{M}`,
  lines 357–362): `affineToPair`, `affineToGL`, `glToQuad`, `affineMeasure`, `mobiusMeasure`.
* `main.tex`, Section 2.4, Lemma 2.6 (`\label{lem.affine}`,
  lines 458–482): `le_of_ae_lintegral_negLogOnePoint_affine_le`,
  `eq_of_ae_lintegral_negLogOnePoint_affine_le_of_isProbabilityMeasure`.
* `main.tex`, Section 2.4, Lemma 2.7 (`\label{lem.homo}`,
  lines 486–500): `le_of_ae_lintegral_negLogOnePoint_mobius_le`,
  `eq_of_ae_lintegral_negLogOnePoint_mobius_le_of_isProbabilityMeasure`.
-/

public section

open Complex Filter Function MeasureTheory Metric OnePoint Real Set
open scoped BoundedContinuousFunction ENNReal Matrix NNReal Topology

namespace Papers.arxiv_2301_06973

/-! ### 1. Affine & Möbius parameter spaces -/

/-- Borel measurable space on `ℂˣ`, scoped to `Papers.«arxiv-2301.06973»`. -/
noncomputable scoped instance instMeasurableSpaceUnitsComplex :
    MeasurableSpace ℂˣ :=
  borel ℂˣ

/-- `ℂˣ` is a `BorelSpace` under `instMeasurableSpaceUnitsComplex`. -/
scoped instance instBorelSpaceUnitsComplex : BorelSpace ℂˣ :=
  ⟨rfl⟩

private theorem secondCountableTopology_units_complex :
    SecondCountableTopology ℂˣ :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).isInducing.secondCountableTopology

private theorem secondCountableTopology_gl2_complex :
    SecondCountableTopology (GL (Fin 2) ℂ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin 2) (Fin 2) ℂ)).isInducing.secondCountableTopology

/-- Injection of the affine parameter space `ℂˣ × ℂ` into `ℂ × ℂ`. -/
noncomputable def affineToPair (a : ℂˣ × ℂ) : ℂ × ℂ :=
  ((a.1 : ℂ), a.2)

theorem affineToPair_def (a : ℂˣ × ℂ) : affineToPair a = ((a.1 : ℂ), a.2) := by rfl

@[simp, grind =]
theorem affineToPair_apply (a : ℂˣ × ℂ) : affineToPair a = ((a.1 : ℂ), a.2) := by rfl

private noncomputable def affineMatrix (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => α
    | 0, 1 => β
    | 1, 0 => 0
    | 1, 1 => 1

private theorem affineMatrix_mul (α₁ β₁ α₂ β₂ : ℂ) :
    affineMatrix α₁ β₁ * affineMatrix α₂ β₂ = affineMatrix (α₁ * α₂) (α₁ * β₂ + β₁) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem affineMatrix_one : affineMatrix 1 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [affineMatrix]

/-- Embedding of an invertible affine transformation `(α, β) ∈ ℂˣ × ℂ` as a `GL (Fin 2) ℂ`
matrix representing `z ↦ (α : ℂ) * z + β`. -/
noncomputable def affineToGL (a : ℂˣ × ℂ) : GL (Fin 2) ℂ where
  val := affineMatrix (a.1 : ℂ) a.2
  inv := affineMatrix ((a.1⁻¹ : ℂˣ) : ℂ) (-((a.1⁻¹ : ℂˣ) : ℂ) * a.2)
  val_inv := by rw [affineMatrix_mul]; simp [affineMatrix_one]
  inv_val := by rw [affineMatrix_mul]; simp [affineMatrix_one]

@[simp] theorem affineToGL_apply_zero_zero (a : ℂˣ × ℂ) :
    (affineToGL a : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (a.1 : ℂ) := by rfl

@[simp] theorem affineToGL_apply_zero_one (a : ℂˣ × ℂ) :
    (affineToGL a : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = a.2 := by rfl

@[simp] theorem affineToGL_apply_one_zero (a : ℂˣ × ℂ) :
    (affineToGL a : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by rfl

@[simp] theorem affineToGL_apply_one_one (a : ℂˣ × ℂ) :
    (affineToGL a : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by rfl

/-- Evaluation of `affineToGL a` on a finite point `z : ℂ` in `OnePoint ℂ`. -/
@[simp] theorem affineToGL_smul_coe (a : ℂˣ × ℂ) (z : ℂ) :
    affineToGL a • (z : OnePoint ℂ) = (((a.1 : ℂ) * z + a.2 : ℂ) : OnePoint ℂ) := by
  simp [OnePoint.smul_some_eq_ite]

/-- Evaluation of `affineToGL a` at `∞` in `OnePoint ℂ`. -/
@[simp] theorem affineToGL_smul_infty (a : ℂˣ × ℂ) :
    affineToGL a • (OnePoint.infty : OnePoint ℂ) = OnePoint.infty := by
  simp [OnePoint.smul_infty_eq_ite]

/-- Continuity of `affineToGL : ℂˣ × ℂ → GL (Fin 2) ℂ`. -/
@[fun_prop] theorem continuous_affineToGL : Continuous affineToGL := by
  rw [Units.continuous_iff]
  refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases j
  · exact Units.continuous_val.comp continuous_fst
  · exact continuous_snd
  · exact continuous_const
  · exact continuous_const
  · exact Units.continuous_coe_inv.comp continuous_fst
  · exact ((Units.continuous_coe_inv.comp continuous_fst).neg).mul continuous_snd
  · exact continuous_const
  · exact continuous_const

/-- Coordinate projection of `GL (Fin 2) ℂ` into `ℂ × ℂ × ℂ × ℂ`. -/
noncomputable def glToQuad (u : GL (Fin 2) ℂ) : ℂ × ℂ × ℂ × ℂ :=
  ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
    (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1)

theorem glToQuad_def (u : GL (Fin 2) ℂ) :
    glToQuad u = ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by rfl

@[simp, grind =] theorem glToQuad_apply (u : GL (Fin 2) ℂ) :
    glToQuad u = ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1,
      (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0, (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) := by rfl

/-- Lebesgue pullback measure `λ_A` on the invertible affine transformations `ℂˣ × ℂ`. -/
noncomputable def affineMeasure : Measure (ℂˣ × ℂ) := Measure.comap affineToPair volume

theorem affineMeasure_def : affineMeasure = Measure.comap affineToPair volume := by rfl

/-- Lebesgue pullback measure `λ_M` on the Möbius group `GL (Fin 2) ℂ`. -/
noncomputable def mobiusMeasure : Measure (GL (Fin 2) ℂ) := Measure.comap glToQuad volume

theorem mobiusMeasure_def : mobiusMeasure = Measure.comap glToQuad volume := by rfl

/-- `affineToPair : ℂˣ × ℂ → ℂ × ℂ` is an open embedding. -/
theorem isOpenEmbedding_affineToPair : Topology.IsOpenEmbedding affineToPair :=
  (IsOpenUnits.isOpenEmbedding_unitsVal (M := ℂ)).prodMap Topology.IsOpenEmbedding.id

/-- `affineToPair : ℂˣ × ℂ → ℂ × ℂ` is a measurable embedding. -/
theorem measurableEmbedding_affineToPair : MeasurableEmbedding affineToPair := by
  have _ : SecondCountableTopology ℂˣ := secondCountableTopology_units_complex
  exact isOpenEmbedding_affineToPair.measurableEmbedding

private theorem sigmaFinite_comap_of_measurableEmbedding {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β} (hf : MeasurableEmbedding f)
    (μ : Measure β) [SigmaFinite μ] : SigmaFinite (μ.comap f) := by
  refine ⟨⟨fun n ↦ f ⁻¹' (spanningSets μ n), fun _ ↦ mem_univ _, fun n ↦ ?_, ?_⟩⟩
  · rw [hf.comap_apply]
    exact (measure_mono (image_preimage_subset _ _)).trans_lt (measure_spanningSets_lt_top μ n)
  · rw [← preimage_iUnion, iUnion_spanningSets, preimage_univ]

/-- `affineMeasure` is `σ`-finite. -/
instance instSigmaFiniteAffineMeasure : SigmaFinite affineMeasure :=
  sigmaFinite_comap_of_measurableEmbedding measurableEmbedding_affineToPair volume

/-- Pushing forward `affineMeasure` along `affineToPair` recovers Lebesgue volume on `ℂ × ℂ`. -/
theorem map_affineToPair_affineMeasure : affineMeasure.map affineToPair = volume := by
  rw [affineMeasure_def, measurableEmbedding_affineToPair.map_comap]
  have hrange : (Set.range affineToPair)ᶜ = ({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set ℂ) := by
    ext ⟨α, β⟩
    simp only [mem_compl_iff, mem_range, Prod.exists, affineToPair_apply, Prod.mk.injEq,
      exists_eq_right, mem_prod, mem_singleton_iff, mem_univ, and_true]
    exact ⟨fun h ↦ by_contra fun h0 ↦ h ⟨Units.mk0 α h0, rfl⟩,
      fun h0 ⟨u, hu⟩ ↦ u.ne_zero (hu.trans h0)⟩
  have hnull : volume (Set.range affineToPair)ᶜ = 0 := by
    rw [hrange, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [Measure.restrict_congr_set (ae_eq_univ.mpr hnull), Measure.restrict_univ]

/-- `affineMeasure` is positive on nonempty open sets of `ℂˣ × ℂ`. -/
instance instIsOpenPosMeasureAffineMeasure : Measure.IsOpenPosMeasure affineMeasure := by
  have _ : SecondCountableTopology ℂˣ := secondCountableTopology_units_complex
  exact Measure.IsOpenPosMeasure.comap volume isOpenEmbedding_affineToPair

/-- Every nonempty open subset of `ℂˣ × ℂ` has strictly positive `affineMeasure`. -/
theorem isOpen_measure_pos_affineMeasure {U : Set (ℂˣ × ℂ)} (hU : IsOpen U) (hne : U.Nonempty) :
    0 < affineMeasure U :=
  hU.measure_pos affineMeasure hne

private noncomputable def matrixToQuadHomeo : Matrix (Fin 2) (Fin 2) ℂ ≃ₜ ℂ × ℂ × ℂ × ℂ where
  toFun M := (M 0 0, M 0 1, M 1 0, M 1 1)
  invFun q := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => q.1
    | 0, 1 => q.2.1
    | 1, 0 => q.2.2.1
    | 1, 1 => q.2.2.2
  left_inv M := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv q := by rcases q with ⟨a, b, c, d⟩; rfl
  continuous_toFun :=
    (continuous_id.matrix_elem 0 0).prodMk <|
      (continuous_id.matrix_elem 0 1).prodMk <|
        (continuous_id.matrix_elem 1 0).prodMk (continuous_id.matrix_elem 1 1)
  continuous_invFun := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · exact continuous_fst
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp (continuous_snd.comp continuous_snd)
    · exact continuous_snd.comp (continuous_snd.comp continuous_snd)

/-- `glToQuad : GL (Fin 2) ℂ → ℂ × ℂ × ℂ × ℂ` is an open embedding. -/
theorem isOpenEmbedding_glToQuad : Topology.IsOpenEmbedding glToQuad := by
  have hcomp : glToQuad =
      matrixToQuadHomeo ∘ (Units.val : GL (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ) := rfl
  rw [hcomp]
  exact matrixToQuadHomeo.isOpenEmbedding.comp IsOpenUnits.isOpenEmbedding_unitsVal

/-- `glToQuad : GL (Fin 2) ℂ → ℂ × ℂ × ℂ × ℂ` is a measurable embedding. -/
theorem measurableEmbedding_glToQuad : MeasurableEmbedding glToQuad := by
  have _ : SecondCountableTopology (GL (Fin 2) ℂ) := secondCountableTopology_gl2_complex
  exact isOpenEmbedding_glToQuad.measurableEmbedding

/-- `mobiusMeasure` is `σ`-finite. -/
instance instSigmaFiniteMobiusMeasure : SigmaFinite mobiusMeasure :=
  sigmaFinite_comap_of_measurableEmbedding measurableEmbedding_glToQuad volume

private theorem volume_det_eq_zero_null :
    volume {q : ℂ × ℂ × ℂ × ℂ | q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0} = 0 := by
  let S₀ : Set (ℂ × ℂ × ℂ × ℂ) := {q | q.1 = 0}
  let S₁ : Set (ℂ × ℂ × ℂ × ℂ) := {q | q.1 ≠ 0 ∧ q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0}
  have hsub : {q : ℂ × ℂ × ℂ × ℂ | q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0} ⊆ S₀ ∪ S₁ :=
    fun _ hq ↦ if h0 : _ then Or.inl h0 else Or.inr ⟨h0, hq⟩
  have hS₀ : volume S₀ = 0 := by
    have hS₀_eq : S₀ = ({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set (ℂ × ℂ × ℂ)) := by
      ext q; simp [S₀]
    rw [hS₀_eq, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hS₁_meas : MeasurableSet S₁ :=
    (isOpen_ne_fun continuous_fst continuous_const).measurableSet.inter
      ((isClosed_singleton.preimage (by fun_prop : Continuous fun q : ℂ × ℂ × ℂ × ℂ ↦
        q.1 * q.2.2.2 - q.2.1 * q.2.2.1)).measurableSet)
  have hS₁ : volume S₁ = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hS₁_meas]
    refine (lintegral_congr fun a ↦ ?_).trans lintegral_zero
    have hm_b : MeasurableSet (Prod.mk a ⁻¹' S₁) := measurable_prodMk_left hS₁_meas
    rw [Measure.volume_eq_prod, Measure.prod_apply hm_b]
    refine (lintegral_congr fun b ↦ ?_).trans lintegral_zero
    have hm_c : MeasurableSet (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' S₁)) := measurable_prodMk_left hm_b
    rw [Measure.volume_eq_prod, Measure.prod_apply hm_c]
    refine (lintegral_congr fun c ↦ ?_).trans lintegral_zero
    by_cases ha : a = 0
    · have hemp : Prod.mk c ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' S₁)) = ∅ := by
        ext d; simp [S₁, ha]
      rw [hemp, measure_empty]
    · have hsing : Prod.mk c ⁻¹' (Prod.mk b ⁻¹' (Prod.mk a ⁻¹' S₁)) = {b * c / a} := by
        ext d
        simp only [mem_preimage, mem_singleton_iff, mem_ofPred_eq, S₁, ha, ne_eq,
          not_false_eq_true, true_and]
        exact ⟨fun h ↦ eq_div_of_mul_eq ha (by linear_combination sub_eq_zero.mp h),
          fun h ↦ by subst h; field_simp [ha]; ring⟩
      rw [hsing, measure_singleton]
  exact measure_mono_null hsub (measure_union_null hS₀ hS₁)

/-- Pushing forward `mobiusMeasure` along `glToQuad` recovers Lebesgue volume on `ℂ × ℂ × ℂ × ℂ`. -/
theorem map_glToQuad_mobiusMeasure : mobiusMeasure.map glToQuad = volume := by
  rw [mobiusMeasure_def, measurableEmbedding_glToQuad.map_comap]
  have hrange : (Set.range glToQuad)ᶜ =
      {q : ℂ × ℂ × ℂ × ℂ | q.1 * q.2.2.2 - q.2.1 * q.2.2.1 = 0} := by
    ext q
    simp only [mem_compl_iff, mem_range, mem_ofPred_eq]
    constructor
    · intro hq
      by_contra hdet
      let M : Matrix (Fin 2) (Fin 2) ℂ := matrixToQuadHomeo.symm q
      have hM_det : M.det ≠ 0 := by simpa [M, matrixToQuadHomeo, Matrix.det_fin_two] using hdet
      refine hq ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero M hM_det, ?_⟩
      ext <;> simp [glToQuad, M, matrixToQuadHomeo]
    · rintro hdet ⟨u, rfl⟩
      have hudet : (u : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := u.det_ne_zero
      rw [Matrix.det_fin_two] at hudet
      exact hudet (by simpa [glToQuad] using hdet)
  have hnull : volume (Set.range glToQuad)ᶜ = 0 := by rw [hrange]; exact volume_det_eq_zero_null
  rw [Measure.restrict_congr_set (ae_eq_univ.mpr hnull), Measure.restrict_univ]

/-- `mobiusMeasure` is positive on nonempty open sets of `GL (Fin 2) ℂ`. -/
instance instIsOpenPosMeasureMobiusMeasure : Measure.IsOpenPosMeasure mobiusMeasure := by
  have _ : SecondCountableTopology (GL (Fin 2) ℂ) := secondCountableTopology_gl2_complex
  have _ : Measure.IsOpenPosMeasure (volume : Measure (ℂ × ℂ)) :=
    Measure.prod.instIsOpenPosMeasure
  have _ : Measure.IsOpenPosMeasure (volume : Measure (ℂ × ℂ × ℂ)) :=
    Measure.prod.instIsOpenPosMeasure
  have _ : Measure.IsOpenPosMeasure (volume : Measure (ℂ × ℂ × ℂ × ℂ)) :=
    Measure.prod.instIsOpenPosMeasure
  exact Measure.IsOpenPosMeasure.comap volume isOpenEmbedding_glToQuad

/-- Every nonempty open subset of `GL (Fin 2) ℂ` has strictly positive `mobiusMeasure`. -/
theorem isOpen_measure_pos_mobiusMeasure {U : Set (GL (Fin 2) ℂ)} (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < mobiusMeasure U :=
  hU.measure_pos mobiusMeasure hne

/-! ### 2. Generic-matrix properties & Quasi-Measure-Preserving maps -/

/-- For `mobiusMeasure`-almost every `u : GL (Fin 2) ℂ`, the top-left entry `u 0 0` is nonzero. -/
theorem ae_mobiusMeasure_entry00_ne_zero :
    ∀ᵐ (u : GL (Fin 2) ℂ) ∂mobiusMeasure, (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
  have hq : ∀ᵐ q : ℂ × ℂ × ℂ × ℂ ∂volume, q.1 ≠ 0 := by
    rw [ae_iff]
    have hset : {q : ℂ × ℂ × ℂ × ℂ | ¬ q.1 ≠ 0} =
        ({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set (ℂ × ℂ × ℂ)) := by ext q; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  rw [← map_glToQuad_mobiusMeasure, measurableEmbedding_glToQuad.ae_map_iff] at hq
  exact hq

/-- For `mobiusMeasure`-almost every `u : GL (Fin 2) ℂ`, the bottom-left entry `u 1 0` is
nonzero. -/
theorem ae_mobiusMeasure_entry10_ne_zero :
    ∀ᵐ (u : GL (Fin 2) ℂ) ∂mobiusMeasure, (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
  have hq : ∀ᵐ q : ℂ × ℂ × ℂ × ℂ ∂volume, q.2.2.1 ≠ 0 := by
    rw [ae_iff]
    have hset : {q : ℂ × ℂ × ℂ × ℂ | ¬ q.2.2.1 ≠ 0} =
        (Set.univ : Set ℂ) ×ˢ ((Set.univ : Set ℂ) ×ˢ
          (({(0 : ℂ)} : Set ℂ) ×ˢ (Set.univ : Set ℂ))) := by ext q; simp
    rw [hset, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod,
      Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul, mul_zero, mul_zero]
  rw [← map_glToQuad_mobiusMeasure, measurableEmbedding_glToQuad.ae_map_iff] at hq
  exact hq

private theorem volume_complex_norm_eq_null :
    volume {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = 0 := by
  have hm : MeasurableSet {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} :=
    (isClosed_eq continuous_fst.norm continuous_snd.norm).measurableSet
  rw [Measure.volume_eq_prod, Measure.prod_apply hm]
  refine (lintegral_congr fun α ↦ ?_).trans lintegral_zero
  have hsph : Prod.mk α ⁻¹' {p : ℂ × ℂ | ‖p.1‖ = ‖p.2‖} = Metric.sphere (0 : ℂ) ‖α‖ := by
    ext γ; simp [eq_comm]
  rw [hsph, Measure.addHaar_sphere]

/-- For `mobiusMeasure`-almost every `u : GL (Fin 2) ℂ`, `‖u 0 0‖ ≠ ‖u 1 0‖`. -/
theorem ae_mobiusMeasure_norm_ne :
    ∀ᵐ (u : GL (Fin 2) ℂ) ∂mobiusMeasure,
      ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ := by
  have hqmp : QuasiMeasurePreserving (fun q : ℂ × ℂ × ℂ × ℂ ↦ (q.1, q.2.2.1)) volume volume :=
    (QuasiMeasurePreserving.id volume).prodMap
      (Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_snd)
  have hq : ∀ᵐ q : ℂ × ℂ × ℂ × ℂ ∂volume, ‖q.1‖ ≠ ‖q.2.2.1‖ := by
    rw [ae_iff]; simpa using hqmp.preimage_null volume_complex_norm_eq_null
  rw [← map_glToQuad_mobiusMeasure, measurableEmbedding_glToQuad.ae_map_iff] at hq
  exact hq

private theorem gl_inv_entries (u : GL (Fin 2) ℂ) :
    ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ •
        Matrix.of fun i j : Fin 2 ↦ match i, j with
          | 0, 0 => (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1
          | 0, 1 => -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1
          | 1, 0 => -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0
          | 1, 1 => (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  rw [Matrix.coe_units_inv, Matrix.inv_def, Matrix.adjugate_fin_two, Ring.inverse_eq_inv']
  congr 1; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Generic preimage `u⁻¹(0) = -u₀₁ / u₀₀` for `u : GL (Fin 2) ℂ`. -/
noncomputable def mobiusInvZero (u : GL (Fin 2) ℂ) : ℂ :=
  -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0

theorem mobiusInvZero_def (u : GL (Fin 2) ℂ) :
    mobiusInvZero u =
      -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  rfl

@[simp, grind =]
theorem mobiusInvZero_apply (u : GL (Fin 2) ℂ) :
    mobiusInvZero u =
      -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  rfl

/-- When `u 0 0 ≠ 0`, `u⁻¹ • (0 : OnePoint ℂ)` equals `(mobiusInvZero u : OnePoint ℂ)`. -/
theorem inv_smul_zero_eq_coe_of_ne_zero {u : GL (Fin 2) ℂ}
    (h00 : (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0) :
    u⁻¹ • ((0 : ℂ) : OnePoint ℂ) = (mobiusInvZero u : OnePoint ℂ) := by
  rw [OnePoint.smul_some_eq_ite]
  have hinv := gl_inv_entries u
  have hd : ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ ≠ 0 := inv_ne_zero u.det_ne_zero
  have h11 : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
    rw [hinv]; rfl
  have h01 : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * -(u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 := by
    rw [hinv]; rfl
  have hden : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * 0 +
      ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := by
    rw [mul_zero, zero_add, h11]; exact mul_ne_zero hd h00
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden]
  congr 1
  rw [mul_zero, zero_add, mul_zero, zero_add, h01, h11, mul_div_mul_left _ _ hd,
    mobiusInvZero_apply]

private theorem quasiMeasurePreserving_complex_mulLeft {c : ℂ} (hc : c ≠ 0) :
    QuasiMeasurePreserving (fun z : ℂ ↦ c * z) volume volume := by
  let e : ℂ ≃ₗ[ℝ] ℂ :=
    { toFun := fun z ↦ c * z
      invFun := fun z ↦ c⁻¹ * z
      map_add' := fun x y ↦ mul_add c x y
      map_smul' := fun r x ↦ by simp [Complex.real_smul]; ring
      left_inv := fun z ↦ by simp [hc]
      right_inv := fun z ↦ by simp [hc] }
  exact Measure.LinearMap.quasiMeasurePreserving volume (e : ℂ →ₗ[ℝ] ℂ)
    (LinearEquiv.isUnit_det' e).ne_zero

private theorem quasiMeasurePreserving_neg_div_complex :
    QuasiMeasurePreserving (fun p : ℂ × ℂ ↦ -p.2 / p.1) volume volume := by
  refine QuasiMeasurePreserving.prod_of_right (by fun_prop) ?_
  have hne : ∀ᵐ a : ℂ ∂volume, a ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with a ha
  convert quasiMeasurePreserving_complex_mulLeft (neg_ne_zero.mpr (inv_ne_zero ha)) using 1
  ext b; ring

private theorem quasiMeasurePreserving_glToQuad :
    QuasiMeasurePreserving glToQuad mobiusMeasure volume :=
  ⟨measurableEmbedding_glToQuad.measurable.aemeasurable, by rw [map_glToQuad_mobiusMeasure]⟩

/-- `mobiusInvZero : GL (Fin 2) ℂ → ℂ` is quasi-measure-preserving from `mobiusMeasure` to
Lebesgue measure on `ℂ`. -/
theorem quasiMeasurePreserving_mobiusInvZero :
    QuasiMeasurePreserving mobiusInvZero mobiusMeasure (volume : Measure ℂ) := by
  have hcomp : mobiusInvZero =
      (fun p : ℂ × ℂ ↦ -p.2 / p.1) ∘ (fun q : ℂ × ℂ × ℂ × ℂ ↦ (q.1, q.2.1)) ∘ glToQuad := rfl
  rw [hcomp]
  exact quasiMeasurePreserving_neg_div_complex.comp
    (((QuasiMeasurePreserving.id volume).prodMap Measure.quasiMeasurePreserving_fst).comp
      quasiMeasurePreserving_glToQuad)

/-- Generic preimage `u⁻¹(∞) = -u₁₁ / u₁₀` for `u : GL (Fin 2) ℂ`. -/
noncomputable def mobiusInvInfty (u : GL (Fin 2) ℂ) : ℂ :=
  -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0

theorem mobiusInvInfty_def (u : GL (Fin 2) ℂ) :
    mobiusInvInfty u =
      -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  rfl

@[simp, grind =]
theorem mobiusInvInfty_apply (u : GL (Fin 2) ℂ) :
    mobiusInvInfty u =
      -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 / (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  rfl

/-- When `u 1 0 ≠ 0`, `u⁻¹ • (OnePoint.infty : OnePoint ℂ)` equals
`(mobiusInvInfty u : OnePoint ℂ)`. -/
theorem inv_smul_infty_eq_coe_of_ne_zero {u : GL (Fin 2) ℂ}
    (h10 : (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0) :
    u⁻¹ • (OnePoint.infty : OnePoint ℂ) = (mobiusInvInfty u : OnePoint ℂ) := by
  rw [OnePoint.smul_infty_eq_ite]
  have hinv := gl_inv_entries u
  have hd : ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ ≠ 0 := inv_ne_zero u.det_ne_zero
  have h00 : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1 := by
    rw [hinv]; rfl
  have h10' : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 =
      ((u : Matrix (Fin 2) (Fin 2) ℂ).det)⁻¹ * -(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
    rw [hinv]; rfl
  have hden : ((u⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 ≠ 0 := by
    rw [h10']; exact mul_ne_zero hd (neg_ne_zero.mpr h10)
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden]
  congr 1
  rw [h00, h10', mul_div_mul_left _ _ hd, div_neg, ← neg_div, mobiusInvInfty_apply]

/-- `mobiusInvInfty : GL (Fin 2) ℂ → ℂ` is quasi-measure-preserving from `mobiusMeasure` to
Lebesgue measure on `ℂ`. -/
theorem quasiMeasurePreserving_mobiusInvInfty :
    QuasiMeasurePreserving mobiusInvInfty mobiusMeasure (volume : Measure ℂ) := by
  have hcomp : mobiusInvInfty =
      (fun p : ℂ × ℂ ↦ -p.2 / p.1) ∘ (fun q : ℂ × ℂ × ℂ × ℂ ↦ (q.2.2.1, q.2.2.2)) ∘ glToQuad := rfl
  rw [hcomp]
  exact quasiMeasurePreserving_neg_div_complex.comp
    ((Measure.quasiMeasurePreserving_snd.comp Measure.quasiMeasurePreserving_snd).comp
      quasiMeasurePreserving_glToQuad)

/-- For any finite Borel measure `m` on `OnePoint ℂ`, `u⁻¹ • ∞` is almost surely not an atom of
`m` with respect to `mobiusMeasure`. -/
theorem ae_mobiusMeasure_inv_smul_infty_not_atom (m : Measure (OnePoint ℂ)) [IsFiniteMeasure m] :
    ∀ᵐ u ∂mobiusMeasure, m {u⁻¹ • (OnePoint.infty : OnePoint ℂ)} = 0 := by
  have hcount : Set.Countable {t : OnePoint ℂ | 0 < m {t}} := by
    simpa only [id_eq, Set.ofPred_eq_eq_singleton] using
      Measure.countable_meas_level_set_pos (μ := m) measurable_id
  let A : Set ℂ := ((↑) : ℂ → OnePoint ℂ) ⁻¹' {t : OnePoint ℂ | 0 < m {t}}
  have hA_null : volume A = 0 := (hcount.preimage OnePoint.coe_injective).measure_zero volume
  have hae_not_mem : ∀ᵐ u ∂mobiusMeasure, mobiusInvInfty u ∉ A := by
    rw [ae_iff]
    simpa [Set.preimage, A, pos_iff_ne_zero] using
      quasiMeasurePreserving_mobiusInvInfty.preimage_null hA_null
  filter_upwards [ae_mobiusMeasure_entry10_ne_zero, hae_not_mem] with u h10 hnot
  rw [inv_smul_infty_eq_coe_of_ne_zero h10]
  change ¬ 0 < m {(mobiusInvInfty u : OnePoint ℂ)} at hnot
  exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)

/-- Center of the Möbius circle `u⁻¹(C)` when `‖u 0 0‖ ≠ ‖u 1 0‖`. -/
noncomputable def mobiusCircleCenter (u : GL (Fin 2) ℂ) : ℂ :=
  -(star ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 -
      star ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) /
    (((‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 -
      ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 : ℝ) : ℂ))

theorem mobiusCircleCenter_def (u : GL (Fin 2) ℂ) :
    mobiusCircleCenter u =
      -(star ((u : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1 -
          star ((u : Matrix (Fin 2) (Fin 2) ℂ) 1 0) * (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1) /
        (((‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 -
          ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2 : ℝ) : ℂ)) := by
  rfl

/-- Radius of the Möbius circle `u⁻¹(C)` when `‖u 0 0‖ ≠ ‖u 1 0‖`. -/
noncomputable def mobiusCircleRadius (u : GL (Fin 2) ℂ) : ℝ :=
  ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
    |‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 - ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2|

theorem mobiusCircleRadius_def (u : GL (Fin 2) ℂ) :
    mobiusCircleRadius u =
      ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ /
        |‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 - ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖ ^ 2| := by
  rfl

private theorem norm_sq_sub_norm_sq_ne_zero {α γ : ℂ} (hnorm : ‖α‖ ≠ ‖γ‖) :
    ‖α‖ ^ 2 - ‖γ‖ ^ 2 ≠ 0 := by
  intro h
  exact hnorm ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp h))

/-- When `‖u 0 0‖ ≠ ‖u 1 0‖`, `mobiusCircleRadius u` is strictly positive. -/
theorem mobiusCircleRadius_pos {u : GL (Fin 2) ℂ}
    (hnorm : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖) :
    0 < mobiusCircleRadius u := by
  rw [mobiusCircleRadius_def]
  exact div_pos (norm_pos_iff.mpr u.det_ne_zero) (abs_pos.mpr (norm_sq_sub_norm_sq_ne_zero hnorm))

private theorem complex_mul_star_eq_ofReal_norm_sq (w : ℂ) :
    w * star w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
  have h := Complex.mul_conj w
  rw [Complex.normSq_eq_norm_sq] at h
  simpa using h

/-- For `‖u 0 0‖ ≠ ‖u 1 0‖`, a finite point `z : ℂ` maps under `u` into the unit circle
`Metric.sphere (0 : ℂ) 1` if and only if `z` lies on the circle with center `mobiusCircleCenter u`
and radius `mobiusCircleRadius u`. -/
theorem inv_smul_unitCircle_eq_sphere {u : GL (Fin 2) ℂ}
    (hnorm : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖)
    (z : ℂ) :
    u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 ↔
      z ∈ Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u) := by
  set α := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set β := (u : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set γ := (u : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set δ := (u : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  set D : ℝ := ‖α‖ ^ 2 - ‖γ‖ ^ 2
  have hD_ne : D ≠ 0 := norm_sq_sub_norm_sq_ne_zero hnorm
  have hDc_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
  have hdet_ne : α * δ - β * γ ≠ 0 := by simpa [Matrix.det_fin_two, α, β, γ, δ] using u.det_ne_zero
  have hcircle_iff : u • (z : OnePoint ℂ) ∈ ((↑) : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 ↔
      ‖α * z + β‖ ^ 2 = ‖γ * z + δ‖ ^ 2 := by
    rw [OnePoint.smul_some_eq_ite]
    by_cases hden : γ * z + δ = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hden h]
      simp only [mem_image, OnePoint.coe_ne_infty, and_false, exists_false, false_iff]
      intro hsq
      rw [hden, norm_zero] at hsq
      have hnum0 : α * z + β = 0 := by simpa using hsq
      apply hdet_ne
      linear_combination α * hden - γ * hnum0
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden]
      simp only [mem_image, OnePoint.coe_eq_coe, exists_eq_right, mem_sphere_iff_norm, sub_zero,
        norm_div]
      rw [div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden)]
      exact (sq_eq_sq₀ (norm_nonneg (α * z + β)) (norm_nonneg (γ * z + δ))).symm
  rw [hcircle_iff, mem_sphere_iff_norm,
    ← sq_eq_sq₀ (norm_nonneg _) (mobiusCircleRadius_pos hnorm).le]
  have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
    exact_mod_cast (complex_mul_star_eq_ofReal_norm_sq w).symm
  have hD_complex : (D : ℂ) = α * star α - γ * star γ := by
    simp only [D, Complex.ofReal_sub, Complex.ofReal_pow, hsq]
  have hc_mul : (D : ℂ) * mobiusCircleCenter u = -(star α * β - star γ * δ) := by
    rw [mobiusCircleCenter_def]; exact mul_div_cancel₀ _ hDc_ne
  have hid_complex :
      ((D : ℂ) * ((‖α * z + β‖ ^ 2 - ‖γ * z + δ‖ ^ 2 : ℝ) : ℂ) +
        ((‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 : ℝ) : ℂ)) =
      (((‖z - mobiusCircleCenter u‖ ^ 2 * D ^ 2 : ℝ) : ℂ)) := by
    have hdet_sq : ((‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 : ℝ) : ℂ) =
        (α * δ - β * γ) * (star α * star δ - star β * star γ) := by
      rw [Matrix.det_fin_two]; push_cast; rw [hsq]; simp only [star_sub, star_mul']; ring
    have hLHS1 : ((‖α * z + β‖ ^ 2 - ‖γ * z + δ‖ ^ 2 : ℝ) : ℂ) =
        (α * z + β) * (star α * star z + star β) -
          (γ * z + δ) * (star γ * star z + star δ) := by
      push_cast; rw [hsq, hsq]; simp only [star_add, star_mul']
    have hRHS : ((‖z - mobiusCircleCenter u‖ ^ 2 * D ^ 2 : ℝ) : ℂ) =
        ((D : ℂ) * (z - mobiusCircleCenter u)) * star ((D : ℂ) * (z - mobiusCircleCenter u)) := by
      have hmul := complex_mul_star_eq_ofReal_norm_sq ((D : ℂ) * (z - mobiusCircleCenter u))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm (D ^ 2)] at hmul
      simpa using hmul.symm
    have hfac1 : (D : ℂ) * (z - mobiusCircleCenter u) =
        (α * star α - γ * star γ) * z + (star α * β - star γ * δ) := by
      rw [mul_sub, hc_mul, hD_complex]; ring
    have hfac2 : star ((D : ℂ) * (z - mobiusCircleCenter u)) =
        (α * star α - γ * star γ) * star z + (α * star β - γ * star δ) := by
      rw [hfac1]; simp only [star_add, star_sub, star_mul', star_star]; ring
    rw [hD_complex, hLHS1, hdet_sq, hRHS, hfac2, hfac1]; ring
  have hid_real :
      D * (‖α * z + β‖ ^ 2 - ‖γ * z + δ‖ ^ 2) + ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 =
        ‖z - mobiusCircleCenter u‖ ^ 2 * D ^ 2 := by
    exact_mod_cast hid_complex
  have hR_sq : (mobiusCircleRadius u) ^ 2 = ‖(u : Matrix (Fin 2) (Fin 2) ℂ).det‖ ^ 2 / D ^ 2 := by
    rw [mobiusCircleRadius_def, div_pow, sq_abs]
  rw [hR_sq]
  have hD2 : D ^ 2 ≠ 0 := pow_ne_zero 2 hD_ne
  constructor
  · intro h
    rw [sub_eq_zero.mpr h, mul_zero, zero_add] at hid_real
    exact eq_div_of_mul_eq hD2 hid_real.symm
  · intro h
    rw [(eq_div_iff hD2).mp h] at hid_real
    have hmul0 : D * (‖α * z + β‖ ^ 2 - ‖γ * z + δ‖ ^ 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hD_ne)

/-- When `‖u 0 0‖ ≠ ‖u 1 0‖`, every `w ∈ Metric.sphere (0 : ℂ) 1` has a finite preimage
`z ∈ Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u)` satisfying
`u⁻¹ • (w : OnePoint ℂ) = (z : OnePoint ℂ)`. -/
theorem inv_smul_unitCircle_mem_sphere {u : GL (Fin 2) ℂ}
    (hnorm : ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ≠ ‖(u : Matrix (Fin 2) (Fin 2) ℂ) 1 0‖)
    {w : ℂ} (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    ∃ z ∈ Metric.sphere (mobiusCircleCenter u) (mobiusCircleRadius u),
      u⁻¹ • (w : OnePoint ℂ) = (z : OnePoint ℂ) := by
  have hne_inf : u⁻¹ • (w : OnePoint ℂ) ≠ OnePoint.infty := by
    intro hinf
    have hwinf : (w : OnePoint ℂ) = u • (OnePoint.infty : OnePoint ℂ) := by
      calc (w : OnePoint ℂ) = u • (u⁻¹ • (w : OnePoint ℂ)) := (smul_inv_smul u _).symm
        _ = u • OnePoint.infty := by rw [hinf]
    rw [OnePoint.smul_infty_eq_ite] at hwinf
    split_ifs at hwinf with h10
    · exact OnePoint.coe_ne_infty w hwinf
    · rw [OnePoint.coe_eq_coe] at hwinf
      have hw1 : ‖w‖ = 1 := by simpa [mem_sphere_iff_norm] using hw
      rw [hwinf, norm_div] at hw1
      exact hnorm (eq_of_div_eq_one hw1)
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.mp hne_inf
  refine ⟨z, ?_, hz.symm⟩
  rw [← inv_smul_unitCircle_eq_sphere hnorm]
  exact ⟨w, hw, by rw [hz, smul_inv_smul]⟩

private theorem measurable_complex_polarCoord_symm : Measurable Complex.polarCoord.symm := by
  have h : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
    ext p; exact Complex.polarCoord_symm_apply p
  rw [h]; fun_prop

private theorem quasiMeasurePreserving_norm_complex :
    QuasiMeasurePreserving (fun w : ℂ ↦ ‖w‖) volume (volume.restrict (Set.Ioi 0)) := by
  refine ⟨continuous_norm.measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply continuous_norm.measurable hs]
  rw [Measure.restrict_apply hs] at hs0
  have hpol := Complex.lintegral_comp_polarCoord_symm
    (((fun a : ℂ ↦ ‖a‖) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞))
  rw [lintegral_indicator (continuous_norm.measurable hs)] at hpol
  simp only [Pi.one_apply, lintegral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    one_mul, smul_eq_mul] at hpol
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * ((fun a : ℂ ↦ ‖a‖) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞)
        (Complex.polarCoord.symm p) ∂volume =
    volume ((fun a : ℂ ↦ ‖a‖) ⁻¹' s) at hpol
  rw [← hpol, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * ((fun a : ℂ ↦ ‖a‖) ⁻¹' s).indicator (1 : ℂ → ℝ≥0∞)
        (Complex.polarCoord.symm p) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
      ((measurable_one.indicator (continuous_norm.measurable hs)).comp
        measurable_complex_polarCoord_symm)
  rw [lintegral_prod _ hmeas.aemeasurable,
    lintegral_eq_zero_iff' hmeas.lintegral_prod_right'.aemeasurable]
  have hzero : ∀ᵐ r ∂(volume.restrict (Set.Ioi 0)), r ∉ s := by
    rw [ae_iff]
    simp only [not_not]
    rw [Measure.restrict_apply' measurableSet_Ioi]
    exact hs0
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hzero] with r hrIoi hr_not_s
  rw [Pi.zero_apply]
  refine (lintegral_congr fun θ ↦ ?_).trans lintegral_zero
  have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
    rw [Complex.norm_polarCoord_symm, abs_of_pos hrIoi]
  have hnot : Complex.polarCoord.symm (r, θ) ∉ (fun a : ℂ ↦ ‖a‖) ⁻¹' s := by
    rw [mem_preimage, hnorm]
    exact hr_not_s
  rw [Set.indicator_of_notMem hnot, mul_zero]

private theorem quasiMeasurePreserving_div_pos_Ioi {d : ℝ} (hd : 0 < d) :
    QuasiMeasurePreserving (fun r : ℝ ↦ r / d)
      (volume.restrict (Set.Ioi 0)) (volume.restrict (Set.Ioi 0)) := by
  have hm : Measurable (fun r : ℝ ↦ r / d) := by fun_prop
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  rw [Measure.restrict_apply hs] at hs0
  have hpre : ((fun r : ℝ ↦ r / d) ⁻¹' s) ∩ Set.Ioi 0 =
      (fun r : ℝ ↦ d⁻¹ * r) ⁻¹' (s ∩ Set.Ioi 0) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, div_eq_mul_inv, mul_comm r d⁻¹]
    exact ⟨fun ⟨hrs, hr⟩ ↦ ⟨hrs, mul_pos (inv_pos.mpr hd) hr⟩,
      fun ⟨hrs, hr⟩ ↦ ⟨hrs, pos_of_mul_pos_right hr (inv_pos.mpr hd).le⟩⟩
  rw [hpre]
  exact (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hd.ne')).preimage_null hs0

private theorem quasiMeasurePreserving_circleSlice {α γ : ℂ} (hnorm : ‖α‖ ≠ ‖γ‖) :
    QuasiMeasurePreserving
      (fun p : ℂ × ℂ ↦
        (-(star α * p.1 - star γ * p.2) / (((‖α‖ ^ 2 - ‖γ‖ ^ 2 : ℝ) : ℂ)),
          ‖α * p.2 - γ * p.1‖ / |‖α‖ ^ 2 - ‖γ‖ ^ 2|))
      volume ((volume : Measure ℂ).prod (volume.restrict (Set.Ioi 0))) := by
  set D : ℝ := ‖α‖ ^ 2 - ‖γ‖ ^ 2
  have hD_ne : D ≠ 0 := norm_sq_sub_norm_sq_ne_zero hnorm
  have hDc_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD_ne
  have hD_eq : ((D : ℂ)) = star α * α - star γ * γ := by
    have hsq (w : ℂ) : (‖w‖ : ℂ) ^ 2 = w * star w := by
      exact_mod_cast (complex_mul_star_eq_ofReal_norm_sq w).symm
    simp only [D, Complex.ofReal_sub, Complex.ofReal_pow, hsq]; ring
  let L₀ : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ) :=
    { toFun := fun p ↦ (star α * p.1 - star γ * p.2, α * p.2 - γ * p.1)
      invFun := fun w ↦
        ((α * w.1 + star γ * w.2) / (D : ℂ), (γ * w.1 + star α * w.2) / (D : ℂ))
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c p ↦ by ext <;> simp <;> ring
      left_inv := fun ⟨p₁, p₂⟩ ↦ by
        ext <;> dsimp
        · calc (α * (star α * p₁ - star γ * p₂) + star γ * (α * p₂ - γ * p₁)) / (D : ℂ)
              = ((star α * α - star γ * γ) * p₁) / (D : ℂ) := by ring
            _ = p₁ := by rw [← hD_eq, mul_div_cancel_left₀ _ hDc_ne]
        · calc (γ * (star α * p₁ - star γ * p₂) + star α * (α * p₂ - γ * p₁)) / (D : ℂ)
              = ((star α * α - star γ * γ) * p₂) / (D : ℂ) := by ring
            _ = p₂ := by rw [← hD_eq, mul_div_cancel_left₀ _ hDc_ne]
      right_inv := fun ⟨w₁, w₂⟩ ↦ by
        ext <;> dsimp
        · calc star α * ((α * w₁ + star γ * w₂) / (D : ℂ)) -
                star γ * ((γ * w₁ + star α * w₂) / (D : ℂ))
              = ((star α * α - star γ * γ) * w₁) / (D : ℂ) := by ring
            _ = w₁ := by rw [← hD_eq, mul_div_cancel_left₀ _ hDc_ne]
        · calc α * ((γ * w₁ + star α * w₂) / (D : ℂ)) -
                γ * ((α * w₁ + star γ * w₂) / (D : ℂ))
              = ((star α * α - star γ * γ) * w₂) / (D : ℂ) := by ring
            _ = w₂ := by rw [← hD_eq, mul_div_cancel_left₀ _ hDc_ne] }
  let Lℝ : (ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ) := L₀.restrictScalars ℝ
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hL : QuasiMeasurePreserving Lℝ volume volume :=
    Measure.LinearMap.quasiMeasurePreserving volume (Lℝ : ℂ × ℂ →ₗ[ℝ] ℂ × ℂ)
      (LinearEquiv.isUnit_det' Lℝ).ne_zero
  have hg1 : QuasiMeasurePreserving (fun w₁ : ℂ ↦ -w₁ / (D : ℂ)) volume volume := by
    convert quasiMeasurePreserving_complex_mulLeft (neg_ne_zero.mpr (inv_ne_zero hDc_ne)) using 1
    ext w₁; ring
  have hg2 : QuasiMeasurePreserving (fun w₂ : ℂ ↦ ‖w₂‖ / |D|) volume
      (volume.restrict (Set.Ioi 0)) :=
    (quasiMeasurePreserving_div_pos_Ioi (abs_pos.mpr hD_ne)).comp
      quasiMeasurePreserving_norm_complex
  exact (hg1.prodMap hg2).comp hL

private theorem measurePreserving_prodAssoc_volume {α β γ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    [SFinite (volume : Measure α)] [SFinite (volume : Measure β)]
    [SFinite (volume : Measure γ)] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × β × γ) volume volume :=
  ⟨MeasurableEquiv.prodAssoc.measurable,
    by simpa only [Measure.volume_eq_prod] using Measure.prodAssoc_prod⟩

/-- The Möbius circle parametrization `u ↦ (mobiusCircleCenter u, mobiusCircleRadius u)` is
quasi-measure-preserving from `mobiusMeasure` to `volume.prod (volume.restrict (Set.Ioi 0))`. -/
theorem quasiMeasurePreserving_mobiusCircleParam :
    QuasiMeasurePreserving (fun u ↦ (mobiusCircleCenter u, mobiusCircleRadius u))
      mobiusMeasure ((volume : Measure ℂ).prod (volume.restrict (Set.Ioi 0))) := by
  let Φ : (ℂ × ℂ) × (ℂ × ℂ) → ℂ × ℝ := fun ⟨⟨α, γ⟩, ⟨β, δ⟩⟩ ↦
    (-(star α * β - star γ * δ) / (((‖α‖ ^ 2 - ‖γ‖ ^ 2 : ℝ) : ℂ)),
      ‖α * δ - γ * β‖ / |‖α‖ ^ 2 - ‖γ‖ ^ 2|)
  have hΦ_meas : Measurable Φ := by
    have hα : Measurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.1.1) := measurable_fst.comp measurable_fst
    have hγ : Measurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.1.2) := measurable_snd.comp measurable_fst
    have hβ : Measurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.2.1) := measurable_fst.comp measurable_snd
    have hδ : Measurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ x.2.2) := measurable_snd.comp measurable_snd
    have hD : Measurable (fun x : (ℂ × ℂ) × (ℂ × ℂ) ↦ ‖x.1.1‖ ^ 2 - ‖x.1.2‖ ^ 2) :=
      (hα.norm.pow_const 2).sub (hγ.norm.pow_const 2)
    refine Measurable.prodMk ?_ ?_
    · exact ((((Complex.continuous_conj.measurable.comp hα).mul hβ).sub
          ((Complex.continuous_conj.measurable.comp hγ).mul hδ)).neg).div
        (Complex.measurable_ofReal.comp hD)
    · exact ((hα.mul hδ).sub (hγ.mul hβ)).norm.div (continuous_abs.measurable.comp hD)
  have hΦ_qmp : QuasiMeasurePreserving Φ
      ((volume : Measure (ℂ × ℂ)).prod (volume : Measure (ℂ × ℂ)))
      ((volume : Measure ℂ).prod (volume.restrict (Set.Ioi 0))) := by
    refine QuasiMeasurePreserving.prod_of_right hΦ_meas.aemeasurable ?_
    have hae : ∀ᵐ p : ℂ × ℂ ∂volume, ‖p.1‖ ≠ ‖p.2‖ := by
      rw [ae_iff]; simpa using volume_complex_norm_eq_null
    filter_upwards [hae] with ⟨α, γ⟩ hnorm
    exact quasiMeasurePreserving_circleSlice hnorm
  let e_swap : (ℂ × ℂ × ℂ × ℂ) ≃ᵐ ((ℂ × ℂ) × (ℂ × ℂ)) :=
    ((MeasurableEquiv.refl ℂ).prodCongr
      (MeasurableEquiv.prodAssoc.symm.trans
        (((MeasurableEquiv.prodComm).prodCongr (MeasurableEquiv.refl ℂ)).trans
          MeasurableEquiv.prodAssoc))).trans MeasurableEquiv.prodAssoc.symm
  have he_mp : MeasurePreserving e_swap volume
      ((volume : Measure (ℂ × ℂ)).prod (volume : Measure (ℂ × ℂ))) := by
    have mp1 := (measurePreserving_prodAssoc_volume (α := ℂ) (β := ℂ) (γ := ℂ)).symm
      MeasurableEquiv.prodAssoc
    have mp2 : MeasurePreserving
        ((MeasurableEquiv.prodComm (α := ℂ) (β := ℂ)).prodCongr (MeasurableEquiv.refl ℂ))
        volume volume :=
      Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
    have mp3 := measurePreserving_prodAssoc_volume (α := ℂ) (β := ℂ) (γ := ℂ)
    have mp4 := (measurePreserving_prodAssoc_volume (α := ℂ) (β := ℂ) (γ := ℂ × ℂ)).symm
      MeasurableEquiv.prodAssoc
    convert mp4.comp ((MeasurePreserving.id volume).prod (mp3.comp (mp2.comp mp1)))
    ext ⟨a, b, c, d⟩ <;> rfl
  have he_swap_apply (α β γ δ : ℂ) : e_swap (α, β, γ, δ) = ((α, γ), (β, δ)) := rfl
  have hcomp : (fun u ↦ (mobiusCircleCenter u, mobiusCircleRadius u)) =
      Φ ∘ e_swap ∘ glToQuad := by
    ext u
    · simp [Φ, he_swap_apply, mobiusCircleCenter_def, glToQuad_apply]
    · simp only [Function.comp_apply, glToQuad_apply, he_swap_apply, mobiusCircleRadius_def,
        Matrix.det_fin_two]
      congr 2; ring
  rw [hcomp]
  exact hΦ_qmp.comp (he_mp.quasiMeasurePreserving.comp quasiMeasurePreserving_glToQuad)

/-- Left multiplication by `affineToGL a` is quasi-measure-preserving for `mobiusMeasure`. -/
theorem quasiMeasurePreserving_affine_mul_mobius (a : ℂˣ × ℂ) :
    QuasiMeasurePreserving (fun v : GL (Fin 2) ℂ ↦ affineToGL a * v)
      mobiusMeasure mobiusMeasure := by
  have hm : Measurable (fun v : GL (Fin 2) ℂ ↦ affineToGL a * v) :=
    (continuous_const.mul continuous_id).measurable
  let L₀ : (ℂ × ℂ × ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ × ℂ × ℂ) :=
    { toFun := fun q ↦
        ((a.1 : ℂ) * q.1 + a.2 * q.2.2.1, (a.1 : ℂ) * q.2.1 + a.2 * q.2.2.2, q.2.2.1, q.2.2.2)
      invFun := fun q ↦
        (((a.1⁻¹ : ℂˣ) : ℂ) * (q.1 - a.2 * q.2.2.1),
          ((a.1⁻¹ : ℂˣ) : ℂ) * (q.2.1 - a.2 * q.2.2.2), q.2.2.1, q.2.2.2)
      map_add' := fun p q ↦ by ext <;> simp <;> ring
      map_smul' := fun c q ↦ by ext <;> simp <;> ring
      left_inv := fun ⟨x, y, z, w⟩ ↦ by ext <;> simp
      right_inv := fun ⟨x, y, z, w⟩ ↦ by ext <;> simp [mul_sub, ← mul_assoc] }
  let Lℝ : (ℂ × ℂ × ℂ × ℂ) ≃ₗ[ℝ] (ℂ × ℂ × ℂ × ℂ) := L₀.restrictScalars ℝ
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ × ℂ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ × ℂ × ℂ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hL : QuasiMeasurePreserving Lℝ volume volume :=
    Measure.LinearMap.quasiMeasurePreserving volume (Lℝ : ℂ × ℂ × ℂ × ℂ →ₗ[ℝ] ℂ × ℂ × ℂ × ℂ)
      (LinearEquiv.isUnit_det' Lℝ).ne_zero
  have hcomm : ∀ v : GL (Fin 2) ℂ, glToQuad (affineToGL a * v) = Lℝ (glToQuad v) := by
    intro v
    simp only [glToQuad_apply, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply,
      Fin.sum_univ_two, affineToGL_apply_zero_zero, affineToGL_apply_zero_one,
      affineToGL_apply_one_zero, affineToGL_apply_one_one, zero_mul, one_mul, zero_add]
    rfl
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hm hs]
  rw [mobiusMeasure_def, measurableEmbedding_glToQuad.comap_apply] at hs0 ⊢
  have hsub : glToQuad '' ((fun v : GL (Fin 2) ℂ ↦ affineToGL a * v) ⁻¹' s) ⊆
      Lℝ ⁻¹' (glToQuad '' s) := by
    rintro _ ⟨v, hv, rfl⟩
    rw [mem_preimage, ← hcomm v]
    exact mem_image_of_mem _ hv
  exact measure_mono_null hsub (hL.preimage_null hs0)

/-! ### 3. Uniqueness and equidistribution lemmas -/

/-- A finite Borel measure `m₁` on a pseudometrizable space is bounded by `m₂` whenever
`∫⁻ f dm₁ ≤ ∫⁻ f dm₂` for all nonnegative bounded continuous functions `f : X →ᵇ ℝ≥0`. -/
theorem measure_le_of_forall_lintegral_le {X : Type*} [TopologicalSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {m₁ m₂ : Measure X} [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h : ∀ f : X →ᵇ ℝ≥0, ∫⁻ x, f x ∂m₁ ≤ ∫⁻ x, f x ∂m₂) : m₁ ≤ m₂ := by
  have hclosed : ∀ F : Set X, IsClosed F → m₁ F ≤ m₂ F := fun F hF ↦
    le_of_tendsto_of_tendsto (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF m₁)
      (HasOuterApproxClosed.tendsto_lintegral_apprSeq hF m₂)
      (Eventually.of_forall fun n ↦ h (hF.apprSeq n))
  have hopen : ∀ U : Set X, IsOpen U → m₁ U ≤ m₂ U := by
    intro U hU
    let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    rcases hU.exists_iUnion_isClosed with ⟨F, F_closed, -, rfl, F_mono⟩
    rw [F_mono.measure_iUnion, F_mono.measure_iUnion]
    exact iSup_mono fun n ↦ hclosed (F n) (F_closed n)
  rw [Measure.le_iff]
  intro s _
  rw [Set.measure_eq_iInf_isOpen s m₁, Set.measure_eq_iInf_isOpen s m₂]
  exact iInf₂_mono fun U _ ↦ iInf_mono fun hU ↦ hopen U hU

private theorem negLogOnePoint_coe_eq_of_norm_eq {z w : ℂ} (h : ‖z‖ = ‖w‖) :
    negLogOnePoint (z : OnePoint ℂ) = negLogOnePoint (w : OnePoint ℂ) := by
  by_cases hz : z = 0
  · have hw : w = 0 := norm_eq_zero.mp (by rw [← h, hz, norm_zero])
    simp [hz, hw]
  · have hw : w ≠ 0 := norm_ne_zero_iff.mp (by rw [← h]; exact norm_ne_zero_iff.mpr hz)
    simp [negLogOnePoint_coe, hz, hw, h]

private theorem lintegral_negLogOnePoint_pos :
    0 < ∫⁻ z : ℂ, negLogOnePoint (z : OnePoint ℂ) ∂volume := by
  have hball_pos : 0 < volume (Metric.ball (0 : ℂ) (1 / 2)) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self (by norm_num)⟩
  have hlog2_pos : 0 < ENNReal.ofReal (Real.log 2) :=
    ENNReal.ofReal_pos.mpr (Real.log_pos (by norm_num))
  have hle : ENNReal.ofReal (Real.log 2) * volume (Metric.ball (0 : ℂ) (1 / 2)) ≤
      ∫⁻ z : ℂ, negLogOnePoint (z : OnePoint ℂ) ∂volume := by
    calc ENNReal.ofReal (Real.log 2) * volume (Metric.ball (0 : ℂ) (1 / 2))
        = ∫⁻ _ in Metric.ball (0 : ℂ) (1 / 2), ENNReal.ofReal (Real.log 2) ∂volume :=
          (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ z in Metric.ball (0 : ℂ) (1 / 2), negLogOnePoint (z : OnePoint ℂ) ∂volume := by
          refine setLIntegral_mono' measurableSet_ball fun z hz ↦ ?_
          rw [Metric.mem_ball, dist_zero_right] at hz
          by_cases hz0 : z = 0
          · simp [hz0]
          · rw [negLogOnePoint_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hz0]
            refine ENNReal.ofReal_le_ofReal ?_
            have hle_log := Real.log_le_log (norm_pos_iff.mpr hz0) hz.le
            have hinv : Real.log (1 / 2 : ℝ) = -Real.log 2 := by rw [one_div, Real.log_inv]
            linarith
      _ ≤ ∫⁻ z : ℂ, negLogOnePoint (z : OnePoint ℂ) ∂volume := setLIntegral_le_lintegral _ _
  exact lt_of_lt_of_le (ENNReal.mul_pos hlog2_pos.ne' hball_pos.ne') hle

private theorem lintegral_negLogOnePoint_lt_top :
    ∫⁻ z : ℂ, negLogOnePoint (z : OnePoint ℂ) ∂volume < ⊤ := by
  rw [← Complex.lintegral_comp_polarCoord_symm (fun z : ℂ ↦ negLogOnePoint (z : OnePoint ℂ))]
  change ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • negLogOnePoint ((Complex.polarCoord.symm p : ℂ) : OnePoint ℂ) ∂volume < ⊤
  have hbound : ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • negLogOnePoint ((Complex.polarCoord.symm p : ℂ) : OnePoint ℂ) ≤
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ ↦ (2 : ℝ≥0∞)) p := by
    rintro ⟨r, θ⟩ ⟨hr_pos, hθ⟩
    rw [mem_Ioi] at hr_pos
    have hnorm : ‖Complex.polarCoord.symm (r, θ)‖ = r := by
      rw [Complex.norm_polarCoord_symm, abs_of_pos hr_pos]
    have hne : Complex.polarCoord.symm (r, θ) ≠ 0 := by rw [← norm_pos_iff, hnorm]; exact hr_pos
    by_cases hr1 : r < 1
    · rw [Set.indicator_of_mem (show (r, θ) ∈ Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi
          from ⟨⟨hr_pos, hr1⟩, hθ⟩),
        smul_eq_mul, negLogOnePoint_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnorm,
        ← ENNReal.ofReal_mul hr_pos.le, ← ENNReal.ofReal_ofNat 2]
      refine ENNReal.ofReal_le_ofReal ?_
      set s := Real.sqrt r
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hr_pos
      have hs_lt : s < 1 := by simpa [s] using Real.sqrt_lt_sqrt hr_pos.le hr1
      have hr_sq : r = s ^ 2 := (Real.sq_sqrt hr_pos.le).symm
      have hlog_s : Real.log s⁻¹ ≤ s⁻¹ := by
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hs_pos)]
      have hmul_s : s * Real.log s⁻¹ ≤ 1 :=
        (mul_le_mul_of_nonneg_left hlog_s hs_pos.le).trans_eq (mul_inv_cancel₀ hs_pos.ne')
      have hnonneg : 0 ≤ s * Real.log s⁻¹ :=
        mul_nonneg hs_pos.le (Real.log_nonneg ((one_le_inv₀ hs_pos).mpr hs_lt.le))
      calc r * -Real.log r = s ^ 2 * -Real.log (s ^ 2) := by rw [hr_sq]
        _ = 2 * s * (s * Real.log s⁻¹) := by rw [Real.log_pow, Nat.cast_ofNat, Real.log_inv]; ring
        _ ≤ 2 * 1 * 1 := by nlinarith
        _ = 2 := by norm_num
    · have hge : 1 ≤ ‖Complex.polarCoord.symm (r, θ)‖ := by rw [hnorm]; exact not_lt.mp hr1
      rw [smul_eq_mul, negLogOnePoint_eq_zero_of_one_le_norm hge, mul_zero]
      exact bot_le
  have hle_ind := setLIntegral_mono_ae' (μ := volume) (measurableSet_Ioi.prod measurableSet_Ioo)
    (Eventually.of_forall hbound)
  refine lt_of_le_of_lt hle_ind ?_
  calc ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
        (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun _ ↦ (2 : ℝ≥0∞)) p ∂volume
      ≤ ∫⁻ p : ℝ × ℝ,
          (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
            (fun _ ↦ (2 : ℝ≥0∞)) p ∂volume := setLIntegral_le_lintegral _ _
    _ = 2 * volume (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) Real.pi) := by
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo), setLIntegral_const]
    _ < ⊤ := by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
        exact ENNReal.mul_lt_top (by simp)
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

private theorem quasiMeasurePreserving_inv_Ioi :
    QuasiMeasurePreserving (fun r : ℝ ↦ r⁻¹)
      (volume.restrict (Set.Ioi 0)) (volume.restrict (Set.Ioi 0)) := by
  refine ⟨measurable_inv.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply measurable_inv hs, Measure.restrict_apply (measurable_inv hs)]
  rw [Measure.restrict_apply hs] at hs0
  have hpre : Inv.inv ⁻¹' s ∩ Set.Ioi 0 = Inv.inv '' (s ∩ Set.Ioi 0) := by
    ext r
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_image]
    refine ⟨fun ⟨hrs, hr⟩ ↦ ⟨r⁻¹, ⟨hrs, inv_pos.mpr hr⟩, inv_inv r⟩, ?_⟩
    rintro ⟨x, ⟨hxs, hx⟩, rfl⟩
    exact ⟨by simpa using hxs, inv_pos.mpr hx⟩
  rw [hpre]
  exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun x hx ↦ (differentiableAt_inv hx.2.ne').differentiableWithinAt) hs0

private theorem ae_r_z_of_ae_affine {m₁ m₂ : Measure ℂ}
    (h : ∀ᵐ a ∂affineMeasure,
      ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₂) :
    ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi 0), ∀ᵐ z : ℂ ∂volume,
      ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₂ := by
  have hae_pair : ∀ᵐ p : ℂ × ℂ ∂volume,
      ∫⁻ w : ℂ, negLogOnePoint (((p.1 * w + p.2 : ℂ) : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint (((p.1 * w + p.2 : ℂ) : OnePoint ℂ)) ∂m₂ := by
    rw [← map_affineToPair_affineMeasure, measurableEmbedding_affineToPair.ae_map_iff]
    simpa [affineToGL_smul_coe, affineToPair_apply] using h
  rw [Measure.volume_eq_prod] at hae_pair
  have hae_split := Measure.ae_ae_of_ae_prod hae_pair
  have hae_α_ne : ∀ᵐ α : ℂ ∂volume, α ≠ 0 := by rw [ae_iff]; simp
  have hae_α : ∀ᵐ α : ℂ ∂volume, ∀ᵐ z : ℂ ∂volume,
      ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / ((‖α‖⁻¹ : ℝ) : ℂ) : ℂ) : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / ((‖α‖⁻¹ : ℝ) : ℂ) : ℂ) : OnePoint ℂ)) ∂m₂ := by
    filter_upwards [hae_α_ne, hae_split] with α hα hβ
    filter_upwards [(quasiMeasurePreserving_complex_mulLeft (neg_ne_zero.mpr hα)).ae hβ] with z hz
    have hcongr : ∀ w : ℂ,
        negLogOnePoint (((α * w + (-α * z) : ℂ) : OnePoint ℂ)) =
          negLogOnePoint ((((w - z) / ((‖α‖⁻¹ : ℝ) : ℂ) : ℂ) : OnePoint ℂ)) := by
      intro w
      refine negLogOnePoint_coe_eq_of_norm_eq ?_
      rw [show α * w + (-α * z) = α * (w - z) by ring, norm_mul, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg α)), div_inv_eq_mul, mul_comm]
    simp_rw [fun w ↦ (hcongr w).symm]
    exact hz
  let Q : ℝ → Prop := fun r ↦ ∀ᵐ z : ℂ ∂volume,
    ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₁ ≤
      ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₂
  obtain ⟨B, hsub_B, hBm, hB0⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_α)
  have hpol : ∫⁻ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 * B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) ∂volume = 0 := by
    have h := Complex.lintegral_comp_polarCoord_symm (B.indicator (1 : ℂ → ℝ≥0∞))
    rw [lintegral_indicator hBm] at h
    simp only [Pi.one_apply, setLIntegral_const, hB0, mul_zero, smul_eq_mul] at h
    exact h
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hpol
  have hmeas_ind : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal p.1 * B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm p) :=
    (ENNReal.continuous_ofReal.measurable.comp measurable_fst).mul
      ((measurable_one.indicator hBm).comp measurable_complex_polarCoord_symm)
  rw [lintegral_prod _ hmeas_ind.aemeasurable,
    lintegral_eq_zero_iff hmeas_ind.lintegral_prod_right'] at hpol
  have hIoo_pos : volume (Set.Ioo (-Real.pi) Real.pi) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero]; linarith [Real.pi_pos]
  have _ : NeZero (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := ⟨by simpa using hIoo_pos⟩
  have hae_inv : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi 0), Q (r⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hpol] with r hrIoi hr_zero
    rw [Pi.zero_apply] at hr_zero
    have hr_pos : 0 < r := hrIoi
    have hmeas_θ : Measurable fun θ : ℝ ↦
        B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm (r, θ)) :=
      (measurable_one.indicator hBm).comp
        (measurable_complex_polarCoord_symm.comp (measurable_const.prodMk measurable_id))
    have hθ_zero : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
        B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm (r, θ)) ∂volume = 0 := by
      have hfactor : ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm (r, θ)) ∂volume =
          ENNReal.ofReal r * ∫⁻ θ in Set.Ioo (-Real.pi) Real.pi,
            B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm (r, θ)) ∂volume :=
        lintegral_const_mul _ hmeas_θ
      rw [hfactor] at hr_zero
      exact (mul_eq_zero.mp hr_zero).resolve_left (ENNReal.ofReal_pos.mpr hr_pos).ne'
    have hθ_ae : ∀ᵐ θ ∂volume.restrict (Set.Ioo (-Real.pi) Real.pi),
        Complex.polarCoord.symm (r, θ) ∉ B := by
      rw [lintegral_eq_zero_iff hmeas_θ] at hθ_zero
      filter_upwards [hθ_zero] with θ hθ hmem
      change B.indicator (1 : ℂ → ℝ≥0∞) (Complex.polarCoord.symm (r, θ)) = 0 at hθ
      rw [Set.indicator_of_mem hmem] at hθ
      exact one_ne_zero hθ
    obtain ⟨θ, hθ_notB⟩ := hθ_ae.exists
    have hQ_norm : Q ‖Complex.polarCoord.symm (r, θ)‖⁻¹ :=
      by_contra fun hnot ↦ hθ_notB (hsub_B hnot)
    rwa [Complex.norm_polarCoord_symm, abs_of_pos hr_pos] at hQ_norm
  exact (quasiMeasurePreserving_inv_Ioi.ae hae_inv).mono fun r hr ↦ by simpa [Q] using hr

private theorem measurable_negLogOnePoint_shift_mul (φ : ℂ →ᵇ ℝ≥0) (r : ℝ) :
    Measurable fun p : ℂ × ℂ ↦
      (φ (p.1 + (r : ℂ) * p.2) : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ) :=
  (ENNReal.continuous_coe.comp (φ.continuous.comp
    (continuous_fst.add (continuous_const.mul continuous_snd)))).measurable.mul
    (continuous_negLogOnePoint.comp (OnePoint.continuous_coe.comp continuous_snd)).measurable

private theorem lintegral_negLogOnePoint_div_swap (m : Measure ℂ) [IsFiniteMeasure m]
    (φ : ℂ →ᵇ ℝ≥0) {r : ℝ} (hr : 0 < r) :
    (∫⁻ z : ℂ, (φ z : ℝ≥0∞) *
      ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m ∂volume) =
    ENNReal.ofReal (r ^ 2) *
      ∫⁻ w : ℂ, ∫⁻ z' : ℂ,
        (φ (w + (r : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume ∂m := by
  have hmeas_k : Measurable fun p : ℂ × ℂ ↦
      (φ p.1 : ℝ≥0∞) * negLogOnePoint ((((p.2 - p.1) / (r : ℂ) : ℂ) : OnePoint ℂ)) :=
    (ENNReal.continuous_coe.comp (φ.continuous.comp continuous_fst)).measurable.mul
      (continuous_negLogOnePoint.comp
        (OnePoint.continuous_coe.comp ((continuous_snd.sub continuous_fst).div_const _))).measurable
  have hpull :
      (∫⁻ z : ℂ, (φ z : ℝ≥0∞) *
        ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m ∂volume) =
      ∫⁻ z : ℂ, ∫⁻ w : ℂ,
        (φ z : ℝ≥0∞) * negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m ∂volume := by
    refine lintegral_congr fun z ↦ (lintegral_const_mul _ ?_).symm
    exact (continuous_negLogOnePoint.comp
      (OnePoint.continuous_coe.comp ((continuous_id.sub continuous_const).div_const _))).measurable
  rw [hpull, lintegral_lintegral_swap hmeas_k.aemeasurable]
  have hinner : ∀ w : ℂ,
      (∫⁻ z : ℂ, (φ z : ℝ≥0∞) *
        negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂volume) =
      ENNReal.ofReal (r ^ 2) *
        ∫⁻ z' : ℂ, (φ (w + (r : ℂ) * z') : ℝ≥0∞) *
          negLogOnePoint (z' : OnePoint ℂ) ∂volume := by
    intro w
    let f : ℂ → ℝ≥0∞ := fun z ↦
      (φ z : ℝ≥0∞) * negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ))
    have hf_meas : Measurable f := hmeas_k.comp measurable_prodMk_right
    have hmap := Measure.map_addHaar_smul (volume : Measure ℂ) hr.ne'
    have hscale : ∫⁻ u : ℂ, f (w + u) ∂(Measure.map (r • ·) (volume : Measure ℂ)) =
        ∫⁻ z' : ℂ, f (w + (r : ℂ) * z') ∂volume :=
      (lintegral_map (hf_meas.comp (measurable_const_add w)) (measurable_const_smul r)).trans
        (lintegral_congr fun z' ↦ by simp [Complex.real_smul])
    rw [hmap, Complex.finrank_real_complex, abs_of_pos (inv_pos.mpr (pow_pos hr 2)),
      lintegral_smul_measure, smul_eq_mul] at hscale
    have hmul_inv : ENNReal.ofReal (r ^ 2) * ENNReal.ofReal (r ^ 2)⁻¹ = 1 := by
      rw [← ENNReal.ofReal_mul (pow_pos hr 2).le, mul_inv_cancel₀ (pow_pos hr 2).ne',
        ENNReal.ofReal_one]
    have hcongr_z' : ∀ z' : ℂ,
        f (w + (r : ℂ) * z') =
          (φ (w + (r : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) := by
      intro z'
      dsimp [f]; congr 1
      refine negLogOnePoint_coe_eq_of_norm_eq ?_
      have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      rw [show (w - (w + (r : ℂ) * z')) / (r : ℂ) = -z' by field_simp [hr_c]; ring, norm_neg]
    calc ∫⁻ z : ℂ, f z ∂volume
        = ∫⁻ u : ℂ, f (w + u) ∂volume := (lintegral_add_left_eq_self f w).symm
      _ = ENNReal.ofReal (r ^ 2) *
            (ENNReal.ofReal (r ^ 2)⁻¹ * ∫⁻ u : ℂ, f (w + u) ∂volume) := by
          rw [← mul_assoc, hmul_inv, one_mul]
      _ = ENNReal.ofReal (r ^ 2) * ∫⁻ z' : ℂ, f (w + (r : ℂ) * z') ∂volume := by rw [← hscale]
      _ = ENNReal.ofReal (r ^ 2) *
            ∫⁻ z' : ℂ, (φ (w + (r : ℂ) * z') : ℝ≥0∞) *
              negLogOnePoint (z' : OnePoint ℂ) ∂volume := by
          congr 1; exact lintegral_congr hcongr_z'
  simp_rw [hinner]
  exact lintegral_const_mul _ (measurable_negLogOnePoint_shift_mul φ r).lintegral_prod_right'

private theorem ennreal_le_of_mul_le_mul_right {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : a * c ≤ b * c) : a ≤ b := by
  have h' : (a * c) * c⁻¹ ≤ (b * c) * c⁻¹ := by gcongr
  simpa [mul_assoc, ENNReal.mul_inv_cancel hc0 hctop] using h'

private theorem ennreal_le_of_mul_le_mul_left {a b c : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤)
    (h : c * a ≤ c * b) : a ≤ b :=
  ennreal_le_of_mul_le_mul_right hc0 hctop (by simpa [mul_comm] using h)

/-- **Affine equidistribution lemma**: If two finite Borel measures `m₁, m₂` on `ℂ` satisfy
`∫⁻ w, log⁻ |a(w)| dm₁ ≤ ∫⁻ w, log⁻ |a(w)| dm₂` for `affineMeasure`-almost every affine
transformation `a`, then `m₁ ≤ m₂`. -/
theorem le_of_ae_lintegral_negLogOnePoint_affine_le {m₁ m₂ : Measure ℂ}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h : ∀ᵐ a ∂affineMeasure,
      ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₂) :
    m₁ ≤ m₂ := by
  have hae_rz := ae_r_z_of_ae_affine h
  refine measure_le_of_forall_lintegral_le fun φ ↦ ?_
  have hI0_pos := lintegral_negLogOnePoint_pos
  have hI0_lt := lintegral_negLogOnePoint_lt_top
  let R : ℝ → Prop := fun r ↦
    ∫⁻ w : ℂ, ∫⁻ z' : ℂ,
      (φ (w + (r : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume ∂m₁ ≤
    ∫⁻ w : ℂ, ∫⁻ z' : ℂ,
      (φ (w + (r : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume ∂m₂
  have hae_R : ∀ᵐ r : ℝ ∂volume.restrict (Set.Ioi 0), R r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae_rz] with r hr_pos hr_z
    have hr_pos' : 0 < r := hr_pos
    have hint_le :
        (∫⁻ z : ℂ, (φ z : ℝ≥0∞) *
          ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₁ ∂volume) ≤
        (∫⁻ z : ℂ, (φ z : ℝ≥0∞) *
          ∫⁻ w : ℂ, negLogOnePoint ((((w - z) / (r : ℂ) : ℂ) : OnePoint ℂ)) ∂m₂ ∂volume) :=
      lintegral_mono_ae (hr_z.mono fun z hz ↦ by gcongr)
    rw [lintegral_negLogOnePoint_div_swap m₁ φ hr_pos',
      lintegral_negLogOnePoint_div_swap m₂ φ hr_pos'] at hint_le
    exact ennreal_le_of_mul_le_mul_left (ENNReal.ofReal_pos.mpr (pow_pos hr_pos' 2)).ne'
      ENNReal.ofReal_ne_top hint_le
  have hex_r : ∀ k : ℕ, ∃ r ∈ Set.Ioo (0 : ℝ) (1 / (k + 1 : ℝ)), R r := by
    intro k
    by_contra hnot
    push Not at hnot
    have hsub : Set.Ioo (0 : ℝ) (1 / (k + 1 : ℝ)) ⊆ {r : ℝ | ¬ R r} := fun r hr ↦ hnot r hr
    have hle0 := measure_mono (μ := volume.restrict (Set.Ioi 0)) hsub
    rw [ae_iff.mp hae_R, nonpos_iff_eq_zero, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Set.Ioo_subset_Ioi_self, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hle0
    have hk_pos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
    linarith
  choose r hr_mem hr_R using hex_r
  have hr_lim : Tendsto r atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun k ↦ (hr_mem k).1.le) (fun k ↦ (hr_mem k).2.le)
  have hlimit_eq (m : Measure ℂ) [IsFiniteMeasure m] :
      Tendsto (fun k ↦ ∫⁻ w : ℂ, ∫⁻ z' : ℂ,
          (φ (w + (r k : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume ∂m)
        atTop
        (𝓝 ((∫⁻ w : ℂ, (φ w : ℝ≥0∞) ∂m) *
          ∫⁻ z' : ℂ, negLogOnePoint (z' : OnePoint ℂ) ∂volume)) := by
    have hprod_eq (k : ℕ) :
        (∫⁻ w : ℂ, ∫⁻ z' : ℂ,
          (φ (w + (r k : ℂ) * z') : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume ∂m) =
        ∫⁻ p : ℂ × ℂ,
          (φ (p.1 + (r k : ℂ) * p.2) : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ)
          ∂(m.prod volume) :=
      (lintegral_prod (fun p : ℂ × ℂ ↦ (φ (p.1 + (r k : ℂ) * p.2) : ℝ≥0∞) *
        negLogOnePoint (p.2 : OnePoint ℂ))
        (measurable_negLogOnePoint_shift_mul φ (r k)).aemeasurable).symm
    have hlim_prod :
        (∫⁻ p : ℂ × ℂ, (φ p.1 : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ) ∂(m.prod volume)) =
        (∫⁻ w : ℂ, (φ w : ℝ≥0∞) ∂m) * ∫⁻ z' : ℂ, negLogOnePoint (z' : OnePoint ℂ) ∂volume := by
      have hmeas0 : Measurable fun p : ℂ × ℂ ↦
          (φ p.1 : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ) :=
        (ENNReal.continuous_coe.comp (φ.continuous.comp continuous_fst)).measurable.mul
          (continuous_negLogOnePoint.comp (OnePoint.continuous_coe.comp continuous_snd)).measurable
      rw [lintegral_prod _ hmeas0.aemeasurable]
      have hconst (w : ℂ) :
          (∫⁻ z' : ℂ, (φ w : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume) =
          (φ w : ℝ≥0∞) * ∫⁻ z' : ℂ, negLogOnePoint (z' : OnePoint ℂ) ∂volume :=
        lintegral_const_mul _ (continuous_negLogOnePoint.comp OnePoint.continuous_coe).measurable
      simp_rw [hconst]
      exact lintegral_mul_const _ (ENNReal.continuous_coe.comp φ.continuous).measurable
    simp_rw [hprod_eq]
    rw [← hlim_prod]
    let C : ℝ≥0 := nndist 0 φ
    refine tendsto_lintegral_of_dominated_convergence
      (fun p : ℂ × ℂ ↦ (C : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ))
      (fun k ↦ measurable_negLogOnePoint_shift_mul φ (r k))
      (fun k ↦ Eventually.of_forall fun p ↦
        mul_le_mul_left (ENNReal.coe_le_coe.mpr (φ.apply_le_nndist_zero _)) _)
      ?_ ?_
    · have hmeasB : Measurable fun p : ℂ × ℂ ↦ (C : ℝ≥0∞) * negLogOnePoint (p.2 : OnePoint ℂ) :=
        measurable_const.mul
          (continuous_negLogOnePoint.comp (OnePoint.continuous_coe.comp continuous_snd)).measurable
      rw [lintegral_prod _ hmeasB.aemeasurable]
      have hconstB :
          (∫⁻ z' : ℂ, (C : ℝ≥0∞) * negLogOnePoint (z' : OnePoint ℂ) ∂volume) =
          (C : ℝ≥0∞) * ∫⁻ z' : ℂ, negLogOnePoint (z' : OnePoint ℂ) ∂volume :=
        lintegral_const_mul _ (continuous_negLogOnePoint.comp OnePoint.continuous_coe).measurable
      simp_rw [hconstB, lintegral_const]
      exact (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.coe_lt_top hI0_lt)
        (measure_lt_top m univ)).ne
    · refine Eventually.of_forall fun p ↦ ?_
      by_cases hp2 : p.2 = 0
      · simp [hp2]
      · have hne_top : negLogOnePoint (p.2 : OnePoint ℂ) ≠ ⊤ :=
          (negLogOnePoint_lt_top_iff.mpr (by simpa using hp2)).ne
        have harg : Tendsto (fun k ↦ p.1 + (r k : ℂ) * p.2) atTop (𝓝 p.1) := by
          have hr_c := Complex.continuous_ofReal.continuousAt.tendsto.comp hr_lim
          simpa using tendsto_const_nhds.add (hr_c.mul_const p.2)
        have hφ := (ENNReal.continuous_coe.comp φ.continuous).continuousAt.tendsto.comp harg
        exact ENNReal.Tendsto.mul_const hφ (Or.inr hne_top)
  exact ennreal_le_of_mul_le_mul_right hI0_pos.ne' hI0_lt.ne
    (le_of_tendsto_of_tendsto (hlimit_eq m₁) (hlimit_eq m₂) (Eventually.of_forall hr_R))

private theorem eq_of_le_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {m₁ m₂ : Measure α} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂] (hle : m₁ ≤ m₂) :
    m₁ = m₂ := by
  ext s hs
  refine le_antisymm (Measure.le_iff.mp hle s hs) ?_
  have hc : m₁ sᶜ ≤ m₂ sᶜ := Measure.le_iff.mp hle sᶜ hs.compl
  have h1 : m₁ s + m₁ sᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
  have h2 : m₂ s + m₂ sᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hs.compl, union_compl_self, measure_univ]
  have hadd : m₂ s + m₂ sᶜ = m₁ s + m₁ sᶜ := h2.trans h1.symm
  have hge : m₂ s + m₁ sᶜ ≤ m₁ s + m₁ sᶜ := by
    calc m₂ s + m₁ sᶜ ≤ m₂ s + m₂ sᶜ := by gcongr
      _ = m₁ s + m₁ sᶜ := hadd
  exact (ENNReal.add_le_add_iff_right (measure_ne_top m₁ sᶜ)).mp hge

/-- **Affine equidistribution lemma (probability case)**: If two probability measures `m₁, m₂` on
`ℂ` satisfy `∫⁻ w, log⁻ |a(w)| dm₁ ≤ ∫⁻ w, log⁻ |a(w)| dm₂` for `affineMeasure`-almost every
affine transformation `a`, then `m₁ = m₂`. -/
theorem eq_of_ae_lintegral_negLogOnePoint_affine_le_of_isProbabilityMeasure
    {m₁ m₂ : Measure ℂ} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (h : ∀ᵐ a ∂affineMeasure,
      ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₁ ≤
        ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂m₂) :
    m₁ = m₂ :=
  eq_of_le_of_isProbabilityMeasure (le_of_ae_lintegral_negLogOnePoint_affine_le h)

/-- **Möbius equidistribution lemma**: If two finite Borel measures `m₁, m₂` on `OnePoint ℂ`
satisfy `∫⁻ p, log⁻ |u(p)| dm₁ ≤ ∫⁻ p, log⁻ |u(p)| dm₂` for `mobiusMeasure`-almost every Möbius
transformation `u ∈ GL (Fin 2) ℂ`, then `m₁ ≤ m₂`. -/
theorem le_of_ae_lintegral_negLogOnePoint_mobius_le {m₁ m₂ : Measure (OnePoint ℂ)}
    [IsFiniteMeasure m₁] [IsFiniteMeasure m₂]
    (h : ∀ᵐ u ∂mobiusMeasure,
      ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂m₁ ≤
        ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂m₂) :
    m₁ ≤ m₂ := by
  have _ : SecondCountableTopology ℂˣ := secondCountableTopology_units_complex
  have _ : SecondCountableTopology (GL (Fin 2) ℂ) := secondCountableTopology_gl2_complex
  have hmeas_smul (m : Measure (OnePoint ℂ)) [IsFiniteMeasure m] :
      Measurable fun u : GL (Fin 2) ℂ ↦ ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂m :=
    measurable_negLogOnePoint_smul.lintegral_prod_right'
  have hmeas_mul : Measurable fun q : (ℂˣ × ℂ) × GL (Fin 2) ℂ ↦ affineToGL q.1 * q.2 :=
    ((continuous_affineToGL.comp continuous_fst).mul continuous_snd).measurable
  have hset_meas : MeasurableSet
      {q : (ℂˣ × ℂ) × GL (Fin 2) ℂ |
        ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL q.1 * q.2) • p) ∂m₁ ≤
          ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL q.1 * q.2) • p) ∂m₂} :=
    measurableSet_le ((hmeas_smul m₁).comp hmeas_mul) ((hmeas_smul m₂).comp hmeas_mul)
  have hae_av : ∀ᵐ a ∂affineMeasure, ∀ᵐ v ∂mobiusMeasure,
      ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL a * v) • p) ∂m₁ ≤
        ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL a * v) • p) ∂m₂ :=
    Eventually.of_forall fun a ↦ (quasiMeasurePreserving_affine_mul_mobius a).ae h
  have hae_va := (Measure.ae_ae_comm hset_meas).mp hae_av
  have hae_push : ∀ᵐ v ∂mobiusMeasure, m₁.map (v • ·) ≤ m₂.map (v • ·) := by
    filter_upwards [hae_va, ae_mobiusMeasure_inv_smul_infty_not_atom m₁,
      ae_mobiusMeasure_inv_smul_infty_not_atom m₂] with v hv ha1 ha2
    have hcoe_emb : MeasurableEmbedding ((↑) : ℂ → OnePoint ℂ) :=
      OnePoint.isOpenEmbedding_coe.measurableEmbedding
    let ν₁ : Measure ℂ := (m₁.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)
    let ν₂ : Measure ℂ := (m₂.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)
    have hfin (m : Measure (OnePoint ℂ)) [IsFiniteMeasure m] :
        IsFiniteMeasure ((m.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)) := ⟨by
      rw [hcoe_emb.comap_apply]
      exact (measure_mono (subset_univ _)).trans_lt (measure_lt_top (m.map (v • ·)) univ)⟩
    have _ : IsFiniteMeasure ν₁ := hfin m₁
    have _ : IsFiniteMeasure ν₂ := hfin m₂
    have hmap_ν (m : Measure (OnePoint ℂ))
        (hm_atom : m {v⁻¹ • (OnePoint.infty : OnePoint ℂ)} = 0) :
        ((m.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)).map ((↑) : ℂ → OnePoint ℂ) =
          m.map (v • ·) := by
      rw [hcoe_emb.map_comap]
      have hcompl : (Set.range ((↑) : ℂ → OnePoint ℂ))ᶜ = {OnePoint.infty} := by
        ext p; cases p <;> simp
      have hnull_inf : (m.map (v • ·)) (Set.range ((↑) : ℂ → OnePoint ℂ))ᶜ = 0 := by
        rw [hcompl, Measure.map_apply (continuous_const_smul v).measurable
          (MeasurableSet.singleton _)]
        have hpre : (v • ·) ⁻¹' {(OnePoint.infty : OnePoint ℂ)} =
            {v⁻¹ • (OnePoint.infty : OnePoint ℂ)} := by ext p; simp [smul_eq_iff_eq_inv_smul]
        rw [hpre]; exact hm_atom
      rw [Measure.restrict_congr_set (ae_eq_univ.mpr hnull_inf), Measure.restrict_univ]
    have haff : ∀ᵐ a ∂affineMeasure,
        ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂ν₁ ≤
          ∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂ν₂ := by
      filter_upwards [hv] with a ha
      have hlhs (m : Measure (OnePoint ℂ)) (hm_atom : m {v⁻¹ • (OnePoint.infty : OnePoint ℂ)} = 0) :
          (∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂
              ((m.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ))) =
            ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL a * v) • p) ∂m := by
        have hmeas_g : Measurable fun q : OnePoint ℂ ↦ negLogOnePoint (affineToGL a • q) :=
          (continuous_negLogOnePoint.comp (continuous_const_smul (affineToGL a))).measurable
        calc (∫⁻ w : ℂ, negLogOnePoint (affineToGL a • (w : OnePoint ℂ)) ∂
                ((m.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)))
            = ∫⁻ q : OnePoint ℂ, negLogOnePoint (affineToGL a • q) ∂
                (((m.map (v • ·)).comap ((↑) : ℂ → OnePoint ℂ)).map ((↑) : ℂ → OnePoint ℂ)) :=
              (lintegral_map hmeas_g OnePoint.continuous_coe.measurable).symm
          _ = ∫⁻ p : OnePoint ℂ, negLogOnePoint ((affineToGL a * v) • p) ∂m := by
              rw [hmap_ν m hm_atom, lintegral_map hmeas_g (continuous_const_smul v).measurable]
              simp_rw [mul_smul]
      rw [hlhs m₁ ha1, hlhs m₂ ha2]; exact ha
    have hν_le := le_of_ae_lintegral_negLogOnePoint_affine_le haff
    rw [← hmap_ν m₁ ha1, ← hmap_ν m₂ ha2, Measure.le_iff]
    intro s hs
    rw [Measure.map_apply OnePoint.continuous_coe.measurable hs,
      Measure.map_apply OnePoint.continuous_coe.measurable hs]
    exact Measure.le_iff.mp hν_le _ (OnePoint.continuous_coe.measurable hs)
  have hex_v : ∀ k : ℕ, ∃ v ∈ glToQuad ⁻¹' Metric.ball (glToQuad 1) (1 / (k + 1 : ℝ)),
      m₁.map (v • ·) ≤ m₂.map (v • ·) := by
    intro k
    let U := glToQuad ⁻¹' Metric.ball (glToQuad 1) (1 / (k + 1 : ℝ))
    have hU_pos : 0 < mobiusMeasure U := isOpen_measure_pos_mobiusMeasure
      (Metric.isOpen_ball.preimage isOpenEmbedding_glToQuad.continuous)
      ⟨1, Metric.mem_ball_self (by positivity)⟩
    by_contra hnot
    push Not at hnot
    have hsub : U ⊆ {v : GL (Fin 2) ℂ | ¬ m₁.map (v • ·) ≤ m₂.map (v • ·)} := fun v hv ↦ hnot v hv
    have hle0 := measure_mono (μ := mobiusMeasure) hsub
    rw [ae_iff.mp hae_push, nonpos_iff_eq_zero] at hle0
    exact hU_pos.ne' hle0
  choose v hv_mem hv_le using hex_v
  have hv_lim : Tendsto v atTop (𝓝 (1 : GL (Fin 2) ℂ)) := by
    rw [isOpenEmbedding_glToQuad.isInducing.tendsto_nhds_iff, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    refine ⟨K, fun k hk ↦ lt_of_lt_of_le (hv_mem k) ?_⟩
    have hle : (1 : ℝ) / (k + 1 : ℝ) ≤ 1 / (K + 1 : ℝ) := by gcongr
    exact hle.trans hK.le
  have hequiv : OnePoint ℂ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    onePointEquivSphereOfFinrankEq (by simp [Complex.finrank_real_complex])
  have _ : TopologicalSpace.PseudoMetrizableSpace (OnePoint ℂ) :=
    hequiv.isInducing.pseudoMetrizableSpace
  refine measure_le_of_forall_lintegral_le fun f ↦ ?_
  let fs : ℕ → OnePoint ℂ →ᵇ ℝ≥0 :=
    fun k ↦ f.compContinuous ⟨fun p ↦ v k • p, continuous_const_smul (v k)⟩
  have hle_k : ∀ k : ℕ, ∫⁻ p : OnePoint ℂ, fs k p ∂m₁ ≤ ∫⁻ p : OnePoint ℂ, fs k p ∂m₂ := by
    intro k
    have hm_f : Measurable fun p : OnePoint ℂ ↦ (f p : ℝ≥0∞) :=
      (ENNReal.continuous_coe.comp f.continuous).measurable
    calc ∫⁻ p : OnePoint ℂ, fs k p ∂m₁
        = ∫⁻ q : OnePoint ℂ, f q ∂(m₁.map (v k • ·)) :=
          (lintegral_map hm_f (continuous_const_smul (v k)).measurable).symm
      _ ≤ ∫⁻ q : OnePoint ℂ, f q ∂(m₂.map (v k • ·)) := lintegral_mono' (hv_le k) le_rfl
      _ = ∫⁻ p : OnePoint ℂ, fs k p ∂m₂ :=
          lintegral_map hm_f (continuous_const_smul (v k)).measurable
  have hbound (m : Measure (OnePoint ℂ)) :
      ∀ᶠ k in atTop, ∀ᵐ p : OnePoint ℂ ∂m, fs k p ≤ nndist 0 f :=
    Eventually.of_forall fun k ↦ Eventually.of_forall fun p ↦ f.apply_le_nndist_zero (v k • p)
  have hlim_pt : ∀ p : OnePoint ℂ, Tendsto (fun k ↦ fs k p) atTop (𝓝 (f p)) := by
    intro p
    have hsmul : Tendsto (fun k ↦ v k • p) atTop (𝓝 ((1 : GL (Fin 2) ℂ) • p)) :=
      continuous_smul.continuousAt.tendsto.comp (hv_lim.prodMk_nhds tendsto_const_nhds)
    rw [one_smul] at hsmul
    exact f.continuous.continuousAt.tendsto.comp hsmul
  exact le_of_tendsto_of_tendsto
    (tendsto_lintegral_nn_filter_of_le_const m₁ (hbound m₁) (Eventually.of_forall hlim_pt))
    (tendsto_lintegral_nn_filter_of_le_const m₂ (hbound m₂) (Eventually.of_forall hlim_pt))
    (Eventually.of_forall hle_k)

/-- **Möbius equidistribution lemma (probability case)**: If two probability measures `m₁, m₂` on
`OnePoint ℂ` satisfy `∫⁻ p, log⁻ |u(p)| dm₁ ≤ ∫⁻ p, log⁻ |u(p)| dm₂` for `mobiusMeasure`-almost
every Möbius transformation `u ∈ GL (Fin 2) ℂ`, then `m₁ = m₂`. -/
theorem eq_of_ae_lintegral_negLogOnePoint_mobius_le_of_isProbabilityMeasure
    {m₁ m₂ : Measure (OnePoint ℂ)} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    (h : ∀ᵐ u ∂mobiusMeasure,
      ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂m₁ ≤
        ∫⁻ p : OnePoint ℂ, negLogOnePoint (u • p) ∂m₂) :
    m₁ = m₂ :=
  eq_of_le_of_isProbabilityMeasure (le_of_ae_lintegral_negLogOnePoint_mobius_le h)

end Papers.arxiv_2301_06973

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Gong, Shiying Li, Naqib Sad Pathan,
   Mohammad Shifat-E-Rabbi, Gustavo K. Rohde, Abu Hasnat Mohammad Rubaiyat, Sumati Thareja, "The
   Radon Signed Cumulative Distribution Transform and its applications in classification of
   Signed Images", arXiv:2307.15339 (v1), https://arxiv.org/abs/2307.15339. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2307_15339.RscdtMetric

import PaperLib.Analysis.RadonTransform.RigidLine
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Papers.arxiv_2307_15339.RscdtMetricWitnesses
import TauCeti.Analysis.InnerProductSpace.GramSchmidtOrtho
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# RSCDT Nearest-Subspace Classification and Simulated Signed Separation

This module formalizes Section 4 (Section 4.1 Definitions 4.1–4.2 and Section 4.2 eqs. (4.2)–(4.5))
and the mathematical separation structure behind Section 5.1 (`IMG_Sim.png`) of
`arXiv:2307.15339v1` under standard Lean axioms:

1. **2D Generative Signal Class Model (Definitions 4.1–4.2)**: `signalClass2D` (eq. (4.1)),
   `affineSignalClass2D` (concrete 2D scaling-and-translation subclass realizing
   `affineConvexSubgroup`),
   `rscdtTransformClass` (`\widehat{\mathbb{S}}^{(k)}`), `rscdtHilbertClass` (in `RscdtHilbert r`),
   and `rscdtSubspace` (`\widehat{\mathbb{V}}^{(k)} = \mathrm{span}`).
2. **Disjointness, Convexification, and Reference Independence (Section 4.2)**:
   `rscdtTransformClass_disjoint`, `rscdtHilbertClass_disjoint`,
   `toRscdtHilbert_congr_radon2D`, `affineSignalClass2D_hasFiniteSlicedEnergy`,
   `convex_toRscdtHilbert_of_inv_convex`, `convex_toRscdtHilbert_of_convexSubgroup`,
   `convex_toRscdtHilbert_affineSignalClass2D`, and reference-independence of Hilbert distance
   `dist_toRscdtHilbert_indep_ref`.
3. **RSCDT-NS Training & Testing Algorithm (Sections 4.2.1–4.2.2)**: orthogonal projection
   existence (`hasOrthogonalProjection_span_range`) on finite training subspaces
   `U_k = span (range v_k) ≤ RscdtHilbert r`, orthonormal basis rank-one projector representation
   (`starProjection_eq_sum_rankOne_orthonormalBasis`), Gram–Schmidt projector decomposition
   (`starProjection_span_eq_sum_rankOne_gramSchmidt`), exact distance identity
   (`infDist_span_eq_norm_sub_starProjection`), and nearest-subspace exact recovery
   (`rscdtNearestSubspace_exact`).
4. **Simulated Three-Blob Separation Witness (Section 5.1, `figures/IMG_Sim.png`)**:
   `simBlob` (compactly supported smooth radial bump `max 0 (1 - ((x - c₁)² + (y - c₂)²))`),
   `simClass1Template` (two positive and one negative disjoint circular blobs), and
   `simClass2Template := -simClass1Template` (two negative and one positive disjoint circular
   blobs), proving pointwise modulus equality `|s₁| = |s₂|`, vanishing absolute-value
   `SW_2(|s₁|, |s₂|) = 0`, joint `HasFiniteSlicedEnergy` regularity, strictly positive signed
   sliced-Wasserstein separation `0 < signedSlicedWassersteinDist s₁ s₂`, disjoint
   `affineSignalClass2D`s, and strict positivity of `Metric.infDist` from class-1 embedding to
   class-2 span.

## Main declarations

- `Papers.«arxiv-2307.15339».signalClass2D`,
  `Papers.«arxiv-2307.15339».affineSignalClass2D`,
  `Papers.«arxiv-2307.15339».rscdtTransformClass`,
  `Papers.«arxiv-2307.15339».rscdtHilbertClass`,
  `Papers.«arxiv-2307.15339».rscdtSubspace`
- `Papers.«arxiv-2307.15339».rscdtTransformClass_disjoint`,
  `Papers.«arxiv-2307.15339».rscdtHilbertClass_disjoint`,
  `Papers.«arxiv-2307.15339».toRscdtHilbert_congr_radon2D`,
  `Papers.«arxiv-2307.15339».affineSignalClass2D_hasFiniteSlicedEnergy`,
  `Papers.«arxiv-2307.15339».convex_toRscdtHilbert_of_inv_convex`,
  `Papers.«arxiv-2307.15339».convex_toRscdtHilbert_of_convexSubgroup`,
  `Papers.«arxiv-2307.15339».convex_toRscdtHilbert_affineSignalClass2D`,
  `Papers.«arxiv-2307.15339».dist_toRscdtHilbert_indep_ref`
- `Papers.«arxiv-2307.15339».hasOrthogonalProjection_span_range`,
  `Papers.«arxiv-2307.15339».starProjection_eq_sum_rankOne_orthonormalBasis`,
  `Papers.«arxiv-2307.15339».starProjection_span_eq_sum_rankOne_gramSchmidt`,
  `Papers.«arxiv-2307.15339».infDist_span_eq_norm_sub_starProjection`,
  `Papers.«arxiv-2307.15339».rscdtNearestSubspace_exact`
- `Papers.«arxiv-2307.15339».simBlob`,
  `Papers.«arxiv-2307.15339».simClass1Template`,
  `Papers.«arxiv-2307.15339».simClass2Template`,
  `Papers.«arxiv-2307.15339».abs_simClass2Template`,
  `Papers.«arxiv-2307.15339».slicedWassersteinDist_abs_simClass_eq_zero`,
  `Papers.«arxiv-2307.15339».signedSlicedWassersteinDist_simClass_pos`,
  `Papers.«arxiv-2307.15339».disjoint_affineSignalClass2D_simClass`,
  `Papers.«arxiv-2307.15339».infDist_simClass1_span_simClass2_pos`

## Source correspondence

- `arXiv:2307.15339v1`, Section 4.1 (`main.tex:803–817`, Definitions 4.1–4.2), Section 4.2
  (`main.tex:819–847`, eqs. (4.2)–(4.5)), and
  Section 5.1 (`main.tex:852–860`, Figure 4).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2307_15339

section SignalClassAndSubspaceModel

/-- Generative 2D signal class model `S^{(k)} = rscdtClassImage φ H` (Definition 4.1, eq. (4.1),
`main.tex:803–811`): signed `L¹(ℝ²)` images generated from template `φ` under `g ∈ H`. -/
@[nolint defsWithUnderscore]
def signalClass2D (φ : ℝ × ℝ → ℝ) (H : Set AngleDiffeoFamily) : Set (ℝ × ℝ → ℝ) :=
  rscdtClassImage φ H

/-- Definitional unfolding of `signalClass2D`. -/
theorem signalClass2D_def (φ : ℝ × ℝ → ℝ) (H : Set AngleDiffeoFamily) :
    signalClass2D φ H = rscdtClassImage φ H := by rfl

/-- Pointwise affine 2D signal class generated from `φ : ℝ × ℝ → ℝ` by isotropic positive scaling
and 2D translations `(x, y) ↦ a^2 φ(a x + b₁, a y + b₂)` (`a > 0`, `b₁, b₂ ∈ ℝ`), canonically
realizing `affineConvexSubgroup` without Radon-range oracles. -/
@[nolint defsWithUnderscore]
def affineSignalClass2D (φ : ℝ × ℝ → ℝ) : Set (ℝ × ℝ → ℝ) :=
  {s | ∃ (a b₁ b₂ : ℝ), 0 < a ∧
    s = fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)}

/-- Membership characterization for `affineSignalClass2D`. -/
@[simp, grind =]
theorem mem_affineSignalClass2D_iff (φ s : ℝ × ℝ → ℝ) :
    s ∈ affineSignalClass2D φ ↔
      ∃ (a b₁ b₂ : ℝ), 0 < a ∧
        s = fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂) := by rfl

/-- Every `L¹(ℝ²)` template generates an `affineSignalClass2D` contained in `signalClass2D φ` for
the `AngleDiffeoFamily` lift of `affineConvexSubgroup`. -/
theorem affineSignalClass2D_subset_signalClass2D {φ : ℝ × ℝ → ℝ} (hφ : Integrable φ volume) :
    affineSignalClass2D φ ⊆
      signalClass2D φ
        {g | ∃ (a b₁ b₂ : ℝ) (ha : 0 < a), g = affineAngleFamily a b₁ b₂ ha} := by
  rintro s ⟨a, b₁, b₂, ha, rfl⟩
  rw [signalClass2D_def, mem_rscdtClassImage_iff]
  exact ⟨integrable_affine2D ha b₁ b₂ hφ, affineAngleFamily a b₁ b₂ ha, ⟨a, b₁, b₂, ha, rfl⟩,
    fun θ t ↦ radon2D_comp_affineAngleFamily ha b₁ b₂ φ θ t⟩

/-- Transform-domain RSCDT signal class `\widehat{\mathbb{S}}^{(k)} = rscdtTransform r '' S`
(eq. (4.2), `main.tex:823`). -/
@[nolint defsWithUnderscore]
noncomputable def rscdtTransformClass (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    Set RscdtTransform :=
  rscdtTransform r '' S

/-- Definitional unfolding of `rscdtTransformClass`. -/
theorem rscdtTransformClass_def (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    rscdtTransformClass r S = rscdtTransform r '' S := by rfl

/-- Hilbert-space RSCDT class image `toRscdtHilbert r '' S` in `RscdtHilbert r`. -/
@[nolint defsWithUnderscore]
noncomputable def rscdtHilbertClass (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    Set (RscdtHilbert r) :=
  toRscdtHilbert r '' S

/-- Definitional unfolding of `rscdtHilbertClass`. -/
theorem rscdtHilbertClass_def (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    rscdtHilbertClass r S = toRscdtHilbert r '' S := by rfl

/-- Subspace `\widehat{\mathbb{V}} = span (toRscdtHilbert r '' S)` spanned by the Hilbert-space
RSCDT embeddings of class `S` (eq. (4.3), `main.tex:828`). -/
@[nolint defsWithUnderscore]
noncomputable def rscdtSubspace (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    Submodule ℝ (RscdtHilbert r) :=
  Submodule.span ℝ (rscdtHilbertClass r S)

/-- Definitional unfolding of `rscdtSubspace`. -/
theorem rscdtSubspace_def (r : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ → ℝ)) :
    rscdtSubspace r S = Submodule.span ℝ (rscdtHilbertClass r S) := by rfl

/-- Pointwise injectivity of `rscdtTransform r` on continuous `L¹(ℝ²)` images:
if `rscdtTransform r s₁ = rscdtTransform r s₂`, then `s₁ = s₂`. -/
theorem rscdtTransform_inj_continuous {r s₁ s₂ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    (hs₁_int : Integrable s₁ volume) (hs₂_int : Integrable s₂ volume)
    (hs₁_cont : Continuous s₁) (hs₂_cont : Continuous s₂)
    (heq : rscdtTransform r s₁ = rscdtTransform r s₂) :
    s₁ = s₂ :=
  Measure.eq_of_ae_eq (rscdtTransform_inj_ae hr_nonneg hr_int hr_pos hs₁_int hs₂_int heq)
    hs₁_cont hs₂_cont

/-- Disjointness preservation in `RscdtTransform` (`main.tex:826`): if `S₁` and `S₂` contain
disjoint sets of continuous `L¹(ℝ²)` images, then `rscdtTransformClass r S₁` and
`rscdtTransformClass r S₂` are disjoint. -/
theorem rscdtTransformClass_disjoint {r : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    {S₁ S₂ : Set (ℝ × ℝ → ℝ)}
    (hS₁ : ∀ s ∈ S₁, Integrable s volume ∧ Continuous s)
    (hS₂ : ∀ s ∈ S₂, Integrable s volume ∧ Continuous s)
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (rscdtTransformClass r S₁) (rscdtTransformClass r S₂) := by
  rw [Set.disjoint_left]
  rintro y ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs_eq⟩
  have h1 := hS₁ s₁ hs₁
  have h2 := hS₂ s₂ hs₂
  have hs_pt : s₁ = s₂ := rscdtTransform_inj_continuous hr_nonneg hr_int hr_pos
    h1.1 h2.1 h1.2 h2.2 hs_eq.symm
  exact (Set.disjoint_left.mp hdisj hs₁) (hs_pt ▸ hs₂)

/-- Disjointness preservation in `RscdtHilbert r`: if `S₁` and `S₂` satisfy
`HasFiniteSlicedEnergy` and have no a.e.-equal pair `(s₁, s₂) ∈ S₁ × S₂`, then
`Disjoint (rscdtHilbertClass r S₁) (rscdtHilbertClass r S₂)`. -/
theorem rscdtHilbertClass_disjoint {r : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy) (hr_int : Integrable r volume) (hr_pos : 0 < ∫ xy, r xy)
    {S₁ S₂ : Set (ℝ × ℝ → ℝ)}
    (hS₁ : ∀ s ∈ S₁, HasFiniteSlicedEnergy s)
    (hS₂ : ∀ s ∈ S₂, HasFiniteSlicedEnergy s)
    (hdisj_ae : ∀ s₁ ∈ S₁, ∀ s₂ ∈ S₂, ¬ s₁ =ᵐ[volume] s₂) :
    Disjoint (rscdtHilbertClass r S₁) (rscdtHilbertClass r S₂) := by
  rw [Set.disjoint_left]
  rintro y ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs_eq⟩
  have hd0 : signedSlicedWassersteinDist s₁ s₂ = 0 := by
    rw [signedSlicedWassersteinDist_eq_norm_sub hr_nonneg hr_int hr_pos (hS₁ s₁ hs₁) (hS₂ s₂ hs₂),
      ← hs_eq, sub_self, norm_zero]
  exact hdisj_ae s₁ hs₁ s₂ hs₂
    ((signedSlicedWassersteinDist_eq_zero_iff (hS₁ s₁ hs₁) (hS₂ s₂ hs₂)).mp hd0)

/-- Reference-independence of Hilbert distance (`main.tex:840`): for any two valid reference
images `r₁, r₂`, `‖toRscdtHilbert r₁ s₁ - toRscdtHilbert r₁ s₂‖` agrees identically with
`‖toRscdtHilbert r₂ s₁ - toRscdtHilbert r₂ s₂‖` (both equal `signedSlicedWassersteinDist s₁ s₂`). -/
theorem dist_toRscdtHilbert_indep_ref {r₁ r₂ s₁ s₂ : ℝ × ℝ → ℝ}
    (hr₁_nn : ∀ xy, 0 ≤ r₁ xy) (hr₁_int : Integrable r₁ volume) (hr₁_pos : 0 < ∫ xy, r₁ xy)
    (hr₂_nn : ∀ xy, 0 ≤ r₂ xy) (hr₂_int : Integrable r₂ volume) (hr₂_pos : 0 < ∫ xy, r₂ xy)
    (hs₁ : HasFiniteSlicedEnergy s₁) (hs₂ : HasFiniteSlicedEnergy s₂) :
    ‖toRscdtHilbert r₁ s₁ - toRscdtHilbert r₁ s₂‖ =
      ‖toRscdtHilbert r₂ s₁ - toRscdtHilbert r₂ s₂‖ := by
  rw [← signedSlicedWassersteinDist_eq_norm_sub hr₁_nn hr₁_int hr₁_pos hs₁ hs₂,
    ← signedSlicedWassersteinDist_eq_norm_sub hr₂_nn hr₂_int hr₂_pos hs₁ hs₂]

end SignalClassAndSubspaceModel

section AffineEnergyAndHilbertConvexity

private lemma sq_sub_div_le (u b a : ℝ) (ha : 0 < a) :
    ((u - b) / a) ^ 2 ≤ (2 / a ^ 2) * u ^ 2 + (2 * b ^ 2 / a ^ 2) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  rw [div_pow, show (2 / a ^ 2) * u ^ 2 + (2 * b ^ 2 / a ^ 2) =
      (2 * u ^ 2 + 2 * b ^ 2) / a ^ 2 by ring]
  refine div_le_div_of_nonneg_right ?_ ha2.le
  nlinarith [sq_nonneg (u + b)]

private lemma integrable_comp_affine2D {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) {f : ℝ × ℝ → ℝ}
    (hf : Integrable f volume) :
    Integrable (fun xy : ℝ × ℝ ↦ f (a * xy.1 + b₁, a * xy.2 + b₂)) volume := by
  let ψ : ℝ × ℝ → ℝ := fun xy ↦ f (xy.1 + b₁, xy.2 + b₂)
  have hmp_add : MeasurePreserving (fun xy : ℝ × ℝ ↦ (xy.1 + b₁, xy.2 + b₂)) volume volume :=
    (measurePreserving_add_right volume b₁).prod (measurePreserving_add_right volume b₂)
  have hψ : Integrable ψ volume :=
    (hmp_add.integrable_comp_emb
      (Homeomorph.addRight (b₁, b₂)).measurableEmbedding).mpr hf
  have hψ_prod := (integrable_prod_iff hψ.1).mp hψ
  have hq1 : QuasiMeasurePreserving (fun x : ℝ ↦ a * x) volume volume :=
    Measure.quasiMeasurePreserving_smul (μ := volume) ha.ne'
  have haesm : AEStronglyMeasurable (fun xy : ℝ × ℝ ↦ ψ (a * xy.1, a * xy.2))
      (volume.prod volume) :=
    hψ.1.comp_quasiMeasurePreserving (hq1.prodMap hq1)
  change Integrable (fun xy : ℝ × ℝ ↦ ψ (a * xy.1, a * xy.2)) (volume.prod volume)
  rw [integrable_prod_iff haesm]
  refine ⟨?_, ?_⟩
  · filter_upwards [hq1.ae hψ_prod.1] with x hx
    exact (integrable_comp_mul_left_iff (fun y ↦ ψ (a * x, y)) ha.ne').mpr hx
  · have hcol_a : Integrable (fun x : ℝ ↦ ∫ y : ℝ, ‖ψ (a * x, y)‖) volume :=
      (integrable_comp_mul_left_iff (fun x ↦ ∫ y : ℝ, ‖ψ (x, y)‖) ha.ne').mpr hψ_prod.2
    refine (hcol_a.const_mul |a⁻¹|).congr (Eventually.of_forall fun x ↦ ?_)
    simp_rw [Measure.integral_comp_mul_left (fun y ↦ ‖ψ (a * x, y)‖) a, smul_eq_mul]

private lemma integrable_affine_moment {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ) {φ : ℝ × ℝ → ℝ}
    (hφ : Integrable φ volume)
    (hφ_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |φ xy|) volume) :
    Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 ^ 2 + xy.2 ^ 2) * |a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)|) volume := by
  let ψ : ℝ × ℝ → ℝ := fun uv ↦
    (((uv.1 - b₁) / a) ^ 2 + ((uv.2 - b₂) / a) ^ 2) * |φ uv|
  let dom : ℝ × ℝ → ℝ := fun uv ↦
    (2 / a ^ 2) * ((uv.1 ^ 2 + uv.2 ^ 2) * |φ uv|) +
      (2 * (b₁ ^ 2 + b₂ ^ 2) / a ^ 2) * |φ uv|
  have hquad_le : ∀ uv : ℝ × ℝ, ‖ψ uv‖ ≤ ‖dom uv‖ := by
    intro uv
    have hψ_nn : 0 ≤ ψ uv := mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)
    have hdom_nn : 0 ≤ dom uv := by
      dsimp only [dom]
      have hc1 : 0 ≤ 2 / a ^ 2 := by positivity
      have hc2 : 0 ≤ 2 * (b₁ ^ 2 + b₂ ^ 2) / a ^ 2 := by positivity
      exact add_nonneg
        (mul_nonneg hc1 (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (abs_nonneg _)))
        (mul_nonneg hc2 (abs_nonneg _))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hψ_nn, abs_of_nonneg hdom_nn]
    have h1 := sq_sub_div_le uv.1 b₁ a ha
    have h2 := sq_sub_div_le uv.2 b₂ a ha
    have hsum : ((uv.1 - b₁) / a) ^ 2 + ((uv.2 - b₂) / a) ^ 2 ≤
        2 / a ^ 2 * (uv.1 ^ 2 + uv.2 ^ 2) + 2 * (b₁ ^ 2 + b₂ ^ 2) / a ^ 2 := by
      calc ((uv.1 - b₁) / a) ^ 2 + ((uv.2 - b₂) / a) ^ 2
          ≤ (2 / a ^ 2 * uv.1 ^ 2 + 2 * b₁ ^ 2 / a ^ 2) +
            (2 / a ^ 2 * uv.2 ^ 2 + 2 * b₂ ^ 2 / a ^ 2) := add_le_add h1 h2
        _ = 2 / a ^ 2 * (uv.1 ^ 2 + uv.2 ^ 2) + 2 * (b₁ ^ 2 + b₂ ^ 2) / a ^ 2 := by ring
    calc ψ uv = (((uv.1 - b₁) / a) ^ 2 + ((uv.2 - b₂) / a) ^ 2) * |φ uv| := rfl
      _ ≤ (2 / a ^ 2 * (uv.1 ^ 2 + uv.2 ^ 2) + 2 * (b₁ ^ 2 + b₂ ^ 2) / a ^ 2) * |φ uv| :=
          mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
      _ = dom uv := by dsimp only [dom]; ring
  have hψ_dom : Integrable dom volume :=
    (hφ_mom.const_mul _).add (hφ.abs.const_mul _)
  have hψ_aesm : AEStronglyMeasurable ψ volume :=
    ((((measurable_fst.sub measurable_const).div_const a).pow_const 2).add
      (((measurable_snd.sub measurable_const).div_const a).pow_const 2)).aestronglyMeasurable.mul
      hφ.abs.aestronglyMeasurable
  have hψ_int : Integrable ψ volume := hψ_dom.mono hψ_aesm (Eventually.of_forall hquad_le)
  have hψ_a : Integrable (fun xy : ℝ × ℝ ↦ ψ (a * xy.1 + b₁, a * xy.2 + b₂)) volume :=
    integrable_comp_affine2D ha b₁ b₂ hψ_int
  refine (hψ_a.const_mul (a ^ 2)).congr (Eventually.of_forall fun xy ↦ ?_)
  dsimp only [ψ]
  have hx1 : (a * xy.1 + b₁ - b₁) / a = xy.1 := by field_simp [ha.ne']; ring
  have hx2 : (a * xy.2 + b₂ - b₂) / a = xy.2 := by field_simp [ha.ne']; ring
  rw [hx1, hx2, abs_mul, abs_of_nonneg (sq_nonneg a)]
  ring

private lemma slicedSecondMomentEnergy_affine_eq {a : ℝ} (ha : 0 < a) (b₁ b₂ : ℝ)
    {φ : ℝ × ℝ → ℝ} (hφ_int : Integrable φ volume)
    (hφ_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |φ xy|) volume)
    (isPos : Bool) (θ : ℝ) :
    let s : ℝ × ℝ → ℝ := fun xy ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)
    slicedSecondMomentEnergy s isPos θ ≤
      (2 / a ^ 2) * slicedSecondMomentEnergy φ isPos θ +
        2 * ((b₁ * Real.cos θ + b₂ * Real.sin θ) / a) ^ 2 := by
  intro s
  rw [slicedSecondMomentEnergy_def, slicedSecondMomentEnergy_def]
  let c : ℝ := b₁ * Real.cos θ + b₂ * Real.sin θ
  let pφ : ℝ → ℝ := if isPos then posPart (radon2D φ θ) else negPart (radon2D φ θ)
  let ps : ℝ → ℝ := if isPos then posPart (radon2D s θ) else negPart (radon2D s θ)
  have hps_eq : ps = fun t : ℝ ↦ a * pφ (a * t + c) := by
    ext t
    have hrad : radon2D s θ t = a * radon2D φ θ (a * t + c) :=
      radon2D_comp_affine ha b₁ b₂ φ θ t
    cases isPos
    · simp only [ps, pφ, Bool.false_eq_true, ↓reduceIte, negPart_apply, hrad]
      rw [← mul_neg a (radon2D φ θ (a * t + c)), mul_max_of_nonneg _ _ ha.le, mul_zero]
    · simp only [ps, pφ, ↓reduceIte, posPart_apply, hrad]
      rw [mul_max_of_nonneg _ _ ha.le, mul_zero]
  have hpφ_nn : ∀ t, 0 ≤ pφ t := fun t ↦ by
    cases isPos
    · exact negPart_nonneg _ _
    · exact posPart_nonneg _ _
  have hps_nn : ∀ t, 0 ≤ ps t := fun t ↦ by
    cases isPos
    · exact negPart_nonneg _ _
    · exact posPart_nonneg _ _
  have hpφ_int : Integrable pφ volume := by
    cases isPos
    · exact integrable_negPart (integrable_radon2D hφ_int θ)
    · exact integrable_posPart (integrable_radon2D hφ_int θ)
  have hs_int : Integrable s volume := integrable_affine2D ha b₁ b₂ hφ_int
  have hs_mom : Integrable (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |s xy|) volume :=
    integrable_affine_moment ha b₁ b₂ hφ_int hφ_mom
  have hps_int : Integrable ps volume := by
    cases isPos
    · exact integrable_negPart (integrable_radon2D hs_int θ)
    · exact integrable_posPart (integrable_radon2D hs_int θ)
  obtain ⟨hmom_φ, _⟩ := integrable_abs_radon2D_mul_sq hφ_int hφ_mom θ
  obtain ⟨hmom_s, _⟩ := integrable_abs_radon2D_mul_sq hs_int hs_mom θ
  have hpφ_mom : Integrable (fun t : ℝ ↦ pφ t * t ^ 2) volume := by
    cases isPos
    · exact integrable_mul_sq_negPart (integrable_radon2D hφ_int θ) hmom_φ
    · exact integrable_mul_sq_posPart (integrable_radon2D hφ_int θ) hmom_φ
  have hps_mom : Integrable (fun t : ℝ ↦ ps t * t ^ 2) volume := by
    cases isPos
    · exact integrable_mul_sq_negPart (integrable_radon2D hs_int θ) hmom_s
    · exact integrable_mul_sq_posPart (integrable_radon2D hs_int θ) hmom_s
  have hmass_eq : (∫ u : ℝ, ps u) = ∫ u : ℝ, pφ u := by
    rw [hps_eq, integral_const_mul,
      Measure.integral_comp_mul_left (fun v ↦ pφ (v + c)) a,
      integral_add_right_eq_self pφ c, smul_eq_mul, abs_inv, abs_of_pos ha]
    field_simp [ha.ne']
  by_cases hp_pos : 0 < ∫ u : ℝ, pφ u
  · have hs_pos : 0 < ∫ u : ℝ, ps u := hmass_eq ▸ hp_pos
    change (TauCeti.wassersteinEDist 2 (normDensityMeasure ps) (Measure.dirac 0)).toReal ^ 2 ≤
      (2 / a ^ 2) *
        (TauCeti.wassersteinEDist 2 (normDensityMeasure pφ) (Measure.dirac 0)).toReal ^ 2 +
        2 * (c / a) ^ 2
    rw [wassersteinEDist_dirac_zero_sq_eq_of_pos hps_nn hps_int hps_mom hs_pos,
      wassersteinEDist_dirac_zero_sq_eq_of_pos hpφ_nn hpφ_int hpφ_mom hp_pos, hmass_eq]
    have hnum_le : (∫ t : ℝ, ps t * t ^ 2) ≤
        (2 / a ^ 2) * (∫ u : ℝ, pφ u * u ^ 2) + 2 * (c / a) ^ 2 * (∫ u : ℝ, pφ u) := by
      have hnum_eq : (∫ t : ℝ, ps t * t ^ 2) =
          ∫ u : ℝ, pφ u * ((u - c) / a) ^ 2 := by
        have h1 : (fun t : ℝ ↦ ps t * t ^ 2) =
            fun t : ℝ ↦ a * (pφ (a * t + c) * ((a * t + c - c) / a) ^ 2) := by
          ext t
          rw [hps_eq]
          have ht : (a * t + c - c) / a = t := by field_simp [ha.ne']; ring
          rw [ht]
          ring
        rw [h1, integral_const_mul,
          Measure.integral_comp_mul_left (fun v ↦ pφ (v + c) * ((v + c - c) / a) ^ 2) a,
          integral_add_right_eq_self (fun u : ℝ ↦ pφ u * ((u - c) / a) ^ 2) c,
          smul_eq_mul, abs_inv, abs_of_pos ha]
        field_simp [ha.ne']
      rw [hnum_eq]
      have hdom_int : Integrable (fun u : ℝ ↦ (2 / a ^ 2) * (pφ u * u ^ 2) +
          (2 * (c / a) ^ 2) * pφ u) volume :=
        (hpφ_mom.const_mul _).add (hpφ_int.const_mul _)
      have hsub_int : Integrable (fun u : ℝ ↦ pφ u * ((u - c) / a) ^ 2) volume := by
        refine hdom_int.mono ?_ (Eventually.of_forall fun u ↦ ?_)
        · exact hpφ_int.1.mul (Continuous.aestronglyMeasurable (by fun_prop))
        · rw [Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hpφ_nn u) (sq_nonneg _)),
            abs_of_nonneg (add_nonneg (mul_nonneg (by positivity) (mul_nonneg (hpφ_nn u)
              (sq_nonneg _))) (mul_nonneg (by positivity) (hpφ_nn u)))]
          have hsq' : ((u - c) / a) ^ 2 ≤ 2 / a ^ 2 * u ^ 2 + 2 * (c / a) ^ 2 := by
            calc ((u - c) / a) ^ 2 ≤ 2 / a ^ 2 * u ^ 2 + 2 * c ^ 2 / a ^ 2 :=
                  sq_sub_div_le u c a ha
              _ = 2 / a ^ 2 * u ^ 2 + 2 * (c / a) ^ 2 := by ring
          calc pφ u * ((u - c) / a) ^ 2
              ≤ pφ u * ((2 / a ^ 2) * u ^ 2 + 2 * (c / a) ^ 2) :=
                mul_le_mul_of_nonneg_left hsq' (hpφ_nn u)
            _ = (2 / a ^ 2) * (pφ u * u ^ 2) + (2 * (c / a) ^ 2) * pφ u := by ring
      calc (∫ u : ℝ, pφ u * ((u - c) / a) ^ 2)
          ≤ ∫ u : ℝ, (2 / a ^ 2) * (pφ u * u ^ 2) + (2 * (c / a) ^ 2) * pφ u := by
            refine integral_mono hsub_int hdom_int fun u ↦ ?_
            have hsq' : ((u - c) / a) ^ 2 ≤ 2 / a ^ 2 * u ^ 2 + 2 * (c / a) ^ 2 := by
              calc ((u - c) / a) ^ 2 ≤ 2 / a ^ 2 * u ^ 2 + 2 * c ^ 2 / a ^ 2 :=
                    sq_sub_div_le u c a ha
                _ = 2 / a ^ 2 * u ^ 2 + 2 * (c / a) ^ 2 := by ring
            calc pφ u * ((u - c) / a) ^ 2
                ≤ pφ u * ((2 / a ^ 2) * u ^ 2 + 2 * (c / a) ^ 2) :=
                  mul_le_mul_of_nonneg_left hsq' (hpφ_nn u)
              _ = (2 / a ^ 2) * (pφ u * u ^ 2) + (2 * (c / a) ^ 2) * pφ u := by ring
        _ = (2 / a ^ 2) * (∫ u : ℝ, pφ u * u ^ 2) + 2 * (c / a) ^ 2 * (∫ u : ℝ, pφ u) := by
            rw [integral_add (hpφ_mom.const_mul _) (hpφ_int.const_mul _),
              integral_const_mul, integral_const_mul]
    rw [div_le_iff₀ hp_pos]
    calc (∫ t : ℝ, ps t * t ^ 2)
        ≤ (2 / a ^ 2) * (∫ u : ℝ, pφ u * u ^ 2) + 2 * (c / a) ^ 2 * (∫ u : ℝ, pφ u) := hnum_le
      _ = ((2 / a ^ 2) * ((∫ u : ℝ, pφ u * u ^ 2) / ∫ u : ℝ, pφ u) + 2 * (c / a) ^ 2) *
          (∫ u : ℝ, pφ u) := by
            field_simp [hp_pos.ne']
  · have hs_nonpos : ∫ u : ℝ, ps u ≤ 0 := hmass_eq ▸ le_of_not_gt hp_pos
    change (TauCeti.wassersteinEDist 2 (normDensityMeasure ps) (Measure.dirac 0)).toReal ^ 2 ≤
      (2 / a ^ 2) *
        (TauCeti.wassersteinEDist 2 (normDensityMeasure pφ) (Measure.dirac 0)).toReal ^ 2 +
        2 * (c / a) ^ 2
    rw [wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos hs_nonpos,
      wassersteinEDist_dirac_zero_sq_eq_zero_of_nonpos (le_of_not_gt hp_pos), mul_zero, zero_add]
    positivity

/-- Stability of `HasFiniteSlicedEnergy` under the 2D isotropic scaling-and-translation group
`affineSignalClass2D`: every member of `affineSignalClass2D φ` satisfies `HasFiniteSlicedEnergy`
whenever `φ` does. -/
theorem affineSignalClass2D_hasFiniteSlicedEnergy {φ : ℝ × ℝ → ℝ} (hφ : HasFiniteSlicedEnergy φ)
    {s : ℝ × ℝ → ℝ} (hs : s ∈ affineSignalClass2D φ) : HasFiniteSlicedEnergy s := by
  rcases hs with ⟨a, b₁, b₂, ha, rfl⟩
  have hφ' := (hasFiniteSlicedEnergy_iff φ).mp hφ
  have hs_int : Integrable (fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) volume :=
    integrable_affine2D ha b₁ b₂ hφ'.1
  have hs_mom : Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 ^ 2 + xy.2 ^ 2) * |a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)|) volume :=
    integrable_affine_moment ha b₁ b₂ hφ'.1 hφ'.2.1
  have henergy : ∀ isPos : Bool,
      IntegrableOn (slicedSecondMomentEnergy
        (fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) isPos)
        (Set.Icc 0 Real.pi) volume := by
    intro isPos
    have haesm : AEStronglyMeasurable (slicedSecondMomentEnergy
        (fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) isPos) angleMeasure := by
      have hm := aestronglyMeasurable_slicedWasserstein_sq hs_int hs_mom (integrable_zero _ _ _)
        (by simp) isPos
      refine hm.congr (ae_of_all _ fun θ ↦ ?_)
      have hrad0 : radon2D 0 θ = 0 := funext fun t ↦ by
        rw [radon2D_apply]
        exact planarRadonTransform_zero _ t
      change (TauCeti.wassersteinEDist 2
        (normDensityMeasure (if isPos then posPart (radon2D _ θ) else negPart (radon2D _ θ)))
        (normDensityMeasure (if isPos then posPart (radon2D 0 θ) else negPart (radon2D 0 θ)))
        ).toReal ^ 2 = slicedSecondMomentEnergy _ isPos θ
      rw [slicedSecondMomentEnergy_def]
      cases isPos <;> simp [hrad0, posPart_zero, negPart_zero, normDensityMeasure_zero]
    have hφ_en : IntegrableOn (slicedSecondMomentEnergy φ isPos) (Set.Icc 0 Real.pi) volume := by
      cases isPos
      · exact hφ'.2.2.2
      · exact hφ'.2.2.1
    have hconst : IntegrableOn (fun θ : ℝ ↦
        2 * ((b₁ * Real.cos θ + b₂ * Real.sin θ) / a) ^ 2) (Set.Icc 0 Real.pi) volume :=
      (Continuous.integrableOn_Icc (by fun_prop))
    have hdom := (hφ_en.const_mul (2 / a ^ 2)).add hconst
    refine hdom.mono' haesm (ae_of_all _ fun θ ↦ ?_)
    rw [slicedSecondMomentEnergy_def]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← slicedSecondMomentEnergy_def]
    exact slicedSecondMomentEnergy_affine_eq ha b₁ b₂ hφ'.1 hφ'.2.1 isPos θ
  exact (hasFiniteSlicedEnergy_iff _).mpr ⟨hs_int, hs_mom, henergy true, henergy false⟩

private lemma toAngleLp_congr_ae {f g : ℝ → ℝ} (h : f =ᵐ[angleMeasure] g) :
    toAngleLp f = toAngleLp g := by
  by_cases hf : MemLp f 2 angleMeasure
  · have hg : MemLp g 2 angleMeasure := hf.ae_eq h
    rw [toAngleLp_eq_toLp hf, toAngleLp_eq_toLp hg]
    exact Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))
  · have hg : ¬ MemLp g 2 angleMeasure := fun hg ↦ hf (hg.ae_eq h.symm)
    rw [toAngleLp_eq_zero_of_not_memLp hf, toAngleLp_eq_zero_of_not_memLp hg]

private lemma toRadonRefLp_congr_ae {r : ℝ × ℝ → ℝ} {f g : ℝ × ℝ → ℝ}
    (h : f =ᵐ[radonRefMeasure r] g) :
    toRadonRefLp r f = toRadonRefLp r g := by
  by_cases hf : MemLp f 2 (radonRefMeasure r)
  · have hg : MemLp g 2 (radonRefMeasure r) := hf.ae_eq h
    rw [toRadonRefLp_eq_toLp hf, toRadonRefLp_eq_toLp hg]
    exact Lp.ext (hf.coeFn_toLp.trans (h.trans hg.coeFn_toLp.symm))
  · have hg : ¬ MemLp g 2 (radonRefMeasure r) := fun hg ↦ hf (hg.ae_eq h.symm)
    rw [toRadonRefLp_eq_zero_of_not_memLp hf, toRadonRefLp_eq_zero_of_not_memLp hg]

private lemma ae_icc_radonRefMeasure {r : ℝ × ℝ → ℝ} (hr_int : Integrable r volume) :
    ∀ᵐ p : ℝ × ℝ ∂(radonRefMeasure r), p.1 ∈ Set.Icc (0 : ℝ) Real.pi := by
  have hd_eq : (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)) =
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (radon2D r p.1 p.2 / ∫ xy : ℝ × ℝ, r xy) := by
    ext p; rw [radon2D_integral_eq hr_int p.1]
  have hd_meas : AEMeasurable (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (radon2D r p.1 p.2 / ∫ u : ℝ, radon2D r p.1 u)) radonStripMeasure := by
    rw [hd_eq]
    exact ((aestronglyMeasurable_radon2D hr_int.aestronglyMeasurable).aemeasurable.div_const
      _).ennreal_ofReal
  rw [radonRefMeasure_def, ae_withDensity_iff' hd_meas]
  have hfst : ∀ᵐ p : ℝ × ℝ ∂radonStripMeasure, p.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  exact hfst.mono fun p hp _ ↦ hp

/-- If `s₁` and `s₂` have identical Radon slices on `[0, π]`, then their `RscdtHilbert r`
embeddings agree. -/
theorem toRscdtHilbert_congr_radon2D {r s₁ s₂ : ℝ × ℝ → ℝ} (hr_int : Integrable r volume)
    (hs : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, radon2D s₁ θ t = radon2D s₂ θ t) :
    toRscdtHilbert r s₁ = toRscdtHilbert r s₂ := by
  have hrad_icc : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, radon2D s₁ θ = radon2D s₂ θ := fun θ hθ ↦
    funext (hs θ hθ)
  have hae_ref : ∀ᵐ p : ℝ × ℝ ∂(radonRefMeasure r), p.1 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ae_icc_radonRefMeasure hr_int
  have hpos_ref : toRadonRefLp r (fun p : ℝ × ℝ ↦
      cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =
      toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) := by
    refine toRadonRefLp_congr_ae ?_
    filter_upwards [hae_ref] with p hp
    rw [hrad_icc p.1 hp]
  have hneg_ref : toRadonRefLp r (fun p : ℝ × ℝ ↦
      cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) =
      toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) := by
    refine toRadonRefLp_congr_ae ?_
    filter_upwards [hae_ref] with p hp
    rw [hrad_icc p.1 hp]
  have hae_ang : ∀ᵐ θ : ℝ ∂angleMeasure, θ ∈ Set.Icc (0 : ℝ) Real.pi :=
    ae_restrict_mem measurableSet_Icc
  have hpos_ang : toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₁ θ) u) =
      toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₂ θ) u) := by
    refine toAngleLp_congr_ae ?_
    filter_upwards [hae_ang] with θ hθ
    rw [hrad_icc θ hθ]
  have hneg_ang : toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₁ θ) u) =
      toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₂ θ) u) := by
    refine toAngleLp_congr_ae ?_
    filter_upwards [hae_ang] with θ hθ
    rw [hrad_icc θ hθ]
  rw [toRscdtHilbert_def, toRscdtHilbert_def, hpos_ref, hneg_ref, hpos_ang, hneg_ang]

private lemma toRscdtHilbert_convexComb_eq {r φ s₁ s₂ s₃ : ℝ × ℝ → ℝ}
    {g₁ g₂ g₃ : AngleDiffeoFamily}
    (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hr_pos_int : 0 < ∫ xy, r xy)
    (hφ_int : Integrable φ volume)
    (hs₁_en : HasFiniteSlicedEnergy s₁)
    (hs₂_en : HasFiniteSlicedEnergy s₂)
    (hs₃_en : HasFiniteSlicedEnergy s₃)
    (hsg₁ : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s₁ θ.1 t = deriv (g₁.slice θ) t * radon2D φ θ.1 (g₁.slice θ t))
    (hsg₂ : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s₂ θ.1 t = deriv (g₂.slice θ) t * radon2D φ θ.1 (g₂.slice θ t))
    (hsg₃ : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      radon2D s₃ θ.1 t = deriv (g₃.slice θ) t * radon2D φ θ.1 (g₃.slice θ t))
    {lam : ℝ}
    (hcb_eq : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      (g₃.slice θ).symm t =
        lam * (g₁.slice θ).symm t + (1 - lam) * (g₂.slice θ).symm t) :
    lam • toRscdtHilbert r s₁ + (1 - lam) • toRscdtHilbert r s₂ = toRscdtHilbert r s₃ := by
  have hp1 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₁ hr_pos hr_int hφ_int hsg₁ θ
  have hp2 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₂ hr_pos hr_int hφ_int hsg₂ θ
  have hp3 := fun θ ↦ rscdtTransform_comp_diffeo_piecewise g₃ hr_pos hr_int hφ_int hsg₃ θ
  have hm₁p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos_int hs₁_en
  have hm₂p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos_int hs₂_en
  have hm₃p := memLp_radonRef_posCdt hr_nonneg hr_int hr_pos_int hs₃_en
  have hm₁n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos_int hs₁_en
  have hm₂n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos_int hs₂_en
  have hm₃n := memLp_radonRef_negCdt hr_nonneg hr_int hr_pos_int hs₃_en
  have hs₁' := (hasFiniteSlicedEnergy_iff s₁).mp hs₁_en
  have hs₂' := (hasFiniteSlicedEnergy_iff s₂).mp hs₂_en
  have hs₃' := (hasFiniteSlicedEnergy_iff s₃).mp hs₃_en
  have hma₁p := memLp_angle_posNorm hs₁'.1
  have hma₂p := memLp_angle_posNorm hs₂'.1
  have hma₃p := memLp_angle_posNorm hs₃'.1
  have hma₁n := memLp_angle_negNorm hs₁'.1
  have hma₂n := memLp_angle_negNorm hs₂'.1
  have hma₃n := memLp_angle_negNorm hs₃'.1
  have hae_icc := ae_icc_radonRefMeasure hr_int
  have hpos_lp : lam • toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) +
      (1 - lam) • toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) =
      toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (posPart (radon2D s₃ p.1)) (radon2D r p.1) p.2) := by
    rw [toRadonRefLp_eq_toLp hm₁p, toRadonRefLp_eq_toLp hm₂p, toRadonRefLp_eq_toLp hm₃p]
    refine Lp.ext ?_
    have hae_sum : (((lam • hm₁p.toLp _ + (1 - lam) • hm₂p.toLp _ :
        Lp ℝ 2 (radonRefMeasure r)) : ℝ × ℝ → ℝ)) =ᵐ[radonRefMeasure r]
        fun p : ℝ × ℝ ↦
          lam * cdt1D (posPart (radon2D s₁ p.1)) (radon2D r p.1) p.2 +
            (1 - lam) * cdt1D (posPart (radon2D s₂ p.1)) (radon2D r p.1) p.2 := by
      filter_upwards [Lp.coeFn_add (lam • hm₁p.toLp _) ((1 - lam) • hm₂p.toLp _),
        Lp.coeFn_smul lam (hm₁p.toLp _), Lp.coeFn_smul (1 - lam) (hm₂p.toLp _),
        hm₁p.coeFn_toLp, hm₂p.coeFn_toLp] with p had hs1 hs2 h1p h2p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at had hs1 hs2 ⊢
      rw [had, hs1, hs2, h1p, h2p]
    filter_upwards [hae_sum, hm₃p.coeFn_toLp, hae_icc] with p hsum_p h3p hp_icc
    rw [hsum_p, h3p]
    obtain ⟨_, _, hpos1, _⟩ := hp1 ⟨p.1, hp_icc⟩
    obtain ⟨_, _, hpos2, _⟩ := hp2 ⟨p.1, hp_icc⟩
    obtain ⟨_, _, hpos3, _⟩ := hp3 ⟨p.1, hp_icc⟩
    rw [← rscdtTransform_posCdt r s₁ ⟨p.1, hp_icc⟩,
      ← rscdtTransform_posCdt r s₂ ⟨p.1, hp_icc⟩,
      ← rscdtTransform_posCdt r s₃ ⟨p.1, hp_icc⟩,
      hpos1 p.2, hpos2 p.2, hpos3 p.2]
    split_ifs with hpos_mass
    · exact (hcb_eq ⟨p.1, hp_icc⟩ ((rscdtTransform r φ ⟨p.1, hp_icc⟩).posCdt p.2)).symm
    · ring
  have hneg_lp : lam • toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2) +
      (1 - lam) • toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2) =
      toRadonRefLp r (fun p : ℝ × ℝ ↦
        cdt1D (negPart (radon2D s₃ p.1)) (radon2D r p.1) p.2) := by
    rw [toRadonRefLp_eq_toLp hm₁n, toRadonRefLp_eq_toLp hm₂n, toRadonRefLp_eq_toLp hm₃n]
    refine Lp.ext ?_
    have hae_sum : (((lam • hm₁n.toLp _ + (1 - lam) • hm₂n.toLp _ :
        Lp ℝ 2 (radonRefMeasure r)) : ℝ × ℝ → ℝ)) =ᵐ[radonRefMeasure r]
        fun p : ℝ × ℝ ↦
          lam * cdt1D (negPart (radon2D s₁ p.1)) (radon2D r p.1) p.2 +
            (1 - lam) * cdt1D (negPart (radon2D s₂ p.1)) (radon2D r p.1) p.2 := by
      filter_upwards [Lp.coeFn_add (lam • hm₁n.toLp _) ((1 - lam) • hm₂n.toLp _),
        Lp.coeFn_smul lam (hm₁n.toLp _), Lp.coeFn_smul (1 - lam) (hm₂n.toLp _),
        hm₁n.coeFn_toLp, hm₂n.coeFn_toLp] with p had hs1 hs2 h1p h2p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at had hs1 hs2 ⊢
      rw [had, hs1, hs2, h1p, h2p]
    filter_upwards [hae_sum, hm₃n.coeFn_toLp, hae_icc] with p hsum_p h3p hp_icc
    rw [hsum_p, h3p]
    obtain ⟨_, _, _, hneg1⟩ := hp1 ⟨p.1, hp_icc⟩
    obtain ⟨_, _, _, hneg2⟩ := hp2 ⟨p.1, hp_icc⟩
    obtain ⟨_, _, _, hneg3⟩ := hp3 ⟨p.1, hp_icc⟩
    rw [← rscdtTransform_negCdt r s₁ ⟨p.1, hp_icc⟩,
      ← rscdtTransform_negCdt r s₂ ⟨p.1, hp_icc⟩,
      ← rscdtTransform_negCdt r s₃ ⟨p.1, hp_icc⟩,
      hneg1 p.2, hneg2 p.2, hneg3 p.2]
    split_ifs with hneg_mass
    · exact (hcb_eq ⟨p.1, hp_icc⟩ ((rscdtTransform r φ ⟨p.1, hp_icc⟩).negCdt p.2)).symm
    · ring
  have hpos_na : lam • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₁ θ) u) +
      (1 - lam) • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₂ θ) u) =
      toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D s₃ θ) u) := by
    rw [toAngleLp_eq_toLp hma₁p, toAngleLp_eq_toLp hma₂p, toAngleLp_eq_toLp hma₃p]
    refine Lp.ext ?_
    have hae_sum : (((lam • hma₁p.toLp _ + (1 - lam) • hma₂p.toLp _ :
        Lp ℝ 2 angleMeasure) : ℝ → ℝ)) =ᵐ[angleMeasure]
        fun θ : ℝ ↦
          lam * (∫ u : ℝ, posPart (radon2D s₁ θ) u) +
            (1 - lam) * (∫ u : ℝ, posPart (radon2D s₂ θ) u) := by
      filter_upwards [Lp.coeFn_add (lam • hma₁p.toLp _) ((1 - lam) • hma₂p.toLp _),
        Lp.coeFn_smul lam (hma₁p.toLp _), Lp.coeFn_smul (1 - lam) (hma₂p.toLp _),
        hma₁p.coeFn_toLp, hma₂p.coeFn_toLp] with θ had hs1 hs2 h1p h2p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at had hs1 hs2 ⊢
      rw [had, hs1, hs2, h1p, h2p]
    filter_upwards [hae_sum, hma₃p.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with θ hsum_θ h3θ hθ_icc
    rw [hsum_θ, h3θ]
    obtain ⟨hpn1, _⟩ := hp1 ⟨θ, hθ_icc⟩
    obtain ⟨hpn2, _⟩ := hp2 ⟨θ, hθ_icc⟩
    obtain ⟨hpn3, _⟩ := hp3 ⟨θ, hθ_icc⟩
    rw [← rscdtTransform_posNorm r s₁ ⟨θ, hθ_icc⟩,
      ← rscdtTransform_posNorm r s₂ ⟨θ, hθ_icc⟩,
      ← rscdtTransform_posNorm r s₃ ⟨θ, hθ_icc⟩,
      hpn1, hpn2, hpn3]
    ring
  have hneg_na : lam • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₁ θ) u) +
      (1 - lam) • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₂ θ) u) =
      toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D s₃ θ) u) := by
    rw [toAngleLp_eq_toLp hma₁n, toAngleLp_eq_toLp hma₂n, toAngleLp_eq_toLp hma₃n]
    refine Lp.ext ?_
    have hae_sum : (((lam • hma₁n.toLp _ + (1 - lam) • hma₂n.toLp _ :
        Lp ℝ 2 angleMeasure) : ℝ → ℝ)) =ᵐ[angleMeasure]
        fun θ : ℝ ↦
          lam * (∫ u : ℝ, negPart (radon2D s₁ θ) u) +
            (1 - lam) * (∫ u : ℝ, negPart (radon2D s₂ θ) u) := by
      filter_upwards [Lp.coeFn_add (lam • hma₁n.toLp _) ((1 - lam) • hma₂n.toLp _),
        Lp.coeFn_smul lam (hma₁n.toLp _), Lp.coeFn_smul (1 - lam) (hma₂n.toLp _),
        hma₁n.coeFn_toLp, hma₂n.coeFn_toLp] with θ had hs1 hs2 h1p h2p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at had hs1 hs2 ⊢
      rw [had, hs1, hs2, h1p, h2p]
    filter_upwards [hae_sum, hma₃n.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with θ hsum_θ h3θ hθ_icc
    rw [hsum_θ, h3θ]
    obtain ⟨_, hnn1, _⟩ := hp1 ⟨θ, hθ_icc⟩
    obtain ⟨_, hnn2, _⟩ := hp2 ⟨θ, hθ_icc⟩
    obtain ⟨_, hnn3, _⟩ := hp3 ⟨θ, hθ_icc⟩
    rw [← rscdtTransform_negNorm r s₁ ⟨θ, hθ_icc⟩,
      ← rscdtTransform_negNorm r s₂ ⟨θ, hθ_icc⟩,
      ← rscdtTransform_negNorm r s₃ ⟨θ, hθ_icc⟩,
      hnn1, hnn2, hnn3]
    ring
  rw [toRscdtHilbert_def, toRscdtHilbert_def, toRscdtHilbert_def]
  apply WithLp.ofLp_injective
  refine Prod.ext ?_ ?_
  · apply WithLp.ofLp_injective
    exact Prod.ext hpos_lp hpos_na
  · apply WithLp.ofLp_injective
    exact Prod.ext hneg_lp hneg_na

/-- General Hilbert-space convexification inside `RscdtHilbert r` (Section 4.2, `main.tex:826`):
for any `AngleDiffeoFamily` subset `H` whose inverse image `(H_R)⁻¹` in `AngleBijectionFamily` is
convex and whose elements admit finite-energy Radon-range realizations,
`rscdtHilbertClass r (signalClass2D φ H)` is convex in `RscdtHilbert r`. -/
theorem convex_toRscdtHilbert_of_inv_convex {r φ : ℝ × ℝ → ℝ} (H : Set AngleDiffeoFamily)
    (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hr_pos_int : 0 < ∫ xy, r xy)
    (hφ_int : Integrable φ volume)
    (hinv_conv : IsConvexAngleSet (Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H)))
    (hrange : ∀ g ∈ H, ∃ s : ℝ × ℝ → ℝ, HasFiniteSlicedEnergy s ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
        radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t)) :
    Convex ℝ (rscdtHilbertClass r (signalClass2D φ H)) := by
  rintro _ ⟨s₁, hs₁_cls, rfl⟩ _ ⟨s₂, hs₂_cls, rfl⟩ lam b h0 hb hsum
  rcases (mem_rscdtClassImage_iff φ H s₁).mp (by simpa only [signalClass2D_def] using hs₁_cls)
    with ⟨_, g₁, hg₁, hsg₁⟩
  rcases (mem_rscdtClassImage_iff φ H s₂).mp (by simpa only [signalClass2D_def] using hs₂_cls)
    with ⟨_, g₂, hg₂, hsg₂⟩
  have h1 : lam ≤ 1 := by linarith
  have hb_eq : b = 1 - lam := by linarith
  subst hb_eq
  have hg₁_inv : g₁.toBijectionFamily⁻¹ ∈
      Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H) :=
    ⟨g₁.toBijectionFamily, ⟨g₁, hg₁, rfl⟩, rfl⟩
  have hg₂_inv : g₂.toBijectionFamily⁻¹ ∈
      Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H) :=
    ⟨g₂.toBijectionFamily, ⟨g₂, hg₂, rfl⟩, rfl⟩
  rw [isConvexAngleSet_def] at hinv_conv
  rcases hinv_conv _ _ hg₁_inv hg₂_inv h0 h1 with ⟨p, ⟨g₃, hg₃_mem, rfl⟩, hp_eq⟩
  have hcb_eq : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      (g₃.slice θ).symm t =
        lam * (g₁.slice θ).symm t + (1 - lam) * (g₂.slice θ).symm t := by
    intro θ t
    have hslice := congrArg (fun q : AngleBijectionFamily ↦ q.slice θ t) hp_eq
    simp only [AngleBijectionFamily.inv_slice, IncreasingBijection1D.inv_eq_symm,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_symm_apply,
      AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply] at hslice
    exact hslice
  obtain ⟨s₁', hs₁'_en, hsg₁'⟩ := hrange g₁ hg₁
  obtain ⟨s₂', hs₂'_en, hsg₂'⟩ := hrange g₂ hg₂
  obtain ⟨s₃, hs₃_en, hsg₃⟩ := hrange g₃ hg₃_mem
  have hs₁_eq : toRscdtHilbert r s₁ = toRscdtHilbert r s₁' :=
    toRscdtHilbert_congr_radon2D hr_int fun θ hθ t ↦ by
      rw [hsg₁ ⟨θ, hθ⟩ t, hsg₁' ⟨θ, hθ⟩ t]
  have hs₂_eq : toRscdtHilbert r s₂ = toRscdtHilbert r s₂' :=
    toRscdtHilbert_congr_radon2D hr_int fun θ hθ t ↦ by
      rw [hsg₂ ⟨θ, hθ⟩ t, hsg₂' ⟨θ, hθ⟩ t]
  refine ⟨s₃, ?_, ?_⟩
  · rw [signalClass2D_def, mem_rscdtClassImage_iff]
    exact ⟨((hasFiniteSlicedEnergy_iff s₃).mp hs₃_en).1, g₃, hg₃_mem, hsg₃⟩
  · rw [hs₁_eq, hs₂_eq]
    exact (toRscdtHilbert_convexComb_eq hr_nonneg hr_pos hr_int hr_pos_int hφ_int
      hs₁'_en hs₂'_en hs₃_en hsg₁' hsg₂' hsg₃ hcb_eq).symm

/-- Hilbert-space convexification for any `ConvexSubgroup` `H_R` of `AngleBijectionFamily`
(Section 4.2, `main.tex:826`): `rscdtHilbertClass r (signalClass2D φ H)` is convex inside
`RscdtHilbert r` for any lift `H ⊆ AngleDiffeoFamily` realizing `H_R` whose elements admit
finite-energy Radon-range realizations. -/
theorem convex_toRscdtHilbert_of_convexSubgroup {r φ : ℝ × ℝ → ℝ} (H_R : ConvexSubgroup)
    (H : Set AngleDiffeoFamily)
    (hH : AngleDiffeoFamily.toBijectionFamily '' H = (H_R : Set AngleBijectionFamily))
    (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hr_pos_int : 0 < ∫ xy, r xy)
    (hφ_int : Integrable φ volume)
    (hrange : ∀ g ∈ H, ∃ s : ℝ × ℝ → ℝ, HasFiniteSlicedEnergy s ∧
      ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
        radon2D s θ.1 t = deriv (g.slice θ) t * radon2D φ θ.1 (g.slice θ t)) :
    Convex ℝ (rscdtHilbertClass r (signalClass2D φ H)) := by
  have hinv_conv : IsConvexAngleSet (Inv.inv '' (AngleDiffeoFamily.toBijectionFamily '' H)) := by
    rw [hH]
    exact H_R.inv_isConvex
  exact convex_toRscdtHilbert_of_inv_convex H hr_nonneg hr_pos hr_int hr_pos_int hφ_int
    hinv_conv hrange

/-- Convexity of the Hilbert-space RSCDT image `rscdtHilbertClass r (affineSignalClass2D φ)` inside
`RscdtHilbert r` (Section 4.2, `main.tex:826`): because the convexification identity holds
slicewise, convex combinations of embeddings equal `toRscdtHilbert r s₃` for a member
`s₃ ∈ affineSignalClass2D φ`. -/
theorem convex_toRscdtHilbert_affineSignalClass2D {r φ : ℝ × ℝ → ℝ}
    (hr_nonneg : ∀ xy, 0 ≤ r xy)
    (hr_pos : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, ∀ t : ℝ, 0 < radon2D r θ t)
    (hr_int : Integrable r volume) (hr_pos_int : 0 < ∫ xy, r xy)
    (hφ : HasFiniteSlicedEnergy φ) :
    Convex ℝ (rscdtHilbertClass r (affineSignalClass2D φ)) := by
  rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ lam b h0 hb hsum
  have h1 : lam ≤ 1 := by linarith
  have hb_eq : b = 1 - lam := by linarith
  subst hb_eq
  rcases hs₁ with ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩
  rcases hs₂ with ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩
  let s₁fn : ℝ × ℝ → ℝ := fun xy ↦ a₁ ^ 2 * φ (a₁ * xy.1 + b₁₁, a₁ * xy.2 + b₁₂)
  let s₂fn : ℝ × ℝ → ℝ := fun xy ↦ a₂ ^ 2 * φ (a₂ * xy.1 + b₂₁, a₂ * xy.2 + b₂₂)
  have hmem1 : ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹ ∈
      affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem ((mem_affineConvexSubgroup_iff _).mpr
      ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩)
  have hmem2 : ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹ ∈
      affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem ((mem_affineConvexSubgroup_iff _).mpr
      ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩)
  have hcb : AngleBijectionFamily.convexComb lam h0 h1
      ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹
      ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹ ∈ affineConvexSubgroup :=
    affineConvexSubgroup.convexComb_mem hmem1 hmem2 h0 h1
  have hinv_cb : (AngleBijectionFamily.convexComb lam h0 h1
      ((affineAngleFamily a₁ b₁₁ b₁₂ ha₁).toBijectionFamily)⁻¹
      ((affineAngleFamily a₂ b₂₁ b₂₂ ha₂).toBijectionFamily)⁻¹)⁻¹ ∈ affineConvexSubgroup :=
    affineConvexSubgroup.toSubgroup.inv_mem hcb
  rw [mem_affineConvexSubgroup_iff] at hinv_cb
  rcases hinv_cb with ⟨a₃, b₃₁, b₃₂, ha₃, hinv_eq⟩
  let g₁ := affineAngleFamily a₁ b₁₁ b₁₂ ha₁
  let g₂ := affineAngleFamily a₂ b₂₁ b₂₂ ha₂
  let g₃ := affineAngleFamily a₃ b₃₁ b₃₂ ha₃
  let s₃fn : ℝ × ℝ → ℝ := fun xy ↦ a₃ ^ 2 * φ (a₃ * xy.1 + b₃₁, a₃ * xy.2 + b₃₂)
  have hs₁_en : HasFiniteSlicedEnergy s₁fn :=
    affineSignalClass2D_hasFiniteSlicedEnergy hφ ⟨a₁, b₁₁, b₁₂, ha₁, rfl⟩
  have hs₂_en : HasFiniteSlicedEnergy s₂fn :=
    affineSignalClass2D_hasFiniteSlicedEnergy hφ ⟨a₂, b₂₁, b₂₂, ha₂, rfl⟩
  have hs₃_en : HasFiniteSlicedEnergy s₃fn :=
    affineSignalClass2D_hasFiniteSlicedEnergy hφ ⟨a₃, b₃₁, b₃₂, ha₃, rfl⟩
  have hcb_eq : ∀ (θ : Set.Icc (0 : ℝ) Real.pi) (t : ℝ),
      (g₃.slice θ).symm t =
        lam * (g₁.slice θ).symm t + (1 - lam) * (g₂.slice θ).symm t := by
    intro θ t
    have hsymm := congrArg (fun p : AngleBijectionFamily ↦ (p⁻¹).slice θ t) hinv_eq
    simp only [inv_inv, AngleBijectionFamily.inv_slice, IncreasingBijection1D.inv_eq_symm,
      AngleDiffeoFamily.toBijectionFamily_slice, IncreasingDiffeo1D.toBijection_symm_apply,
      AngleBijectionFamily.convexComb_slice, IncreasingBijection1D.convexComb_apply] at hsymm
    exact hsymm.symm
  refine ⟨s₃fn, ⟨a₃, b₃₁, b₃₂, ha₃, rfl⟩, ?_⟩
  exact (toRscdtHilbert_convexComb_eq hr_nonneg hr_pos hr_int hr_pos_int
    ((hasFiniteSlicedEnergy_iff φ).mp hφ).1
    hs₁_en hs₂_en hs₃_en
    (radon2D_comp_affineAngleFamily ha₁ b₁₁ b₁₂ φ)
    (radon2D_comp_affineAngleFamily ha₂ b₂₁ b₂₂ φ)
    (radon2D_comp_affineAngleFamily ha₃ b₃₁ b₃₂ φ)
    hcb_eq).symm

end AffineEnergyAndHilbertConvexity

section NearestSubspaceClassifier

/-- Any finite-dimensional training span `U = Submodule.span ℝ (Set.range v)` in
`RscdtHilbert r` is closed and hence admits an orthogonal projection
(`Submodule.HasOrthogonalProjection`) (Sections 4.2.1–4.2.2, `main.tex:838–847`). -/
theorem hasOrthogonalProjection_span_range {r : ℝ × ℝ → ℝ} {ι : Type*} [Finite ι]
    (v : ι → RscdtHilbert r) :
    (Submodule.span ℝ (Set.range v)).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range v)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  exact Submodule.hasOrthogonalProjection_iff_isClosed.mpr
    (Submodule.isClosed_of_finiteDimensional _)

/-- Orthonormal-basis projector matrix representation `A = B Bᵀ = ∑ i, rankOne ℝ b_i b_i`
(eq. (4.5), `main.tex:844–847`). -/
theorem starProjection_eq_sum_rankOne_orthonormalBasis {r : ℝ × ℝ → ℝ} {ι : Type*} [Fintype ι]
    {U : Submodule ℝ (RscdtHilbert r)} [U.HasOrthogonalProjection]
    (b : OrthonormalBasis ι ℝ U) :
    U.starProjection =
      ∑ i, InnerProductSpace.rankOne ℝ (b i : RscdtHilbert r) (b i : RscdtHilbert r) :=
  b.starProjection_eq_sum_rankOne

/-- Gram–Schmidt orthogonalization training step (`main.tex:839–840`): the orthogonal projector
onto `U = span (range v)` decomposes as the sum of rank-one outer products
`∑ i, rankOne ℝ (gramSchmidtNormed ℝ v i) (gramSchmidtNormed ℝ v i)`. -/
theorem starProjection_span_eq_sum_rankOne_gramSchmidt {r : ℝ × ℝ → ℝ} {ι : Type*}
    [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
    (v : ι → RscdtHilbert r)
    {U : Submodule ℝ (RscdtHilbert r)} [U.HasOrthogonalProjection]
    (hU : Submodule.span ℝ (Set.range v) = U) :
    U.starProjection =
      ∑ i, InnerProductSpace.rankOne ℝ
        (InnerProductSpace.gramSchmidtNormed ℝ v i)
        (InnerProductSpace.gramSchmidtNormed ℝ v i) :=
  InnerProductSpace.starProjection_eq_sum_rankOne_gramSchmidtNormed v hU

/-- Exact squared subspace distance identity (`main.tex:842–845`):
`Metric.infDist x U = ‖x - U.starProjection x‖` and
`Metric.infDist x U ^ 2 = ‖x - U.starProjection x‖ ^ 2`. -/
theorem infDist_span_eq_norm_sub_starProjection {r : ℝ × ℝ → ℝ}
    (U : Submodule ℝ (RscdtHilbert r)) [U.HasOrthogonalProjection] (x : RscdtHilbert r) :
    Metric.infDist x (U : Set (RscdtHilbert r)) = ‖x - U.starProjection x‖ ∧
      Metric.infDist x (U : Set (RscdtHilbert r)) ^ 2 = ‖x - U.starProjection x‖ ^ 2 := by
  have h : Metric.infDist x (U : Set (RscdtHilbert r)) = ‖x - U.starProjection x‖ := by
    rw [← U.dist_starProjection_eq_infDist x, dist_eq_norm]
  exact ⟨h, congrArg (fun t : ℝ ↦ t ^ 2) h⟩

/-- Exact RSCDT-NS classification guarantee (Section 4.2, eqs. (4.4) and
(4.5), `main.tex:831–847`): when a test embedding `x` belongs to class-`k`
subspace `U k` and does not belong to any distinct closed subspace `U p` (`p ≠ k`), its orthogonal
projection residual onto `U k` is zero while every other class `p ≠ k` has strictly positive
residual `0 < ‖x - (U p).starProjection x‖^2 = Metric.infDist x (U p)^2`. -/
theorem rscdtNearestSubspace_exact {r : ℝ × ℝ → ℝ} {κ : Type*}
    (U : κ → Submodule ℝ (RscdtHilbert r)) [∀ i, (U i).HasOrthogonalProjection]
    {x : RscdtHilbert r} {k : κ}
    (hx_k : x ∈ U k) (hx_not : ∀ p, p ≠ k → x ∉ U p) :
    ‖x - (U k).starProjection x‖ ^ 2 = 0 ∧
      Metric.infDist x ((U k : Submodule ℝ (RscdtHilbert r)) : Set (RscdtHilbert r)) ^ 2 = 0 ∧
      ∀ p, p ≠ k →
        0 < ‖x - (U p).starProjection x‖ ^ 2 ∧
        0 < Metric.infDist x ((U p : Submodule ℝ (RscdtHilbert r)) : Set (RscdtHilbert r)) ^ 2 := by
  have hk_eq : (U k).starProjection x = x := (U k).starProjection_eq_self_iff.mpr hx_k
  have hk_zero : ‖x - (U k).starProjection x‖ ^ 2 = 0 := by
    rw [hk_eq, sub_self, norm_zero, zero_pow two_ne_zero]
  have hk_inf : Metric.infDist x ((U k : Submodule ℝ (RscdtHilbert r)) : Set _) ^ 2 = 0 := by
    rw [(infDist_span_eq_norm_sub_starProjection (U k) x).2, hk_zero]
  refine ⟨hk_zero, hk_inf, fun p hpk ↦ ?_⟩
  have hne : (U p).starProjection x ≠ x := by
    intro heq
    exact hx_not p hpk ((U p).starProjection_eq_self_iff.mp heq)
  have hsub_ne : x - (U p).starProjection x ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpos : 0 < ‖x - (U p).starProjection x‖ ^ 2 :=
    pow_pos (norm_pos_iff.mpr hsub_ne) 2
  exact ⟨hpos, (infDist_span_eq_norm_sub_starProjection (U p) x).2 ▸ hpos⟩

end NearestSubspaceClassifier

section SimulatedSignedWitness

/-- Compactly supported circular bump blob centered at `(c₁, c₂)` of radius `1`:
`max 0 (1 - ((x - c₁)² + (y - c₂)²))`. -/
@[nolint defsWithUnderscore]
def simBlob (c₁ c₂ : ℝ) (xy : ℝ × ℝ) : ℝ :=
  max 0 (1 - ((xy.1 - c₁) ^ 2 + (xy.2 - c₂) ^ 2))

private lemma simBlob_continuous (c₁ c₂ : ℝ) : Continuous (simBlob c₁ c₂) := by
  unfold simBlob; fun_prop

private lemma simBlob_nonneg (c₁ c₂ : ℝ) (xy : ℝ × ℝ) : 0 ≤ simBlob c₁ c₂ xy :=
  le_max_left _ _

private lemma simBlob_hasCompactSupport (c₁ c₂ : ℝ) : HasCompactSupport (simBlob c₁ c₂) := by
  refine HasCompactSupport.intro (isCompact_closedBall (c₁, c₂) 2) fun xy hxy ↦ ?_
  rw [simBlob, max_eq_left]
  simp only [Metric.mem_closedBall, Prod.dist_eq, not_le] at hxy
  have hdist : 1 ≤ (xy.1 - c₁) ^ 2 + (xy.2 - c₂) ^ 2 := by
    rcases lt_sup_iff.mp hxy with hx | hy
    · have hx' : 2 < |xy.1 - c₁| := by simpa [Real.dist_eq] using hx
      have hx2 : 4 ≤ (xy.1 - c₁) ^ 2 := by
        have hle : |(2 : ℝ)| ≤ |xy.1 - c₁| := by
          rw [abs_of_pos (by norm_num)]; exact hx'.le
        have := sq_le_sq.mpr hle
        nlinarith [sq_abs (xy.1 - c₁)]
      linarith [sq_nonneg (xy.2 - c₂)]
    · have hy' : 2 < |xy.2 - c₂| := by simpa [Real.dist_eq] using hy
      have hy2 : 4 ≤ (xy.2 - c₂) ^ 2 := by
        have hle : |(2 : ℝ)| ≤ |xy.2 - c₂| := by
          rw [abs_of_pos (by norm_num)]; exact hy'.le
        have := sq_le_sq.mpr hle
        nlinarith [sq_abs (xy.2 - c₂)]
      linarith [sq_nonneg (xy.1 - c₁)]
  linarith

/-- Simulated Class 1 three-blob signed image template (`Section 5.1`, `figures/IMG_Sim.png`):
two positive circular blobs at `(-3, 0)` and `(3, 0)` and one negative circular blob at `(0, 3)`. -/
@[nolint defsWithUnderscore]
def simClass1Template (xy : ℝ × ℝ) : ℝ :=
  simBlob (-3) 0 xy + simBlob 3 0 xy - simBlob 0 3 xy

/-- Simulated Class 2 three-blob signed image template (`Section 5.1`, `figures/IMG_Sim.png`):
sign-negated template `φ₂ = -φ₁` with two negative circular blobs and one positive circular blob,
satisfying `|φ₂| = |φ₁|` everywhere while separating signed classes. -/
@[nolint defsWithUnderscore]
def simClass2Template (xy : ℝ × ℝ) : ℝ :=
  -simClass1Template xy

/-- Pointwise modulus equality `|simClass2Template xy| = |simClass1Template xy|`. -/
theorem abs_simClass2Template (xy : ℝ × ℝ) :
    |simClass2Template xy| = |simClass1Template xy| :=
  abs_neg (simClass1Template xy)

/-- Vanishing unsigned sliced-Wasserstein distance between `|simClass1Template|` and
`|simClass2Template|` (`Section 5.1`, explaining why absolute-value RCDT fails to distinguish the
two classes). -/
theorem slicedWassersteinDist_abs_simClass_eq_zero :
    slicedWassersteinDist (fun xy ↦ |simClass1Template xy|) (fun xy ↦ |simClass2Template xy|) =
      0 := by
  have heq : (fun xy : ℝ × ℝ ↦ |simClass2Template xy|) = fun xy : ℝ × ℝ ↦ |simClass1Template xy| :=
    funext abs_simClass2Template
  rw [heq, slicedWassersteinDist_def, slicedWassersteinDistSq_def]
  have hzero : (fun θ : ℝ ↦ (TauCeti.wassersteinEDist 2
      (normDensityMeasure (radon2D (fun xy ↦ |simClass1Template xy|) θ))
      (normDensityMeasure (radon2D (fun xy ↦ |simClass1Template xy|) θ))).toReal ^ 2) = 0 := by
    ext θ
    simp [TauCeti.wassersteinEDist_self]
  rw [hzero]
  simp

private lemma integral_simBlob (c₁ c₂ : ℝ) :
    0 < ∫ xy : ℝ × ℝ, simBlob c₁ c₂ xy := by
  have hc : Continuous (simBlob c₁ c₂) := simBlob_continuous c₁ c₂
  have hs : HasCompactSupport (simBlob c₁ c₂) := simBlob_hasCompactSupport c₁ c₂
  have hi : Integrable (simBlob c₁ c₂) volume := hc.integrable_of_hasCompactSupport hs
  rw [integral_pos_iff_support_of_nonneg (simBlob_nonneg c₁ c₂) hi]
  have hsub : Set.Ioo (c₁ - 1 / 2) (c₁ + 1 / 2) ×ˢ Set.Ioo (c₂ - 1 / 2) (c₂ + 1 / 2) ⊆
      Function.support (simBlob c₁ c₂) := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rw [Function.mem_support, simBlob]
    have hx2 : (x - c₁) ^ 2 < 1 / 4 := by
      have h1 : |x - c₁| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (x - c₁)]
    have hy2 : (y - c₂) ^ 2 < 1 / 4 := by
      have h1 : |y - c₂| < 1 / 2 := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (y - c₂)]
    have hpos : 0 < 1 - ((x - c₁) ^ 2 + (y - c₂) ^ 2) := by linarith
    rw [max_eq_right hpos.le]
    exact hpos.ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  have hlen1 : c₁ + 1 / 2 - (c₁ - 1 / 2) = 1 := by ring
  have hlen2 : c₂ + 1 / 2 - (c₂ - 1 / 2) = 1 := by ring
  rw [hlen1, hlen2]
  simp

/-- Both `simClass1Template` and `simClass2Template` satisfy `HasFiniteSlicedEnergy`, and
`∫ simClass1Template = I > 0` whereas `∫ simClass2Template = -I < 0` (since two equal positive
blobs minus one negative blob leave strictly positive net mass). -/
theorem hasFiniteSlicedEnergy_and_integral_simClass :
    HasFiniteSlicedEnergy simClass1Template ∧
    HasFiniteSlicedEnergy simClass2Template ∧
    0 < (∫ xy : ℝ × ℝ, simClass1Template xy) ∧
    (∫ xy : ℝ × ℝ, simClass2Template xy) = -(∫ xy : ℝ × ℝ, simClass1Template xy) := by
  have hc1 : Continuous simClass1Template := by
    unfold simClass1Template
    exact ((simBlob_continuous (-3) 0).add (simBlob_continuous 3 0)).sub (simBlob_continuous 0 3)
  have hs1_supp : HasCompactSupport simClass1Template := by
    unfold simClass1Template
    exact ((simBlob_hasCompactSupport (-3) 0).add (simBlob_hasCompactSupport 3 0)).sub
      (simBlob_hasCompactSupport 0 3)
  have hc2 : Continuous simClass2Template := hc1.neg
  have hs2_supp : HasCompactSupport simClass2Template := hs1_supp.neg
  have hs1_int : Integrable simClass1Template volume := hc1.integrable_of_hasCompactSupport hs1_supp
  have hs2_int : Integrable simClass2Template volume := hc2.integrable_of_hasCompactSupport hs2_supp
  have hs1_mom : Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 ^ 2 + xy.2 ^ 2) * |simClass1Template xy|) volume := by
    have hcont : Continuous (fun xy : ℝ × ℝ ↦ (xy.1 ^ 2 + xy.2 ^ 2) * |simClass1Template xy|) :=
      (by fun_prop : Continuous fun xy : ℝ × ℝ ↦ xy.1 ^ 2 + xy.2 ^ 2).mul hc1.abs
    have hsupp : HasCompactSupport (fun xy : ℝ × ℝ ↦
        (xy.1 ^ 2 + xy.2 ^ 2) * |simClass1Template xy|) :=
      (hs1_supp.comp_left abs_zero).mul_left
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hs2_mom : Integrable (fun xy : ℝ × ℝ ↦
      (xy.1 ^ 2 + xy.2 ^ 2) * |simClass2Template xy|) volume := by
    refine hs1_mom.congr (Eventually.of_forall fun xy ↦ ?_)
    dsimp only
    rw [abs_simClass2Template]
  have hfse1 : HasFiniteSlicedEnergy simClass1Template :=
    hasFiniteSlicedEnergy_of_hasCompactSupport hs1_supp hs1_int hs1_mom
  have hfse2 : HasFiniteSlicedEnergy simClass2Template :=
    hasFiniteSlicedEnergy_of_hasCompactSupport hs2_supp hs2_int hs2_mom
  have hi_b1 : Integrable (simBlob (-3) 0) volume :=
    (simBlob_continuous (-3) 0).integrable_of_hasCompactSupport (simBlob_hasCompactSupport (-3) 0)
  have hi_b2 : Integrable (simBlob 3 0) volume :=
    (simBlob_continuous 3 0).integrable_of_hasCompactSupport (simBlob_hasCompactSupport 3 0)
  have hi_b3 : Integrable (simBlob 0 3) volume :=
    (simBlob_continuous 0 3).integrable_of_hasCompactSupport (simBlob_hasCompactSupport 0 3)
  have h_eq13 : (∫ xy : ℝ × ℝ, simBlob (-3) 0 xy) = ∫ xy : ℝ × ℝ, simBlob 0 3 xy := by
    let shift : ℝ × ℝ → ℝ × ℝ := fun xy ↦ (xy.1 + 3, xy.2 + 3)
    have hmp : MeasurePreserving shift volume volume :=
      (measurePreserving_add_right volume 3).prod (measurePreserving_add_right volume 3)
    have hcomp : (fun xy : ℝ × ℝ ↦ simBlob 0 3 (shift xy)) = simBlob (-3) 0 := by
      ext ⟨x, y⟩
      simp only [simBlob, shift]
      congr 2
      ring
    have hmeas_emb : MeasurableEmbedding shift := by
      let h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.addRight (3 : ℝ)).prodCongr
        (Homeomorph.addRight (3 : ℝ))
      exact h.measurableEmbedding
    rw [← hcomp]
    exact hmp.integral_comp hmeas_emb (simBlob 0 3)
  have h1_val : (∫ xy : ℝ × ℝ, simClass1Template xy) = ∫ xy : ℝ × ℝ, simBlob 3 0 xy := by
    have heq1 : (fun xy : ℝ × ℝ ↦ simClass1Template xy) =
        fun xy : ℝ × ℝ ↦ (simBlob (-3) 0 xy + simBlob 3 0 xy) - simBlob 0 3 xy := rfl
    have hi_b12 : Integrable (fun xy : ℝ × ℝ ↦ simBlob (-3) 0 xy + simBlob 3 0 xy) volume :=
      hi_b1.add hi_b2
    rw [heq1, integral_sub hi_b12 hi_b3, integral_add hi_b1 hi_b2, h_eq13]
    ring
  have h1_pos : 0 < ∫ xy : ℝ × ℝ, simClass1Template xy := by
    rw [h1_val]
    exact integral_simBlob 3 0
  have h2_eq : (∫ xy : ℝ × ℝ, simClass2Template xy) = -(∫ xy : ℝ × ℝ, simClass1Template xy) := by
    change (∫ xy : ℝ × ℝ, -simClass1Template xy) = _
    exact integral_neg simClass1Template
  exact ⟨hfse1, hfse2, h1_pos, h2_eq⟩

/-- Strict signed sliced-Wasserstein separation `0 < signedSlicedWassersteinDist s₁ s₂` between
`simClass1Template` and `simClass2Template` (`Section 5.1`, contrast with
`slicedWassersteinDist_abs_simClass_eq_zero`). -/
theorem signedSlicedWassersteinDist_simClass_pos :
    0 < signedSlicedWassersteinDist simClass1Template simClass2Template := by
  obtain ⟨hf1, hf2, h1_pos, h2_eq⟩ := hasFiniteSlicedEnergy_and_integral_simClass
  by_contra hle
  have hzero : signedSlicedWassersteinDist simClass1Template simClass2Template = 0 :=
    le_antisymm (not_lt.mp hle) (signedSlicedWassersteinDist_nonneg _ _)
  have hae : simClass1Template =ᵐ[volume] simClass2Template :=
    (signedSlicedWassersteinDist_eq_zero_iff hf1 hf2).mp hzero
  have hint_eq : (∫ xy : ℝ × ℝ, simClass1Template xy) = ∫ xy : ℝ × ℝ, simClass2Template xy :=
    integral_congr_ae hae
  rw [h2_eq] at hint_eq
  linarith

/-- Disjointness of the 2D affine classes `affineSignalClass2D simClass1Template` and
`affineSignalClass2D simClass2Template` (every affine scaling-and-translation of `simClass1Template`
has strictly positive integral, while every affine scaling-and-translation of `simClass2Template`
has strictly negative integral). -/
theorem disjoint_affineSignalClass2D_simClass :
    Disjoint (affineSignalClass2D simClass1Template) (affineSignalClass2D simClass2Template) := by
  obtain ⟨hf1, hf2, h1_pos, h2_eq⟩ := hasFiniteSlicedEnergy_and_integral_simClass
  have hint_aff : ∀ {a b₁ b₂ : ℝ} (ha : 0 < a) (φ : ℝ × ℝ → ℝ), Integrable φ volume →
      (∫ xy : ℝ × ℝ, a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) = ∫ uv : ℝ × ℝ, φ uv := by
    intro a b₁ b₂ ha φ hφ
    have hrad := radon2D_comp_affine ha b₁ b₂ φ 0
    have hint1 : Integrable (fun xy : ℝ × ℝ ↦ a ^ 2 * φ (a * xy.1 + b₁, a * xy.2 + b₂)) volume :=
      integrable_affine2D ha b₁ b₂ hφ
    rw [← radon2D_integral_eq hint1 0, ← radon2D_integral_eq hφ 0]
    simp_rw [hrad]
    rw [integral_const_mul,
      Measure.integral_comp_mul_left (fun v ↦ radon2D φ 0 (v + (b₁ * Real.cos 0 + b₂ * Real.sin 0)))
        a,
      integral_add_right_eq_self (radon2D φ 0) (b₁ * Real.cos 0 + b₂ * Real.sin 0),
      smul_eq_mul, abs_inv, abs_of_pos ha]
    field_simp [ha.ne']
  rw [Set.disjoint_left]
  rintro s ⟨a₁, b₁₁, b₁₂, ha₁, hs₁⟩ ⟨a₂, b₂₁, b₂₂, ha₂, hs₂⟩
  have h1 : (∫ xy : ℝ × ℝ, s xy) = ∫ xy : ℝ × ℝ, simClass1Template xy := by
    rw [hs₁]; exact hint_aff ha₁ simClass1Template ((hasFiniteSlicedEnergy_iff _).mp hf1).1
  have h2 : (∫ xy : ℝ × ℝ, s xy) = ∫ xy : ℝ × ℝ, simClass2Template xy := by
    rw [hs₂]; exact hint_aff ha₂ simClass2Template ((hasFiniteSlicedEnergy_iff _).mp hf2).1
  rw [h1, h2_eq] at h2
  linarith

/-- Strict Hilbert-space linear separation (`Section 5.1`, `RSCDT-NS`): in `RscdtHilbert r` (for
`r = planarGaussian 1`), the class-1 embedding `toRscdtHilbert r simClass1Template` lies outside
the 1D subspace `Submodule.span ℝ {toRscdtHilbert r simClass2Template}` (`Metric.infDist > 0`). -/
theorem infDist_simClass1_span_simClass2_pos :
    let r : ℝ × ℝ → ℝ := planarGaussian 1
    let U₂ : Submodule ℝ (RscdtHilbert r) :=
      Submodule.span ℝ {toRscdtHilbert r simClass2Template}
    0 < Metric.infDist (toRscdtHilbert r simClass1Template) (U₂ : Set (RscdtHilbert r)) := by
  intro r U₂
  have hU₂_proj : U₂.HasOrthogonalProjection := by
    have hsp :
        Submodule.span ℝ (Set.range fun _ : Unit ↦ toRscdtHilbert r simClass2Template) = U₂ := by
      simp [U₂, Set.range_const]
    rw [← hsp]
    exact hasOrthogonalProjection_span_range _
  obtain ⟨hf1, hf2, h1_pos, _⟩ := hasFiniteSlicedEnergy_and_integral_simClass
  have hf1' := (hasFiniteSlicedEnergy_iff simClass1Template).mp hf1
  have hf2' := (hasFiniteSlicedEnergy_iff simClass2Template).mp hf2
  have hnot : toRscdtHilbert r simClass1Template ∉ U₂ := by
    intro hmem
    rw [Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    rw [toRscdtHilbert_def, toRscdtHilbert_def] at hc
    have hpos_na : c • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D simClass2Template θ) u) =
        toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D simClass1Template θ) u) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.1).ofLp.2) hc
    have hneg_na : c • toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D simClass2Template θ) u) =
        toAngleLp (fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D simClass1Template θ) u) :=
      congrArg (fun v : RscdtHilbert r ↦ (v.ofLp.2).ofLp.2) hc
    have hm1p := memLp_angle_posNorm hf1'.1
    have hm2p := memLp_angle_posNorm hf2'.1
    have hm1n := memLp_angle_negNorm hf1'.1
    have hm2n := memLp_angle_negNorm hf2'.1
    rw [toAngleLp_eq_toLp hm1p, toAngleLp_eq_toLp hm2p] at hpos_na
    rw [toAngleLp_eq_toLp hm1n, toAngleLp_eq_toLp hm2n] at hneg_na
    have hae_pos : (fun θ : ℝ ↦ c * ∫ u : ℝ, posPart (radon2D simClass2Template θ) u) =ᵐ[
        angleMeasure] fun θ : ℝ ↦ ∫ u : ℝ, posPart (radon2D simClass1Template θ) u := by
      have hae_c : (fun θ : ℝ ↦ c * (hm2p.toLp _ : ℝ → ℝ) θ) =ᵐ[angleMeasure]
          (hm1p.toLp _ : ℝ → ℝ) :=
        (Lp.coeFn_smul c (hm2p.toLp _)).symm.trans (EventuallyEq.of_eq
          (congrArg (fun f : Lp ℝ 2 angleMeasure ↦ (f : ℝ → ℝ)) hpos_na))
      filter_upwards [hae_c, hm2p.coeFn_toLp, hm1p.coeFn_toLp] with θ hθ h2 h1
      rw [← h2, hθ, h1]
    have hae_neg : (fun θ : ℝ ↦ c * ∫ u : ℝ, negPart (radon2D simClass2Template θ) u) =ᵐ[
        angleMeasure] fun θ : ℝ ↦ ∫ u : ℝ, negPart (radon2D simClass1Template θ) u := by
      have hae_c : (fun θ : ℝ ↦ c * (hm2n.toLp _ : ℝ → ℝ) θ) =ᵐ[angleMeasure]
          (hm1n.toLp _ : ℝ → ℝ) :=
        (Lp.coeFn_smul c (hm2n.toLp _)).symm.trans (EventuallyEq.of_eq
          (congrArg (fun f : Lp ℝ 2 angleMeasure ↦ (f : ℝ → ℝ)) hneg_na))
      filter_upwards [hae_c, hm2n.coeFn_toLp, hm1n.coeFn_toLp] with θ hθ h2 h1
      rw [← h2, hθ, h1]
    have hnonempty : ∃ θ : ℝ,
        c * (∫ u : ℝ, posPart (radon2D simClass2Template θ) u) =
          (∫ u : ℝ, posPart (radon2D simClass1Template θ) u) ∧
        c * (∫ u : ℝ, negPart (radon2D simClass2Template θ) u) =
          (∫ u : ℝ, negPart (radon2D simClass1Template θ) u) := by
      have hand := hae_pos.and hae_neg
      by_contra hnone
      push Not at hnone
      have hnull : angleMeasure Set.univ = 0 := by
        refine measure_mono_null (fun θ _ ↦ ?_) (ae_iff.mp hand)
        exact fun h ↦ hnone θ h.1 h.2
      have hpos_m : 0 < angleMeasure Set.univ := by
        rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero]
        exact ENNReal.ofReal_pos.mpr Real.pi_pos
      exact hpos_m.ne' hnull
    rcases hnonempty with ⟨θ, hθ_pos, hθ_neg⟩
    have hrad_neg : ∀ u : ℝ, radon2D simClass2Template θ u = -radon2D simClass1Template θ u :=
      radon2D_neg simClass1Template θ
    have h2p : (∫ u : ℝ, posPart (radon2D simClass2Template θ) u) =
        ∫ u : ℝ, negPart (radon2D simClass1Template θ) u := by
      congr 1 with u; rw [posPart_apply, hrad_neg u, negPart_apply]
    have h2n : (∫ u : ℝ, negPart (radon2D simClass2Template θ) u) =
        ∫ u : ℝ, posPart (radon2D simClass1Template θ) u := by
      congr 1 with u; rw [negPart_apply, hrad_neg u, neg_neg, posPart_apply]
    rw [h2p] at hθ_pos
    rw [h2n] at hθ_neg
    have hdiff : (∫ u : ℝ, posPart (radon2D simClass1Template θ) u) -
        (∫ u : ℝ, negPart (radon2D simClass1Template θ) u) =
        ∫ xy : ℝ × ℝ, simClass1Template xy := by
      have hint_sl := integrable_radon2D hf1'.1 θ
      rw [← integral_sub (integrable_posPart hint_sl) (integrable_negPart hint_sl)]
      have heq : (fun u : ℝ ↦ posPart (radon2D simClass1Template θ) u -
          negPart (radon2D simClass1Template θ) u) = radon2D simClass1Template θ :=
        funext fun u ↦ posPart_sub_negPart _ u
      rw [heq, radon2D_integral_eq hf1'.1 θ]
    have hp_nn : 0 ≤ ∫ u : ℝ, posPart (radon2D simClass1Template θ) u :=
      integral_posPart_nonneg _
    have hn_nn : 0 ≤ ∫ u : ℝ, negPart (radon2D simClass1Template θ) u :=
      integral_negPart_nonneg _
    have hdiff_eq : (1 + c) * ((∫ u : ℝ, posPart (radon2D simClass1Template θ) u) -
        ∫ u : ℝ, negPart (radon2D simClass1Template θ) u) = 0 := by
      linarith
    rw [hdiff] at hdiff_eq
    rcases mul_eq_zero.mp hdiff_eq with hc1 | hi0
    · have hc_eq : c = -1 := by linarith
      rw [hc_eq] at hθ_pos
      linarith
    · exact h1_pos.ne' hi0
  have hne : U₂.starProjection (toRscdtHilbert r simClass1Template) ≠
      toRscdtHilbert r simClass1Template := fun heq ↦
    hnot (U₂.starProjection_eq_self_iff.mp heq)
  rw [(infDist_span_eq_norm_sub_starProjection U₂ (toRscdtHilbert r simClass1Template)).1]
  exact norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))

end SimulatedSignedWitness

end Papers.arxiv_2307_15339

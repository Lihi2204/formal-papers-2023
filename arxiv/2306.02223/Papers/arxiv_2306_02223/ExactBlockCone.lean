module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Long He, Ho-Yin Mak, "Prescriptive PCA:
   Dimensionality Reduction for Two-stage Stochastic Optimization", arXiv:2306.02223 (v1),
   https://arxiv.org/abs/2306.02223, DOI: https://doi.org/10.1145/3580305.3599474. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02223.Selectors
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Probability.Moments.SecondMomentMatrix

import Mathlib.Analysis.Convex.Caratheodory
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Second-Moment Ambiguity Sets, Expected Reconstruction Loss, and the Exact Block Cone

Formalizes the second-moment distributionally robust ambiguity set, the expected reconstruction
loss and pointwise joint primal-dual linear programming representation of the recourse
approximation error, and the five-block completely-positive-style matrix cone used in the exact
distributionally robust bound of He and Mak (`arXiv:2306.02223v1`). All results are proved under
standard Lean axioms.

## Main declarations

- `HasSecondMomentDist`, `hasSecondMomentDist_iff_covMatrix`, `hasSecondMomentDist_map`,
  `integral_norm_sq_eq_trace_of_hasSecondMomentDist`.
- `approxError`, `approxError_proj_one`, `approxError_swap`, `approxError_one_proj`,
  `continuous_approxError`, `exists_abs_approxError_le`,
  `integrable_approxError_of_hasSecondMomentDist`.
- `expectedReconstructionLoss`, `expectedReconstructionLoss_eq_abs_integral_approxError`,
  `isGreatest_approxError_proj_one`, `approxError_proj_one_eq_sSup`.
- `exactDirectionalBound`, `exactMaeBound`, `bddAbove_exactDirectionalBound`,
  `bddAbove_exactMaeBound`, `exactMaeBound_eq_max`,
  `exactMaeBound_eq_sSup_expectedReconstructionLoss`.
- `ExactBlockIdx`, `packBlockVec`, `exactGeneratorSet`, `isCompact_exactGeneratorSet`,
  `isClosed_conicHull_exactGeneratorSet`, `exactBlockCone`, `exactBlockCone_le_psdCone`,
  `mem_exactBlockCone_iff_exists_fin`, `integral_outerSelf_mem_exactBlockCone`.

## Source correspondence

Formalizes components of Sections 2.2 and 2.4 and Appendix A.2 of
`main.tex` (`arXiv:2306.02223v1`):
- Section 2.2 (`main.tex:199`): `expectedReconstructionLoss`,
  `expectedReconstructionLoss_eq_abs_integral_approxError`.
- Section 2.4 (`main.tex:386-400`, `\eqref{eq:Z_C}`): `HasSecondMomentDist`,
  `hasSecondMomentDist_iff_covMatrix`, `approxError`, `isGreatest_approxError_proj_one`,
  `approxError_proj_one_eq_sSup`, `exactDirectionalBound`, `exactMaeBound`,
  `exactMaeBound_eq_max`, `ExactBlockIdx`, `exactBlockCone`.
- Appendix A.2 (`\label{lm:relax}`): `mem_exactBlockCone_iff_exists_fin`,
  `integral_outerSelf_mem_exactBlockCone`.

## Formalization notes

- Section 2.4 (`\eqref{eq:Z_C}`, `\label{thm:exact}`) writes the covariance matrix in the `(2, 2)`
  moment block rather than the raw second-moment matrix `E[z zᵀ] = Cov(z) + μ μᵀ`;
  `HasSecondMomentDist` parameterizes the raw second-moment matrix `S₂` directly, and
  `hasSecondMomentDist_iff_covMatrix` provides the exact bridge `S₂ = Cov(z) + μ μᵀ`.
-/

public section

open scoped Matrix NNReal
open MeasureTheory

namespace Papers.arxiv_2306_02223

/-! ### 1. Second-moment ambiguity set, reconstruction loss, and directional MAE bounds -/

section AmbiguityAndBounds

/-- Probability distribution `ℙ` on `EuclideanSpace ℝ n` with finite second moments, mean `μ`,
and raw second-moment matrix `S₂ = E[z zᵀ]`. -/
def HasSecondMomentDist {n : Type*} [Fintype n]
    (ℙ : Measure (EuclideanSpace ℝ n)) (μ : n → ℝ) (S₂ : Matrix n n ℝ) : Prop :=
  IsProbabilityMeasure ℙ ∧ MemLp id 2 ℙ ∧
    (∫ z : EuclideanSpace ℝ n, z ∂ℙ).ofLp = μ ∧ ProbabilityTheory.secondMomentMatrix ℙ id = S₂

lemma hasSecondMomentDist_def {n : Type*} [Fintype n]
    (ℙ : Measure (EuclideanSpace ℝ n)) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    HasSecondMomentDist ℙ μ S₂ = (IsProbabilityMeasure ℙ ∧ MemLp id 2 ℙ ∧
      (∫ z : EuclideanSpace ℝ n, z ∂ℙ).ofLp = μ ∧
      ProbabilityTheory.secondMomentMatrix ℙ id = S₂) := by rfl

@[simp, grind =] lemma hasSecondMomentDist_iff {n : Type*} [Fintype n]
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ} :
    HasSecondMomentDist ℙ μ S₂ ↔ IsProbabilityMeasure ℙ ∧ MemLp id 2 ℙ ∧
      (∫ z : EuclideanSpace ℝ n, z ∂ℙ).ofLp = μ ∧
      ProbabilityTheory.secondMomentMatrix ℙ id = S₂ := by rfl

/-- Characterization of `HasSecondMomentDist ℙ μ S₂` via the covariance matrix
`S₂ = TauCeti.covMatrix ℙ + Matrix.vecMulVec μ μ`. -/
theorem hasSecondMomentDist_iff_covMatrix {n : Type*} [Fintype n]
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ} :
    HasSecondMomentDist ℙ μ S₂ ↔ IsProbabilityMeasure ℙ ∧ MemLp id 2 ℙ ∧
      (∫ z : EuclideanSpace ℝ n, z ∂ℙ).ofLp = μ ∧
      S₂ = TauCeti.covMatrix ℙ + Matrix.vecMulVec μ μ := by
  rw [hasSecondMomentDist_iff]
  refine and_congr_right fun hprob ↦ and_congr_right fun hmem ↦ and_congr_right fun hmean ↦ ?_
  have : IsProbabilityMeasure ℙ := hprob
  have hcov := ProbabilityTheory.secondMomentMatrix_eq_covMatrix_add_outer (μ := ℙ) hmem
  rw [Measure.map_id] at hcov
  change ProbabilityTheory.secondMomentMatrix ℙ id =
    TauCeti.covMatrix ℙ + Matrix.vecMulVec (∫ z, z ∂ℙ).ofLp (∫ z, z ∂ℙ).ofLp at hcov
  rw [hcov, hmean, eq_comm]

/-- Any `L²` random vector `Z : Ω → EuclideanSpace ℝ n` with mean `μ` and second moment `S₂`
pushes forward to a measure satisfying `HasSecondMomentDist (ℙ'.map Z) μ S₂`. -/
theorem hasSecondMomentDist_map {n Ω : Type*} [Fintype n] [MeasurableSpace Ω]
    {ℙ' : Measure Ω} [IsProbabilityMeasure ℙ'] {Z : Ω → EuclideanSpace ℝ n}
    (hZ : MemLp Z 2 ℙ') {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    (hmean : (∫ ω, Z ω ∂ℙ').ofLp = μ)
    (hmom : ProbabilityTheory.secondMomentMatrix ℙ' Z = S₂) :
    HasSecondMomentDist (ℙ'.map Z) μ S₂ := by
  have hZaem : AEMeasurable Z ℙ' := hZ.aestronglyMeasurable.aemeasurable
  refine ⟨inferInstance, (memLp_map_measure_iff aestronglyMeasurable_id hZaem).mpr hZ, ?_, ?_⟩
  · change (∫ z : EuclideanSpace ℝ n, id z ∂(ℙ'.map Z)).ofLp = μ
    rw [integral_map hZaem aestronglyMeasurable_id]; exact hmean
  · ext i j; simp only [ProbabilityTheory.secondMomentMatrix_apply, id_eq]
    have hc : Continuous (fun z : EuclideanSpace ℝ n ↦ z i * z j) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul (EuclideanSpace.proj (𝕜 := ℝ) j).continuous
    rw [integral_map hZaem hc.aestronglyMeasurable, ← hmom]; rfl

/-- Expected squared norm under a distribution with second-moment matrix `S₂` equals `S₂.trace`. -/
theorem integral_norm_sq_eq_trace_of_hasSecondMomentDist {n : Type*} [Fintype n]
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    (hℙ : HasSecondMomentDist ℙ μ S₂) :
    ∫ z : EuclideanSpace ℝ n, ‖z‖ ^ 2 ∂ℙ = S₂.trace := by
  have hsum : ∀ z : EuclideanSpace ℝ n, ‖z‖ ^ 2 = ∑ i : n, z i * z i := fun z ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  have hint : ∀ i ∈ (Finset.univ : Finset n),
      Integrable (fun z : EuclideanSpace ℝ n ↦ z i * z i) ℙ := fun i _ ↦ by
    have hcoord : MemLp (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) 2 ℙ := by
      simpa only [Function.comp_def, EuclideanSpace.coe_proj, id_eq] using
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hℙ.2.1
    exact hcoord.integrable_mul hcoord
  simp_rw [hsum]; rw [integral_finsetSum _ hint, ← hℙ.2.2.2]
  simp [Matrix.trace, Matrix.diag_apply, ProbabilityTheory.secondMomentMatrix_apply]

/-- Generalized recourse approximation error `h(Qw z) - h(Qy z)`. -/
noncomputable def approxError {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (z : EuclideanSpace ℝ n) : ℝ :=
  recourseValue A b (WithLp.toLp 2 (Qw *ᵥ z.ofLp)) -
    recourseValue A b (WithLp.toLp 2 (Qy *ᵥ z.ofLp))

lemma approxError_def {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    approxError A b Qw Qy z = recourseValue A b (WithLp.toLp 2 (Qw *ᵥ z.ofLp)) -
      recourseValue A b (WithLp.toLp 2 (Qy *ᵥ z.ofLp)) := by rfl

@[simp, grind =] lemma approxError_apply {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    approxError A b Qw Qy z = recourseValue A b (WithLp.toLp 2 (Qw *ᵥ z.ofLp)) -
      recourseValue A b (WithLp.toLp 2 (Qy *ᵥ z.ofLp)) := by rfl

/-- For `Qw = V * Vᵀ` and `Qy = 1`, `approxError` equals `h(V Vᵀ z) - h(z)`. -/
theorem approxError_proj_one {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ)
    (z : EuclideanSpace ℝ n) :
    approxError A b (V * Vᵀ) 1 z = recourseValue A b (projVec V z) - recourseValue A b z := by
  rw [approxError_apply, Matrix.one_mulVec, WithLp.toLp_ofLp]
  have hproj : WithLp.toLp 2 ((V * Vᵀ) *ᵥ z.ofLp) = projVec V z := by
    ext i; exact (congrFun (ofLp_projVec V z) i).symm
  rw [hproj]

/-- Swapping `Qw` and `Qy` negates `approxError`. -/
theorem approxError_swap {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (z : EuclideanSpace ℝ n) :
    approxError A b Qy Qw z = -approxError A b Qw Qy z := by
  rw [approxError_apply, approxError_apply]; ring

/-- For `Qw = 1` and `Qy = V * Vᵀ`, `approxError` equals `h(z) - h(V Vᵀ z)`. -/
theorem approxError_one_proj {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    approxError A b 1 (V * Vᵀ) z = recourseValue A b z - recourseValue A b (projVec V z) := by
  rw [approxError_swap, approxError_proj_one]; ring

private lemma mulVec_toLp_clm {n : Type*} [Fintype n] (Q : Matrix n n ℝ) :
    ∃ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n,
      (fun z : EuclideanSpace ℝ n ↦ WithLp.toLp 2 (Q *ᵥ z.ofLp)) = L := by
  classical
  let L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n := Q.toEuclideanLin.toContinuousLinearMap
  exact ⟨L, by ext z i; simp [L, Matrix.toLpLin_apply]⟩

/-- Under complete recourse and dual feasibility, `approxError` is continuous. -/
theorem continuous_approxError {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) :
    Continuous (approxError A b Qw Qy) := by
  obtain ⟨Lw, hw⟩ := mulVec_toLp_clm Qw; obtain ⟨Ly, hy⟩ := mulVec_toLp_clm Qy
  have hfun : approxError A b Qw Qy =
      fun z ↦ recourseValue A b (Lw z) - recourseValue A b (Ly z) :=
    funext fun z ↦ by rw [approxError_apply, congrFun hw z, congrFun hy z]
  rw [hfun]
  exact ((continuous_recourseValue hcr hd).comp Lw.continuous).sub
    ((continuous_recourseValue hcr hd).comp Ly.continuous)

/-- Under complete recourse and dual feasibility, `approxError` grows at most linearly in `‖z‖`. -/
theorem exists_abs_approxError_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : EuclideanSpace ℝ n, |approxError A b Qw Qy z| ≤ C * ‖z‖ := by
  obtain ⟨K, hLip⟩ := exists_lipschitzWith_recourseValue hcr hd
  obtain ⟨Lw, hw⟩ := mulVec_toLp_clm Qw; obtain ⟨Ly, hy⟩ := mulVec_toLp_clm Qy
  refine ⟨(K : ℝ) * (‖Lw‖ + ‖Ly‖), by positivity, fun z ↦ ?_⟩
  have hbd : ∀ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n,
      |recourseValue A b (L z)| ≤ (K : ℝ) * (‖L‖ * ‖z‖) := fun L ↦ by
    have hdist := hLip.dist_le_mul (L z) 0
    rw [recourseValue_zero hd, Real.dist_eq, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (L.le_opNorm z) K.2)
  rw [approxError_apply, congrFun hw z, congrFun hy z]
  exact (abs_sub _ _).trans ((add_le_add (hbd Lw) (hbd Ly)).trans_eq (by ring))

/-- Under complete recourse and dual feasibility, `approxError` is integrable against any
`HasSecondMomentDist` probability measure. -/
theorem integrable_approxError_of_hasSecondMomentDist {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ)
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    (hℙ : HasSecondMomentDist ℙ μ S₂) : Integrable (approxError A b Qw Qy) ℙ := by
  have : IsProbabilityMeasure ℙ := hℙ.1
  obtain ⟨Lw, hw⟩ := mulVec_toLp_clm Qw; obtain ⟨Ly, hy⟩ := mulVec_toLp_clm Qy
  have hint : ∀ L : EuclideanSpace ℝ n →L[ℝ] EuclideanSpace ℝ n,
      Integrable (fun z ↦ recourseValue A b (L z)) ℙ := fun L ↦
    integrable_recourseValue hcr hd ((L.comp_memLp' hℙ.2.1).integrable one_le_two)
  have hfun : approxError A b Qw Qy =
      fun z ↦ recourseValue A b (Lw z) - recourseValue A b (Ly z) :=
    funext fun z ↦ by rw [approxError_apply, congrFun hw z, congrFun hy z]
  rw [hfun]; exact (hint Lw).sub (hint Ly)

/-- Expected reconstruction loss `|E[h(z)] - E[h(V Vᵀ z)]|` of a subspace projection `V` under a
distribution `ℙ`. -/
noncomputable def expectedReconstructionLoss {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ)
    (ℙ : Measure (EuclideanSpace ℝ n)) : ℝ :=
  |(∫ z, recourseValue A b z ∂ℙ) - ∫ z, recourseValue A b (projVec V z) ∂ℙ|

lemma expectedReconstructionLoss_def {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) (ℙ : Measure (EuclideanSpace ℝ n)) :
    expectedReconstructionLoss A b V ℙ =
      |(∫ z, recourseValue A b z ∂ℙ) - ∫ z, recourseValue A b (projVec V z) ∂ℙ| := by rfl

@[simp, grind =] lemma expectedReconstructionLoss_apply {m n k : Type*} [Fintype n]
    [DecidableEq n] [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ)
    (ℙ : Measure (EuclideanSpace ℝ n)) :
    expectedReconstructionLoss A b V ℙ =
      |(∫ z, recourseValue A b z ∂ℙ) - ∫ z, recourseValue A b (projVec V z) ∂ℙ| := by rfl

/-- Under complete recourse, dual feasibility, and finite second moments, the expected
reconstruction loss equals `|∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ|`. -/
theorem expectedReconstructionLoss_eq_abs_integral_approxError {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty) (V : Matrix n k ℝ)
    {ℙ : Measure (EuclideanSpace ℝ n)} {μ : n → ℝ} {S₂ : Matrix n n ℝ}
    (hℙ : HasSecondMomentDist ℙ μ S₂) :
    expectedReconstructionLoss A b V ℙ = |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| := by
  have : IsProbabilityMeasure ℙ := hℙ.1
  have hint_id : Integrable (fun z : EuclideanSpace ℝ n ↦ recourseValue A b z) ℙ :=
    integrable_recourseValue hcr hd (hℙ.2.1.integrable one_le_two)
  obtain ⟨Lp, hLp⟩ := mulVec_toLp_clm (V * Vᵀ)
  have hproj_eq : ∀ z : EuclideanSpace ℝ n, projVec V z = Lp z := fun z ↦ by
    ext i; rw [← congrFun hLp z]; simp
  have hint_proj : Integrable (fun z : EuclideanSpace ℝ n ↦ recourseValue A b (projVec V z)) ℙ := by
    have hf : (fun z : EuclideanSpace ℝ n ↦ recourseValue A b (projVec V z)) =
        fun z ↦ recourseValue A b (Lp z) := funext fun z ↦ by rw [hproj_eq z]
    rw [hf]; exact integrable_recourseValue hcr hd ((Lp.comp_memLp' hℙ.2.1).integrable one_le_two)
  rw [expectedReconstructionLoss_apply, ← integral_sub hint_id hint_proj]
  have hneg : (fun z ↦ recourseValue A b z - recourseValue A b (projVec V z)) =
      fun z ↦ -approxError A b (V * Vᵀ) 1 z := by
    ext z; rw [approxError_proj_one]; ring
  rw [hneg, integral_neg, abs_neg]

/-- Joint primal-dual linear programming attainment for the pointwise approximation error
`approxError A b (V * Vᵀ) 1 z = h(V Vᵀ z) - h(z)`: the error is the greatest value of
`((V * Vᵀ) *ᵥ w) ⬝ᵥ z - b ⬝ᵥ y` over `(w, y, s)` satisfying `A *ᵥ y - s = z`, `Aᵀ *ᵥ w = b`,
`w ≥ 0`, and `s ≥ 0`. -/
theorem isGreatest_approxError_proj_one {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    IsGreatest {v : ℝ | ∃ (w : n → ℝ) (y : m → ℝ) (s : n → ℝ),
      A *ᵥ y - s = z.ofLp ∧ Aᵀ *ᵥ w = b ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ s i) ∧
      ((V * Vᵀ) *ᵥ w) ⬝ᵥ z.ofLp - b ⬝ᵥ y = v}
      (approxError A b (V * Vᵀ) 1 z) := by
  have hsymm : ∀ w : n → ℝ, ((V * Vᵀ) *ᵥ w) ⬝ᵥ z.ofLp = recourseDualObj (projVec V z) w :=
    fun w ↦ by
      rw [recourseDualObj_apply, ofLp_projVec, Matrix.dotProduct_mulVec,
        ← Matrix.mulVec_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine ⟨?_, ?_⟩
  · obtain ⟨_, w, -, hw, -, hw_opt⟩ :=
      exists_primal_dual_optimal_recourse hcr hd (projVec V z)
    obtain ⟨y, _, hy, -, hy_opt, -⟩ := exists_primal_dual_optimal_recourse hcr hd z
    rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff] at hw
    rw [mem_recoursePrimalFeasible_iff,
      LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff] at hy
    refine ⟨w, y, A *ᵥ y - z.ofLp, sub_sub_cancel _ _, hw.1, hw.2,
      fun i ↦ sub_nonneg.mpr (hy i), ?_⟩
    rw [hsymm w, hw_opt, ← recoursePrimalObj_apply, hy_opt, approxError_proj_one]
  · rintro _ ⟨w, y, s, hys, hw_eq, hw0, hs0, rfl⟩
    have hw : w ∈ dualPolyhedron A b := by
      rw [mem_dualPolyhedron_iff, LinearProgramming.isUnrestrictedIneqDualFeasible_iff]
      exact ⟨hw_eq, hw0⟩
    have hy : y ∈ recoursePrimalFeasible A z := by
      rw [mem_recoursePrimalFeasible_iff,
        LinearProgramming.isUnrestrictedIneqPrimalFeasible_iff]
      intro i
      have hi := congrFun hys i
      simp only [Pi.sub_apply] at hi
      linarith [hs0 i]
    have hd_le := recourseDualObj_le_recourseValue (z := projVec V z) hcr hw
    have hp_ge := recourseValue_le_recoursePrimalObj hd hy
    rw [hsymm w, approxError_proj_one]
    rw [recoursePrimalObj_apply] at hp_ge
    linarith

/-- Joint primal-dual linear programming supremum representation of the pointwise approximation
error `approxError A b (V * Vᵀ) 1 z`. -/
theorem approxError_proj_one_eq_sSup {m n k : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (V : Matrix n k ℝ) (z : EuclideanSpace ℝ n) :
    approxError A b (V * Vᵀ) 1 z = sSup {v : ℝ | ∃ (w : n → ℝ) (y : m → ℝ) (s : n → ℝ),
      A *ᵥ y - s = z.ofLp ∧ Aᵀ *ᵥ w = b ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ s i) ∧
      ((V * Vᵀ) *ᵥ w) ⬝ᵥ z.ofLp - b ⬝ᵥ y = v} :=
  (isGreatest_approxError_proj_one hcr hd V z).csSup_eq.symm

/-- Directional distributionally robust upper bound on `E[approxError A b Qw Qy z]` over
distributions with mean `μ` and raw second-moment matrix `S₂`. -/
noncomputable def exactDirectionalBound {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) : ℝ :=
  sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
    HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v}

lemma exactDirectionalBound_def {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactDirectionalBound A b Qw Qy μ S₂ = sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v} := by rfl

@[simp, grind =] lemma exactDirectionalBound_apply {m n : Type*} [Fintype n]
    (A : Matrix n m ℝ) (b : m → ℝ) (Qw Qy : Matrix n n ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactDirectionalBound A b Qw Qy μ S₂ = sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v} := by rfl

/-- Exact distributionally robust bound on the mean absolute approximation error
`|E[h(V Vᵀ z) - h(z)]|` over distributions with mean `μ` and raw second-moment matrix `S₂`. -/
noncomputable def exactMaeBound {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ)
    (μ : n → ℝ) (S₂ : Matrix n n ℝ) : ℝ :=
  sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
    HasSecondMomentDist ℙ μ S₂ ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v}

lemma exactMaeBound_def {m n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactMaeBound A b V μ S₂ = sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v} := by rfl

@[simp, grind =] lemma exactMaeBound_apply {m n k : Type*} [Fintype n] [DecidableEq n]
    [Fintype k] (A : Matrix n m ℝ) (b : m → ℝ) (V : Matrix n k ℝ)
    (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactMaeBound A b V μ S₂ = sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v} := by rfl

/-- Under complete recourse and dual feasibility, `exactMaeBound` coincides with the worst-case
`expectedReconstructionLoss` over `HasSecondMomentDist · μ S₂`. -/
theorem exactMaeBound_eq_sSup_expectedReconstructionLoss {m n k : Type*}
    [Fintype m] [Fintype n] [DecidableEq n] [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ}
    (hcr : IsCompleteRecourse A) (hd : (dualPolyhedron A b).Nonempty)
    (V : Matrix n k ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    exactMaeBound A b V μ S₂ = sSup {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ expectedReconstructionLoss A b V ℙ = v} := by
  rw [exactMaeBound_def]
  congr 1; ext v
  exact exists_congr fun ℙ ↦ and_congr_right fun hℙ ↦ by
    rw [expectedReconstructionLoss_eq_abs_integral_approxError hcr hd V hℙ]

private lemma abs_integral_approxError_le_uniform {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ) (S₂ : Matrix n n ℝ) :
    ∃ B : ℝ, ∀ (ℙ : Measure (EuclideanSpace ℝ n)) (μ : n → ℝ),
      HasSecondMomentDist ℙ μ S₂ → |∫ z, approxError A b Qw Qy z ∂ℙ| ≤ B := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_approxError_le hcr hd Qw Qy
  refine ⟨C * ((1 + S₂.trace) / 2), fun ℙ μ hℙ ↦ ?_⟩
  have : IsProbabilityMeasure ℙ := hℙ.1
  have hi : Integrable (fun z : EuclideanSpace ℝ n ↦ ‖z‖) ℙ :=
    (hℙ.2.1.integrable one_le_two).norm
  have hsq : Integrable (fun z : EuclideanSpace ℝ n ↦ ‖z‖ ^ 2) ℙ := hℙ.2.1.norm.integrable_sq
  have hnorm_le : ∫ z : EuclideanSpace ℝ n, ‖z‖ ∂ℙ ≤ (1 + S₂.trace) / 2 := by
    calc ∫ z : EuclideanSpace ℝ n, ‖z‖ ∂ℙ
      _ ≤ ∫ z : EuclideanSpace ℝ n, (1 + ‖z‖ ^ 2) / 2 ∂ℙ := integral_mono hi
            (((integrable_const (1 : ℝ)).add hsq).div_const 2)
            fun z ↦ by nlinarith [sq_nonneg (‖z‖ - 1)]
      _ = (1 + S₂.trace) / 2 := by
            rw [integral_div, integral_add (integrable_const (1 : ℝ)) hsq, integral_const,
              probReal_univ, smul_eq_mul, mul_one,
              integral_norm_sq_eq_trace_of_hasSecondMomentDist hℙ]
  calc |∫ z, approxError A b Qw Qy z ∂ℙ|
    _ ≤ ∫ z, |approxError A b Qw Qy z| ∂ℙ := abs_integral_le_integral_abs
    _ ≤ ∫ z, C * ‖z‖ ∂ℙ := integral_mono
          (integrable_approxError_of_hasSecondMomentDist hcr hd Qw Qy hℙ).abs (hi.const_mul C) hC
    _ ≤ C * ((1 + S₂.trace) / 2) := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hnorm_le hC0

/-- The objective set in `exactDirectionalBound` is bounded above under complete recourse and
dual feasibility. -/
theorem bddAbove_exactDirectionalBound {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (Qw Qy : Matrix n n ℝ)
    (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    BddAbove {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ (∫ z, approxError A b Qw Qy z ∂ℙ) = v} := by
  obtain ⟨B, hB⟩ := abs_integral_approxError_le_uniform hcr hd Qw Qy S₂
  exact ⟨B, fun _ ⟨ℙ, hℙ, hv⟩ ↦ hv ▸ (abs_le.mp (hB ℙ μ hℙ)).2⟩

/-- The objective set in `exactMaeBound` is bounded above under complete recourse and dual
feasibility. -/
theorem bddAbove_exactMaeBound {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (V : Matrix n k ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ) :
    BddAbove {v : ℝ | ∃ ℙ : Measure (EuclideanSpace ℝ n),
      HasSecondMomentDist ℙ μ S₂ ∧ |∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ| = v} := by
  obtain ⟨B, hB⟩ := abs_integral_approxError_le_uniform hcr hd (V * Vᵀ) 1 S₂
  exact ⟨B, fun _ ⟨ℙ, hℙ, hv⟩ ↦ hv ▸ hB ℙ μ hℙ⟩

/-- Decomposition of `exactMaeBound` into the maximum of the positive and negative directional
bounds when the second-moment ambiguity set is nonempty. -/
theorem exactMaeBound_eq_max {m n k : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    [Fintype k] {A : Matrix n m ℝ} {b : m → ℝ} (hcr : IsCompleteRecourse A)
    (hd : (dualPolyhedron A b).Nonempty) (V : Matrix n k ℝ) (μ : n → ℝ) (S₂ : Matrix n n ℝ)
    (hdist : ∃ ℙ₀ : Measure (EuclideanSpace ℝ n), HasSecondMomentDist ℙ₀ μ S₂) :
    exactMaeBound A b V μ S₂ = max (exactDirectionalBound A b (V * Vᵀ) 1 μ S₂)
      (exactDirectionalBound A b 1 (V * Vᵀ) μ S₂) := by
  obtain ⟨ℙ₀, hℙ₀⟩ := hdist
  have hneg : ∀ ℙ : Measure (EuclideanSpace ℝ n),
      (∫ z, approxError A b 1 (V * Vᵀ) z ∂ℙ) = -(∫ z, approxError A b (V * Vᵀ) 1 z ∂ℙ) :=
    fun ℙ ↦ by simp_rw [approxError_swap (A := A) (b := b) (V * Vᵀ) 1]; exact integral_neg _
  rw [exactMaeBound_def, exactDirectionalBound_def, exactDirectionalBound_def]
  refine le_antisymm (csSup_le ⟨_, ℙ₀, hℙ₀, rfl⟩ ?_) (max_le ?_ ?_)
  · rintro _ ⟨ℙ, hℙ, rfl⟩
    rw [abs_eq_max_neg, ← hneg ℙ]
    exact max_le_max
      (le_csSup (bddAbove_exactDirectionalBound hcr hd (V * Vᵀ) 1 μ S₂) ⟨ℙ, hℙ, rfl⟩)
      (le_csSup (bddAbove_exactDirectionalBound hcr hd 1 (V * Vᵀ) μ S₂) ⟨ℙ, hℙ, rfl⟩)
  · refine csSup_le ⟨_, ℙ₀, hℙ₀, rfl⟩ fun _ ⟨ℙ, hℙ, hv⟩ ↦ hv ▸ (le_abs_self _).trans
      (le_csSup (bddAbove_exactMaeBound hcr hd V μ S₂) ⟨ℙ, hℙ, rfl⟩)
  · refine csSup_le ⟨_, ℙ₀, hℙ₀, rfl⟩ fun _ ⟨ℙ, hℙ, hv⟩ ↦ ?_
    rw [← hv, hneg ℙ]
    exact (neg_le_abs _).trans (le_csSup (bddAbove_exactMaeBound hcr hd V μ S₂) ⟨ℙ, hℙ, rfl⟩)

end AmbiguityAndBounds

/-! ### 2. Exact block cone and second-moment decomposition -/

section ExactBlockCone

open Matrix (SymmFrobenius)

/-- Five-block index type `Unit ⊕ n ⊕ n ⊕ m ⊕ n` indexing `(1, z, w, y, s)`. -/
abbrev ExactBlockIdx (m n : Type*) := Unit ⊕ n ⊕ n ⊕ m ⊕ n

/-- Extracts the scalar `α` coordinate from a block vector on `ExactBlockIdx m n`. -/
def vecAlpha {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) : ℝ := u.ofLp (.inl ())

/-- Extracts the `z`-block `β` from a block vector on `ExactBlockIdx m n`. -/
def vecBeta {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) : n → ℝ :=
  fun i ↦ u.ofLp (.inr (.inl i))

/-- Extracts the `w`-block `γ^w` from a block vector on `ExactBlockIdx m n`. -/
def vecGammaW {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) : n → ℝ :=
  fun i ↦ u.ofLp (.inr (.inr (.inl i)))

/-- Extracts the `y`-block `γ^y` from a block vector on `ExactBlockIdx m n`. -/
def vecGammaY {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) : m → ℝ :=
  fun j ↦ u.ofLp (.inr (.inr (.inr (.inl j))))

/-- Extracts the `s`-block `γ^s` from a block vector on `ExactBlockIdx m n`. -/
def vecGammaS {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) : n → ℝ :=
  fun i ↦ u.ofLp (.inr (.inr (.inr (.inr i))))

/-- Packs five blocks `(α, β, γw, γy, γs)` into `EuclideanSpace ℝ (ExactBlockIdx m n)`. -/
def packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ) (γs : n → ℝ) :
    EuclideanSpace ℝ (ExactBlockIdx m n) :=
  WithLp.toLp 2 <| Sum.elim (fun _ ↦ α) (Sum.elim β (Sum.elim γw (Sum.elim γy γs)))

lemma packBlockVec_def {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ) (γs : n → ℝ) :
    packBlockVec α β γw γy γs =
      WithLp.toLp 2 (Sum.elim (fun _ ↦ α) (Sum.elim β (Sum.elim γw (Sum.elim γy γs)))) := by rfl

@[simp, grind =] lemma ofLp_packBlockVec_inl {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : (packBlockVec α β γw γy γs).ofLp (.inl ()) = α := by rfl
@[simp, grind =] lemma ofLp_packBlockVec_beta {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) (i : n) : (packBlockVec α β γw γy γs).ofLp (.inr (.inl i)) = β i := by rfl
@[simp, grind =] lemma ofLp_packBlockVec_gammaW {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) (i : n) :
    (packBlockVec α β γw γy γs).ofLp (.inr (.inr (.inl i))) = γw i := by rfl
@[simp, grind =] lemma ofLp_packBlockVec_gammaY {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) (j : m) :
    (packBlockVec α β γw γy γs).ofLp (.inr (.inr (.inr (.inl j)))) = γy j := by rfl
@[simp, grind =] lemma ofLp_packBlockVec_gammaS {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) (i : n) :
    (packBlockVec α β γw γy γs).ofLp (.inr (.inr (.inr (.inr i)))) = γs i := by rfl

@[simp, grind =] lemma vecAlpha_packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : vecAlpha (packBlockVec α β γw γy γs) = α := by rfl
@[simp, grind =] lemma vecBeta_packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : vecBeta (packBlockVec α β γw γy γs) = β := by rfl
@[simp, grind =] lemma vecGammaW_packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : vecGammaW (packBlockVec α β γw γy γs) = γw := by rfl
@[simp, grind =] lemma vecGammaY_packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : vecGammaY (packBlockVec α β γw γy γs) = γy := by rfl
@[simp, grind =] lemma vecGammaS_packBlockVec {m n : Type*} (α : ℝ) (β γw : n → ℝ) (γy : m → ℝ)
    (γs : n → ℝ) : vecGammaS (packBlockVec α β γw γy γs) = γs := by rfl

/-- Top-left scalar entry `(0, 0)` of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockScalar {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : ℝ :=
  M.toMatrix (.inl ()) (.inl ())

/-- Mean block `μ` (block `(1, 0)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockMu {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : n → ℝ :=
  fun i ↦ M.toMatrix (.inr (.inl i)) (.inl ())

/-- Second-moment block `S₂` (block `(1, 1)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockSigma {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inl i)) (.inr (.inl j))

/-- Vector block `p_w` (block `(2, 0)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockPw {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : n → ℝ :=
  fun i ↦ M.toMatrix (.inr (.inr (.inl i))) (.inl ())

/-- Vector block `p_y` (block `(3, 0)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockPy {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : m → ℝ :=
  fun j ↦ M.toMatrix (.inr (.inr (.inr (.inl j)))) (.inl ())

/-- Cross block `Y_w` (block `(2, 1)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockYw {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inl i))) (.inr (.inl j))

/-- Cross block `Y_y` (block `(3, 1)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockYy {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix m n ℝ :=
  Matrix.of fun j i ↦ M.toMatrix (.inr (.inr (.inr (.inl j)))) (.inr (.inl i))

/-- Cross block `Y_s` (block `(4, 1)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockYs {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inl j))

/-- Quadratic block `X_w` (block `(2, 2)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockXw {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inl i))) (.inr (.inr (.inl j)))

/-- Quadratic block `X_y` (block `(3, 3)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockXy {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inr (.inl i)))) (.inr (.inr (.inr (.inl j))))

/-- Quadratic block `X_s` (block `(4, 4)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockXs {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inr j))))

/-- Cross block `Z_sy` (block `(4, 3)`) of `M : SymmFrobenius (ExactBlockIdx m n)`. -/
def blockZsy {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) : Matrix n m ℝ :=
  Matrix.of fun i j ↦ M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inl j))))

lemma blockScalar_def {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) :
    blockScalar M = M.toMatrix (.inl ()) (.inl ()) := by rfl
lemma blockMu_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i : n) :
    blockMu M i = M.toMatrix (.inr (.inl i)) (.inl ()) := by rfl
lemma blockSigma_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : n) :
    blockSigma M i j = M.toMatrix (.inr (.inl i)) (.inr (.inl j)) := by rfl
lemma blockPw_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i : n) :
    blockPw M i = M.toMatrix (.inr (.inr (.inl i))) (.inl ()) := by rfl
lemma blockPy_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (j : m) :
    blockPy M j = M.toMatrix (.inr (.inr (.inr (.inl j)))) (.inl ()) := by rfl
lemma blockYw_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : n) :
    blockYw M i j = M.toMatrix (.inr (.inr (.inl i))) (.inr (.inl j)) := by rfl
lemma blockYy_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (j : m) (i : n) :
    blockYy M j i = M.toMatrix (.inr (.inr (.inr (.inl j)))) (.inr (.inl i)) := by rfl
lemma blockYs_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : n) :
    blockYs M i j = M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inl j)) := by rfl
lemma blockXw_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : n) :
    blockXw M i j = M.toMatrix (.inr (.inr (.inl i))) (.inr (.inr (.inl j))) := by rfl
lemma blockXy_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : m) :
    blockXy M i j =
      M.toMatrix (.inr (.inr (.inr (.inl i)))) (.inr (.inr (.inr (.inl j)))) := by rfl
lemma blockXs_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i j : n) :
    blockXs M i j =
      M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inr j)))) := by rfl
lemma blockZsy_apply {m n : Type*} (M : SymmFrobenius (ExactBlockIdx m n)) (i : n) (j : m) :
    blockZsy M i j =
      M.toMatrix (.inr (.inr (.inr (.inr i)))) (.inr (.inr (.inr (.inl j)))) := by rfl

@[simp] lemma blockScalar_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockScalar (SymmFrobenius.outerSelf u) = vecAlpha u ^ 2 := by
  simp [blockScalar, vecAlpha, sq]
@[simp] lemma blockMu_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockMu (SymmFrobenius.outerSelf u) = vecAlpha u • vecBeta u := by
  ext i; simp [blockMu, vecAlpha, vecBeta, mul_comm]
@[simp] lemma blockSigma_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockSigma (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecBeta u) (vecBeta u) := by
  ext i j; simp [blockSigma, vecBeta, Matrix.vecMulVec_apply]
@[simp] lemma blockPw_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockPw (SymmFrobenius.outerSelf u) = vecAlpha u • vecGammaW u := by
  ext i; simp [blockPw, vecAlpha, vecGammaW, mul_comm]
@[simp] lemma blockPy_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockPy (SymmFrobenius.outerSelf u) = vecAlpha u • vecGammaY u := by
  ext j; simp [blockPy, vecAlpha, vecGammaY, mul_comm]
@[simp] lemma blockYw_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockYw (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaW u) (vecBeta u) := by
  ext i j; simp [blockYw, vecGammaW, vecBeta, Matrix.vecMulVec_apply]
@[simp] lemma blockYy_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockYy (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaY u) (vecBeta u) := by
  ext j i; simp [blockYy, vecGammaY, vecBeta, Matrix.vecMulVec_apply]
@[simp] lemma blockYs_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockYs (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaS u) (vecBeta u) := by
  ext i j; simp [blockYs, vecGammaS, vecBeta, Matrix.vecMulVec_apply]
@[simp] lemma blockXw_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockXw (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaW u) (vecGammaW u) := by
  ext i j; simp [blockXw, vecGammaW, Matrix.vecMulVec_apply]
@[simp] lemma blockXy_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockXy (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaY u) (vecGammaY u) := by
  ext i j; simp [blockXy, vecGammaY, Matrix.vecMulVec_apply]
@[simp] lemma blockXs_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockXs (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaS u) (vecGammaS u) := by
  ext i j; simp [blockXs, vecGammaS, Matrix.vecMulVec_apply]
@[simp] lemma blockZsy_outerSelf {m n : Type*} (u : EuclideanSpace ℝ (ExactBlockIdx m n)) :
    blockZsy (SymmFrobenius.outerSelf u) = Matrix.vecMulVec (vecGammaS u) (vecGammaY u) := by
  ext i j; simp [blockZsy, vecGammaS, vecGammaY, Matrix.vecMulVec_apply]

@[simp] lemma blockScalar_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockScalar (∑ l ∈ s, f l) = ∑ l ∈ s, blockScalar (f l) := by
  simp [blockScalar, map_sum, Matrix.sum_apply]
@[simp] lemma blockMu_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockMu (∑ l ∈ s, f l) = ∑ l ∈ s, blockMu (f l) := by
  ext i; simp [blockMu, map_sum, Matrix.sum_apply]
@[simp] lemma blockSigma_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockSigma (∑ l ∈ s, f l) = ∑ l ∈ s, blockSigma (f l) := by
  ext i j; simp [blockSigma, map_sum, Matrix.sum_apply]
@[simp] lemma blockPw_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockPw (∑ l ∈ s, f l) = ∑ l ∈ s, blockPw (f l) := by
  ext i; simp [blockPw, map_sum, Matrix.sum_apply]
@[simp] lemma blockPy_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockPy (∑ l ∈ s, f l) = ∑ l ∈ s, blockPy (f l) := by
  ext j; simp [blockPy, map_sum, Matrix.sum_apply]
@[simp] lemma blockYw_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockYw (∑ l ∈ s, f l) = ∑ l ∈ s, blockYw (f l) := by
  ext i j; simp [blockYw, map_sum, Matrix.sum_apply]
@[simp] lemma blockYy_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockYy (∑ l ∈ s, f l) = ∑ l ∈ s, blockYy (f l) := by
  ext j i; simp [blockYy, map_sum, Matrix.sum_apply]
@[simp] lemma blockYs_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockYs (∑ l ∈ s, f l) = ∑ l ∈ s, blockYs (f l) := by
  ext i j; simp [blockYs, map_sum, Matrix.sum_apply]
@[simp] lemma blockXw_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockXw (∑ l ∈ s, f l) = ∑ l ∈ s, blockXw (f l) := by
  ext i j; simp [blockXw, map_sum, Matrix.sum_apply]
@[simp] lemma blockXy_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockXy (∑ l ∈ s, f l) = ∑ l ∈ s, blockXy (f l) := by
  ext i j; simp [blockXy, map_sum, Matrix.sum_apply]
@[simp] lemma blockXs_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockXs (∑ l ∈ s, f l) = ∑ l ∈ s, blockXs (f l) := by
  ext i j; simp [blockXs, map_sum, Matrix.sum_apply]
@[simp] lemma blockZsy_sum {m n ι : Type*} (s : Finset ι)
    (f : ι → SymmFrobenius (ExactBlockIdx m n)) :
    blockZsy (∑ l ∈ s, f l) = ∑ l ∈ s, blockZsy (f l) := by
  ext i j; simp [blockZsy, map_sum, Matrix.sum_apply]

/-- Unit-norm rank-one symmetric outer products `v vᵀ` whose blocks 1 (`α`), 3 (`w`), and 5 (`s`)
are entrywise nonnegative. -/
def exactGeneratorSet (m n : Type*) [Fintype m] [Fintype n] :
    Set (SymmFrobenius (ExactBlockIdx m n)) :=
  {M | ∃ v : EuclideanSpace ℝ (ExactBlockIdx m n),
    ‖v‖ = 1 ∧ 0 ≤ vecAlpha v ∧ (∀ i : n, 0 ≤ vecGammaW v i) ∧
      (∀ i : n, 0 ≤ vecGammaS v i) ∧ M = SymmFrobenius.outerSelf v}

lemma exactGeneratorSet_def (m n : Type*) [Fintype m] [Fintype n] :
    exactGeneratorSet m n = {M | ∃ v : EuclideanSpace ℝ (ExactBlockIdx m n),
      ‖v‖ = 1 ∧ 0 ≤ vecAlpha v ∧ (∀ i : n, 0 ≤ vecGammaW v i) ∧
        (∀ i : n, 0 ≤ vecGammaS v i) ∧ M = SymmFrobenius.outerSelf v} := by rfl

@[simp, grind =] lemma mem_exactGeneratorSet_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : SymmFrobenius (ExactBlockIdx m n)} :
    M ∈ exactGeneratorSet m n ↔ ∃ v : EuclideanSpace ℝ (ExactBlockIdx m n),
      ‖v‖ = 1 ∧ 0 ≤ vecAlpha v ∧ (∀ i : n, 0 ≤ vecGammaW v i) ∧
        (∀ i : n, 0 ≤ vecGammaS v i) ∧ M = SymmFrobenius.outerSelf v := by rfl

private lemma continuous_outerSelf {ι : Type*} [Fintype ι] :
    Continuous (SymmFrobenius.outerSelf (n := ι)) := by
  rw [continuous_iff_continuousAt]; intro v₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : ∀ v : EuclideanSpace ℝ ι,
      ‖SymmFrobenius.outerSelf v - SymmFrobenius.outerSelf v₀‖ =
        √(∑ i : ι, ∑ j : ι, (v.ofLp i * v.ofLp j - v₀.ofLp i * v₀.ofLp j) ^ 2) := fun v ↦ by
    rw [SymmFrobenius.norm_eq_sqrt_sum_sq]
    simp only [map_sub, Matrix.sub_apply, SymmFrobenius.toMatrix_outerSelf_apply]
  simp_rw [hnorm]
  have hof : Continuous (fun v : EuclideanSpace ℝ ι ↦ v.ofLp) := PiLp.continuous_ofLp 2 _
  simpa using ((by fun_prop : Continuous fun v : EuclideanSpace ℝ ι ↦
    √(∑ i : ι, ∑ j : ι, (v.ofLp i * v.ofLp j - v₀.ofLp i * v₀.ofLp j) ^ 2)).continuousAt
      (x := v₀)).tendsto

/-- `exactGeneratorSet m n` is nonempty (containing `outerSelf (single (.inl ()) 1)`). -/
theorem nonempty_exactGeneratorSet (m n : Type*) [Fintype m] [Fintype n] :
    (exactGeneratorSet m n).Nonempty := by
  classical
  let e₀ : EuclideanSpace ℝ (ExactBlockIdx m n) := EuclideanSpace.single (.inl ()) (1 : ℝ)
  exact ⟨SymmFrobenius.outerSelf e₀, e₀, by simp [e₀], by simp [vecAlpha, e₀],
    fun i ↦ by simp [vecGammaW, e₀], fun i ↦ by simp [vecGammaS, e₀], rfl⟩

/-- Every element of `exactGeneratorSet m n` has matrix trace `1`. -/
theorem trace_eq_one_of_mem_exactGeneratorSet {m n : Type*} [Fintype m] [Fintype n]
    {M : SymmFrobenius (ExactBlockIdx m n)} (hM : M ∈ exactGeneratorSet m n) :
    M.toMatrix.trace = 1 := by
  rcases hM with ⟨v, hv1, -, -, -, rfl⟩
  simp only [Matrix.trace, Matrix.diag_apply, SymmFrobenius.toMatrix_outerSelf_apply]
  have hnorm : ∑ idx : ExactBlockIdx m n, v.ofLp idx * v.ofLp idx = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun idx _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hnorm, hv1, one_pow]

/-- `exactGeneratorSet m n` is compact in `Matrix.SymmFrobenius (ExactBlockIdx m n)`. -/
theorem isCompact_exactGeneratorSet (m n : Type*) [Fintype m] [Fintype n] :
    IsCompact (exactGeneratorSet m n) := by
  let U : Set (EuclideanSpace ℝ (ExactBlockIdx m n)) :=
    Metric.sphere (0 : EuclideanSpace ℝ (ExactBlockIdx m n)) 1 ∩ {v | 0 ≤ vecAlpha v} ∩
      (⋂ i : n, {v | 0 ≤ vecGammaW v i}) ∩ (⋂ i : n, {v | 0 ≤ vecGammaS v i})
  have hU_closed : IsClosed U :=
    (((Metric.isClosed_sphere.inter (isClosed_Ici.preimage
      (PiLp.continuous_apply 2 _ (Sum.inl () : ExactBlockIdx m n)))).inter
      (isClosed_iInter fun i ↦ isClosed_Ici.preimage
        (PiLp.continuous_apply 2 _ (Sum.inr (Sum.inr (Sum.inl i)) : ExactBlockIdx m n)))).inter
      (isClosed_iInter fun i ↦ isClosed_Ici.preimage (PiLp.continuous_apply 2 _
        (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) : ExactBlockIdx m n))))
  have himg : exactGeneratorSet m n = SymmFrobenius.outerSelf '' U := by
    ext M
    simp only [mem_exactGeneratorSet_iff, Set.mem_image, U, Set.mem_inter_iff,
      mem_sphere_zero_iff_norm, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, h1, hα, hw, hs, rfl⟩; exact ⟨v, ⟨⟨⟨h1, hα⟩, hw⟩, hs⟩, rfl⟩
    · rintro ⟨v, ⟨⟨⟨h1, hα⟩, hw⟩, hs⟩, rfl⟩; exact ⟨v, h1, hα, hw, hs, rfl⟩
  rw [himg]
  exact ((isCompact_sphere (0 : _) 1).of_isClosed_subset hU_closed
    (fun _ hv ↦ hv.1.1.1)).image continuous_outerSelf

private lemma trace_eq_one_of_mem_convexHull {m n : Type*} [Fintype m] [Fintype n]
    {C : SymmFrobenius (ExactBlockIdx m n)}
    (hC : C ∈ convexHull ℝ (exactGeneratorSet m n)) : C.toMatrix.trace = 1 := by
  have hconv : Convex ℝ {X : SymmFrobenius (ExactBlockIdx m n) | X.toMatrix.trace = 1} := by
    intro X hX Y hY a b _ _ hab
    simp only [Set.mem_ofPred_eq, map_add, map_smul, Matrix.trace_add, Matrix.trace_smul,
      smul_eq_mul] at hX hY ⊢
    rw [hX, hY, mul_one, mul_one, hab]
  exact convexHull_min (fun _ hX ↦ trace_eq_one_of_mem_exactGeneratorSet hX) hconv hC

/-- Closedness of the conic hull of `convexHull ℝ (exactGeneratorSet m n)`. -/
lemma isClosed_conicHull_exactGeneratorSet (m n : Type*) [Fintype m] [Fintype n] :
    IsClosed {M : SymmFrobenius (ExactBlockIdx m n) |
      ∃ t : ℝ, 0 ≤ t ∧ ∃ C ∈ convexHull ℝ (exactGeneratorSet m n), M = t • C} := by
  let K := convexHull ℝ (exactGeneratorSet m n)
  have hK_comp : IsCompact K := (isCompact_exactGeneratorSet m n).convexHull
  obtain ⟨R, hR⟩ := hK_comp.isBounded.exists_norm_le
  obtain ⟨C₀, hC₀_gen⟩ := nonempty_exactGeneratorSet m n
  have hC₀ : C₀ ∈ K := subset_convexHull ℝ (exactGeneratorSet m n) hC₀_gen
  rw [← isSeqClosed_iff_isClosed]; intro Mseq M hMseq hlim
  choose t ht0 C hCK hMeq using hMseq
  have hteq : ∀ k, t k = (Mseq k).toMatrix.trace := fun k ↦ by
    rw [hMeq k, map_smul, Matrix.trace_smul, smul_eq_mul,
      trace_eq_one_of_mem_convexHull (hCK k), mul_one]
  let tlim : ℝ := M.toMatrix.trace
  have htr_cont : Continuous (fun X : SymmFrobenius (ExactBlockIdx m n) ↦ X.toMatrix.trace) := by
    have hcomp : ∀ idx, Continuous (fun X : SymmFrobenius (ExactBlockIdx m n) ↦
        X.toMatrix idx idx) := fun idx ↦ SymmFrobenius.continuous_toMatrix_apply idx idx
    simp only [Matrix.trace, Matrix.diag_apply]; fun_prop
  have ht_tend : Filter.Tendsto t Filter.atTop (nhds tlim) := by
    simpa [Function.comp_def, ← hteq] using htr_cont.continuousAt.tendsto.comp hlim
  have ht0_lim : 0 ≤ tlim := ge_of_tendsto ht_tend (Filter.Eventually.of_forall ht0)
  rcases eq_or_lt_of_le ht0_lim with ht0_eq | hpos
  · have hM_zero : M = 0 := norm_eq_zero.mp (tendsto_nhds_unique
        ((continuous_norm.continuousAt.tendsto).comp hlim)
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [← ht0_eq] using ht_tend.mul_const (max R 0)) (fun _ ↦ norm_nonneg _)
          fun k ↦ by
            dsimp only [Function.comp_def]
            rw [hMeq k, norm_smul, Real.norm_of_nonneg (ht0 k)]
            exact mul_le_mul_of_nonneg_left ((hR (C k) (hCK k)).trans (le_max_left R 0)) (ht0 k)))
    exact ⟨0, le_rfl, C₀, hC₀, by simp [hM_zero]⟩
  · have hC_ev : ∀ᶠ k in Filter.atTop, (t k)⁻¹ • Mseq k ∈ K := by
      filter_upwards [ht_tend.eventually (Ioi_mem_nhds hpos)] with k hk
      rw [hMeq k, inv_smul_smul₀ hk.ne']; exact hCK k
    exact ⟨tlim, hpos.le, tlim⁻¹ • M,
      hK_comp.isClosed.mem_of_tendsto ((ht_tend.inv₀ hpos.ne').smul hlim) hC_ev,
      (smul_inv_smul₀ hpos.ne' M).symm⟩

/-- Closed proper convex cone `exactBlockCone m n` in `Matrix.SymmFrobenius (ExactBlockIdx m n)`
generated by rank-one outer products with nonnegative blocks 1, 3, and 5. -/
noncomputable def exactBlockCone (m n : Type*) [Fintype m] [Fintype n] :
    ProperCone ℝ (SymmFrobenius (ExactBlockIdx m n)) where
  carrier := {M | ∃ t : ℝ, 0 ≤ t ∧ ∃ C ∈ convexHull ℝ (exactGeneratorSet m n), M = t • C}
  add_mem' := by
    rintro _ _ ⟨t₁, ht₁, C₁, hC₁, rfl⟩ ⟨t₂, ht₂, C₂, hC₂, rfl⟩
    rcases eq_or_lt_of_le (add_nonneg ht₁ ht₂) with hsum | hsum
    · obtain ⟨C₀, hC₀⟩ := nonempty_exactGeneratorSet m n
      exact ⟨0, le_rfl, C₀, subset_convexHull ℝ _ hC₀,
        by simp [show t₁ = 0 by linarith, show t₂ = 0 by linarith]⟩
    · refine ⟨t₁ + t₂, hsum.le, (t₁ / (t₁ + t₂)) • C₁ + (t₂ / (t₁ + t₂)) • C₂,
        (convex_convexHull ℝ _) hC₁ hC₂ (div_nonneg ht₁ hsum.le) (div_nonneg ht₂ hsum.le)
          (by field_simp), ?_⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hsum.ne', mul_div_cancel₀ _ hsum.ne']
  zero_mem' := let ⟨C₀, hC₀⟩ := nonempty_exactGeneratorSet m n
    ⟨0, le_rfl, C₀, subset_convexHull ℝ _ hC₀, (zero_smul ℝ C₀).symm⟩
  smul_mem' c _ := by
    rintro ⟨t, ht, C, hC, rfl⟩
    exact ⟨(c : ℝ) * t, mul_nonneg c.2 ht, C, hC, (mul_smul (c : ℝ) t C).symm⟩
  isClosed' := isClosed_conicHull_exactGeneratorSet m n

lemma exactBlockCone_def (m n : Type*) [Fintype m] [Fintype n] :
    (exactBlockCone m n : Set (SymmFrobenius (ExactBlockIdx m n))) =
      {M | ∃ t : ℝ, 0 ≤ t ∧ ∃ C ∈ convexHull ℝ (exactGeneratorSet m n), M = t • C} := by rfl

@[simp, grind =] lemma mem_exactBlockCone_iff {m n : Type*} [Fintype m] [Fintype n]
    {M : SymmFrobenius (ExactBlockIdx m n)} :
    M ∈ exactBlockCone m n ↔
      ∃ t : ℝ, 0 ≤ t ∧ ∃ C ∈ convexHull ℝ (exactGeneratorSet m n), M = t • C := by rfl

/-- Every rank-one symmetric outer product whose blocks 1, 3, and 5 are nonnegative belongs to
`exactBlockCone m n`. -/
theorem outerSelf_mem_exactBlockCone {m n : Type*} [Fintype m] [Fintype n]
    {v : EuclideanSpace ℝ (ExactBlockIdx m n)} (hα : 0 ≤ vecAlpha v)
    (hw : ∀ i : n, 0 ≤ vecGammaW v i) (hs : ∀ i : n, 0 ≤ vecGammaS v i) :
    SymmFrobenius.outerSelf v ∈ exactBlockCone m n := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu_mem : SymmFrobenius.outerSelf u ∈ exactGeneratorSet m n :=
      ⟨u, by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnv.le), inv_mul_cancel₀ hnv.ne'],
        mul_nonneg (inv_nonneg.mpr hnv.le) hα,
        fun i ↦ mul_nonneg (inv_nonneg.mpr hnv.le) (hw i),
        fun i ↦ mul_nonneg (inv_nonneg.mpr hnv.le) (hs i), rfl⟩
    refine ⟨‖v‖ ^ 2, sq_nonneg _, SymmFrobenius.outerSelf u, subset_convexHull ℝ _ hu_mem, ?_⟩
    rw [← SymmFrobenius.outerSelf_smul]; congr 1; simp [u, smul_smul, mul_inv_cancel₀ hnv.ne']

/-- Every element of `exactBlockCone m n` is positive semidefinite. -/
theorem exactBlockCone_le_psdCone (m n : Type*) [Fintype m] [Fintype n] :
    exactBlockCone m n ≤ ProperCone.psdCone (ExactBlockIdx m n) := by
  rintro M ⟨t, ht, C, hC, rfl⟩
  have hsub : exactGeneratorSet m n ⊆ (ProperCone.psdCone (ExactBlockIdx m n) : Set _) := by
    rintro _ ⟨v, -, -, -, -, rfl⟩; exact ProperCone.outerSelf_mem_psdCone v
  exact (ProperCone.psdCone (ExactBlockIdx m n)).smul_mem
    (convexHull_min hsub (ProperCone.psdCone (ExactBlockIdx m n)).convex hC) ht

/-- Carathéodory finite rank-one sum decomposition for `exactBlockCone m n`:
`M ∈ exactBlockCone m n` iff `M = ∑ l : Fin r, outerSelf (u l)` for some `r : ℕ` and
vectors `u l` with nonnegative blocks 1, 3, and 5. -/
theorem mem_exactBlockCone_iff_exists_fin {m n : Type*} [Fintype m] [Fintype n]
    {M : SymmFrobenius (ExactBlockIdx m n)} :
    M ∈ exactBlockCone m n ↔
      ∃ (r : ℕ) (u : Fin r → EuclideanSpace ℝ (ExactBlockIdx m n)),
        (∀ l, 0 ≤ vecAlpha (u l) ∧ (∀ i : n, 0 ≤ vecGammaW (u l) i) ∧
          (∀ i : n, 0 ≤ vecGammaS (u l) i)) ∧
        M = ∑ l : Fin r, SymmFrobenius.outerSelf (u l) := by
  constructor
  · rintro ⟨t, ht, C, hC, rfl⟩
    obtain ⟨ι, _, z, w, hzs, _, hw₀, _, hCeq⟩ := eq_pos_convex_span_of_mem_convexHull hC
    have hz_gen : ∀ l : ι, ∃ v : EuclideanSpace ℝ (ExactBlockIdx m n),
        ‖v‖ = 1 ∧ 0 ≤ vecAlpha v ∧ (∀ i : n, 0 ≤ vecGammaW v i) ∧
          (∀ i : n, 0 ≤ vecGammaS v i) ∧ z l = SymmFrobenius.outerSelf v :=
      fun l ↦ hzs (Set.mem_range_self l)
    choose v _ hvα hvw hvs hvz using hz_gen
    let e := Fintype.equivFin ι
    let u : Fin (Fintype.card ι) → EuclideanSpace ℝ (ExactBlockIdx m n) := fun k ↦
      √(t * w (e.symm k)) • v (e.symm k)
    refine ⟨Fintype.card ι, u, fun k ↦ ⟨mul_nonneg (Real.sqrt_nonneg _) (hvα (e.symm k)),
      fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (hvw (e.symm k) i),
      fun i ↦ mul_nonneg (Real.sqrt_nonneg _) (hvs (e.symm k) i)⟩, ?_⟩
    have hu_outer : ∀ k, SymmFrobenius.outerSelf (u k) = (t * w (e.symm k)) • z (e.symm k) :=
      fun k ↦ by
        dsimp only [u]
        rw [SymmFrobenius.outerSelf_smul, Real.sq_sqrt (mul_nonneg ht (hw₀ _).le), ← hvz (e.symm k)]
    simp_rw [hu_outer]; rw [e.symm.sum_comp (fun l ↦ (t * w l) • z l)]
    simp_rw [← smul_smul, ← Finset.smul_sum, hCeq]
  · rintro ⟨r, u, hu, rfl⟩
    exact sum_mem (fun l _ ↦ outerSelf_mem_exactBlockCone (hu l).1 (hu l).2.1 (hu l).2.2)

/-- Second-moment inclusion: for any `v : Ω → EuclideanSpace ℝ (ExactBlockIdx m n)` in `L²(ℙ)`
whose blocks 1, 3, and 5 are nonnegative `ℙ`-almost everywhere, `secondMomentMatrix ℙ v` wrapped
in `Matrix.SymmFrobenius` lies in `exactBlockCone m n`. -/
theorem integral_outerSelf_mem_exactBlockCone {m n Ω : Type*} [Fintype m] [Fintype n]
    [MeasurableSpace Ω] {ℙ : Measure Ω} (v : Ω → EuclideanSpace ℝ (ExactBlockIdx m n))
    (hv : MemLp v 2 ℙ) (h1 : ∀ᵐ ω ∂ℙ, 0 ≤ vecAlpha (v ω))
    (h3 : ∀ᵐ ω ∂ℙ, ∀ i : n, 0 ≤ vecGammaW (v ω) i)
    (h5 : ∀ᵐ ω ∂ℙ, ∀ i : n, 0 ≤ vecGammaS (v ω) i) :
    SymmFrobenius.ofIsSymm (ProbabilityTheory.secondMomentMatrix ℙ v)
      (ProbabilityTheory.secondMomentMatrix_transpose ℙ v) ∈ exactBlockCone m n := by
  let M : SymmFrobenius (ExactBlockIdx m n) :=
    SymmFrobenius.ofIsSymm (ProbabilityTheory.secondMomentMatrix ℙ v)
      (ProbabilityTheory.secondMomentMatrix_transpose ℙ v)
  rw [← (exactBlockCone m n).innerDual_innerDual, ProperCone.mem_innerDual]
  intro B hB; change 0 ≤ inner ℝ B M
  have hcoord : ∀ idx : ExactBlockIdx m n, MemLp (fun ω ↦ (v ω).ofLp idx) 2 ℙ := fun idx ↦ by
    simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
      (EuclideanSpace.proj (𝕜 := ℝ) idx).comp_memLp' hv
  have hint_prod : ∀ p ∈ (Finset.univ : Finset (ExactBlockIdx m n × ExactBlockIdx m n)),
      Integrable (fun ω ↦ B.toMatrix p.1 p.2 * ((v ω).ofLp p.1 * (v ω).ofLp p.2)) ℙ :=
    fun p _ ↦ ((hcoord p.1).integrable_mul (hcoord p.2)).const_mul _
  have hinner_eq : inner ℝ B M = ∫ ω, inner ℝ (SymmFrobenius.outerSelf (v ω)) B ∂ℙ := by
    calc inner ℝ B M
      _ = ∑ p : ExactBlockIdx m n, ∑ q : ExactBlockIdx m n, B.toMatrix p q * M.toMatrix p q :=
            SymmFrobenius.inner_eq_sum B M
      _ = ∑ p : ExactBlockIdx m n × ExactBlockIdx m n,
            ∫ ω, B.toMatrix p.1 p.2 * ((v ω).ofLp p.1 * (v ω).ofLp p.2) ∂ℙ := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
              (integral_const_mul _ _).symm
      _ = ∫ ω, ∑ p : ExactBlockIdx m n × ExactBlockIdx m n,
            B.toMatrix p.1 p.2 * ((v ω).ofLp p.1 * (v ω).ofLp p.2) ∂ℙ :=
            (integral_finsetSum _ hint_prod).symm
      _ = ∫ ω, inner ℝ (SymmFrobenius.outerSelf (v ω)) B ∂ℙ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_); dsimp only
            rw [SymmFrobenius.inner_outerSelf_left]
            simp only [Fintype.sum_prod_type, dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hinner_eq]
  refine integral_nonneg_of_ae ?_
  filter_upwards [h1, h3, h5] with ω hω1 hω3 hω5
  exact hB (outerSelf_mem_exactBlockCone hω1 hω3 hω5)

end ExactBlockCone

end Papers.arxiv_2306_02223

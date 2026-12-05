/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafał Szlendak, Elnur Gasanov, Peter
   Richtárik, "Understanding Progressive Training Through the Framework of Randomized Coordinate
   Descent", arXiv:2306.03626 (v1), https://arxiv.org/abs/2306.03626. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03626.Defs

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sketched Gradient Descent (SkGD) and Key Smoothness Quantity `L_P`

Formalizes the probabilistic properties of unbiased diagonal coordinate sketches `C`, Lemmas 1–3
for the key smoothness constant `L_P`, and the one-step conditional expectation tower lemma for
i.i.d. SkGD trajectories in Szlendak, Gasanov, and Richtárik (2023), `arXiv:2306.03626v1`.

## Main declarations

* `Papers.arxiv_2306_03626.UnbiasedCoordSketch.expectedSketchSandwich`: entrywise expectation
  matrix `𝔼[C L C]`, with entrywise identity `expectedSketchSandwich_apply`, quadratic form
  identity `dotProduct_expectedSketchSandwich_mulVec`, and positive semidefiniteness
  `expectedSketchSandwich_posSemidef`.
* `Papers.arxiv_2306_03626.lem_key_quantity`: spectral sandwich
  `λ_max(𝔼[C L C]) ≤ L_P ≤ λ_max(L) λ_max(P^{-1})`.
* `Papers.arxiv_2306_03626.lem_generalizedSmoothness_of_lowerBounded` and
  `Papers.arxiv_2306_03626.lem_generalizedSmoothness`: weighted self-bounding gradient
  inequality `‖∇f(x)‖_W^2 ≤ 2 λ_max(W^{1/2} L W^{1/2}) (f(x) - f*)`.
* `Papers.arxiv_2306_03626.lem_secondMoment`,
  `Papers.arxiv_2306_03626.lem_secondMoment_of_isGlobalMin`, and
  `Papers.arxiv_2306_03626.lem_secondMoment_unsquared_counterexample`: exact second-moment
  identity `𝔼[‖C ∇f(x)‖^2] = ‖∇f(x)‖_{P^{-1}}^2 ≤ 2 L_P (f(x) - f*)` for lower-bounded
  `L`-smooth `f`, together with a full 1D quadratic counterexample to the unsquared notation.
* `Papers.arxiv_2306_03626.integral_skgd_step`: one-step conditional expectation tower lemma
  for i.i.d. SkGD trajectories.

## Source correspondence

From `example_paper.tex` (`arXiv:2306.03626v1`):

* Lemma `\label{lem:key_quantity}` (L264–267): `Papers.arxiv_2306_03626.lem_key_quantity`.
* Lemma `\label{lem:generalizedSmoothness}` (L271–278):
  `Papers.arxiv_2306_03626.lem_generalizedSmoothness_of_lowerBounded`,
  `Papers.arxiv_2306_03626.lem_generalizedSmoothness`.
* Lemma `\label{lem:secondMoment}` (L280–286): `Papers.arxiv_2306_03626.lem_secondMoment`,
  `Papers.arxiv_2306_03626.lem_secondMoment_of_isGlobalMin`,
  `Papers.arxiv_2306_03626.lem_secondMoment_unsquared_counterexample`.

## Formalization Notes

* Lemma 3 (`\label{lem:secondMoment}`, `example_paper.tex:284,760` in `arXiv:2306.03626v1`) writes
  `𝔼[‖g(x)‖^2] = ‖∇f(x)‖_{P^{-1}}` without the square on the weighted norm `‖·‖_{P^{-1}}^2`
  (whereas Section D.1 line 933 writes `‖∇f(x)‖_{P^{-1}}^2`).
  `lem_secondMoment_unsquared_counterexample` constructs a 1D quadratic witness where
  `𝔼[‖g(x)‖^2] = 4 ≠ 2 = ‖∇f(x)‖_{P^{-1}}`, and `lem_secondMoment` formalizes the squared
  identity `𝔼[‖g(x)‖^2] = ‖∇f(x)‖_{P^{-1}}^2`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2306_03626

/-! ### Probabilistic properties of unbiased diagonal coordinate sketches -/

section UnbiasedSketchProps

namespace UnbiasedCoordSketch

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}

/-- Marginal inclusion probabilities satisfy `p_j ≤ 1` under a probability measure. -/
theorem prob_le_one [IsProbabilityMeasure μ₀] (S : UnbiasedCoordSketch ι Ω₀ μ₀) (j : ι) :
    S.prob j ≤ 1 := by
  rw [← S.prob_eq_measureReal j, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using MeasureTheory.prob_le_one)

/-- Each fiber `{ω | S.activeSet ω = A}` is measurable. -/
theorem measurableSet_activeSet_eq (S : UnbiasedCoordSketch ι Ω₀ μ₀) (A : Finset ι) :
    MeasurableSet {ω : Ω₀ | S.activeSet ω = A} := by
  have heq : {ω : Ω₀ | S.activeSet ω = A} =
      (⋂ j ∈ A, {ω : Ω₀ | j ∈ S.activeSet ω}) ∩
        (⋂ j ∈ Aᶜ, {ω : Ω₀ | j ∈ S.activeSet ω}ᶜ) := by
    ext ω
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Finset.mem_compl, mem_compl_iff]
    constructor
    · rintro rfl
      exact ⟨fun j hj ↦ hj, fun j hj ↦ hj⟩
    · rintro ⟨h1, h2⟩
      ext j
      refine ⟨fun hj ↦ ?_, fun hj ↦ h1 j hj⟩
      by_contra hnot
      exact h2 j hnot hj
  rw [heq]
  exact (MeasurableSet.biInter (Finset.countable_toSet A) fun j _ ↦ S.measurableSet_mem j).inter
    (MeasurableSet.biInter (Finset.countable_toSet Aᶜ) fun j _ ↦ (S.measurableSet_mem j).compl)

/-- Each coordinate multiplier `ω ↦ coeff ω j` is measurable. -/
theorem measurable_coeff (S : UnbiasedCoordSketch ι Ω₀ μ₀) (j : ι) :
    Measurable fun ω ↦ S.coeff ω j := by
  have heq : (fun ω ↦ S.coeff ω j) =
      {ω : Ω₀ | j ∈ S.activeSet ω}.indicator (fun _ ↦ (S.prob j)⁻¹) := by
    ext ω
    simp [Set.indicator]
  rw [heq]
  exact measurable_const.indicator (S.measurableSet_mem j)

/-- Each coordinate multiplier `ω ↦ coeff ω j` is integrable under a probability measure. -/
theorem integrable_coeff [IsProbabilityMeasure μ₀] (S : UnbiasedCoordSketch ι Ω₀ μ₀) (j : ι) :
    Integrable (fun ω ↦ S.coeff ω j) μ₀ := by
  have heq : (fun ω ↦ S.coeff ω j) =
      {ω : Ω₀ | j ∈ S.activeSet ω}.indicator (fun _ ↦ (S.prob j)⁻¹) := by
    ext ω
    simp [Set.indicator]
  rw [heq]
  exact (integrableOn_const (hs := measure_ne_top μ₀ _)).integrable_indicator
    (S.measurableSet_mem j)

/-- Unbiasedness of each coordinate multiplier: `𝔼[c_j] = 1`. -/
theorem integral_coeff (S : UnbiasedCoordSketch ι Ω₀ μ₀) (j : ι) :
    ∫ ω, S.coeff ω j ∂μ₀ = 1 := by
  have heq : (fun ω ↦ S.coeff ω j) =
      {ω : Ω₀ | j ∈ S.activeSet ω}.indicator (fun _ ↦ (S.prob j)⁻¹) := by
    ext ω
    simp [Set.indicator]
  rw [heq, integral_indicator_const _ (S.measurableSet_mem j), smul_eq_mul,
    S.prob_eq_measureReal j, mul_inv_cancel₀ (S.prob_pos j).ne']

/-- Second moment of each coordinate multiplier: `𝔼[c_j^2] = 1 / p_j`. -/
theorem integral_coeff_sq (S : UnbiasedCoordSketch ι Ω₀ μ₀) (j : ι) :
    ∫ ω, (S.coeff ω j) ^ 2 ∂μ₀ = (S.prob j)⁻¹ := by
  have heq : (fun ω ↦ (S.coeff ω j) ^ 2) =
      {ω : Ω₀ | j ∈ S.activeSet ω}.indicator (fun _ ↦ ((S.prob j)⁻¹) ^ 2) := by
    ext ω
    by_cases hmem : j ∈ S.activeSet ω <;> simp [hmem]
  rw [heq, integral_indicator_const _ (S.measurableSet_mem j), smul_eq_mul,
    S.prob_eq_measureReal j]
  field_simp [(S.prob_pos j).ne']

/-- Integrability of `ω ↦ c_i(ω) * c_j(ω)` under a probability measure. -/
theorem integrable_coeff_mul_coeff [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (i j : ι) :
    Integrable (fun ω ↦ S.coeff ω i * S.coeff ω j) μ₀ := by
  have heq : (fun ω ↦ S.coeff ω i * S.coeff ω j) =
      ({ω : Ω₀ | i ∈ S.activeSet ω} ∩ {ω : Ω₀ | j ∈ S.activeSet ω}).indicator
        (fun _ ↦ (S.prob i)⁻¹ * (S.prob j)⁻¹) := by
    ext ω
    by_cases hi : i ∈ S.activeSet ω <;> by_cases hj : j ∈ S.activeSet ω <;>
      simp [hi, hj]
  rw [heq]
  exact (integrableOn_const (hs := measure_ne_top μ₀ _)).integrable_indicator
    ((S.measurableSet_mem i).inter (S.measurableSet_mem j))

/-- Unbiasedness of the sketched vector `𝔼[C(ω) v] = v` (inner product form). -/
theorem integral_inner_sketchMatrix [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (u v : EuclideanSpace ℝ ι) :
    ∫ ω, ⟪WithLp.toLp 2 (S.sketchMatrix ω *ᵥ u.ofLp), v⟫ ∂μ₀ = ⟪u, v⟫ := by
  have h_expand : ∀ ω : Ω₀,
      ⟪WithLp.toLp 2 (S.sketchMatrix ω *ᵥ u.ofLp), v⟫ =
        ∑ j : ι, (u.ofLp j * v.ofLp j) * S.coeff ω j := by
    intro ω
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [S.sketchMatrix_def, mulVec_diagonal, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [h_expand]
  rw [integral_finsetSum _ fun j _ ↦ (S.integrable_coeff j).const_mul _]
  simp_rw [integral_const_mul, S.integral_coeff, mul_one]
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp [dotProduct, star_trivial]

/-- Second moment of the sketched vector: `𝔼[‖C(ω) u‖^2] = ‖u‖_{P^{-1}}^2`. -/
theorem integral_norm_sq_sketchMatrix [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (u : EuclideanSpace ℝ ι) :
    ∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ u.ofLp)‖ ^ 2 ∂μ₀ =
      quadNormSq S.invProbMatrix u := by
  have h_expand : ∀ ω : Ω₀,
      ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ u.ofLp)‖ ^ 2 =
        ∑ j : ι, (u.ofLp j) ^ 2 * (S.coeff ω j) ^ 2 := by
    intro ω
    rw [EuclideanSpace.norm_sq_eq]
    simp only [S.sketchMatrix_def, mulVec_diagonal, Real.norm_eq_abs, sq_abs]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hint : ∀ j ∈ (univ : Finset ι),
      Integrable (fun ω ↦ (u.ofLp j) ^ 2 * (S.coeff ω j) ^ 2) μ₀ := by
    intro j _
    convert (S.integrable_coeff_mul_coeff j j).const_mul ((u.ofLp j) ^ 2) using 2 with ω
    ring
  simp_rw [h_expand]
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul, S.integral_coeff_sq]
  simp only [quadNormSq_apply, invProbMatrix_apply, mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Entrywise expectation matrix `𝔼[C L C]`, with entries `𝔼[c_i c_j] L_{ij}`. -/
def expectedSketchSandwich (S : UnbiasedCoordSketch ι Ω₀ μ₀) (L : Matrix ι ι ℝ) :
    Matrix ι ι ℝ :=
  fun i j ↦ (∫ ω, S.coeff ω i * S.coeff ω j ∂μ₀) * L i j

/-- Entrywise formula `(𝔼[C L C])_{ij} = 𝔼[(C L C)_{ij}]`. -/
theorem expectedSketchSandwich_apply (S : UnbiasedCoordSketch ι Ω₀ μ₀) (L : Matrix ι ι ℝ)
    (i j : ι) :
    (S.expectedSketchSandwich L) i j =
      ∫ ω, (S.sketchMatrix ω * L * S.sketchMatrix ω) i j ∂μ₀ := by
  have h_entry : ∀ ω : Ω₀,
      (S.sketchMatrix ω * L * S.sketchMatrix ω) i j =
        (S.coeff ω i * S.coeff ω j) * L i j := by
    intro ω
    rw [S.sketchMatrix_def, Matrix.mul_assoc, diagonal_mul, mul_diagonal]
    ring
  simp_rw [h_entry]
  rw [integral_mul_const]
  rfl

/-- Quadratic form identity `vᵀ 𝔼[C L C] v = 𝔼[(C v)ᵀ L (C v)]`. -/
theorem dotProduct_expectedSketchSandwich_mulVec [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (L : Matrix ι ι ℝ) (v : ι → ℝ) :
    dotProduct v (S.expectedSketchSandwich L *ᵥ v) =
      ∫ ω, dotProduct (S.sketchMatrix ω *ᵥ v) (L *ᵥ (S.sketchMatrix ω *ᵥ v)) ∂μ₀ := by
  have h_expand : ∀ ω : Ω₀,
      dotProduct (S.sketchMatrix ω *ᵥ v) (L *ᵥ (S.sketchMatrix ω *ᵥ v)) =
        ∑ i : ι, ∑ j : ι, (v i * L i j * v j) * (S.coeff ω i * S.coeff ω j) := by
    intro ω
    have hmv : S.sketchMatrix ω *ᵥ v = fun i ↦ S.coeff ω i * v i := by
      ext i
      simp [S.sketchMatrix_def, mulVec_diagonal]
    rw [hmv]
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hint_inner : ∀ i : ι, ∀ j ∈ (univ : Finset ι),
      Integrable (fun ω ↦ (v i * L i j * v j) * (S.coeff ω i * S.coeff ω j)) μ₀ := by
    intro i j _
    exact (S.integrable_coeff_mul_coeff i j).const_mul _
  have hint_outer : ∀ i ∈ (univ : Finset ι),
      Integrable (fun ω ↦ ∑ j : ι, (v i * L i j * v j) * (S.coeff ω i * S.coeff ω j)) μ₀ := by
    intro i _
    exact integrable_finsetSum _ (hint_inner i)
  simp_rw [h_expand]
  rw [integral_finsetSum _ hint_outer]
  simp_rw [integral_finsetSum _ (hint_inner _), integral_const_mul]
  simp only [dotProduct, mulVec, expectedSketchSandwich, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- `𝔼[C L C]` is positive semidefinite whenever `L` is positive semidefinite. -/
theorem expectedSketchSandwich_posSemidef [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) {L : Matrix ι ι ℝ} (hL : L.PosSemidef) :
    (S.expectedSketchSandwich L).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    simp only [conjTranspose_apply, expectedSketchSandwich, star_trivial]
    have hL_symm : L j i = L i j := by simpa using hL.isHermitian.apply i j
    rw [hL_symm]
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
  · rw [star_trivial, S.dotProduct_expectedSketchSandwich_mulVec L v]
    exact integral_nonneg fun ω ↦ hL.dotProduct_mulVec_nonneg (S.sketchMatrix ω *ᵥ v)

end UnbiasedCoordSketch

end UnbiasedSketchProps

/-! ### Key smoothness quantity `L_P` and Lemmas 1–3 -/

section KeyQuantityAndLemmas

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
variable {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ₀ : Measure Ω₀}

/-- Fundamental Loewner-type quadratic inequality `wᵀ L w ≤ L_P * (wᵀ P w)`. -/
theorem dotProduct_le_keySmoothnessConst_mul_probMatrix (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (w : ι → ℝ) :
    dotProduct w (L *ᵥ w) ≤ keySmoothnessConst L hL S * dotProduct w (S.probMatrix *ᵥ w) := by
  set z : ι → ℝ := S.sqrtProbMatrix *ᵥ w
  have hw_eq : w = S.invSqrtProbMatrix *ᵥ z := by
    ext i
    simp [z, UnbiasedCoordSketch.invSqrtProbMatrix_apply, UnbiasedCoordSketch.sqrtProbMatrix_apply,
      mulVec_diagonal, inv_mul_cancel_left₀ (Real.sqrt_ne_zero'.2 (S.prob_pos i))]
  have hsymm : S.invSqrtProbMatrix.IsSymm := by
    rw [S.invSqrtProbMatrix_apply]
    exact isSymm_diagonal _
  have hlhs : dotProduct w (L *ᵥ w) =
      dotProduct z ((S.invSqrtProbMatrix * L * S.invSqrtProbMatrix) *ᵥ z) := by
    calc dotProduct w (L *ᵥ w)
        = dotProduct (S.invSqrtProbMatrix *ᵥ z) (L *ᵥ (S.invSqrtProbMatrix *ᵥ z)) := by
            rw [hw_eq]
      _ = dotProduct (z ᵥ* S.invSqrtProbMatrix) (L *ᵥ (S.invSqrtProbMatrix *ᵥ z)) := by
            rw [← vecMul_transpose, hsymm.eq]
      _ = dotProduct z (S.invSqrtProbMatrix *ᵥ (L *ᵥ (S.invSqrtProbMatrix *ᵥ z))) :=
            (dotProduct_mulVec z S.invSqrtProbMatrix _).symm
      _ = dotProduct z ((S.invSqrtProbMatrix * L * S.invSqrtProbMatrix) *ᵥ z) := by
            rw [mulVec_mulVec, mulVec_mulVec]
  have hrhs : dotProduct z z = dotProduct w (S.probMatrix *ᵥ w) := by
    simp only [z, UnbiasedCoordSketch.sqrtProbMatrix_apply, UnbiasedCoordSketch.probMatrix_apply,
      mulVec_diagonal, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc Real.sqrt (S.prob i) * w i * (Real.sqrt (S.prob i) * w i)
        = (Real.sqrt (S.prob i) * Real.sqrt (S.prob i)) * (w i * w i) := by ring
      _ = w i * (S.prob i * w i) := by rw [Real.mul_self_sqrt (S.prob_pos i).le]; ring
  rw [hlhs, ← hrhs, keySmoothnessConst_def]
  exact (S.invSqrtProbMatrix_mul_posSemidef hL).isHermitian.dotProduct_le_maxEigenvalue_mul z

/-- **Lemma 1 (`\label{lem:key_quantity}`, `example_paper.tex:264–267`)**:
for any positive semidefinite matrix `L` and unbiased sketch `C` with probability matrix `P`,
`λ_max(𝔼[C L C]) ≤ L_P ≤ λ_max(L) λ_max(P^{-1})`. -/
theorem lem_key_quantity [IsProbabilityMeasure μ₀] (L : Matrix ι ι ℝ) (hL : L.PosSemidef)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue ≤
      keySmoothnessConst L hL S ∧
    keySmoothnessConst L hL S ≤
      hL.isHermitian.maxEigenvalue * S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue := by
  constructor
  · have hCLC := (S.expectedSketchSandwich_posSemidef hL).isHermitian
    obtain ⟨r, hr⟩ := hCLC.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : ι → ℝ := ⇑((S.expectedSketchSandwich_posSemidef hL).isHermitian.eigenvectorBasis r)
    have hu_eig : S.expectedSketchSandwich L *ᵥ u =
        (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue • u := by
      rw [← hr]
      exact (S.expectedSketchSandwich_posSemidef hL).isHermitian.mulVec_eigenvectorBasis r
    have hu_norm : dotProduct u u = 1 := by
      have h1 := (S.expectedSketchSandwich_posSemidef hL).isHermitian.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct u u =
          ‖(S.expectedSketchSandwich_posSemidef hL).isHermitian.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have heval : (S.expectedSketchSandwich_posSemidef hL).isHermitian.maxEigenvalue =
        ∫ ω, dotProduct (S.sketchMatrix ω *ᵥ u) (L *ᵥ (S.sketchMatrix ω *ᵥ u)) ∂μ₀ := by
      rw [← S.dotProduct_expectedSketchSandwich_mulVec L u, hu_eig, dotProduct_smul, hu_norm,
        smul_eq_mul, mul_one]
    have hint_rhs : Integrable
        (fun ω ↦ keySmoothnessConst L hL S *
          dotProduct (S.sketchMatrix ω *ᵥ u) (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u))) μ₀ := by
      have h_eq : (fun ω ↦ keySmoothnessConst L hL S *
          dotProduct (S.sketchMatrix ω *ᵥ u) (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u))) =
          fun ω ↦ keySmoothnessConst L hL S *
            ∑ i : ι, (u i ^ 2 * S.prob i) * (S.coeff ω i) ^ 2 := by
        ext ω
        congr 1
        simp only [S.sketchMatrix_def, UnbiasedCoordSketch.probMatrix_apply, mulVec_diagonal,
          dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h_eq]
      exact (integrable_finsetSum _ fun i _ ↦ by
        convert (S.integrable_coeff_mul_coeff i i).const_mul (u i ^ 2 * S.prob i) using 2 with ω
        ring).const_mul _
    have hint_lhs : Integrable
        (fun ω ↦ dotProduct (S.sketchMatrix ω *ᵥ u) (L *ᵥ (S.sketchMatrix ω *ᵥ u))) μ₀ := by
      have h_eq : (fun ω ↦ dotProduct (S.sketchMatrix ω *ᵥ u) (L *ᵥ (S.sketchMatrix ω *ᵥ u))) =
          fun ω ↦ ∑ i : ι, ∑ j : ι, (u i * L i j * u j) * (S.coeff ω i * S.coeff ω j) := by
        ext ω
        have hmu : S.sketchMatrix ω *ᵥ u = fun i ↦ S.coeff ω i * u i := by
          ext i
          simp [S.sketchMatrix_def, mulVec_diagonal]
        rw [hmu]
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h_eq]
      exact integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ (S.integrable_coeff_mul_coeff i j).const_mul _
    have h_cpc : ∫ ω, dotProduct (S.sketchMatrix ω *ᵥ u)
        (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u)) ∂μ₀ = dotProduct u u := by
      have h_eq : (fun ω ↦ dotProduct (S.sketchMatrix ω *ᵥ u)
          (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u))) =
          fun ω ↦ ∑ i : ι, (u i ^ 2 * S.prob i) * (S.coeff ω i) ^ 2 := by
        ext ω
        simp only [S.sketchMatrix_def, UnbiasedCoordSketch.probMatrix_apply, mulVec_diagonal,
          dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h_eq, integral_finsetSum _ fun i _ ↦ by
        convert (S.integrable_coeff_mul_coeff i i).const_mul (u i ^ 2 * S.prob i) using 2 with ω
        ring]
      simp_rw [integral_const_mul, S.integral_coeff_sq]
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp : S.prob i ≠ 0 := (S.prob_pos i).ne'
      calc u i ^ 2 * S.prob i * (S.prob i)⁻¹ = u i ^ 2 * (S.prob i * (S.prob i)⁻¹) := by ring
        _ = u i * u i := by rw [mul_inv_cancel₀ hp, mul_one, sq]
    rw [heval]
    calc ∫ ω, dotProduct (S.sketchMatrix ω *ᵥ u) (L *ᵥ (S.sketchMatrix ω *ᵥ u)) ∂μ₀
        ≤ ∫ ω, keySmoothnessConst L hL S *
            dotProduct (S.sketchMatrix ω *ᵥ u) (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u)) ∂μ₀ :=
          integral_mono hint_lhs hint_rhs fun ω ↦
            dotProduct_le_keySmoothnessConst_mul_probMatrix L hL S (S.sketchMatrix ω *ᵥ u)
      _ = keySmoothnessConst L hL S *
            ∫ ω, dotProduct (S.sketchMatrix ω *ᵥ u) (S.probMatrix *ᵥ (S.sketchMatrix ω *ᵥ u)) ∂μ₀ :=
          integral_const_mul _ _
      _ = keySmoothnessConst L hL S := by rw [h_cpc, hu_norm, mul_one]
  · set M := S.invSqrtProbMatrix * L * S.invSqrtProbMatrix
    have hM_psd : M.PosSemidef := S.invSqrtProbMatrix_mul_posSemidef hL
    obtain ⟨r, hr⟩ := hM_psd.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
    set u : ι → ℝ := ⇑(hM_psd.isHermitian.eigenvectorBasis r)
    have hu_eig : M *ᵥ u = keySmoothnessConst L hL S • u := by
      rw [keySmoothnessConst_def, ← hr]
      exact hM_psd.isHermitian.mulVec_eigenvectorBasis r
    have hu_norm : dotProduct u u = 1 := by
      have h1 := hM_psd.isHermitian.eigenvectorBasis.norm_eq_one r
      have h2 : dotProduct u u = ‖hM_psd.isHermitian.eigenvectorBasis r‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, Real.norm_eq_abs, sq]
      rw [h2, h1, one_pow]
    have hsymm : S.invSqrtProbMatrix.IsSymm := by
      rw [S.invSqrtProbMatrix_apply]
      exact isSymm_diagonal _
    set w : ι → ℝ := S.invSqrtProbMatrix *ᵥ u
    have hw' : u ᵥ* S.invSqrtProbMatrix = w := by
      dsimp [w]
      rw [← hsymm.eq, Matrix.mulVec_transpose]
      exact congrArg (fun A ↦ u ᵥ* A) hsymm.eq
    have hquad1 : keySmoothnessConst L hL S = dotProduct w (L *ᵥ w) := by
      calc keySmoothnessConst L hL S
          = dotProduct u (M *ᵥ u) := by rw [hu_eig, dotProduct_smul, hu_norm, smul_eq_mul, mul_one]
        _ = dotProduct u (S.invSqrtProbMatrix *ᵥ (L *ᵥ w)) := by
            simp only [M, w, mulVec_mulVec, Matrix.mul_assoc]
        _ = dotProduct (u ᵥ* S.invSqrtProbMatrix) (L *ᵥ w) :=
            dotProduct_mulVec u S.invSqrtProbMatrix (L *ᵥ w)
        _ = dotProduct w (L *ᵥ w) := by rw [hw']
    have hquad2 : dotProduct w w = dotProduct u (S.invProbMatrix *ᵥ u) := by
      simp only [w, UnbiasedCoordSketch.invSqrtProbMatrix_apply,
        UnbiasedCoordSketch.invProbMatrix_apply, mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc (Real.sqrt (S.prob i))⁻¹ * u i * ((Real.sqrt (S.prob i))⁻¹ * u i)
          = ((Real.sqrt (S.prob i) * Real.sqrt (S.prob i)))⁻¹ * (u i * u i) := by
              rw [mul_inv]; ring
        _ = u i * ((S.prob i)⁻¹ * u i) := by rw [Real.mul_self_sqrt (S.prob_pos i).le]; ring
    have hL_max_nn : 0 ≤ hL.isHermitian.maxEigenvalue :=
      (hL.eigenvalues_nonneg _).trans
        (hL.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))
    calc keySmoothnessConst L hL S
        = dotProduct w (L *ᵥ w) := hquad1
      _ ≤ hL.isHermitian.maxEigenvalue * dotProduct w w :=
          hL.isHermitian.dotProduct_le_maxEigenvalue_mul w
      _ = hL.isHermitian.maxEigenvalue * dotProduct u (S.invProbMatrix *ᵥ u) := by rw [hquad2]
      _ ≤ hL.isHermitian.maxEigenvalue *
            (S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue * dotProduct u u) :=
          mul_le_mul_of_nonneg_left
            (S.invProbMatrix_posSemidef.isHermitian.dotProduct_le_maxEigenvalue_mul u) hL_max_nn
      _ = hL.isHermitian.maxEigenvalue * S.invProbMatrix_posSemidef.isHermitian.maxEigenvalue := by
          rw [hu_norm, mul_one]

omit [Nonempty ι] in
/-- Positive semidefiniteness of the congruence `W^{1/2} L W^{1/2}` for diagonal `W^{1/2}`. -/
theorem diagSqrt_mul_posSemidef {L : Matrix ι ι ℝ} (hL : L.PosSemidef) (w : ι → ℝ) :
    (diagonal (fun j ↦ Real.sqrt (w j)) * L * diagonal (fun j ↦ Real.sqrt (w j))).PosSemidef := by
  set D : Matrix ι ι ℝ := diagonal fun j ↦ Real.sqrt (w j)
  have hsymm : D.IsSymm := isSymm_diagonal _
  have hstar : Dᴴ = D := by simpa using hsymm.eq
  have h1 := hL.conjTranspose_mul_mul_same D
  rwa [hstar] at h1

/-- **Lemma 2 (`\label{lem:generalizedSmoothness}`, `example_paper.tex:271–278`, lower-bounded
form)**: for any positive diagonal weight matrix `W = Diag(w)` (`w_j > 0`) and `L`-smooth `f`
bounded below by `fStar`, `‖∇f(x)‖_W^2 ≤ 2 λ_max(W^{1/2} L W^{1/2}) (f(x) - f*)`. -/
theorem lem_generalizedSmoothness_of_lowerBounded {L : Matrix ι ι ℝ}
    {f : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hf : IsMatrixSmooth L f g) {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    {w : ι → ℝ} (hw : ∀ j : ι, 0 < w j) (x : EuclideanSpace ℝ ι) :
    quadNormSq (diagonal w) (g x) ≤
      2 * (diagSqrt_mul_posSemidef hf.posSemidef w).isHermitian.maxEigenvalue * (f x - fStar) := by
  set hPSD := diagSqrt_mul_posSemidef hf.posSemidef w
  set A : ℝ := hPSD.isHermitian.maxEigenvalue
  set Q : ℝ := quadNormSq (diagonal w) (g x)
  have hA_nn : 0 ≤ A :=
    (hPSD.eigenvalues_nonneg _).trans
      (hPSD.isHermitian.eigenvalues_le_maxEigenvalue (Classical.arbitrary ι))
  have hQ_nn : 0 ≤ Q := quadNormSq_nonneg (PosSemidef.diagonal fun j ↦ (hw j).le) (g x)
  set D : Matrix ι ι ℝ := diagonal fun j ↦ Real.sqrt (w j)
  set d : EuclideanSpace ℝ ι := WithLp.toLp 2 (diagonal w *ᵥ (g x).ofLp)
  have hinner : ⟪g x, d⟫ = Q := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp [d, Q, quadNormSq_apply, star_trivial]
  have hquad_d : dotProduct d.ofLp (L *ᵥ d.ofLp) ≤ A * Q := by
    set z : ι → ℝ := D *ᵥ (g x).ofLp
    have hd_eq : d.ofLp = D *ᵥ z := by
      ext j
      simp only [d, z, D, mulVec_diagonal]
      calc w j * (g x).ofLp j
          = (Real.sqrt (w j) * Real.sqrt (w j)) * (g x).ofLp j := by
              rw [Real.mul_self_sqrt (hw j).le]
        _ = Real.sqrt (w j) * (Real.sqrt (w j) * (g x).ofLp j) := by ring
    have hsymm : D.IsSymm := isSymm_diagonal _
    have hlhs : dotProduct d.ofLp (L *ᵥ d.ofLp) = dotProduct z ((D * L * D) *ᵥ z) := by
      calc dotProduct d.ofLp (L *ᵥ d.ofLp)
          = dotProduct (D *ᵥ z) (L *ᵥ (D *ᵥ z)) := by rw [hd_eq]
        _ = dotProduct (z ᵥ* D) (L *ᵥ (D *ᵥ z)) := by rw [← vecMul_transpose, hsymm.eq]
        _ = dotProduct z (D *ᵥ (L *ᵥ (D *ᵥ z))) := (dotProduct_mulVec z D _).symm
        _ = dotProduct z ((D * L * D) *ᵥ z) := by rw [mulVec_mulVec, mulVec_mulVec]
    have hz : dotProduct z z = Q := by
      simp only [z, D, Q, quadNormSq_apply, mulVec_diagonal, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc Real.sqrt (w j) * (g x).ofLp j * (Real.sqrt (w j) * (g x).ofLp j)
          = (Real.sqrt (w j) * Real.sqrt (w j)) * ((g x).ofLp j * (g x).ofLp j) := by ring
        _ = (g x).ofLp j * (w j * (g x).ofLp j) := by
            rw [Real.mul_self_sqrt (hw j).le]; ring
    rw [hlhs, ← hz]
    exact hPSD.isHermitian.dotProduct_le_maxEigenvalue_mul z
  have hstep : ∀ α : ℝ, fStar ≤ f x - α * Q + (α ^ 2 / 2) * (A * Q) := by
    intro α
    have h1 := hf.apply_sub_sub_inner_le (x - α • d) x
    have hsub : (x - α • d) - x = -(α • d) := by abel
    rw [hsub] at h1
    have hin : ⟪g x, -(α • d)⟫ = -(α * Q) := by
      rw [inner_neg_right, inner_smul_right, hinner]
    have hqd : dotProduct (-(α • d)).ofLp (L *ᵥ (-(α • d)).ofLp) =
        α ^ 2 * dotProduct d.ofLp (L *ᵥ d.ofLp) := by
      have hvec : (-(α • d)).ofLp = (-α) • d.ofLp := by
        ext j
        simp
      rw [hvec, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      ring
    rw [hin, hqd] at h1
    have h2 : fStar ≤ f (x - α • d) := (isLowerBounded_iff.1 hlb) (x - α • d)
    have h3 : (1 / 2 : ℝ) * (α ^ 2 * dotProduct d.ofLp (L *ᵥ d.ofLp)) ≤
        (α ^ 2 / 2) * (A * Q) := by
      have hα2 : 0 ≤ α ^ 2 / 2 := by positivity
      calc (1 / 2 : ℝ) * (α ^ 2 * dotProduct d.ofLp (L *ᵥ d.ofLp))
          = (α ^ 2 / 2) * dotProduct d.ofLp (L *ᵥ d.ofLp) := by ring
        _ ≤ (α ^ 2 / 2) * (A * Q) := mul_le_mul_of_nonneg_left hquad_d hα2
    linarith
  rcases eq_or_lt_of_le hA_nn with hA0 | hApos
  · rcases eq_or_lt_of_le hQ_nn with hQ0 | hQpos
    · rw [← hQ0, ← hA0]
      simp
    · exfalso
      have hbad := hstep ((f x - fStar + 1) / Q)
      rw [← hA0, zero_mul, mul_zero, add_zero, div_mul_cancel₀ _ hQpos.ne'] at hbad
      linarith
  · have hopt := hstep (1 / A)
    have hsimp : -(1 / A * Q) + ((1 / A) ^ 2 / 2) * (A * Q) = -(Q / (2 * A)) := by
      field_simp [hApos.ne']
      ring
    have hdiv : Q / (2 * A) ≤ f x - fStar := by linarith
    have h2A : 0 < 2 * A := by linarith
    have hmul := (div_le_iff₀ h2A).1 hdiv
    linarith

/-- **Lemma 2 (`\label{lem:generalizedSmoothness}`, `example_paper.tex:271–278`)**:
for any positive diagonal weight matrix `W = Diag(w)` (`w_j > 0`), `L`-smooth `f`, and global
minimizer `xStar` of `f`, `‖∇f(x)‖_W^2 ≤ 2 λ_max(W^{1/2} L W^{1/2}) (f(x) - f(x*))`. -/
theorem lem_generalizedSmoothness {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsMatrixSmooth L f g)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    {w : ι → ℝ} (hw : ∀ j : ι, 0 < w j) (x : EuclideanSpace ℝ ι) :
    quadNormSq (diagonal w) (g x) ≤
      2 * (diagSqrt_mul_posSemidef hf.posSemidef w).isHermitian.maxEigenvalue * (f x - f xStar) :=
  lem_generalizedSmoothness_of_lowerBounded hf hmin.isLowerBounded hw x

/-- **Lemma 3 (`\label{lem:secondMoment}`, `example_paper.tex:280–286`, repaired squared norm)**:
for any unbiased sketch `C` with probability matrix `P`, `L`-smooth `f`, and lower bound `fStar`,
`𝔼[‖C ∇f(x)‖^2] = ‖∇f(x)‖_{P^{-1}}^2 ≤ 2 L_P (f(x) - f*)`. -/
theorem lem_secondMoment [IsProbabilityMeasure μ₀]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsMatrixSmooth L f g)
    {fStar : ℝ} (hlb : IsLowerBounded f fStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (x : EuclideanSpace ℝ ι) :
    ∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)‖ ^ 2 ∂μ₀ =
      quadNormSq S.invProbMatrix (g x) ∧
    quadNormSq S.invProbMatrix (g x) ≤
      2 * keySmoothnessConst L hf.posSemidef S * (f x - fStar) := by
  refine ⟨S.integral_norm_sq_sketchMatrix (g x), ?_⟩
  have hsqrt_eq : diagonal (fun j ↦ Real.sqrt (S.prob j)⁻¹) = S.invSqrtProbMatrix := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [UnbiasedCoordSketch.invSqrtProbMatrix_apply, Real.sqrt_inv]
    · simp [UnbiasedCoordSketch.invSqrtProbMatrix_apply, hij]
  have hlem2 := lem_generalizedSmoothness_of_lowerBounded hf hlb
    (fun j ↦ inv_pos.2 (S.prob_pos j)) x
  have hmax_eq :
      (diagSqrt_mul_posSemidef hf.posSemidef fun j ↦ (S.prob j)⁻¹).isHermitian.maxEigenvalue =
        keySmoothnessConst L hf.posSemidef S := by
    simp only [keySmoothnessConst_def, hsqrt_eq]
  rw [hmax_eq] at hlem2
  simpa only [UnbiasedCoordSketch.invProbMatrix_apply] using hlem2

/-- Corollary of Lemma 3 specialized to a global minimizer `xStar` of `f`. -/
theorem lem_secondMoment_of_isGlobalMin [IsProbabilityMeasure μ₀]
    {L : Matrix ι ι ℝ} {f : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hf : IsMatrixSmooth L f g)
    {xStar : EuclideanSpace ℝ ι} (hmin : IsGlobalMin f xStar)
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (x : EuclideanSpace ℝ ι) :
    ∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)‖ ^ 2 ∂μ₀ =
      quadNormSq S.invProbMatrix (g x) ∧
    quadNormSq S.invProbMatrix (g x) ≤
      2 * keySmoothnessConst L hf.posSemidef S * (f x - f xStar) :=
  lem_secondMoment hf hmin.isLowerBounded S x

/-- **Erratum counterexample for Lemma 3 (`example_paper.tex:284,760` in `arXiv:2306.03626v1`)**:
for `d = 1`, `f(x) = ‖x‖^2 / 2`, `g = id`, `L = I_1`, `P = I_1`, and `x = 2`, `f` is `L`-smooth
with global minimum `0` and lower bound `0`, and `𝔼[‖C ∇f(x)‖^2] = 4 ≠ 2 = ‖∇f(x)‖_{P^{-1}}`.
Thus Lemma 3 requires the squared norm `‖∇f(x)‖_{P^{-1}}^2` (as in Section D.1 line 933). -/
theorem lem_secondMoment_unsquared_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let L : Matrix (Fin 1) (Fin 1) ℝ := 1
    let S : UnbiasedCoordSketch (Fin 1) Unit (Measure.dirac ()) :=
      { activeSet := fun _ ↦ {0}
        prob := fun _ ↦ 1
        prob_pos := fun _ ↦ zero_lt_one
        measurableSet_mem := fun j ↦ by fin_cases j; simp
        prob_eq_measureReal := fun j ↦ by fin_cases j; simp }
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
    IsMatrixSmooth L f g ∧
      IsGlobalMin f 0 ∧
      IsLowerBounded f 0 ∧
      (∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)‖ ^ 2 ∂(Measure.dirac ())) = 4 ∧
      Real.sqrt (quadNormSq S.invProbMatrix (g x)) = 2 ∧
      (∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)‖ ^ 2 ∂(Measure.dirac ())) ≠
        Real.sqrt (quadNormSq S.invProbMatrix (g x)) := by
  intro f g L S x
  have hsmooth : IsMatrixSmooth L f g := by
    simpa [L, f, g] using
      (Optimization.isMatrixSmooth_of_hasLipschitzGrad
        (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))))
  have hmin : IsGlobalMin f 0 := by
    rw [isGlobalMin_iff]
    intro y _
    simp only [f, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have hlb : IsLowerBounded f 0 := by
    rw [isLowerBounded_iff]
    intro y
    simp only [f]
    exact div_nonneg (sq_nonneg _) (by norm_num)
  have h1 : (∫ ω, ‖WithLp.toLp 2 (S.sketchMatrix ω *ᵥ (g x).ofLp)‖ ^ 2 ∂(Measure.dirac ())) =
      4 := by
    rw [integral_dirac]
    simp only [S.sketchMatrix_def, UnbiasedCoordSketch.coeff_apply, mulVec_diagonal,
      EuclideanSpace.norm_sq_eq]
    simp [S, g, x]
    norm_num
  have h2 : Real.sqrt (quadNormSq S.invProbMatrix (g x)) = 2 := by
    have hq : quadNormSq S.invProbMatrix (g x) = 4 := by
      simp only [quadNormSq_apply, UnbiasedCoordSketch.invProbMatrix_apply, mulVec_diagonal,
        dotProduct]
      simp [S, g, x]
      norm_num
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [hq, h4, Real.sqrt_sq (by norm_num)]
  exact ⟨hsmooth, hmin, hlb, h1, h2, by linarith⟩

end KeyQuantityAndLemmas

/-! ### SkGD trajectory measurability and tower expectation step -/

section Trajectory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω₀ : Type*} [MeasurableSpace Ω₀]

/-- Measurability of the active-set projection `ω₀ ↦ S.activeSet ω₀` into discrete `Finset ι`. -/
theorem measurable_activeSet {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀) :
    Measurable S.activeSet := by
  intro s _
  have heq : S.activeSet ⁻¹' s = ⋃ A ∈ s, {ω : Ω₀ | S.activeSet ω = A} := by
    ext ω
    simp
  rw [heq]
  exact MeasurableSet.biUnion (Set.toFinite s).countable fun A _ ↦ S.measurableSet_activeSet_eq A

private theorem measurable_activeSetHistory {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    {t : ℕ} {α : Type*} [MeasurableSpace α] (f : Fin t → α → Ω₀)
    (hf : ∀ k : Fin t, Measurable (f k)) :
    Measurable fun a : α ↦ fun k : Fin t ↦ S.activeSet (f k a) :=
  Measurable.of_eval fun k ↦ (measurable_activeSet S).comp (hf k)

/-- Any observable `ψ (skgdIterate S g γ x₀ ω t)` is measurable on `ℕ → Ω₀`. -/
theorem measurable_comp_skgdIterate {μ₀ : Measure Ω₀} (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) (ψ : EuclideanSpace ℝ ι → ℝ) :
    Measurable fun ω : ℕ → Ω₀ ↦ ψ (skgdIterate S g γ x₀ ω t) := by
  have heq : (fun ω : ℕ → Ω₀ ↦ ψ (skgdIterate S g γ x₀ ω t)) =
      (fun h : Fin t → Finset ι ↦ ψ (skgdDiscreteIterate S g γ x₀ t h)) ∘
        fun ω : ℕ → Ω₀ ↦ fun k : Fin t ↦ S.activeSet (ω k.1) := by
    ext ω
    simp [skgdIterate_eq_skgdDiscreteIterate]
  rw [heq]
  exact (measurable_of_countable
    (fun h : Fin t → Finset ι ↦ ψ (skgdDiscreteIterate S g γ x₀ t h))).comp
    (measurable_activeSetHistory S (fun k : Fin t ↦ fun ω : ℕ → Ω₀ ↦ ω k.1)
      fun k ↦ measurable_pi_apply k.1)

/-- Any observable `ψ (skgdIterate S g γ x₀ ω t)` is integrable under `skgdTrajectoryMeasure μ₀`. -/
theorem integrable_comp_skgdIterate {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀)
    (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (γ : ℝ)
    (x₀ : EuclideanSpace ℝ ι) (t : ℕ) (ψ : EuclideanSpace ℝ ι → ℝ) :
    Integrable (fun ω : ℕ → Ω₀ ↦ ψ (skgdIterate S g γ x₀ ω t)) (skgdTrajectoryMeasure μ₀) := by
  have hfin : (Set.range fun h : Fin t → Finset ι ↦ ψ (skgdDiscreteIterate S g γ x₀ t h)).Finite :=
    Set.finite_range _
  obtain ⟨C, hC⟩ := hfin.bddAbove
  obtain ⟨c, hc⟩ := hfin.bddBelow
  refine Integrable.of_bound (measurable_comp_skgdIterate S g γ x₀ t ψ).aestronglyMeasurable
    (max |C| |c|) (Eventually.of_forall fun ω ↦ ?_)
  rw [skgdIterate_eq_skgdDiscreteIterate, Real.norm_eq_abs, abs_le]
  have hmem : ψ (skgdDiscreteIterate S g γ x₀ t (fun k : Fin t ↦ S.activeSet (ω k.1))) ∈
      Set.range fun h : Fin t → Finset ι ↦ ψ (skgdDiscreteIterate S g γ x₀ t h) := ⟨_, rfl⟩
  exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
    by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩

/-- **One-step conditional expectation tower lemma for i.i.d. SkGD sketches**:
for any `Φ : EuclideanSpace ℝ ι → Ω₀ → ℝ` that is measurable and integrable in its second
argument for every `x`, `𝔼[Φ(x^t, ω_t)] = 𝔼[∫ ω₀, Φ(x^t, ω₀) ∂μ₀]`. -/
theorem integral_skgd_step {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    (S : UnbiasedCoordSketch ι Ω₀ μ₀) (g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (γ : ℝ) (x₀ : EuclideanSpace ℝ ι) (t : ℕ)
    {Φ : EuclideanSpace ℝ ι → Ω₀ → ℝ}
    (hΦ_meas : ∀ x : EuclideanSpace ℝ ι, Measurable (Φ x))
    (hΦ_int : ∀ x : EuclideanSpace ℝ ι, Integrable (Φ x) μ₀) :
    ∫ ω, Φ (skgdIterate S g γ x₀ ω t) (ω t) ∂skgdTrajectoryMeasure μ₀ =
      ∫ ω, (∫ ω₀, Φ (skgdIterate S g γ x₀ ω t) ω₀ ∂μ₀) ∂skgdTrajectoryMeasure μ₀ := by
  let s_tp1 : Finset ℕ := Finset.range (t + 1)
  let s_t : Finset ℕ := Finset.range t
  let e_tp1 : Fin (t + 1) ≃ s_tp1 :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_range.2 k.2⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_range.1 k.2⟩
      left_inv := fun k ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  let e_t : Fin t ≃ s_t :=
    { toFun := fun k ↦ ⟨k.1, Finset.mem_range.2 k.2⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_range.1 k.2⟩
      left_inv := fun k ↦ by ext; rfl
      right_inv := fun k ↦ by ext; rfl }
  let F_disc : (Fin t → Finset ι) → Ω₀ → ℝ :=
    fun h ω₀ ↦ Φ (skgdDiscreteIterate S g γ x₀ t h) ω₀
  have hF_meas : Measurable (Function.uncurry F_disc) := by
    intro u hu
    have heq : Function.uncurry F_disc ⁻¹' u =
        ⋃ h : Fin t → Finset ι,
          {p : (Fin t → Finset ι) × Ω₀ | p.1 = h ∧ p.2 ∈ F_disc h ⁻¹' u} := by
      ext ⟨h, ω₀⟩
      simp [Function.uncurry]
    rw [heq]
    refine MeasurableSet.iUnion fun h ↦ ?_
    have hset : {p : (Fin t → Finset ι) × Ω₀ | p.1 = h ∧ p.2 ∈ F_disc h ⁻¹' u} =
        ({h} : Set (Fin t → Finset ι)) ×ˢ (F_disc h ⁻¹' u) := by
      ext ⟨h', ω₀⟩
      simp
    rw [hset]
    exact (measurableSet_singleton h).prod (hΦ_meas _ hu)
  have hhist_pi_meas : Measurable fun y' : Fin t → Ω₀ ↦ fun k : Fin t ↦ S.activeSet (y' k) :=
    measurable_activeSetHistory S (fun k : Fin t ↦ fun y' : Fin t → Ω₀ ↦ y' k)
      fun k ↦ measurable_pi_apply k
  have hprod_meas : Measurable fun p : Ω₀ × (Fin t → Ω₀) ↦
      F_disc (fun k : Fin t ↦ S.activeSet (p.2 k)) p.1 :=
    hF_meas.comp ((hhist_pi_meas.comp measurable_snd).prodMk measurable_fst)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ₀) (Fin.last t)
  have hint_prod : Integrable (fun p : Ω₀ × (Fin t → Ω₀) ↦
      F_disc (fun k : Fin t ↦ S.activeSet (p.2 k)) p.1)
      (μ₀.prod (Measure.pi fun _ : Fin t ↦ μ₀)) := by
    rw [integrable_prod_iff]
    · refine ⟨Eventually.of_forall fun ω₀ ↦ ?_, ?_⟩
      · have h_meas_y : Measurable fun y' : Fin t → Ω₀ ↦
            F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀ :=
          (measurable_of_countable fun h : Fin t → Finset ι ↦ F_disc h ω₀).comp hhist_pi_meas
        have hfin : (Set.range fun h : Fin t → Finset ι ↦ F_disc h ω₀).Finite := Set.finite_range _
        obtain ⟨C, hC⟩ := hfin.bddAbove
        obtain ⟨c, hc⟩ := hfin.bddBelow
        refine Integrable.of_bound h_meas_y.aestronglyMeasurable (max |C| |c|)
          (Eventually.of_forall fun y' ↦ ?_)
        rw [Real.norm_eq_abs, abs_le]
        have hmem : F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀ ∈
            Set.range fun h : Fin t → Finset ι ↦ F_disc h ω₀ := ⟨_, rfl⟩
        exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
          by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩
      · have h_bound : ∀ ω₀ : Ω₀,
            ∫ y' : Fin t → Ω₀, ‖F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀‖
              ∂Measure.pi (fun _ : Fin t ↦ μ₀) ≤
            ∑ h : Fin t → Finset ι, ‖F_disc h ω₀‖ := by
          intro ω₀
          have h_meas_y : Measurable fun y' : Fin t → Ω₀ ↦
              ‖F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀‖ :=
            ((measurable_of_countable fun h : Fin t → Finset ι ↦ F_disc h ω₀).comp
              hhist_pi_meas).norm
          have hfin : (Set.range fun h : Fin t → Finset ι ↦ ‖F_disc h ω₀‖).Finite :=
            Set.finite_range _
          obtain ⟨C, hC⟩ := hfin.bddAbove
          have hint_n : Integrable (fun y' : Fin t → Ω₀ ↦
              ‖F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀‖)
              (Measure.pi fun _ : Fin t ↦ μ₀) :=
            Integrable.of_bound h_meas_y.aestronglyMeasurable (max C 0)
              (Eventually.of_forall fun y' ↦ by
                rw [Real.norm_of_nonneg (norm_nonneg _)]
                exact (hC ⟨_, rfl⟩).trans (le_max_left C 0))
          calc ∫ y' : Fin t → Ω₀, ‖F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀‖
                ∂Measure.pi (fun _ : Fin t ↦ μ₀)
              ≤ ∫ _ : Fin t → Ω₀, ∑ h : Fin t → Finset ι, ‖F_disc h ω₀‖
                  ∂Measure.pi (fun _ : Fin t ↦ μ₀) := by
                refine integral_mono hint_n (integrable_const _) fun y' ↦ ?_
                exact Finset.single_le_sum (fun h _ ↦ norm_nonneg (F_disc h ω₀)) (Finset.mem_univ _)
            _ = ∑ h : Fin t → Finset ι, ‖F_disc h ω₀‖ := by simp
        have h_sum_int : Integrable (fun ω₀ : Ω₀ ↦ ∑ h : Fin t → Finset ι, ‖F_disc h ω₀‖) μ₀ := by
          generalize hs : (Finset.univ : Finset (Fin t → Finset ι)) = s
          clear hs
          induction s using Finset.induction_on with
          | empty => simp
          | insert h s hnot ih =>
              simp only [Finset.sum_insert hnot]
              exact (hΦ_int (skgdDiscreteIterate S g γ x₀ t h)).norm.add ih
        have h_meas_outer : AEStronglyMeasurable
            (fun ω₀ : Ω₀ ↦ ∫ y' : Fin t → Ω₀, ‖F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀‖
              ∂Measure.pi (fun _ : Fin t ↦ μ₀)) μ₀ :=
          (hprod_meas.stronglyMeasurable.norm.integral_prod_right').aestronglyMeasurable
        exact h_sum_int.mono' h_meas_outer (Eventually.of_forall fun ω₀ ↦ by
          rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
          exact h_bound ω₀)
    · exact hprod_meas.aestronglyMeasurable
  have heq_pi : (fun y : Fin (t + 1) → Ω₀ ↦
      F_disc (fun k : Fin t ↦ S.activeSet (y k.castSucc)) (y (Fin.last t))) =
      fun y : Fin (t + 1) → Ω₀ ↦
        (fun p : Ω₀ × (Fin t → Ω₀) ↦ F_disc (fun k : Fin t ↦ S.activeSet (p.2 k)) p.1)
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ω₀) (Fin.last t) y) := by
    ext y
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth,
      Fin.succAbove_last]
  have hint_pi : Integrable (fun y : Fin (t + 1) → Ω₀ ↦
      F_disc (fun k : Fin t ↦ S.activeSet (y k.castSucc)) (y (Fin.last t)))
      (Measure.pi fun _ : Fin (t + 1) ↦ μ₀) := by
    rw [heq_pi]
    have emb :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ Ω₀) (Fin.last t)).measurableEmbedding
    exact (hmp.integrable_comp_emb emb).2 hint_prod
  have hlhs : ∫ ω, Φ (skgdIterate S g γ x₀ ω t) (ω t) ∂skgdTrajectoryMeasure μ₀ =
      ∫ y : Fin (t + 1) → Ω₀,
        F_disc (fun k : Fin t ↦ S.activeSet (y k.castSucc)) (y (Fin.last t))
        ∂Measure.pi (fun _ : Fin (t + 1) ↦ μ₀) := by
    let G_tp1 : (Π _ : s_tp1, Ω₀) → ℝ := fun z ↦
      F_disc (fun k : Fin t ↦ S.activeSet (z (e_tp1 k.castSucc))) (z (e_tp1 (Fin.last t)))
    have hG_int : Integrable G_tp1 (Measure.pi fun _ : s_tp1 ↦ μ₀) := by
      have h_comp : G_tp1 ∘ MeasurableEquiv.piCongrLeft (fun _ ↦ Ω₀) e_tp1 =
          fun y : Fin (t + 1) → Ω₀ ↦
            F_disc (fun k : Fin t ↦ S.activeSet (y k.castSucc)) (y (Fin.last t)) := by
        ext y
        simp [G_tp1, MeasurableEquiv.piCongrLeft]
      have hmp2 := measurePreserving_piCongrLeft (fun _ : s_tp1 ↦ μ₀) e_tp1
      exact (hmp2.integrable_comp_emb
        (MeasurableEquiv.piCongrLeft (fun _ ↦ Ω₀) e_tp1).measurableEmbedding).1
        (h_comp ▸ hint_pi)
    have h_res : (fun ω : ℕ → Ω₀ ↦ Φ (skgdIterate S g γ x₀ ω t) (ω t)) =
        fun ω ↦ G_tp1 (s_tp1.restrict ω) := by
      ext ω
      simp only [skgdIterate_eq_skgdDiscreteIterate, G_tp1, F_disc, s_tp1, e_tp1, Finset.restrict,
        Fin.last]
      rfl
    rw [h_res, skgdTrajectoryMeasure_def,
      integral_restrict_infinitePi _ hG_int.aestronglyMeasurable]
    have hmp2 := measurePreserving_piCongrLeft (fun _ : s_tp1 ↦ μ₀) e_tp1
    rw [← hmp2.integral_comp']
    rfl
  have hrhs : ∫ ω, (∫ ω₀, Φ (skgdIterate S g γ x₀ ω t) ω₀ ∂μ₀) ∂skgdTrajectoryMeasure μ₀ =
      ∫ y' : Fin t → Ω₀, (∫ ω₀, F_disc (fun k : Fin t ↦ S.activeSet (y' k)) ω₀ ∂μ₀)
        ∂Measure.pi (fun _ : Fin t ↦ μ₀) := by
    let H_t : (Π _ : s_t, Ω₀) → ℝ := fun z ↦
      ∫ ω₀, F_disc (fun k : Fin t ↦ S.activeSet (z (e_t k))) ω₀ ∂μ₀
    have hH_meas : Measurable H_t :=
      (measurable_of_countable fun h : Fin t → Finset ι ↦ ∫ ω₀, F_disc h ω₀ ∂μ₀).comp
        (measurable_activeSetHistory S (fun k : Fin t ↦ fun z : Π _ : s_t, Ω₀ ↦ z (e_t k))
          fun k ↦ measurable_pi_apply (e_t k))
    have hH_int : Integrable H_t (Measure.pi fun _ : s_t ↦ μ₀) := by
      have hfin : (Set.range fun h : Fin t → Finset ι ↦ ∫ ω₀, F_disc h ω₀ ∂μ₀).Finite :=
        Set.finite_range _
      obtain ⟨C, hC⟩ := hfin.bddAbove
      obtain ⟨c, hc⟩ := hfin.bddBelow
      refine Integrable.of_bound hH_meas.aestronglyMeasurable (max |C| |c|)
        (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      have hmem : H_t z ∈ Set.range fun h : Fin t → Finset ι ↦ ∫ ω₀, F_disc h ω₀ ∂μ₀ := ⟨_, rfl⟩
      exact ⟨by linarith [hc hmem, neg_abs_le c, le_max_right |C| |c|],
        by linarith [hC hmem, le_abs_self C, le_max_left |C| |c|]⟩
    have h_res : (fun ω : ℕ → Ω₀ ↦ ∫ ω₀, Φ (skgdIterate S g γ x₀ ω t) ω₀ ∂μ₀) =
        fun ω ↦ H_t (s_t.restrict ω) := by
      ext ω
      simp only [skgdIterate_eq_skgdDiscreteIterate, H_t, F_disc, s_t, e_t, Finset.restrict]
      rfl
    rw [h_res, skgdTrajectoryMeasure_def,
      integral_restrict_infinitePi _ hH_int.aestronglyMeasurable]
    have hmp2 := measurePreserving_piCongrLeft (fun _ : s_t ↦ μ₀) e_t
    rw [← hmp2.integral_comp']
    rfl
  rw [hlhs, hrhs, heq_pi,
    hmp.integral_comp' (g := fun p : Ω₀ × (Fin t → Ω₀) ↦
      F_disc (fun k : Fin t ↦ S.activeSet (p.2 k)) p.1),
    integral_prod_symm _ hint_prod]

end Trajectory

end Papers.arxiv_2306_03626

end

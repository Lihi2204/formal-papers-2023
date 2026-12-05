module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clara Leparoux, Riccardo Bonalli, Bruno
   Hérissé, Frédéric Jean, "Statistical Linearization for Robust Motion Planning",
   arXiv:2303.01288 (v1), https://arxiv.org/abs/2303.01288. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01288.StatLin

import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Error Integral Identities for Statistical Linearization

This module formalizes under standard Lean axioms the standing assumptions and moment difference
integral equations from Section 3.1 (`\label{se:justification}`) of `arXiv:2303.01288v1`:

1. **Assumption 1 (`\label{assu:estimate}`)**:
   Uniform-in-state spatial derivative bound `IsUniformDerivativeBounded`
   (`‖spatialJacobian f x u‖ ≤ φ ‖u‖` for a continuous function `φ : ℝ → ℝ` nonnegative on
   `[0, ∞)` and state-independent dispersion `g x u = G u`).
2. **Integrability & Mean Difference Equation (63)**:
   Bochner integrability of expected drift (`integrableOn_drift_expectation`), centered cross-moment
   drift integrability (`integrableOn_drift_centered`), and the mean difference integral identity
   `trueMean_sub_eq`.
3. **Covariance Difference Equation (81)**:
   Construction of the centered vector Itô process `X_t - \bm{m}(t)` and derivation of the exact
   covariance difference integral equation `trueCov_sub_eq_of_stateIndependent_dispersion` under
   state-independent dispersion `g x u = G u`, together with integrability of `G(u) G(u)ᵀ`.

## Main declarations

* `Papers.«arxiv-2303.01288».IsUniformDerivativeBounded`,
  `Papers.«arxiv-2303.01288».isUniformDerivativeBounded_def`,
  `Papers.«arxiv-2303.01288».isUniformDerivativeBounded_iff`
* `Papers.«arxiv-2303.01288».integrableOn_drift_expectation`,
  `Papers.«arxiv-2303.01288».integrableOn_drift_centered`,
  `Papers.«arxiv-2303.01288».integrableOn_dispersion_gram`
* `Papers.«arxiv-2303.01288».trueMean_sub_eq`
* `Papers.«arxiv-2303.01288».trueCov_sub_eq_of_stateIndependent_dispersion`

## Source correspondence

`arXiv:2303.01288v1`, Section 3.1 (`Justification.tex`):
* Assumption 1 (`\label{assu:estimate}`): `IsUniformDerivativeBounded`.
* Equations (63) & (81): `trueMean_sub_eq`, `trueCov_sub_eq_of_stateIndependent_dispersion`.

-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2303_01288

/-! ### 1. Private Integral, Grönwall, and Mean-Value Helpers -/

private lemma setIntegral_Ioc_coe_nnvolume {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (t : ℝ≥0) :
    ∫ s in Set.Ioc 0 t, g (s : ℝ) ∂nnvolume = ∫ r in (0 : ℝ)..(t : ℝ), g r := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (t : ℝ) = Set.Ioc 0 t := by
    ext s; simp [Set.mem_Ioc]
  rw [intervalIntegral.integral_of_le t.coe_nonneg, ← hpre,
    ← NNReal.isClosedEmbedding_coe.measurableEmbedding.setIntegral_map g (Set.Ioc 0 (t : ℝ)),
    map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (t : ℝ)) ↦ hr.1.le]

private lemma integrableOn_Icc_iff_integrable_timeMeasure {E : Type*}
    [NormedAddCommGroup E] {g : ℝ → E} (T : ℝ≥0) :
    IntegrableOn g (Set.Icc (0 : ℝ) (T : ℝ)) volume ↔
      Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := by
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
    ext s; simp [Set.mem_Ioc]
  have hmap : (nnvolume.map ((↑) : ℝ≥0 → ℝ)).restrict (Set.Ioc (0 : ℝ) (T : ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_eq_left.mpr fun r (hr : r ∈ Set.Ioc (0 : ℝ) (T : ℝ)) ↦ hr.1.le]
  rw [IntegrableOn, ← Measure.restrict_congr_set Ioc_ae_eq_Icc, ← hmap, ← IntegrableOn,
    NNReal.isClosedEmbedding_coe.measurableEmbedding.integrableOn_map_iff,
    IntegrableOn, hpre, ← timeMeasure_eq_nnvolume_restrict, Function.comp_def]

private def euclideanCoordCLM {n : ℕ} (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearEquiv.toContinuousLinearMap

private lemma euclideanCoordCLM_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    euclideanCoordCLM i x = x.ofLp i := rfl

private lemma abs_ofLp_le_norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : (x.ofLp i) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using
      Finset.single_le_sum (f := fun j : Fin n ↦ (x.ofLp j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq

private lemma integrable_euclidean_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {n : ℕ} {f : α → EuclideanSpace ℝ (Fin n)} :
    Integrable f μ ↔ ∀ i : Fin n, Integrable (fun x ↦ (f x).ofLp i) μ := by
  constructor
  · intro hf i
    exact (euclideanCoordCLM i).integrable_comp hf
  · intro hf
    have hrew : f = fun x ↦ ∑ i : Fin n, (f x).ofLp i • EuclideanSpace.single i 1 := by
      ext x j
      simp [PiLp.ofLp_single, Pi.single_apply]
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).smul_const _

private lemma abs_apply_le_l2_opNorm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    |M i j| ≤ ‖M‖ := by
  let ej : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single j 1
  have hej : ‖ej‖ ≤ 1 := by
    rw [PiLp.norm_single]; norm_num
  have hmul : ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ ≤ ‖M‖ * ‖ej‖ :=
    M.l2_opNorm_mulVec ej
  have hcoord : |M i j| ≤ ‖(EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)‖ := by
    have h1 := abs_ofLp_le_norm ((EuclideanSpace.equiv (Fin m) ℝ).symm (M *ᵥ ej.ofLp)) i
    simpa [ej, PiLp.ofLp_single, Matrix.mulVec_single_one] using h1
  exact hcoord.trans (hmul.trans (mul_le_of_le_one_right (norm_nonneg M) hej))

private def matrixEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 (fun M ↦ by
      change |M i j| ≤ 1 * ‖M‖
      rw [one_mul]
      exact abs_apply_le_l2_opNorm M i j)

private lemma matrixEntryCLM_apply {m n : ℕ} (i : Fin m) (j : Fin n)
    (M : Matrix (Fin m) (Fin n) ℝ) :
    matrixEntryCLM i j M = M i j := rfl

private lemma integrable_matrix_iff {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}
    {m n : ℕ} {F : α → Matrix (Fin m) (Fin n) ℝ} :
    Integrable F μ ↔ ∀ i : Fin m, ∀ j : Fin n, Integrable (fun x ↦ F x i j) μ := by
  constructor
  · intro hF i j
    exact (matrixEntryCLM i j).integrable_comp hF
  · intro hF
    have hrew : F = fun x ↦ ∑ i : Fin m, ∑ j : Fin n,
        F x i j • Matrix.single i j (1 : ℝ) := by
      ext x r c
      conv_lhs => rw [Matrix.matrix_eq_sum_single (F x)]
      simp
    rw [hrew]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ (hF i j).smul_const _

private lemma matrix_intervalIntegral_apply {m n : ℕ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℝ} {a b : ℝ}
    (hF : IntervalIntegrable F volume a b) (i : Fin m) (j : Fin n) :
    (∫ s in a..b, F s) i j = ∫ s in a..b, F s i j := by
  simpa only [matrixEntryCLM_apply] using
    ((matrixEntryCLM i j).intervalIntegral_comp_comm hF).symm

/-! ### 2. Assumption 1 (`\label{assu:estimate}`), Equations (63) & (81), and Moment Bounds -/

/-- Assumption 1 (`\label{assu:estimate}`): uniform-in-state spatial derivative bound
`‖spatialJacobian f x u‖ ≤ φ ‖u‖` for a continuous function `φ : ℝ → ℝ` nonnegative on `[0, ∞)`,
together with state-independent dispersion `g x u = G u`. -/
def IsUniformDerivativeBounded {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (φ : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ) : Prop :=
  Continuous φ ∧ (∀ r : ℝ, 0 ≤ r → 0 ≤ φ r) ∧
    (∀ x, ∀ u ∈ U, DifferentiableAt ℝ (fun y ↦ f y u) x) ∧
    (∀ x, ∀ u ∈ U, ‖spatialJacobian f x u‖ ≤ φ ‖u‖) ∧
    (∀ x, ∀ u ∈ U, g x u = G u)

/-- Definitional unfolding of `IsUniformDerivativeBounded`. -/
theorem isUniformDerivativeBounded_def {n k d : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ)
    (U : Set (EuclideanSpace ℝ (Fin k)))
    (φ : ℝ → ℝ) (G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ) :
    IsUniformDerivativeBounded f g U φ G =
      (Continuous φ ∧ (∀ r : ℝ, 0 ≤ r → 0 ≤ φ r) ∧
        (∀ x, ∀ u ∈ U, DifferentiableAt ℝ (fun y ↦ f y u) x) ∧
        (∀ x, ∀ u ∈ U, ‖spatialJacobian f x u‖ ≤ φ ‖u‖) ∧
        (∀ x, ∀ u ∈ U, g x u = G u)) := rfl

/-- Characterization of `IsUniformDerivativeBounded`. -/
@[simp, grind =]
theorem isUniformDerivativeBounded_iff {n k d : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {φ : ℝ → ℝ} {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ} :
    IsUniformDerivativeBounded f g U φ G ↔
      Continuous φ ∧ (∀ r : ℝ, 0 ≤ r → 0 ≤ φ r) ∧
        (∀ x, ∀ u ∈ U, DifferentiableAt ℝ (fun y ↦ f y u) x) ∧
        (∀ x, ∀ u ∈ U, ‖spatialJacobian f x u‖ ≤ φ ‖u‖) ∧
        (∀ x, ∀ u ∈ U, g x u = G u) := Iff.rfl

private lemma quasiMeasurePreserving_coe_timeMeasure (T : ℝ≥0) :
    QuasiMeasurePreserving ((↑) : ℝ≥0 → ℝ) (timeMeasure T)
      (volume.restrict (Set.Icc (0 : ℝ) (T : ℝ))) := by
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) =
      volume.restrict (Set.Ioc (0 : ℝ) (T : ℝ)) := by
    have hsub : Set.Ioc (0 : ℝ) (T : ℝ) ⊆ Set.Ici (0 : ℝ) := fun r hr ↦ hr.1.le
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, Set.inter_eq_right.mpr hsub]
  refine (NNReal.continuous_coe.measurable.quasiMeasurePreserving (timeMeasure T)).mono_right ?_
  rw [hmap]
  exact (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl).absolutelyContinuous

/-- Expected drift `s ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s))` is Bochner integrable
on `[0, tf]` for any controlled SDE solution `X`. -/
theorem integrableOn_drift_expectation {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n k d : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    IntegrableOn (fun s ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)))
      (Set.Icc 0 tf) volume := by
  let T : ℝ≥0 := tf.toNNReal
  have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
  have htm_int : Integrable (fun s : ℝ≥0 ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s ω))
      (timeMeasure T) := by
    refine integrable_euclidean_iff.mpr fun i ↦ ?_
    have hi_int :=
      (((hX.isVectorMultiItoProcess.coord i).brownianIntegrable_drift.memLp_timeMeasure
        T).integrable one_le_two).integral_prod_left
    simpa only [ofLp_meanVec, Function.uncurry_apply_pair] using hi_int
  have hcl_real : IntegrableOn
      (fun s ↦ meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω))
      (Set.Icc 0 tf) volume := by
    have htm_coe : Integrable (fun s : ℝ≥0 ↦
        meanVec P (fun ω ↦ clampedDrift f u tf X (s : ℝ).toNNReal ω)) (timeMeasure T) := by
      simpa only [Real.toNNReal_coe] using htm_int
    have hsub := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
        meanVec P (fun ω ↦ clampedDrift f u tf X s.toNNReal ω)) T).mpr htm_coe
    rwa [hT_coe] at hsub
  refine hcl_real.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
  have hs_le : (s.toNNReal : ℝ) ≤ tf := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
  refine meanVec_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only
  rw [clampedDrift_apply_of_le f u X hs_le ω, Real.coe_toNNReal s hs.1]

/-- **Equation (63)** (mean difference integral identity): if `X` solves the controlled SDE with
initial state `x₀` and `(m, P)` solves the statistical linearization from `(meanVec P x₀, P₀)`, then
for all `t ∈ [0, tf]`,
$$\bm{m}(t) - m(t) = \int_0^t \bigl(\mathbb{E}_P[f(x_s, u(s))] - f(m(s), u(s))\bigr)\,ds.$$ -/
theorem trueMean_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {P₀ : Matrix (Fin n) (Fin n) ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) P₀ m Plin)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    trueMean P X t - m t =
      ∫ s in (0 : ℝ)..t,
        (meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)) - f (m s) (u s)) := by
  have hm_eq := hX.trueMean_eq hW_cont ht
  have hdet_eq := hmP.isDetTrajectory.eq_add_integral ht
  have hsub_set : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
  have hi1 : IntervalIntegrable (fun s ↦ meanVec P (fun ω ↦ f (X s.toNNReal ω) (u s)))
      volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_drift_expectation hX).mono_set hsub_set)
  have hi2 : IntervalIntegrable (fun s ↦ f (m s) (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hmP.isDetTrajectory.integrableOn.mono_set hsub_set)
  rw [hm_eq, hdet_eq, intervalIntegral.integral_sub hi1 hi2]
  abel

private lemma ae_memLp_clampedDrift_timeMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n k d : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) (T : ℝ≥0) :
    ∀ᵐ s ∂(timeMeasure T), MemLp (fun ω ↦ clampedDrift f u tf X s ω) 2 P := by
  have h_nn (i : Fin n) : ∀ᵐ s ∂(timeMeasure T),
      MemLp (fun ω ↦ (clampedDrift f u tf X s ω).ofLp i) 2 P := by
    have hbi := (hX.isVectorMultiItoProcess.coord i).brownianIntegrable_drift
    have hlp := hbi.memLp_timeMeasure T
    filter_upwards [hlp.integrable_sq.prod_right_ae,
      (hlp.integrable one_le_two).prod_right_ae] with s hs1 hs2
    exact (memLp_two_iff_integrable_sq hs2.aestronglyMeasurable).mpr hs1
  filter_upwards [ae_all_iff.mpr h_nn] with s hs
  exact ProbabilityTheory.memLp_two_euclidean_iff.mpr hs

/-- Centered drift-state cross-moments are Bochner integrable on `[0, tf]` for any controlled
SDE solution `X`. -/
theorem integrableOn_drift_centered {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {n k d : ℕ} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω)) :
    IntegrableOn
      (fun s ↦ ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
          (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
          (fun ω ↦ f (X s.toNNReal ω) (u s)))
      (Set.Icc 0 tf) volume := by
  let T : ℝ≥0 := tf.toNNReal
  have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
  have hm_cont := hX.continuous_trueMean hW_cont
  have hm_prod (r c : Fin n) : Integrable (fun p : ℝ≥0 × Ω ↦
      (clampedDrift f u tf X p.1 p.2).ofLp r *
        (X p.1 p.2 - meanVec P (X p.1)).ofLp c) ((timeMeasure T).prod P) := by
    have hdr := ((hX.isVectorMultiItoProcess.coord r).brownianIntegrable_drift.memLp_timeMeasure T)
    have hX_c := (hX.isVectorMultiItoProcess.coord c).memLp_timeMeasure hW_cont T
    have hm_c : MemLp (fun p : ℝ≥0 × Ω ↦ (meanVec P (X p.1)).ofLp c) 2
        ((timeMeasure T).prod P) := by
      have hcont_c : Continuous (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp c) := by
        have hfn : (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp c) =
            fun s : ℝ≥0 ↦ euclideanCoordCLM c (trueMean P X (s : ℝ)) := by
          ext s; simp [euclideanCoordCLM_apply, trueMean_def, Real.toNNReal_coe]
        rw [hfn]
        exact (euclideanCoordCLM c).continuous.comp (hm_cont.comp NNReal.continuous_coe)
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hcont_c.norm.continuousOn).bddAbove
      have hmeas_c : AEStronglyMeasurable (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp c)
          (timeMeasure T) := hcont_c.measurable.aestronglyMeasurable
      have hlp_s : MemLp (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp c) 2 (timeMeasure T) := by
        refine MemLp.of_bound hmeas_c (max M 0) ?_
        rw [timeMeasure_eq_nnvolume_restrict]
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hM ⟨s, ⟨hs.1.le, hs.2⟩, rfl⟩).trans (le_max_left M 0)
      exact hlp_s.comp_fst P
    exact hdr.integrable_mul (hX_c.sub hm_c)
  refine integrable_matrix_iff.mpr fun r c ↦ ?_
  have h1 : IntegrableOn (fun s ↦
      ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
        (fun ω ↦ X s.toNNReal ω - trueMean P X s) r c) (Set.Icc 0 tf) volume := by
    have htm := (hm_prod r c).integral_prod_left
    have hcoe : Integrable (fun s : ℝ≥0 ↦ ∫ ω, (clampedDrift f u tf X (s : ℝ).toNNReal ω).ofLp r *
        (X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ)).ofLp c ∂P) (timeMeasure T) := by
      simpa only [Real.toNNReal_coe, trueMean_def] using htm
    have hr := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
        ∫ ω, (clampedDrift f u tf X s.toNNReal ω).ofLp r *
          (X s.toNNReal ω - trueMean P X s).ofLp c ∂P) T).mpr hcoe
    rw [hT_coe] at hr
    refine hr.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hs_le : (s.toNNReal : ℝ) ≤ tf := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
    simp only [ProbabilityTheory.vecCrossMoment_apply]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [clampedDrift_apply_of_le f u X hs_le ω, Real.coe_toNNReal s hs.1]
  have h2 : IntegrableOn (fun s ↦
      ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
        (fun ω ↦ f (X s.toNNReal ω) (u s)) r c) (Set.Icc 0 tf) volume := by
    have htm := (hm_prod c r).integral_prod_left
    have hcoe : Integrable (fun s : ℝ≥0 ↦ ∫ ω, (clampedDrift f u tf X (s : ℝ).toNNReal ω).ofLp c *
        (X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ)).ofLp r ∂P) (timeMeasure T) := by
      simpa only [Real.toNNReal_coe, trueMean_def] using htm
    have hr := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
        ∫ ω, (clampedDrift f u tf X s.toNNReal ω).ofLp c *
          (X s.toNNReal ω - trueMean P X s).ofLp r ∂P) T).mpr hcoe
    rw [hT_coe] at hr
    refine hr.congr_fun (fun s hs ↦ ?_) measurableSet_Icc
    have hs_le : (s.toNNReal : ℝ) ≤ tf := by rw [Real.coe_toNNReal s hs.1]; exact hs.2
    simp only [ProbabilityTheory.vecCrossMoment_apply]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only
    rw [clampedDrift_apply_of_le f u X hs_le ω, Real.coe_toNNReal s hs.1, mul_comm]
  exact h1.add h2

private lemma vecCrossMoment_sub_mean_right {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    ProbabilityTheory.vecCrossMoment P (fun ω ↦ X ω - meanVec P X)
        (fun ω ↦ Z ω - meanVec P Z) =
      ProbabilityTheory.vecCrossMoment P (fun ω ↦ X ω - meanVec P X) Z := by
  have hXc := ProbabilityTheory.memLp_two_euclidean_iff.mp (memLp_sub_meanVec hX)
  have hZc := ProbabilityTheory.memLp_two_euclidean_iff.mp hZ
  ext r c
  have h0 : ∫ ω, (X ω - meanVec P X).ofLp r ∂P = 0 := by
    have hrew : (fun ω ↦ (X ω - meanVec P X).ofLp r) =
        fun ω ↦ (X ω).ofLp r - (meanVec P X).ofLp r := by ext ω; simp
    have hXi : Integrable (fun ω ↦ (X ω).ofLp r) P :=
      (euclideanCoordCLM r).integrable_comp (hX.integrable one_le_two)
    rw [hrew, integral_sub hXi (integrable_const _),
      integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul, ofLp_meanVec, sub_self]
  have h1 : Integrable (fun ω ↦ (X ω - meanVec P X).ofLp r * (Z ω).ofLp c) P :=
    (hXc r).integrable_mul (hZc c)
  have h2 : Integrable (fun ω ↦ (X ω - meanVec P X).ofLp r * (meanVec P Z).ofLp c) P :=
    ((hXc r).integrable one_le_two).mul_const _
  simp only [ProbabilityTheory.vecCrossMoment_apply, WithLp.ofLp_sub, Pi.sub_apply]
  have hrew : (fun ω ↦ ((X ω).ofLp r - (meanVec P X).ofLp r) *
        ((Z ω).ofLp c - (meanVec P Z).ofLp c)) =
      fun ω ↦ (X ω - meanVec P X).ofLp r * (Z ω).ofLp c -
        (X ω - meanVec P X).ofLp r * (meanVec P Z).ofLp c := by
    ext ω; simp only [WithLp.ofLp_sub, Pi.sub_apply]; ring
  rw [hrew, integral_sub h1 h2, integral_mul_const]
  have h0' : ∫ ω, (X ω - meanVec P X).ofLp r ∂P = 0 := h0
  rw [h0', zero_mul, sub_zero]
  simp only [WithLp.ofLp_sub, Pi.sub_apply]

private lemma vecCrossMoment_sub_mean_left {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X Z : Ω → EuclideanSpace ℝ (Fin n)} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P) :
    ProbabilityTheory.vecCrossMoment P (fun ω ↦ Z ω - meanVec P Z)
        (fun ω ↦ X ω - meanVec P X) =
      ProbabilityTheory.vecCrossMoment P Z (fun ω ↦ X ω - meanVec P X) := by
  rw [← ProbabilityTheory.vecCrossMoment_transpose P (fun ω ↦ X ω - meanVec P X)
      (fun ω ↦ Z ω - meanVec P Z),
    vecCrossMoment_sub_mean_right hX hZ,
    ProbabilityTheory.vecCrossMoment_transpose]

/-- Under state-independent dispersion `g x u = G u`, the Gram matrix curve
`s ↦ G (u s) * (G (u s))ᵀ` is Bochner integrable on `[0, tf]`. -/
theorem integrableOn_dispersion_gram {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (hg : ∀ x, ∀ u ∈ U, g x u = G u)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X) :
    IntegrableOn (fun s ↦ G (u s) * (G (u s))ᵀ) (Set.Icc 0 tf) volume := by
  let T : ℝ≥0 := tf.toNNReal
  have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
  refine integrable_matrix_iff.mpr fun r c ↦ ?_
  have hG_j (j : Fin d) : IntegrableOn (fun s : ℝ ↦ G (u s) r j * G (u s) c j)
      (Set.Icc 0 tf) volume := by
    have hmat_prod : Integrable (fun p : ℝ≥0 × Ω ↦
        (clampedDispersion g u tf X j p.1 p.2).ofLp r *
        (clampedDispersion g u tf X j p.1 p.2).ofLp c) ((timeMeasure T).prod P) :=
      (((hX.isVectorMultiItoProcess.coord r).brownianIntegrable_diff j).memLp_timeMeasure
        T).integrable_mul
        (((hX.isVectorMultiItoProcess.coord c).brownianIntegrable_diff j).memLp_timeMeasure T)
    have hm := hmat_prod.integral_prod_left
    have hm_real : IntegrableOn (fun s : ℝ ↦
        ∫ ω, (clampedDispersion g u tf X j s.toNNReal ω).ofLp r *
          (clampedDispersion g u tf X j s.toNNReal ω).ofLp c ∂P) (Set.Icc 0 tf) volume := by
      have hm_coe : Integrable (fun s : ℝ≥0 ↦
          ∫ ω, (clampedDispersion g u tf X j (s : ℝ).toNNReal ω).ofLp r *
            (clampedDispersion g u tf X j (s : ℝ).toNNReal ω).ofLp c ∂P)
          (timeMeasure T) := by
        simpa only [Real.toNNReal_coe] using hm
      have hr := (integrableOn_Icc_iff_integrable_timeMeasure (g := fun s : ℝ ↦
          ∫ ω, (clampedDispersion g u tf X j s.toNNReal ω).ofLp r *
            (clampedDispersion g u tf X j s.toNNReal ω).ofLp c ∂P) T).mpr hm_coe
      rwa [hT_coe] at hr
    refine hm_real.congr ?_
    filter_upwards [hu.ae_mem, ae_restrict_mem measurableSet_Icc] with s hs_mem hs_Icc
    have hs_le : (s.toNNReal : ℝ) ≤ tf := by rw [Real.coe_toNNReal s hs_Icc.1]; exact hs_Icc.2
    have hω_eq (ω : Ω) :
        (clampedDispersion g u tf X j s.toNNReal ω).ofLp r *
          (clampedDispersion g u tf X j s.toNNReal ω).ofLp c =
        G (u s) r j * G (u s) c j := by
      rw [clampedDispersion_apply_of_le g u X j hs_le ω r,
        clampedDispersion_apply_of_le g u X j hs_le ω c, Real.coe_toNNReal s hs_Icc.1,
        hg (X s.toNNReal ω) (u s) hs_mem]
    simp_rw [hω_eq, integral_const, smul_eq_mul, Measure.real, measure_univ,
      ENNReal.toReal_one, one_mul]
  have hrew : (fun s : ℝ ↦ (G (u s) * (G (u s))ᵀ) r c) =
      fun s ↦ ∑ j : Fin d, G (u s) r j * G (u s) c j := by
    ext s; simp [Matrix.mul_apply, Matrix.transpose_apply]
  rw [hrew]
  exact integrable_finsetSum Finset.univ fun j _ ↦ hG_j j

/-- **Equation (81)** (covariance difference integral identity under state-independent dispersion):
under `g x u = G u` a.e. along `u ∈ U`, if `X` solves the controlled SDE and `(m, Plin)` solves the
statistical linearization from `(meanVec P x₀, covMat P x₀)`, then for all `t ∈ [0, tf]`,
$$\bm{P}(t) - P(t) = \int_0^t \Bigl(\mathbb{E}_P[f(x_s,u(s))(x_s-\bm{m}(s))^\top]
- D_x f(m(s),u(s)) P(s)
+ \mathbb{E}_P[(x_s-\bm{m}(s))f(x_s,u(s))^\top]
- P(s) D_x f(m(s),u(s))^\top\Bigr)\,ds.$$ -/
theorem trueCov_sub_eq_of_stateIndependent_dispersion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {n k d : ℕ}
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] {hW : ∀ j : Fin d, IsFilteredPreBrownianReal ℱ (W j) P}
    (hW_cont : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ W j t ω))
    (hW_orth : IsCrossOrthogonalBrownian ℱ W P hW)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin k))}
    {G : EuclideanSpace ℝ (Fin k) → Matrix (Fin n) (Fin d) ℝ}
    (hg : ∀ x, ∀ u ∈ U, g x u = G u)
    {u : ℝ → EuclideanSpace ℝ (Fin k)} {tf : ℝ}
    (hu : IsAdmissibleControl U tf u)
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin n)}
    (hX : IsControlledSDESolution ℱ W P hW f g u tf x₀ X)
    {m : ℝ → EuclideanSpace ℝ (Fin n)} {Plin : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hmP : IsStatLinTrajectory f g u tf (meanVec P x₀) (covMat P x₀) m Plin)
    {t : ℝ} (ht : t ∈ Set.Icc 0 tf) :
    trueCov P X t - Plin t =
      ∫ s in (0 : ℝ)..t,
        ((ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) -
          spatialJacobian f (m s) (u s) * Plin s) +
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s)) -
          Plin s * (spatialJacobian f (m s) (u s))ᵀ)) := by
  let U_nn : ℝ≥0 := t.toNNReal
  have htU : (U_nn : ℝ) = t := Real.coe_toNNReal t ht.1
  let T : ℝ≥0 := tf.toNNReal
  have hT_coe : (T : ℝ) = tf := Real.coe_toNNReal tf hX.tf_nonneg
  have hm_cont := hX.continuous_trueMean hW_cont
  have hmean_eq_all (s : ℝ≥0) :
      meanVec P (X s) = meanVec P x₀ +
        ∫ v in Set.Ioc 0 s, meanVec P (fun ω ↦ clampedDrift f u tf X v ω) ∂nnvolume := by
    ext i
    rw [WithLp.ofLp_add, Pi.add_apply, ofLp_meanVec, ofLp_meanVec]
    have hi := (hX.isVectorMultiItoProcess.coord i).integral_eq hW_cont s
    have h_comm : ∫ v in Set.Ioc 0 s, ∫ ω, (clampedDrift f u tf X v ω).ofLp i ∂P ∂nnvolume =
        (∫ v in Set.Ioc 0 s, meanVec P (fun ω ↦ clampedDrift f u tf X v ω) ∂nnvolume).ofLp i := by
      have hint : IntegrableOn (fun v ↦ meanVec P (fun ω ↦ clampedDrift f u tf X v ω))
          (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        refine integrable_euclidean_iff.mpr fun j ↦ ?_
        simpa only [ofLp_meanVec, Function.uncurry_apply_pair] using
          (((hX.isVectorMultiItoProcess.coord j).brownianIntegrable_drift.memLp_timeMeasure
            s).integrable one_le_two).integral_prod_left
      have hcomm := ((euclideanCoordCLM i).integral_comp_comm hint).symm
      rw [euclideanCoordCLM_apply] at hcomm
      rw [hcomm]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      rw [euclideanCoordCLM_apply, ofLp_meanVec]
    rw [hi, h_comm]
  have hY_proc : ProbabilityTheory.IsVectorMultiItoProcess ℱ W P hW
      (fun s ω ↦ X s ω - meanVec P (X s)) (fun ω ↦ x₀ ω - meanVec P x₀)
      (fun s ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
      (clampedDispersion g u tf X) := by
    intro i
    have hi := hX.isVectorMultiItoProcess.coord i
    rw [isMultiItoProcess_iff]
    have hmean_drift_bi : BrownianIntegrable ℱ P
        (fun s (_ : Ω) ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')).ofLp i) := by
      have hm_meas : StronglyMeasurable[ℱ.predictable]
          (fun p : ℝ≥0 × Ω ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X p.1 ω')).ofLp i) := by
        have hm1 : Measurable
            (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) :=
          ((hi.brownianIntegrable_drift.isStronglyPredictable.mono
            ℱ.predictable_le_prod).integral_prod_right').measurable
        exact (hm1.comp ℱ.measurable_fst_predictable).stronglyMeasurable
      refine ⟨hm_meas, fun V ↦ ?_⟩
      rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
      have hsq_u : Integrable (fun p : ℝ≥0 × Ω ↦ ((clampedDrift f u tf X p.1 p.2).ofLp i) ^ 2)
          ((timeMeasure V).prod P) :=
        (hi.brownianIntegrable_drift.memLp_timeMeasure V).integrable_sq
      have hm_u : MemLp (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) 2
          (timeMeasure V) := by
        have hdom : Integrable (fun s : ℝ≥0 ↦ ∫ ω', ((clampedDrift f u tf X s ω').ofLp i) ^ 2 ∂P)
            (timeMeasure V) := hsq_u.integral_prod_left
        have hmeas_u : AEStronglyMeasurable
            (fun s : ℝ≥0 ↦ ∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P) (timeMeasure V) :=
          ((hi.brownianIntegrable_drift.isStronglyPredictable.mono
            ℱ.predictable_le_prod).integral_prod_right').aestronglyMeasurable
        refine (memLp_two_iff_integrable_sq hmeas_u).mpr (hdom.mono' (hmeas_u.pow 2) ?_)
        have hae_s : ∀ᵐ s ∂(timeMeasure V),
            MemLp (fun ω' ↦ (clampedDrift f u tf X s ω').ofLp i) 2 P := by
          filter_upwards [hsq_u.prod_right_ae,
            ((hi.brownianIntegrable_drift.memLp_timeMeasure V).integrable
              one_le_two).prod_right_ae] with s hs1 hs2
          exact (memLp_two_iff_integrable_sq hs2.aestronglyMeasurable).mpr hs1
        filter_upwards [hae_s] with s hs
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have h22 : Real.HolderConjugate (2 : ℝ) 2 := ⟨by norm_num, by norm_num, by norm_num⟩
        have hs_r : MemLp (fun ω' ↦ (clampedDrift f u tf X s ω').ofLp i) (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using hs
        have h1_r : MemLp (fun _ : Ω ↦ (1 : ℝ)) (ENNReal.ofReal 2) P := by
          simpa only [ENNReal.ofReal_ofNat] using memLp_const (1 : ℝ)
        have hcs := integral_mul_norm_le_Lp_mul_Lq (p := 2) (q := 2) h22 hs_r h1_r
        have hcs1 : |∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P| ≤
            ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ * ‖(1 : ℝ)‖ ∂P := by
          simpa only [norm_one, mul_one, Real.norm_eq_abs] using abs_integral_le_integral_abs
        have hrhs_nn : 0 ≤ ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P :=
          integral_nonneg fun _ ↦ by positivity
        have hle_sqrt : |∫ ω', (clampedDrift f u tf X s ω').ofLp i ∂P| ≤
            (∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P) ^ (1 / (2 : ℝ)) := by
          simpa only [norm_one, Real.one_rpow, integral_const, smul_eq_mul, Measure.real,
            measure_univ, ENNReal.toReal_one, one_mul, mul_one] using hcs1.trans hcs
        have hpow : ((∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P) ^
            (1 / (2 : ℝ))) ^ 2 =
            ∫ ω', ‖(clampedDrift f u tf X s ω').ofLp i‖ ^ (2 : ℝ) ∂P := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hrhs_nn]; norm_num
        have hsq_le := (sq_le_sq.mpr (hle_sqrt.trans (le_abs_self _))).trans_eq hpow
        simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs] using hsq_le
      simpa only [Function.uncurry_def, ofLp_meanVec] using hm_u.comp_fst P
    have hmeanX_lp (s : ℝ≥0) : MemLp (fun ω ↦ (X s ω - meanVec P (X s)).ofLp i) 2 P :=
      (hi.memLp_X s).sub (memLp_const _)
    have hmeanX_pred : IsStronglyPredictable ℱ
        (fun s ω ↦ (X s ω - meanVec P (X s)).ofLp i) := by
      have hm_meas : Measurable (fun s : ℝ≥0 ↦ ∫ ω', (X s ω').ofLp i ∂P) :=
        ((hi.isStronglyPredictable_X.mono
          ℱ.predictable_le_prod).integral_prod_right').measurable
      exact hi.isStronglyPredictable_X.sub
        ((hm_meas.comp ℱ.measurable_fst_predictable).stronglyMeasurable)
    have hm_cont_i : Continuous (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp i) := by
      have hfn : (fun s : ℝ≥0 ↦ (meanVec P (X s)).ofLp i) =
          fun s : ℝ≥0 ↦ euclideanCoordCLM i (trueMean P X (s : ℝ)) := by
        ext s; simp [euclideanCoordCLM_apply, trueMean_def, Real.toNNReal_coe]
      rw [hfn]
      exact (euclideanCoordCLM i).continuous.comp (hm_cont.comp NNReal.continuous_coe)
    refine ⟨hi.stronglyMeasurable_init.sub stronglyMeasurable_const,
      hi.memLp_init.sub (memLp_const _),
      hmeanX_pred,
      ?_,
      hmeanX_lp,
      hi.brownianIntegrable_drift.sub hmean_drift_bi,
      hi.brownianIntegrable_diff,
      fun s ↦ ?_⟩
    · filter_upwards [hi.ae_continuous_X] with ω hω
      exact hω.sub hm_cont_i
    · have hae := hi.ae_eq s
      have heq_m : (meanVec P (X s)).ofLp i = (meanVec P x₀).ofLp i +
          ∫ v in Set.Ioc 0 s,
            (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i ∂nnvolume := by
        have hm_all := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp i) (hmean_eq_all s)
        have hint : IntegrableOn (fun v ↦ meanVec P (fun ω' ↦ clampedDrift f u tf X v ω'))
            (Set.Ioc 0 s) nnvolume := by
          rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
          exact integrable_euclidean_iff.mpr fun j ↦ by
            simpa only [ofLp_meanVec, Function.uncurry_apply_pair] using
              (((hX.isVectorMultiItoProcess.coord j).brownianIntegrable_drift.memLp_timeMeasure
                s).integrable one_le_two).integral_prod_left
        have hcomm := ((euclideanCoordCLM i).integral_comp_comm hint).symm
        rw [euclideanCoordCLM_apply] at hcomm
        rw [WithLp.ofLp_add, Pi.add_apply, hcomm] at hm_all
        simpa only [euclideanCoordCLM_apply] using hm_all
      have h_int_d : ∀ᵐ ω ∂P, IntegrableOn (fun v ↦ (clampedDrift f u tf X v ω).ofLp i)
          (Set.Ioc 0 s) nnvolume := by
        filter_upwards [((hi.brownianIntegrable_drift.memLp_timeMeasure s).integrable
          one_le_two).prod_left_ae] with ω hω
        simpa only [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict,
          Function.uncurry_apply_pair] using hω
      have h_int_m : IntegrableOn (fun v ↦ (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i)
          (Set.Ioc 0 s) nnvolume := by
        rw [IntegrableOn, ← timeMeasure_eq_nnvolume_restrict]
        exact (((hi.brownianIntegrable_drift.memLp_timeMeasure s).integrable
          one_le_two).integral_prod_left)
      filter_upwards [hae, h_int_d] with ω hω hω_d
      change (X s ω).ofLp i - (meanVec P (X s)).ofLp i =
        ((x₀ ω).ofLp i - (meanVec P x₀).ofLp i) +
        (∫ v in Set.Ioc 0 s, (clampedDrift f u tf X v ω).ofLp i -
          (meanVec P (fun ω' ↦ clampedDrift f u tf X v ω')).ofLp i ∂nnvolume) +
        ∑ j, (hW j).itoIntegral (fun v ω' ↦ (clampedDispersion g u tf X j v ω').ofLp i) s ω
      have hω' : (X s ω).ofLp i = (x₀ ω).ofLp i +
          (∫ v in Set.Ioc 0 s, (clampedDrift f u tf X v ω).ofLp i ∂nnvolume) +
          ∑ j, (hW j).itoIntegral
            (fun v ω' ↦ (clampedDispersion g u tf X j v ω').ofLp i) s ω := hω
      rw [hω', heq_m, integral_sub hω_d h_int_m]
      ring
  have hibp_mat := hY_proc.vecCrossMoment_sub_eq hW_cont hW_orth hY_proc U_nn
  have hP_eq := hmP.cov_eq ht
  have hsub_Icc : Set.Icc 0 t ⊆ Set.Icc 0 tf := Set.Icc_subset_Icc_right ht.2
  have hii_stat : IntervalIntegrable
      (fun s ↦ statLinCovDrift f g (m s) (Plin s) (u s)) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hmP.2.2.1.mono_set hsub_Icc)
  have hii_lhs : IntervalIntegrable
      (fun s ↦ ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
          (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
          (fun ω ↦ f (X s.toNNReal ω) (u s))) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_drift_centered hX hW_cont).mono_set hsub_Icc)
  have hqmp_T := quasiMeasurePreserving_coe_timeMeasure T
  rw [hT_coe] at hqmp_T
  have hu_tm : ∀ᵐ (s : ℝ≥0) ∂timeMeasure T, u (s : ℝ) ∈ U :=
    hqmp_T.ae (p := fun r : ℝ ↦ u r ∈ U) hu.ae_mem
  have hii_G : IntervalIntegrable (fun s ↦ G (u s) * (G (u s))ᵀ) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      ((integrableOn_dispersion_gram hg hu hX).mono_set hsub_Icc)
  have hu_Ioc : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 tf), u s ∈ U := by
    have h := hu.ae_mem
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc] at h
  have hu_Ioc_t : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), u s ∈ U :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht.2) le_rfl) hu_Ioc
  have hii_jac : IntervalIntegrable
      (fun s ↦ spatialJacobian f (m s) (u s) * Plin s + Plin s * (spatialJacobian f (m s) (u s))ᵀ)
      volume 0 t := by
    have hstat_eq : ∀ᵐ s ∂volume.restrict (Set.uIoc 0 t),
        statLinCovDrift f g (m s) (Plin s) (u s) - G (u s) * (G (u s))ᵀ =
          spatialJacobian f (m s) (u s) * Plin s + Plin s * (spatialJacobian f (m s) (u s))ᵀ := by
      rw [Set.uIoc_of_le ht.1]
      filter_upwards [hu_Ioc_t] with s hs_mem
      simp [statLinCovDrift_apply, hg (m s) (u s) hs_mem]
    exact (hii_stat.sub hii_G).congr_ae hstat_eq
  have hcov_diff : trueCov P X t - covMat P x₀ =
      ∫ s in (0 : ℝ)..t,
        ((ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
            (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
            (fun ω ↦ f (X s.toNNReal ω) (u s))) + G (u s) * (G (u s))ᵀ) := by
    have hU_le_T : U_nn ≤ T := Real.toNNReal_le_toNNReal ht.2
    have htm_mem_U : ∀ᵐ s ∂(timeMeasure U_nn),
        MemLp (fun ω ↦ clampedDrift f u tf X s ω) 2 P :=
      ae_mono (by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hU_le_T) le_rfl)
        (ae_memLp_clampedDrift_timeMeasure hX T)
    have hu_tm_U : ∀ᵐ (s : ℝ≥0) ∂timeMeasure U_nn, u (s : ℝ) ∈ U :=
      ae_mono (by
        rw [timeMeasure_eq_nnvolume_restrict, timeMeasure_eq_nnvolume_restrict]
        exact Measure.restrict_mono (Set.Ioc_subset_Ioc_right hU_le_T) le_rfl)
        hu_tm
    ext r c
    have hibp := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) hibp_mat
    simp only [Matrix.sub_apply, Matrix.of_apply] at hibp
    have hae_nn : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 U_nn)),
        (ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
            (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
            r c +
          ProbabilityTheory.vecCrossMoment P
            (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
            (fun ω ↦ X s ω - meanVec P (X s)) r c +
          ∑ j : Fin d, ProbabilityTheory.vecCrossMoment P
            (clampedDispersion g u tf X j s) (clampedDispersion g u tf X j s) r c) =
        ((ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ)))
            (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ)) +
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ))
            (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ))) +
          G (u (s : ℝ)) * (G (u (s : ℝ)))ᵀ) r c) := by
      have h_tm' : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 U_nn)),
          MemLp (fun ω ↦ clampedDrift f u tf X s ω) 2 P ∧ u (s : ℝ) ∈ U ∧ s ∈ Set.Ioc 0 U_nn := by
        have h1 : ∀ᵐ s ∂(nnvolume.restrict (Set.Ioc 0 U_nn)),
            MemLp (fun ω ↦ clampedDrift f u tf X s ω) 2 P := by
          rwa [← timeMeasure_eq_nnvolume_restrict]
        have h2 : ∀ᵐ (s : ℝ≥0) ∂(nnvolume.restrict (Set.Ioc 0 U_nn)), u (s : ℝ) ∈ U := by
          rwa [← timeMeasure_eq_nnvolume_restrict]
        exact h1.and (h2.and (ae_restrict_mem measurableSet_Ioc))
      filter_upwards [h_tm'] with s ⟨hs_lp, hs_mem, hs_Ioc⟩
      have hs_le : (s : ℝ) ≤ tf := (NNReal.coe_le_coe.mpr (hs_Ioc.2.trans hU_le_T)).trans hT_coe.le
      have hX_lp : MemLp (X s) 2 P := by
        simpa only [Real.toNNReal_coe] using hX.memLp (s : ℝ)
      have h1_eq : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω')) =
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
            (fun ω ↦ f (X s ω) (u (s : ℝ))) := by
        rw [vecCrossMoment_sub_mean_right hX_lp hs_lp]
        exact ProbabilityTheory.vecCrossMoment_congr_ae (.of_forall fun _ ↦ rfl)
          (.of_forall fun ω ↦ clampedDrift_apply_of_le f u X hs_le ω)
      have h2_eq : ProbabilityTheory.vecCrossMoment P
          (fun ω ↦ clampedDrift f u tf X s ω - meanVec P (fun ω' ↦ clampedDrift f u tf X s ω'))
          (fun ω ↦ X s ω - meanVec P (X s)) =
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s ω) (u (s : ℝ)))
            (fun ω ↦ X s ω - meanVec P (X s)) := by
        rw [vecCrossMoment_sub_mean_left hX_lp hs_lp]
        exact ProbabilityTheory.vecCrossMoment_congr_ae
          (.of_forall fun ω ↦ clampedDrift_apply_of_le f u X hs_le ω)
          (.of_forall fun _ ↦ rfl)
      have h3_eq : (∑ j : Fin d, ProbabilityTheory.vecCrossMoment P
          (clampedDispersion g u tf X j s) (clampedDispersion g u tf X j s) r c) =
          (G (u (s : ℝ)) * (G (u (s : ℝ)))ᵀ) r c := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ProbabilityTheory.vecCrossMoment_apply]
        have h_integrand (ω : Ω) :
            (clampedDispersion g u tf X j s ω).ofLp r *
              (clampedDispersion g u tf X j s ω).ofLp c =
            G (u (s : ℝ)) r j * G (u (s : ℝ)) c j := by
          rw [clampedDispersion_apply_of_le g u X j hs_le ω r,
            clampedDispersion_apply_of_le g u X j hs_le ω c, hg (X s ω) (u (s : ℝ)) hs_mem]
        simp_rw [h_integrand, integral_const, smul_eq_mul, Measure.real, measure_univ,
          ENNReal.toReal_one, one_mul]
      have hc1 : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s ω - meanVec P (X s))
          (fun ω ↦ f (X s ω) (u (s : ℝ))) r c =
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ))
            (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ))) r c := by
        simp only [trueMean_def, Real.toNNReal_coe]
      have hc2 : ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s ω) (u (s : ℝ)))
          (fun ω ↦ X s ω - meanVec P (X s)) r c =
          ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ)))
            (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ)) r c := by
        simp only [trueMean_def, Real.toNNReal_coe]
      rw [congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) h1_eq,
        congrArg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M r c) h2_eq,
        h3_eq, hc1, hc2]
      simp only [Matrix.add_apply]
      ring
    have hibp' : ProbabilityTheory.vecCrossMoment P (fun ω ↦ X U_nn ω - meanVec P (X U_nn))
        (fun ω ↦ X U_nn ω - meanVec P (X U_nn)) r c -
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ x₀ ω - meanVec P x₀)
          (fun ω ↦ x₀ ω - meanVec P x₀) r c =
        ∫ s in Set.Ioc 0 U_nn,
          (ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ)))
              (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ)) +
            ProbabilityTheory.vecCrossMoment P (fun ω ↦ X (s : ℝ).toNNReal ω - trueMean P X (s : ℝ))
              (fun ω ↦ f (X (s : ℝ).toNNReal ω) (u (s : ℝ))) +
            G (u (s : ℝ)) * (G (u (s : ℝ)))ᵀ) r c ∂nnvolume := by
      have hcongr := integral_congr_ae hae_nn
      linarith [hibp, hcongr]
    rw [setIntegral_Ioc_coe_nnvolume (fun s ↦
      (ProbabilityTheory.vecCrossMoment P (fun ω ↦ f (X s.toNNReal ω) (u s))
          (fun ω ↦ X s.toNNReal ω - trueMean P X s) +
        ProbabilityTheory.vecCrossMoment P (fun ω ↦ X s.toNNReal ω - trueMean P X s)
          (fun ω ↦ f (X s.toNNReal ω) (u s)) +
        G (u s) * (G (u s))ᵀ) r c) U_nn, htU] at hibp'
    rw [Matrix.sub_apply, trueCov_def, covMat_def, covMat_def,
      matrix_intervalIntegral_apply (hii_lhs.add hii_G) r c]
    exact hibp'
  have h_sub_all : trueCov P X t - Plin t =
      (trueCov P X t - covMat P x₀) - (Plin t - covMat P x₀) := by abel
  have hP_diff : Plin t - covMat P x₀ =
      ∫ s in (0 : ℝ)..t,
        ((spatialJacobian f (m s) (u s) * Plin s + Plin s * (spatialJacobian f (m s) (u s))ᵀ) +
          G (u s) * (G (u s))ᵀ) := by
    rw [hP_eq, add_sub_cancel_left]
    refine intervalIntegral.integral_congr_ae ?_
    have hu_ae' : ∀ᵐ s, s ∈ Set.uIoc 0 t → u s ∈ U := by
      rw [Set.uIoc_of_le ht.1]
      exact (ae_restrict_iff' measurableSet_Ioc).mp hu_Ioc_t
    filter_upwards [hu_ae'] with s hs_mem hs_uIoc
    simp [statLinCovDrift_apply, hg (m s) (u s) (hs_mem hs_uIoc)]
  rw [h_sub_all, hcov_diff, hP_diff,
    ← intervalIntegral.integral_sub (hii_lhs.add hii_G) (hii_jac.add hii_G)]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  abel
end arxiv_2303_01288

end Papers

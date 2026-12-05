module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Tsipinakis, Panos Parpas, "Simba: A
   Scalable Bilevel Preconditioned Gradient Method for Fast Evasion of Flat Areas and Saddle
   Points", arXiv:2309.05309v1, https://arxiv.org/abs/2309.05309. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_05309.Defs
public import Papers.arxiv_2309_05309.Objectives
public import Papers.arxiv_2309_05309.Convergence
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Randomized Simba Convergence in Expectation

This module formalizes under standard Lean axioms the randomized Section 3 convergence results
of Nick Tsipinakis and Panos Parpas, *Simba: A Scalable Bilevel Preconditioned Gradient Method for
Fast Evasion of Flat Areas and Saddle Points* (`arXiv:2309.05309v1`): expected linear decay for
general measurable transfer sequences under pathwise coarse capture, and unconditional expected
linear convergence for i.i.d. uniform-without-replacement coordinate restriction on the infinite
product probability space `Measure.infinitePi`.

## Main declarations

* `Papers.arxiv_2309_05309.simbaCoarseIter_expected_suboptimality_le`,
  `Papers.arxiv_2309_05309.simbaCoarseIter_expected_tendsto`: geometric decay and limit in
  expectation for general random measurable transfer sequences `(R k ω, P k ω)`.
* `Papers.arxiv_2309_05309.CoordDraw`, `Papers.arxiv_2309_05309.coordDrawMeasure`,
  `Papers.arxiv_2309_05309.simbaRandomMeasure`,
  `Papers.arxiv_2309_05309.simbaUniformRandomIter`: uniform-without-replacement coordinate draw
  space, canonical i.i.d. product probability measure, and induced Simba iterates.
* `Papers.arxiv_2309_05309.simbaUniformRandomIter_expected_suboptimality_le`,
  `Papers.arxiv_2309_05309.simbaUniformRandomIter_expected_tendsto`: unconditional expected
  linear contraction and convergence to `f (minimizer hf)` under uniform coordinate sampling without
  replacement, with no deterministic coarse-capture hypothesis.

## Source correspondence

From `template.tex` (`arXiv:2309.05309v1`):

* Section 3, randomized prolongation expectation convergence (lines 392–396):
  `simbaCoarseIter_expected_suboptimality_le`, `simbaCoarseIter_expected_tendsto`,
  `CoordDraw`, `coordDrawMeasure`, `simbaRandomMeasure`, `simbaUniformRandomIter`,
  `simbaUniformRandomIter_expected_suboptimality_le`, `simbaUniformRandomIter_expected_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2309_05309

noncomputable section

section RandomizedCoarseSteps

private theorem measurable_euclidCLM_comp {Ω : Type*} [MeasurableSpace Ω] {n n_l : ℕ}
    {R : Ω → Matrix (Fin n_l) (Fin n) ℝ} {G : Ω → EuclideanSpace ℝ (Fin n)}
    (hR : Measurable R) (hG : Measurable G) :
    Measurable (fun ω ↦ euclidCLM (R ω) (G ω)) := by
  have hrew : (fun ω ↦ euclidCLM (R ω) (G ω)) =
      fun ω ↦ WithLp.toLp 2 fun i ↦ ∑ j : Fin n, R ω i j * (G ω).ofLp j := by
    ext ω i; simp [Matrix.mulVec, dotProduct]
  rw [hrew]
  refine Measurable.comp (WithLp.measurable_toLp 2 _) ?_
  refine measurable_pi_iff.mpr fun i ↦ Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (hR.eval_matrix).mul ((measurable_pi_apply j).comp ((WithLp.measurable_ofLp 2 _).comp hG))

private theorem measurable_simbaCoarseDir {Ω : Type*} [MeasurableSpace Ω] {n n_l r : ℕ}
    {R : Ω → Matrix (Fin n_l) (Fin n) ℝ} {P : Ω → Matrix (Fin n) (Fin n_l) ℝ}
    {G : Ω → EuclideanSpace ℝ (Fin n)} (hr : r + 1 ≤ n_l) (m : ℝ)
    (hR : Measurable R) (hP : Measurable P) (hG : Measurable G) :
    Measurable (fun ω ↦ simbaCoarseDir (R ω) (P ω) (G ω) hr m) := by
  have hformula : (fun ω ↦ simbaCoarseDir (R ω) (P ω) (G ω) hr m) =
      fun ω ↦ -(Real.sqrt (max (‖euclidCLM (R ω) (G ω)‖ ^ 2) m))⁻¹ •
        euclidCLM (P ω) (euclidCLM (R ω) (G ω)) := by
    funext ω; exact simbaCoarseDir_eq_smul (R ω) (P ω) (G ω) hr m
  rw [hformula]
  have hRG : Measurable (fun ω ↦ euclidCLM (R ω) (G ω)) := measurable_euclidCLM_comp hR hG
  have hPRG : Measurable (fun ω ↦ euclidCLM (P ω) (euclidCLM (R ω) (G ω))) :=
    measurable_euclidCLM_comp hP hRG
  have hcoef : Measurable (fun ω ↦ -(Real.sqrt (max (‖euclidCLM (R ω) (G ω)‖ ^ 2) m))⁻¹) :=
    (((hRG.norm.pow_const 2).max measurable_const).sqrt.inv).neg
  exact hcoef.smul hPRG

private theorem measurable_simbaCoarseIter {Ω : Type*} [MeasurableSpace Ω] {n n_l r : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hgrad : Continuous (gradient f))
    {R : ℕ → Ω → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Ω → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) (ξ m L M ω_max : ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (hR : ∀ k, Measurable (R k)) (hP : ∀ k, Measurable (P k)) (k : ℕ) :
    Measurable
      (fun ω ↦ simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    simp only [simbaCoarseIter_succ, simbaCoarseStep_def]
    have hg := hgrad.measurable.comp ih
    exact ih.add ((measurable_simbaCoarseDir hr m (hR k) (hP k) hg).const_smul
      (coarseStepSize ξ m L M ω_max))

private theorem integrable_simbaCoarseIter_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ_prob : Measure Ω) [IsFiniteMeasure μ_prob] {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Ω → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Ω → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) (ξ m M ω_max : ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (hR : ∀ k, Measurable (R k)) (hP : ∀ k, Measurable (P k)) (k : ℕ)
    (hle : ∀ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≤
      f x0) :
    Integrable
      (fun ω ↦ f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k))
      μ_prob := by
  have hm_iter := measurable_simbaCoarseIter hf.hasLipschitzGrad.continuous_grad hr ξ m L M ω_max x0
    hR hP k
  have hm_val := hf.hasLipschitzGrad.continuous.measurable.comp hm_iter
  exact Integrable.of_mem_Icc (f (minimizer hf)) (f x0) hm_val.aemeasurable
    (ae_of_all _ fun ω ↦ ⟨minimizer_le hf _, hle ω⟩)

/-- Stochastic coarse-step convergence in expectation: when random measurable transfer sequences
`(R k ω, P k ω)` satisfy the coarse-capture condition pathwise, the expected function suboptimality
decays geometrically at rate `coarseContractionFactor ξ m μ ω_max M L`. -/
theorem simbaCoarseIter_expected_suboptimality_le {Ω : Type*} [MeasurableSpace Ω]
    (μ_prob : Measure Ω) [IsProbabilityMeasure μ_prob] {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Ω → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Ω → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω_max : ℝ}
    (hR : ∀ k, Measurable (R k)) (hP : ∀ k, Measurable (P k))
    (hTrans : ∀ ω k, IsTransferPair (R k ω) (P k ω))
    (hω_pos : 0 < ω_max) (hRP : ∀ ω k, opNormBound (R k ω) (P k ω) ≤ ω_max)
    (hξ : 0 < ξ) (hξω : ξ < ω_max) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω_max ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ ω k,
      gradient f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≠
          0 →
        ξ * ‖gradient f
          (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k)‖ <
          ‖euclidCLM (R k ω) (gradient f
            (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k))‖)
    (k : ℕ) :
    (∫ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k)
        ∂μ_prob) - f (minimizer hf) ≤
      (coarseContractionFactor ξ m μ ω_max M L) ^ k * (f x0 - f (minimizer hf)) := by
  set c_hat := coarseContractionFactor ξ m μ ω_max M L
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hpath : ∀ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≤
      f (minimizer hf) + c_hat ^ k * (f x0 - f (minimizer hf)) := fun ω ↦ by
    have hdec := (coarse_steps_inductive_bounds_seq hf hr (hTrans ω) hω_pos (hRP ω) hξ hξω hm hmM
      x0 hM_init (hCoarse ω) k).1
    linarith
  have hle_x0 : ∀ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≤
      f x0 := fun ω ↦ by
    have h1 := hpath ω
    have hc_pow : c_hat ^ k ≤ 1 := pow_le_one₀ hc_mem.1.le hc_mem.2.le
    have hsub0 : 0 ≤ f x0 - f (minimizer hf) := suboptimality_nonneg hf x0
    nlinarith
  have hint := integrable_simbaCoarseIter_of_mem_Icc μ_prob hf hr ξ m M ω_max x0 hR hP k hle_x0
  have hint_const :
      Integrable (fun _ : Ω ↦ f (minimizer hf) + c_hat ^ k * (f x0 - f (minimizer hf))) μ_prob :=
    integrable_const _
  have hint_le := integral_mono hint hint_const hpath
  rw [integral_const, probReal_univ, one_smul] at hint_le
  linarith

/-- Stochastic coarse-step convergence in expectation: the expected objective value converges to
`f (minimizer hf)`. -/
theorem simbaCoarseIter_expected_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ_prob : Measure Ω) [IsProbabilityMeasure μ_prob] {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    {R : ℕ → Ω → Matrix (Fin n_l) (Fin n) ℝ} {P : ℕ → Ω → Matrix (Fin n) (Fin n_l) ℝ}
    (hr : r + 1 ≤ n_l) {ξ m M ω_max : ℝ}
    (hR : ∀ k, Measurable (R k)) (hP : ∀ k, Measurable (P k))
    (hTrans : ∀ ω k, IsTransferPair (R k ω) (P k ω))
    (hω_pos : 0 < ω_max) (hRP : ∀ ω k, opNormBound (R k ω) (P k ω) ≤ ω_max)
    (hξ : 0 < ξ) (hξω : ξ < ω_max) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * ω_max ^ 2 * (f x0 - f (minimizer hf)) ≤ M)
    (hCoarse : ∀ ω k,
      gradient f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≠
          0 →
        ξ * ‖gradient f
          (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k)‖ <
          ‖euclidCLM (R k ω) (gradient f
            (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k))‖) :
    Filter.Tendsto
      (fun k ↦ ∫ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k)
        ∂μ_prob)
      Filter.atTop (nhds (f (minimizer hf))) := by
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ hξω
  have hnonneg : ∀ k, 0 ≤
      (∫ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k)
        ∂μ_prob) - f (minimizer hf) := fun k ↦ by
    have hint_const : Integrable (fun _ : Ω ↦ f (minimizer hf)) μ_prob := integrable_const _
    have hpath : ∀ ω, f (simbaCoarseIter f (fun j ↦ R j ω) (fun j ↦ P j ω) hr ξ m L M ω_max x0 k) ≤
        f x0 := fun ω ↦
      geometric_sublevel_le hf hc_mem (coarse_steps_inductive_bounds_seq hf hr (hTrans ω) hω_pos
        (hRP ω) hξ hξω hm hmM x0 hM_init (hCoarse ω) k).1
    have hint := integrable_simbaCoarseIter_of_mem_Icc μ_prob hf hr ξ m M ω_max x0 hR hP k hpath
    have hle := integral_mono hint_const hint (fun ω ↦ minimizer_le hf _)
    rw [integral_const, probReal_univ, one_smul] at hle
    exact sub_nonneg.mpr hle
  have hsub_tend := tendsto_suboptimality_of_geometric hc_mem hnonneg
    (simbaCoarseIter_expected_suboptimality_le μ_prob hf hr hR hP hTrans hω_pos hRP hξ hξω hm hmM
      x0 hM_init hCoarse)
  simpa using hsub_tend.add_const (f (minimizer hf))

/-- Wrapper type representing a single random coordinate sample drawn without replacement from
`Fin n` of size `n_l`, carrying a discrete measurable structure for product measures. -/
@[ext]
structure CoordDraw (n n_l : ℕ) where
  /-- Underlying `n_l`-element subset of `Fin n`. -/
  sample : CoordSample n n_l
  deriving DecidableEq

/-- `Fintype` instance on `CoordDraw n n_l` derived from `CoordSample n n_l`. -/
instance instFintypeCoordDraw (n n_l : ℕ) : Fintype (CoordDraw n n_l) :=
  Fintype.ofEquiv (CoordSample n n_l)
    { toFun := CoordDraw.mk
      invFun := CoordDraw.sample
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Discrete `MeasurableSpace` instance on `CoordDraw n n_l`. -/
instance instMeasurableSpaceCoordDraw (n n_l : ℕ) : MeasurableSpace (CoordDraw n n_l) := ⊤

/-- Discrete measurable space witness for `CoordDraw n n_l`. -/
instance instDiscreteMeasurableSpaceCoordDraw (n n_l : ℕ) :
    DiscreteMeasurableSpace (CoordDraw n n_l) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

/-- Cardinality of `CoordDraw n n_l` equals `Nat.choose n n_l`. -/
theorem card_coordDraw (n n_l : ℕ) : Fintype.card (CoordDraw n n_l) = Nat.choose n n_l := by
  rw [Fintype.card_congr (Equiv.mk CoordDraw.sample CoordDraw.mk (fun _ ↦ rfl) (fun _ ↦ rfl)),
    card_coordSample]

/-- Nonemptiness of `CoordDraw n n_l` whenever `n_l ≤ n`. -/
theorem nonempty_coordDraw_of_le {n n_l : ℕ} (hle : n_l ≤ n) : Nonempty (CoordDraw n n_l) := by
  have hcard : 0 < Fintype.card (CoordDraw n n_l) := by
    rw [card_coordDraw]; exact Nat.choose_pos hle
  exact Fintype.card_pos_iff.mp hcard

/-- Uniform probability measure on `CoordDraw n n_l` (uniform sampling without replacement). -/
def coordDrawMeasure (n n_l : ℕ) : Measure (CoordDraw n n_l) :=
  uniformOn Set.univ

/-- Definitional formula for `coordDrawMeasure`. -/
theorem coordDrawMeasure_def (n n_l : ℕ) : coordDrawMeasure n n_l = uniformOn Set.univ := rfl

/-- `coordDrawMeasure n n_l` is a probability measure whenever `n_l ≤ n`. -/
theorem isProbabilityMeasure_coordDrawMeasure {n n_l : ℕ} (hle : n_l ≤ n) :
    IsProbabilityMeasure (coordDrawMeasure n n_l) := by
  have _ : Nonempty (CoordDraw n n_l) := nonempty_coordDraw_of_le hle
  rw [coordDrawMeasure_def]
  exact instIsProbabilityMeasure_uniformOn_univ

/-- Infinite i.i.d. product probability measure on trajectories `ℕ → CoordDraw n n_l`. -/
def simbaRandomMeasure (n n_l : ℕ) : Measure (ℕ → CoordDraw n n_l) :=
  Measure.infinitePi fun _ : ℕ ↦ coordDrawMeasure n n_l

/-- Definitional formula for `simbaRandomMeasure`. -/
theorem simbaRandomMeasure_def (n n_l : ℕ) :
    simbaRandomMeasure n n_l = Measure.infinitePi fun _ : ℕ ↦ coordDrawMeasure n n_l := rfl

/-- `simbaRandomMeasure n n_l` is a probability measure whenever `n_l ≤ n`. -/
theorem isProbabilityMeasure_simbaRandomMeasure {n n_l : ℕ} (hle : n_l ≤ n) :
    IsProbabilityMeasure (simbaRandomMeasure n n_l) := by
  have _ : ∀ _ : ℕ, IsProbabilityMeasure (coordDrawMeasure n n_l) :=
    fun _ ↦ isProbabilityMeasure_coordDrawMeasure hle
  rw [simbaRandomMeasure_def]
  infer_instance

/-- Momentum-free Simba iterate sequence driven by coordinate-sampling trajectory
`ω : ℕ → CoordDraw n n_l` with joint operator norm bound `ω_max = 1`. -/
def simbaUniformRandomIter {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ω : ℕ → CoordDraw n n_l) : EuclideanSpace ℝ (Fin n) :=
  simbaCoarseIter f (fun j ↦ coordRestriction (ω j).sample.toEmbedding)
    (fun j ↦ coordProlongation (ω j).sample.toEmbedding) hr ξ m L M 1 x0 k

/-- Definitional formula for `simbaUniformRandomIter`. -/
theorem simbaUniformRandomIter_def {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ω : ℕ → CoordDraw n n_l) :
    simbaUniformRandomIter f hr ξ m L M x0 k ω =
      simbaCoarseIter f (fun j ↦ coordRestriction (ω j).sample.toEmbedding)
        (fun j ↦ coordProlongation (ω j).sample.toEmbedding) hr ξ m L M 1 x0 k :=
  rfl

/-- At `k = 0`, `simbaUniformRandomIter` equals `x0`. -/
@[simp, grind =]
theorem simbaUniformRandomIter_zero {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n))
    (ω : ℕ → CoordDraw n n_l) :
    simbaUniformRandomIter f hr ξ m L M x0 0 ω = x0 :=
  rfl

/-- At `k + 1`, `simbaUniformRandomIter` applies `simbaCoarseStep` with sample `ω k`. -/
@[simp, grind =]
theorem simbaUniformRandomIter_succ {n n_l r : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hr : r + 1 ≤ n_l) (ξ m L M : ℝ) (x0 : EuclideanSpace ℝ (Fin n)) (k : ℕ)
    (ω : ℕ → CoordDraw n n_l) :
    simbaUniformRandomIter f hr ξ m L M x0 (k + 1) ω =
      simbaCoarseStep f (coordRestriction (ω k).sample.toEmbedding)
        (coordProlongation (ω k).sample.toEmbedding) hr ξ m L M 1
        (simbaUniformRandomIter f hr ξ m L M x0 k ω) :=
  rfl

private theorem simbaCoarseStep_coordSample_le {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (hr : r + 1 ≤ n_l) {ξ m M : ℝ} (hm : 0 < m) (hmM : m ≤ M)
    (S : CoordSample n n_l) {x : EuclideanSpace ℝ (Fin n)}
    (hR : ‖euclidCLM (coordRestriction S.toEmbedding) (gradient f x)‖ ^ 2 ≤ M) :
    f (simbaCoarseStep f (coordRestriction S.toEmbedding) (coordProlongation S.toEmbedding)
        hr ξ m L M 1 x) ≤
      f x - (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) *
        ‖euclidCLM (coordRestriction S.toEmbedding) (gradient f x)‖ ^ 2 := by
  set R := coordRestriction S.toEmbedding
  set P := coordProlongation S.toEmbedding
  have hP : P = Rᵀ := coordProlongation_def S.toEmbedding
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have hdesc := hf.apply_add_smul_le x (simbaCoarseDir R P (gradient f x) hr m)
    (coarseStepSize ξ m L M 1)
  rw [← simbaCoarseStep_def f R P hr ξ m L M 1 x] at hdesc
  have hlam := le_coarseLambdaSq_restricted f hP hr hm hmM hR
  have hinner : ⟪gradient f x, simbaCoarseDir R P (gradient f x) hr m⟫_ℝ =
      -coarseLambdaSq f R P hr m x := by rw [coarseLambdaSq_def, neg_neg]
  have hd_norm : ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 ≤
      (1 / m) * ‖euclidCLM R (gradient f x)‖ ^ 2 := by
    rw [simbaCoarseDir_def, norm_neg]
    dsimp only [P]
    rw [norm_euclidCLM_coordProlongation S.toEmbedding]
    have h2 := norm_euclidCLM_regInvSqrtPrecond_le
      (isHermitian_simbaCoarsePrecond R (gradient f x)) hr hm (euclidCLM R (gradient f x))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h2 2
    rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hm.le] at hsq
  have ht_nonneg : 0 ≤ coarseStepSize ξ m L M 1 := by rw [coarseStepSize_def]; positivity
  have hid : coarseStepSize ξ m L M 1 * ((1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2) -
      (coarseStepSize ξ m L M 1) ^ 2 * (L / 2) * ((1 / m) * ‖euclidCLM R (gradient f x)‖ ^ 2) =
      (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ‖euclidCLM R (gradient f x)‖ ^ 2 := by
    rw [coarseStepSize_def, one_pow, mul_one]
    have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt hM.le
    have hsqM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM).ne'
    field_simp [hL.ne', hsqM_ne, hm.ne', hM.ne']; rw [hsqM]; ring
  calc f (simbaCoarseStep f R P hr ξ m L M 1 x)
      ≤ f x + coarseStepSize ξ m L M 1 * (-coarseLambdaSq f R P hr m x) +
          (coarseStepSize ξ m L M 1) ^ 2 * (L / 2) *
            ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 := by rwa [hinner] at hdesc
    _ ≤ f x - coarseStepSize ξ m L M 1 * ((1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2) +
          (coarseStepSize ξ m L M 1) ^ 2 * (L / 2) *
            ((1 / m) * ‖euclidCLM R (gradient f x)‖ ^ 2) := by
        have h1 : coarseStepSize ξ m L M 1 * (-coarseLambdaSq f R P hr m x) ≤
            -(coarseStepSize ξ m L M 1 *
              ((1 / Real.sqrt M) * ‖euclidCLM R (gradient f x)‖ ^ 2)) := by
          rw [mul_neg, neg_le_neg_iff]; exact mul_le_mul_of_nonneg_left hlam ht_nonneg
        have h2 : (coarseStepSize ξ m L M 1) ^ 2 * (L / 2) *
              ‖simbaCoarseDir R P (gradient f x) hr m‖ ^ 2 ≤
            (coarseStepSize ξ m L M 1) ^ 2 * (L / 2) *
              ((1 / m) * ‖euclidCLM R (gradient f x)‖ ^ 2) := by gcongr
        linarith
    _ = f x - (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ‖euclidCLM R (gradient f x)‖ ^ 2 := by
        linarith [hid]

private theorem simbaUniformRandomIter_pathwise_decrease {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (hr : r + 1 ≤ n_l) {ξ m M : ℝ} (hξ2 : ξ ^ 2 ≤ 2) (hm : 0 < m) (hmM : m ≤ M)
    (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) (ω : ℕ → CoordDraw n n_l) :
    ∀ k : ℕ,
      let xk := simbaUniformRandomIter f hr ξ m L M x0 k ω
      let xk1 := simbaUniformRandomIter f hr ξ m L M x0 (k + 1) ω
      f xk ≤ f x0 ∧
        ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding) (gradient f xk)‖ ^ 2 ≤ M ∧
        f xk1 ≤ f xk - (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) *
          ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding) (gradient f xk)‖ ^ 2 := by
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have hcoef : 0 ≤ ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L) := by
    have h2 : 0 ≤ 2 - ξ ^ 2 := sub_nonneg.mpr hξ2; positivity
  have hmono : ∀ k : ℕ, f (simbaUniformRandomIter f hr ξ m L M x0 k ω) ≤ f x0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set xk := simbaUniformRandomIter f hr ξ m L M x0 k ω
      have hR_le : ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding) (gradient f xk)‖ ^ 2 ≤
          M :=
        (pow_le_pow_left₀ (norm_nonneg _)
          (norm_euclidCLM_coordRestriction_le (ω k).sample.toEmbedding (gradient f xk)) 2).trans
          ((hf.norm_grad_sq_le_of_le ih).trans hM_init)
      have hdec := simbaCoarseStep_coordSample_le hf hr (ξ := ξ) hm hmM (ω k).sample hR_le
      have hnonneg : 0 ≤ (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) *
          ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding) (gradient f xk)‖ ^ 2 :=
        mul_nonneg hcoef (sq_nonneg _)
      rw [simbaUniformRandomIter_succ]; linarith
  intro k
  set xk := simbaUniformRandomIter f hr ξ m L M x0 k ω
  have hfxk : f xk ≤ f x0 := hmono k
  have hR_le : ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding) (gradient f xk)‖ ^ 2 ≤ M :=
    (pow_le_pow_left₀ (norm_nonneg _)
      (norm_euclidCLM_coordRestriction_le (ω k).sample.toEmbedding (gradient f xk)) 2).trans
      ((hf.norm_grad_sq_le_of_le hfxk).trans hM_init)
  exact ⟨hfxk, hR_le, simbaCoarseStep_coordSample_le hf hr (ξ := ξ) hm hmM (ω k).sample hR_le⟩

private def prefixTraj {n n_l : ℕ} (d0 : CoordDraw n n_l) (k : ℕ)
    (u : Fin k → CoordDraw n n_l) : ℕ → CoordDraw n n_l :=
  fun j ↦ if hj : j < k then u ⟨j, hj⟩ else d0

private theorem simbaUniformRandomIter_eq_prefixTraj {n n_l r : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hr : r + 1 ≤ n_l) (ξ m L M : ℝ)
    (x0 : EuclideanSpace ℝ (Fin n)) (d0 : CoordDraw n n_l) (k : ℕ)
    (ω : ℕ → CoordDraw n n_l) :
    simbaUniformRandomIter f hr ξ m L M x0 k ω =
      simbaUniformRandomIter f hr ξ m L M x0 k (prefixTraj d0 k fun j ↦ ω j.1) := by
  have hgen : ∀ j ≤ k,
      simbaUniformRandomIter f hr ξ m L M x0 j ω =
        simbaUniformRandomIter f hr ξ m L M x0 j (prefixTraj d0 k fun i ↦ ω i.1) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      have hlt : j < k := hj
      simp only [simbaUniformRandomIter_succ, ih hlt.le]
      simp [prefixTraj, hlt]
  exact hgen k le_rfl

private theorem integral_coordDrawMeasure {n n_l : ℕ} (hle : n_l ≤ n)
    (g : CoordDraw n n_l → ℝ) :
    ∫ d, g d ∂coordDrawMeasure n n_l =
      (Fintype.card (CoordDraw n n_l) : ℝ)⁻¹ * ∑ d : CoordDraw n n_l, g d := by
  have _ := isProbabilityMeasure_coordDrawMeasure hle
  rw [integral_fintype Integrable.of_finite]
  have hreal : ∀ d : CoordDraw n n_l,
      (coordDrawMeasure n n_l).real {d} = (Fintype.card (CoordDraw n n_l) : ℝ)⁻¹ := fun d ↦ by
    rw [measureReal_def, coordDrawMeasure_def, uniformOn_univ, Measure.count_singleton]
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_natCast, one_div]
  simp_rw [hreal, smul_eq_mul, ← Finset.mul_sum]

private theorem integral_coordDraw_norm_sq {n n_l : ℕ} (hn_l : 0 < n_l) (hle : n_l ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ d : CoordDraw n n_l, ‖euclidCLM (coordRestriction d.sample.toEmbedding) x‖ ^ 2
        ∂coordDrawMeasure n n_l =
      ((n_l : ℝ) / (n : ℝ)) * ‖x‖ ^ 2 := by
  rw [integral_coordDrawMeasure hle]
  let e : CoordDraw n n_l ≃ CoordSample n n_l :=
    Equiv.mk CoordDraw.sample CoordDraw.mk (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [Fintype.card_congr e]
  have hsum : ∑ d : CoordDraw n n_l, ‖euclidCLM (coordRestriction d.sample.toEmbedding) x‖ ^ 2 =
      ∑ S : CoordSample n n_l, ‖euclidCLM (coordRestriction S.toEmbedding) x‖ ^ 2 :=
    Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  rw [hsum, expectation_norm_coordSample_sq hn_l hle x]

private theorem integral_simbaRandomMeasure_prefix_step {n n_l : ℕ} (hle : n_l ≤ n)
    (k : ℕ) (g : (Fin k → CoordDraw n n_l) → CoordDraw n n_l → ℝ) :
    ∫ ω : ℕ → CoordDraw n n_l, g (fun j : Fin k ↦ ω j.1) (ω k) ∂simbaRandomMeasure n n_l =
      ∫ u : Fin k → CoordDraw n n_l,
        (∫ d : CoordDraw n n_l, g u d ∂coordDrawMeasure n n_l)
        ∂Measure.pi (fun _ : Fin k ↦ coordDrawMeasure n n_l) := by
  have _ := isProbabilityMeasure_coordDrawMeasure hle
  let eIdx : Fin (k + 1) ≃ (Finset.range (k + 1) : Finset ℕ) :=
    { toFun := fun i ↦ ⟨i.1, Finset.mem_range.mpr i.2⟩
      invFun := fun i ↦ ⟨i.1, Finset.mem_range.mp i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let gRng : ((i : (Finset.range (k + 1) : Finset ℕ)) → CoordDraw n n_l) → ℝ :=
    fun v ↦ g (fun j : Fin k ↦ v ⟨j.1, Finset.mem_range.mpr (Nat.lt_succ_of_lt j.2)⟩)
      (v ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩)
  have h1 : (fun ω : ℕ → CoordDraw n n_l ↦ g (fun j : Fin k ↦ ω j.1) (ω k)) =
      fun ω ↦ gRng ((Finset.range (k + 1)).restrict ω) := rfl
  rw [simbaRandomMeasure_def, h1]
  rw [integral_restrict_infinitePi (μ := fun _ : ℕ ↦ coordDrawMeasure n n_l)
    Measurable.of_discrete.aestronglyMeasurable]
  have h2 : ∫ v : (i : (Finset.range (k + 1) : Finset ℕ)) → CoordDraw n n_l, gRng v
      ∂Measure.pi (fun _ ↦ coordDrawMeasure n n_l) =
      ∫ w : Fin (k + 1) → CoordDraw n n_l,
        g (fun j : Fin k ↦ w (Fin.castSucc j)) (w (Fin.last k))
      ∂Measure.pi (fun _ : Fin (k + 1) ↦ coordDrawMeasure n n_l) := by
    rw [← (measurePreserving_piCongrLeft (fun _ : (Finset.range (k + 1) : Finset ℕ) ↦
      coordDrawMeasure n n_l) eIdx).integral_comp']; rfl
  rw [h2]
  have h3 := (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ coordDrawMeasure n n_l)
    (Fin.last k)).symm.integral_comp'
    (fun w : Fin (k + 1) → CoordDraw n n_l ↦
      g (fun j : Fin k ↦ w (Fin.castSucc j)) (w (Fin.last k)))
  rw [← h3]
  have hcomp : ∀ p : CoordDraw n n_l × (Fin k → CoordDraw n n_l),
      g (fun j : Fin k ↦ (MeasurableEquiv.piFinSuccAbove (fun _ ↦ CoordDraw n n_l)
          (Fin.last k)).symm p (Fin.castSucc j))
        ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ CoordDraw n n_l) (Fin.last k)).symm p
          (Fin.last k)) =
      g p.2 p.1 := fun ⟨d, u⟩ ↦ by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_last,
      Fin.snocEquiv_apply, Fin.snoc_last, Fin.snoc_castSucc]
  simp_rw [hcomp]
  rw [integral_prod_symm _ Integrable.of_finite]

private theorem integral_simbaRandomMeasure_prefix {n n_l : ℕ} (hle : n_l ≤ n)
    (k : ℕ) (h : (Fin k → CoordDraw n n_l) → ℝ) :
    ∫ ω : ℕ → CoordDraw n n_l, h (fun j : Fin k ↦ ω j.1) ∂simbaRandomMeasure n n_l =
      ∫ u : Fin k → CoordDraw n n_l, h u
        ∂Measure.pi (fun _ : Fin k ↦ coordDrawMeasure n n_l) := by
  have hstep := integral_simbaRandomMeasure_prefix_step hle k (fun u _ ↦ h u)
  simpa [integral_const, isProbabilityMeasure_coordDrawMeasure hle, probReal_univ] using hstep

/-- Unconditional expected linear contraction for Definition 2.1 i.i.d. uniform coordinate
sampling without replacement: with ZERO coarse-capture hypothesis, for any `0 < n_l ≤ n` with
`r + 1 ≤ n_l`, `0 < m ≤ M`, `2 * L * (f x0 - f x*) ≤ M`, and `0 < ξ ≤ Real.sqrt (n_l / n)`,
the expected function suboptimality contracts at least by `coarseContractionFactor ξ m μ 1 M L`
at every step `k`. -/
theorem simbaUniformRandomIter_expected_suboptimality_le {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (hr : r + 1 ≤ n_l) (hle : n_l ≤ n) {ξ m M : ℝ}
    (hξ_pos : 0 < ξ) (hξ_bound : ξ ≤ Real.sqrt ((n_l : ℝ) / (n : ℝ)))
    (hm : 0 < m) (hmM : m ≤ M) (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) (k : ℕ) :
    (∫ ω, f (simbaUniformRandomIter f hr ξ m L M x0 k ω) ∂simbaRandomMeasure n n_l) -
        f (minimizer hf) ≤
      (coarseContractionFactor ξ m μ 1 M L) ^ k * (f x0 - f (minimizer hf)) := by
  have _ := isProbabilityMeasure_simbaRandomMeasure hle
  have _ := isProbabilityMeasure_coordDrawMeasure hle
  have hn_l : 0 < n_l := Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hr
  have hn : 0 < n := hn_l.trans_le hle
  have hratio_le : (n_l : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr hn)]; exact_mod_cast hle
  have hξ2_ratio : ξ ^ 2 ≤ (n_l : ℝ) / (n : ℝ) := by
    have hsq := pow_le_pow_left₀ hξ_pos.le hξ_bound 2
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hξ2_le1 : ξ ^ 2 ≤ 1 := hξ2_ratio.trans hratio_le
  have hξ2_le2 : ξ ^ 2 ≤ 2 := hξ2_le1.trans (by norm_num)
  have hL : 0 < L := hf.lipschitz_pos
  have hM : 0 < M := hm.trans_le hmM
  have hcoef_nn : 0 ≤ ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L) := by
    have h2 : 0 ≤ 2 - ξ ^ 2 := sub_nonneg.mpr hξ2_le2; positivity
  have hc_ge : 0 ≤ coarseContractionFactor ξ m μ 1 M L := by
    rw [coarseContractionFactor_def, one_pow, one_mul, sub_nonneg, div_le_one (by positivity)]
    have hξ4 : ξ ^ 4 ≤ 1 := by nlinarith [sq_nonneg (ξ ^ 2)]
    have hμ_nn : 0 ≤ μ := hf.mu_pos.le
    calc ξ ^ 4 * m * μ ≤ 1 * m * μ := by gcongr
      _ ≤ 1 * M * μ := by gcongr
      _ ≤ 1 * M * L := by gcongr; exact hf.mu_lt_lipschitz.le
      _ = M * L := by ring
  set d0 : CoordDraw n n_l := (nonempty_coordDraw_of_le hle).some
  let F : (k : ℕ) → (ℕ → CoordDraw n n_l) → ℝ :=
    fun k ω ↦ f (simbaUniformRandomIter f hr ξ m L M x0 k ω) - f (minimizer hf)
  have hR_meas : ∀ j : ℕ, Measurable (fun ω : ℕ → CoordDraw n n_l ↦
      coordRestriction (ω j).sample.toEmbedding) := fun j ↦
    (Measurable.of_discrete (f := fun d : CoordDraw n n_l ↦
      coordRestriction d.sample.toEmbedding)).comp (measurable_pi_apply j)
  have hP_meas : ∀ j : ℕ, Measurable (fun ω : ℕ → CoordDraw n n_l ↦
      coordProlongation (ω j).sample.toEmbedding) := fun j ↦
    (Measurable.of_discrete (f := fun d : CoordDraw n n_l ↦
      coordProlongation d.sample.toEmbedding)).comp (measurable_pi_apply j)
  have hpath_le : ∀ j ω, f (simbaUniformRandomIter f hr ξ m L M x0 j ω) ≤ f x0 := fun j ω ↦
    (simbaUniformRandomIter_pathwise_decrease hf hr hξ2_le2 hm hmM x0 hM_init ω j).1
  have hint_iter : ∀ j : ℕ,
      Integrable (fun ω ↦ f (simbaUniformRandomIter f hr ξ m L M x0 j ω))
        (simbaRandomMeasure n n_l) := fun j ↦
    integrable_simbaCoarseIter_of_mem_Icc (simbaRandomMeasure n n_l) hf hr ξ m M 1 x0
      hR_meas hP_meas j (hpath_le j)
  have hF_int : ∀ j : ℕ, Integrable (F j) (simbaRandomMeasure n n_l) := fun j ↦
    (hint_iter j).sub (integrable_const _)
  have hEF : ∀ j : ℕ, ∫ ω, F j ω ∂simbaRandomMeasure n n_l =
      (∫ ω, f (simbaUniformRandomIter f hr ξ m L M x0 j ω) ∂simbaRandomMeasure n n_l) -
        f (minimizer hf) := fun j ↦ by
    simp only [F]
    rw [integral_sub (hint_iter j) (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [← hEF k]
  induction k with
  | zero => simp [F, simbaUniformRandomIter_zero, integral_const, probReal_univ]
  | succ k ih =>
    let xPref : (Fin k → CoordDraw n n_l) → EuclideanSpace ℝ (Fin n) :=
      fun u ↦ simbaUniformRandomIter f hr ξ m L M x0 k (prefixTraj d0 k u)
    let rhs : (ℕ → CoordDraw n n_l) → ℝ := fun ω ↦
      F k ω - (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) *
        ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
          (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2
    have hstep_pt : ∀ ω : ℕ → CoordDraw n n_l, F (k + 1) ω ≤ rhs ω := fun ω ↦ by
      have hdec := (simbaUniformRandomIter_pathwise_decrease hf hr hξ2_le2 hm hmM x0 hM_init ω
        k).2.2
      simp only [F, rhs]; linarith
    have hnorm_meas : Measurable (fun ω : ℕ → CoordDraw n n_l ↦
        ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
          (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2) := by
      have hm_x := measurable_simbaCoarseIter hf.hasLipschitzGrad.continuous_grad hr ξ m L M 1 x0
        hR_meas hP_meas k
      exact (measurable_euclidCLM_comp (hR_meas k)
        (hf.hasLipschitzGrad.continuous_grad.measurable.comp hm_x)).norm.pow_const 2
    have hint_norm : Integrable (fun ω : ℕ → CoordDraw n n_l ↦
        ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
          (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2)
        (simbaRandomMeasure n n_l) :=
      Integrable.of_mem_Icc 0 M hnorm_meas.aemeasurable (ae_of_all _ fun ω ↦ ⟨sq_nonneg _,
        (simbaUniformRandomIter_pathwise_decrease hf hr hξ2_le2 hm hmM x0 hM_init ω k).2.1⟩)
    have hE_le := integral_mono (hF_int (k + 1)) ((hF_int k).sub (hint_norm.const_mul _)) hstep_pt
    have hE_rhs : ∫ ω, rhs ω ∂simbaRandomMeasure n n_l =
        (∫ ω, F k ω ∂simbaRandomMeasure n n_l) -
          (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) *
            ∫ ω, ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
              (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2
              ∂simbaRandomMeasure n n_l := by
      simp only [rhs]; rw [integral_sub (hF_int k) (hint_norm.const_mul _), integral_const_mul]
    have hpref_norm : ∫ ω, ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
        (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2
        ∂simbaRandomMeasure n n_l =
        ((n_l : ℝ) / (n : ℝ)) *
          ∫ ω, ‖gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω)‖ ^ 2
            ∂simbaRandomMeasure n n_l := by
      have hrew : (fun ω : ℕ → CoordDraw n n_l ↦
          ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
            (gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω))‖ ^ 2) =
          fun ω ↦ ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
            (gradient f (xPref fun j : Fin k ↦ ω j.1))‖ ^ 2 := by
        ext ω
        exact congrArg (fun z ↦ ‖euclidCLM (coordRestriction (ω k).sample.toEmbedding)
          (gradient f z)‖ ^ 2)
          (simbaUniformRandomIter_eq_prefixTraj f hr ξ m L M x0 d0 k ω)
      have hrew2 : (fun ω : ℕ → CoordDraw n n_l ↦
          ‖gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω)‖ ^ 2) =
          fun ω ↦ ‖gradient f (xPref fun j : Fin k ↦ ω j.1)‖ ^ 2 := by
        ext ω
        exact congrArg (fun z ↦ ‖gradient f z‖ ^ 2)
          (simbaUniformRandomIter_eq_prefixTraj f hr ξ m L M x0 d0 k ω)
      rw [hrew, integral_simbaRandomMeasure_prefix_step hle k
        (fun u d ↦ ‖euclidCLM (coordRestriction d.sample.toEmbedding) (gradient f (xPref u))‖ ^ 2)]
      simp_rw [integral_coordDraw_norm_sq hn_l hle]
      rw [integral_const_mul, hrew2, integral_simbaRandomMeasure_prefix hle k
        (fun u ↦ ‖gradient f (xPref u)‖ ^ 2)]
    have hgrad_norm_int : Integrable
        (fun ω ↦ ‖gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω)‖ ^ 2)
        (simbaRandomMeasure n n_l) := by
      have hm_x := measurable_simbaCoarseIter hf.hasLipschitzGrad.continuous_grad hr ξ m L M 1 x0
        hR_meas hP_meas k
      exact Integrable.of_mem_Icc 0 M
        ((hf.hasLipschitzGrad.continuous_grad.measurable.comp hm_x).norm.pow_const 2).aemeasurable
        (ae_of_all _ fun ω ↦ ⟨sq_nonneg _, (hf.norm_grad_sq_le_of_le (hpath_le k ω)).trans hM_init⟩)
    have hPL_int : 2 * μ * ∫ ω, F k ω ∂simbaRandomMeasure n n_l ≤
        ∫ ω, ‖gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω)‖ ^ 2
          ∂simbaRandomMeasure n n_l := by
      rw [← integral_const_mul]
      exact integral_mono ((hF_int k).const_mul (2 * μ)) hgrad_norm_int
        (fun ω ↦ hf.two_mul_mu_mul_sub_minimizer_le_norm_grad_sq _)
    have hα_bound : ξ ^ 4 * m / (2 * M * L) ≤
        (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) := by
      have h1 : ξ ^ 2 ≤ ξ ^ 2 * (2 - ξ ^ 2) := by nlinarith [sq_nonneg ξ]
      have h2 : ξ ^ 4 ≤ ξ ^ 2 * ((n_l : ℝ) / (n : ℝ)) := by nlinarith [sq_nonneg ξ]
      calc ξ ^ 4 * m / (2 * M * L)
          ≤ (ξ ^ 2 * ((n_l : ℝ) / (n : ℝ))) * m / (2 * M * L) := by gcongr
        _ = (ξ ^ 2 * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) := by ring
        _ ≤ (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) := by gcongr
    have hEFk_nn : 0 ≤ ∫ ω, F k ω ∂simbaRandomMeasure n n_l := by
      rw [hEF k]
      have hle_m := integral_mono (integrable_const _) (hint_iter k) (fun ω ↦ minimizer_le hf _)
      rw [integral_const, probReal_univ, one_smul] at hle_m
      exact sub_nonneg.mpr hle_m
    have hcombine : ∫ ω, rhs ω ∂simbaRandomMeasure n n_l ≤
        coarseContractionFactor ξ m μ 1 M L * ∫ ω, F k ω ∂simbaRandomMeasure n n_l := by
      rw [hE_rhs, hpref_norm, coarseContractionFactor_def, one_pow, one_mul]
      have hstep1 :
          (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) *
            (2 * μ * ∫ ω, F k ω ∂simbaRandomMeasure n n_l) ≤
          (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) *
            ∫ ω, ‖gradient f (simbaUniformRandomIter f hr ξ m L M x0 k ω)‖ ^ 2
              ∂simbaRandomMeasure n n_l :=
        mul_le_mul_of_nonneg_left hPL_int (mul_nonneg hcoef_nn (by positivity))
      have hstep2 :
          (ξ ^ 4 * m / (2 * M * L)) * (2 * μ * ∫ ω, F k ω ∂simbaRandomMeasure n n_l) ≤
          (ξ ^ 2 * (2 - ξ ^ 2) * m / (2 * M * L)) * ((n_l : ℝ) / (n : ℝ)) *
            (2 * μ * ∫ ω, F k ω ∂simbaRandomMeasure n n_l) :=
        mul_le_mul_of_nonneg_right hα_bound (mul_nonneg (by linarith [hf.mu_pos]) hEFk_nn)
      have hid : (1 - ξ ^ 4 * m * μ / (M * L)) * ∫ ω, F k ω ∂simbaRandomMeasure n n_l =
          (∫ ω, F k ω ∂simbaRandomMeasure n n_l) -
            (ξ ^ 4 * m / (2 * M * L)) * (2 * μ * ∫ ω, F k ω ∂simbaRandomMeasure n n_l) := by
        ring
      linarith [hid, hstep1, hstep2]
    calc ∫ ω, F (k + 1) ω ∂simbaRandomMeasure n n_l
        ≤ ∫ ω, rhs ω ∂simbaRandomMeasure n n_l := hE_le
      _ ≤ coarseContractionFactor ξ m μ 1 M L * ∫ ω, F k ω ∂simbaRandomMeasure n n_l := hcombine
      _ ≤ coarseContractionFactor ξ m μ 1 M L *
            (coarseContractionFactor ξ m μ 1 M L ^ k * (f x0 - f (minimizer hf))) :=
          mul_le_mul_of_nonneg_left ih hc_ge
      _ = coarseContractionFactor ξ m μ 1 M L ^ (k + 1) * (f x0 - f (minimizer hf)) := by
          rw [pow_succ']; ring

/-- Unconditional convergence of expected objective values to `f (minimizer hf)` under
Definition 2.1 i.i.d. uniform coordinate sampling without replacement (for strict subspace
dimension `n_l < n`). -/
theorem simbaUniformRandomIter_expected_tendsto {n n_l r : ℕ} {μ L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : IsStronglyConvexSmooth μ L f)
    (hr : r + 1 ≤ n_l) (hlt : n_l < n) {ξ m M : ℝ}
    (hξ_pos : 0 < ξ) (hξ_bound : ξ ≤ Real.sqrt ((n_l : ℝ) / (n : ℝ)))
    (hm : 0 < m) (hmM : m ≤ M) (x0 : EuclideanSpace ℝ (Fin n))
    (hM_init : 2 * L * (f x0 - f (minimizer hf)) ≤ M) :
    Filter.Tendsto
      (fun k ↦ ∫ ω, f (simbaUniformRandomIter f hr ξ m L M x0 k ω) ∂simbaRandomMeasure n n_l)
      Filter.atTop (nhds (f (minimizer hf))) := by
  have _ := isProbabilityMeasure_simbaRandomMeasure hlt.le
  have hlt1 : ξ < 1 := by
    have hdiv_lt : (n_l : ℝ) / (n : ℝ) < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr ((Nat.lt_of_lt_of_le (Nat.zero_lt_succ r) hr).trans hlt))]
      exact_mod_cast hlt
    have hsqrt_lt : Real.sqrt ((n_l : ℝ) / (n : ℝ)) < 1 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by positivity) hdiv_lt
    exact hξ_bound.trans_lt hsqrt_lt
  have hc_mem := coarseContractionFactor_mem_Ioo hf.mu_pos hf.mu_lt_lipschitz hm hmM hξ_pos hlt1
  have hR_meas : ∀ j : ℕ, Measurable (fun ω : ℕ → CoordDraw n n_l ↦
      coordRestriction (ω j).sample.toEmbedding) := fun j ↦
    (Measurable.of_discrete (f := fun d : CoordDraw n n_l ↦
      coordRestriction d.sample.toEmbedding)).comp (measurable_pi_apply j)
  have hP_meas : ∀ j : ℕ, Measurable (fun ω : ℕ → CoordDraw n n_l ↦
      coordProlongation (ω j).sample.toEmbedding) := fun j ↦
    (Measurable.of_discrete (f := fun d : CoordDraw n n_l ↦
      coordProlongation d.sample.toEmbedding)).comp (measurable_pi_apply j)
  have hξ2_le2 : ξ ^ 2 ≤ 2 := by nlinarith
  have hnonneg : ∀ k, 0 ≤
      (∫ ω, f (simbaUniformRandomIter f hr ξ m L M x0 k ω) ∂simbaRandomMeasure n n_l) -
        f (minimizer hf) := fun k ↦ by
    have hint_k := integrable_simbaCoarseIter_of_mem_Icc (simbaRandomMeasure n n_l) hf hr ξ m M 1
      x0 hR_meas hP_meas k fun ω ↦
        (simbaUniformRandomIter_pathwise_decrease hf hr hξ2_le2 hm hmM x0 hM_init ω k).1
    have hle_m := integral_mono (integrable_const _) hint_k (fun ω ↦ minimizer_le hf _)
    rw [integral_const, probReal_univ, one_smul] at hle_m
    exact sub_nonneg.mpr hle_m
  have hsub_tend := tendsto_suboptimality_of_geometric hc_mem hnonneg
    (simbaUniformRandomIter_expected_suboptimality_le hf hr hlt.le hξ_pos hξ_bound hm hmM x0
      hM_init)
  simpa using hsub_tend.add_const (f (minimizer hf))

end RandomizedCoarseSteps

end

end Papers.arxiv_2309_05309

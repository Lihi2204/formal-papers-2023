module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianjin Yang, Houman Owhadi, "A Minibatch
   Method for Solving Nonlinear PDEs with Gaussian Processes", arXiv:2306.00307,
   https://arxiv.org/abs/2306.00307, DOI: https://doi.org/10.1137/23m1576372. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.RandomizedStopping
public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2306_00307.WeakConvexity

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Algorithmic Stability of Mini-Batch Proximal Updates (`arXiv:2306.00307`, Section 3.2)

This module formalizes Section 3.2 (the replace-one stability framework) and Appendix Lemma
`\label{nlstles}` for Xianjin Yang and Houman Owhadi, *A Minibatch Method for Solving Nonlinear PDEs
with Gaussian Processes* (`arXiv:2306.00307`, `StochasticGP.tex`):

1. **Uniform single-sample and i.i.d. mini-batch tuple measures**:
   `ProbabilityTheory.uniformFinMeasure N hN`, `uniformBatchMeasure` (`Measure.pi`),
   `replaceEntry` (`Function.update`), `tupleAvgModel`, and `modelProx`.
2. **Algorithmic stability (`IsModelProxStableAt`, `IsModelProxStable`) and generalization bound
   (Lemma `\label{mmberdb}`)**:
   `integral_tupleAvgModel_sub_expectation`, `abs_expectation_tupleAvgModel_sub_expectation_le`,
   and `expectation_sub_tupleAvgModel_le`, proved by exact measure-preserving coordinate swap
   on `uniformBatchMeasure N M hN`.
3. **Stability of the GP mini-batch proximal operator (Lemma `\label{nlstles}`)**:
   a priori `‖uHat‖` bound (`norm_modelProx_sampleObj_le`), Lipschitz bound on compact
   `B ×ˢ Optimization.productSet X` (`abs_sampleObj_sub_le`), pointwise replace-one stability
   (`norm_modelProx_sub_replaceEntry_le`), and uniform stability
   `exists_isModelProxStable_sampleObj` (`ε = C / (M * min lam (gamma - U_f * H_f))`).

## Main declarations

- `uniformBatchMeasure`, `replaceEntry`, `tupleAvgModel`, `modelProx`.
- `IsModelProxStableAt`, `IsModelProxStable`.
- `integral_tupleAvgModel_sub_expectation`, `abs_expectation_tupleAvgModel_sub_expectation_le`,
  `expectation_sub_tupleAvgModel_le`.
- `norm_modelProx_sampleObj_le`, `norm_modelProx_sub_replaceEntry_le`,
  `exists_isModelProxStable_sampleObj`.

## Source correspondence

- Subsection `\label{subsecStab}` (`lines 550–558`, Eq. `\label{defhprox}`):
  `uniformBatchMeasure`, `replaceEntry`, `tupleAvgModel`, `modelProx`,
  `IsModelProxStableAt`, `IsModelProxStable`.
- Lemma `\label{mmberdb}` (`lines 561–588`, Eq. `\label{l23eq00}`):
  `abs_expectation_tupleAvgModel_sub_expectation_le`.
- Lemma `\label{nlstles}` (`lines 650–662` & `1193–1246`, Eq. `\label{nonepsdef}`):
  `norm_modelProx_sub_replaceEntry_le`, `exists_isModelProxStable_sampleObj`.

## Formalization Notes

None for these statements, with two faithful generalizations/precisions:
1. Lemma `\label{nlstles}` in the paper writes `M ≤ N` and (in its proof, line 1199) `γ > 1`;
   neither hypothesis is needed for i.i.d. uniform sampling with replacement, so both are dropped,
   yielding a strictly stronger theorem for all `0 < M`, `0 < N`, and `U_f * H_f < γ`.
2. In the proof of Lemma `\label{nlstles}` (line 1214), Lipschitzness of `f i` on compact convex
   `X i` uses `ContDiff ℝ 1 (f i)` from Assumption `\label{hypf}` (`RegularObservations`); hence
   the stability constant `C` naturally depends on `(f, X)` as well as `(β, λ, L, U_f, diam X)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_00307

open Filter MeasureTheory Set
open scoped BigOperators ENNReal ProbabilityTheory

/-! ### Uniform sampling measures, replace-one perturbation, and proximal operator -/

section SamplingAndProx

/-- I.i.d. uniform mini-batch product measure on tuples `Fin M → Fin N` for `0 < N`. -/
def uniformBatchMeasure (N M : ℕ) (hN : 0 < N) : Measure (Fin M → Fin N) :=
  Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.uniformFinMeasure N hN)

/-- Definitional unfolding of `uniformBatchMeasure`. -/
theorem uniformBatchMeasure_def (N M : ℕ) (hN : 0 < N) :
    uniformBatchMeasure N M hN =
      Measure.pi (fun _ : Fin M ↦ ProbabilityTheory.uniformFinMeasure N hN) := by
  rfl

/-- `uniformBatchMeasure N M hN` is a probability measure. -/
instance instIsProbabilityMeasureUniformBatchMeasure (N M : ℕ) (hN : 0 < N) :
    IsProbabilityMeasure (uniformBatchMeasure N M hN) := by
  rw [uniformBatchMeasure_def]
  infer_instance

/-- Replacing the `i`-th entry of `batch : Fin M → Fin N` with `ξ' : Fin N`
(`I_{(i)}` in Section 3.2). -/
def replaceEntry {M N : ℕ} (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N) : Fin M → Fin N :=
  Function.update batch i ξ'

/-- Definitional unfolding of `replaceEntry`. -/
theorem replaceEntry_def {M N : ℕ} (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N) :
    replaceEntry batch i ξ' = Function.update batch i ξ' := by rfl

/-- Coordinate at the replaced index `i`. -/
@[simp, grind =]
theorem replaceEntry_same {M N : ℕ} (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N) :
    replaceEntry batch i ξ' i = ξ' := by
  rw [replaceEntry_def]
  exact Function.update_self i ξ' batch

/-- Coordinate away from the replaced index `i`. -/
@[simp, grind =]
theorem replaceEntry_of_ne {M N : ℕ} (batch : Fin M → Fin N) {i j : Fin M}
    (hji : j ≠ i) (ξ' : Fin N) :
    replaceEntry batch i ξ' j = batch j := by
  rw [replaceEntry_def]
  exact Function.update_of_ne hji ξ' batch

/-- Restoring the original entry `batch i` at index `i` recovers `batch`. -/
@[simp]
theorem replaceEntry_idem_self {M N : ℕ} (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N) :
    replaceEntry (replaceEntry batch i ξ') i (batch i) = batch := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Empirical tuple average `ψ(u, z; batch) = M⁻¹ ∑ j, ψ u z (batch j)` (`line 552`). -/
def tupleAvgModel {U : Type*} {N : ℕ} {n : Fin N → ℕ}
    (ψ : U → LatentSpace n → Fin N → ℝ) {M : ℕ} (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) : ℝ :=
  (M : ℝ)⁻¹ * ∑ j : Fin M, ψ u z (batch j)

/-- Definitional unfolding of `tupleAvgModel`. -/
theorem tupleAvgModel_def {U : Type*} {N : ℕ} {n : Fin N → ℕ}
    (ψ : U → LatentSpace n → Fin N → ℝ) {M : ℕ} (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) :
    tupleAvgModel ψ batch u z = (M : ℝ)⁻¹ * ∑ j : Fin M, ψ u z (batch j) := by rfl

/-- On `sampleObj` with `0 < M`, `tupleAvgModel` equals `miniBatchTupleObj`. -/
theorem tupleAvgModel_sampleObj {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    {N : ℕ} {n : Fin N → ℕ}
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {M : ℕ} (hM : 0 < M) (batch : Fin M → Fin N)
    (u : U) (z : LatentSpace n) :
    tupleAvgModel (sampleObj phi f y lam beta) batch u z =
      miniBatchTupleObj phi f y lam beta batch u z := by
  rw [tupleAvgModel_def, miniBatchTupleObj_eq_avg_sampleObj phi f y lam beta hM batch u z]

/-- Proximal mini-batch model operator `\widetilde{prox}_{ψ/γ}^I(z̄)` (`\label{defhprox}`,
line 555): selects a minimizer of `(u, z) ↦ tupleAvgModel ψ batch u z + (γ / 2) * ‖z - z̄‖ ^ 2`
over `Set.univ ×ˢ Optimization.productSet X` whenever one exists, and defaults to `(0, z̄)`
otherwise. -/
def modelProx {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) {M : ℕ} (batch : Fin M → Fin N) (zBar : LatentSpace n) :
    U × LatentSpace n :=
  let obj : U × LatentSpace n → ℝ := fun p ↦
    tupleAvgModel ψ batch p.1 p.2 + (gamma / 2) * ‖p.2 - zBar‖ ^ 2
  @dite (U × LatentSpace n)
    (∃ p ∈ Set.univ ×ˢ Optimization.productSet X, IsMinOn obj (Set.univ ×ˢ Optimization.productSet
    X) p)
    (Classical.propDecidable _)
    (fun h ↦ Classical.choose h)
    (fun _ ↦ (0, zBar))

/-- Definitional unfolding of `modelProx`. -/
theorem modelProx_def {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) {M : ℕ} (batch : Fin M → Fin N) (zBar : LatentSpace n) :
    modelProx ψ X gamma batch zBar =
      @dite (U × LatentSpace n)
        (∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
          IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
            (Set.univ ×ˢ Optimization.productSet X) p)
        (Classical.propDecidable _)
        (fun h ↦ Classical.choose h)
        (fun _ ↦ (0, zBar)) := by rfl

/-- Feasibility of the second component `(modelProx ...).2 ∈ Optimization.productSet X` whenever a
constrained minimizer exists. -/
theorem modelProx_snd_mem {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    {ψ : U → LatentSpace n → Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {gamma : ℝ} {M : ℕ} {batch : Fin M → Fin N} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    (modelProx ψ X gamma batch zBar).2 ∈ Optimization.productSet X := by
  rw [modelProx_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).1.2

/-- Optimality of `modelProx` whenever a constrained minimizer exists. -/
theorem isMinOn_modelProx {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    {ψ : U → LatentSpace n → Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {gamma : ℝ} {M : ℕ} {batch : Fin M → Fin N} {zBar : LatentSpace n}
    (hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p) :
    IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (modelProx ψ X gamma batch zBar) := by
  rw [modelProx_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec hex).2

/-- Uniqueness identification for `modelProx` when the minimizer is unique. -/
theorem modelProx_eq_of_unique {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    {ψ : U → LatentSpace n → Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {gamma : ℝ} {M : ℕ} {batch : Fin M → Fin N} {zBar : LatentSpace n}
    {uHat : U} {zHat : LatentSpace n}
    (huniq : ∃! p : U × LatentSpace n, p ∈ Set.univ ×ˢ Optimization.productSet X ∧
      IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p)
    (hzHat : zHat ∈ Optimization.productSet X)
    (hmin : IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (uHat, zHat)) :
    modelProx ψ X gamma batch zBar = (uHat, zHat) := by
  have hex : ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn (fun q ↦ tupleAvgModel ψ batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p :=
    ⟨(uHat, zHat), ⟨Set.mem_univ _, hzHat⟩, hmin⟩
  have hspec := isMinOn_modelProx hex
  have hmem := modelProx_snd_mem hex
  exact huniq.unique ⟨⟨Set.mem_univ _, hmem⟩, hspec⟩ ⟨⟨Set.mem_univ _, hzHat⟩, hmin⟩

end SamplingAndProx

/-! ### Algorithmic stability and Lemma `mmberdb` -/

section StabilityAndMMBERDB

/-- Pointwise `ε`-stability of `modelProx ψ X gamma` at `zBar` (`lines 556–558`):
`0 < ε` and `|E_{I, I', i}[ψ(uHat_I, zHat_I; ξ'_i) - ψ(uHat_{I_(i)}, zHat_{I_(i)}; ξ'_i)]| ≤ ε`. -/
def IsModelProxStableAt {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (hN : 0 < N) (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) (M : ℕ) (hM : 0 < M) (zBar : LatentSpace n) (eps : ℝ) : Prop :=
  0 < eps ∧
    |∫ p : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
      (ψ (modelProx ψ X gamma p.1.1 zBar).1 (modelProx ψ X gamma p.1.1 zBar).2 (p.1.2 p.2) -
        ψ (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).1
          (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).2
          (p.1.2 p.2))
      ∂(((uniformBatchMeasure N M hN).prod (uniformBatchMeasure N M hN)).prod
        (ProbabilityTheory.uniformFinMeasure M hM))| ≤ eps

/-- Definitional unfolding of `IsModelProxStableAt`. -/
theorem isModelProxStableAt_def {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (hN : 0 < N) (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) (M : ℕ) (hM : 0 < M) (zBar : LatentSpace n) (eps : ℝ) :
    IsModelProxStableAt hN ψ X gamma M hM zBar eps =
      (0 < eps ∧
        |∫ p : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
          (ψ (modelProx ψ X gamma p.1.1 zBar).1 (modelProx ψ X gamma p.1.1 zBar).2 (p.1.2 p.2) -
            ψ (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).1
              (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).2
              (p.1.2 p.2))
          ∂(((uniformBatchMeasure N M hN).prod (uniformBatchMeasure N M hN)).prod
            (ProbabilityTheory.uniformFinMeasure M hM))| ≤ eps) := by rfl

/-- Uniform `ε`-stability of `modelProx ψ X gamma` over all `zBar ∈ Optimization.productSet X`. -/
def IsModelProxStable {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (hN : 0 < N) (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) (M : ℕ) (hM : 0 < M) (eps : ℝ) : Prop :=
  ∀ zBar ∈ Optimization.productSet X, IsModelProxStableAt hN ψ X gamma M hM zBar eps

/-- Definitional unfolding of `IsModelProxStable`. -/
theorem isModelProxStable_def {U : Type*} [NormedAddCommGroup U] {N : ℕ} {n : Fin N → ℕ}
    (hN : 0 < N) (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) (M : ℕ) (hM : 0 < M) (eps : ℝ) :
    IsModelProxStable hN ψ X gamma M hM eps =
      (∀ zBar ∈ Optimization.productSet X, IsModelProxStableAt hN ψ X gamma M hM zBar eps) := by rfl

private lemma integrable_of_finite {α : Type*} [MeasurableSpace α] [Finite α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ] (g : α → ℝ) :
    Integrable g μ := by
  let _ := Fintype.ofFinite α
  have hmeas : Measurable g := Measurable.of_discrete
  have hbd : ∃ C : ℝ, ∀ x : α, ‖g x‖ ≤ C := by
    refine ⟨∑ x : α, ‖g x‖, fun x ↦ ?_⟩
    exact Finset.single_le_sum (fun y _ ↦ norm_nonneg (g y)) (Finset.mem_univ x)
  rcases hbd with ⟨C, hC⟩
  exact (integrable_const C).mono' hmeas.aestronglyMeasurable (Eventually.of_forall hC)

private def swapBatchEquiv {M N : ℕ} (i : Fin M) :
    ((Fin M → Fin N) × Fin N) ≃ ((Fin M → Fin N) × Fin N) where
  toFun p := (replaceEntry p.1 i p.2, p.1 i)
  invFun p := (replaceEntry p.1 i p.2, p.1 i)
  left_inv p := Prod.ext (replaceEntry_idem_self p.1 i p.2) (replaceEntry_same p.1 i p.2)
  right_inv p := Prod.ext (replaceEntry_idem_self p.1 i p.2) (replaceEntry_same p.1 i p.2)

private lemma uniformBatchMeasure_apply_singleton {N M : ℕ} (hN : 0 < N)
    (batch : Fin M → Fin N) :
    uniformBatchMeasure N M hN {batch} = ((N : ℝ≥0∞)⁻¹) ^ M := by
  rw [uniformBatchMeasure_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [ProbabilityTheory.uniformFinMeasure_apply_singleton,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma measurePreserving_swapBatch {M N : ℕ} (hN : 0 < N) (i : Fin M) :
    MeasurePreserving (swapBatchEquiv (M := M) (N := N) i)
      ((uniformBatchMeasure N M hN).prod (ProbabilityTheory.uniformFinMeasure N hN))
      ((uniformBatchMeasure N M hN).prod (ProbabilityTheory.uniformFinMeasure N hN)) := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine Measure.ext_of_singleton fun p ↦ ?_
  have hpre : swapBatchEquiv i ⁻¹' {p} = {swapBatchEquiv i p} := by
    ext q
    constructor
    · intro hq
      have hq' : swapBatchEquiv i q = p := by simpa using hq
      have := congrArg (swapBatchEquiv i) hq'
      simpa [swapBatchEquiv] using this
    · intro hq
      have hq' : q = swapBatchEquiv i p := by simpa using hq
      subst hq'
      simp [swapBatchEquiv]
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton p), hpre]
  rcases p with ⟨batch, ξ⟩
  have h1 :
      ((uniformBatchMeasure N M hN).prod (ProbabilityTheory.uniformFinMeasure N hN)) {(batch, ξ)} =
        ((N : ℝ≥0∞)⁻¹) ^ M * (N : ℝ≥0∞)⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBatchMeasure_apply_singleton hN batch,
      ProbabilityTheory.uniformFinMeasure_apply_singleton]
  have h2 :
      ((uniformBatchMeasure N M hN).prod (ProbabilityTheory.uniformFinMeasure N hN))
          {swapBatchEquiv i (batch, ξ)} =
        ((N : ℝ≥0∞)⁻¹) ^ M * (N : ℝ≥0∞)⁻¹ := by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod,
      uniformBatchMeasure_apply_singleton hN _,
      ProbabilityTheory.uniformFinMeasure_apply_singleton]
  rw [h1, h2]

private lemma integral_eval_uniformBatchMeasure {N M : ℕ} (hN : 0 < N) (i : Fin M)
    (g : Fin N → ℝ) :
    ∫ batch', g (batch' i) ∂(uniformBatchMeasure N M hN) =
      ∫ ξ', g ξ' ∂(ProbabilityTheory.uniformFinMeasure N hN) := by
  have hmp : MeasurePreserving (fun batch' : Fin M → Fin N ↦ batch' i)
      (uniformBatchMeasure N M hN) (ProbabilityTheory.uniformFinMeasure N hN) := by
    rw [uniformBatchMeasure_def]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦
      ProbabilityTheory.uniformFinMeasure N hN) i
  rw [← hmp.map_eq,
    integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]

/-- Exact stability-gap representation (Equation `\label{l23eq0}` and lines 582–585 of
Lemma `\label{mmberdb}`): the expected difference between the mini-batch empirical value and the
population expectation at `modelProx` equals the negative of the replace-one stability integral. -/
theorem integral_tupleAvgModel_sub_expectation {U : Type*} [NormedAddCommGroup U]
    {N : ℕ} {n : Fin N → ℕ} (hN : 0 < N)
    (ψ : U → LatentSpace n → Fin N → ℝ)
    (X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i))))
    (gamma : ℝ) {M : ℕ} (hM : 0 < M) (zBar : LatentSpace n) :
    ∫ batch : Fin M → Fin N,
        (tupleAvgModel ψ batch (modelProx ψ X gamma batch zBar).1
            (modelProx ψ X gamma batch zBar).2 -
          ∫ ξ : Fin N,
            ψ (modelProx ψ X gamma batch zBar).1 (modelProx ψ X gamma batch zBar).2 ξ
              ∂(ProbabilityTheory.uniformFinMeasure N hN))
        ∂(uniformBatchMeasure N M hN) =
      -(∫ p : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
          (ψ (modelProx ψ X gamma p.1.1 zBar).1 (modelProx ψ X gamma p.1.1 zBar).2 (p.1.2 p.2) -
            ψ (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).1
              (modelProx ψ X gamma (replaceEntry p.1.1 p.2 (p.1.2 p.2)) zBar).2
              (p.1.2 p.2))
          ∂(((uniformBatchMeasure N M hN).prod (uniformBatchMeasure N M hN)).prod
            (ProbabilityTheory.uniformFinMeasure M hM))) := by
  let P_batch := uniformBatchMeasure N M hN
  let P_samp := ProbabilityTheory.uniformFinMeasure N hN
  let hat : (Fin M → Fin N) → U × LatentSpace n := fun batch ↦ modelProx ψ X gamma batch zBar
  let g : (Fin M → Fin N) → Fin N → ℝ := fun batch ξ ↦ ψ (hat batch).1 (hat batch).2 ξ
  have hg_int_batch : ∀ i : Fin M, Integrable (fun batch ↦ g batch (batch i)) P_batch := fun i ↦
    integrable_of_finite P_batch _
  have hg_int_exp : Integrable (fun batch ↦ ∫ ξ, g batch ξ ∂P_samp) P_batch :=
    integrable_of_finite P_batch _
  have h1_int : Integrable (fun batch ↦ tupleAvgModel ψ batch (hat batch).1 (hat batch).2)
      P_batch := integrable_of_finite P_batch _
  have h_emp :
      ∫ batch, tupleAvgModel ψ batch (hat batch).1 (hat batch).2 ∂P_batch =
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ p : (Fin M → Fin N) × Fin N, g (replaceEntry p.1 i p.2) p.2 ∂(P_batch.prod P_samp) := by
    have hfun : (fun batch ↦ tupleAvgModel ψ batch (hat batch).1 (hat batch).2) =
        fun batch ↦ (M : ℝ)⁻¹ * ∑ i : Fin M, g batch (batch i) := by
      ext batch
      simp [tupleAvgModel_def, g]
    rw [hfun, integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ hg_int_batch i)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hprod_id :
        ∫ p : (Fin M → Fin N) × Fin N, g p.1 (p.1 i) ∂(P_batch.prod P_samp) =
          ∫ batch, g batch (batch i) ∂P_batch := by
      have hint : Integrable (fun p : (Fin M → Fin N) × Fin N ↦ g p.1 (p.1 i))
          (P_batch.prod P_samp) := integrable_of_finite (P_batch.prod P_samp) _
      rw [integral_prod _ hint]
      simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hprod_id]
    have hmp := measurePreserving_swapBatch (M := M) hN i
    have hswap :
        ∫ p : (Fin M → Fin N) × Fin N, g p.1 (p.1 i) ∂(P_batch.prod P_samp) =
          ∫ p : (Fin M → Fin N) × Fin N, g (replaceEntry p.1 i p.2) p.2
            ∂(P_batch.prod P_samp) := by
      conv_lhs => rw [← hmp.map_eq]
      rw [integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
      simp only [swapBatchEquiv, Equiv.coe_fn_mk, replaceEntry_same]
      rfl
    exact hswap
  have h_pop :
      ∫ batch, (∫ ξ, g batch ξ ∂P_samp) ∂P_batch =
        (M : ℝ)⁻¹ * ∑ _i : Fin M,
          ∫ p : (Fin M → Fin N) × Fin N, g p.1 p.2 ∂(P_batch.prod P_samp) := by
    have hprod_pop :
        ∫ p : (Fin M → Fin N) × Fin N, g p.1 p.2 ∂(P_batch.prod P_samp) =
          ∫ batch, (∫ ξ, g batch ξ ∂P_samp) ∂P_batch := by
      have hint : Integrable (fun p : (Fin M → Fin N) × Fin N ↦ g p.1 p.2)
          (P_batch.prod P_samp) := integrable_of_finite (P_batch.prod P_samp) _
      exact integral_prod (fun p : (Fin M → Fin N) × Fin N ↦ g p.1 p.2) hint
    rw [← hprod_pop]
    have hMne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hMne]
  have h_rhs :
      ∫ p : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
          (g p.1.1 (p.1.2 p.2) - g (replaceEntry p.1.1 p.2 (p.1.2 p.2)) (p.1.2 p.2))
          ∂((P_batch.prod P_batch).prod (ProbabilityTheory.uniformFinMeasure M hM)) =
        (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ q : (Fin M → Fin N) × Fin N,
            (g q.1 q.2 - g (replaceEntry q.1 i q.2) q.2) ∂(P_batch.prod P_samp) := by
    have hint_rhs :
        Integrable (fun p : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M ↦
          g p.1.1 (p.1.2 p.2) - g (replaceEntry p.1.1 p.2 (p.1.2 p.2)) (p.1.2 p.2))
          ((P_batch.prod P_batch).prod (ProbabilityTheory.uniformFinMeasure M hM)) :=
      integrable_of_finite _ _
    rw [integral_prod_symm _ hint_rhs, ProbabilityTheory.integral_uniformFinMeasure M hM]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_ab :
        Integrable (fun ab : (Fin M → Fin N) × (Fin M → Fin N) ↦
          g ab.1 (ab.2 i) - g (replaceEntry ab.1 i (ab.2 i)) (ab.2 i))
          (P_batch.prod P_batch) :=
      integrable_of_finite (P_batch.prod P_batch) _
    rw [integral_prod _ hint_ab]
    have hint_q :
        Integrable (fun q : (Fin M → Fin N) × Fin N ↦
          g q.1 q.2 - g (replaceEntry q.1 i q.2) q.2)
          (P_batch.prod P_samp) :=
      integrable_of_finite (P_batch.prod P_samp) _
    rw [integral_prod _ hint_q]
    refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
    exact integral_eval_uniformBatchMeasure hN i
      (fun ξ ↦ g a ξ - g (replaceEntry a i ξ) ξ)
  rw [integral_sub h1_int hg_int_exp, h_emp, h_pop, h_rhs]
  have hsum_sub :
      (M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ p : (Fin M → Fin N) × Fin N, g (replaceEntry p.1 i p.2) p.2 ∂(P_batch.prod P_samp) -
        (M : ℝ)⁻¹ * ∑ _i : Fin M,
          ∫ p : (Fin M → Fin N) × Fin N, g p.1 p.2 ∂(P_batch.prod P_samp) =
        -((M : ℝ)⁻¹ * ∑ i : Fin M,
          ∫ q : (Fin M → Fin N) × Fin N,
            (g q.1 q.2 - g (replaceEntry q.1 i q.2) q.2) ∂(P_batch.prod P_samp)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hneg :
        ∑ i : Fin M,
            ((∫ q : (Fin M → Fin N) × Fin N,
                g (replaceEntry q.1 i q.2) q.2 ∂(P_batch.prod P_samp)) -
              ∫ q : (Fin M → Fin N) × Fin N, g q.1 q.2 ∂(P_batch.prod P_samp)) =
          -(∑ i : Fin M,
            ∫ q : (Fin M → Fin N) × Fin N,
              (g q.1 q.2 - g (replaceEntry q.1 i q.2) q.2) ∂(P_batch.prod P_samp)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi1 : Integrable (fun q : (Fin M → Fin N) × Fin N ↦ g q.1 q.2)
          (P_batch.prod P_samp) := integrable_of_finite _ _
      have hi2 : Integrable (fun q : (Fin M → Fin N) × Fin N ↦ g (replaceEntry q.1 i q.2) q.2)
          (P_batch.prod P_samp) := integrable_of_finite _ _
      rw [integral_sub hi1 hi2]
      ring
    rw [hneg, mul_neg]
  exact hsum_sub

/-- **Lemma `mmberdb`** (`\label{l23eq00}`, lines 561–588): if `modelProx ψ X gamma` is
`ε`-stable at `zBar`, then
`|E_I[ψ(uHat, zHat; I) - E_ξ[ψ(uHat, zHat; ξ)]]| ≤ ε`. -/
theorem abs_expectation_tupleAvgModel_sub_expectation_le {U : Type*} [NormedAddCommGroup U]
    {N : ℕ} {n : Fin N → ℕ} (hN : 0 < N)
    {ψ : U → LatentSpace n → Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {gamma : ℝ} {M : ℕ} (hM : 0 < M) {zBar : LatentSpace n} {eps : ℝ}
    (hstab : IsModelProxStableAt hN ψ X gamma M hM zBar eps) :
    |∫ batch : Fin M → Fin N,
        (tupleAvgModel ψ batch (modelProx ψ X gamma batch zBar).1
            (modelProx ψ X gamma batch zBar).2 -
          ∫ ξ : Fin N,
            ψ (modelProx ψ X gamma batch zBar).1 (modelProx ψ X gamma batch zBar).2 ξ
              ∂(ProbabilityTheory.uniformFinMeasure N hN))
        ∂(uniformBatchMeasure N M hN)| ≤ eps := by
  rw [integral_tupleAvgModel_sub_expectation hN ψ X gamma hM zBar, abs_neg]
  exact hstab.2

/-- One-sided consequence of Lemma `mmberdb`:
`E_I[E_ξ[ψ(uHat, zHat; ξ)] - ψ(uHat, zHat; I)] ≤ ε`. -/
theorem expectation_sub_tupleAvgModel_le {U : Type*} [NormedAddCommGroup U]
    {N : ℕ} {n : Fin N → ℕ} (hN : 0 < N)
    {ψ : U → LatentSpace n → Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    {gamma : ℝ} {M : ℕ} (hM : 0 < M) {zBar : LatentSpace n} {eps : ℝ}
    (hstab : IsModelProxStableAt hN ψ X gamma M hM zBar eps) :
    ∫ batch : Fin M → Fin N,
        ((∫ ξ : Fin N,
            ψ (modelProx ψ X gamma batch zBar).1 (modelProx ψ X gamma batch zBar).2 ξ
              ∂(ProbabilityTheory.uniformFinMeasure N hN)) -
          tupleAvgModel ψ batch (modelProx ψ X gamma batch zBar).1
            (modelProx ψ X gamma batch zBar).2)
        ∂(uniformBatchMeasure N M hN) ≤ eps := by
  have hneg_eq :
      ∫ batch : Fin M → Fin N,
          ((∫ ξ : Fin N,
              ψ (modelProx ψ X gamma batch zBar).1 (modelProx ψ X gamma batch zBar).2 ξ
                ∂(ProbabilityTheory.uniformFinMeasure N hN)) -
            tupleAvgModel ψ batch (modelProx ψ X gamma batch zBar).1
              (modelProx ψ X gamma batch zBar).2)
          ∂(uniformBatchMeasure N M hN) =
        -(∫ batch : Fin M → Fin N,
            (tupleAvgModel ψ batch (modelProx ψ X gamma batch zBar).1
                (modelProx ψ X gamma batch zBar).2 -
              ∫ ξ : Fin N,
                ψ (modelProx ψ X gamma batch zBar).1 (modelProx ψ X gamma batch zBar).2 ξ
                  ∂(ProbabilityTheory.uniformFinMeasure N hN))
            ∂(uniformBatchMeasure N M hN)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun batch ↦ by ring)
  rw [hneg_eq]
  exact (neg_le_abs _).trans (abs_expectation_tupleAvgModel_sub_expectation_le hN hM hstab)

end StabilityAndMMBERDB

/-! ### Stability of GP mini-batch proximal updates (Lemma `nlstles`) -/

section StabilityNLSTLES

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
variable {N : ℕ} {n : Fin N → ℕ}

private lemma norm_le_base_add_diam {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))}
    (hXc : ∀ i, IsCompact (X i)) (z₀ : LatentSpace n) (hz₀ : z₀ ∈ Optimization.productSet X)
    {z : LatentSpace n} (hz : z ∈ Optimization.productSet X) :
    ‖z‖ ≤ ‖z₀‖ + Metric.diam (Optimization.productSet X) := by
  have hbd : Bornology.IsBounded (Optimization.productSet X) := (isCompact_productSet hXc).isBounded
  have hdist : ‖z - z₀‖ ≤ Metric.diam (Optimization.productSet X) := by
    simpa only [dist_eq_norm] using Metric.dist_le_diam_of_mem hbd hz hz₀
  calc ‖z‖ = ‖(z - z₀) + z₀‖ := by abel_nf
    _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
    _ = ‖z₀‖ + ‖z - z₀‖ := add_comm _ _
    _ ≤ ‖z₀‖ + Metric.diam (Optimization.productSet X) := add_le_add_right hdist _

private lemma norm_coord_le (z : LatentSpace n) (i : Fin N) : ‖z i‖ ≤ ‖z‖ := by
  have hsq : ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    have hz : ‖z‖ ^ 2 = ∑ k : Fin N, ‖z k‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]
    rw [hz]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖z k‖) (Finset.mem_univ i)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg z)).2

private lemma norm_modelProx_sampleObj_exists
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ) (y : Fin N → ℝ)
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (gamma : ℝ) {M : ℕ} (hM : 0 < M)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : ∀ i, ContinuousOn (f i) (X i))
    (batch : Fin M → Fin N) (zBar : LatentSpace n) :
    ∃ p ∈ Set.univ ×ˢ Optimization.productSet X,
      IsMinOn
        (fun q ↦
          tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
            (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
        (Set.univ ×ˢ Optimization.productSet X) p := by
  obtain ⟨u0, z0, hz0, hmin0⟩ :=
    exists_isMinOn_miniBatchTupleObj phi f y batch hM hlam hbeta gamma zBar hXc hXn hf
  refine ⟨(u0, z0), ⟨Set.mem_univ u0, hz0⟩, ?_⟩
  have hfun :
      (fun q : U × LatentSpace n ↦
        tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
          (gamma / 2) * ‖q.2 - zBar‖ ^ 2) =
      fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2 := by
    ext q
    rw [tupleAvgModel_sampleObj phi f y lam beta hM batch q.1 q.2]
  rw [hfun]
  exact hmin0

omit [CompleteSpace U] in
private lemma norm_fst_le_of_isMinOn_miniBatchTupleObj
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : 0 ≤ gamma) {M : ℕ} (hM : 0 < M)
    (hf : RegularObservations f y X U_f H_f)
    (batch : Fin M → Fin N) {zBar : LatentSpace n} (hzBar : zBar ∈ Optimization.productSet X)
    {R_X : ℝ} (hzBar_le : ‖zBar‖ ≤ R_X) {pHat : U × LatentSpace n}
    (hmin : IsMinOn
      (fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) pHat) :
    ‖pHat.1‖ ≤ Real.sqrt ((beta * R_X ^ 2 + U_f ^ 2) / lam) := by
  have hle :
      miniBatchTupleObj phi f y lam beta batch pHat.1 pHat.2 +
          (gamma / 2) * ‖pHat.2 - zBar‖ ^ 2 ≤
        miniBatchTupleObj phi f y lam beta batch 0 zBar +
          (gamma / 2) * ‖zBar - zBar‖ ^ 2 :=
    hmin (Set.mk_mem_prod (Set.mem_univ (0 : U)) hzBar)
  simp only [miniBatchTupleObj_def, sub_self, norm_zero, zero_pow two_ne_zero,
    mul_zero, add_zero, zero_add] at hle
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have ht2 : 0 ≤ (beta / (2 * (M : ℝ))) *
      ∑ j : Fin M, ‖evalVec (phi (batch j)) pHat.1 - pHat.2 (batch j)‖ ^ 2 := by positivity
  have ht3 : 0 ≤ (2 * (M : ℝ))⁻¹ *
      ∑ j : Fin M, (f (batch j) (pHat.2 (batch j)) - y (batch j)) ^ 2 := by positivity
  have ht4 : 0 ≤ (gamma / 2) * ‖pHat.2 - zBar‖ ^ 2 := by positivity
  have hlhs : (lam / 2) * ‖pHat.1‖ ^ 2 ≤
      (beta / (2 * (M : ℝ))) * ∑ j : Fin M, ‖evalVec (phi (batch j)) 0 - zBar (batch j)‖ ^ 2 +
        (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (zBar (batch j)) - y (batch j)) ^ 2 := by
    linarith
  have hR_nn : 0 ≤ R_X := (norm_nonneg _).trans hzBar_le
  have hsam :
      (beta / (2 * (M : ℝ))) * ∑ j : Fin M, ‖evalVec (phi (batch j)) 0 - zBar (batch j)‖ ^ 2 ≤
        (beta / 2) * R_X ^ 2 := by
    have hsum : ∑ j : Fin M, ‖evalVec (phi (batch j)) 0 - zBar (batch j)‖ ^ 2 ≤
        (M : ℝ) * R_X ^ 2 := by
      calc ∑ j : Fin M, ‖evalVec (phi (batch j)) 0 - zBar (batch j)‖ ^ 2
          = ∑ j : Fin M, ‖zBar (batch j)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [evalVec_zero, zero_sub, norm_neg]
        _ ≤ ∑ _j : Fin M, R_X ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hj : ‖zBar (batch j)‖ ≤ R_X := (norm_coord_le zBar (batch j)).trans hzBar_le
            exact pow_le_pow_left₀ (norm_nonneg _) hj 2
        _ = (M : ℝ) * R_X ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (beta / (2 * (M : ℝ))) *
          ∑ j : Fin M, ‖evalVec (phi (batch j)) 0 - zBar (batch j)‖ ^ 2
        ≤ (beta / (2 * (M : ℝ))) * ((M : ℝ) * R_X ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (div_nonneg hbeta.le (by positivity))
      _ = (beta / 2) * R_X ^ 2 := by field_simp [hMpos.ne']
  have hloss :
      (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (zBar (batch j)) - y (batch j)) ^ 2 ≤
        (1 / 2 : ℝ) * U_f ^ 2 := by
    have hsum : ∑ j : Fin M, (f (batch j) (zBar (batch j)) - y (batch j)) ^ 2 ≤
        (M : ℝ) * U_f ^ 2 := by
      calc ∑ j : Fin M, (f (batch j) (zBar (batch j)) - y (batch j)) ^ 2
          ≤ ∑ _j : Fin M, U_f ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hbd : |f (batch j) (zBar (batch j)) - y (batch j)| ≤ U_f :=
              hf.2.2.2.1 (batch j) (zBar (batch j)) (hzBar (batch j))
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hbd 2
            simpa only [sq_abs] using hsq
        _ = (M : ℝ) * U_f ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc (2 * (M : ℝ))⁻¹ * ∑ j : Fin M, (f (batch j) (zBar (batch j)) - y (batch j)) ^ 2
        ≤ (2 * (M : ℝ))⁻¹ * ((M : ℝ) * U_f ^ 2) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = (1 / 2 : ℝ) * U_f ^ 2 := by field_simp [hMpos.ne']
  have hquad : (lam / 2) * ‖pHat.1‖ ^ 2 ≤ (beta / 2) * R_X ^ 2 + (1 / 2 : ℝ) * U_f ^ 2 := by
    linarith
  have hmul : ‖pHat.1‖ ^ 2 ≤ (beta * R_X ^ 2 + U_f ^ 2) / lam := by
    have h1 := mul_le_mul_of_nonneg_left hquad (div_nonneg zero_le_two hlam.le)
    calc ‖pHat.1‖ ^ 2 = (2 / lam) * ((lam / 2) * ‖pHat.1‖ ^ 2) := by field_simp [hlam.ne']
      _ ≤ (2 / lam) * ((beta / 2) * R_X ^ 2 + (1 / 2 : ℝ) * U_f ^ 2) := h1
      _ = (beta * R_X ^ 2 + U_f ^ 2) / lam := by field_simp [hlam.ne']
  exact Real.le_sqrt_of_sq_le hmul

/-- A priori `‖uHat‖` bound for `(uHat, zHat) = modelProx (sampleObj phi f y lam beta) X gamma
batch zBar` (`\label{bduhnl}`, line 1202), independent of `M`, `batch`, and `gamma ≥ 0`. -/
theorem norm_modelProx_sampleObj_le
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f lam beta gamma : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hgamma : 0 ≤ gamma) {M : ℕ} (hM : 0 < M)
    (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f)
    (batch : Fin M → Fin N) {zBar : LatentSpace n} (hzBar : zBar ∈ Optimization.productSet X) :
    ‖(modelProx (sampleObj phi f y lam beta) X gamma batch zBar).1‖ ≤
      Real.sqrt
        ((beta * (‖(Optimization.nonempty_productSet_iff.mpr hXn).some‖ + Metric.diam
        (Optimization.productSet X)) ^ 2 +
          U_f ^ 2) / lam) := by
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦ (hf.2.2.1 i).continuous.continuousOn
  have hex := norm_modelProx_sampleObj_exists phi f y hlam hbeta gamma hM hXc hXn hcont batch zBar
  refine norm_fst_le_of_isMinOn_miniBatchTupleObj phi hlam hbeta hgamma hM hf batch hzBar
    (norm_le_base_add_diam hXc _ (Optimization.nonempty_productSet_iff.mpr hXn).some_mem hzBar) ?_
  intro q hq
  have hm :
      tupleAvgModel (sampleObj phi f y lam beta) batch
          (modelProx (sampleObj phi f y lam beta) X gamma batch zBar).1
          (modelProx (sampleObj phi f y lam beta) X gamma batch zBar).2 +
        (gamma / 2) * ‖(modelProx (sampleObj phi f y lam beta) X gamma batch zBar).2 - zBar‖ ^ 2 ≤
      tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
        (gamma / 2) * ‖q.2 - zBar‖ ^ 2 :=
    isMinOn_modelProx hex hq
  rwa [tupleAvgModel_sampleObj phi f y lam beta hM batch _ _,
    tupleAvgModel_sampleObj phi f y lam beta hM batch q.1 q.2] at hm

private lemma exists_f_lip_bound
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {U_f H_f : ℝ}
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ∃ G_f : ℝ, 0 ≤ G_f ∧
      ∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
        x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖ := by
  have hex : ∀ i : Fin N, ∃ G_i : ℝ, 0 ≤ G_i ∧
      ∀ x ∈ X i, ‖fderiv ℝ (f i) x‖ ≤ G_i := fun i ↦ by
    have hcont : Continuous (fun x ↦ ‖fderiv ℝ (f i) x‖) :=
      continuous_norm.comp ((hf.2.2.1 i).continuous_fderiv one_ne_zero)
    obtain ⟨x_i, hx_i, hmax⟩ := (hXc i).exists_isMaxOn (hXn i) hcont.continuousOn
    exact ⟨‖fderiv ℝ (f i) x_i‖, norm_nonneg _, fun x hx ↦ hmax hx⟩
  choose G hGnn hGbd using hex
  refine ⟨∑ i : Fin N, G i, Finset.sum_nonneg fun i _ ↦ hGnn i, fun i x w hx hw ↦ ?_⟩
  have hdiff : ∀ z ∈ X i, HasFDerivWithinAt (f i) (fderiv ℝ (f i) z) (X i) z := fun z _ ↦
    ((hf.2.2.1 i).differentiable one_ne_zero z).hasFDerivAt.hasFDerivWithinAt
  have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hdiff
    (fun z hz ↦ hGbd i z hz) (hXconv i) hw hx
  have hle : G i ≤ ∑ j : Fin N, G j :=
    Finset.single_le_sum (fun j _ ↦ hGnn j) (Finset.mem_univ i)
  calc |f i x - f i w| = ‖f i x - f i w‖ := (Real.norm_eq_abs _).symm
    _ ≤ G i * ‖x - w‖ := hmv
    _ ≤ (∑ j : Fin N, G j) * ‖x - w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)

omit [CompleteSpace U] in
private lemma abs_sampleObj_sub_le
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {L U_f H_f lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hL : BoundedDualOps phi L)
    (hf : RegularObservations f y X U_f H_f)
    {B_u R_X G_f : ℝ} (hBu : 0 ≤ B_u) (hRX : 0 ≤ R_X) (hGf : 0 ≤ G_f)
    (hX_bd : ∀ z ∈ Optimization.productSet X, ‖z‖ ≤ R_X)
    (hf_lip : ∀ (i : Fin N) {x w : EuclideanSpace ℝ (Fin (n i))},
      x ∈ X i → w ∈ X i → |f i x - f i w| ≤ G_f * ‖x - w‖)
    {u₁ u₂ : U} (hu₁ : ‖u₁‖ ≤ B_u) (hu₂ : ‖u₂‖ ≤ B_u)
    {z₁ z₂ : LatentSpace n} (hz₁ : z₁ ∈ Optimization.productSet X) (hz₂ : z₂ ∈
    Optimization.productSet X)
    (ξ : Fin N) :
    |sampleObj phi f y lam beta u₁ z₁ ξ - sampleObj phi f y lam beta u₂ z₂ ξ| ≤
      (lam * B_u + beta * (L * B_u + R_X) * (L + 1) + U_f * G_f) *
        (‖u₁ - u₂‖ + ‖z₁ - z₂‖) := by
  have hLpos : 0 < L := hL.1
  have hUf : 0 ≤ U_f := hf.1
  have ht1 : |(lam / 2) * ‖u₁‖ ^ 2 - (lam / 2) * ‖u₂‖ ^ 2| ≤ lam * B_u * ‖u₁ - u₂‖ := by
    have heq : (lam / 2) * ‖u₁‖ ^ 2 - (lam / 2) * ‖u₂‖ ^ 2 =
        (lam / 2) * ((‖u₁‖ + ‖u₂‖) * (‖u₁‖ - ‖u₂‖)) := by ring
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ lam / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg u₁) (norm_nonneg u₂))]
    have hsum : ‖u₁‖ + ‖u₂‖ ≤ 2 * B_u := by linarith
    have hdiff : |‖u₁‖ - ‖u₂‖| ≤ ‖u₁ - u₂‖ := abs_norm_sub_norm_le u₁ u₂
    calc (lam / 2) * ((‖u₁‖ + ‖u₂‖) * |‖u₁‖ - ‖u₂‖|)
        ≤ (lam / 2) * ((2 * B_u) * ‖u₁ - u₂‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum hdiff (abs_nonneg _) (by positivity))
            (by positivity)
      _ = lam * B_u * ‖u₁ - u₂‖ := by ring
  have ht2 :
      |(beta / 2) * ‖evalVec (phi ξ) u₁ - z₁ ξ‖ ^ 2 -
          (beta / 2) * ‖evalVec (phi ξ) u₂ - z₂ ξ‖ ^ 2| ≤
        beta * (L * B_u + R_X) * (L + 1) * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) := by
    set a := evalVec (phi ξ) u₁ - z₁ ξ
    set b := evalVec (phi ξ) u₂ - z₂ ξ
    have heq : (beta / 2) * ‖a‖ ^ 2 - (beta / 2) * ‖b‖ ^ 2 =
        (beta / 2) * ((‖a‖ + ‖b‖) * (‖a‖ - ‖b‖)) := by ring
    have ha : ‖a‖ ≤ L * B_u + R_X := by
      have h1 : ‖evalVec (phi ξ) u₁‖ ≤ L * B_u :=
        (norm_evalVec_le (phi ξ) u₁).trans (mul_le_mul (hL.2 ξ) hu₁ (norm_nonneg _) hLpos.le)
      have h2 : ‖z₁ ξ‖ ≤ R_X := (norm_coord_le z₁ ξ).trans (hX_bd z₁ hz₁)
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hb : ‖b‖ ≤ L * B_u + R_X := by
      have h1 : ‖evalVec (phi ξ) u₂‖ ≤ L * B_u :=
        (norm_evalVec_le (phi ξ) u₂).trans (mul_le_mul (hL.2 ξ) hu₂ (norm_nonneg _) hLpos.le)
      have h2 : ‖z₂ ξ‖ ≤ R_X := (norm_coord_le z₂ ξ).trans (hX_bd z₂ hz₂)
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hab : ‖a - b‖ ≤ (L + 1) * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) := by
      have hsub : a - b = evalVec (phi ξ) (u₁ - u₂) - (z₁ ξ - z₂ ξ) := by
        dsimp [a, b]; rw [evalVec_sub]; abel
      have h1 : ‖evalVec (phi ξ) (u₁ - u₂)‖ ≤ L * ‖u₁ - u₂‖ :=
        (norm_evalVec_le (phi ξ) (u₁ - u₂)).trans
          (mul_le_mul_of_nonneg_right (hL.2 ξ) (norm_nonneg _))
      have h2 : ‖z₁ ξ - z₂ ξ‖ ≤ ‖z₁ - z₂‖ := norm_coord_le (z₁ - z₂) ξ
      have h3 : ‖a - b‖ ≤ L * ‖u₁ - u₂‖ + ‖z₁ - z₂‖ := by
        rw [hsub]; exact (norm_sub_le _ _).trans (add_le_add h1 h2)
      nlinarith [norm_nonneg (u₁ - u₂), norm_nonneg (z₁ - z₂)]
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ beta / 2),
      abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg b))]
    have hdiff : |‖a‖ - ‖b‖| ≤ (L + 1) * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) :=
      (abs_norm_sub_norm_le a b).trans hab
    calc (beta / 2) * ((‖a‖ + ‖b‖) * |‖a‖ - ‖b‖|)
        ≤ (beta / 2) * ((2 * (L * B_u + R_X)) * ((L + 1) * (‖u₁ - u₂‖ + ‖z₁ - z₂‖))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hdiff (abs_nonneg _)
            (by positivity)) (by positivity)
      _ = beta * (L * B_u + R_X) * (L + 1) * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) := by ring
  have ht3 :
      |(1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2 - (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2| ≤
        U_f * G_f * ‖z₁ - z₂‖ := by
    have heq : (1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2 - (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2 =
        (1 / 2 : ℝ) * (((f ξ (z₁ ξ) - y ξ) + (f ξ (z₂ ξ) - y ξ)) * (f ξ (z₁ ξ) - f ξ (z₂ ξ))) := by
      ring
    have hs : |(f ξ (z₁ ξ) - y ξ) + (f ξ (z₂ ξ) - y ξ)| ≤ 2 * U_f := by
      have h1 := hf.2.2.2.1 ξ (z₁ ξ) (hz₁ ξ)
      have h2 := hf.2.2.2.1 ξ (z₂ ξ) (hz₂ ξ)
      exact (abs_add_le _ _).trans (by linarith)
    have hd : |f ξ (z₁ ξ) - f ξ (z₂ ξ)| ≤ G_f * ‖z₁ - z₂‖ :=
      (hf_lip ξ (hz₁ ξ) (hz₂ ξ)).trans
        (mul_le_mul_of_nonneg_left (norm_coord_le (z₁ - z₂) ξ) hGf)
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    calc (1 / 2 : ℝ) * (|(f ξ (z₁ ξ) - y ξ) + (f ξ (z₂ ξ) - y ξ)| * |f ξ (z₁ ξ) - f ξ (z₂ ξ)|)
        ≤ (1 / 2 : ℝ) * ((2 * U_f) * (G_f * ‖z₁ - z₂‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hs hd (abs_nonneg _) (by positivity)) (by norm_num)
      _ = U_f * G_f * ‖z₁ - z₂‖ := by ring
  rw [sampleObj_def, sampleObj_def]
  have hsplit :
      ((lam / 2) * ‖u₁‖ ^ 2 + (beta / 2) * ‖evalVec (phi ξ) u₁ - z₁ ξ‖ ^ 2 +
          (1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2) -
        ((lam / 2) * ‖u₂‖ ^ 2 + (beta / 2) * ‖evalVec (phi ξ) u₂ - z₂ ξ‖ ^ 2 +
          (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2) =
      ((lam / 2) * ‖u₁‖ ^ 2 - (lam / 2) * ‖u₂‖ ^ 2) +
        ((beta / 2) * ‖evalVec (phi ξ) u₁ - z₁ ξ‖ ^ 2 -
          (beta / 2) * ‖evalVec (phi ξ) u₂ - z₂ ξ‖ ^ 2) +
        ((1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2 - (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2) := by
    ring
  rw [hsplit]
  have htri :
      |((lam / 2) * ‖u₁‖ ^ 2 - (lam / 2) * ‖u₂‖ ^ 2) +
          ((beta / 2) * ‖evalVec (phi ξ) u₁ - z₁ ξ‖ ^ 2 -
            (beta / 2) * ‖evalVec (phi ξ) u₂ - z₂ ξ‖ ^ 2) +
          ((1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2 - (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2)| ≤
        |(lam / 2) * ‖u₁‖ ^ 2 - (lam / 2) * ‖u₂‖ ^ 2| +
          |(beta / 2) * ‖evalVec (phi ξ) u₁ - z₁ ξ‖ ^ 2 -
            (beta / 2) * ‖evalVec (phi ξ) u₂ - z₂ ξ‖ ^ 2| +
          |(1 / 2 : ℝ) * (f ξ (z₁ ξ) - y ξ) ^ 2 - (1 / 2 : ℝ) * (f ξ (z₂ ξ) - y ξ) ^ 2| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have hu_le : lam * B_u * ‖u₁ - u₂‖ ≤ lam * B_u * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (mul_nonneg hlam.le hBu)
  have hz_le : U_f * G_f * ‖z₁ - z₂‖ ≤ U_f * G_f * (‖u₁ - u₂‖ + ‖z₁ - z₂‖) :=
    mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _)) (mul_nonneg hUf hGf)
  linarith

omit [CompleteSpace U] in
private lemma miniBatchTupleObj_sub_replaceEntry
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    (f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ)
    (y : Fin N → ℝ) (lam beta : ℝ) {M : ℕ} (hM : 0 < M)
    (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N) (u : U) (z : LatentSpace n) :
    miniBatchTupleObj phi f y lam beta batch u z -
        miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') u z =
      (M : ℝ)⁻¹ * (sampleObj phi f y lam beta u z (batch i) -
        sampleObj phi f y lam beta u z ξ') := by
  rw [miniBatchTupleObj_eq_avg_sampleObj phi f y lam beta hM batch u z,
    miniBatchTupleObj_eq_avg_sampleObj phi f y lam beta hM (replaceEntry batch i ξ') u z,
    ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [replaceEntry_of_ne batch hji ξ']
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma exists_sampleObj_lip_const
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {L U_f H_f lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hL : BoundedDualOps phi L)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ∃ K_lip : ℝ, 0 ≤ K_lip ∧
      ∀ {M : ℕ}, 0 < M → ∀ {gamma : ℝ}, 0 ≤ gamma →
        ∀ {batch₁ batch₂ : Fin M → Fin N} {zBar₁ zBar₂ : LatentSpace n},
        zBar₁ ∈ Optimization.productSet X → zBar₂ ∈ Optimization.productSet X → ∀ (ξ : Fin N),
        let p₁ := modelProx (sampleObj phi f y lam beta) X gamma batch₁ zBar₁
        let p₂ := modelProx (sampleObj phi f y lam beta) X gamma batch₂ zBar₂
        |sampleObj phi f y lam beta p₁.1 p₁.2 ξ - sampleObj phi f y lam beta p₂.1 p₂.2 ξ| ≤
          K_lip * (‖p₁.1 - p₂.1‖ + ‖p₁.2 - p₂.2‖) := by
  obtain ⟨G_f, hGf, hf_lip⟩ := exists_f_lip_bound hXconv hXc hXn hf
  let R_X := ‖(Optimization.nonempty_productSet_iff.mpr hXn).some‖ +
    Metric.diam (Optimization.productSet X)
  let B_u := Real.sqrt ((beta * R_X ^ 2 + U_f ^ 2) / lam)
  have hz_bd : ∀ z ∈ Optimization.productSet X, ‖z‖ ≤ R_X := fun z hz ↦
    norm_le_base_add_diam hXc _ (Optimization.nonempty_productSet_iff.mpr hXn).some_mem hz
  have hRX : 0 ≤ R_X :=
    (norm_nonneg _).trans (hz_bd _ (Optimization.nonempty_productSet_iff.mpr hXn).some_mem)
  have hBu : 0 ≤ B_u := Real.sqrt_nonneg _
  let K_lip := lam * B_u + beta * (L * B_u + R_X) * (L + 1) + U_f * G_f
  have hKnn : 0 ≤ K_lip :=
    add_nonneg
      (add_nonneg (mul_nonneg hlam.le hBu)
        (mul_nonneg (mul_nonneg hbeta.le (add_nonneg (mul_nonneg hL.1.le hBu) hRX))
          (add_nonneg hL.1.le zero_le_one)))
      (mul_nonneg hf.1 hGf)
  refine ⟨K_lip, hKnn, fun {M} hM {gamma} hgamma {batch₁ batch₂ zBar₁ zBar₂} hz₁ hz₂ ξ ↦ ?_⟩
  have hcont : ∀ i, ContinuousOn (f i) (X i) := fun i ↦
    (hf.2.2.1 i).continuous.continuousOn
  have hex₁ :=
    norm_modelProx_sampleObj_exists phi f y hlam hbeta gamma hM hXc hXn hcont batch₁ zBar₁
  have hex₂ :=
    norm_modelProx_sampleObj_exists phi f y hlam hbeta gamma hM hXc hXn hcont batch₂ zBar₂
  exact abs_sampleObj_sub_le phi hlam hbeta hL hf hBu hRX hGf hz_bd hf_lip
    (norm_modelProx_sampleObj_le phi hlam hbeta hgamma hM hXc hXn hf batch₁ hz₁)
    (norm_modelProx_sampleObj_le phi hlam hbeta hgamma hM hXc hXn hf batch₂ hz₂)
    (modelProx_snd_mem hex₁) (modelProx_snd_mem hex₂) ξ

/-- Pointwise replace-one sensitivity bound for `modelProx` (`\label{bduuizzinl}`, line 1243):
there exists `C₀ ≥ 0` independent of `M`, `gamma`, `zBar`, `batch`, `i`, and `ξ'` such that
`‖uHat - uHat_i‖ + ‖zHat - zHat_i‖ ≤ C₀ / (M * min lam (gamma - U_f * H_f))`. -/
theorem norm_modelProx_sub_replaceEntry_le
    (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {L U_f H_f lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hL : BoundedDualOps phi L)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ {M : ℕ}, 0 < M → ∀ {gamma : ℝ}, U_f * H_f < gamma →
        ∀ {zBar : LatentSpace n}, zBar ∈ Optimization.productSet X →
        ∀ (batch : Fin M → Fin N) (i : Fin M) (ξ' : Fin N),
          let p := modelProx (sampleObj phi f y lam beta) X gamma batch zBar
          let p_i := modelProx (sampleObj phi f y lam beta) X gamma
            (replaceEntry batch i ξ') zBar
          ‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖ ≤ C₀ / ((M : ℝ) * min lam (gamma - U_f * H_f)) := by
  obtain ⟨K_lip, hKnn, hKbd⟩ := exists_sampleObj_lip_const phi hlam hbeta hL hXconv hXc hXn hf
  refine ⟨4 * K_lip, mul_nonneg (by norm_num) hKnn,
    fun {M} hM {gamma} hgamma {zBar} hzBar batch i ξ' ↦ ?_⟩
  have hmu_nn : 0 ≤ U_f * H_f := mul_nonneg hf.1 hf.2.1
  have hgamma_pos : 0 < gamma := lt_of_le_of_lt hmu_nn hgamma
  have hcont : ∀ j, ContinuousOn (f j) (X j) := fun j ↦
    (hf.2.2.1 j).continuous.continuousOn
  have hex₁ :=
    norm_modelProx_sampleObj_exists phi f y hlam hbeta gamma hM hXc hXn hcont batch zBar
  have hex₂ :=
    norm_modelProx_sampleObj_exists phi f y hlam hbeta gamma hM hXc hXn hcont
      (replaceEntry batch i ξ') zBar
  set p := modelProx (sampleObj phi f y lam beta) X gamma batch zBar
  set p_i := modelProx (sampleObj phi f y lam beta) X gamma (replaceEntry batch i ξ') zBar
  have hz₁ : p.2 ∈ Optimization.productSet X := modelProx_snd_mem hex₁
  have hz₂ : p_i.2 ∈ Optimization.productSet X := modelProx_snd_mem hex₂
  have hmin₁ : IsMinOn
      (fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (p.1, p.2) := by
    have hm := isMinOn_modelProx hex₁
    have hfun :
        (fun q : U × LatentSpace n ↦
          tupleAvgModel (sampleObj phi f y lam beta) batch q.1 q.2 +
            (gamma / 2) * ‖q.2 - zBar‖ ^ 2) =
        fun q : U × LatentSpace n ↦
          miniBatchTupleObj phi f y lam beta batch q.1 q.2 + (gamma / 2) * ‖q.2 - zBar‖ ^ 2 := by
      ext q; rw [tupleAvgModel_sampleObj phi f y lam beta hM batch q.1 q.2]
    simpa [p, hfun] using hm
  have hmin₂ : IsMinOn
      (fun q : U × LatentSpace n ↦
        miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') q.1 q.2 +
          (gamma / 2) * ‖q.2 - zBar‖ ^ 2)
      (Set.univ ×ˢ Optimization.productSet X) (p_i.1, p_i.2) := by
    have hm := isMinOn_modelProx hex₂
    have hfun :
        (fun q : U × LatentSpace n ↦
          tupleAvgModel (sampleObj phi f y lam beta) (replaceEntry batch i ξ') q.1 q.2 +
            (gamma / 2) * ‖q.2 - zBar‖ ^ 2) =
        fun q : U × LatentSpace n ↦
          miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') q.1 q.2 +
            (gamma / 2) * ‖q.2 - zBar‖ ^ 2 := by
      ext q; rw [tupleAvgModel_sampleObj phi f y lam beta hM (replaceEntry batch i ξ') q.1 q.2]
    simpa [p_i, hfun] using hm
  have hwc₁ := isBivariateWeaklyConvexOn_miniBatchTupleObj phi (lam := lam) hbeta.le hXconv hf batch
  have hwc₂ := isBivariateWeaklyConvexOn_miniBatchTupleObj phi (lam := lam) hbeta.le hXconv hf
    (replaceEntry batch i ξ')
  have h3p₁ := three_point_of_isBivariateWeaklyConvexOn hwc₁ hz₁ hmin₁ (u := p_i.1) hz₂
  have h3p₂ := three_point_of_isBivariateWeaklyConvexOn hwc₂ hz₂ hmin₂ (u := p.1) hz₁
  rw [norm_sub_rev p.1 p_i.1, norm_sub_rev p.2 p_i.2] at h3p₂
  have hstrong :
      lam * ‖p_i.1 - p.1‖ ^ 2 + (gamma - U_f * H_f) * ‖p_i.2 - p.2‖ ^ 2 ≤
        (miniBatchTupleObj phi f y lam beta batch p_i.1 p_i.2 -
            miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') p_i.1 p_i.2) +
          (miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') p.1 p.2 -
            miniBatchTupleObj phi f y lam beta batch p.1 p.2) := by
    linarith
  rw [miniBatchTupleObj_sub_replaceEntry phi f y lam beta hM batch i ξ' p_i.1 p_i.2] at hstrong
  have hrev := miniBatchTupleObj_sub_replaceEntry phi f y lam beta hM batch i ξ' p.1 p.2
  have hsub2 :
      miniBatchTupleObj phi f y lam beta (replaceEntry batch i ξ') p.1 p.2 -
          miniBatchTupleObj phi f y lam beta batch p.1 p.2 =
        (M : ℝ)⁻¹ * (sampleObj phi f y lam beta p.1 p.2 ξ' -
          sampleObj phi f y lam beta p.1 p.2 (batch i)) := by
    linarith
  rw [hsub2] at hstrong
  have hdiff_bi :
      |sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
          sampleObj phi f y lam beta p.1 p.2 (batch i)| ≤
        K_lip * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖) := by
    have h0 := hKbd hM hgamma_pos.le hzBar hzBar (batch i) (batch₁ := replaceEntry batch i ξ')
      (batch₂ := batch)
    simpa [p, p_i, norm_sub_rev] using h0
  have hdiff_xi :
      |sampleObj phi f y lam beta p.1 p.2 ξ' - sampleObj phi f y lam beta p_i.1 p_i.2 ξ'| ≤
        K_lip * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖) := by
    have h0 := hKbd hM hgamma_pos.le hzBar hzBar ξ' (batch₁ := batch)
      (batch₂ := replaceEntry batch i ξ')
    simpa [p, p_i] using h0
  have hrhs :
      (M : ℝ)⁻¹ * (sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
            sampleObj phi f y lam beta p_i.1 p_i.2 ξ') +
          (M : ℝ)⁻¹ * (sampleObj phi f y lam beta p.1 p.2 ξ' -
            sampleObj phi f y lam beta p.1 p.2 (batch i)) ≤
        (2 * K_lip / (M : ℝ)) * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖) := by
    have heq :
        (M : ℝ)⁻¹ * (sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
              sampleObj phi f y lam beta p_i.1 p_i.2 ξ') +
            (M : ℝ)⁻¹ * (sampleObj phi f y lam beta p.1 p.2 ξ' -
              sampleObj phi f y lam beta p.1 p.2 (batch i)) =
          (M : ℝ)⁻¹ *
            ((sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
                sampleObj phi f y lam beta p.1 p.2 (batch i)) +
              (sampleObj phi f y lam beta p.1 p.2 ξ' -
                sampleObj phi f y lam beta p_i.1 p_i.2 ξ')) := by
      ring
    rw [heq]
    have hsum_abs :
        (sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
            sampleObj phi f y lam beta p.1 p.2 (batch i)) +
          (sampleObj phi f y lam beta p.1 p.2 ξ' -
            sampleObj phi f y lam beta p_i.1 p_i.2 ξ') ≤
          2 * K_lip * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖) := by
      have h1 := le_abs_self (sampleObj phi f y lam beta p_i.1 p_i.2 (batch i) -
        sampleObj phi f y lam beta p.1 p.2 (batch i))
      have h2 := le_abs_self (sampleObj phi f y lam beta p.1 p.2 ξ' -
        sampleObj phi f y lam beta p_i.1 p_i.2 ξ')
      linarith
    have hMnn : (0 : ℝ) ≤ (M : ℝ)⁻¹ := by positivity
    calc (M : ℝ)⁻¹ * _ ≤ (M : ℝ)⁻¹ * (2 * K_lip * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖)) :=
          mul_le_mul_of_nonneg_left hsum_abs hMnn
      _ = (2 * K_lip / (M : ℝ)) * (‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖) := by ring
  set d := ‖p.1 - p_i.1‖ + ‖p.2 - p_i.2‖
  set m₀ := min lam (gamma - U_f * H_f)
  have hm₀_pos : 0 < m₀ := lt_min hlam (sub_pos.mpr hgamma)
  have hlhs_m0 : (m₀ / 2) * d ^ 2 ≤
      lam * ‖p_i.1 - p.1‖ ^ 2 + (gamma - U_f * H_f) * ‖p_i.2 - p.2‖ ^ 2 := by
    have h1 : m₀ * ‖p_i.1 - p.1‖ ^ 2 ≤ lam * ‖p_i.1 - p.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
    have h2 : m₀ * ‖p_i.2 - p.2‖ ^ 2 ≤ (gamma - U_f * H_f) * ‖p_i.2 - p.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
    have hsq_sum : d ^ 2 ≤ 2 * (‖p_i.1 - p.1‖ ^ 2 + ‖p_i.2 - p.2‖ ^ 2) := by
      dsimp [d]
      rw [norm_sub_rev p.1 p_i.1, norm_sub_rev p.2 p_i.2]
      nlinarith [sq_nonneg (‖p_i.1 - p.1‖ - ‖p_i.2 - p.2‖)]
    have hmul := mul_le_mul_of_nonneg_left hsq_sum (half_pos hm₀_pos).le
    nlinarith
  have hd_le : (m₀ / 2) * d ^ 2 ≤ (2 * K_lip / (M : ℝ)) * d := hlhs_m0.trans (hstrong.trans hrhs)
  by_cases hd0 : d = 0
  · change d ≤ 4 * K_lip / ((M : ℝ) * m₀)
    rw [hd0]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    positivity
  · have hdpos : 0 < d := lt_of_le_of_ne (add_nonneg (norm_nonneg _) (norm_nonneg _)) (Ne.symm hd0)
    have hcancel : (m₀ / 2) * d ≤ 2 * K_lip / (M : ℝ) := by
      refine le_of_mul_le_mul_right ?_ hdpos
      linarith
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    change d ≤ 4 * K_lip / ((M : ℝ) * m₀)
    calc d = (2 / m₀) * ((m₀ / 2) * d) := by field_simp [hm₀_pos.ne']
      _ ≤ (2 / m₀) * (2 * K_lip / (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hcancel (by positivity)
      _ = 4 * K_lip / ((M : ℝ) * m₀) := by field_simp [hm₀_pos.ne', hMpos.ne']; ring

/-- **Lemma `nlstles`** (`\label{nonepsdef}`, lines 650–662 & 1193–1246): under Assumptions
`\label{hypnlphibd}` and `\label{hypf}`, there exists a positive constant `C` independent of
`M`, `gamma`, and `zBar` such that for all `0 < M`, `U_f * H_f < gamma`, and
`zBar ∈ Optimization.productSet X`, `modelProx (sampleObj phi f y lam beta) X gamma` is `ε`-stable
with
`ε = C / (M * min lam (gamma - U_f * H_f))`. -/
theorem exists_isModelProxStable_sampleObj
    (hN : 0 < N) (phi : ∀ i : Fin N, Fin (n i) → StrongDual ℝ U)
    {f : ∀ i : Fin N, EuclideanSpace ℝ (Fin (n i)) → ℝ} {y : Fin N → ℝ}
    {X : ∀ i : Fin N, Set (EuclideanSpace ℝ (Fin (n i)))} {L U_f H_f lam beta : ℝ}
    (hlam : 0 < lam) (hbeta : 0 < beta) (hL : BoundedDualOps phi L)
    (hXconv : ∀ i, Convex ℝ (X i)) (hXc : ∀ i, IsCompact (X i)) (hXn : ∀ i, (X i).Nonempty)
    (hf : RegularObservations f y X U_f H_f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℕ} (hM : 0 < M) {gamma : ℝ}, U_f * H_f < gamma →
        IsModelProxStable hN (sampleObj phi f y lam beta) X gamma M hM
          (C / ((M : ℝ) * min lam (gamma - U_f * H_f))) := by
  obtain ⟨K_lip, hKnn, hKbd⟩ := exists_sampleObj_lip_const phi hlam hbeta hL hXconv hXc hXn hf
  obtain ⟨C₀, hC₀, hCbd⟩ := norm_modelProx_sub_replaceEntry_le phi hlam hbeta hL hXconv hXc hXn hf
  refine ⟨K_lip * C₀ + 1, by positivity, fun {M} hM {gamma} hgamma zBar hzBar ↦ ?_⟩
  have hmu_nn : 0 ≤ U_f * H_f := mul_nonneg hf.1 hf.2.1
  have hgamma_pos : 0 < gamma := lt_of_le_of_lt hmu_nn hgamma
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hm₀_pos : 0 < min lam (gamma - U_f * H_f) := lt_min hlam (sub_pos.mpr hgamma)
  have heps_pos : 0 < (K_lip * C₀ + 1) / ((M : ℝ) * min lam (gamma - U_f * H_f)) := by
    positivity
  refine ⟨heps_pos, ?_⟩
  let μ := ((uniformBatchMeasure N M hN).prod (uniformBatchMeasure N M hN)).prod
    (ProbabilityTheory.uniformFinMeasure M hM)
  let g : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M → ℝ := fun q ↦
    sampleObj phi f y lam beta
        (modelProx (sampleObj phi f y lam beta) X gamma q.1.1 zBar).1
        (modelProx (sampleObj phi f y lam beta) X gamma q.1.1 zBar).2 (q.1.2 q.2) -
      sampleObj phi f y lam beta
        (modelProx (sampleObj phi f y lam beta) X gamma
          (replaceEntry q.1.1 q.2 (q.1.2 q.2)) zBar).1
        (modelProx (sampleObj phi f y lam beta) X gamma
          (replaceEntry q.1.1 q.2 (q.1.2 q.2)) zBar).2 (q.1.2 q.2)
  have hpt : ∀ q : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
      ‖g q‖ ≤ (K_lip * C₀ + 1) / ((M : ℝ) * min lam (gamma - U_f * H_f)) := by
    intro q
    rw [Real.norm_eq_abs]
    have hdiff := hKbd hM hgamma_pos.le hzBar hzBar (q.1.2 q.2)
      (batch₁ := q.1.1) (batch₂ := replaceEntry q.1.1 q.2 (q.1.2 q.2))
    have hsens := hCbd hM hgamma hzBar q.1.1 q.2 (q.1.2 q.2)
    have hmul : K_lip *
        (‖(modelProx (sampleObj phi f y lam beta) X gamma q.1.1 zBar).1 -
            (modelProx (sampleObj phi f y lam beta) X gamma
              (replaceEntry q.1.1 q.2 (q.1.2 q.2)) zBar).1‖ +
          ‖(modelProx (sampleObj phi f y lam beta) X gamma q.1.1 zBar).2 -
            (modelProx (sampleObj phi f y lam beta) X gamma
              (replaceEntry q.1.1 q.2 (q.1.2 q.2)) zBar).2‖) ≤
        K_lip * (C₀ / ((M : ℝ) * min lam (gamma - U_f * H_f))) :=
      mul_le_mul_of_nonneg_left hsens hKnn
    have hfinal : K_lip * (C₀ / ((M : ℝ) * min lam (gamma - U_f * H_f))) ≤
        (K_lip * C₀ + 1) / ((M : ℝ) * min lam (gamma - U_f * H_f)) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right (by linarith) (mul_pos hMpos hm₀_pos).le
    exact (hdiff.trans hmul).trans hfinal
  have hnorm :
      |∫ q, g q ∂μ| ≤
        ∫ _q : ((Fin M → Fin N) × (Fin M → Fin N)) × Fin M,
          (K_lip * C₀ + 1) / ((M : ℝ) * min lam (gamma - U_f * H_f)) ∂μ := by
    refine (norm_integral_le_integral_norm g).trans ?_
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_const _) (Eventually.of_forall hpt)
  rw [integral_const, probReal_univ, one_smul] at hnorm
  exact hnorm

end StabilityNLSTLES

end Papers.arxiv_2306_00307

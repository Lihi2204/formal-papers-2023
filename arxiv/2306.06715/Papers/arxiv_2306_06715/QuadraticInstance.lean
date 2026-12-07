module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marina Costantini, Giovanni Neglia,
   Thrasyvoulos Spyropoulos, "FedDec: Peer-to-peer Aided Federated Learning", arXiv:2306.06715
   (v1), https://arxiv.org/abs/2306.06715v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_06715.Defs

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Concrete Stochastic Non-IID Multi-Agent Quadratic FedDec System

Constructs an explicit multi-agent stochastic non-i.i.d. quadratic instance of FedDec
(`d = 2`, `n = 3`, `K = 2`, `H = 2`, `Ξ = Bool`) on an infinite product probability space
(`MeasureTheory.Measure.infinitePi`), verifying that all standing optimization, stochastic-gradient,
partial-participation, and random link-outage mixing hypotheses of `arXiv:2306.06715v1` hold
simultaneously with strictly positive heterogeneity, strictly positive gradient variance, and
nontrivial spectral contraction `0 < |\widehat{\lambda}_2| < 1`.

## Main declarations

- **Probability space and random draws**:
  - `Papers.arxiv_2306_06715.QuadSampleSpace`, `Papers.arxiv_2306_06715.quadProbMeasure`,
    `Papers.arxiv_2306_06715.instIsProbabilityMeasureQuadProbMeasure`.
  - `Papers.arxiv_2306_06715.quadMixActive`, `Papers.arxiv_2306_06715.quadMixOutage`,
    `Papers.arxiv_2306_06715.quadMixSeq`, `Papers.arxiv_2306_06715.quadBatchSeq`,
    `Papers.arxiv_2306_06715.quadServerSeq`.
  - `Papers.arxiv_2306_06715.quadRandFamily_iIndepFun`,
    `Papers.arxiv_2306_06715.quadMixSeq_identDistrib`,
    `Papers.arxiv_2306_06715.quadServerSeq_unif`.
- **Expected mixing Gram matrix and spectral gap**:
  - `Papers.arxiv_2306_06715.quadExpectedMixGram_eq`,
    `Papers.arxiv_2306_06715.quadExpectedMixGram_secondEigenvalueAbs`:
    $|\widehat{\lambda}_2| = 5/8 \in (0, 1)$.
- **Heterogeneous quadratics, noisy gradients, and invariant domain**:
  - `Papers.arxiv_2306_06715.quadCenter`, `Papers.arxiv_2306_06715.quadLocalCost`,
    `Papers.arxiv_2306_06715.quadGlobalMin`, `Papers.arxiv_2306_06715.quadNoiseVec`,
    `Papers.arxiv_2306_06715.quadGradEst`, `Papers.arxiv_2306_06715.quadSigma`,
    `Papers.arxiv_2306_06715.quadDomain`.
  - `Papers.arxiv_2306_06715.quadLocalCost_strongConvexOn`,
    `Papers.arxiv_2306_06715.quadLocalCost_hasLipschitzGrad`,
    `Papers.arxiv_2306_06715.quadGlobalMin_isMinOn`,
    `Papers.arxiv_2306_06715.quadHeterogeneity_pos`.
  - `Papers.arxiv_2306_06715.quadGradEst_unbiased`,
    `Papers.arxiv_2306_06715.quadGradEst_variance_eq`,
    `Papers.arxiv_2306_06715.quadIterates_mem_domain`,
    `Papers.arxiv_2306_06715.quadGradEst_energy_le`.

## Source correspondence

- `versions/arxiv/3_model_and_algorithm.tex`.
- `versions/arxiv/4_analysis.tex`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

/-! ### Mixing Matrices and Infinite-Product Probability Space (`n = 3, K = 2`) -/

/-- Symmetric doubly-stochastic mixing matrix on `3` agents when all peer-to-peer links are active:
diagonal weight `2 / 3` and off-diagonal weight `1 / 6`. -/
noncomputable def quadMixActive : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 6

/-- Definitional unfolding of `quadMixActive`. -/
theorem quadMixActive_def :
    quadMixActive = Matrix.of fun i j ↦ if i = j then 2 / 3 else 1 / 6 := by rfl

/-- Entrywise evaluation of `quadMixActive`. -/
@[simp, grind =]
theorem quadMixActive_apply (i j : Fin 3) :
    quadMixActive i j = if i = j then 2 / 3 else 1 / 6 := by rfl

/-- `quadMixActive` is symmetric. -/
theorem quadMixActive_isSymm : quadMixActive.IsSymm := by
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · simp [quadMixActive_apply]
  · simp [quadMixActive_apply, hij, hij.symm]

/-- `quadMixActive` is doubly stochastic. -/
theorem quadMixActive_mem_doublyStochastic : quadMixActive ∈ doublyStochastic ℝ (Fin 3) := by
  rw [mem_doublyStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [quadMixActive_apply]
    split_ifs <;> norm_num
  · fin_cases i <;>
      simp [Fin.sum_univ_three, quadMixActive_apply] <;> norm_num
  · fin_cases j <;>
      simp [Fin.sum_univ_three, quadMixActive_apply] <;> norm_num

/-- Identity mixing matrix on `3` agents when all peer-to-peer links experience an outage. -/
noncomputable def quadMixOutage : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Definitional unfolding of `quadMixOutage`. -/
theorem quadMixOutage_def : quadMixOutage = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by rfl

/-- Entrywise evaluation of `quadMixOutage`. -/
@[simp, grind =]
theorem quadMixOutage_apply (i j : Fin 3) :
    quadMixOutage i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by rfl

/-- `quadMixOutage` is symmetric. -/
theorem quadMixOutage_isSymm : quadMixOutage.IsSymm :=
  Matrix.isSymm_one

/-- `quadMixOutage` is doubly stochastic. -/
theorem quadMixOutage_mem_doublyStochastic : quadMixOutage ∈ doublyStochastic ℝ (Fin 3) :=
  Submonoid.one_mem _

/-- `quadMixActive` and `quadMixOutage` are distinct matrices. -/
theorem quadMixActive_ne_quadMixOutage : quadMixActive ≠ quadMixOutage := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
  simp only [quadMixActive_apply, ↓reduceIte, quadMixOutage_apply, Matrix.one_apply_eq] at h00
  norm_num at h00

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, add_apply, ih, sum_insert ha]

/-- Uniform probability measure on `Fin 6` used as the single-coordinate marginal. -/
noncomputable def quadUnifFin6 : Measure (Fin 6) :=
  (6 : ℝ≥0∞)⁻¹ • ∑ r : Fin 6, Measure.dirac r

/-- Definitional unfolding of `quadUnifFin6`. -/
theorem quadUnifFin6_def :
    quadUnifFin6 = (6 : ℝ≥0∞)⁻¹ • ∑ r : Fin 6, Measure.dirac r := by rfl

/-- `quadUnifFin6` is a probability measure on `Fin 6`. -/
instance instIsProbabilityMeasureQuadUnifFin6 : IsProbabilityMeasure quadUnifFin6 := by
  constructor
  rw [quadUnifFin6_def, smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    sum_const, card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Infinite-product sample space indexing all FedDec random draws for `n = 3, K = 2`. -/
abbrev QuadSampleSpace : Type :=
  FedDecRandIdx 3 2 → Fin 6

/-- Infinite-product probability measure on `QuadSampleSpace`. -/
noncomputable def quadProbMeasure : Measure QuadSampleSpace :=
  Measure.infinitePi (fun _ : FedDecRandIdx 3 2 ↦ quadUnifFin6)

/-- Definitional unfolding of `quadProbMeasure`. -/
theorem quadProbMeasure_def :
    quadProbMeasure = Measure.infinitePi (fun _ : FedDecRandIdx 3 2 ↦ quadUnifFin6) := by rfl

/-- `quadProbMeasure` is a probability measure on `QuadSampleSpace`. -/
instance instIsProbabilityMeasureQuadProbMeasure : IsProbabilityMeasure quadProbMeasure := by
  rw [quadProbMeasure_def]
  infer_instance

/-- Random link-outage mixing matrix sequence at step `t`: selects `quadMixActive` with probability
`1 / 2` and `quadMixOutage` with probability `1 / 2`. -/
noncomputable def quadMixSeq (t : ℕ) (ω : QuadSampleSpace) : Matrix (Fin 3) (Fin 3) ℝ :=
  if (ω (.mix t)).val < 3 then quadMixActive else quadMixOutage

/-- Definitional unfolding of `quadMixSeq`. -/
theorem quadMixSeq_def (t : ℕ) (ω : QuadSampleSpace) :
    quadMixSeq t ω = if (ω (.mix t)).val < 3 then quadMixActive else quadMixOutage := by rfl

/-- Random local mini-batch draw at step `t` and agent `i` (`Bool` Rademacher sign). -/
def quadBatchSeq (t : ℕ) (i : Fin 3) (ω : QuadSampleSpace) : Bool :=
  decide ((ω (.batch t i)).val < 3)

/-- Definitional unfolding of `quadBatchSeq`. -/
theorem quadBatchSeq_def (t : ℕ) (i : Fin 3) (ω : QuadSampleSpace) :
    quadBatchSeq t i ω = decide ((ω (.batch t i)).val < 3) := by rfl

/-- Uniformly sampled server broadcast node at step `t` and slot `l : Fin 2`. -/
def quadServerSeq (t : ℕ) (l : Fin 2) (ω : QuadSampleSpace) : Fin 3 :=
  ⟨(ω (.server t l)).val % 3, Nat.mod_lt _ (by decide)⟩

/-- Definitional unfolding of `quadServerSeq`. -/
theorem quadServerSeq_def (t : ℕ) (l : Fin 2) (ω : QuadSampleSpace) :
    quadServerSeq t l ω = ⟨(ω (.server t l)).val % 3, Nat.mod_lt _ (by decide)⟩ := by rfl

private lemma measurable_from_fin6 {α : Type*} [MeasurableSpace α] (f : Fin 6 → α) :
    Measurable f :=
  fun _ _ ↦ trivial

/-- Entrywise measurability of `quadMixSeq`. -/
theorem quadMixSeq_measurable (t : ℕ) (i j : Fin 3) :
    Measurable fun ω : QuadSampleSpace ↦ quadMixSeq t ω i j :=
  (measurable_from_fin6 fun r : Fin 6 ↦
    (if r.val < 3 then quadMixActive else quadMixOutage) i j).comp
      (measurable_pi_apply (FedDecRandIdx.mix t))

/-- Measurability of `quadBatchSeq`. -/
theorem quadBatchSeq_measurable (t : ℕ) (i : Fin 3) :
    Measurable (quadBatchSeq t i) :=
  (measurable_from_fin6 fun r : Fin 6 ↦ decide (r.val < 3)).comp
    (measurable_pi_apply (FedDecRandIdx.batch t i))

/-- Measurability of `quadServerSeq`. -/
theorem quadServerSeq_measurable (t : ℕ) (l : Fin 2) :
    Measurable (quadServerSeq t l) :=
  (measurable_from_fin6 fun r : Fin 6 ↦
    (⟨r.val % 3, Nat.mod_lt _ (by decide)⟩ : Fin 3)).comp
      (measurable_pi_apply (FedDecRandIdx.server t l))

/-- Every realization of `quadMixSeq t ω` is symmetric. -/
theorem quadMixSeq_isSymm (t : ℕ) (ω : QuadSampleSpace) :
    (quadMixSeq t ω).IsSymm := by
  rw [quadMixSeq_def]
  split_ifs
  · exact quadMixActive_isSymm
  · exact quadMixOutage_isSymm

/-- Every realization of `quadMixSeq t ω` is doubly stochastic. -/
theorem quadMixSeq_mem_doublyStochastic (t : ℕ) (ω : QuadSampleSpace) :
    quadMixSeq t ω ∈ doublyStochastic ℝ (Fin 3) := by
  rw [quadMixSeq_def]
  split_ifs
  · exact quadMixActive_mem_doublyStochastic
  · exact quadMixOutage_mem_doublyStochastic

/-- `quadMixSeq t` is non-constant across sample points `ω : QuadSampleSpace`. -/
theorem quadMixSeq_exists_ne (t : ℕ) :
    ∃ ω₁ ω₂ : QuadSampleSpace, quadMixSeq t ω₁ ≠ quadMixSeq t ω₂ := by
  refine ⟨fun _ ↦ 0, fun _ ↦ 3, ?_⟩
  simp only [quadMixSeq_def, Fin.val_zero, Nat.ofNat_pos, ↓reduceIte]
  have h3 : ¬ ((3 : Fin 6).val < 3) := by decide
  simp only [h3, ↓reduceIte]
  exact quadMixActive_ne_quadMixOutage

private lemma quadProbMeasure_map_eval (idx : FedDecRandIdx 3 2) :
    quadProbMeasure.map (fun ω : QuadSampleSpace ↦ ω idx) = quadUnifFin6 := by
  rw [quadProbMeasure_def]
  exact Measure.infinitePi_map_eval (fun _ : FedDecRandIdx 3 2 ↦ quadUnifFin6) idx

private lemma quadCoord_iIndepFun :
    iIndepFun (fun (idx : FedDecRandIdx 3 2) (ω : QuadSampleSpace) ↦ ω idx) quadProbMeasure := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  have hpi : (⋂ i ∈ S, (fun ω : QuadSampleSpace ↦ ω i) ⁻¹' sets i) =
      (S : Set (FedDecRandIdx 3 2)).pi sets := by
    ext ω
    simp
  rw [hpi, quadProbMeasure_def,
    Measure.infinitePi_pi (fun _ : FedDecRandIdx 3 2 ↦ quadUnifFin6) hsets]
  refine prod_congr rfl fun i hi ↦ ?_
  rw [← quadProbMeasure_def, ← quadProbMeasure_map_eval i,
    Measure.map_apply (measurable_pi_apply i) (hsets i hi)]

/-- Mutual independence of the entire FedDec randomness family
`(quadMixSeq, quadBatchSeq, quadServerSeq)` under `quadProbMeasure`. -/
theorem quadRandFamily_iIndepFun :
    iIndepFun (fedDecRandFamily quadMixSeq quadBatchSeq quadServerSeq) quadProbMeasure := by
  let decode : (idx : FedDecRandIdx 3 2) → Fin 6 → FedDecRandCodomain 3 Bool idx
    | .mix _ => fun r ↦ ULift.up (fun i j ↦
        (if r.val < 3 then quadMixActive else quadMixOutage) i j)
    | .batch _ _ => fun r ↦ decide (r.val < 3)
    | .server _ _ => fun r ↦ ULift.up ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
  have hcomp : fedDecRandFamily quadMixSeq quadBatchSeq quadServerSeq =
      fun idx ↦ decode idx ∘ fun ω : QuadSampleSpace ↦ ω idx := by
    ext idx ω
    cases idx with
    | mix t => simp [decode, quadMixSeq_def]
    | batch t i => simp [decode, quadBatchSeq_def]
    | server t l => simp [decode, quadServerSeq_def]
  rw [hcomp]
  exact quadCoord_iIndepFun.comp decode fun idx ↦ measurable_from_fin6 (decode idx)

/-- All mixing matrices `quadMixSeq t` are identically distributed with `quadMixSeq 1`. -/
theorem quadMixSeq_identDistrib (t : ℕ) :
    IdentDistrib (fun ω (i j : Fin 3) ↦ quadMixSeq t ω i j)
      (fun ω (i j : Fin 3) ↦ quadMixSeq 1 ω i j) quadProbMeasure quadProbMeasure := by
  have hcoord : IdentDistrib (fun ω : QuadSampleSpace ↦ ω (FedDecRandIdx.mix t))
      (fun ω : QuadSampleSpace ↦ ω (FedDecRandIdx.mix 1)) quadProbMeasure quadProbMeasure :=
    { aemeasurable_fst := (measurable_pi_apply (FedDecRandIdx.mix t)).aemeasurable
      aemeasurable_snd := (measurable_pi_apply (FedDecRandIdx.mix 1)).aemeasurable
      map_eq := by rw [quadProbMeasure_map_eval, quadProbMeasure_map_eval] }
  let u : Fin 6 → Fin 3 → Fin 3 → ℝ :=
    fun r i j ↦ (if r.val < 3 then quadMixActive else quadMixOutage) i j
  exact hcoord.comp (measurable_from_fin6 u)

/-- Each server slot `quadServerSeq t l` samples uniformly from `Fin 3` with probability `1 / 3`. -/
theorem quadServerSeq_unif (t : ℕ) (l : Fin 2) (i : Fin 3) :
    (quadProbMeasure (quadServerSeq t l ⁻¹' {i})).toReal = (3 : ℝ)⁻¹ := by
  let srvDecode : Fin 6 → Fin 3 := fun r ↦ ⟨r.val % 3, Nat.mod_lt _ (by decide)⟩
  have hmeas : MeasurableSet (srvDecode ⁻¹' {i}) :=
    measurable_from_fin6 srvDecode (measurableSet_singleton i)
  have hpre : quadServerSeq t l ⁻¹' {i} =
      (fun ω : QuadSampleSpace ↦ ω (FedDecRandIdx.server t l)) ⁻¹' (srvDecode ⁻¹' {i}) := by rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply (FedDecRandIdx.server t l)) hmeas,
    quadProbMeasure_map_eval, quadUnifFin6_def, smul_apply, finset_sum_measure_apply]
  simp only [Measure.dirac_apply' _ hmeas, smul_eq_mul]
  have hcard : (∑ r : Fin 6, (srvDecode ⁻¹' {i}).indicator (1 : Fin 6 → ℝ≥0∞) r) = 2 := by
    fin_cases i <;>
      simp [Fin.sum_univ_six, srvDecode, Fin.ext_iff] <;>
      norm_num
  rw [hcard, ENNReal.toReal_mul, ENNReal.toReal_inv]
  norm_num

/-! ### Expected Mixing Gram Matrix and Spectral Gap -/

private lemma stronglyMeasurable_from_fin6 {E : Type*} [NormedAddCommGroup E] (g : Fin 6 → E) :
    StronglyMeasurable g := by
  have heq : g = fun r : Fin 6 ↦ ∑ a : Fin 6, ({a} : Set (Fin 6)).indicator (fun _ ↦ g a) r := by
    ext r
    rw [sum_eq_single r (fun a _ ha ↦ by simp [ha.symm]) (fun h ↦ absurd (mem_univ r) h)]
    simp
  rw [heq]
  exact Finset.stronglyMeasurable_sum univ fun a _ ↦
    stronglyMeasurable_const.indicator (measurableSet_singleton a)

private lemma integral_finset_sum_dirac {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (s : Finset (Fin 6)) (g : Fin 6 → E) :
    ∫ r, g r ∂(∑ a ∈ s, Measure.dirac a) = ∑ a ∈ s, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hint_dirac : ∀ b : Fin 6, Integrable g (Measure.dirac b) :=
      fun _ ↦ integrable_dirac (by simp)
    have hint_sum : Integrable g (∑ b ∈ s, Measure.dirac b) := by
      clear ha ih
      induction s using Finset.induction_on with
      | empty => simp
      | insert b t hb iht =>
        rw [sum_insert hb]
        exact (hint_dirac b).add_measure iht
    rw [sum_insert ha, integral_add_measure (hint_dirac a) hint_sum,
      integral_dirac _ a, ih, sum_insert ha]

private lemma integral_quadUnifFin6 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (g : Fin 6 → E) :
    ∫ r, g r ∂quadUnifFin6 = (6 : ℝ)⁻¹ • ∑ r : Fin 6, g r := by
  rw [quadUnifFin6_def, integral_smul_measure, integral_finset_sum_dirac, ENNReal.toReal_inv]
  norm_num

private lemma integral_eval_quadProbMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (idx : FedDecRandIdx 3 2) (g : Fin 6 → E) :
    ∫ ω, g (ω idx) ∂quadProbMeasure = (6 : ℝ)⁻¹ • ∑ r : Fin 6, g r := by
  have hsm : AEStronglyMeasurable g (quadProbMeasure.map (fun ω : QuadSampleSpace ↦ ω idx)) :=
    (stronglyMeasurable_from_fin6 g).aestronglyMeasurable
  rw [← integral_map (measurable_pi_apply idx).aemeasurable hsm,
    quadProbMeasure_map_eval, integral_quadUnifFin6]

/-- Closed-form entries of `expectedMixGram quadProbMeasure (quadMixSeq 1)`:
`3 / 4` on the diagonal and `1 / 8` off the diagonal. -/
theorem quadExpectedMixGram_eq :
    expectedMixGram quadProbMeasure (quadMixSeq 1) =
      Matrix.of fun i j : Fin 3 ↦ if i = j then 3 / 4 else 1 / 8 := by
  ext i j
  rw [expectedMixGram_apply]
  let g : Fin 6 → ℝ := fun r ↦
    let W := if r.val < 3 then quadMixActive else quadMixOutage
    (W * Wᵀ) i j
  have heq : (fun ω : QuadSampleSpace ↦ (quadMixSeq 1 ω * (quadMixSeq 1 ω)ᵀ) i j) =
      fun ω ↦ g (ω (FedDecRandIdx.mix 1)) := by rfl
  rw [heq, integral_eval_quadProbMeasure, smul_eq_mul, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_six, g, Matrix.mul_apply, Fin.sum_univ_three, quadMixActive_apply,
      quadMixOutage_apply] <;>
    norm_num

private lemma quadExpectedMixGram_charpoly_complex :
    ((expectedMixGram quadProbMeasure (quadMixSeq 1)).map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
        (Polynomial.X - Polynomial.C (5 / 8 : ℂ)) ^ 2 := by
  rw [quadExpectedMixGram_eq]
  change (Matrix.charmatrix
    ((Matrix.of fun i j : Fin 3 ↦ if i = j then (3 / 4 : ℝ) else 1 / 8).map
      Complex.ofReal)).det = _
  rw [Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply,
    Matrix.map_apply, Matrix.of_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    zero_sub]
  let c : Polynomial ℂ := Polynomial.C (1 / 8 : ℂ)
  have hc34 : Polynomial.C (((3 / 4 : ℝ) : ℂ)) = 6 * c := by
    dsimp [c]
    rw [← map_ofNat Polynomial.C, ← map_mul]
    congr 1
    norm_num
  have hc18 : Polynomial.C (((1 / 8 : ℝ) : ℂ)) = c := by
    dsimp [c]
    congr 1
    norm_num
  have hc1 : Polynomial.C (1 : ℂ) = 8 * c := by
    dsimp [c]
    rw [← map_ofNat Polynomial.C, ← map_mul]
    congr 1
    norm_num
  have hc58 : Polynomial.C (5 / 8 : ℂ) = 5 * c := by
    dsimp [c]
    rw [← map_ofNat Polynomial.C, ← map_mul]
    congr 1
    norm_num
  rw [hc34, hc18, hc1, hc58]
  ring

/-- The second-largest eigenvalue modulus of `expectedMixGram quadProbMeasure (quadMixSeq 1)`
is `5 / 8`. -/
theorem quadExpectedMixGram_secondEigenvalueAbs :
    (expectedMixGram quadProbMeasure (quadMixSeq 1)).secondEigenvalueAbs = 5 / 8 := by
  let M := expectedMixGram quadProbMeasure (quadMixSeq 1)
  have hcp : (M.map Complex.ofReal).charpoly =
      (Polynomial.X - Polynomial.C (1 : ℂ)) *
        (Polynomial.X - Polynomial.C (5 / 8 : ℂ)) ^ 2 :=
    quadExpectedMixGram_charpoly_complex
  refine le_antisymm ?_ ?_
  · rw [Matrix.secondEigenvalueAbs_le_iff (by norm_num : (0 : ℝ) ≤ 5 / 8)]
    intro r hr
    rcases hr with ⟨hne, hrRoot⟩ | ⟨rfl, hmult⟩
    · rw [hcp] at hrRoot
      simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero,
        pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero] at hrRoot
      have hr58 : r = (5 / 8 : ℂ) := hrRoot.resolve_left hne
      rw [hr58]
      norm_num
    · have hq0 : (Polynomial.X - Polynomial.C (1 : ℂ)) *
          (Polynomial.X - Polynomial.C (5 / 8 : ℂ)) ^ 2 ≠ 0 :=
        mul_ne_zero (Polynomial.X_sub_C_ne_zero _)
          (pow_ne_zero 2 (Polynomial.X_sub_C_ne_zero _))
      have hrm0 : ((Polynomial.X - Polynomial.C (5 / 8 : ℂ)) ^ 2).rootMultiplicity (1 : ℂ) = 0 := by
        refine Polynomial.rootMultiplicity_eq_zero ?_
        simp only [Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C]
        norm_num
      rw [hcp, Polynomial.rootMultiplicity_mul hq0, Polynomial.rootMultiplicity_X_sub_C,
        hrm0] at hmult
      simp only [↓reduceIte, add_zero] at hmult
      omega
  · have hle := (Matrix.secondEigenvalueAbs_le_iff (Matrix.secondEigenvalueAbs_nonneg M)).mp le_rfl
      (5 / 8 : ℂ) (Or.inl ⟨by norm_num, by rw [hcp]; simp [Polynomial.IsRoot.def]⟩)
    have hnorm : ‖(5 / 8 : ℂ)‖ = (5 / 8 : ℝ) := by norm_num
    linarith

/-- Strict positivity `0 < |\widehat{\lambda}_2|` for the random link-outage mixing model. -/
theorem quadExpectedMixGram_secondEigenvalueAbs_pos :
    0 < (expectedMixGram quadProbMeasure (quadMixSeq 1)).secondEigenvalueAbs := by
  rw [quadExpectedMixGram_secondEigenvalueAbs]
  norm_num

/-- Strict spectral contraction `|\widehat{\lambda}_2| < 1` for the random link-outage model. -/
theorem quadExpectedMixGram_secondEigenvalueAbs_lt_one :
    (expectedMixGram quadProbMeasure (quadMixSeq 1)).secondEigenvalueAbs < 1 := by
  rw [quadExpectedMixGram_secondEigenvalueAbs]
  norm_num

/-! ### Heterogeneous Strongly Convex Smooth Quadratics and Stochastic Gradients (`d = 2`) -/

/-- Agent-specific local minimizers in `EuclideanSpace ℝ (Fin 2)`:
`(1, 0)`, `(-1, 0)`, and `(0, 1)`. -/
noncomputable def quadCenter (i : Fin 3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 ↦
    if i = 0 then (if c = 0 then (1 : ℝ) else 0)
    else if i = 1 then (if c = 0 then (-1 : ℝ) else 0)
    else (if c = 0 then 0 else 1)

/-- Definitional unfolding of `quadCenter`. -/
theorem quadCenter_def (i : Fin 3) :
    quadCenter i = WithLp.toLp 2 fun c : Fin 2 ↦
      if i = 0 then (if c = 0 then (1 : ℝ) else 0)
      else if i = 1 then (if c = 0 then (-1 : ℝ) else 0)
      else (if c = 0 then 0 else 1) := by rfl

/-- Each local center `quadCenter i` lies on the unit circle `‖quadCenter i‖ = 1`. -/
theorem quadCenter_norm (i : Fin 3) : ‖quadCenter i‖ = 1 := by
  have hsq : ‖quadCenter i‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2]
    fin_cases i <;>
      simp [Fin.sum_univ_two, quadCenter_def]
  nlinarith [norm_nonneg (quadCenter i)]

/-- Local quadratic objective $F_i(\mathbf{z}) = \frac{1}{2} \|\mathbf{z} - \mathbf{c}_i\|^2$. -/
noncomputable def quadLocalCost (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ‖z - quadCenter i‖ ^ 2

/-- Definitional unfolding of `quadLocalCost`. -/
theorem quadLocalCost_def (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    quadLocalCost i z = (1 / 2 : ℝ) * ‖z - quadCenter i‖ ^ 2 := by rfl

/-- Evaluation simp lemma for `quadLocalCost`. -/
@[simp, grind =]
theorem quadLocalCost_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    quadLocalCost i z = (1 / 2 : ℝ) * ‖z - quadCenter i‖ ^ 2 := by rfl

private lemma quadLocalCost_hasFDerivAt (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quadLocalCost i) (innerSL ℝ (z - quadCenter i)) z := by
  have hhalf := TauCeti.hasLipschitzGrad_half_norm_sq.hasFDerivAt (z - quadCenter i)
  have hcomp := HasFDerivAt.comp z hhalf ((hasFDerivAt_id z).sub_const (quadCenter i))
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖id x - quadCenter i‖ ^ 2 / 2) =
      quadLocalCost i := by
    ext x
    simp only [id_eq, quadLocalCost_apply]
    ring
  rw [Function.comp_def, hfun] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v
  simp

/-- Closed-form gradient `gradient (quadLocalCost i) z = z - quadCenter i`. -/
theorem quadLocalCost_gradient (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    gradient (quadLocalCost i) z = z - quadCenter i :=
  (hasGradientAt_iff_hasFDerivAt.mpr (quadLocalCost_hasFDerivAt i z)).gradient

/-- Each `quadLocalCost i` has `1`-Lipschitz gradient. -/
theorem quadLocalCost_hasLipschitzGrad (i : Fin 3) :
    TauCeti.HasLipschitzGrad 1 (quadLocalCost i) (gradient (quadLocalCost i)) := by
  refine ⟨zero_le_one, fun z ↦ ?_, fun x y ↦ ?_⟩
  · rw [quadLocalCost_gradient]
    exact quadLocalCost_hasFDerivAt i z
  · rw [quadLocalCost_gradient, quadLocalCost_gradient, sub_sub_sub_cancel_right, one_mul]

/-- Each `quadLocalCost i` is `1`-strongly convex on `Set.univ`. -/
theorem quadLocalCost_strongConvexOn (i : Fin 3) :
    StrongConvexOn Set.univ 1 (quadLocalCost i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hbase := (TauCeti.strongConvexOn_half_mul_norm_sq (1 : ℝ)).2
    (Set.mem_univ (x - quadCenter i)) (Set.mem_univ (y - quadCenter i)) ha hb hab
  have haff : (a • x + b • y) - quadCenter i =
      a • (x - quadCenter i) + b • (y - quadCenter i) := by
    calc (a • x + b • y) - quadCenter i
        = (a • x + b • y) - (a + b) • quadCenter i := by rw [hab, one_smul]
      _ = a • (x - quadCenter i) + b • (y - quadCenter i) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  have hdiff : (x - quadCenter i) - (y - quadCenter i) = x - y := sub_sub_sub_cancel_right x y _
  simpa only [quadLocalCost_apply, haff, hdiff] using hbase

/-- `quadCenter i` is the global minimizer of `quadLocalCost i`. -/
theorem quadCenter_isMinOn (i : Fin 3) :
    IsMinOn (quadLocalCost i) Set.univ (quadCenter i) := by
  rw [isMinOn_iff]
  intro z _
  simp only [quadLocalCost_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero]
  positivity

/-- Global minimizer $\mathbf{z}^* = \frac{1}{3} \sum_{i=0}^2 \mathbf{c}_i = (0, 1/3)$ of the
federated objective `fedDecGlobalCost quadLocalCost`. -/
noncomputable def quadGlobalMin : EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ)⁻¹ • ∑ i : Fin 3, quadCenter i

/-- Definitional unfolding of `quadGlobalMin`. -/
theorem quadGlobalMin_def :
    quadGlobalMin = (3 : ℝ)⁻¹ • ∑ i : Fin 3, quadCenter i := by rfl

/-- `quadGlobalMin` globally minimizes `fedDecGlobalCost quadLocalCost` on `Set.univ`. -/
theorem quadGlobalMin_isMinOn :
    IsMinOn (fedDecGlobalCost quadLocalCost) Set.univ quadGlobalMin := by
  rw [isMinOn_iff]
  intro y _
  rw [fedDecGlobalCost_apply, fedDecGlobalCost_apply]
  have hzero : ∑ i : Fin 3, (quadGlobalMin - quadCenter i) = 0 := by
    rw [sum_sub_distrib, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, quadGlobalMin_def,
      smul_smul]
    norm_num
  have hinner : ∑ i : Fin 3, ⟪quadGlobalMin - quadCenter i, y - quadGlobalMin⟫ = 0 := by
    rw [← sum_inner, hzero, inner_zero_left]
  have hsum : ∑ i : Fin 3, ‖quadGlobalMin - quadCenter i‖ ^ 2 ≤
      ∑ i : Fin 3, ‖y - quadCenter i‖ ^ 2 := by
    have hexp : ∑ i : Fin 3, ‖y - quadCenter i‖ ^ 2 =
        ∑ i : Fin 3, ‖quadGlobalMin - quadCenter i‖ ^ 2 +
          2 * ∑ i : Fin 3, ⟪quadGlobalMin - quadCenter i, y - quadGlobalMin⟫ +
          ∑ _i : Fin 3, ‖y - quadGlobalMin‖ ^ 2 := by
      calc ∑ i : Fin 3, ‖y - quadCenter i‖ ^ 2
          = ∑ i : Fin 3, ‖(quadGlobalMin - quadCenter i) + (y - quadGlobalMin)‖ ^ 2 := by
              refine sum_congr rfl fun i _ ↦ ?_
              rw [add_comm, sub_add_sub_cancel]
        _ = ∑ i : Fin 3, (‖quadGlobalMin - quadCenter i‖ ^ 2 +
              2 * ⟪quadGlobalMin - quadCenter i, y - quadGlobalMin⟫ +
              ‖y - quadGlobalMin‖ ^ 2) :=
              sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
        _ = _ := by simp only [sum_add_distrib, mul_sum]
    have hnn : 0 ≤ ∑ _i : Fin 3, ‖y - quadGlobalMin‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  simp only [quadLocalCost_apply, ← mul_sum]
  nlinarith

/-- Exact heterogeneity value $\Gamma = 4 / 9$ for `quadLocalCost`. -/
theorem quadHeterogeneity_eq :
    fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter = 4 / 9 := by
  rw [fedDecHeterogeneity_def]
  simp only [quadLocalCost_apply, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, sub_zero]
  simp_rw [PiLp.norm_sq_eq_of_L2]
  simp [Fin.sum_univ_three, Fin.sum_univ_two, quadGlobalMin_def, quadCenter_def]
  norm_num

/-- Strict non-i.i.d. heterogeneity
`0 < fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter`. -/
theorem quadHeterogeneity_pos :
    0 < fedDecHeterogeneity quadLocalCost quadGlobalMin quadCenter := by
  rw [quadHeterogeneity_eq]
  norm_num

/-- Zero-mean Rademacher noise vector `(± 1/2, 0)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def quadNoiseVec (b : Bool) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun c : Fin 2 ↦
    if c = 0 then (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0

/-- Definitional unfolding of `quadNoiseVec`. -/
theorem quadNoiseVec_def (b : Bool) :
    quadNoiseVec b = WithLp.toLp 2 fun c : Fin 2 ↦
      if c = 0 then (if b then (1 / 2 : ℝ) else -(1 / 2 : ℝ)) else 0 := by rfl

/-- Constant Euclidean norm `‖quadNoiseVec b‖ = 1 / 2` for both noise realizations. -/
theorem quadNoiseVec_norm (b : Bool) : ‖quadNoiseVec b‖ = 1 / 2 := by
  have hsq : ‖quadNoiseVec b‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    cases b <;> simp [quadNoiseVec_def]
  nlinarith [norm_nonneg (quadNoiseVec b)]

private lemma quadNoiseVec_add_eq_zero : quadNoiseVec true + quadNoiseVec false = 0 := by
  ext c
  fin_cases c <;> simp [quadNoiseVec_def]

/-- Local stochastic gradient estimator
$\nabla F_i(\mathbf{z}, b) = (\mathbf{z} - \mathbf{c}_i) + \boldsymbol{\nu}(b)$. -/
noncomputable def quadGradEst (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    EuclideanSpace ℝ (Fin 2) :=
  (z - quadCenter i) + quadNoiseVec b

/-- Definitional unfolding of `quadGradEst`. -/
theorem quadGradEst_def (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    quadGradEst i z b = (z - quadCenter i) + quadNoiseVec b := by rfl

/-- Evaluation simp lemma for `quadGradEst`. -/
@[simp, grind =]
theorem quadGradEst_apply (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) (b : Bool) :
    quadGradEst i z b = (z - quadCenter i) + quadNoiseVec b := by rfl

/-- Positive per-agent standard deviation parameters $\sigma_i = 1 / 2$. -/
noncomputable def quadSigma : Fin 3 → ℝ :=
  fun _ ↦ 1 / 2

/-- Definitional unfolding of `quadSigma`. -/
theorem quadSigma_def (i : Fin 3) : quadSigma i = 1 / 2 := by rfl

/-- Evaluation simp lemma for `quadSigma`. -/
@[simp, grind =]
theorem quadSigma_apply (i : Fin 3) : quadSigma i = 1 / 2 := by rfl

/-- Strict positivity `0 < quadSigma i` for every agent. -/
theorem quadSigma_pos (i : Fin 3) : 0 < quadSigma i := by
  rw [quadSigma_apply]
  norm_num

/-- Average variance $\overline{\sigma}^2 = 1 / 4$. -/
theorem quadAvgSigmaSq_eq : fedDecAvgSigmaSq quadSigma = 1 / 4 := by
  rw [fedDecAvgSigmaSq_def]
  simp only [quadSigma_apply, sum_const, card_fin, nsmul_eq_mul]
  norm_num

/-- Strict positivity `0 < fedDecAvgSigmaSq quadSigma`. -/
theorem quadAvgSigmaSq_pos : 0 < fedDecAvgSigmaSq quadSigma := by
  rw [quadAvgSigmaSq_eq]
  norm_num

/-- Joint measurability of `quadGradEst i` on `EuclideanSpace ℝ (Fin 2) × Bool`. -/
theorem quadGradEst_measurable (i : Fin 3) :
    Measurable (Function.uncurry (quadGradEst i)) := by
  have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ p.1 - quadCenter i) :=
    (continuous_id.sub continuous_const).measurable.comp measurable_fst
  have hnoise : Measurable quadNoiseVec := fun _ _ ↦ trivial
  have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin 2) × Bool ↦ quadNoiseVec p.2) :=
    hnoise.comp measurable_snd
  exact continuous_add.measurable.comp (h1.prodMk h2)

/-- Every fixed-point stochastic gradient draw belongs to $L^2(\text{quadProbMeasure})$. -/
theorem quadGradEst_memLp (t : ℕ) (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    MemLp (fun ω ↦ quadGradEst i z (quadBatchSeq t i ω)) 2 quadProbMeasure := by
  have hm : Measurable (fun ω : QuadSampleSpace ↦ quadGradEst i z (quadBatchSeq t i ω)) :=
    (quadGradEst_measurable i).comp (measurable_const.prodMk (quadBatchSeq_measurable t i))
  refine MemLp.of_bound hm.aestronglyMeasurable (‖z - quadCenter i‖ + 1 / 2)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [quadGradEst_apply]
  exact (norm_add_le _ _).trans_eq (by rw [quadNoiseVec_norm])

/-- Unbiasedness of `quadGradEst` at every point `z`. -/
theorem quadGradEst_unbiased (t : ℕ) (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, quadGradEst i z (quadBatchSeq t i ω) ∂quadProbMeasure =
      gradient (quadLocalCost i) z := by
  rw [quadLocalCost_gradient]
  let g : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    fun r ↦ quadGradEst i z (decide (r.val < 3))
  have heq : (fun ω : QuadSampleSpace ↦ quadGradEst i z (quadBatchSeq t i ω)) =
      fun ω ↦ g (ω (FedDecRandIdx.batch t i)) := by
    ext ω
    rfl
  rw [heq, integral_eval_quadProbMeasure]
  have hdec : ∑ r : Fin 6, g r = (6 : ℝ) • (z - quadCenter i) := by
    simp only [g, Fin.sum_univ_six, quadGradEst_apply]
    have h0 : decide ((0 : Fin 6).val < 3) = true := by decide
    have h1 : decide ((1 : Fin 6).val < 3) = true := by decide
    have h2 : decide ((2 : Fin 6).val < 3) = true := by decide
    have h3 : decide ((3 : Fin 6).val < 3) = false := by decide
    have h4 : decide ((4 : Fin 6).val < 3) = false := by decide
    have h5 : decide ((5 : Fin 6).val < 3) = false := by decide
    rw [h0, h1, h2, h3, h4, h5]
    have hpair : quadNoiseVec true + quadNoiseVec false = 0 := quadNoiseVec_add_eq_zero
    calc ((z - quadCenter i) + quadNoiseVec true) + ((z - quadCenter i) + quadNoiseVec true) +
          ((z - quadCenter i) + quadNoiseVec true) + ((z - quadCenter i) + quadNoiseVec false) +
          ((z - quadCenter i) + quadNoiseVec false) + ((z - quadCenter i) + quadNoiseVec false)
        = (1 : ℝ) • (z - quadCenter i) + (1 : ℝ) • (z - quadCenter i) +
            (1 : ℝ) • (z - quadCenter i) + (1 : ℝ) • (z - quadCenter i) +
            (1 : ℝ) • (z - quadCenter i) + (1 : ℝ) • (z - quadCenter i) +
            ((quadNoiseVec true + quadNoiseVec false) +
              (quadNoiseVec true + quadNoiseVec false) +
              (quadNoiseVec true + quadNoiseVec false)) := by
            simp only [one_smul]
            abel
      _ = (6 : ℝ) • (z - quadCenter i) := by
            rw [hpair, add_zero, add_zero, add_zero]
            simp only [← add_smul]
            norm_num
  rw [hdec, smul_smul]
  norm_num

/-- Exact positive gradient variance `(quadSigma i) ^ 2 = 1 / 4` at every point `z`. -/
theorem quadGradEst_variance_eq (t : ℕ) (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, ‖quadGradEst i z (quadBatchSeq t i ω) - gradient (quadLocalCost i) z‖ ^ 2
      ∂quadProbMeasure = (quadSigma i) ^ 2 := by
  have hconst : ∀ ω : QuadSampleSpace,
      ‖quadGradEst i z (quadBatchSeq t i ω) - gradient (quadLocalCost i) z‖ ^ 2 =
        (quadSigma i) ^ 2 := fun ω ↦ by
    rw [quadGradEst_apply, quadLocalCost_gradient, add_sub_cancel_left,
      quadNoiseVec_norm, quadSigma_apply]
  simp_rw [hconst]
  simp

/-- Variance upper bound matching Assumption 1. -/
theorem quadGradEst_variance_le (t : ℕ) (i : Fin 3) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, ‖quadGradEst i z (quadBatchSeq t i ω) - gradient (quadLocalCost i) z‖ ^ 2
      ∂quadProbMeasure ≤ (quadSigma i) ^ 2 :=
  (quadGradEst_variance_eq t i z).le

/-! ### Bounded Invariant Iterate Domain and Gradient Second-Moment Bound -/

/-- Closed Euclidean ball of radius `3` around `0` containing all FedDec iterates. -/
noncomputable def quadDomain : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 3

/-- Definitional unfolding of `quadDomain`. -/
theorem quadDomain_def :
    quadDomain = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 3 := by rfl

/-- `quadDomain` is bounded in `EuclideanSpace ℝ (Fin 2)`. -/
theorem quadDomain_isBounded : Bornology.IsBounded quadDomain :=
  Metric.isBounded_closedBall

private lemma quadXHalf_norm_le_three {ηt : ℝ} (hη0 : 0 ≤ ηt) (hη1 : ηt ≤ 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 3) (i : Fin 3) (b : Bool) :
    ‖z - ηt • quadGradEst i z b‖ ≤ 3 := by
  have hrewrite : z - ηt • quadGradEst i z b =
      (1 - ηt) • z + ηt • (quadCenter i - quadNoiseVec b) := by
    rw [quadGradEst_apply, smul_add, smul_sub, smul_sub, sub_smul, one_smul]
    abel
  rw [hrewrite]
  have hcn : ‖quadCenter i - quadNoiseVec b‖ ≤ 3 / 2 := by
    calc ‖quadCenter i - quadNoiseVec b‖
        ≤ ‖quadCenter i‖ + ‖quadNoiseVec b‖ := norm_sub_le _ _
      _ = 1 + 1 / 2 := by rw [quadCenter_norm, quadNoiseVec_norm]
      _ = 3 / 2 := by norm_num
  calc ‖(1 - ηt) • z + ηt • (quadCenter i - quadNoiseVec b)‖
      ≤ ‖(1 - ηt) • z‖ + ‖ηt • (quadCenter i - quadNoiseVec b)‖ := norm_add_le _ _
    _ = (1 - ηt) * ‖z‖ + ηt * ‖quadCenter i - quadNoiseVec b‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hη1),
          Real.norm_of_nonneg hη0]
    _ ≤ (1 - ηt) * 3 + ηt * (3 / 2) := by
        nlinarith [sub_nonneg.mpr hη1]
    _ ≤ 3 := by linarith

private lemma quadIterates_mem_domain_aux {η : ℕ → ℝ}
    (hη0 : ∀ t, 1 ≤ t → 0 ≤ η t) (hη1 : ∀ t, 1 ≤ t → η t ≤ 1) (t : ℕ) :
    (∀ (ω : QuadSampleSpace) (i : Fin 3),
      fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i ∈ quadDomain) ∧
    (∀ (ω : QuadSampleSpace) (i : Fin 3),
      fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i ∈ quadDomain) := by
  induction t with
  | zero =>
    simp [quadDomain_def]
  | succ t ih =>
    cases t with
    | zero =>
      simp [quadDomain_def]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hX : ∀ (ω : QuadSampleSpace) (i : Fin 3),
          fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η (m + 2) ω i ∈
            quadDomain := fun ω i ↦ by
        rw [quadDomain_def, Metric.mem_closedBall, dist_zero_right,
          fedDecX_succ _ _ _ _ _ _ hm1, fedDecMix_apply]
        have hW := quadMixSeq_mem_doublyStochastic (m + 1) ω
        let xh := fedDecXHalfAt 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η (m + 1) ω
        calc ‖∑ j : Fin 3, quadMixSeq (m + 1) ω i j • xh j‖
            ≤ ∑ j : Fin 3, ‖quadMixSeq (m + 1) ω i j • xh j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 3, quadMixSeq (m + 1) ω i j * 3 := by
              refine sum_le_sum fun j _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (nonneg_of_mem_doublyStochastic hW)]
              dsimp only [xh]
              rw [fedDecXHalfAt_def]
              have hz : ‖fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η
                  (m + 1) ω j‖ ≤ 3 := by
                simpa [quadDomain_def, Metric.mem_closedBall, dist_zero_right] using ih.1 ω j
              exact mul_le_mul_of_nonneg_left
                (quadXHalf_norm_le_three (hη0 (m + 1) hm1) (hη1 (m + 1) hm1) hz j _)
                (nonneg_of_mem_doublyStochastic hW)
          _ = 3 := by
              rw [← sum_mul, sum_row_of_mem_doublyStochastic hW i, one_mul]
      have hZ : ∀ (ω : QuadSampleSpace) (i : Fin 3),
          fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η (m + 2) ω i ∈
            quadDomain := fun ω i ↦ by
        rw [fedDecZ_succ _ _ _ _ _ _ hm1]
        by_cases hdvd : 2 ∣ m + 2
        · rw [fedDecBroadcast_of_dvd _ hdvd, quadDomain_def, Metric.mem_closedBall,
            dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
          have hsum : ‖∑ l : Fin 2, fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
              η (m + 2) ω (quadServerSeq (m + 2) l ω)‖ ≤ 6 := by
            calc ‖∑ l : Fin 2, fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
                  η (m + 2) ω (quadServerSeq (m + 2) l ω)‖
                ≤ ∑ l : Fin 2, ‖fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
                    η (m + 2) ω (quadServerSeq (m + 2) l ω)‖ := norm_sum_le _ _
              _ ≤ ∑ _l : Fin 2, (3 : ℝ) := by
                  refine sum_le_sum fun l _ ↦ ?_
                  simpa [quadDomain_def, Metric.mem_closedBall, dist_zero_right] using
                    hX ω (quadServerSeq (m + 2) l ω)
              _ = 6 := by norm_num
          have hcast : ((2 : ℕ) : ℝ)⁻¹ * 6 = 3 := by norm_num
          nlinarith
        · rw [fedDecBroadcast_of_not_dvd _ hdvd]
          exact hX ω i
      exact ⟨hZ, hX⟩

/-- Every iterate `fedDecZ` of the quadratic instance remains in `quadDomain`
(`Metric.closedBall 0 3`) for all time steps `t`, sample paths `ω`, and agents `i`. -/
theorem quadIterates_mem_domain (t : ℕ) (ω : QuadSampleSpace) (i : Fin 3) :
    fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
      (fedDecStepsize 1 (fedDecGamma 1 1 2)) t ω i ∈ quadDomain := by
  refine (quadIterates_mem_domain_aux (fun s _ ↦ ?_) (fun s hs ↦ ?_) t).1 ω i
  · exact (fedDecStepsize_pos zero_lt_one
      (zero_lt_one.trans_le (one_le_fedDecGamma 1 1 (by decide))) s).le
  · exact (fedDecStepsize_le_one_div_four_mul zero_lt_one zero_lt_one 2 hs).trans (by norm_num)

/-- Every post-mixing iterate `fedDecX` of the quadratic instance remains in `quadDomain`. -/
theorem quadIteratesX_mem_domain (t : ℕ) (ω : QuadSampleSpace) (i : Fin 3) :
    fedDecX 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
      (fedDecStepsize 1 (fedDecGamma 1 1 2)) t ω i ∈ quadDomain := by
  refine (quadIterates_mem_domain_aux (fun s _ ↦ ?_) (fun s hs ↦ ?_) t).2 ω i
  · exact (fedDecStepsize_pos zero_lt_one
      (zero_lt_one.trans_le (one_le_fedDecGamma 1 1 (by decide))) s).le
  · exact (fedDecStepsize_le_one_div_four_mul zero_lt_one zero_lt_one 2 hs).trans (by norm_num)

private lemma quadGradEst_norm_le_of_mem_domain (i : Fin 3) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ quadDomain) (b : Bool) :
    ‖quadGradEst i z b‖ ≤ 9 / 2 := by
  have hz3 : ‖z‖ ≤ 3 := by simpa [quadDomain_def, Metric.mem_closedBall, dist_zero_right] using hz
  calc ‖quadGradEst i z b‖
      = ‖(z - quadCenter i) + quadNoiseVec b‖ := by rw [quadGradEst_apply]
    _ ≤ ‖z - quadCenter i‖ + ‖quadNoiseVec b‖ := norm_add_le _ _
    _ ≤ (‖z‖ + ‖quadCenter i‖) + ‖quadNoiseVec b‖ :=
        add_le_add_left (norm_sub_le _ _) _
    _ = ‖z‖ + 1 + 1 / 2 := by rw [quadCenter_norm, quadNoiseVec_norm]
    _ ≤ 9 / 2 := by linarith

/-- Uniform second-moment bound `∫ ω, ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2 ≤ (9 / 2) ^ 2`
for every `z ∈ quadDomain`. -/
theorem quadGradEst_energy_le (t : ℕ) (i : Fin 3)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ quadDomain) :
    ∫ ω, ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2 ∂quadProbMeasure ≤ (9 / 2 : ℝ) ^ 2 := by
  have hm : Measurable (fun ω : QuadSampleSpace ↦
      ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      ((quadGradEst_measurable i).comp (measurable_const.prodMk (quadBatchSeq_measurable t i)))
  have hpt : ∀ ω : QuadSampleSpace,
      ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (quadGradEst_norm_le_of_mem_domain i hz (quadBatchSeq t i ω)) 2
  have hint : Integrable (fun ω : QuadSampleSpace ↦
      ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2) quadProbMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable ((9 / 2 : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  calc ∫ ω, ‖quadGradEst i z (quadBatchSeq t i ω)‖ ^ 2 ∂quadProbMeasure
      ≤ ∫ _ω, (9 / 2 : ℝ) ^ 2 ∂quadProbMeasure :=
        integral_mono hint (integrable_const _) hpt
    _ = (9 / 2 : ℝ) ^ 2 := by simp

/-- Second-moment gradient bound `(9 / 2) ^ 2` along the actual FedDec iterate trajectory. -/
theorem quadGradEst_traj_energy_le (t : ℕ) (i : Fin 3) :
    ∫ ω, ‖quadGradEst i
        (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq
          (fedDecStepsize 1 (fedDecGamma 1 1 2)) t ω i)
        (quadBatchSeq t i ω)‖ ^ 2 ∂quadProbMeasure ≤ (9 / 2 : ℝ) ^ 2 := by
  let η := fedDecStepsize 1 (fedDecGamma 1 1 2)
  have hZ : Measurable (fun ω : QuadSampleSpace ↦
      fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i) :=
    (measurable_pi_apply i).comp (measurable_fedDecZ 2 0 quadGradEst_measurable
      quadMixSeq_measurable quadBatchSeq_measurable quadServerSeq_measurable η t)
  have hm : Measurable (fun ω : QuadSampleSpace ↦
      ‖quadGradEst i (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i)
        (quadBatchSeq t i ω)‖ ^ 2) :=
    (continuous_norm.pow 2).measurable.comp
      ((quadGradEst_measurable i).comp (hZ.prodMk (quadBatchSeq_measurable t i)))
  have hpt : ∀ ω : QuadSampleSpace,
      ‖quadGradEst i (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i)
        (quadBatchSeq t i ω)‖ ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := fun ω ↦
    pow_le_pow_left₀ (norm_nonneg _)
      (quadGradEst_norm_le_of_mem_domain i (quadIterates_mem_domain t ω i)
        (quadBatchSeq t i ω)) 2
  have hint : Integrable (fun ω : QuadSampleSpace ↦
      ‖quadGradEst i (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i)
        (quadBatchSeq t i ω)‖ ^ 2) quadProbMeasure :=
    Integrable.of_bound hm.aestronglyMeasurable ((9 / 2 : ℝ) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  calc ∫ ω, ‖quadGradEst i
          (fedDecZ 2 0 quadGradEst quadMixSeq quadBatchSeq quadServerSeq η t ω i)
          (quadBatchSeq t i ω)‖ ^ 2 ∂quadProbMeasure
      ≤ ∫ _ω, (9 / 2 : ℝ) ^ 2 ∂quadProbMeasure :=
        integral_mono hint (integrable_const _) hpt
    _ = (9 / 2 : ℝ) ^ 2 := by simp

end Papers.arxiv_2306_06715

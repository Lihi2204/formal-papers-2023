module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aadil Oufkir, "Sample-Optimal Quantum
   Process Tomography with Non-Adaptive Incoherent Measurements", arXiv:2301.12925,
   https://arxiv.org/abs/2301.12925, DOI: https://doi.org/10.1109/ISIT54713.2023.10206538.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2301_12925.ChoiProjection
public import Papers.arxiv_2301_12925.Defs
public import Papers.arxiv_2301_12925.EstimatorMoments
public import Papers.arxiv_2301_12925.HaarCalculus

import CslibFrontier.Foundations.Quantum.POVM.Density
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_12925.MatrixBernstein

/-!
# Sample-Optimal Upper Bound for Non-Adaptive Ancilla-Free Process Tomography (`arXiv:2301.12925`)

This module formalizes Algorithm 1 (`Alg`, `main.tex:628-648`) and proves unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 3.3 (`upper-bound`, `main.tex:619-623`)** (`upper_bound_diamond`):
   `numMeasurements ≤ 9000 * din³ * dout³ * log (din * dout) / ε²` in diamond distance for all
   `1 ≤ din`, `1 ≤ dout`, `0 < ε`.
2. **Theorem 3.1 (Surawy-Stepney et al., `main.tex:583-587`)** (`upper_bound_choiTwoDist`):
   `numMeasurements ≤ 18000 * d⁶ * log d / ε²` in `choiTwoDist` for `din = dout = d ≥ 1`, `0 < ε`.
-/

public section

namespace Papers.arxiv_2301_12925

open Matrix Finset MeasureTheory ProbabilityTheory Cslib.Quantum
open scoped ComplexOrder Matrix.Norms.L2Operator Kronecker BigOperators ENNReal

section Algorithm1AndMainUpperBounds

/-- Ancilla-free (`ancillaDim = 1`) lifted version of `rotatedBasisPOVM U`. -/
private noncomputable def ancillaOnePOVM {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    POVM (Fin d) (Fin 1 × Fin d) where
  effect x := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (rotatedBasisPOVM U).effect x
  posSemidef x := Matrix.PosSemidef.one.kronecker ((rotatedBasisPOVM U).posSemidef x)
  sum_effect := by
    ext ⟨a, b⟩ ⟨c, e⟩
    rw [Matrix.sum_apply]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum]
    rw [← Matrix.sum_apply, (rotatedBasisPOVM U).sum_effect]
    by_cases hac : a = c <;> by_cases hbe : b = e <;>
      simp [Matrix.one_apply, hac, hbe, Prod.mk.injEq]

private theorem densityProb_ancillaOnePOVM {din dout : ℕ}
    (N : QuantumChannel din dout) (U : Matrix.unitaryGroup (Fin dout) ℂ)
    (ρ : Matrix (Fin din) (Fin din) ℂ) (x : Fin dout) :
    (ancillaOnePOVM U).densityProb
      (tensorIdMap (Fin 1) N.toLinearMap ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ ρ)) x =
      (rotatedBasisPOVM U).densityProb (N ρ) x := by
  rw [tensorIdMap_kronecker, POVM.densityProb, POVM.densityProb]
  change (((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (rotatedBasisPOVM U).effect x) *
    ((1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ N ρ)).trace.re = _
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_one,
    Fintype.card_fin, Nat.cast_one, one_mul]

/-- Number of Haar-random measurement pairs `M` used by Algorithm 1 (`main.tex:631`). -/
noncomputable def algNumPairs (din dout : ℕ) (ε : ℝ) : ℕ :=
  if din * dout ≤ 1 ∨ 2 * (din : ℝ) * (dout : ℝ) ≤ ε then 0
  else Nat.ceil (1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
    Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2)

/-- Deterministic per-seed measurement strategy for Algorithm 1 (`Alg`, `main.tex:628-648`)
with `M` pairs (`2 * M` ancilla-free measurements) and grid step `η`. -/
noncomputable def processTomographyStrategy {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (M : ℕ) (η : ℝ)
    (ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ) :
    NonAdaptiveAncillaAlg din dout where
  numMeasurements := 2 * M
  step k :=
    let t : Fin M := ⟨k.1 / 2, by omega⟩
    if k.1 % 2 = 0 then
      { ancillaDim := 1
        Outcome := Fin dout
        inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ haarPureState din hdin (ω t).1
        isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
          (isDensityMatrix_haarPureState hdin (ω t).1).posSemidef, by
          rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, one_mul,
            (isDensityMatrix_haarPureState hdin (ω t).1).trace_eq_one]⟩
        povm := ancillaOnePOVM (ω t).2 }
    else
      { ancillaDim := 1
        Outcome := Fin dout
        inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (((din : ℂ)⁻¹) • 1)
        isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
          (isDensityMatrix_maxMixed hdin).posSemidef, by
          rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_one, one_mul,
            (isDensityMatrix_maxMixed hdin).trace_eq_one]⟩
        povm := ancillaOnePOVM (ω t).2 }
  estimate I :=
    if hM : M = 0 then depolarizingChannel din dout hdout
    else
      let Jhat : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
        ((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (ω t).1 (ω t).2
            (cast (by simp [Nat.mul_mod_right]) (I ⟨2 * t.1, by omega⟩))
            (cast (by
              have hmod : (2 * t.1 + 1) % 2 = 1 := by omega
              simp [hmod]) (I ⟨2 * t.1 + 1, by omega⟩))
      QuantumChannel.ofChoiState hdin
        (projectToChoiState hdout (gridDecode η (gridEncode η Jhat)))
        (isChoiState_projectToChoiState hdout _)

/-- **Algorithm 1 (`Alg`, `main.tex:628-648`)**: randomized non-adaptive ancilla-free quantum
process tomography algorithm at target precision `ε > 0`. -/
noncomputable def processTomographyAlg {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (ε : ℝ) : RandomizedNonAdaptiveAncillaAlg din dout where
  Seed := Fin (algNumPairs din dout ε) →
    Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ
  instMeas := inferInstance
  seedLaw := Measure.pi (fun _ : Fin (algNumPairs din dout ε) ↦
    (unitaryHaar din).prod (unitaryHaar dout))
  instProb := by
    have : IsProbabilityMeasure ((unitaryHaar din).prod (unitaryHaar dout)) :=
      Measure.prod.instIsProbabilityMeasure _ _
    infer_instance
  numMeasurements := 2 * algNumPairs din dout ε
  strategy := processTomographyStrategy hdin hdout (algNumPairs din dout ε)
    (ε / (16 * ((din : ℝ) * (dout : ℝ)) ^ 2))
  numMeasurements_eq _ := rfl

/-- Algorithm 1 is ancilla-free (`ancillaDim = 1` at every step). -/
theorem isAncillaFree_processTomographyAlg {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (ε : ℝ) : (processTomographyAlg hdin hdout ε).IsAncillaFree := by
  intro ω k
  dsimp only [processTomographyAlg, processTomographyStrategy]
  split_ifs <;> rfl

private theorem lintegral_pi_prod {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ {M : ℕ} (f : Fin M → α → ℝ≥0∞), (∀ t, Measurable (f t)) →
      (∫⁻ ω : Fin M → α, ∏ t : Fin M, f t (ω t) ∂Measure.pi (fun _ : Fin M ↦ μ)) =
      ∏ t : Fin M, ∫⁻ x, f t x ∂μ
  | 0, f, _ => by
    simp only [Fin.prod_univ_zero, lintegral_const, measure_univ, one_mul]
  | M + 1, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ α) 0
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ) 0
    have hrew : (∫⁻ ω : Fin (M + 1) → α, ∏ t : Fin (M + 1), f t (ω t)
        ∂Measure.pi (fun _ : Fin (M + 1) ↦ μ)) =
        ∫⁻ p : α × (Fin M → α), f 0 p.1 * ∏ t : Fin M, f t.succ (p.2 t)
          ∂(μ.prod (Measure.pi (fun _ : Fin M ↦ μ))) := by
      rw [← hmp.lintegral_comp_emb e.measurableEmbedding]
      refine lintegral_congr fun ω ↦ ?_
      rw [Fin.prod_univ_succ]
      rfl
    rw [hrew, lintegral_prod]
    · have hmeas_tail : Measurable (fun g : Fin M → α ↦ ∏ t : Fin M, f t.succ (g t)) :=
        Finset.measurable_prod univ fun (t : Fin M) _ ↦ (hf t.succ).comp (measurable_pi_apply t)
      simp_rw [lintegral_const_mul _ hmeas_tail, lintegral_mul_const _ (hf 0),
        lintegral_pi_prod μ (fun t ↦ f t.succ) (fun t ↦ hf t.succ), Fin.prod_univ_succ]
    · exact ((hf 0).comp measurable_fst).mul
        ((Finset.measurable_prod univ fun (t : Fin M) _ ↦
          (hf t.succ).comp (measurable_pi_apply t)).comp measurable_snd) |>.aemeasurable

private theorem finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (E : Set α) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

private theorem pi_pairMeasure_eq {din dout : ℕ} (hdin : 0 < din)
    (N : QuantumChannel din dout) (M : ℕ) :
    Measure.pi (fun _ : Fin M ↦ pairMeasure hdin N) =
      ∑ I : Fin M → Fin dout × Fin dout,
        ((Measure.pi (fun _ : Fin M ↦ (unitaryHaar din).prod (unitaryHaar dout))).withDensity
          (fun ω ↦ ∏ t : Fin M,
            ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2))).map
          (fun ω t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) := by
  let μVU := (unitaryHaar din).prod (unitaryHaar dout)
  have : IsProbabilityMeasure μVU := Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure (pairMeasure hdin N) := isProbabilityMeasure_pairMeasure hdin N
  refine Measure.pi_eq fun E hE ↦ ?_
  rw [finset_sum_measure_apply]
  have hterm : ∀ I : Fin M → Fin dout × Fin dout,
      (((Measure.pi (fun _ : Fin M ↦ μVU)).withDensity
        (fun ω ↦ ∏ t : Fin M, ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2))).map
        (fun ω t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2))) (Set.univ.pi E) =
      ∏ t : Fin M, ∫⁻ VU,
        ({VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ |
          (VU.1, VU.2, (I t).1, (I t).2) ∈ E t}).indicator
          (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 (I t).1 (I t).2)) VU ∂μVU := by
    intro I
    have hemb : Measurable (fun ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        fun t : Fin M ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) :=
      measurable_pi_iff.mpr fun t ↦
        (measurable_fst.comp (measurable_pi_apply t)).prodMk
          ((measurable_snd.comp (measurable_pi_apply t)).prodMk
            (measurable_const.prodMk measurable_const))
    have hpre : (fun ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        fun t : Fin M ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) ⁻¹' Set.univ.pi E =
        Set.univ.pi fun t : Fin M ↦ {VU | (VU.1, VU.2, (I t).1, (I t).2) ∈ E t} := by
      ext ω; simp [Set.mem_pi]
    have hEt : ∀ t : Fin M, MeasurableSet
        {VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ |
          (VU.1, VU.2, (I t).1, (I t).2) ∈ E t} := fun t ↦
      (measurable_fst.prodMk (measurable_snd.prodMk (measurable_const.prodMk measurable_const)))
        (hE t)
    rw [Measure.map_apply hemb (MeasurableSet.univ_pi hE), hpre,
      withDensity_apply _ (MeasurableSet.univ_pi hEt),
        ← lintegral_indicator (MeasurableSet.univ_pi hEt)]
    have hind : ∀ ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
        (Set.univ.pi fun t : Fin M ↦
            {VU | (VU.1, VU.2, (I t).1, (I t).2) ∈ E t}).indicator
          (fun ω ↦ ∏ t : Fin M,
            ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2)) ω =
        ∏ t : Fin M, ({VU | (VU.1, VU.2, (I t).1, (I t).2) ∈ E t}).indicator
          (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 (I t).1 (I t).2)) (ω t) := fun ω ↦ by
      by_cases hω : ω ∈ Set.univ.pi fun t : Fin M ↦ {VU | (VU.1, VU.2, (I t).1, (I t).2) ∈ E t}
      · rw [Set.indicator_of_mem hω]
        refine Finset.prod_congr rfl fun t _ ↦
          (Set.indicator_of_mem (hω t trivial)
            (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 (I t).1 (I t).2))).symm
      · rw [Set.indicator_of_notMem hω]
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hω
        obtain ⟨t₀, ht₀⟩ := hω
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ t₀) (Set.indicator_of_notMem ht₀ _)
    simp_rw [hind]
    exact lintegral_pi_prod μVU _ fun t ↦
      (ENNReal.measurable_ofReal.comp
        (continuous_pairProb hdin N (I t).1 (I t).2).measurable).indicator
        (hEt t)
  rw [Finset.sum_congr rfl fun I _ ↦ hterm I]
  have hps := Fintype.prod_sum (fun (t : Fin M) (ij : Fin dout × Fin dout) ↦
    ∫⁻ VU, ({VU : Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ |
      (VU.1, VU.2, ij.1, ij.2) ∈ E t}).indicator
      (fun VU ↦ ENNReal.ofReal (pairProb hdin N VU.1 VU.2 ij.1 ij.2)) VU ∂μVU)
  rw [← hps]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  exact (pairMeasure_apply hdin N (hE t)).symm

private theorem strategy_prob_eq_pi_pairMeasure {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    (N : QuantumChannel din dout) {M : ℕ} (hM : 0 < M) (η : ℝ)
    (P : QuantumChannel din dout → Prop) :
    let strat := processTomographyStrategy hdin hdout M η
    let seedLaw := Measure.pi (fun _ : Fin M ↦ (unitaryHaar din).prod (unitaryHaar dout))
    let estOfSample : (Fin M → PairSample din dout) → QuantumChannel din dout :=
      fun s ↦
        let Jhat := ((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2
        QuantumChannel.ofChoiState hdin
          (projectToChoiState hdout (gridDecode η (gridEncode η Jhat)))
          (isChoiState_projectToChoiState hdout _)
    Integrable (fun ω ↦ (((strat ω).transcriptPMF N).toOuterMeasure
        {I | P ((strat ω).estimate I)}).toReal) seedLaw ∧
      (∫ ω, (((strat ω).transcriptPMF N).toOuterMeasure
        {I | P ((strat ω).estimate I)}).toReal ∂seedLaw) =
      (Measure.pi (fun _ : Fin M ↦ pairMeasure hdin N)).real {s | P (estOfSample s)} := by
  intro strat seedLaw estOfSample
  have : IsProbabilityMeasure ((unitaryHaar din).prod (unitaryHaar dout)) :=
    Measure.prod.instIsProbabilityMeasure _ _
  have : IsProbabilityMeasure seedLaw := inferInstance
  have : IsProbabilityMeasure (pairMeasure hdin N) := isProbabilityMeasure_pairMeasure hdin N
  classical
  -- Measurability of `{s | P (estOfSample s)}` via countable grid quantization
  have hS_meas : MeasurableSet {s : Fin M → PairSample din dout | P (estOfSample s)} := by
    let JhatFn : (Fin M → PairSample din dout) →
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      fun s ↦ ((M : ℝ)⁻¹) • ∑ t : Fin M,
        sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2
    have hJhat_meas : Measurable JhatFn :=
      (Finset.measurable_sum univ fun t _ ↦
        (continuous_sampleChoiEstimator hdin).measurable.comp (measurable_pi_apply t)).const_smul
        (M : ℝ)⁻¹
    have hgrid_meas : @Measurable (Fin M → PairSample din dout)
        (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ) _ ⊤ (gridEncode η ∘ JhatFn) :=
      (measurable_gridEncode η).comp hJhat_meas
    let Q : Set (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ) :=
      {g | P (QuantumChannel.ofChoiState hdin
        (projectToChoiState hdout (gridDecode η g))
        (isChoiState_projectToChoiState hdout _))}
    have hpre : {s : Fin M → PairSample din dout | P (estOfSample s)} =
        (gridEncode η ∘ JhatFn) ⁻¹' Q := rfl
    rw [hpre]
    exact hgrid_meas trivial
  -- Equivalence between `∀ k : Fin (2 * M), (strat ω).step k |>.Outcome` and `Fin M → Fin dout ×
  -- Fin dout`
  have hω_eq : ∀ ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
      (((strat ω).transcriptPMF N).toOuterMeasure {I | P ((strat ω).estimate I)}).toReal =
      ∑ I : Fin M → Fin dout × Fin dout,
        (if P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) then
          ∏ t : Fin M, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2 else 0) := by
    intro ω
    let eI : (∀ k : Fin (strat ω).numMeasurements, ((strat ω).step k).Outcome) ≃
        (Fin M → Fin dout × Fin dout) :=
      { toFun := fun I t ↦
          (cast (by simp [strat, processTomographyStrategy, Nat.mul_mod_right])
              (I ⟨2 * t.1, by change 2 * t.1 < 2 * M; omega⟩),
           cast (by
              have hmod : (2 * t.1 + 1) % 2 = 1 := by omega
              simp [strat, processTomographyStrategy, hmod])
              (I ⟨2 * t.1 + 1, by change 2 * t.1 + 1 < 2 * M; omega⟩))
        invFun := fun I k ↦
          if hk : k.1 % 2 = 0 then
            cast (by simp [strat, processTomographyStrategy, hk])
              (I ⟨k.1 / 2, by have := k.2; change k.1 < 2 * M at this; omega⟩).1
          else
            cast (by simp [strat, processTomographyStrategy, hk])
              (I ⟨k.1 / 2, by have := k.2; change k.1 < 2 * M at this; omega⟩).2
        left_inv := fun I ↦ by
          funext k
          have hcast_eq : ∀ (k₁ k₂ : Fin (strat ω).numMeasurements) (h : k₁ = k₂)
              (h1 : ((strat ω).step k₁).Outcome = Fin dout)
              (h2 : Fin dout = ((strat ω).step k₂).Outcome),
              cast h2 (cast h1 (I k₁)) = I k₂ := fun k₁ _ h _ _ ↦ by
            subst h; rw [cast_cast, cast_eq]
          by_cases hk : k.1 % 2 = 0
          · simp only [hk, dite_true]
            exact hcast_eq ⟨2 * (k.1 / 2), by have := k.2; change k.1 < 2 * M at this; omega⟩ k
              (Fin.ext (by dsimp; omega)) _ _
          · simp only [hk, dite_false]
            exact hcast_eq ⟨2 * (k.1 / 2) + 1, by have := k.2; change k.1 < 2 * M at this; omega⟩ k
              (Fin.ext (by dsimp; omega)) _ _
        right_inv := fun I ↦ by
          funext t
          have h0 : (2 * t.1) % 2 = 0 := by omega
          have hd1 : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin M) = t := Fin.ext (by dsimp; omega)
          ext
          · simp [h0]
          · simp [hd1] }
    have : Fintype (∀ k : Fin (strat ω).numMeasurements, ((strat ω).step k).Outcome) :=
      Fintype.ofEquiv _ eI.symm
    have hmeas_sum : ((strat ω).transcriptPMF N).toOuterMeasure {I | P ((strat ω).estimate I)} =
        ∑ I : ∀ k : Fin (strat ω).numMeasurements, ((strat ω).step k).Outcome,
          if P ((strat ω).estimate I) then (strat ω).transcriptPMF N I else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype]
      exact Finset.sum_congr rfl fun I _ ↦ by by_cases h : P ((strat ω).estimate I) <;> simp [h]
    rw [hmeas_sum, ENNReal.toReal_sum (fun I _ ↦ by
      split_ifs
      · exact PMF.apply_ne_top _ _
      · exact ENNReal.zero_ne_top)]
    refine Fintype.sum_equiv eI _ _ fun I ↦ ?_
    have hest : (strat ω).estimate I =
        estOfSample (fun t ↦ ((ω t).1, (ω t).2, (eI I t).1, (eI I t).2)) := by
      dsimp only [strat, processTomographyStrategy, estOfSample]
      simp only [hM.ne', dite_false]
      rfl
    rw [hest]
    by_cases hP : P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (eI I t).1, (eI I t).2))
    · simp only [hP, ite_true]
      rw [NonAdaptiveAncillaAlg.transcriptPMF_apply, ENNReal.toReal_prod]
      have hnm : (strat ω).numMeasurements = 2 * M := rfl
      have hprod_pair : (∏ k : Fin (strat ω).numMeasurements,
            (((strat ω).step k).outcomePMF N (I k)).toReal) =
          ∏ t : Fin M, ((((strat ω).step ⟨2 * t.1, by omega⟩).outcomePMF N
              (I ⟨2 * t.1, by omega⟩)).toReal *
            (((strat ω).step ⟨2 * t.1 + 1, by omega⟩).outcomePMF N
              (I ⟨2 * t.1 + 1, by omega⟩)).toReal) := by
        let e2 : Fin M × Fin 2 ≃ Fin (strat ω).numMeasurements :=
          { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
            invFun := fun k ↦ (⟨k.1 / 2, by have := k.2; omega⟩, ⟨k.1 % 2, by omega⟩)
            left_inv := fun ⟨t, b⟩ ↦ by ext <;> dsimp <;> omega
            right_inv := fun k ↦ by ext; dsimp; omega }
        rw [← Fintype.prod_equiv e2 _ _ fun _ ↦ rfl, Fintype.prod_prod_type]
        refine Finset.prod_congr rfl fun t _ ↦ ?_
        rw [Fin.prod_univ_two]
        rfl
      rw [hprod_pair]
      refine Finset.prod_congr rfl fun t _ ↦ ?_
      have heven : (((strat ω).step ⟨2 * t.1, by omega⟩).outcomePMF N
          (I ⟨2 * t.1, by omega⟩)).toReal =
          POVM.densityProb (rotatedBasisPOVM (ω t).2)
            (N (haarPureState din hdin (ω t).1)) (eI I t).1 := by
        rw [AncillaMeasurementStep.outcomePMF_apply_toReal]
        have h0 : (2 * t.1) % 2 = 0 := by omega
        have ht : (⟨(2 * t.1) / 2, by omega⟩ : Fin M) = t := Fin.ext (by dsimp; omega)
        have hstep : (strat ω).step ⟨2 * t.1, by omega⟩ =
            { ancillaDim := 1
              Outcome := Fin dout
              inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ haarPureState din hdin (ω t).1
              isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
                (isDensityMatrix_haarPureState hdin (ω t).1).posSemidef, by
                rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
                  one_mul, (isDensityMatrix_haarPureState hdin (ω t).1).trace_eq_one]⟩
              povm := ancillaOnePOVM (ω t).2 } := by
          simp only [strat, processTomographyStrategy, h0, ite_true, ht]
        have hgen : ∀ (st : AncillaMeasurementStep din dout) (x : st.Outcome)
            (hst : st = { ancillaDim := 1
                          Outcome := Fin dout
                          inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ
                            haarPureState din hdin (ω t).1
                          isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
                            (isDensityMatrix_haarPureState hdin (ω t).1).posSemidef, by
                            rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
                              Nat.cast_one, one_mul,
                              (isDensityMatrix_haarPureState hdin (ω t).1).trace_eq_one]⟩
                          povm := ancillaOnePOVM (ω t).2 })
            (hcast : st.Outcome = Fin dout),
            st.povm.densityProb (tensorIdMap (Fin st.ancillaDim) N.toLinearMap st.inputState) x =
              (rotatedBasisPOVM (ω t).2).densityProb (N (haarPureState din hdin (ω t).1))
                (cast hcast x) := by
          intro st x hst hcast; subst hst
          exact densityProb_ancillaOnePOVM N (ω t).2 (haarPureState din hdin (ω t).1) x
        exact hgen _ (I ⟨2 * t.1, by omega⟩) hstep _
      have hodd : (((strat ω).step ⟨2 * t.1 + 1, by omega⟩).outcomePMF N
          (I ⟨2 * t.1 + 1, by omega⟩)).toReal =
          POVM.densityProb (rotatedBasisPOVM (ω t).2)
            (N (((din : ℂ)⁻¹) • 1)) (eI I t).2 := by
        rw [AncillaMeasurementStep.outcomePMF_apply_toReal]
        have hne : ¬ (2 * t.1 + 1) % 2 = 0 := by omega
        have ht : (⟨(2 * t.1 + 1) / 2, by omega⟩ : Fin M) = t := Fin.ext (by dsimp; omega)
        have hstep : (strat ω).step ⟨2 * t.1 + 1, by omega⟩ =
            { ancillaDim := 1
              Outcome := Fin dout
              inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (((din : ℂ)⁻¹) • 1)
              isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
                (isDensityMatrix_maxMixed hdin).posSemidef, by
                rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin, Nat.cast_one,
                  one_mul, (isDensityMatrix_maxMixed hdin).trace_eq_one]⟩
              povm := ancillaOnePOVM (ω t).2 } := by
          simp only [strat, processTomographyStrategy, hne, ite_false, ht]
        have hgen : ∀ (st : AncillaMeasurementStep din dout) (x : st.Outcome)
            (hst : st = { ancillaDim := 1
                          Outcome := Fin dout
                          inputState := (1 : Matrix (Fin 1) (Fin 1) ℂ) ⊗ₖ (((din : ℂ)⁻¹) • 1)
                          isDensityMatrix_input := ⟨Matrix.PosSemidef.one.kronecker
                            (isDensityMatrix_maxMixed hdin).posSemidef, by
                            rw [Matrix.trace_kronecker, Matrix.trace_one, Fintype.card_fin,
                              Nat.cast_one, one_mul,
                              (isDensityMatrix_maxMixed hdin).trace_eq_one]⟩
                          povm := ancillaOnePOVM (ω t).2 })
            (hcast : st.Outcome = Fin dout),
            st.povm.densityProb (tensorIdMap (Fin st.ancillaDim) N.toLinearMap st.inputState) x =
              (rotatedBasisPOVM (ω t).2).densityProb (N (((din : ℂ)⁻¹) • 1))
                (cast hcast x) := by
          intro st x hst hcast; subst hst
          exact densityProb_ancillaOnePOVM N (ω t).2 (((din : ℂ)⁻¹) • 1) x
        exact hgen _ (I ⟨2 * t.1 + 1, by omega⟩) hstep _
      rw [heven, hodd]
      rfl
    · simp [hP]
  simp_rw [hω_eq]
  have hterm_int : ∀ I : Fin M → Fin dout × Fin dout,
      Integrable (fun ω : Fin M →
        Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ ↦
        if P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) then
          ∏ t : Fin M, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2 else 0) seedLaw := by
    intro I
    have hemb : Measurable (fun ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        fun t : Fin M ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) :=
      measurable_pi_iff.mpr fun t ↦
        (measurable_fst.comp (measurable_pi_apply t)).prodMk
          ((measurable_snd.comp (measurable_pi_apply t)).prodMk
            (measurable_const.prodMk measurable_const))
    have hprod_meas : Measurable (fun ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        ∏ t : Fin M, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2) :=
      Finset.measurable_prod univ fun t _ ↦
        (continuous_pairProb hdin N (I t).1 (I t).2).measurable.comp (measurable_pi_apply t)
    have hmeas : Measurable (fun ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ ×
        Matrix.unitaryGroup (Fin dout) ℂ ↦
        if P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) then
          ∏ t : Fin M, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2 else 0) :=
      hprod_meas.ite (hemb hS_meas) measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs,
        abs_of_nonneg (Finset.prod_nonneg fun t _ ↦ pairProb_nonneg hdin N _ _ _ _)]
      have hple : ∀ (s : Finset (Fin M)),
          ∏ t ∈ s, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2 ≤ 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact (mul_le_mul_of_nonneg_left ih (pairProb_nonneg hdin N _ _ _ _)).trans
            (by rw [mul_one]; exact pairProb_le_one hdin N _ _ _ _)
      exact hple univ
    · simp
  refine ⟨integrable_finsetSum univ fun I _ ↦ hterm_int I, ?_⟩
  rw [integral_finsetSum univ fun I _ ↦ hterm_int I, Measure.real, pi_pairMeasure_eq hdin N M,
    finset_sum_measure_apply]
  have hne_top : ∀ I ∈ (univ : Finset (Fin M → Fin dout × Fin dout)),
      (((seedLaw.withDensity (fun ω ↦ ∏ t : Fin M,
          ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2))).map
        (fun ω t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)))
        {s | P (estOfSample s)}) ≠ ⊤ := fun I _ ↦ by
    let emb : (Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ) →
        (Fin M → PairSample din dout) :=
      fun ω t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)
    have hemb : Measurable emb :=
      measurable_pi_iff.mpr fun t ↦
        (measurable_fst.comp (measurable_pi_apply t)).prodMk
          ((measurable_snd.comp (measurable_pi_apply t)).prodMk
            (measurable_const.prodMk measurable_const))
    rw [Measure.map_apply hemb hS_meas, withDensity_apply _ (hemb hS_meas)]
    have hle : (∫⁻ ω in emb ⁻¹' {s | P (estOfSample s)},
        ∏ t : Fin M, ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2)
        ∂seedLaw) ≤ ∫⁻ _ in emb ⁻¹' {s | P (estOfSample s)}, (1 : ℝ≥0∞) ∂seedLaw :=
      lintegral_mono fun ω ↦
        Finset.prod_le_one fun t _ ↦ ENNReal.ofReal_le_one.mpr (pairProb_le_one hdin N _ _ _ _)
    refine ne_of_lt (hle.trans_lt ?_)
    rw [setLIntegral_one]
    exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
  rw [ENNReal.toReal_sum hne_top]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  let emb : (Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ) →
      (Fin M → PairSample din dout) :=
    fun ω t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)
  have hemb : Measurable emb :=
    measurable_pi_iff.mpr fun t ↦
      (measurable_fst.comp (measurable_pi_apply t)).prodMk
        ((measurable_snd.comp (measurable_pi_apply t)).prodMk
          (measurable_const.prodMk measurable_const))
  rw [Measure.map_apply hemb hS_meas, withDensity_apply _ (hemb hS_meas),
    ← lintegral_indicator (hemb hS_meas)]
  have hofReal : ∀ ω : Fin M → Matrix.unitaryGroup (Fin din) ℂ × Matrix.unitaryGroup (Fin dout) ℂ,
      (emb ⁻¹' {s | P (estOfSample s)}).indicator
        (fun ω ↦ ∏ t : Fin M, ENNReal.ofReal (pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2)) ω =
      ENNReal.ofReal (if P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2)) then
        ∏ t : Fin M, pairProb hdin N (ω t).1 (ω t).2 (I t).1 (I t).2 else 0) := fun ω ↦ by
    by_cases hP : P (estOfSample fun t ↦ ((ω t).1, (ω t).2, (I t).1, (I t).2))
    · have hmem : ω ∈ emb ⁻¹' {s | P (estOfSample s)} := hP
      rw [Set.indicator_of_mem hmem]
      simp only [hP, ite_true,
        ENNReal.ofReal_prod_of_nonneg fun t _ ↦ pairProb_nonneg hdin N _ _ _ _]
    · have hmem : ω ∉ emb ⁻¹' {s | P (estOfSample s)} := hP
      rw [Set.indicator_of_notMem hmem]
      simp only [hP, ite_false, ENNReal.ofReal_zero]
  simp_rw [hofReal]
  exact integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun ω ↦ by
      dsimp only
      split_ifs
      · exact Finset.prod_nonneg fun t _ ↦ pairProb_nonneg hdin N _ _ _ _
      · exact le_refl 0)
    (hterm_int I).aestronglyMeasurable

/-- Core high-probability concentration guarantee for Algorithm 1: when `2 ≤ din * dout` and
`0 < ε < 2 * din * dout`, the projected Choi estimate lies within `ε / (din * dout)` of
`choiState N` in operator norm with probability at least `2 / 3`. -/
private theorem processTomographyAlg_choi_opNorm_prob {din dout : ℕ}
    (hdin : 0 < din) (hdout : 0 < dout) {ε : ℝ} (hε : 0 < ε)
    (hd2 : 2 ≤ din * dout) (hε_small : ε < 2 * (din : ℝ) * (dout : ℝ))
    (N : QuantumChannel din dout) :
    let alg := processTomographyAlg hdin hdout ε
    Integrable (fun ω ↦ (((alg.strategy ω).transcriptPMF N).toOuterMeasure
        {I | ‖choiState ((alg.strategy ω).estimate I) - choiState N‖ ≤
          ε / ((din : ℝ) * (dout : ℝ))}).toReal) alg.seedLaw ∧
      (∫ ω, (((alg.strategy ω).transcriptPMF N).toOuterMeasure
        {I | ‖choiState ((alg.strategy ω).estimate I) - choiState N‖ ≤
          ε / ((din : ℝ) * (dout : ℝ))}).toReal ∂alg.seedLaw) ≥ 2 / 3 := by
  intro alg
  set M := algNumPairs din dout ε with hM_def
  have hcond : ¬ (din * dout ≤ 1 ∨ 2 * (din : ℝ) * (dout : ℝ) ≤ ε) := by
    push Not; exact ⟨by omega, hε_small⟩
  have hM_eq : M = Nat.ceil (1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
      Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2) := by
    simp [M, algNumPairs, hcond]
  have hlog6_pos : 0 < Real.log (6 * (din : ℝ) * (dout : ℝ)) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (din : ℝ) * (dout : ℝ) := by exact_mod_cast hd2
    linarith
  have hM_real_ge : 1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
      Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2 ≤ (M : ℝ) := by
    rw [hM_eq]; exact Nat.le_ceil _
  have hM_pos : 0 < M := by
    have hpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM_real_ge
    exact_mod_cast hpos
  let η : ℝ := ε / (16 * ((din : ℝ) * (dout : ℝ)) ^ 2)
  have hη : 0 < η := by positivity
  let P : QuantumChannel din dout → Prop :=
    fun Mhat ↦ ‖choiState Mhat - choiState N‖ ≤ ε / ((din : ℝ) * (dout : ℝ))
  have hbridge := strategy_prob_eq_pi_pairMeasure hdin hdout N hM_pos η P
  refine ⟨hbridge.1, ?_⟩
  change (∫ ω, (((processTomographyStrategy hdin hdout M η ω).transcriptPMF N).toOuterMeasure
    {I | P ((processTomographyStrategy hdin hdout M η ω).estimate I)}).toReal
    ∂Measure.pi (fun _ : Fin M ↦ (unitaryHaar din).prod (unitaryHaar dout))) ≥ 2 / 3
  rw [hbridge.2]
  let μ := Measure.pi (fun _ : Fin M ↦ pairMeasure hdin N)
  have : IsProbabilityMeasure (pairMeasure hdin N) := isProbabilityMeasure_pairMeasure hdin N
  have : IsProbabilityMeasure μ := inferInstance
  -- Reindex `Fin din × Fin dout ≃ Fin (din * dout)` for `matrix_bernstein_opNorm_tail`
  let e := finProdFinEquiv (m := din) (n := dout)
  let X : Fin M → (Fin M → PairSample din dout) → Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ :=
    fun t s ↦ (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2 -
      choiState N)).reindex e e
  have hX_meas : ∀ t : Fin M, Measurable (X t) := fun t ↦ by
    have hreind : Continuous (fun A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
        A.reindex e e) :=
      continuous_pi fun a ↦ continuous_pi fun b ↦
        (continuous_apply (e.symm b)).comp (continuous_apply (e.symm a))
    exact (hreind.comp (((continuous_sampleChoiEstimator hdin).sub continuous_const).const_smul
      (M : ℝ)⁻¹)).measurable.comp (measurable_pi_apply t)
  have hX_indep : iIndepFun X μ := by
    have hsingle_meas : Measurable (fun u : PairSample din dout ↦
        (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 -
          choiState N)).reindex e e) := by
      have hreind : Continuous (fun A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ ↦
          A.reindex e e) :=
        continuous_pi fun a ↦ continuous_pi fun b ↦
          (continuous_apply (e.symm b)).comp (continuous_apply (e.symm a))
      exact (hreind.comp (((continuous_sampleChoiEstimator hdin).sub continuous_const).const_smul
        (M : ℝ)⁻¹)).measurable
    exact ProbabilityTheory.iIndepFun_pi (fun _ ↦ hsingle_meas.aemeasurable)
  have hX_herm : ∀ t s, (X t s).IsHermitian := fun t s ↦ by
    have hH : (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2 -
        choiState N)).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        ((isHermitian_sampleChoiEstimator hdin _ _ _ _).sub
          (isChoiState_choiState N).posSemidef.isHermitian).eq]
    rw [Matrix.IsHermitian] at hH ⊢
    ext a b
    simpa [X, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hH (e.symm a)) (e.symm b)
  have hreind_norm : ∀ A : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ,
      ‖A.reindex e e‖ = ‖A‖ := fun A ↦ by
    refine le_antisymm ?_ ?_
    · rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
      let w : EuclideanSpace ℂ (Fin din × Fin dout) := WithLp.toLp 2 (fun p ↦ v.ofLp (e p))
      have hw : ‖w‖ = ‖v‖ := by
        have hsq : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e _ _ fun p ↦ rfl
        nlinarith [norm_nonneg w, norm_nonneg v]
      have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ := by
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v‖ ^ 2 =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine (Fintype.sum_equiv e _ _ fun p ↦ ?_).symm
          congr 2
          change (A *ᵥ w.ofLp) p = ((A.reindex e e) *ᵥ v.ofLp) (e p)
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, w]
          exact Fintype.sum_equiv e _ _ fun q ↦ by simp
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v),
          norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A w)]
      rw [hmul, ← hw, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ w
    · rw [← Matrix.l2_opNorm_toEuclideanCLM]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (A.reindex e e)) fun w ↦ ?_
      let v : EuclideanSpace ℂ (Fin (din * dout)) := WithLp.toLp 2 (fun i ↦ w.ofLp (e.symm i))
      have hv : ‖v‖ = ‖w‖ := by
        have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          exact Fintype.sum_equiv e.symm _ _ fun i ↦ rfl
        nlinarith [norm_nonneg v, norm_nonneg w]
      have hmul : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ =
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v‖ := by
        have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A w‖ ^ 2 =
            ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          refine Fintype.sum_equiv e _ _ fun p ↦ ?_
          congr 2
          change (A *ᵥ w.ofLp) p = ((A.reindex e e) *ᵥ v.ofLp) (e p)
          simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
            Equiv.symm_apply_apply, v]
          exact Fintype.sum_equiv e _ _ fun q ↦ by simp
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A w),
          norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (A.reindex e e) v)]
      rw [hmul, ← hv, ← Matrix.l2_opNorm_toEuclideanCLM]
      exact ContinuousLinearMap.le_opNorm _ v
  let reindCLM : Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ →L[ℝ]
      Matrix (Fin (din * dout)) (Fin (din * dout)) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A.reindex e e
        map_add' := fun A B ↦ by ext i j; simp [Matrix.reindex_apply]
        map_smul' := fun r A ↦ by ext i j; simp [Matrix.reindex_apply] }
  have hX_mean : ∀ t : Fin M, ∫ s, X t s ∂μ = 0 := fun t ↦ by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ pairMeasure hdin N) t
    have hchange : (∫ s, X t s ∂μ) =
        ∫ u, reindCLM (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 -
          choiState N)) ∂pairMeasure hdin N := by
      have hg_cont : Continuous (fun u : PairSample din dout ↦
          reindCLM (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 -
            choiState N))) :=
        reindCLM.continuous.comp
          (((continuous_sampleChoiEstimator hdin).sub continuous_const).const_smul (M : ℝ)⁻¹)
      have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable
      rw [hmp.map_eq] at h1
      exact h1.symm
    rw [hchange]
    have hint_u : Integrable (fun u : PairSample din dout ↦
        ((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N))
        (pairMeasure hdin N) :=
      Integrable.of_bound
        ((((continuous_sampleChoiEstimator hdin).sub continuous_const).const_smul
          (M : ℝ)⁻¹).aestronglyMeasurable)
        ((M : ℝ)⁻¹ * (10 * (din : ℝ) * (dout : ℝ)))
        (ae_of_all _ fun u ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left
            (opNorm_sampleChoiEstimator_sub_le hdin hdout N u.1 u.2.1 u.2.2.1 u.2.2.2)
              (by positivity))
    rw [reindCLM.integral_comp_comm hint_u, integral_smul]
    have hint_est : Integrable (fun u : PairSample din dout ↦
        sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2) (pairMeasure hdin N) :=
      Integrable.of_bound (continuous_sampleChoiEstimator hdin).aestronglyMeasurable
        (10 * (din : ℝ) * (dout : ℝ) + 1) (ae_of_all _ fun u ↦ by
          have h1 := opNorm_sampleChoiEstimator_sub_le hdin hdout N u.1 u.2.1 u.2.2.1 u.2.2.2
          have h2 : ‖choiState N‖ ≤ 1 :=
            opNorm_le_one_of_isDensityMatrix (isDensityMatrix_choiState hdin N)
          have h3 : sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 =
              (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) + choiState N := by
            abel
          rw [h3]; exact (norm_add_le _ _).trans (by linarith))
    rw [integral_sub hint_est (integrable_const _), integral_sampleChoiEstimator hdin hdout N,
      integral_const, probReal_univ, one_smul, sub_self, smul_zero, map_zero]
  let R : ℝ := 10 * (din : ℝ) * (dout : ℝ) / (M : ℝ)
  let σSq : ℝ := 33 * (din : ℝ) * (dout : ℝ) / (M : ℝ)
  let tval : ℝ := ε / (4 * (din : ℝ) * (dout : ℝ))
  have hX_bound : ∀ t s, ‖X t s‖ ≤ R := fun t s ↦ by
    rw [show X t s = (((M : ℝ)⁻¹) • (sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1
      (s t).2.2.2 - choiState N)).reindex e e from rfl, hreind_norm, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity),
      show R = (M : ℝ)⁻¹ * (10 * (din : ℝ) * (dout : ℝ)) by simp [R, div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left
      (opNorm_sampleChoiEstimator_sub_le hdin hdout N _ _ _ _) (by positivity)
  have hX_var : ‖∑ t : Fin M, ∫ s, X t s * X t s ∂μ‖ ≤ σSq := by
    have hterm_var : ∀ t : Fin M, (∫ s, X t s * X t s ∂μ) =
        ((M : ℝ) ^ 2)⁻¹ • reindCLM (∫ u,
          (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
          (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N)
          ∂pairMeasure hdin N) := fun t ↦ by
      have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin M ↦ pairMeasure hdin N) t
      have hsq_reind : ∀ u : PairSample din dout,
          ((((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 -
            choiState N)).reindex e e) *
          ((((M : ℝ)⁻¹) • (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 -
            choiState N)).reindex e e) =
          ((M : ℝ) ^ 2)⁻¹ • reindCLM
            ((sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
             (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N)) := fun u ↦ by
        ext i j
        simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          Matrix.smul_apply, Complex.real_smul]
        change (∑ k : Fin (din * dout),
          (((M : ℝ)⁻¹ : ℝ) : ℂ) *
            (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N)
              (e.symm i) (e.symm k) *
          ((((M : ℝ)⁻¹ : ℝ) : ℂ) *
            (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N)
              (e.symm k) (e.symm j))) =
          ((((M : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) * ∑ p : Fin din × Fin dout,
            (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) (e.symm i) p *
            (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) p (e.symm j)
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv e.symm _ _ fun k ↦ ?_
        push_cast; ring
      have hchange : (∫ s, X t s * X t s ∂μ) =
          ∫ u, ((M : ℝ) ^ 2)⁻¹ • reindCLM
            ((sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
             (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N))
            ∂pairMeasure hdin N := by
        have hg_cont : Continuous (fun u : PairSample din dout ↦ ((M : ℝ) ^ 2)⁻¹ • reindCLM
            ((sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
             (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N))) :=
          (reindCLM.continuous.comp
            (((continuous_sampleChoiEstimator hdin).sub continuous_const).mul
              ((continuous_sampleChoiEstimator hdin).sub continuous_const))).const_smul
            ((M : ℝ) ^ 2)⁻¹
        have h1 := integral_map (μ := μ) hmp.measurable.aemeasurable hg_cont.aestronglyMeasurable
        rw [hmp.map_eq] at h1
        simpa only [X, hsq_reind] using h1.symm
      rw [hchange, integral_smul]
      have hint_sq : Integrable (fun u : PairSample din dout ↦
          (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
          (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N))
          (pairMeasure hdin N) :=
        Integrable.of_bound (((continuous_sampleChoiEstimator hdin).sub continuous_const).mul
          ((continuous_sampleChoiEstimator hdin).sub continuous_const)).aestronglyMeasurable
          ((10 * (din : ℝ) * (dout : ℝ)) ^ 2)
          (ae_of_all _ fun u ↦ (norm_mul_le _ _).trans (by
            rw [sq]
            exact mul_le_mul (opNorm_sampleChoiEstimator_sub_le hdin hdout N _ _ _ _)
              (opNorm_sampleChoiEstimator_sub_le hdin hdout N _ _ _ _) (norm_nonneg _)
                (by positivity)))
      rw [reindCLM.integral_comp_comm hint_sq]
    simp_rw [hterm_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
    have hcoef : (M : ℝ) * ((M : ℝ) ^ 2)⁻¹ = (M : ℝ)⁻¹ := by field_simp
    rw [hcoef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    change (M : ℝ)⁻¹ * ‖(∫ u,
        (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N) *
        (sampleChoiEstimator hdin u.1 u.2.1 u.2.2.1 u.2.2.2 - choiState N)
        ∂pairMeasure hdin N).reindex e e‖ ≤ σSq
    rw [hreind_norm, show σSq =
      (M : ℝ)⁻¹ * (33 * (din : ℝ) * (dout : ℝ)) by simp [σSq, div_eq_inv_mul]]
    exact mul_le_mul_of_nonneg_left (opNorm_integral_sampleChoiEstimator_sub_sq hdin hdout N)
      (by positivity)
  have hbern := matrix_bernstein_opNorm_tail (Nat.mul_pos hdin hdout) X hX_indep hX_meas hX_herm
    hX_mean (R := R) (σSq := σSq) (t := tval)
    (by positivity) (by positivity) (by positivity) (by positivity) hX_bound hX_var
  -- Bound the Matrix Bernstein tail by `1 / 3`
  have htail_le : μ.real {s | tval ≤ ‖∑ t : Fin M, X t s‖} ≤ 1 / 3 := by
    refine hbern.trans ?_
    have hden_le : σSq + R * tval / 3 ≤ 35 * (din : ℝ) * (dout : ℝ) / (M : ℝ) := by
      have ht_le : tval ≤ 1 / 2 := by
        rw [show tval =
          ε / (4 * (din : ℝ) * (dout : ℝ)) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      set Z : ℝ := (din : ℝ) * (dout : ℝ) / (M : ℝ)
      have hZ_nn : 0 ≤ Z := by positivity
      have hR_eq : R = 10 * Z := by simp [R, Z]; ring
      have hσ_eq : σSq = 33 * Z := by simp [σSq, Z]; ring
      have h35_eq : 35 * (din : ℝ) * (dout : ℝ) / (M : ℝ) = 35 * Z := by simp [Z]; ring
      have hRt : R * tval / 3 ≤ (10 * Z) * (1 / 2) / 3 := by
        rw [hR_eq]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht_le (by positivity))
          (by norm_num)
      linarith
    have hexp_le : -(tval ^ 2 / 2) / (σSq + R * tval / 3) ≤
        -Real.log (6 * (din : ℝ) * (dout : ℝ)) := by
      rw [neg_div, neg_le_neg_iff]
      have hstep1 : Real.log (6 * (din : ℝ) * (dout : ℝ)) ≤
          (tval ^ 2 / 2) / (35 * (din : ℝ) * (dout : ℝ) / (M : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1 : Real.log (6 * (din : ℝ) * (dout : ℝ)) *
            (35 * (din : ℝ) * (dout : ℝ) / (M : ℝ)) ≤
            tval ^ 2 / 2 := by
          have hM_mul : 1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
              Real.log (6 * (din : ℝ) * (dout : ℝ)) ≤ (M : ℝ) * ε ^ 2 :=
            (div_le_iff₀ (by positivity)).mp hM_real_ge
          rw [show tval = ε / (4 * (din : ℝ) * (dout : ℝ)) from rfl]
          have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
          have hdpos : (0 : ℝ) < (din : ℝ) * (dout : ℝ) := by positivity
          rw [mul_div_assoc', div_le_iff₀ hMpos]
          have hsimp : (ε / (4 * (din : ℝ) * (dout : ℝ))) ^ 2 / 2 * (M : ℝ) =
              ((M : ℝ) * ε ^ 2) / (32 * ((din : ℝ) * (dout : ℝ)) ^ 2) := by ring
          rw [hsimp, le_div_iff₀ (by positivity)]
          linarith [show Real.log (6 * (din : ℝ) * (dout : ℝ)) * (35 * (din : ℝ) * (dout : ℝ)) *
            (32 * ((din : ℝ) * (dout : ℝ)) ^ 2) =
            1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 * Real.log (6 * (din : ℝ) * (dout : ℝ)) by ring]
        exact h1
      exact hstep1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le)
    have h6_pos : (0 : ℝ) < 6 * (din : ℝ) * (dout : ℝ) := by positivity
    calc 2 * ((din * dout : ℕ) : ℝ) * Real.exp (-(tval ^ 2 / 2) / (σSq + R * tval / 3))
        ≤ 2 * ((din * dout : ℕ) : ℝ) * Real.exp (-Real.log (6 * (din : ℝ) * (dout : ℝ))) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
      _ = 2 * ((din : ℝ) * (dout : ℝ)) * (6 * (din : ℝ) * (dout : ℝ))⁻¹ := by
          rw [Nat.cast_mul, Real.exp_neg, Real.exp_log h6_pos]
      _ = 1 / 3 := by field_simp; ring
  -- Event inclusion: `‖∑ X t s‖ < tval` implies `P (estOfSample s)`
  have hsub : {s : Fin M → PairSample din dout | ¬ P (QuantumChannel.ofChoiState hdin
      (projectToChoiState hdout (gridDecode η (gridEncode η
        (((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2))))
      (isChoiState_projectToChoiState hdout _))} ⊆
      {s | tval ≤ ‖∑ t : Fin M, X t s‖} := by
    intro s hs
    by_contra hlt
    simp only [Set.mem_ofPred_eq, not_le] at hlt
    apply hs
    change ‖choiState (QuantumChannel.ofChoiState hdin _ _) - choiState N‖ ≤
      ε / ((din : ℝ) * (dout : ℝ))
    rw [choiState_ofChoiState]
    set Jhat := ((M : ℝ)⁻¹) • ∑ t : Fin M,
      sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2
    have hsum_eq : ∑ t : Fin M, X t s = (Jhat - choiState N).reindex e e := by
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM_pos.ne'
      have h1 : ∑ t : Fin M, ((M : ℝ)⁻¹) •
          (sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2 - choiState N) =
          Jhat - choiState N := by
        rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hM_ne,
          one_smul]
      rw [← h1]
      ext a b
      simp [X, Matrix.sum_apply, Matrix.reindex_apply]
    have hJhat_err : ‖Jhat - choiState N‖ < tval := by
      rwa [hsum_eq, hreind_norm] at hlt
    have hgrid_err : ‖gridDecode η (gridEncode η Jhat) - Jhat‖ ≤
        ε / (8 * (din : ℝ) * (dout : ℝ)) := by
      refine (opNorm_gridDecode_gridEncode_sub_le hη Jhat).trans_eq ?_
      simp only [η]; field_simp; ring
    have htri : ‖gridDecode η (gridEncode η Jhat) - choiState N‖ ≤
        ‖gridDecode η (gridEncode η Jhat) - Jhat‖ + ‖Jhat - choiState N‖ := by
      have : gridDecode η (gridEncode η Jhat) - choiState N =
          (gridDecode η (gridEncode η Jhat) - Jhat) + (Jhat - choiState N) := by abel
      rw [this]; exact norm_add_le _ _
    have hproj := opNorm_projectToChoiState_sub_le hdout (gridDecode η (gridEncode η Jhat))
      (isChoiState_choiState N)
    have hpos : (0 : ℝ) < (din : ℝ) * (dout : ℝ) := by positivity
    have hsum3 : ε / (8 * (din : ℝ) * (dout : ℝ)) + ε / (4 * (din : ℝ) * (dout : ℝ)) =
        3 * ε / (8 * (din : ℝ) * (dout : ℝ)) := by ring
    have hle1 : 2 * (3 * ε / (8 * (din : ℝ) * (dout : ℝ))) ≤ ε / ((din : ℝ) * (dout : ℝ)) := by
      have : 2 * (3 * ε / (8 * (din : ℝ) * (dout : ℝ))) =
          (3 / 4) * (ε / ((din : ℝ) * (dout : ℝ))) := by ring
      rw [this]
      nlinarith [div_pos hε hpos]
    linarith [show tval = ε / (4 * (din : ℝ) * (dout : ℝ)) from rfl]
  -- Complement probability `≥ 1 - 1 / 3 = 2 / 3`
  have hS_meas : MeasurableSet {s : Fin M → PairSample din dout | P (QuantumChannel.ofChoiState hdin
      (projectToChoiState hdout (gridDecode η (gridEncode η
        (((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2))))
      (isChoiState_projectToChoiState hdout _))} := by
    let JhatFn : (Fin M → PairSample din dout) →
        Matrix (Fin din × Fin dout) (Fin din × Fin dout) ℂ :=
      fun s ↦ ((M : ℝ)⁻¹) • ∑ t : Fin M,
        sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2
    have hJhat_meas : Measurable JhatFn :=
      (Finset.measurable_sum univ fun t _ ↦
        (continuous_sampleChoiEstimator hdin).measurable.comp (measurable_pi_apply t)).const_smul
        (M : ℝ)⁻¹
    let Q : Set (Fin din × Fin dout → Fin din × Fin dout → ℤ × ℤ) :=
      {g | P (QuantumChannel.ofChoiState hdin
        (projectToChoiState hdout (gridDecode η g))
        (isChoiState_projectToChoiState hdout _))}
    have hpre : {s : Fin M → PairSample din dout | P (QuantumChannel.ofChoiState hdin
        (projectToChoiState hdout (gridDecode η (gridEncode η
          (((M : ℝ)⁻¹) • ∑ t : Fin M,
            sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2))))
        (isChoiState_projectToChoiState hdout _))} = (gridEncode η ∘ JhatFn) ⁻¹' Q := rfl
    rw [hpre]
    exact ((measurable_gridEncode η).comp hJhat_meas) trivial
  have hcompl := probReal_compl_eq_one_sub (μ := μ) hS_meas
  have hfail_le : μ.real ({s | P (QuantumChannel.ofChoiState hdin
      (projectToChoiState hdout (gridDecode η (gridEncode η
        (((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2))))
      (isChoiState_projectToChoiState hdout _))}ᶜ) ≤ 1 / 3 :=
    (measureReal_mono hsub).trans htail_le
  change μ.real {s | P (QuantumChannel.ofChoiState hdin
      (projectToChoiState hdout (gridDecode η (gridEncode η
        (((M : ℝ)⁻¹) • ∑ t : Fin M,
          sampleChoiEstimator hdin (s t).1 (s t).2.1 (s t).2.2.1 (s t).2.2.2))))
      (isChoiState_projectToChoiState hdout _))} ≥ 2 / 3
  linarith

private theorem numMeasurements_processTomographyAlg_le {din dout : ℕ}
    (hdin : 0 < din) (hdout : 0 < dout) {ε : ℝ} (hε : 0 < ε) :
    ((processTomographyAlg hdin hdout ε).numMeasurements : ℝ) ≤
      9000 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 * Real.log ((din : ℝ) * (dout : ℝ)) / ε ^ 2 := by
  change ((2 * algNumPairs din dout ε : ℕ) : ℝ) ≤ _
  unfold algNumPairs
  split_ifs with htriv
  · simp only [mul_zero, Nat.cast_zero]
    have h1 : (1 : ℝ) ≤ (din : ℝ) * (dout : ℝ) := by exact_mod_cast Nat.mul_pos hdin hdout
    have hlog : 0 ≤ Real.log ((din : ℝ) * (dout : ℝ)) := Real.log_nonneg h1
    positivity
  · push Not at htriv
    have hd2 : 2 ≤ din * dout := by omega
    have hdd2 : (2 : ℝ) ≤ (din : ℝ) * (dout : ℝ) := by exact_mod_cast hd2
    have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
        rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)] at h1
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hlog
    have hlog_dd : (1 / 2 : ℝ) ≤ Real.log ((din : ℝ) * (dout : ℝ)) :=
      hlog2_ge.trans (Real.log_le_log (by norm_num) hdd2)
    have hlog6_nn : 0 ≤ Real.log (6 * (din : ℝ) * (dout : ℝ)) :=
      Real.log_nonneg (by linarith)
    have hlog6 : Real.log (6 * (din : ℝ) * (dout : ℝ)) ≤ 4 * Real.log ((din : ℝ) * (dout : ℝ)) := by
      have h6 : Real.log 6 ≤ 3 * Real.log 2 := by
        have hle : (6 : ℝ) ≤ (2 : ℝ) ^ 3 := by norm_num
        have hl := Real.log_le_log (by norm_num) hle
        rwa [Real.log_pow, Nat.cast_ofNat] at hl
      rw [show 6 * (din : ℝ) * (dout : ℝ) = 6 * ((din : ℝ) * (dout : ℝ)) by ring,
        Real.log_mul (by norm_num) (by positivity)]
      linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hdd2]
    set X : ℝ := (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 * Real.log ((din : ℝ) * (dout : ℝ)) / ε ^ 2
    have h1_le : (1 : ℝ) ≤ 4 * X := by
      have hX : 4 * X = 4 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
          Real.log ((din : ℝ) * (dout : ℝ)) / ε ^ 2 := by simp [X]; ring
      rw [hX, le_div_iff₀ (by positivity)]
      have hε2 : ε ^ 2 ≤ 4 * ((din : ℝ) * (dout : ℝ)) ^ 2 := by
        have := htriv.2
        nlinarith
      have hprod_ge : (1 : ℝ) ≤ (din : ℝ) * (dout : ℝ) * Real.log ((din : ℝ) * (dout : ℝ)) := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hprod_ge
        (show (0 : ℝ) ≤ 4 * ((din : ℝ) * (dout : ℝ)) ^ 2 by positivity)
      have hrew : 4 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 * Real.log ((din : ℝ) * (dout : ℝ)) =
          4 * ((din : ℝ) * (dout : ℝ)) ^ 2 *
            ((din : ℝ) * (dout : ℝ) * Real.log ((din : ℝ) * (dout : ℝ))) := by ring
      linarith
    have hceil : (Nat.ceil (1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
        Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2) : ℝ) ≤
        1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
          Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmul6 : 1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
        Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2 ≤ 4480 * X := by
      have : 4480 * X =
          (1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 / ε ^ 2) *
            (4 * Real.log ((din : ℝ) * (dout : ℝ))) := by simp [X]; ring
      rw [this, show 1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
          Real.log (6 * (din : ℝ) * (dout : ℝ)) / ε ^ 2 =
          (1120 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 / ε ^ 2) *
            Real.log (6 * (din : ℝ) * (dout : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left hlog6 (by positivity)
    have hgoal : 9000 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 *
        Real.log ((din : ℝ) * (dout : ℝ)) / ε ^ 2 = 9000 * X := by simp [X]; ring
    rw [hgoal]
    push_cast
    linarith

private theorem unique_channel_one_one (N₁ N₂ : QuantumChannel 1 1) : N₁ = N₂ := by
  apply choiState_injective (by norm_num : 0 < 1)
  have h1 := (isChoiState_choiState N₁).partialTraceRight_eq
  have h2 := (isChoiState_choiState N₂).partialTraceRight_eq
  ext ⟨a, b⟩ ⟨c, e⟩
  fin_cases a; fin_cases b; fin_cases c; fin_cases e
  have ha := congrFun (congrFun (h1.trans h2.symm) 0) 0
  simpa [partialTraceRight_apply] using ha

/-- **Theorem 3.3 (`upper-bound`, `main.tex:619-623`)**:
for all `1 ≤ din`, `1 ≤ dout`, and `0 < ε`, there exists a randomized non-adaptive ancilla-free
quantum process tomography algorithm that is `1/3`-correct at precision `ε` in diamond distance
using at most `9000 * din³ * dout³ * log (din * dout) / ε²` measurements. -/
theorem upper_bound_diamond {din dout : ℕ} (hdin : 0 < din) (hdout : 0 < dout)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RandomizedNonAdaptiveAncillaAlg din dout,
      alg.IsAncillaFree ∧
      alg.IsCorrect ε ∧
      (alg.numMeasurements : ℝ) ≤
        9000 * (din : ℝ) ^ 3 * (dout : ℝ) ^ 3 * Real.log ((din : ℝ) * (dout : ℝ)) / ε ^ 2 := by
  refine ⟨processTomographyAlg hdin hdout ε, isAncillaFree_processTomographyAlg hdin hdout ε,
    ?_, numMeasurements_processTomographyAlg_le hdin hdout hε⟩
  intro N
  by_cases htriv : din * dout ≤ 1 ∨ 2 * (din : ℝ) * (dout : ℝ) ≤ ε
  · have hM0 : algNumPairs din dout ε = 0 := by simp [algNumPairs, htriv]
    have hdist : ∀ ω I,
      diamondDist N (((processTomographyAlg hdin hdout ε).strategy ω).estimate I) ≤ ε := by
      intro ω I
      rcases htriv with hd1 | hε_big
      · have hdin1 : din = 1 := by nlinarith
        have hdout1 : dout = 1 := by nlinarith
        subst hdin1; subst hdout1
        rw [unique_channel_one_one N _, diamondDist_self]
        exact hε.le
      · have hdd : (1 : ℝ) ≤ (din : ℝ) * (dout : ℝ) := by exact_mod_cast Nat.mul_pos hdin hdout
        exact (diamondDist_le_two N _).trans (by linarith)
    have hprob1 : ∀ ω,
      ((((processTomographyAlg hdin hdout ε).strategy ω).transcriptPMF N).toOuterMeasure
        {I | diamondDist N (((processTomographyAlg hdin hdout ε).strategy ω).estimate I) ≤
          ε}).toReal = 1 := by
      intro ω
      have huniv : {I | diamondDist N
          (((processTomographyAlg hdin hdout ε).strategy ω).estimate I) ≤ ε} =
          Set.univ := Set.eq_univ_of_forall (hdist ω)
      rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
    have hs1 := RandomizedNonAdaptiveAncillaAlg.successProb_eq_one_of_forall
      (processTomographyAlg hdin hdout ε) N hdist
    refine ⟨by simp_rw [hprob1]; exact integrable_const _, ?_⟩
    rw [hs1]; norm_num
  · push Not at htriv
    have hd2 : 2 ≤ din * dout := by omega
    have hM_pos : 0 < algNumPairs din dout ε := by
      have hcond : ¬ (din * dout ≤ 1 ∨ 2 * (din : ℝ) * (dout : ℝ) ≤ ε) := by
        push Not; exact ⟨by omega, htriv.2⟩
      have hlog6 : 0 < Real.log (6 * (din : ℝ) * (dout : ℝ)) := by
        apply Real.log_pos
        have : (2 : ℝ) ≤ (din : ℝ) * (dout : ℝ) := by exact_mod_cast hd2
        linarith
      have hpos : (0 : ℝ) < (algNumPairs din dout ε : ℝ) := by
        simp only [algNumPairs, hcond, ite_false]
        exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
      exact_mod_cast hpos
    have hcore := processTomographyAlg_choi_opNorm_prob hdin hdout hε hd2 htriv.2 N
    have hbridge := strategy_prob_eq_pi_pairMeasure hdin hdout N hM_pos
      (ε / (16 * ((din : ℝ) * (dout : ℝ)) ^ 2)) (fun Mhat ↦ diamondDist N Mhat ≤ ε)
    refine ⟨hbridge.1, ?_⟩
    refine RandomizedNonAdaptiveAncillaAlg.le_successProb_of_integral_le
      (processTomographyAlg hdin hdout ε) N hcore.1 hbridge.1 hcore.2 fun ω ↦ ?_
    have hne_top : (((processTomographyAlg hdin hdout ε).strategy ω).transcriptPMF N).toOuterMeasure
        {I | diamondDist N (((processTomographyAlg hdin hdout ε).strategy ω).estimate I) ≤ ε} ≠
        ⊤ := by
      refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
      refine (OuterMeasure.mono _ (Set.subset_univ _)).trans_eq ?_
      change (((processTomographyAlg hdin hdout ε).strategy ω).transcriptPMF N).toOuterMeasure
        Set.univ = 1
      rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
    refine ENNReal.toReal_mono hne_top (OuterMeasure.mono _ ?_)
    intro I hI
    have hlem := diamondDist_le_mul_choi_opNorm N
      (((processTomographyAlg hdin hdout ε).strategy ω).estimate I)
    rw [norm_sub_rev] at hlem
    have hpos : (0 : ℝ) < (din : ℝ) * (dout : ℝ) := by positivity
    calc diamondDist N (((processTomographyAlg hdin hdout ε).strategy ω).estimate I)
        ≤ (din : ℝ) * (dout : ℝ) *
            ‖choiState (((processTomographyAlg hdin hdout ε).strategy ω).estimate I) -
              choiState N‖ := hlem
      _ ≤ (din : ℝ) * (dout : ℝ) * (ε / ((din : ℝ) * (dout : ℝ))) :=
          mul_le_mul_of_nonneg_left hI hpos.le
      _ = ε := mul_div_cancel₀ ε hpos.ne'

/-- **Theorem 3.1 (Surawy-Stepney et al., `main.tex:583-587`)**:
for `din = dout = d ≥ 1` and `0 < ε`, there exists a randomized non-adaptive ancilla-free
quantum process tomography algorithm learning any channel `N : QuantumChannel d d` in the
Choi 2-distance `choiTwoDist N est ≤ ε` with probability at least `2 / 3`, using at most
`18000 * d⁶ * log d / ε²` measurements. -/
theorem upper_bound_choiTwoDist {d : ℕ} (hd : 0 < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ alg : RandomizedNonAdaptiveAncillaAlg d d,
      alg.IsAncillaFree ∧
      (∀ N : QuantumChannel d d,
        Integrable (fun ω ↦ (((alg.strategy ω).transcriptPMF N).toOuterMeasure
            {I | choiTwoDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal) alg.seedLaw ∧
        (∫ ω, (((alg.strategy ω).transcriptPMF N).toOuterMeasure
            {I | choiTwoDist N ((alg.strategy ω).estimate I) ≤ ε}).toReal ∂alg.seedLaw) ≥ 2 / 3) ∧
      (alg.numMeasurements : ℝ) ≤ 18000 * (d : ℝ) ^ 6 * Real.log (d : ℝ) / ε ^ 2 := by
  refine ⟨processTomographyAlg hd hd ε, isAncillaFree_processTomographyAlg hd hd ε, ?_, ?_⟩
  · intro N
    by_cases htriv : d * d ≤ 1 ∨ 2 * (d : ℝ) * (d : ℝ) ≤ ε
    · have hdist : ∀ ω I, choiTwoDist N (((processTomographyAlg hd hd ε).strategy ω).estimate I) ≤
      ε := by
        intro ω I
        rcases htriv with hd1 | hε_big
        · have hd_eq : d = 1 := by nlinarith
          subst hd_eq
          rw [unique_channel_one_one N _, choiTwoDist_self]
          exact hε.le
        · have hle := choiTwoDist_le_two_mul_din hd N
            (((processTomographyAlg hd hd ε).strategy ω).estimate I)
          have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          nlinarith
      have hprob1 : ∀ ω,
        ((((processTomographyAlg hd hd ε).strategy ω).transcriptPMF N).toOuterMeasure
          {I | choiTwoDist N (((processTomographyAlg hd hd ε).strategy ω).estimate I) ≤ ε}).toReal =
            1 := by
        intro ω
        have huniv : {I | choiTwoDist N (((processTomographyAlg hd hd ε).strategy ω).estimate I) ≤
          ε} =
            Set.univ := Set.eq_univ_of_forall (hdist ω)
        rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe, ENNReal.toReal_one]
      simp_rw [hprob1]
      exact ⟨integrable_const _, by rw [integral_const, probReal_univ, one_smul]; norm_num⟩
    · push Not at htriv
      have hd2 : 2 ≤ d * d := by omega
      have hM_pos : 0 < algNumPairs d d ε := by
        have hcond : ¬ (d * d ≤ 1 ∨ 2 * (d : ℝ) * (d : ℝ) ≤ ε) := by
          push Not; exact ⟨by omega, htriv.2⟩
        have hlog6 : 0 < Real.log (6 * (d : ℝ) * (d : ℝ)) := by
          apply Real.log_pos
          have : (2 : ℝ) ≤ (d : ℝ) * (d : ℝ) := by exact_mod_cast hd2
          linarith
        have hpos : (0 : ℝ) < (algNumPairs d d ε : ℝ) := by
          simp only [algNumPairs, hcond, ite_false]
          exact lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
        exact_mod_cast hpos
      have hcore := processTomographyAlg_choi_opNorm_prob hd hd hε hd2 htriv.2 N
      have hbridge := strategy_prob_eq_pi_pairMeasure hd hd N hM_pos
        (ε / (16 * ((d : ℝ) * (d : ℝ)) ^ 2)) (fun Mhat ↦ choiTwoDist N Mhat ≤ ε)
      refine ⟨hbridge.1, ?_⟩
      refine hcore.2.trans (integral_mono hcore.1 hbridge.1 fun ω ↦ ?_)
      have hne_top : (((processTomographyAlg hd hd ε).strategy ω).transcriptPMF N).toOuterMeasure
          {I | choiTwoDist N (((processTomographyAlg hd hd ε).strategy ω).estimate I) ≤ ε} ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        refine (OuterMeasure.mono _ (Set.subset_univ _)).trans_eq ?_
        change (((processTomographyAlg hd hd ε).strategy ω).transcriptPMF N).toOuterMeasure
          Set.univ = 1
        rw [PMF.toOuterMeasure_apply, Set.indicator_univ, PMF.tsum_coe]
      refine ENNReal.toReal_mono hne_top (OuterMeasure.mono _ ?_)
      intro I hI
      change (d : ℝ) * frobNorm (choiState N -
        choiState (((processTomographyAlg hd hd ε).strategy ω).estimate I)) ≤ ε
      have hf := frobNorm_le_sqrt_card_mul_opNorm
        (choiState N - choiState (((processTomographyAlg hd hd ε).strategy ω).estimate I))
      rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg d),
        norm_sub_rev] at hf
      have hdpos : (0 : ℝ) < (d : ℝ) * (d : ℝ) := by positivity
      calc (d : ℝ) * frobNorm (choiState N -
              choiState (((processTomographyAlg hd hd ε).strategy ω).estimate I))
          ≤ (d : ℝ) * ((d : ℝ) * ‖choiState
              (((processTomographyAlg hd hd ε).strategy ω).estimate I) -
              choiState N‖) := mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg d)
        _ = ((d : ℝ) * (d : ℝ)) *
              ‖choiState (((processTomographyAlg hd hd ε).strategy ω).estimate I) -
                choiState N‖ := by
            ring
        _ ≤ ((d : ℝ) * (d : ℝ)) * (ε / ((d : ℝ) * (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hI hdpos.le
        _ = ε := mul_div_cancel₀ ε hdpos.ne'
  · have h := numMeasurements_processTomographyAlg_le hd hd hε
    have hlog : Real.log ((d : ℝ) * (d : ℝ)) = 2 * Real.log (d : ℝ) := by
      rw [Real.log_mul (Nat.cast_ne_zero.mpr hd.ne') (Nat.cast_ne_zero.mpr hd.ne')]; ring
    rw [hlog] at h
    convert h using 1
    ring


end Algorithm1AndMainUpperBounds

end Papers.arxiv_2301_12925

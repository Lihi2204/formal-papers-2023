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

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2306_06715.IterateIndependence

import Mathlib.MeasureTheory.Function.L2Space
import Papers.arxiv_2306_06715.UsefulBounds

/-!
# System Model Remarks for FedDec

Formalizes the mathematical properties remarked in Section 3
(`versions/arxiv/3_model_and_algorithm.tex`) of `arXiv:2306.06715v1`:
1. Unbiasedness and $1/m$ variance reduction of the mini-batch stochastic gradient estimator
   (`miniBatchGradEst_unbiased`, `miniBatchGradEst_variance_le`, lines 61–63).
2. Equivalence between boundedness of the iterate domain and uniform second-moment boundedness of
   local stochastic gradients under $L$-smoothness and $\mu$-strong convexity
   (`integral_gradEst_norm_sq_le_of_mem_set`, `isBounded_of_gradEst_energy_le`, lines 80–88).
3. Connectivity of the underlying inter-agent communication graph whenever the expected mixing Gram
   matrix satisfies $|\widehat{\lambda}_2| < 1$
   (`connected_of_secondEigenvalueAbs_expectedMixGram_lt_one`, lines 11, 128–129).

## Main declarations

- `Papers.arxiv_2306_06715.miniBatchGradEst_unbiased`
- `Papers.arxiv_2306_06715.miniBatchGradEst_variance_le`
- `Papers.arxiv_2306_06715.integral_gradEst_norm_sq_le_of_mem_set`
- `Papers.arxiv_2306_06715.isBounded_of_gradEst_energy_le`
- `Papers.arxiv_2306_06715.connected_of_secondEigenvalueAbs_expectedMixGram_lt_one`

## Source correspondence

- `versions/arxiv/3_model_and_algorithm.tex` (lines 11, 61–63, 80–88, 128–129).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2306_06715

open scoped RealInnerProductSpace Matrix BigOperators ENNReal
open Finset MeasureTheory ProbabilityTheory

section ModelRemarks

variable {Ω : Type*} [MeasurableSpace Ω] {μP : Measure Ω} {d n m : ℕ}

private lemma integrable_finset_sum_mr {ι E : Type*} [NormedAddCommGroup E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μP) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq]
    exact (hf a (mem_insert_self a s)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_mr {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {f : ι → Ω → E} (hf : ∀ i ∈ s, Integrable (f i) μP) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μP = ∑ i ∈ s, ∫ ω, f i ω ∂μP := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, Integrable (f i) μP := fun i hi ↦ hf i (mem_insert_of_mem hi)
    have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact sum_insert ha
    rw [heq, integral_add (hf a (mem_insert_self a s)) (integrable_finset_sum_mr s hs),
      ih hs, sum_insert ha]

private lemma norm_finset_sum_sq_mr {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, v i‖ ^ 2 =
      ∑ i ∈ s, ‖v i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  calc ∑ i ∈ s, ⟪v i, ∑ j ∈ s, v j⟫
      = ∑ i ∈ s, ∑ j ∈ s, ⟪v i, v j⟫ := sum_congr rfl fun i _ ↦ inner_sum _ _ _
    _ = ∑ i ∈ s, (‖v i‖ ^ 2 + ∑ j ∈ s.erase i, ⟪v i, v j⟫) := by
        refine sum_congr rfl fun i hi ↦ ?_
        rw [← add_sum_erase s (fun j ↦ ⟪v i, v j⟫) hi, real_inner_self_eq_norm_sq]
    _ = ∑ i ∈ s, ‖v i‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪v i, v j⟫ := sum_add_distrib

private lemma integral_sum_sq_of_orthog_mr {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (s : Finset ι) {D : ι → Ω → E}
    (hdiag : ∀ i ∈ s, Integrable (fun ω ↦ ‖D i ω‖ ^ 2) μP)
    (hcross_int : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Integrable (fun ω ↦ ⟪D i ω, D j ω⟫) μP)
    (hcross_zero : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪D i ω, D j ω⟫ ∂μP = 0) :
    ∫ ω, ‖∑ i ∈ s, D i ω‖ ^ 2 ∂μP = ∑ i ∈ s, ∫ ω, ‖D i ω‖ ^ 2 ∂μP := by
  classical
  have hint_diag : Integrable (fun ω ↦ ∑ i ∈ s, ‖D i ω‖ ^ 2) μP :=
    integrable_finset_sum_mr s hdiag
  have hint_cross : Integrable (fun ω ↦ ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) μP :=
    integrable_finset_sum_mr s fun i hi ↦ integrable_finset_sum_mr (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  have hzero : ∫ ω, (∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) ∂μP = 0 := by
    rw [integral_finset_sum_mr s fun i hi ↦ integrable_finset_sum_mr (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm]
    refine sum_eq_zero fun i hi ↦ ?_
    rw [integral_finset_sum_mr (s.erase i) fun j hj ↦
      hcross_int i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm]
    exact sum_eq_zero fun j hj ↦
      hcross_zero i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  calc ∫ ω, ‖∑ i ∈ s, D i ω‖ ^ 2 ∂μP
      = ∫ ω, (∑ i ∈ s, ‖D i ω‖ ^ 2 + ∑ i ∈ s, ∑ j ∈ s.erase i, ⟪D i ω, D j ω⟫) ∂μP :=
        integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ norm_finset_sum_sq_mr s (D · ω))
    _ = ∫ ω, ∑ i ∈ s, ‖D i ω‖ ^ 2 ∂μP + 0 := by rw [integral_add hint_diag hint_cross, hzero]
    _ = ∑ i ∈ s, ∫ ω, ‖D i ω‖ ^ 2 ∂μP := by rw [add_zero, integral_finset_sum_mr s hdiag]

/-- Mini-batch stochastic gradient estimator unbiasedness (`3_model_and_algorithm.tex:61-63`):
averaging `m ≥ 1` unbiased sample gradients produces an unbiased mini-batch gradient. -/
theorem miniBatchGradEst_unbiased [NeZero m] {Ψ : Type*}
    (sampleGrad : Fin n → EuclideanSpace ℝ (Fin d) → Ψ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (z g : EuclideanSpace ℝ (Fin d)) (ψ : Fin m → Ω → Ψ)
    (hint : ∀ j : Fin m, Integrable (fun ω ↦ sampleGrad i z (ψ j ω)) μP)
    (hunbiased : ∀ j : Fin m, ∫ ω, sampleGrad i z (ψ j ω) ∂μP = g) :
    ∫ ω, miniBatchGradEst m sampleGrad i z (fun j ↦ ψ j ω) ∂μP = g := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  simp only [miniBatchGradEst_apply]
  rw [integral_smul, integral_finset_sum_mr univ fun j _ ↦ hint j]
  simp only [hunbiased, sum_const, card_fin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ hm0, one_smul]

/-- Mini-batch stochastic gradient variance reduction (`3_model_and_algorithm.tex:61-63`):
for `m ≥ 1` mutually independent unbiased sample draws with variance `≤ σᵢ²`, the mini-batch
estimator has variance `≤ σᵢ² / m`. -/
theorem miniBatchGradEst_variance_le [IsProbabilityMeasure μP] [NeZero m]
    {Ψ : Type*} [MeasurableSpace Ψ]
    (sampleGrad : Fin n → EuclideanSpace ℝ (Fin d) → Ψ → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (z g : EuclideanSpace ℝ (Fin d)) {ψ : Fin m → Ω → Ψ}
    (hψ_meas : ∀ j : Fin m, Measurable (ψ j))
    (hgrad_meas : Measurable (fun ψval ↦ sampleGrad i z ψval))
    (hψ_indep : iIndepFun ψ μP)
    (hL2 : ∀ j : Fin m, MemLp (fun ω ↦ sampleGrad i z (ψ j ω)) 2 μP)
    (hunbiased : ∀ j : Fin m, ∫ ω, sampleGrad i z (ψ j ω) ∂μP = g)
    {σi : ℝ} (hvar : ∀ j : Fin m, ∫ ω, ‖sampleGrad i z (ψ j ω) - g‖ ^ 2 ∂μP ≤ σi ^ 2) :
    ∫ ω, ‖miniBatchGradEst m sampleGrad i z (fun j ↦ ψ j ω) - g‖ ^ 2 ∂μP ≤ σi ^ 2 / (m : ℝ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  let D : Fin m → Ω → EuclideanSpace ℝ (Fin d) := fun j ω ↦ sampleGrad i z (ψ j ω) - g
  have hD_L2 : ∀ j : Fin m, MemLp (D j) 2 μP := fun j ↦ (hL2 j).sub (memLp_const g)
  have hdiag_int : ∀ j : Fin m, Integrable (fun ω ↦ ‖D j ω‖ ^ 2) μP := fun j ↦
    (memLp_two_iff_integrable_sq_norm (hD_L2 j).aestronglyMeasurable).mp (hD_L2 j)
  have hcross : ∀ j k : Fin m, j ≠ k →
      Integrable (fun ω ↦ ⟪D j ω, D k ω⟫) μP ∧ ∫ ω, ⟪D j ω, D k ω⟫ ∂μP = 0 := fun j k hjk ↦ by
    let u : Ψ → EuclideanSpace ℝ (Fin d) := fun ψval ↦ sampleGrad i z ψval - g
    let v : Ψ → Ψ → EuclideanSpace ℝ (Fin d) := fun _ ψval ↦ sampleGrad i z ψval - g
    have hv_meas : Measurable (Function.uncurry v) :=
      (hgrad_meas.comp (@measurable_snd Ψ Ψ _ _)).sub measurable_const
    have hv_zero : ∀ _x : Ψ, ∫ ω, (sampleGrad i z (ψ k ω) - g) ∂μP = 0 := fun _ ↦ by
      rw [integral_sub ((hL2 k).integrable one_le_two) (integrable_const g),
        hunbiased k, integral_const, probReal_univ, one_smul, sub_self]
    exact integral_inner_eq_zero_of_indepFun (hψ_indep.indepFun hjk) (hψ_meas j) (hψ_meas k)
      (u := u) (hgrad_meas.sub measurable_const) (hD_L2 j)
      (v := v) hv_meas (hD_L2 k)
      (fun _ ↦ (hD_L2 k).integrable one_le_two) hv_zero
  have hpt : ∀ ω : Ω, ‖miniBatchGradEst m sampleGrad i z (fun j ↦ ψ j ω) - g‖ ^ 2 =
      ((m : ℝ)⁻¹) ^ 2 * ‖∑ j : Fin m, D j ω‖ ^ 2 := fun ω ↦ by
    have hdiff : miniBatchGradEst m sampleGrad i z (fun j ↦ ψ j ω) - g =
        (m : ℝ)⁻¹ • ∑ j : Fin m, D j ω := by
      simp only [miniBatchGradEst_apply, D, sum_sub_distrib, smul_sub, sum_const, card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hm0, one_smul]
    rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg m)), mul_pow]
  calc ∫ ω, ‖miniBatchGradEst m sampleGrad i z (fun j ↦ ψ j ω) - g‖ ^ 2 ∂μP
      = ((m : ℝ)⁻¹) ^ 2 * ∫ ω, ‖∑ j : Fin m, D j ω‖ ^ 2 ∂μP := by
        rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul]
    _ = ((m : ℝ)⁻¹) ^ 2 * ∑ j : Fin m, ∫ ω, ‖D j ω‖ ^ 2 ∂μP := by
        rw [integral_sum_sq_of_orthog_mr univ (fun j _ ↦ hdiag_int j)
          (fun j _ k _ hjk ↦ (hcross j k hjk).1) (fun j _ k _ hjk ↦ (hcross j k hjk).2)]
    _ ≤ ((m : ℝ)⁻¹) ^ 2 * ∑ _j : Fin m, σi ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ hvar j) (sq_nonneg _)
    _ = σi ^ 2 / (m : ℝ) := by
        rw [sum_const, card_fin, nsmul_eq_mul, div_eq_mul_inv]; field_simp [hm0]

/-- Bounded-domain second-moment bound on stochastic gradients (`3_model_and_algorithm.tex:80-88`):
if `Fᵢ` is `L`-smooth, `D` is a bounded set (`Bornology.IsBounded D`), and the stochastic gradient
has variance `≤ σᵢ²`, then there exists a uniform energy bound `G ≥ 0` such that
`∀ z ∈ D, 𝔼[‖gradEst_i z (ξti)‖²] ≤ G²` (specifically, for `z ∈ Metric.closedBall 0 R`,
`𝔼[‖gradEst_i z (ξti)‖²] ≤ 2 * (‖∇Fᵢ(0)‖ + L * ‖z‖)² + 2 * σᵢ²`). -/
theorem integral_gradEst_norm_sq_le_of_mem_set [IsProbabilityMeasure μP]
    {L σi : ℝ} {Fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_smooth : TauCeti.HasLipschitzGrad L Fi (gradient Fi))
    {Ξ : Type*} {gradEst_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξti : Ω → Ξ} {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Bornology.IsBounded D)
    (hL2 : ∀ z ∈ D, MemLp (fun ω ↦ gradEst_i z (ξti ω)) 2 μP)
    (hvar : ∀ z ∈ D, ∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP ≤ σi ^ 2) :
    (∀ z ∈ D, ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP ≤
      2 * (‖gradient Fi 0‖ + L * ‖z‖) ^ 2 + 2 * σi ^ 2) ∧
    ∃ G : ℝ, 0 ≤ G ∧ ∀ z ∈ D, ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP ≤ G ^ 2 := by
  have hpointwise : ∀ z ∈ D, ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP ≤
      2 * (‖gradient Fi 0‖ + L * ‖z‖) ^ 2 + 2 * σi ^ 2 := fun z hz ↦ by
    have hdiff_L2 : MemLp (fun ω ↦ gradEst_i z (ξti ω) - gradient Fi z) 2 μP :=
      (hL2 z hz).sub (memLp_const (gradient Fi z))
    have hnorm_sq_int : Integrable (fun ω ↦ ‖gradEst_i z (ξti ω)‖ ^ 2) μP :=
      (memLp_two_iff_integrable_sq_norm (hL2 z hz).aestronglyMeasurable).mp (hL2 z hz)
    have hdiff_sq_int : Integrable (fun ω ↦ ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2) μP :=
      (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).mp hdiff_L2
    have hgrad_bound : ‖gradient Fi z‖ ≤ ‖gradient Fi 0‖ + L * ‖z‖ := by
      have htri : ‖gradient Fi z‖ ≤ ‖gradient Fi z - gradient Fi 0‖ + ‖gradient Fi 0‖ := by
        simpa only [sub_add_cancel] using
          norm_add_le (gradient Fi z - gradient Fi 0) (gradient Fi 0)
      have hlip : ‖gradient Fi z - gradient Fi 0‖ ≤ L * ‖z‖ := by
        simpa only [sub_zero] using hF_smooth.lipschitz z 0
      linarith
    have hpt : ∀ ω : Ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ≤
        2 * ‖gradient Fi z‖ ^ 2 + 2 * ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 := fun ω ↦ by
      have htri : ‖gradEst_i z (ξti ω)‖ ≤
          ‖gradient Fi z‖ + ‖gradEst_i z (ξti ω) - gradient Fi z‖ := by
        simpa only [add_sub_cancel] using
          norm_add_le (gradient Fi z) (gradEst_i z (ξti ω) - gradient Fi z)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have ham : 0 ≤ (‖gradient Fi z‖ - ‖gradEst_i z (ξti ω) - gradient Fi z‖) ^ 2 := sq_nonneg _
      linarith
    calc ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP
        ≤ ∫ ω, (2 * ‖gradient Fi z‖ ^ 2 + 2 * ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2) ∂μP :=
          integral_mono hnorm_sq_int ((integrable_const _).add (hdiff_sq_int.const_mul 2)) hpt
      _ = 2 * ‖gradient Fi z‖ ^ 2 + 2 * ∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP := by
          rw [integral_add (integrable_const _) (hdiff_sq_int.const_mul 2), integral_const,
            probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
      _ ≤ 2 * (‖gradient Fi 0‖ + L * ‖z‖) ^ 2 + 2 * σi ^ 2 := by
          have hsq := pow_le_pow_left₀ (norm_nonneg _) hgrad_bound 2
          linarith [hvar z hz]
  obtain ⟨R, hR⟩ := hD.subset_closedBall (0 : EuclideanSpace ℝ (Fin d))
  let R' := max R 0
  let C := 2 * (‖gradient Fi 0‖ + L * R') ^ 2 + 2 * σi ^ 2
  refine ⟨hpointwise, Real.sqrt C, Real.sqrt_nonneg C, fun z hz ↦ ?_⟩
  have hzR : ‖z‖ ≤ R' := by
    have hmem := hR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    exact hmem.trans (le_max_left R 0)
  have hL_nn : 0 ≤ L := hF_smooth.nonneg
  have hbase_nn : 0 ≤ ‖gradient Fi 0‖ + L * ‖z‖ := by positivity
  have hbase_le : ‖gradient Fi 0‖ + L * ‖z‖ ≤ ‖gradient Fi 0‖ + L * R' := by
    linarith [mul_le_mul_of_nonneg_left hzR hL_nn]
  have hsq_le : (‖gradient Fi 0‖ + L * ‖z‖) ^ 2 ≤ (‖gradient Fi 0‖ + L * R') ^ 2 :=
    pow_le_pow_left₀ hbase_nn hbase_le 2
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  calc ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP
      ≤ 2 * (‖gradient Fi 0‖ + L * ‖z‖) ^ 2 + 2 * σi ^ 2 := hpointwise z hz
    _ ≤ C := by dsimp [C]; linarith
    _ = (Real.sqrt C) ^ 2 := (Real.sq_sqrt hC_nn).symm

/-- Converse remark on bounded gradient energy (`3_model_and_algorithm.tex:87`):
for a `μ`-strongly convex (`0 < μ`), `L`-smooth function `Fᵢ` with minimizer `zLocalStar`, if an
unbiased stochastic gradient satisfies `𝔼[‖gradEst_i z (ξti)‖²] ≤ G²` on a set `D`, then
`∀ z ∈ D, ‖z - zLocalStar‖ ≤ |G| / μ`, and in particular `Bornology.IsBounded D`. -/
theorem isBounded_of_gradEst_energy_le [IsProbabilityMeasure μP]
    {μ L G : ℝ} (hμ : 0 < μ) {Fi : EuclideanSpace ℝ (Fin d) → ℝ}
    (hconv : StrongConvexOn Set.univ μ Fi)
    (hsmooth : TauCeti.HasLipschitzGrad L Fi (gradient Fi))
    {zLocalStar : EuclideanSpace ℝ (Fin d)} (hmin : IsMinOn Fi Set.univ zLocalStar)
    {Ξ : Type*} {gradEst_i : EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξti : Ω → Ξ} {D : Set (EuclideanSpace ℝ (Fin d))}
    (hL2 : ∀ z ∈ D, MemLp (fun ω ↦ gradEst_i z (ξti ω)) 2 μP)
    (hunbiased : ∀ z ∈ D, ∫ ω, gradEst_i z (ξti ω) ∂μP = gradient Fi z)
    (henergy : ∀ z ∈ D, ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP ≤ G ^ 2) :
    (∀ z ∈ D, ‖z - zLocalStar‖ ≤ |G| / μ) ∧ Bornology.IsBounded D := by
  have hbound : ∀ z ∈ D, ‖z - zLocalStar‖ ≤ |G| / μ := fun z hz ↦ by
    have hgrad_low := mul_norm_sub_le_norm_gradient hconv hsmooth hmin z
    have hdiff_L2 : MemLp (fun ω ↦ gradEst_i z (ξti ω) - gradient Fi z) 2 μP :=
      (hL2 z hz).sub (memLp_const (gradient Fi z))
    have hdiff_int : Integrable (fun ω ↦ gradEst_i z (ξti ω) - gradient Fi z) μP :=
      hdiff_L2.integrable one_le_two
    have hdiff_sq_int : Integrable (fun ω ↦ ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2) μP :=
      (memLp_two_iff_integrable_sq_norm hdiff_L2.aestronglyMeasurable).mp hdiff_L2
    have hinner_int : Integrable (fun ω ↦ ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫)
        μP :=
      hdiff_int.inner_const (gradient Fi z)
    have hinner_zero : ∫ ω, ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫ ∂μP = 0 := by
      have hswap : (fun ω ↦ ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫) =
          fun ω ↦ ⟪gradient Fi z, gradEst_i z (ξti ω) - gradient Fi z⟫ :=
        funext fun ω ↦ real_inner_comm _ _
      rw [hswap, integral_inner hdiff_int (gradient Fi z),
        integral_sub ((hL2 z hz).integrable one_le_two) (integrable_const _),
        hunbiased z hz, integral_const, probReal_univ, one_smul, sub_self, inner_zero_right]
    have hsum_int : Integrable (fun ω ↦ ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 +
        2 * ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫) μP :=
      hdiff_sq_int.add (hinner_int.const_mul 2)
    have hpyth : ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP =
        ∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP + ‖gradient Fi z‖ ^ 2 := by
      have hexp : ∀ ω : Ω, ‖gradEst_i z (ξti ω)‖ ^ 2 =
          (‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 +
            2 * ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫) +
            ‖gradient Fi z‖ ^ 2 := fun ω ↦ by
        simpa only [sub_add_cancel] using
          norm_add_sq_real (gradEst_i z (ξti ω) - gradient Fi z) (gradient Fi z)
      calc ∫ ω, ‖gradEst_i z (ξti ω)‖ ^ 2 ∂μP
          = ∫ ω, ((‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 +
              2 * ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫) +
              ‖gradient Fi z‖ ^ 2) ∂μP :=
            integral_congr_ae (Filter.Eventually.of_forall hexp)
        _ = (∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP +
              2 * ∫ ω, ⟪gradEst_i z (ξti ω) - gradient Fi z, gradient Fi z⟫ ∂μP) +
              ‖gradient Fi z‖ ^ 2 := by
            rw [integral_add hsum_int (integrable_const _),
              integral_add hdiff_sq_int (hinner_int.const_mul 2), integral_const_mul,
              integral_const, probReal_univ, smul_eq_mul, one_mul]
        _ = ∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP + ‖gradient Fi z‖ ^ 2 := by
            rw [hinner_zero, mul_zero, add_zero]
    have hvar_nn : 0 ≤ ∫ ω, ‖gradEst_i z (ξti ω) - gradient Fi z‖ ^ 2 ∂μP :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hgrad_le : ‖gradient Fi z‖ ≤ |G| := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [henergy z hz])
    rw [le_div_iff₀ hμ]; linarith
  refine ⟨hbound, (Metric.isBounded_closedBall (x := zLocalStar) (r := |G| / μ)).subset ?_⟩
  intro z hz; rw [Metric.mem_closedBall, dist_eq_norm]; exact hbound z hz

/-- Connectivity of the underlying communication graph (`3_model_and_algorithm.tex:11, 128-129`):
if `W₀` is doubly stochastic and supported on the edges of `G` (plus the diagonal), and
`|\lambda_2(\mathbb{E}[W₀ W₀ᵀ])| < 1`, then `G` is connected. -/
theorem connected_of_secondEigenvalueAbs_expectedMixGram_lt_one [NeZero n]
    [IsProbabilityMeasure μP] {G : SimpleGraph (Fin n)}
    {W₀ : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hW_meas : ∀ i j, Measurable fun ω ↦ W₀ ω i j)
    (hW_ds : ∀ ω, W₀ ω ∈ doublyStochastic ℝ (Fin n))
    (hW_graph : ∀ ω i j, i ≠ j → W₀ ω i j ≠ 0 → G.Adj i j)
    (hspec : (expectedMixGram μP W₀).secondEigenvalueAbs < 1) :
    G.Connected := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := expectedMixGram μP W₀
  have hM_symm : M.IsSymm := expectedMixGram_isSymm μP W₀
  have hM_ds : M ∈ doublyStochastic ℝ (Fin n) :=
    expectedMixGram_mem_doublyStochastic μP hW_meas hW_ds
  have hM_col : (1 : Fin n → ℝ) ᵥ* M = 1 := expectedMixGram_vecMul_one μP hW_meas hW_ds
  by_contra hnot
  have hnot_all : ¬ ∀ w : Fin n, G.Reachable 0 w := fun hall ↦
    hnot (G.connected_iff_exists_forall_reachable.mpr ⟨0, hall⟩)
  push Not at hnot_all
  obtain ⟨j₀, hj₀⟩ := hnot_all
  have hM_block : ∀ i j : Fin n, G.Reachable 0 i → ¬ G.Reachable 0 j → M i j = 0 := by
    intro i j hi hj
    rw [show M i j = ∫ ω, (W₀ ω * (W₀ ω)ᵀ) i j ∂μP from expectedMixGram_apply μP W₀ i j]
    have hzero : ∀ ω : Ω, (W₀ ω * (W₀ ω)ᵀ) i j = 0 := fun ω ↦ by
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine sum_eq_zero fun k _ ↦ ?_
      by_cases hk : G.Reachable 0 k
      · have hjk : W₀ ω j k = 0 := by
          by_contra hne
          exact hj (hk.trans (hW_graph ω j k (fun h ↦ hj (h ▸ hk)) hne).symm.reachable)
        rw [hjk, mul_zero]
      · have hik : W₀ ω i k = 0 := by
          by_contra hne
          exact hk (hi.trans (hW_graph ω i k (fun h ↦ hk (h ▸ hi)) hne).reachable)
        rw [hik, zero_mul]
    simp [hzero]
  let x : Fin n → ℝ := fun i ↦ if G.Reachable 0 i then 1 else 0
  have hMx : M *ᵥ x = x := by
    ext i
    simp only [Matrix.mulVec, dotProduct]
    by_cases hi : G.Reachable 0 i
    · have hrow := sum_row_of_mem_doublyStochastic hM_ds i
      have hterm : ∀ j : Fin n, M i j * x j = M i j := fun j ↦ by
        by_cases hj : G.Reachable 0 j
        · simp [x, hj]
        · simp [x, hj, hM_block i j hi hj]
      simp [hterm, hrow, x, hi]
    · have hterm : ∀ j : Fin n, M i j * x j = 0 := fun j ↦ by
        by_cases hj : G.Reachable 0 j
        · have hji : M i j = 0 := by
            have hsym : M i j = M j i := by
              have := congrFun (congrFun hM_symm j) i
              simpa [Matrix.transpose_apply] using this
            rw [hsym]; exact hM_block j i hj hi
          simp [x, hj, hji]
        · simp [x, hj]
      simp [hterm, x, hi]
  let xAvg : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, x i
  let y : Fin n → ℝ := fun i ↦ x i - xAvg
  have hMy : M *ᵥ y = y := by
    ext i
    have hrow := sum_row_of_mem_doublyStochastic hM_ds i
    have hMxi := congrFun hMx i
    simp only [Matrix.mulVec, dotProduct, y, mul_sub, sum_sub_distrib, ← sum_mul, hrow, one_mul]
    simp only [Matrix.mulVec, dotProduct] at hMxi
    rw [hMxi]
  have hy_dot : y ⬝ᵥ (M *ᵥ y) = ∑ i : Fin n, (y i) ^ 2 := by
    rw [hMy]; exact sum_congr rfl fun i _ ↦ (sq (y i)).symm
  have hrayleigh := fact_symm_quadratic_le_secondEigenvalueAbs hM_symm hM_col x
  dsimp only at hrayleigh
  change y ⬝ᵥ (M *ᵥ y) ≤ M.secondEigenvalueAbs * ∑ i : Fin n, (y i) ^ 2 at hrayleigh
  rw [hy_dot] at hrayleigh
  have hsum_pos : 0 < ∑ i : Fin n, (y i) ^ 2 := by
    have hne : y 0 ≠ y j₀ := by
      simp only [y, x, SimpleGraph.Reachable.rfl, ↓reduceIte, hj₀]; norm_num
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin n, y i ≠ 0 := by
      by_cases h0 : y 0 = 0
      · exact ⟨j₀, fun hj ↦ hne (h0.trans hj.symm)⟩
      · exact ⟨0, h0⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
      (single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ i₀))
  exact not_lt_of_ge (show (1 : ℝ) ≤ M.secondEigenvalueAbs by nlinarith) hspec

end ModelRemarks

end Papers.arxiv_2306_06715

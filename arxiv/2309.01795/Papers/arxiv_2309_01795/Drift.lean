module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaojiao Zhang, Jiang Hu, Mikael Johansson,
   "Composite federated learning with heterogeneous data", arXiv:2309.01795 (v1),
   https://arxiv.org/abs/2309.01795. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01795.Assumptions

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cumulative Local Drift Bounds for Composite Federated Learning

Appendix Lemma 3.6 and its convex-indicator
refinement from Jiaojiao Zhang, Jiang Hu, and Mikael Johansson,
*Composite federated learning with heterogeneous data*, `arXiv:2309.01795v1`.

## Main declarations

* `expect_local_drift_sum_sq_le`: Lemma 3.6, bounding the cumulative local drift
  $\mathbb{E}[\sum_{t=0}^{\tau-1} \sum_{i=1}^n
    \|\hat{z}_{i,t}^{r+1} - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2]$.
* `Papers.arxiv_2309_01795.expect_local_drift_sum_sq_le_of_indicator`: indicator-regularizer
  refinement `\label{eq:phi--29-IC}` eliminating the $B_g^2$ bias term when $g = I_{\mathcal{C}}$.

## Source correspondence

* Appendix `\label{app:prf-thm-utility}` (`\label{lem:phi-bar-x}` / `\label{eq:phi--29}`):
  `expect_local_drift_sum_sq_le`.
* Appendix Proof of Corollary 3.8:
  `expect_local_drift_sum_sq_le_of_indicator`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2309_01795

section DriftHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma norm_add_sq_le_two_mul (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  linarith

private lemma norm_add_sq_le_young (a b : H) {c : ℝ} (hc : 0 < c) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + (1 + c⁻¹) * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have h3 : 0 ≤ (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  have hne : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hcross : 2 * (‖a‖ * ‖b‖) ≤ c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 := by
    have hexp : (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 =
        c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
      calc (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2
          = Real.sqrt c ^ 2 * ‖a‖ ^ 2 - 2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (‖a‖ * ‖b‖) +
              (Real.sqrt c ^ 2)⁻¹ * ‖b‖ ^ 2 := by ring
        _ = c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
            rw [hsq, mul_inv_cancel₀ hne]; ring
    linarith
  linarith

private lemma norm_add_sq_le_tau_split (a b : H) {τ : ℕ} (hτ : 2 ≤ τ) :
    ‖a + b‖ ^ 2 ≤ (1 + 1 / ((τ : ℝ) - 1)) * ‖a‖ ^ 2 + (τ : ℝ) * ‖b‖ ^ 2 := by
  have hτ_gt : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ
  have hc : 0 < 1 / ((τ : ℝ) - 1) := by positivity
  have h := norm_add_sq_le_young a b hc
  have hinv : 1 + (1 / ((τ : ℝ) - 1))⁻¹ = (τ : ℝ) := by
    have hne : (τ : ℝ) - 1 ≠ 0 := sub_ne_zero.2 hτ_gt.ne'
    field_simp
    ring
  rwa [hinv] at h

private lemma exp_five_fourths_le_four : Real.exp (5 / 4 : ℝ) ≤ 4 := by
  have he : Real.exp 1 < 27182818286 / 10000000000 := by linarith [Real.exp_one_lt_d9]
  have hpow : Real.exp (5 : ℝ) = (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h5 : Real.exp (5 : ℝ) ≤ (4 : ℝ) ^ 4 := by
    rw [hpow]
    have hle : (Real.exp 1) ^ 5 ≤ (27182818286 / 10000000000 : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Real.exp_pos 1).le he.le 5
    linarith [show (27182818286 / 10000000000 : ℝ) ^ 5 ≤ (4 : ℝ) ^ 4 by norm_num]
  have h4 : (Real.exp (5 / 4 : ℝ)) ^ 4 = Real.exp (5 : ℝ) := by
    rw [← Real.exp_nat_mul]
    norm_num
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by norm_num : 4 ≠ 0)).1
    (h4.trans_le h5)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

private lemma integrable_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, u i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = fun ω ↦ u a ω + ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} {P : Measure Ω} (s : Finset ι)
    (u : ι → Ω → ℝ) (hu : ∀ i ∈ s, Integrable (u i) P) :
    ∫ ω, ∑ i ∈ s, u i ω ∂P = ∑ i ∈ s, ∫ ω, u i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hu a (Finset.mem_insert_self a s))
        (integrable_finset_sum_real s u fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))]
      congr 1
      exact ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi)

omit [InnerProductSpace ℝ H] in
private lemma integrable_norm_sq_of_memLp2 {P : Measure Ω} {f : Ω → H} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2) P := by
  simpa [Real.rpow_two] using hf.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top

omit [InnerProductSpace ℝ H] in
private lemma memLp2_finset_sum {ι : Type*} {P : Measure Ω} (s : Finset ι) (u : ι → Ω → H)
    (hu : ∀ i ∈ s, MemLp (u i) 2 P) :
    MemLp (fun ω ↦ ∑ i ∈ s, u i ω) 2 P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, u i ω) = fun ω ↦ u a ω + ∑ i ∈ s, u i ω := by
        ext ω; simp [Finset.sum_insert ha]
      rw [heq]
      exact (hu a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))

private lemma integrable_inner_of_memLp2 {P : Measure Ω} {f g : Ω → H}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    Integrable (fun ω ↦ ⟪f ω, g ω⟫_ℝ) P := by
  have hmul : MemLp (fun ω ↦ ‖f ω‖ * ‖g ω‖) 1 P := hf.norm.mul hg.norm
  refine (memLp_one_iff_integrable.1 hmul).mono'
    (hf.aestronglyMeasurable.inner (𝕜 := ℝ) hg.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [abs_real_inner_le_norm]

end DriftHelpers

section LocalDriftBounds

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- Shared recursion core for Lemma 3.6 and its indicator refinement. -/
private theorem expect_local_drift_sum_sq_le_core [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L B_bias : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (hB_nonneg : 0 ≤ B_bias)
    (hstep_grad_bound : ∀ (r t : ℕ) (i : Fin n) (ω : Ω), t < τ →
      4 * (η : ℝ) ^ 2 * (τ : ℝ) *
        ‖grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
          grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ≤
      (4 * (τ : ℝ))⁻¹ *
        ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
      (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias)
    (r : ℕ) :
    ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
        ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) +
      (n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hηg
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hL_pos : 0 < L := hf.2.1
  have hmem := memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
  have hmeas := stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg
  let u : Ω → H := fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) r
  let zHat : ℕ → Fin n → Ω → H := fun t i ω ↦ zHatSeq g η η_g τ (x₀ ω) (G ω) r t i
  let z : ℕ → Fin n → Ω → H := fun t i ω ↦ zSeq g η η_g τ (x₀ ω) (G ω) r t i
  let lam : Fin n → Ω → H := fun i ω ↦ lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i
  let s : ℕ → Fin n → Ω → H := fun t i ω ↦
    stochGradAt g η η_g τ x₀ G r t i ω - grad i (z t i ω)
  have hlam_memLp : ∀ i : Fin n, MemLp (lam i) 2 P := fun i ↦ (hmem r).2.2.2.2.2 i
  have hzHat_diff_memLp : ∀ t (i : Fin n), MemLp (fun ω ↦ zHat t i ω - u ω) 2 P := fun t i ↦
    ((hmem r).2.2.2.1 t i).sub (hmem r).2.2.1
  have hlam_sum_eq : ∫ ω, ∑ i : Fin n, ‖lam i ω‖ ^ 2 ∂P =
      ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P +
      (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P := by
    have hpt_lam : ∀ ω : Ω,
        ∑ i : Fin n, ‖lam i ω‖ ^ 2 =
          ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 +
          (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * ‖avgGrad grad (u ω)‖ ^ 2 := by
      intro ω
      have havg_lam : avgVec (fun j ↦ lam j ω) =
          ((η : ℝ) * (τ : ℝ)) • avgGrad grad (u ω) :=
        avgVec_lambdaVec grad g hη hηg τ (x₀ ω) (G ω) r
      have hsum0 : ∑ i : Fin n, ⟪lam i ω - avgVec (fun j ↦ lam j ω),
          avgVec (fun j ↦ lam j ω)⟫_ℝ = 0 := by
        rw [← sum_inner]
        have hs' : ∑ i : Fin n, (lam i ω - avgVec (fun j ↦ lam j ω)) = 0 :=
          sum_sub_avgVec_eq_zero (fun j ↦ lam j ω)
        rw [hs', inner_zero_left]
      calc ∑ i : Fin n, ‖lam i ω‖ ^ 2
          = ∑ i : Fin n, ‖(lam i ω - avgVec (fun j ↦ lam j ω)) +
              avgVec (fun j ↦ lam j ω)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [sub_add_cancel]
        _ = ∑ i : Fin n, (‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 +
              2 * ⟪lam i ω - avgVec (fun j ↦ lam j ω), avgVec (fun j ↦ lam j ω)⟫_ℝ +
              ‖avgVec (fun j ↦ lam j ω)‖ ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real _ _
        _ = ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 +
              (n : ℝ) * ‖avgVec (fun j ↦ lam j ω)‖ ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum0, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ = ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 +
              (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * ‖avgGrad grad (u ω)‖ ^ 2 := by
            rw [havg_lam, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
            ring
    have hgrad_memLp : MemLp (fun ω ↦ avgGrad grad (u ω)) 2 P := by
      simp only [avgGrad_def, avgVec_def]
      refine (memLp2_finset_sum Finset.univ _ fun i _ ↦ ?_).const_smul ((n : ℝ)⁻¹)
      have hlip := (hf.2.2 i).2.lipschitz
      have hu2 := (hmem r).2.2.1
      refine MemLp.mono' ((hu2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
        (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
          ((hmeas r).2.2.1.mono (hsg.le_ambient r 0))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hd := hlip (u ω) 0
      rw [sub_zero] at hd
      have htri : ‖grad i (u ω)‖ ≤ ‖grad i (u ω) - grad i 0‖ + ‖grad i 0‖ := by
        rw [add_comm]; exact norm_le_insert' _ _
      exact htri.trans (add_le_add_left hd _)
    have hdiff_int : Integrable (fun ω ↦
        ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2) P := by
      refine integrable_finset_sum_real Finset.univ _ fun i _ ↦ integrable_norm_sq_of_memLp2 ?_
      refine (hlam_memLp i).sub ?_
      simp only [avgVec_def]
      exact (memLp2_finset_sum Finset.univ _ fun j _ ↦ hlam_memLp j).const_smul ((n : ℝ)⁻¹)
    simp_rw [hpt_lam]
    rw [integral_add hdiff_int ((integrable_norm_sq_of_memLp2 hgrad_memLp).const_mul _),
      integral_const_mul]
  have hRHS_nonneg : 0 ≤
      32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
        ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P +
      32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
        ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P +
      8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) +
      (n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
    have h1 : 0 ≤ ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have h3 : 0 ≤ σ ^ 2 / (b : ℝ) := by positivity
    positivity
  rcases eq_or_ne τ 1 with rfl | hτ_ne1
  · have hlhs0 : ∑ t ∈ Finset.range 1, ∑ i : Fin n, ∫ ω, ‖zHat t i ω - u ω‖ ^ 2 ∂P = 0 := by
      simp [zHat, u]
    simpa [hlhs0] using hRHS_nonneg
  · have hτ_ge2 : 2 ≤ τ := by
      have hpos : 1 ≤ τ := Nat.one_le_iff_ne_zero.2 (NeZero.ne τ)
      omega
    have hτ_sub_pos : (0 : ℝ) < (τ : ℝ) - 1 := by
      have : (1 : ℝ) < (τ : ℝ) := by exact_mod_cast hτ_ge2
      linarith
    let Φ : ℕ → ℝ := fun t ↦ ∑ i : Fin n, ∫ ω, ‖zHat t i ω - u ω‖ ^ 2 ∂P
    let R_const : ℝ :=
      (4 / (τ : ℝ)) * ∫ ω, ∑ i : Fin n, ‖lam i ω‖ ^ 2 ∂P +
      2 * (η : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) +
      (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * (n : ℝ) * B_bias
    have hΦ_zero : Φ 0 = 0 := by simp [Φ, zHat, u]
    have hΦ_rec : ∀ t : ℕ, t < τ →
        Φ (t + 1) ≤ (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * Φ t + R_const := by
      intro t ht
      have hper_i : ∀ i : Fin n,
          ∫ ω, ‖zHat (t + 1) i ω - u ω‖ ^ 2 ∂P ≤
            (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ∫ ω, ‖zHat t i ω - u ω‖ ^ 2 ∂P +
            (4 / (τ : ℝ)) * ∫ ω, ‖lam i ω‖ ^ 2 ∂P +
            2 * (η : ℝ) ^ 2 * (σ ^ 2 / (b : ℝ)) +
            (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
        intro i
        let A : Ω → H := fun ω ↦
          (zHat t i ω - u ω) -
            ((η : ℝ) • (grad i (z t i ω) - grad i (u ω)) + (τ : ℝ)⁻¹ • lam i ω)
        have hdecomp : ∀ ω : Ω, zHat (t + 1) i ω - u ω = A ω - (η : ℝ) • s t i ω := by
          intro ω
          simp only [zHat, zHatSeq_succ, A, lam, lambdaVec_def, s, z, u, stochGradAt_def]
          simp only [smul_add, smul_smul, mul_left_comm (τ : ℝ)⁻¹ (η : ℝ) (τ : ℝ),
            inv_mul_cancel₀ hτ_pos.ne', mul_one]
          module
        have hA_meas : StronglyMeasurable[ℱ r t] A := by
          have hu_meas : StronglyMeasurable[ℱ r t] u :=
            ((hmeas r).2.2.1).mono (hsg.step_mono r (Nat.zero_le t))
          have hcorr_meas : StronglyMeasurable[ℱ r t]
              (fun ω ↦ corrSeq g η η_g τ (x₀ ω) (G ω) r i) :=
            ((hmeas r).2.1 i).mono (hsg.step_mono r (Nat.zero_le t))
          refine ((hmeas r).2.2.2.1 t i |>.sub hu_meas).sub ?_
          refine (StronglyMeasurable.const_smul ?_ _).add
            (StronglyMeasurable.const_smul ?_ _)
          · exact ((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
              ((hmeas r).2.2.2.2 t i)).sub
              ((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable hu_meas)
          · simp only [lam, lambdaVec_def]
            exact StronglyMeasurable.const_smul
              ((StronglyMeasurable.const_smul
                ((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable hu_meas) _).add
                (StronglyMeasurable.const_smul hcorr_meas _)) _
        have hs_memLp : MemLp (s t i) 2 P := by
          refine (hsg.2.2.2.2.2.1 r t i).sub ?_
          have hlip := (hf.2.2 i).2.lipschitz
          have hz2 := (hmem r).2.2.2.2.1 t i
          refine MemLp.mono' ((hz2.norm.const_mul L).add (memLp_const ‖grad i 0‖))
            (((hf.2.2 i).2.continuous_grad.comp_stronglyMeasurable
              (((hmeas r).2.2.2.2 t i).mono (hsg.le_ambient r t))).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun ω ↦ ?_)
          have hd := hlip (z t i ω) 0
          rw [sub_zero] at hd
          have htri : ‖grad i (z t i ω)‖ ≤ ‖grad i (z t i ω) - grad i 0‖ + ‖grad i 0‖ := by
            rw [add_comm]; exact norm_le_insert' _ _
          exact htri.trans (add_le_add_left hd _)
        have hA_memLp : MemLp A 2 P := by
          have hzHat1 : MemLp (fun ω ↦ zHat (t + 1) i ω - u ω) 2 P := hzHat_diff_memLp (t + 1) i
          have heq : A = fun ω ↦ (zHat (t + 1) i ω - u ω) + (η : ℝ) • s t i ω := by
            ext ω; rw [hdecomp ω]; abel
          rw [heq]
          exact hzHat1.add (hs_memLp.const_smul (η : ℝ))
        have hcross_zero : ∫ ω, ⟪A ω, (η : ℝ) • s t i ω⟫_ℝ ∂P = 0 := by
          simp_rw [real_inner_smul_right]
          rw [integral_const_mul,
            integral_inner_eq_zero_of_condExp_eq_zero (hsg.le_ambient r t) hA_meas
              hA_memLp hs_memLp
              (condExp_stochNoise_eq_zero hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r t i),
            mul_zero]
        have horth_step : ∫ ω, ‖zHat (t + 1) i ω - u ω‖ ^ 2 ∂P =
            ∫ ω, ‖A ω‖ ^ 2 ∂P + (η : ℝ) ^ 2 * ∫ ω, ‖s t i ω‖ ^ 2 ∂P := by
          have hsq_eq : (fun ω ↦ ‖zHat (t + 1) i ω - u ω‖ ^ 2) =
              fun ω ↦ (‖A ω‖ ^ 2 - 2 * ⟪A ω, (η : ℝ) • s t i ω⟫_ℝ) +
                (η : ℝ) ^ 2 * ‖s t i ω‖ ^ 2 := by
            ext ω
            rw [hdecomp ω, norm_sub_sq_real, norm_smul,
              Real.norm_of_nonneg (NNReal.coe_nonneg η), mul_pow]
          have hs_eta_memLp : MemLp (fun ω ↦ (η : ℝ) • s t i ω) 2 P :=
            hs_memLp.const_smul (η : ℝ)
          have hab : Integrable (fun ω ↦ ‖A ω‖ ^ 2 - 2 * ⟪A ω, (η : ℝ) • s t i ω⟫_ℝ) P :=
            (integrable_norm_sq_of_memLp2 hA_memLp).sub
              ((integrable_inner_of_memLp2 hA_memLp hs_eta_memLp).const_mul 2)
          rw [hsq_eq, integral_add hab ((integrable_norm_sq_of_memLp2 hs_memLp).const_mul _),
            integral_sub (integrable_norm_sq_of_memLp2 hA_memLp)
              ((integrable_inner_of_memLp2 hA_memLp hs_eta_memLp).const_mul 2),
            integral_const_mul, hcross_zero, mul_zero, sub_zero, integral_const_mul]
        have hA_pt : ∀ ω : Ω, ‖A ω‖ ^ 2 ≤
            (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 +
            (4 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 +
            (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
          intro ω
          have h1 := norm_add_sq_le_tau_split (zHat t i ω - u ω)
            (-((η : ℝ) • (grad i (z t i ω) - grad i (u ω)) + (τ : ℝ)⁻¹ • lam i ω)) hτ_ge2
          have hA_rw : A ω = (zHat t i ω - u ω) +
              (-((η : ℝ) • (grad i (z t i ω) - grad i (u ω)) + (τ : ℝ)⁻¹ • lam i ω)) := by
            simp only [A]; abel
          rw [← hA_rw, norm_neg] at h1
          have h2 := norm_add_sq_le_two_mul
            ((η : ℝ) • (grad i (z t i ω) - grad i (u ω))) ((τ : ℝ)⁻¹ • lam i ω)
          rw [norm_smul, Real.norm_of_nonneg hη_pos.le, mul_pow,
            norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hτ_pos.le), mul_pow] at h2
          have htau_h2 : (τ : ℝ) * ‖(η : ℝ) • (grad i (z t i ω) - grad i (u ω)) +
              (τ : ℝ)⁻¹ • lam i ω‖ ^ 2 ≤
              2 * (η : ℝ) ^ 2 * (τ : ℝ) * ‖grad i (z t i ω) - grad i (u ω)‖ ^ 2 +
              (2 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 := by
            have hm := mul_le_mul_of_nonneg_left h2 hτ_pos.le
            have hr : (τ : ℝ) * (2 * ((η : ℝ) ^ 2 * ‖grad i (z t i ω) - grad i (u ω)‖ ^ 2) +
                2 * (((τ : ℝ)⁻¹) ^ 2 * ‖lam i ω‖ ^ 2)) =
                2 * (η : ℝ) ^ 2 * (τ : ℝ) * ‖grad i (z t i ω) - grad i (u ω)‖ ^ 2 +
                (2 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 := by
              field_simp [hτ_pos.ne']
            rwa [hr] at hm
          have hgb := hstep_grad_bound r t i ω ht
          have hquarter : (4 * (τ : ℝ))⁻¹ ≤ (1 / 4 : ℝ) / ((τ : ℝ) - 1) := by
            have hle : (τ : ℝ) - 1 ≤ (τ : ℝ) := by linarith
            have hinv := inv_anti₀ hτ_sub_pos hle
            rw [div_eq_mul_inv, one_div, mul_inv]
            exact mul_le_mul_of_nonneg_left hinv (by norm_num)
          have hstep_comb : 2 * (η : ℝ) ^ 2 * (τ : ℝ) * ‖grad i (z t i ω) - grad i (u ω)‖ ^ 2 ≤
              ((1 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 +
              (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
            have hnonneg : 0 ≤ (η : ℝ) ^ 2 * (τ : ℝ) * ‖grad i (z t i ω) - grad i (u ω)‖ ^ 2 := by
              positivity
            have h14 : ((4 * (τ : ℝ))⁻¹) * ‖zHat t i ω - u ω‖ ^ 2 ≤
                ((1 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hquarter (sq_nonneg _)
            linarith
          have hlam_24 : (2 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 ≤ (4 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 := by
            have : 2 / (τ : ℝ) ≤ 4 / (τ : ℝ) :=
              div_le_div_of_nonneg_right (by norm_num) hτ_pos.le
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          have hcoeff_eq : 1 + 1 / ((τ : ℝ) - 1) + (1 / 4 : ℝ) / ((τ : ℝ) - 1) =
              1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1) := by ring
          have hcoeff_mul :
              (1 + 1 / ((τ : ℝ) - 1) + (1 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 =
              (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 := by
            rw [hcoeff_eq]
          linarith
        have hA_first : Integrable (fun ω ↦
            (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 +
            (4 / (τ : ℝ)) * ‖lam i ω‖ ^ 2) P :=
          ((integrable_norm_sq_of_memLp2 (hzHat_diff_memLp t i)).const_mul _).add
            ((integrable_norm_sq_of_memLp2 (hlam_memLp i)).const_mul _)
        have hA_int_rhs : Integrable (fun ω ↦
            (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ‖zHat t i ω - u ω‖ ^ 2 +
            (4 / (τ : ℝ)) * ‖lam i ω‖ ^ 2 +
            (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias) P :=
          hA_first.add (integrable_const _)
        have hA_expect : ∫ ω, ‖A ω‖ ^ 2 ∂P ≤
            (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ∫ ω, ‖zHat t i ω - u ω‖ ^ 2 ∂P +
            (4 / (τ : ℝ)) * ∫ ω, ‖lam i ω‖ ^ 2 ∂P +
            (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
          have hm := integral_mono (integrable_norm_sq_of_memLp2 hA_memLp) hA_int_rhs hA_pt
          rw [integral_add hA_first (integrable_const _),
            integral_add
              ((integrable_norm_sq_of_memLp2 (hzHat_diff_memLp t i)).const_mul _)
              ((integrable_norm_sq_of_memLp2 (hlam_memLp i)).const_mul _),
            integral_const_mul, integral_const_mul, integral_const] at hm
          simpa using hm
        have hs_var : (η : ℝ) ^ 2 * ∫ ω, ‖s t i ω‖ ^ 2 ∂P ≤
            2 * (η : ℝ) ^ 2 * (σ ^ 2 / (b : ℝ)) := by
          have hv := hsg.2.2.2.2.2.2.2.1 r t i
          have hσ_nonneg : 0 ≤ σ ^ 2 / (b : ℝ) := by positivity
          nlinarith [sq_nonneg (η : ℝ)]
        linarith
      calc Φ (t + 1)
          = ∑ i : Fin n, ∫ ω, ‖zHat (t + 1) i ω - u ω‖ ^ 2 ∂P := rfl
        _ ≤ ∑ i : Fin n,
              ((1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * ∫ ω, ‖zHat t i ω - u ω‖ ^ 2 ∂P +
              (4 / (τ : ℝ)) * ∫ ω, ‖lam i ω‖ ^ 2 ∂P +
              2 * (η : ℝ) ^ 2 * (σ ^ 2 / (b : ℝ)) +
              (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias) :=
            Finset.sum_le_sum fun i _ ↦ hper_i i
        _ = (1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)) * Φ t + R_const := by
            simp only [Φ, R_const, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [integral_finset_sum_real Finset.univ _ fun i _ ↦
              integrable_norm_sq_of_memLp2 (hlam_memLp i)]
            ring
    let q : ℝ := 1 + (5 / 4 : ℝ) / ((τ : ℝ) - 1)
    have hq_ge1 : 1 ≤ q := by
      have : 0 ≤ (5 / 4 : ℝ) / ((τ : ℝ) - 1) := by positivity
      linarith
    have hR_nonneg : 0 ≤ R_const := by
      have hlam_nn : 0 ≤ ∫ ω, ∑ i : Fin n, ‖lam i ω‖ ^ 2 ∂P :=
        integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hσ_nn : 0 ≤ σ ^ 2 / (b : ℝ) := by positivity
      dsimp only [R_const]
      positivity
    have hΦ_geom : ∀ t : ℕ, t ≤ τ → Φ t ≤ R_const * ∑ l ∈ Finset.range t, q ^ l := by
      intro t ht
      induction t with
      | zero => simp [hΦ_zero]
      | succ t ih =>
          have ht_lt : t < τ := Nat.lt_of_succ_le ht
          have hrec := hΦ_rec t ht_lt
          have hih := ih (Nat.le_of_lt ht_lt)
          rw [Finset.sum_range_succ', mul_add, pow_zero, mul_one]
          have hq_mul : q * Φ t ≤ R_const * ∑ l ∈ Finset.range t, q ^ (l + 1) := by
            calc q * Φ t
                ≤ q * (R_const * ∑ l ∈ Finset.range t, q ^ l) :=
                  mul_le_mul_of_nonneg_left hih (by positivity)
              _ = R_const * (q * ∑ l ∈ Finset.range t, q ^ l) := by ring
              _ = R_const * ∑ l ∈ Finset.range t, q ^ (l + 1) := by
                  rw [Finset.mul_sum]
                  refine congrArg (R_const * ·) (Finset.sum_congr rfl fun l _ ↦ ?_)
                  rw [← pow_succ']
          linarith
    have hΦ_unif : ∀ t : ℕ, t < τ → Φ t ≤ 4 * (τ : ℝ) * R_const := by
      intro t ht
      have hgeom := hΦ_geom t (Nat.le_of_lt ht)
      have hsum_le : ∑ l ∈ Finset.range t, q ^ l ≤ 4 * (τ : ℝ) := by
        have hterm : ∀ l ∈ Finset.range t, q ^ l ≤ 4 := by
          intro l hl
          have hl_lt : l < τ := lt_trans (Finset.mem_range.1 hl) ht
          have hl_le : (l : ℝ) ≤ (τ : ℝ) - 1 := by
            have : l + 1 ≤ τ := hl_lt
            have : (l : ℝ) + 1 ≤ (τ : ℝ) := by exact_mod_cast this
            linarith
          have hexp1 : q ≤ Real.exp ((5 / 4 : ℝ) / ((τ : ℝ) - 1)) := by
            have h := Real.add_one_le_exp ((5 / 4 : ℝ) / ((τ : ℝ) - 1))
            linarith
          have hexp2 : q ^ l ≤ (Real.exp ((5 / 4 : ℝ) / ((τ : ℝ) - 1))) ^ l :=
            pow_le_pow_left₀ (by positivity) hexp1 l
          rw [← Real.exp_nat_mul] at hexp2
          have harg : (l : ℝ) * ((5 / 4 : ℝ) / ((τ : ℝ) - 1)) ≤ 5 / 4 := by
            calc (l : ℝ) * ((5 / 4 : ℝ) / ((τ : ℝ) - 1))
                ≤ ((τ : ℝ) - 1) * ((5 / 4 : ℝ) / ((τ : ℝ) - 1)) :=
                  mul_le_mul_of_nonneg_right hl_le (by positivity)
              _ = 5 / 4 := by field_simp [hτ_sub_pos.ne']
          exact hexp2.trans ((Real.exp_le_exp.2 harg).trans exp_five_fourths_le_four)
        calc ∑ l ∈ Finset.range t, q ^ l
            ≤ ∑ _ ∈ Finset.range t, (4 : ℝ) := Finset.sum_le_sum hterm
          _ = (t : ℝ) * 4 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ ≤ (τ : ℝ) * 4 := by
              have ht_le : (t : ℝ) ≤ (τ : ℝ) := by exact_mod_cast ht.le
              linarith
          _ = 4 * (τ : ℝ) := by ring
      calc Φ t
          ≤ R_const * ∑ l ∈ Finset.range t, q ^ l := hgeom
        _ ≤ R_const * (4 * (τ : ℝ)) := mul_le_mul_of_nonneg_left hsum_le hR_nonneg
        _ = 4 * (τ : ℝ) * R_const := by ring
    have htotal : ∑ t ∈ Finset.range τ, Φ t ≤ 4 * (τ : ℝ) ^ 2 * R_const := by
      calc ∑ t ∈ Finset.range τ, Φ t
          ≤ ∑ _ ∈ Finset.range τ, (4 * (τ : ℝ) * R_const) :=
            Finset.sum_le_sum fun t ht ↦ hΦ_unif t (Finset.mem_range.1 ht)
        _ = (τ : ℝ) * (4 * (τ : ℝ) * R_const) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ = 4 * (τ : ℝ) ^ 2 * R_const := by ring
    have hexpand : 4 * (τ : ℝ) ^ 2 * R_const =
        16 * (τ : ℝ) * ∫ ω, ∑ i : Fin n, ‖lam i ω‖ ^ 2 ∂P +
        8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) +
        (n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_bias := by
      dsimp only [R_const]
      field_simp [hτ_pos.ne']
      ring
    rw [hexpand, hlam_sum_eq] at htotal
    have hlam_diff_nn : 0 ≤ ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P :=
      integral_nonneg fun ω ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hgrad_nn : 0 ≤ ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hassoc : 16 * (τ : ℝ) *
        ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P) =
        16 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P := by ring
    have h16_32 : 16 * (τ : ℝ) *
        (∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P +
        (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P) ≤
        32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P +
        32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P := by
      rw [mul_add, hassoc]
      have h1 : 16 * (τ : ℝ) * ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P ≤
          32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n, ‖lam i ω - avgVec (fun j ↦ lam j ω)‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_right (by linarith) hlam_diff_nn
      have h2 : 16 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P ≤
          32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * ∫ ω, ‖avgGrad grad (u ω)‖ ^ 2 ∂P := by
        have hmon : 0 ≤ (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) := by
          have := hη_pos.le; positivity
        exact mul_le_mul_of_nonneg_right (by linarith) hgrad_nn
      exact add_le_add h1 h2
    dsimp only [Φ, zHat, u, lam] at htotal h16_32
    linarith

/-- **Lemma 3.6 (`\label{lem:phi-bar-x}`, Eq. `\label{eq:phi--29}`)**:
under Assumptions 3.1, 3.2 (bounded subgradient `B_g`), and 3.3, if
$0 < \eta \le \frac{1}{4\sqrt{2}\,L\,\tau}$, then
$$\mathbb{E}\left[\sum_{t=0}^{\tau-1}\sum_{i=1}^n
  \|\hat{z}_{i,t}^{r+1} - P_{\tilde{\eta} g}(\bar{x}^{r+1})\|^2\right] \le
32\tau\,\mathbb{E}\left[\sum_{i=1}^n \|\Lambda_i^{r+1} - \bar{\Lambda}^{r+1}\|^2\right] +
32\eta^2\tau^3 n\,\mathbb{E}\|\nabla f(P_{\tilde{\eta} g}(\bar{x}^{r+1}))\|^2 +
8\eta^2\tau^2 n \frac{\sigma^2}{b} +
n\tau \frac{\tilde{\eta}^2}{\eta_g^2} B_g^2.$$ -/
theorem expect_local_drift_sum_sq_le [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L B_g : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : BoundedSubgradRegularizer B_g g)
    {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (hη_bound : (η : ℝ) ≤ (4 * Real.sqrt 2 * L * (τ : ℝ))⁻¹)
    (r : ℕ) :
    ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
        ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) +
      (n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2 := by
  rcases hg with ⟨hBg_nn, hψ, hconv, hlsc, hsub_bound⟩
  have hg' : BoundedSubgradRegularizer B_g g := ⟨hBg_nn, hψ, hconv, hlsc, hsub_bound⟩
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hηg
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hL_pos : 0 < L := hf.2.1
  refine expect_local_drift_sum_sq_le_core hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
    (sq_nonneg B_g) ?_ r
  intro r t i ω ht
  have hlip := (hf.2.2 i).2.lipschitz
    (zSeq g η η_g τ (x₀ ω) (G ω) r t i) (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)
  have hstep_cond : 8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (4 : ℝ)⁻¹ := by
    have hmul : (η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ)) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right hη_bound
        (by positivity : 0 ≤ 4 * Real.sqrt 2 * L * (τ : ℝ))
      rwa [inv_mul_cancel₀ (by positivity)] at h
    have hsq : ((η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ))) ^ 2 ≤ 1 ^ 2 :=
      pow_le_pow_left₀ (by positivity) hmul 2
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hexp : ((η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ))) ^ 2 =
        32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 := by
      calc ((η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ))) ^ 2
          = 16 * Real.sqrt 2 ^ 2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 := by ring
        _ = 32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 := by rw [h2]; ring
    linarith
  have hz_split : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ≤
      2 * ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
      2 * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2) := by
    have hdecomp : zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r =
        (zSeq g η η_g τ (x₀ ω) (G ω) r t i - zHatSeq g η η_g τ (x₀ ω) (G ω) r t i) +
        (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r) := by abel
    have h2 := norm_add_sq_le_two_mul
      (zSeq g η η_g τ (x₀ ω) (G ω) r t i - zHatSeq g η η_g τ (x₀ ω) (G ω) r t i)
      (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r)
    rw [← hdecomp] at h2
    have hprox_disp : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i‖ ≤ (t : ℝ) * (η : ℝ) * B_g := by
      cases t with
      | zero => simp [zSeq_zero, zHatSeq_zero]
      | succ t' =>
          have hb := norm_proximalOp_sub_le hg' (localStepNNReal_pos hη t')
            (zHatSeq g η η_g τ (x₀ ω) (G ω) r (t' + 1) i)
          rw [coe_localStepNNReal] at hb
          simpa [zSeq_succ, Nat.cast_succ, mul_assoc] using hb
    have hprox_sq : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i‖ ^ 2 ≤ (t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2 := by
      have : ((t : ℝ) * (η : ℝ) * B_g) ^ 2 = (t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2 := by ring
      nlinarith [norm_nonneg (zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i)]
    linarith
  have hgrad_sq : ‖grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
      grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ≤
      L ^ 2 * ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 := by
    nlinarith [norm_nonneg (grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
      grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)),
      norm_nonneg (zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r)]
  have ht_le : (t : ℝ) ≤ (τ : ℝ) := by exact_mod_cast ht.le
  have hteta_ratio : (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 = (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 := by
    rw [tEta_def]; field_simp [hηg_pos.ne']
  have hcoeff1 : 8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 ≤ (4 * (τ : ℝ))⁻¹ := by
    have hmul := mul_le_mul_of_nonneg_right hstep_cond (inv_nonneg.2 hτ_pos.le)
    have hl : 8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (τ : ℝ)⁻¹ =
        8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 := by field_simp [hτ_pos.ne']
    have hr : (4 : ℝ)⁻¹ * (τ : ℝ)⁻¹ = (4 * (τ : ℝ))⁻¹ := by field_simp [hτ_pos.ne']
    rwa [hl, hr] at hmul
  have hcoeff2 : 8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2) ≤
      (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2 := by
    rw [hteta_ratio]
    have ht_sq : (t : ℝ) ^ 2 ≤ (τ : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg t) ht_le 2
    calc 8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2)
        ≤ (4 * (τ : ℝ))⁻¹ * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2) :=
          mul_le_mul_of_nonneg_right hcoeff1 (by positivity)
      _ ≤ (4 * (τ : ℝ))⁻¹ * ((τ : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht_sq (by positivity))
              (by positivity)) (by positivity)
      _ = (4 * (τ : ℝ))⁻¹ * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * B_g ^ 2 := by ring
  calc 4 * (η : ℝ) ^ 2 * (τ : ℝ) *
        ‖grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
          grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2
      ≤ 4 * (η : ℝ) ^ 2 * (τ : ℝ) *
          (L ^ 2 * ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hgrad_sq (by positivity)
    _ ≤ 4 * (η : ℝ) ^ 2 * (τ : ℝ) *
          (L ^ 2 * (2 * ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
            2 * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz_split (sq_nonneg L)) (by positivity)
    _ = (8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2) *
          ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
        8 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 * ((t : ℝ) ^ 2 * (η : ℝ) ^ 2 * B_g ^ 2) := by ring
    _ ≤ (4 * (τ : ℝ))⁻¹ *
          ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
        (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_right hcoeff1 (sq_nonneg _)) hcoeff2

/-- **Indicator-regularizer drift bound (`\label{eq:phi--29-IC}`, lines 915–921)**:
when $g = I_{\mathcal{C}}$ for a nonempty closed convex set $\mathcal{C} \subseteq H$ and
$0 < \eta \le \frac{1}{4 L \tau}$, the $B_g^2$ bias term in Lemma 3.6 vanishes completely. -/
theorem expect_local_drift_sum_sq_le_of_indicator [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {C : Set H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : IndicatorConvexRegularizer C g)
    {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (hη_bound : (η : ℝ) ≤ (4 * L * (τ : ℝ))⁻¹)
    (r : ℕ) :
    ∑ t ∈ Finset.range τ, ∑ i : Fin n,
      ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
        ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ)) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hL_pos : 0 < L := hf.2.1
  have hcore := expect_local_drift_sum_sq_le_core hf hg.isProperPotential hg.convex_epigraph
    hg.lowerSemicontinuous hη hηg τ hsg hmem_x₀ le_rfl
    (fun r t i ω _ ↦ by
      have hlip := (hf.2.2 i).2.lipschitz
        (zSeq g η η_g τ (x₀ ω) (G ω) r t i) (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)
      have hz_nonexp : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ≤
          ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ := by
        cases t with
        | zero => simp [zSeq_zero, zHatSeq_zero]
        | succ t' =>
            simpa [zSeq_succ, preProxGlobal_def] using
              norm_proximalOp_sub_proximalOp_le_of_indicator hg
                (localStepNNReal_pos hη t') (tEtaNNReal_pos hη hηg τ)
                (zHatSeq g η η_g τ (x₀ ω) (G ω) r (t' + 1) i)
                (xBarSeq g η η_g τ (x₀ ω) (G ω) r)
      have hstep_cond : 4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ (4 : ℝ)⁻¹ := by
        have hmul : (η : ℝ) * (4 * L * (τ : ℝ)) ≤ 1 := by
          have h := mul_le_mul_of_nonneg_right hη_bound (by positivity : 0 ≤ 4 * L * (τ : ℝ))
          rwa [inv_mul_cancel₀ (by positivity)] at h
        have hsq : ((η : ℝ) * (4 * L * (τ : ℝ))) ^ 2 ≤ 1 ^ 2 :=
          pow_le_pow_left₀ (by positivity) hmul 2
        have hexp : ((η : ℝ) * (4 * L * (τ : ℝ))) ^ 2 =
            16 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 := by ring
        linarith
      have hcoeff : 4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 ≤ (4 * (τ : ℝ))⁻¹ := by
        have hmul := mul_le_mul_of_nonneg_right hstep_cond (inv_nonneg.2 hτ_pos.le)
        have hl : 4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (τ : ℝ)⁻¹ =
            4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 := by field_simp [hτ_pos.ne']
        have hr : (4 : ℝ)⁻¹ * (τ : ℝ)⁻¹ = (4 * (τ : ℝ))⁻¹ := by field_simp [hτ_pos.ne']
        rwa [hl, hr] at hmul
      have hgrad_sq : ‖grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
          grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ≤
          L ^ 2 * ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 := by
        have hcomp := hlip.trans (mul_le_mul_of_nonneg_left hz_nonexp hL_pos.le)
        nlinarith [norm_nonneg (grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
          grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)),
          norm_nonneg (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r)]
      have hpos_pref : 0 ≤ 4 * (η : ℝ) ^ 2 * (τ : ℝ) := by
        have := hη_pos.le
        positivity
      calc 4 * (η : ℝ) ^ 2 * (τ : ℝ) *
            ‖grad i (zSeq g η η_g τ (x₀ ω) (G ω) r t i) -
              grad i (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2
          ≤ (4 * (η : ℝ) ^ 2 * (τ : ℝ)) *
              (L ^ 2 * ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
                preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hgrad_sq hpos_pref
        _ = (4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2) *
              ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
                preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 := by ring
        _ ≤ (4 * (τ : ℝ))⁻¹ *
              ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
                preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
            (4 * (τ : ℝ))⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * 0 := by
            simp only [mul_zero, add_zero]
            exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)) r
  simpa only [mul_zero, add_zero] using hcore

end LocalDriftBounds

end Papers.arxiv_2309_01795

end

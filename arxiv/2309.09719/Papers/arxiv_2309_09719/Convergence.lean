module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Sun, Li Shen, Shixiang Chen, Jingwei
   Sun, Jing Li, Guangzhong Sun, Dacheng Tao, "FedLALR: Client-Specific Adaptive Learning Rates
   Achieve Linear Speedup for Non-IID Data", arXiv:2309.09719 (v1),
   https://arxiv.org/abs/2309.09719. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_09719.OneStepDescent
public import Papers.arxiv_2309_09719.ScheduleComplexity
public import Papers.arxiv_2309_09719.Counterexamples

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# FedLALR Fixed-Interval Convergence, Linear Speedup, and Communication Complexity

Formalizes Theorem 1 (`full_client_convergence_bound`, `full_client_convergence_bound_flatXBar`),
Corollary 1 (`full_client_linear_speedup`, `full_client_linear_speedup_flatXBar`,
`full_client_linear_speedup_uniform`), Corollary 3 (`maximize_second_moment_convergence_bound`,
`maximize_second_moment_linear_speedup`), the Remark 3 end-to-end communication complexity
bridge (`full_client_accuracy_rounds`), and the non-vacuous multi-client (`N = 2`),
multi-dimensional (`d = 2`) smooth non-convex heterogeneous witness instantiation
(`witness_full_client_linear_speedup`) for Sun et al., *"FedLALR: Client-Specific Adaptive
Learning Rates Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), under standard
Lean axioms.

## Main declarations

- **Repaired residual**: `fixedIntervalPhi`, `fixedIntervalPhi_def`.
- **Finite-`T` convergence bounds**: `sync_convergence_bound`, `full_client_convergence_bound`,
  `full_client_convergence_bound_flatXBar`, `maximize_second_moment_convergence_bound`,
  `full_client_rate_bound`.
- **Linear speedup (`O(1 / √(N K₀ T))`)**: `full_client_linear_speedup`,
  `full_client_linear_speedup_flatXBar`, `maximize_second_moment_linear_speedup`,
  `full_client_linear_speedup_uniform`.
- **Communication complexity & non-vacuity**: `full_client_accuracy_rounds`,
  `witness_full_client_linear_speedup`.

## Source correspondence & errata

- `4-Analysis.tex:37-66, 107-113`, `6-Appendix.tex:188-400`, `6-Appendix-2.tex:74-190`:
  Theorem 1, Corollary 1, Remark 3, and Corollary 3.
- Errata incorporated into `fixedIntervalPhi` (see `Counterexamples.lean`):
  1. `ε ≤ G_inf` is required (`counterexample_eps_gt_G_inf_bounds_and_phi`).
  2. The `α ^ 2` terms carry `ε ^ 3` in the denominator rather than the printed `ε ^ 4`
     (`counterexample_theorem1_printed_eps4_exponent`).
  3. Dimension `d` factors outside `1 + 4 * K ^ 2 * (1 - β₁) ^ 2` in the client-drift bound,
     and the `B4`/`B5`/`B7`/`B8` residual terms carry the sharp `1 / (K * T)` normalization
     with sharpened `B4`/`B5` momentum coefficients (`expected_avg_grad_norm_sq_syncAverage_le`).
-/

public section

namespace Papers.arxiv_2309_09719

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace Topology

/-! ### 1. Repaired Fixed-Interval Residual `Φ` -/

/-- Repaired residual `Φ` for fixed-interval FedLALR (`4-Analysis.tex:47-52`,
`6-Appendix.tex:197-202, 381-383`), incorporating the `ε ^ 3` denominator exponent correction
(`counterexample_theorem1_printed_eps4_exponent`), factored dimension `d`, sharp `1 / (K * T)`
normalization, and sharpened `B4`/`B5` coefficients from
`expected_avg_grad_norm_sq_syncAverage_le`. -/
noncomputable def fixedIntervalPhi (N K T d : ℕ) (L G_inf ε σ β₁ α : ℝ) : ℝ :=
  2 * G_inf * ((5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ)) +
    (2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
      L ^ 2 * (K : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
        (1 + 4 * (K : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2 +
    (G_inf ^ 2 * (K : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
      3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3)) *
        (1 / ((K : ℝ) * (T : ℝ))) +
    (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
        (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
      5 * L * (K : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6)) *
        (α * (N : ℝ) / ((K : ℝ) * (T : ℝ))))

/-- Definitional unfolding of `fixedIntervalPhi`. -/
theorem fixedIntervalPhi_def (N K T d : ℕ) (L G_inf ε σ β₁ α : ℝ) :
    fixedIntervalPhi N K T d L G_inf ε σ β₁ α =
      2 * G_inf * ((5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) * (α / (N : ℝ)) +
        (2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
          L ^ 2 * (K : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
            (1 + 4 * (K : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2 +
        (G_inf ^ 2 * (K : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
          3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3)) *
            (1 / ((K : ℝ) * (T : ℝ))) +
        (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
            (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
          5 * L * (K : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6)) *
            (α * (N : ℝ) / ((K : ℝ) * (T : ℝ)))) := by
  rw [fixedIntervalPhi]

/-! ### 2. Finite-Horizon Convergence Bounds (Theorem 1 and Corollary 3) -/

private theorem sum_Icc_flatXBar_const_eq {d N : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d))
    (α β₁ β₂ ε : ℝ) {K₀ : ℕ} (hK₀ : 0 < K₀)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g r)‖ ^ 2 =
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t k)‖ ^ 2 := by
  have hK : ∀ τ : ℕ, 0 < (fun _ : ℕ ↦ K₀) τ := fun _ ↦ hK₀
  rw [show K₀ * T = cumSteps (fun _ ↦ K₀) T by rw [cumSteps_const, Nat.mul_comm],
    sum_Icc_cumSteps_eq hK T]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [flatXBar_cumSteps_add hK t (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

section FiniteHorizon
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unified finite-`T` convergence bound for fixed-interval FedLALR (`mom = .syncAverage`)
across arbitrary second-moment synchronization rule `sync : SecondMomentSync` (`average` for
Theorem 1, `maximize` for Corollary 3). -/
theorem sync_convergence_bound
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ T : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (K₀ : ℝ) * (T : ℝ)) +
        fixedIntervalPhi N K₀ T d L G_inf ε σ β₁ α := by
  have hG_pos : 0 < G_inf := hε.trans_le hεG
  have hbase := expected_avg_grad_norm_sq_syncAverage_le (P := P) (D := D) (f := f) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star) (T := T) (K_max := K₀)
    hN (fun _ ↦ hK₀) hT (fun _ _ ↦ le_rfl) hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα hα_le hε hεG hf_low hsmooth
    hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident
  dsimp only at hbase
  rw [cumSteps_const, Nat.mul_comm T K₀, Nat.cast_mul] at hbase
  simp_rw [sum_Icc_flatXBar_const_eq sync x0 α β₁ β₂ ε hK₀ _ T] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (show 0 ≤ 2 * G_inf by positivity)
  have hlhs : (2 * G_inf) * ((1 / (2 * G_inf)) *
      ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) =
      ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P := by
    field_simp [hG_pos.ne']
  rw [hlhs] at hmul
  refine hmul.trans_eq ?_
  rw [fixedIntervalPhi_def]
  ring

/-- Theorem 1 (`full-client-theorem`, `4-Analysis.tex:37-54`, `6-Appendix.tex:188-387`):
finite-`T` convergence bound for full-client FedLALR with averaged second moments
(`sync = .average`). -/
theorem full_client_convergence_bound
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ T : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (K₀ : ℝ) * (T : ℝ)) +
        fixedIntervalPhi N K₀ T d L G_inf ε σ β₁ α :=
  sync_convergence_bound hN hK₀ hT hα hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth
    hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident

/-- Flattened-trajectory (`flatXBar`) form of `full_client_convergence_bound` over
`Finset.Icc 1 (K₀ * T)`. -/
theorem full_client_convergence_bound_flatXBar
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ T : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage .average x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          r)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (K₀ : ℝ) * (T : ℝ)) +
        fixedIntervalPhi N K₀ T d L G_inf ε σ β₁ α := by
  simp_rw [sum_Icc_flatXBar_const_eq .average x0 α β₁ β₂ ε hK₀ _ T]
  exact full_client_convergence_bound hN hK₀ hT hα hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident

/-- Corollary 3 (`4-Analysis.tex:107-113`, `6-Appendix-2.tex:74-190`): finite-`T` convergence
bound for FedLALR with server-side second-moment maximization (`sync = .maximize`). -/
theorem maximize_second_moment_convergence_bound
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ T : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage .maximize x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage .maximize x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (K₀ : ℝ) * (T : ℝ)) +
        fixedIntervalPhi N K₀ T d L G_inf ε σ β₁ α :=
  sync_convergence_bound hN hK₀ hT hα hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth
    hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident

/-- Explicit polynomial-rate bound (`6-Appendix.tex:389-399`, Eq. (391)) under step size
`α = √(N / (K₀ * T))` satisfying `20 * L * α ≤ 3 * ε`, with `T`-independent coefficients
`C₁, C₂, C₃, C₄`, unified across `sync : SecondMomentSync`. -/
theorem full_client_rate_bound
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ T : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hT : 0 < T)
    (hα_eq : α = Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))))
    (hα_le : 20 * L * α ≤ 3 * ε)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) ≤
      (2 * G_inf * ((globalObj f x0 - f_star) + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))) /
          Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) +
        (2 * G_inf * (2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
          L ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
            (1 + 4 * (K₀ : ℝ) ^ 2 * (1 - β₁) ^ 2))) * ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) +
        (2 * G_inf * (G_inf ^ 2 * (K₀ : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
          3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3))) /
            ((K₀ : ℝ) * (T : ℝ)) +
        (2 * G_inf * (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
            (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
          5 * L * (K₀ : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6))) *
            ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ^ (3 / 2 : ℝ) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hα_pos : 0 < α := by rw [hα_eq]; exact Real.sqrt_pos.mpr (by positivity)
  refine (sync_convergence_bound (sync := sync) hN hK₀ hT hα_pos hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
    hεG hf_low hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident).trans_eq ?_
  set sN := Real.sqrt (N : ℝ)
  set sKT := Real.sqrt ((K₀ : ℝ) * (T : ℝ))
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN_pos
  have hsKT_pos : 0 < sKT := Real.sqrt_pos.mpr (by positivity)
  have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hsKT_sq : sKT ^ 2 = (K₀ : ℝ) * (T : ℝ) := Real.sq_sqrt (by positivity)
  have h1β_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁1).ne'
  have hrpow : ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ^ (3 / 2 : ℝ) =
      ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) * (sN / sKT) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hN_pos.le]
  rw [fixedIntervalPhi_def,
    show Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) = sN * sKT by
      rw [mul_assoc, Real.sqrt_mul hN_pos.le], hrpow,
    show α ^ 2 = (N : ℝ) / ((K₀ : ℝ) * (T : ℝ)) by rw [hα_eq, Real.sq_sqrt (by positivity)],
    show α = sN / sKT by rw [hα_eq, Real.sqrt_div hN_pos.le],
    ← hsN_sq, show (T : ℝ) = sKT ^ 2 / (K₀ : ℝ) by
      field_simp [hK₀_pos.ne']; linarith [hsKT_sq]]
  field_simp [hsN_pos.ne', hsKT_pos.ne', hK₀_pos.ne', h1β_ne, hε.ne']
  ring

end FiniteHorizon

/-! ### 3. Linear Speedup (Corollary 1 and Corollary 3) -/

section LinearSpeedup
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

private theorem full_client_rate_eventually_le
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L)))
    {δ : ℝ} (hδ : 0 < δ) :
    let C₁ : ℝ := 2 * G_inf * ((globalObj f x0 - f_star) + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))
    ∀ᶠ T : ℕ in Filter.atTop,
      (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
          ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
            (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
            t k)‖ ^ 2 ∂P) ≤
        (C₁ + δ) / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  set B : ℝ := 3 * ε / (20 * L)
  have hB_pos : 0 < B := by positivity
  set T₀ : ℕ := max 1 ⌈(N : ℝ) / ((K₀ : ℝ) * B ^ 2)⌉₊
  set C₁ : ℝ := 2 * G_inf * ((globalObj f x0 - f_star) + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))
  set C₂ : ℝ := 2 * G_inf * (2 * L ^ 2 * β₁ ^ 2 * G_inf ^ 2 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
    L ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 *
      (1 + 4 * (K₀ : ℝ) ^ 2 * (1 - β₁) ^ 2))
  set C₃ : ℝ := 2 * G_inf * (G_inf ^ 2 * (K₀ : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
    3 * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / (2 * (1 - β₁) * ε ^ 3))
  set C₄ : ℝ := 2 * G_inf * (5 * L * G_inf ^ 2 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
      (8 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
    5 * L * (K₀ : ℝ) * G_inf ^ 2 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / (2 * ε ^ 6))
  refine const_bound_eventually_le_inv_sqrt hN hK₀ (C₁ := C₁) (C₂ := C₂) (C₃ := C₃) (C₄ := C₄)
    (eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩) hδ
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hT)
  have hT_ceil : (N : ℝ) / ((K₀ : ℝ) * B ^ 2) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hT))
  have hquot_le : (N : ℝ) / ((K₀ : ℝ) * (T : ℝ)) ≤ B ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (by positivity : 0 < (K₀ : ℝ) * B ^ 2)).mp hT_ceil
    linarith [show (T : ℝ) * ((K₀ : ℝ) * B ^ 2) = B ^ 2 * ((K₀ : ℝ) * (T : ℝ)) by ring]
  have hsqrt_le : Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ≤ B := by
    have hs := Real.sqrt_le_sqrt hquot_le
    rwa [Real.sqrt_sq hB_pos.le] at hs
  have hα_eq : α T = Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) := by
    rw [hα T]
    exact min_eq_left hsqrt_le
  have hα_step : 20 * L * α T ≤ 3 * ε := by
    have h1 : α T ≤ 3 * ε / (20 * L) := hα_eq.le.trans hsqrt_le
    linarith [(le_div_iff₀ (by positivity : 0 < 20 * L)).mp h1]
  exact full_client_rate_bound (sync := sync) (x0 := x0) (α := α T) (β₁ := β₁) (β₂ := β₂)
    (ε := ε) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star) (K₀ := K₀) (T := T)
    (P := P) (D := D) (f := f) (gradSample := gradSample) (ξ := ξ)
    hN hK₀ hT_pos hα_eq hα_step hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth hg_meas hunbiased
    hvar hbound hξ_meas hξ_indep hξ_ident

end LinearSpeedup

/-- Uniform-in-`(N, K₀, T)` linear speedup and Remark 3 communication complexity for fixed-interval
FedLALR (`4-Analysis.tex:55-66, 107-113`): the constant `C > 0` depends only on the problem
parameters `(d, L, G_inf, σ, ε, Δ₀)` and is explicitly independent of `N`, `K₀`, and `T`. -/
theorem full_client_linear_speedup_uniform
    {d : ℕ} {L G_inf σ β₁ β₂ ε Δ₀ : ℝ}
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > (0 : ℝ),
      ∀ {N K₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
        {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
        {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
        {α : ℕ → ℝ} {f_star : ℝ}
        {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : Ω → ℕ → ℕ → Fin N → Ξ},
        0 < N → 0 < K₀ →
        (∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x) →
        globalObj f x0 - f_star ≤ Δ₀ →
        (∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i))) →
        (∀ i : Fin N, Measurable (Function.uncurry (gradSample i))) →
        (∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
          (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x) →
        (∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
          (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2) →
        (∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
          ‖(gradSample i x s).ofLp‖ ≤ G_inf) →
        (∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) →
        ProbabilityTheory.iIndepFun
          (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P →
        (∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) →
        (∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) →
        ∃ T₀ : ℕ,
          (∀ T : ℕ, T₀ ≤ T →
            (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
                ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
                  (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
                    gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
              C / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) ∧
          (∀ ε_acc > (0 : ℝ), ∀ T : ℕ, max (max T₀ 1) (fixedIntervalRounds C N K₀ ε_acc) ≤ T →
            (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
                ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
                  (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
                    gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤ ε_acc) ∧
          (∀ ε_acc > (0 : ℝ), ε_acc ≤ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ)) →
            (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ) ≤
              (C ^ 2 + 1) / ((K₀ : ℝ) * ε_acc ^ 2)) := by
  have hG_pos : 0 < G_inf := hε.trans_le hεG
  let C : ℝ := 2 * G_inf * (Δ₀ + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) + 1
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {N K₀ Ω Ξ _ _ P _ D _ f sync x0 α f_star gradSample ξ}
      hN hK₀ hf_low hΔ hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα ↦ ?_⟩
  have hev := full_client_rate_eventually_le (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (ε := ε) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star) (K₀ := K₀)
    (P := P) (D := D) (f := f) (gradSample := gradSample) (ξ := ξ)
    hN hK₀ hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth hg_meas hunbiased hvar hbound hξ_meas
    hξ_indep hξ_ident hα zero_lt_one
  rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
  have hC1_le :
      2 * G_inf * ((globalObj f x0 - f_star) + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) + 1 ≤ C := by
    dsimp only [C]
    gcongr
  have hrate : ∀ T : ℕ, T₀ ≤ T →
      (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
          ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
            (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
              gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
        C / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) := fun T hT ↦
    (hT₀ T hT).trans (div_le_div_of_nonneg_right hC1_le (Real.sqrt_nonneg _))
  refine ⟨T₀, hrate, fun ε_acc hε_acc T hT ↦ ?_, fun ε_acc hε_acc hε_sm ↦
    fixed_interval_comm_complexity_le_of_le hN hK₀ hε_acc hε_sm⟩
  have hT_ge_T₀ : T₀ ≤ T := (le_max_left T₀ 1).trans ((le_max_left _ _).trans hT)
  have hT_acc : max 1 (fixedIntervalRounds C N K₀ ε_acc) ≤ T :=
    max_le ((le_max_right T₀ 1).trans ((le_max_left _ _).trans hT)) ((le_max_right _ _).trans hT)
  exact (hrate T hT_ge_T₀).trans (fixed_interval_accuracy_of_ge hC_pos.le hN hK₀ hε_acc hT_acc)

section LinearSpeedupBridge
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Corollary 1 & Corollary 3 (`4-Analysis.tex:55-61, 107-113`): unified `O(1 / √(N K₀ T))`
linear speedup of fixed-interval FedLALR (`mom = .syncAverage`) across arbitrary
`sync : SecondMomentSync` under `α T = min (√(N / (K₀ T))) (3 ε / (20 L))`. -/
theorem full_client_linear_speedup
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  obtain ⟨C, _, hU⟩ := full_client_linear_speedup_uniform (d := d) hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG
    (sub_nonneg.mpr (hf_low x0))
  obtain ⟨T₀, hrate, _, _⟩ := hU hN hK₀ hf_low le_rfl hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident hα
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩⟩
  have hlhs_nn : 0 ≤ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T,
      ∑ k ∈ Finset.Icc 1 K₀, ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε
        (fun _ ↦ K₀) (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          gradSample (ξ ω)) t k)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg hlhs_nn, Real.norm_of_nonneg (by positivity)]
  exact (hrate T hT).trans_eq (mul_one_div _ _).symm

/-- Flattened-trajectory (`flatXBar`) form of `full_client_linear_speedup` over
`Finset.Icc 1 (K₀ * T)`. -/
theorem full_client_linear_speedup_flatXBar
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          r)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  simp_rw [sum_Icc_flatXBar_const_eq sync x0 _ β₁ β₂ ε hK₀ _]
  exact full_client_linear_speedup hN hK₀ hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth
    hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα

/-- Corollary 3 (`4-Analysis.tex:107-113`): `O(1 / √(N K₀ T))` linear speedup for FedLALR with
server-side second-moment maximization (`sync = .maximize`). -/
theorem maximize_second_moment_linear_speedup
    {x0 : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .syncAverage .maximize x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .syncAverage .maximize x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) :=
  full_client_linear_speedup hN hK₀ hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low hsmooth
    hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα

/-! ### 4. Remark 3 Communication Complexity Bridge and Non-Vacuous Witness -/

/-- Remark 3 (`4-Analysis.tex:63-66`): end-to-end iteration and communication complexity bridge.
From `full_client_linear_speedup_uniform`, there exist `C > 0` (explicitly independent of
`N, K₀, T`) and a threshold `T₀ : ℕ` such that for every target accuracy `ε_acc > 0` and every
`T ≥ max (max T₀ 1) (fixedIntervalRounds C N K₀ ε_acc)`, the expected average squared gradient norm
is at most `ε_acc`, while the total client-server communication cost satisfies
`N * fixedIntervalRounds C N K₀ ε_acc = O(1 / (K₀ * ε_acc ^ 2))` as `ε_acc → 0⁺`. -/
theorem full_client_accuracy_rounds
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ}
    (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (s : Ξ),
      ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i))
    (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    ∃ C > (0 : ℝ), ∃ T₀ : ℕ,
      (∀ ε_acc > (0 : ℝ), ∀ T : ℕ, max (max T₀ 1) (fixedIntervalRounds C N K₀ ε_acc) ≤ T →
        (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
            ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
              (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
              t k)‖ ^ 2 ∂P) ≤ ε_acc) ∧
      (fun ε_acc : ℝ ↦ (N : ℝ) * (fixedIntervalRounds C N K₀ ε_acc : ℝ))
        =O[nhdsWithin 0 (Set.Ioi 0)] (fun ε_acc : ℝ ↦ 1 / ((K₀ : ℝ) * ε_acc ^ 2)) := by
  obtain ⟨C, hC_pos, hU⟩ := full_client_linear_speedup_uniform (d := d) hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
    hεG (sub_nonneg.mpr (hf_low x0))
  obtain ⟨T₀, _, hacc, _⟩ := hU hN hK₀ hf_low le_rfl hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident hα
  exact ⟨C, hC_pos, T₀, hacc, fixed_interval_comm_complexity_isBigO C N K₀⟩

end LinearSpeedupBridge

/-- Non-vacuous concrete instantiation of `full_client_linear_speedup` on the multi-client
(`N = 2`), multi-dimensional (`d = 2`), smooth non-convex heterogeneous federated problem
`witnessObj` with positive-variance unbiased stochastic gradients `witnessGradSample` on
`witnessMeasure` and local period `K₀ > 0`, unified across `sync : SecondMomentSync`. -/
theorem witness_full_client_linear_speedup
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin 2)) {K₀ : ℕ} (hK₀ : 0 < K₀) :
    let α : ℕ → ℝ := fun T ↦
      min (Real.sqrt ((2 : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * (1 / 4 : ℝ) / (20 * (1 / 4 : ℝ)))
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj witnessObj)
          (barLocalX .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) (fun _ ↦ K₀)
            (realizedGrad .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) (fun _ ↦ K₀)
              witnessGradSample (witnessStream ω)) t k)‖ ^ 2 ∂witnessMeasure)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  intro α
  simpa only [Nat.cast_ofNat] using
    full_client_linear_speedup (N := 2) (d := 2) (P := witnessMeasure) (D := witnessDist)
      (f := witnessObj) (sync := sync) (x0 := x0) (α := α) (β₁ := 1 / 2) (β₂ := 1 / 2)
      (ε := 1 / 4) (L := 1 / 4) (G_inf := 1 / 2) (σ := 1 / 4) (f_star := 0) (K₀ := K₀)
      (gradSample := witnessGradSample) (ξ := witnessStream)
      (by decide) hK₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) witnessObj_globalObj_nonneg hasLipschitzGrad_witnessObj
      measurable_witnessGradSample integral_witnessGradSample
      (fun i x ↦ (variance_witnessGradSample_le_and_ne_zero i x).1)
      norm_ofLp_witnessGradSample_le measurable_witnessStream iIndepFun_witnessStream
      map_witnessStream (fun _ ↦ rfl)

end Papers.arxiv_2309_09719

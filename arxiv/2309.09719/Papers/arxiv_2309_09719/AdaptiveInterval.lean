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
# FedLALR Adaptive-Interval Linear Speedup (Theorem 2) and Lambert-$W$ Complexity (Remark 4)

Formalizes the Appendix 3 finite-`T` convergence bounds, the eight-constant rate template,
Theorem 2 (`adaptive_interval_linear_speedup`, `adaptive_interval_linear_speedup_uniform`),
Remark 4's logarithmic schedule convergence rate and Lambert-$W$ communication complexity
(`adaptive_interval_log_schedule_rate`, `adaptive_interval_comm_complexity`,
`adaptive_interval_comm_complexity_uniform`), and concrete non-convex heterogeneous witness
instantiations for Hao Sun, Li Shen, Shixiang Chen, Jingwei Sun, Jing Li, Guangzhong Sun, and
Dacheng Tao, *"FedLALR: Client-Specific Adaptive Learning Rates Achieve Linear Speedup for Non-IID
Data"* (`arXiv:2309.09719v1`), under standard Lean axioms.

## Main declarations

- **Finite-`T` adaptive residual bounds (`6-Appendix-3.tex:127-155`, Eqs. (133)/(141))**:
  `adaptive_interval_convergence_bound`, `adaptive_interval_convergence_bound_of_mono`,
  `adaptive_interval_rate_bound`, `adaptive_interval_rate_bound_of_mono`.
- **Theorem 2 (`4-Analysis.tex:117-125`)**: `adaptive_interval_linear_speedup`,
  `adaptive_interval_linear_speedup_flatXBar`, `adaptive_interval_linear_speedup_uniform`.
- **Remark 4 (`4-Analysis.tex:127-133`, `6-Appendix-3.tex:414-423`)**:
  `adaptive_interval_log_schedule_rate`, `adaptive_interval_comm_complexity`,
  `adaptive_interval_comm_complexity_uniform`.
- **Non-vacuous heterogeneous witnesses**: `witness_adaptive_interval_linear_speedup`,
  `witness_adaptive_interval_log_schedule_rate`.

## Source correspondence & errata

- `4-Analysis.tex:117-133`, `6-Appendix-3.tex:15-159, 414-423`: Theorem 2, Remark 4, and the
  adaptive-interval convergence analysis, unified across `SecondMomentSync.average` and
  `SecondMomentSync.maximize`.
- Corrections faithfully incorporated (see `Counterexamples.lean` E2 and E4):
  1. The `α^2` error terms carry `ε^3` denominators rather than `ε^4`
     (`counterexample_theorem1_printed_eps4_exponent`).
  2. Dimension `d` multiplies the entire intra-round drift factor `1 + 4 * K_max^2 * (1 - β₁)^2`.
  3. Arbitrary positive schedules require the horizon maximum `maxStepsBefore K T` rather than
     `K (T - 1)`, which is recovered under `Monotone K`
     (`counterexample_adaptive_nonmonotone_KT_pred`).
-/

public section

namespace Papers.arxiv_2309_09719

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Gradient Topology

/-! ### 1. Adaptive Residual and Finite-`T` Bounds -/

section AdaptiveFiniteT
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ f_star : ℝ}

private theorem sum_Icc_cumSteps_flatXBar_eq
    (hK : ∀ τ, 0 < K τ) (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (cumSteps K T),
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 α β₁ β₂ ε K g r)‖ ^ 2 =
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K g t k)‖ ^ 2 := by
  rw [sum_Icc_cumSteps_eq hK T]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [flatXBar_cumSteps_add hK t (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

/-- Explicit finite-`T` convergence bound for adaptive-interval FedLALR (`mom = .syncAverage`)
under an arbitrary positive local-step schedule `K : ℕ → ℕ` and any `sync : SecondMomentSync`,
expressed in terms of the horizon maximum `maxStepsBefore K T` with corrected `ε ^ 3`
denominators and factored dimension `d`. -/
theorem adaptive_interval_convergence_bound
    {T : ℕ} (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hT : 0 < T)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε) (hε : 0 < ε) (hεG : ε ≤ G_inf)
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
    let S_K := cumSteps K T
    let K_max := maxStepsBefore K T
    (∫ ω, (1 / (S_K : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (S_K : ℝ)) +
      (5 * G_inf * L * (d : ℝ) * σ ^ 2 / (2 * ε ^ 2)) * (α / (N : ℝ)) +
      (4 * L ^ 2 * β₁ ^ 2 * G_inf ^ 3 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
        2 * L ^ 2 * (K_max : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3 *
          (1 + 4 * (K_max : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2 +
      (2 * G_inf ^ 3 * (K_max : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
        3 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3)) *
          (1 / (S_K : ℝ)) +
      (5 * L * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          (4 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
        5 * L * (K_max : ℝ) * G_inf ^ 3 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / ε ^ 6) *
          (α * (N : ℝ) / (S_K : ℝ)) := by
  intro S_K K_max
  have hG_pos : 0 < G_inf := hε.trans_le hεG
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_pos : (0 : ℝ) < S_K := Nat.cast_pos.mpr (lt_of_lt_of_le hT (le_cumSteps_of_pos hK T))
  have h1β_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁1).ne'
  have hbase := expected_avg_grad_norm_sq_syncAverage_le (P := P) (D := D) (f := f) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star) (T := T) (K_max := K_max)
    hN hK hT (fun _ ht ↦ le_maxStepsBefore ht) hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα hα_le hε hεG hf_low
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident
  dsimp only at hbase
  simp_rw [sum_Icc_cumSteps_flatXBar_eq hK _ T] at hbase
  have hscaled := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 2 * G_inf)
  have hL_eq : 2 * G_inf * ((1 / (2 * G_inf)) * (∫ ω, (1 / (S_K : ℝ)) *
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P)) =
      (∫ ω, (1 / (S_K : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) := by
    field_simp [hG_pos.ne']
  rw [hL_eq] at hscaled
  refine hscaled.trans_eq ?_
  dsimp only [S_K] at hS_pos ⊢
  field_simp [hG_pos.ne', hα.ne', hS_pos.ne', hN_pos.ne', hε.ne', h1β_ne]
  ring

/-- Finite-`T` convergence bound specialized to a monotone positive schedule `K : ℕ → ℕ`,
replacing `maxStepsBefore K T` with `K (T - 1)`. Monotonicity is essential: for non-monotone
`O(log t)` schedules `K (T - 1)` can underestimate `max_{t < T} K t`, causing the client-drift
and second-moment dispersion bounds to fail (`counterexample_adaptive_nonmonotone_KT_pred`). -/
theorem adaptive_interval_convergence_bound_of_mono
    {T : ℕ} (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hmono : Monotone K) (hT : 0 < T)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hα : 0 < α) (hα_le : 20 * L * α ≤ 3 * ε) (hε : 0 < ε) (hεG : ε ≤ G_inf)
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
    let S_K := cumSteps K T
    let K_last := K (T - 1)
    (∫ ω, (1 / (S_K : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
      2 * G_inf * (globalObj f x0 - f_star) / (α * (S_K : ℝ)) +
      (5 * G_inf * L * (d : ℝ) * σ ^ 2 / (2 * ε ^ 2)) * (α / (N : ℝ)) +
      (4 * L ^ 2 * β₁ ^ 2 * G_inf ^ 3 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3) +
        2 * L ^ 2 * (K_last : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3 *
          (1 + 4 * (K_last : ℝ) ^ 2 * (1 - β₁) ^ 2)) * α ^ 2 +
      (2 * G_inf ^ 3 * (K_last : ℝ) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3 +
        3 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3)) *
          (1 / (S_K : ℝ)) +
      (5 * L * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          (4 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2) +
        5 * L * (K_last : ℝ) * G_inf ^ 3 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / ε ^ 6) *
          (α * (N : ℝ) / (S_K : ℝ)) := by
  have h := adaptive_interval_convergence_bound (P := P) (D := D) (f := f) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star)
    hN hK hT hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα hα_le hε hεG hf_low hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident
  dsimp only at h ⊢
  rwa [maxStepsBefore_eq_last_of_mono hmono hT] at h

/-- Eight-constant adaptive-interval finite-`T` rate bound under the step-size choice
`α = √(N / cumSteps K T)` with `20 * L * α ≤ 3 * ε`, matching the template of
`adaptive_bound_isBigO_inv_sqrt`. -/
theorem adaptive_interval_rate_bound
    {T : ℕ} (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hT : 0 < T)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hα_eq : α = Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (hα_le : 20 * L * α ≤ 3 * ε)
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
    let S_K := cumSteps K T
    let K_max := maxStepsBefore K T
    let C₁ : ℝ := 2 * G_inf * (globalObj f x0 - f_star + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))
    let C₂₁ : ℝ := 4 * L ^ 2 * β₁ ^ 2 * G_inf ^ 3 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3)
    let C₂₂ : ℝ := 2 * L ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
    let C₂₃ : ℝ := 8 * L ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
    let C₃₁ : ℝ := 2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3
    let C₃₂ : ℝ := 3 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3)
    let C₄₁ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
      (4 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2)
    let C₄₂ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / ε ^ 6
    (∫ ω, (1 / (S_K : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
      C₁ / Real.sqrt ((N : ℝ) * (S_K : ℝ)) +
      ((N : ℝ) / (S_K : ℝ)) * (C₂₁ + C₂₂ * (K_max : ℝ) ^ 2 + C₂₃ * (K_max : ℝ) ^ 4) +
      (1 / (S_K : ℝ)) * (C₃₁ * (K_max : ℝ) + C₃₂) +
      ((N : ℝ) / (S_K : ℝ)) ^ (3 / 2 : ℝ) * (C₄₁ + C₄₂ * (K_max : ℝ)) := by
  intro S_K K_max C₁ C₂₁ C₂₂ C₂₃ C₃₁ C₃₂ C₄₁ C₄₂
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hS_pos : (0 : ℝ) < S_K := Nat.cast_pos.mpr (lt_of_lt_of_le hT (le_cumSteps_of_pos hK T))
  have hα_pos : 0 < α := by rw [hα_eq]; exact Real.sqrt_pos.mpr (by positivity)
  have hbase := adaptive_interval_convergence_bound (P := P) (D := D) (f := f) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star)
    hN hK hT hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα_pos hα_le hε hεG hf_low hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident
  dsimp only at hbase
  refine hbase.trans_eq ?_
  set sN : ℝ := Real.sqrt (N : ℝ)
  set sS : ℝ := Real.sqrt (S_K : ℝ)
  have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN_pos
  have hsS_pos : 0 < sS := Real.sqrt_pos.mpr hS_pos
  have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hsS_sq : sS ^ 2 = (S_K : ℝ) := Real.sq_sqrt hS_pos.le
  have hα_s : α = sN / sS := by rw [hα_eq, Real.sqrt_div hN_pos.le]
  have hα_sq : α ^ 2 = (N : ℝ) / (S_K : ℝ) := by rw [hα_eq, Real.sq_sqrt (by positivity)]
  have hrpow : ((N : ℝ) / (S_K : ℝ)) ^ (3 / 2 : ℝ) = ((N : ℝ) / (S_K : ℝ)) * (sN / sS) := by
    rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hN_pos.le]
  have hsqrt_prod : Real.sqrt ((N : ℝ) * (S_K : ℝ)) = sN * sS := Real.sqrt_mul hN_pos.le _
  have h1β_ne : 1 - β₁ ≠ 0 := (sub_pos.mpr hβ₁1).ne'
  dsimp only [C₁, C₂₁, C₂₂, C₂₃, C₃₁, C₃₂, C₄₁, C₄₂]
  rw [hsqrt_prod, hrpow, hα_sq, hα_s, ← hsN_sq, ← hsS_sq]
  field_simp [hsN_pos.ne', hsS_pos.ne', hε.ne', h1β_ne]
  ring

/-- Eight-constant adaptive-interval finite-`T` rate bound specialized to monotone positive
schedules `K`, replacing `maxStepsBefore K T` with `K (T - 1)` (cf.
`counterexample_adaptive_nonmonotone_KT_pred`). -/
theorem adaptive_interval_rate_bound_of_mono
    {T : ℕ} (hN : 0 < N) (hK : ∀ τ, 0 < K τ) (hmono : Monotone K) (hT : 0 < T)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hα_eq : α = Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (hα_le : 20 * L * α ≤ 3 * ε)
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
    let S_K := cumSteps K T
    let K_last := K (T - 1)
    let C₁ : ℝ := 2 * G_inf * (globalObj f x0 - f_star + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))
    let C₂₁ : ℝ := 4 * L ^ 2 * β₁ ^ 2 * G_inf ^ 3 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3)
    let C₂₂ : ℝ := 2 * L ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
    let C₂₃ : ℝ := 8 * L ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
    let C₃₁ : ℝ := 2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3
    let C₃₂ : ℝ := 3 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3)
    let C₄₁ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
      (4 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2)
    let C₄₂ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / ε ^ 6
    (∫ ω, (1 / (S_K : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 α β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 α β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
      C₁ / Real.sqrt ((N : ℝ) * (S_K : ℝ)) +
      ((N : ℝ) / (S_K : ℝ)) * (C₂₁ + C₂₂ * (K_last : ℝ) ^ 2 + C₂₃ * (K_last : ℝ) ^ 4) +
      (1 / (S_K : ℝ)) * (C₃₁ * (K_last : ℝ) + C₃₂) +
      ((N : ℝ) / (S_K : ℝ)) ^ (3 / 2 : ℝ) * (C₄₁ + C₄₂ * (K_last : ℝ)) := by
  have h := adaptive_interval_rate_bound (P := P) (D := D) (f := f) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample)
    (ξ := ξ) (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star)
    hN hK hT hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα_eq hα_le hε hεG hf_low hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident
  dsimp only at h ⊢
  rwa [maxStepsBefore_eq_last_of_mono hmono hT] at h

end AdaptiveFiniteT

/-! ### 2. Adaptive-Interval Linear Speedup and Remark 4 Lambert-$W$ Complexity -/

section AdaptiveLinearSpeedup
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α : ℕ → ℝ} {β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ f_star : ℝ}

end AdaptiveLinearSpeedup

/-- Uniform-in-`(N, K, T)` linear speedup for adaptive-interval FedLALR
(`4-Analysis.tex:117-125`): the constant `C > 0` depends only on `(d, L, G_inf, σ, ε, Δ₀)` and is
explicitly independent of `N`, the schedule `K`, and `T`. -/
theorem adaptive_interval_linear_speedup_uniform
    {d : ℕ} {L G_inf σ β₁ β₂ ε Δ₀ : ℝ}
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > (0 : ℝ),
      ∀ {N : ℕ} {K : ℕ → ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
        {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
        {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
        {α : ℕ → ℝ} {f_star : ℝ}
        {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : Ω → ℕ → ℕ → Fin N → Ξ},
        0 < N → (∀ t, 0 < K t) →
        ((fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) →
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
        (∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) →
        ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
          (∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
              ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
                (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K
                  gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
            C / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) := by
  have hG_pos : 0 < G_inf := hε.trans_le hεG
  let C : ℝ := 2 * G_inf * (Δ₀ + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2)) + 1
  refine ⟨C, by positivity, fun {N K Ω Ξ _ _ P _ D _ f sync x0 α f_star gradSample ξ}
      hN hK hK_log hf_low hΔ hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident
      hα ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set B : ℝ := 3 * ε / (20 * L)
  have hB_pos : 0 < B := by positivity
  set C₁ : ℝ := 2 * G_inf * (globalObj f x0 - f_star + 5 * L * (d : ℝ) * σ ^ 2 / (4 * ε ^ 2))
  set C₂₁ : ℝ := 4 * L ^ 2 * β₁ ^ 2 * G_inf ^ 3 * (d : ℝ) / ((1 - β₁) ^ 2 * ε ^ 3)
  set C₂₂ : ℝ := 2 * L ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
  set C₂₃ : ℝ := 8 * L ^ 2 * (1 - β₁) ^ 2 * (d : ℝ) * G_inf ^ 3 / ε ^ 3
  set C₃₁ : ℝ := 2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ε ^ 3
  set C₃₂ : ℝ := 3 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3)
  set C₄₁ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
    (4 * ε ^ 6 * (1 - β₁) ^ 2) * (2 * β₁ ^ 2 + (1 - β₁) ^ 2)
  set C₄₂ : ℝ := 5 * L * G_inf ^ 3 * (d : ℝ) ^ 2 * (G_inf ^ 2 - ε ^ 2) ^ 2 / ε ^ 6
  let R : ℕ → ℝ := fun T ↦ ∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T,
    ∑ k ∈ Finset.Icc 1 (K t), ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
      (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P
  have hev := adaptive_bound_eventually_le_inv_sqrt hN hK hK_log (R := R)
    (C₁ := C₁) (C₂₁ := C₂₁) (C₂₂ := C₂₂) (C₂₃ := C₂₃)
    (C₃₁ := C₃₁) (C₃₂ := C₃₂) (C₄₁ := C₄₁) (C₄₂ := C₄₂)
    (eventually_atTop.mpr ⟨max 1 ⌈(N : ℝ) / B ^ 2⌉₊, fun T hT ↦ ?_⟩) zero_lt_one
  · rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
    have hC1_le : C₁ + 1 ≤ C := by dsimp only [C₁, C]; gcongr
    exact ⟨T₀, fun T hT ↦ (hT₀ T hT).trans (div_le_div_of_nonneg_right hC1_le (Real.sqrt_nonneg _))⟩
  · have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hT)
    have hT_real : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
    have hS_ge_T : (T : ℝ) ≤ (cumSteps K T : ℝ) := Nat.cast_le.mpr (le_cumSteps_of_pos hK T)
    have hT_ceil : (N : ℝ) / B ^ 2 ≤ (T : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hT))
    have hquot_le : (N : ℝ) / (cumSteps K T : ℝ) ≤ B ^ 2 := by
      refine (div_le_div_of_nonneg_left hN_pos.le hT_real hS_ge_T).trans ?_
      rw [div_le_iff₀ hT_real]
      have h1 := (div_le_iff₀ (by positivity : 0 < B ^ 2)).mp hT_ceil
      linarith
    have hsqrt_le : Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ)) ≤ B := by
      have hs := Real.sqrt_le_sqrt hquot_le
      rwa [Real.sqrt_sq hB_pos.le] at hs
    have hα_eq : α T = Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ)) := by
      rw [hα T]; exact min_eq_left hsqrt_le
    have hα_le : 20 * L * α T ≤ 3 * ε := by
      have hle : α T ≤ 3 * ε / (20 * L) := by rw [hα T]; exact min_le_right _ _
      linarith [(le_div_iff₀ (by positivity : 0 < 20 * L)).mp hle]
    exact adaptive_interval_rate_bound (P := P) (D := D) (f := f) (sync := sync) (x0 := x0)
      (α := α T) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := K) (gradSample := gradSample) (ξ := ξ)
      (L := L) (G_inf := G_inf) (σ := σ) (f_star := f_star)
      hN hK hT_pos hβ₁0 hβ₁1 hβ₂0 hβ₂1 hα_eq hα_le hε hεG hf_low hsmooth hg_meas hunbiased hvar
      hbound hξ_meas hξ_indep hξ_ident

/-- Uniform-in-`(N, K, T)` Remark 4 convergence rate and Lambert-$W$ communication complexity
(`4-Analysis.tex:127-133`, `6-Appendix-3.tex:414-423`): the leading rate constant `C > 0` depends
only on `(d, L, G_inf, σ, ε, Δ₀)` and the complexity constant `(2 * C ^ 2 + 1)` is explicitly
independent of `N`, `K`, and `T`. -/
theorem adaptive_interval_comm_complexity_uniform
    {d : ℕ} {L G_inf σ β₁ β₂ ε Δ₀ : ℝ}
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hε : 0 < ε) (hεG : ε ≤ G_inf) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > (0 : ℝ),
      ∀ {N : ℕ} {K : ℕ → ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
        {P : Measure Ω} [IsProbabilityMeasure P]
        {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
        {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
        {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
        {α : ℕ → ℝ} {f_star : ℝ}
        {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
        {ξ : Ω → ℕ → ℕ → Fin N → Ξ},
        0 < N → (∀ t, 0 < K t) →
        ((fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ))) →
        (∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ)) →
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
        (∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) →
        ∃ T₀ : ℕ,
          (∀ T : ℕ, T₀ ≤ T →
            (∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
                ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
                  (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K
                    gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
              C / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) ∧
          (∀ ε_acc > (0 : ℝ), ∀ T : ℕ, max (max T₀ 2) (adaptiveDiscreteRounds C N ε_acc) ≤ T →
            (∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
                ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
                  (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K
                    gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤ ε_acc) ∧
          (∃ δ > (0 : ℝ), ∀ ε_acc > (0 : ℝ), ε_acc ≤ δ →
            (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ) ≤
              (2 * C ^ 2 + 1) / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2)))) := by
  obtain ⟨C₁, hC₁_pos, hU⟩ := adaptive_interval_linear_speedup_uniform (d := d) hL hβ₁0 hβ₁1
    hβ₂0 hβ₂1 hε hεG hΔ₀
  let C : ℝ := Real.sqrt 8 * C₁
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun {N K Ω Ξ _ _ P _ D _ f sync x0 α f_star gradSample ξ}
      hN hK hK_log hK_ge hf_low hΔ hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep
      hξ_ident hα ↦ ?_⟩
  obtain ⟨T₁, hT₁⟩ := hU hN hK hK_log hf_low hΔ hsmooth hg_meas hunbiased hvar hbound hξ_meas
    hξ_indep hξ_ident hα
  let T₀ : ℕ := max T₁ 10
  have hrate : ∀ T : ℕ, T₀ ≤ T →
      (∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
          ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
            (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
        C / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := fun T hT ↦ by
    have hbd := hT₁ T ((le_max_left T₁ 10).trans hT)
    have hlog_bd := inv_sqrt_mul_cumSteps_le_sqrt8_mul_log hN hK_ge ((le_max_right T₁ 10).trans hT)
    have h1 : C₁ / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ)) ≤
        C / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) := by
      rw [div_eq_mul_one_div, show C / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ)) =
        C₁ * (Real.sqrt 8 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) by
          dsimp only [C]; ring]
      exact mul_le_mul_of_nonneg_left hlog_bd hC₁_pos.le
    exact hbd.trans h1
  refine ⟨T₀, hrate, fun ε_acc hε_acc T hT ↦ ?_,
    adaptive_discrete_comm_complexity_eventually_le hC_pos hN⟩
  have hT_T₀ : T₀ ≤ T := (le_max_left T₀ 2).trans ((le_max_left (max T₀ 2) _).trans hT)
  have hT_disc : max 2 (adaptiveDiscreteRounds C N ε_acc) ≤ T :=
    max_le ((le_max_right T₀ 2).trans ((le_max_left (max T₀ 2) _).trans hT))
      ((le_max_right (max T₀ 2) _).trans hT)
  exact (hrate T hT_T₀).trans (adaptive_discrete_accuracy_of_ge hC_pos hN hε_acc hT_disc)

section AdaptiveLinearSpeedupBridge
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
  {α : ℕ → ℝ} {β₁ β₂ ε : ℝ} {K : ℕ → ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ} {L G_inf σ f_star : ℝ}

/-- Adaptive-interval linear speedup (`O(1 / √(N * cumSteps K T))`) for FedLALR
(`mom = .syncAverage`, unified across `sync : SecondMomentSync`) under any positive schedule
`K t = O(log t)` with `α T = min (√(N / cumSteps K T)) (3 ε / (20 L))`. -/
theorem adaptive_interval_linear_speedup
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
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
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  obtain ⟨C, _, hU⟩ := adaptive_interval_linear_speedup_uniform (d := d) hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
    hεG (sub_nonneg.mpr (hf_low x0))
  obtain ⟨T₀, hT₀⟩ := hU hN hK hK_log hf_low le_rfl hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident hα
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩⟩
  have hR_nn : 0 ≤ ∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
      ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
        (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P :=
    integral_nonneg fun _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Real.norm_of_nonneg hR_nn, Real.norm_of_nonneg (by positivity)]
  exact (hT₀ T hT).trans_eq (mul_one_div _ _).symm

/-- Flattened-trajectory (`flatXBar`) form of `adaptive_interval_linear_speedup` over
`Finset.Icc 1 (cumSteps K T)`. -/
theorem adaptive_interval_linear_speedup_flatXBar
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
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
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ r ∈ Finset.Icc 1 (cumSteps K T),
        ‖∇ (globalObj f) (flatXBar .syncAverage sync x0 (α T) β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) r)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (cumSteps K T : ℝ))) := by
  simp_rw [sum_Icc_cumSteps_flatXBar_eq hK _]
  exact adaptive_interval_linear_speedup hN hK hK_log hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα

/-- Under a logarithmic adaptive local-step schedule satisfying `log t ≤ K t` for `t ≥ 1` and
`K t = O(log t)`, FedLALR achieves the end-to-end asymptotic convergence rate
`O(1 / √(N T log T))`. -/
theorem adaptive_interval_log_schedule_rate
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ))
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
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
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
        ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
          (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω)) t k)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (T : ℝ) * Real.log (T : ℝ))) :=
  (adaptive_interval_linear_speedup hN hK hK_log hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα).trans
    (inv_sqrt_mul_cumSteps_isBigO_mul_log hN hK_ge)

/-- End-to-end Lambert-$W$ communication complexity bound: under a logarithmic schedule
`log t ≤ K t` (`t ≥ 1`) and `K t = O(log t)`, there exist `C > 0` (explicitly independent of
`N`, `K`, and `T`) and `T₀ : ℕ` such that for every accuracy `ε_acc > 0` and horizon
`T ≥ max (max T₀ 2) (adaptiveDiscreteRounds C N ε_acc)`, the expected average squared gradient
norm is at most `ε_acc`, while total client-server communication cost satisfies
`N * adaptiveDiscreteRounds C N ε_acc = O(1 / (ε_acc^2 * W₀(1 / (N * ε_acc^2))))`
as `ε_acc → 0⁺`. -/
theorem adaptive_interval_comm_complexity
    (hN : 0 < N) (hK : ∀ t, 0 < K t)
    (hK_log : (fun t : ℕ ↦ (K t : ℝ)) =O[Filter.atTop] (fun t : ℕ ↦ Real.log (t : ℝ)))
    (hK_ge : ∀ t : ℕ, 1 ≤ t → Real.log (t : ℝ) ≤ (K t : ℝ))
    (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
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
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / (cumSteps K T : ℝ))) (3 * ε / (20 * L))) :
    ∃ (C : ℝ) (T₀ : ℕ), 0 < C ∧
      (∀ ε_acc : ℝ, 0 < ε_acc → ∀ T : ℕ,
        max (max T₀ 2) (adaptiveDiscreteRounds C N ε_acc) ≤ T →
          (∫ ω, (1 / (cumSteps K T : ℝ)) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (K t),
            ‖∇ (globalObj f) (barLocalX .syncAverage sync x0 (α T) β₁ β₂ ε K
              (realizedGrad .syncAverage sync x0 (α T) β₁ β₂ ε K gradSample (ξ ω))
              t k)‖ ^ 2 ∂P) ≤ ε_acc) ∧
      ((fun ε_acc : ℝ ↦ (N : ℝ) * (adaptiveDiscreteRounds C N ε_acc : ℝ))
        =O[nhdsWithin 0 (Set.Ioi 0)]
        (fun ε_acc : ℝ ↦ 1 / (ε_acc ^ 2 * Real.lambertW (1 / ((N : ℝ) * ε_acc ^ 2))))) := by
  obtain ⟨C, hC_pos, hU⟩ := adaptive_interval_comm_complexity_uniform (d := d) hL hβ₁0 hβ₁1 hβ₂0
    hβ₂1 hε hεG (sub_nonneg.mpr (hf_low x0))
  obtain ⟨T₀, _, hacc, _⟩ := hU hN hK hK_log hK_ge hf_low le_rfl hsmooth hg_meas hunbiased hvar
    hbound hξ_meas hξ_indep hξ_ident hα
  exact ⟨C, T₀, hC_pos, hacc, adaptive_discrete_comm_complexity_isBigO hC_pos hN⟩

end AdaptiveLinearSpeedupBridge

/-! ### 3. Non-Vacuous Concrete Witness Instantiations -/

/-- Non-vacuous concrete instantiation of `adaptive_interval_linear_speedup` on the multi-client
(`N = 2`), multi-dimensional (`d = 2`), smooth non-convex heterogeneous federated problem
`witnessObj` with positive-variance unbiased stochastic gradients `witnessGradSample` on
`witnessMeasure` and logarithmic adaptive schedule `witnessLogSchedule`. -/
theorem witness_adaptive_interval_linear_speedup
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let α : ℕ → ℝ := fun T ↦
      min (Real.sqrt ((2 : ℝ) / (cumSteps witnessLogSchedule T : ℝ)))
        (3 * (1 / 4 : ℝ) / (20 * (1 / 4 : ℝ)))
    (fun T : ℕ ↦ ∫ ω, (1 / (cumSteps witnessLogSchedule T : ℝ)) *
        ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (witnessLogSchedule t),
          ‖∇ (globalObj witnessObj)
            (barLocalX .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) witnessLogSchedule
              (realizedGrad .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4)
                witnessLogSchedule witnessGradSample (witnessStream ω)) t k)‖ ^ 2
        ∂witnessMeasure)
      =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) * (cumSteps witnessLogSchedule T : ℝ))) := by
  intro α
  simpa only [Nat.cast_ofNat] using
    adaptive_interval_linear_speedup (N := 2) (d := 2) (P := witnessMeasure) (D := witnessDist)
      (f := witnessObj) (sync := sync) (x0 := x0) (α := α) (β₁ := 1 / 2) (β₂ := 1 / 2)
      (ε := 1 / 4) (K := witnessLogSchedule) (L := 1 / 4) (G_inf := 1 / 2) (σ := 1 / 4)
      (f_star := 0) (gradSample := witnessGradSample) (ξ := witnessStream)
      (by decide) witnessLogSchedule_pos witnessLogSchedule_isBigO_log
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) witnessObj_globalObj_nonneg hasLipschitzGrad_witnessObj
      measurable_witnessGradSample integral_witnessGradSample
      (fun i x ↦ (variance_witnessGradSample_le_and_ne_zero i x).1)
      norm_ofLp_witnessGradSample_le measurable_witnessStream iIndepFun_witnessStream
      map_witnessStream (fun _ ↦ rfl)

/-- Non-vacuous concrete instantiation of `adaptive_interval_log_schedule_rate` on
`witnessObj`, `witnessGradSample`, `witnessMeasure`, and `witnessLogSchedule`. -/
theorem witness_adaptive_interval_log_schedule_rate
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin 2)) :
    let α : ℕ → ℝ := fun T ↦
      min (Real.sqrt ((2 : ℝ) / (cumSteps witnessLogSchedule T : ℝ)))
        (3 * (1 / 4 : ℝ) / (20 * (1 / 4 : ℝ)))
    (fun T : ℕ ↦ ∫ ω, (1 / (cumSteps witnessLogSchedule T : ℝ)) *
        ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 (witnessLogSchedule t),
          ‖∇ (globalObj witnessObj)
            (barLocalX .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) witnessLogSchedule
              (realizedGrad .syncAverage sync x0 (α T) (1 / 2) (1 / 2) (1 / 4)
                witnessLogSchedule witnessGradSample (witnessStream ω)) t k)‖ ^ 2
        ∂witnessMeasure)
      =O[Filter.atTop]
      (fun T : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) * (T : ℝ) * Real.log (T : ℝ))) := by
  intro α
  simpa only [Nat.cast_ofNat] using
    adaptive_interval_log_schedule_rate (N := 2) (d := 2) (P := witnessMeasure)
      (D := witnessDist) (f := witnessObj) (sync := sync) (x0 := x0) (α := α)
      (β₁ := 1 / 2) (β₂ := 1 / 2) (ε := 1 / 4) (K := witnessLogSchedule) (L := 1 / 4)
      (G_inf := 1 / 2) (σ := 1 / 4) (f_star := 0) (gradSample := witnessGradSample)
      (ξ := witnessStream) (by decide) witnessLogSchedule_pos
      witnessLogSchedule_isBigO_log (fun _ ht ↦ log_le_witnessLogSchedule ht)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) witnessObj_globalObj_nonneg hasLipschitzGrad_witnessObj
      measurable_witnessGradSample integral_witnessGradSample
      (fun i x ↦ (variance_witnessGradSample_le_and_ne_zero i x).1)
      norm_ofLp_witnessGradSample_le measurable_witnessStream iIndepFun_witnessStream
      map_witnessStream (fun _ ↦ rfl)

end Papers.arxiv_2309_09719

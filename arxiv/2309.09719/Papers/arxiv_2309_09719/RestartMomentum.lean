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

public import Papers.arxiv_2309_09719.StochasticStep
public import Papers.arxiv_2309_09719.ScheduleComplexity
public import Papers.arxiv_2309_09719.Counterexamples

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-!
# FedLALR Restart-Momentum Convergence and Linear Speedup (Corollary 2)

Formalizes the round-boundary convergence analysis and unconditional `O(1 / √(N K₀ T))` linear
speedup of FedLALR with momentum restart (`mom = .restartZero`, unified across both
`sync = .average` and `sync = .maximize`, including uniform-in-`(N, K₀, T)`
`restart_momentum_linear_speedup_uniform`) for Sun et al., *"FedLALR: Client-Specific Adaptive
Learning Rates Achieve Linear Speedup for Non-IID Data"* (`arXiv:2309.09719v1`), under standard
Lean axioms.

## Source correspondence & errata

- `4-Analysis.tex:93-105`, `6-Appendix-2.tex:3-72`: Algorithm 2 (`mom = .restartZero`) and
  Corollary 2 linear speedup unified across `SecondMomentSync.average` and
  `SecondMomentSync.maximize`.
- Errata note: per `counterexample_restart_momentum_lemma1_and_eq55` (`Counterexamples.lean`),
  resetting `m_{t,0,i} = 0` creates a round-boundary jump in `flatZ`; telescoping `globalObj f`
  at round boundaries establishes Corollary 2 without extrapolation boundary artifacts.
-/

public section

namespace Papers.arxiv_2309_09719

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Gradient RealInnerProductSpace

/-! ### 1. Effective Weights and Exact Round-Boundary Rollout Decomposition -/

/-- Effective cumulative weight `1 - β₁ ^ (K₀ - s + 1)` attached to local gradient `g_{t,s,i}`
over a communication round of length `K₀` under momentum restart (`mom = .restartZero`). -/
def restartWeight (β₁ : ℝ) (K₀ s : ℕ) : ℝ := 1 - β₁ ^ (K₀ - s + 1)

/-- Definitional unfolding of `restartWeight`. -/
theorem restartWeight_def (β₁ : ℝ) (K₀ s : ℕ) :
    restartWeight β₁ K₀ s = 1 - β₁ ^ (K₀ - s + 1) := by rw [restartWeight]

/-- Uniform lower bound `1 - β₁ ≤ restartWeight β₁ K₀ s` for `0 ≤ β₁ ≤ 1`. -/
theorem one_sub_le_restartWeight {β₁ : ℝ} {K₀ s : ℕ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) :
    1 - β₁ ≤ restartWeight β₁ K₀ s := by
  rw [restartWeight_def, pow_succ]
  linarith [mul_le_of_le_one_left hβ₁0 (pow_le_one₀ hβ₁0 hβ₁1 : β₁ ^ (K₀ - s) ≤ 1)]

/-- Upper bound `restartWeight β₁ K₀ s ≤ 1` for `0 ≤ β₁`. -/
theorem restartWeight_le_one {β₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (K₀ s : ℕ) : restartWeight β₁ K₀ s ≤ 1 := by
  rw [restartWeight_def]; linarith [pow_nonneg hβ₁0 (K₀ - s + 1)]

/-- Nonnegativity `0 ≤ restartWeight β₁ K₀ s` for `0 ≤ β₁ ≤ 1`. -/
theorem restartWeight_nonneg {β₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1) (K₀ s : ℕ) :
    0 ≤ restartWeight β₁ K₀ s := by
  linarith [one_sub_le_restartWeight (K₀ := K₀) (s := s) hβ₁0 hβ₁1]

section RolloutDecomposition
variable {d N : ℕ}

/-- Exact unrolling of local first-order momentum under `mom = .restartZero`. -/
theorem localM_restartZero_eq_sum (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d))
    (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ) (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d))
    (t κ : ℕ) (i : Fin N) :
    localM .restartZero sync x0 α β₁ β₂ ε K g t κ i =
      ∑ s ∈ Finset.Icc 1 κ, ((1 - β₁) * β₁ ^ (κ - s)) • g t s i := by
  induction κ with | zero => simp | succ κ ih =>
    have hIcc : Finset.Icc 1 (κ + 1) = insert (κ + 1) (Finset.Icc 1 κ) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [localM_succ, ih, hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]),
      Nat.sub_self, pow_zero, mul_one, Finset.smul_sum, add_comm]
    congr 1; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [smul_smul, show κ + 1 - s = (κ - s) + 1 by have := (Finset.mem_Icc.mp hs).2; omega,
      pow_succ']; congr 1; ring

private theorem sum_geom_sub_eq_restartWeight (β₁ : ℝ) {K₀ s : ℕ} (hs : s ≤ K₀) :
    ∑ κ ∈ Finset.Icc s K₀, (1 - β₁) * β₁ ^ (κ - s) = restartWeight β₁ K₀ s := by
  rw [restartWeight_def]; induction K₀, hs using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    have hIcc : Finset.Icc s (m + 1) = insert (m + 1) (Finset.Icc s m) := by
      ext κ; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc]), ih, show m + 1 - s = m - s + 1 by
      omega, show m - s + 1 + 1 = (m - s + 1) + 1 by rfl, pow_succ']; ring

private theorem sum_localM_restartZero_eq (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K : ℕ → ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (K₀ t : ℕ) (i : Fin N) :
    ∑ κ ∈ Finset.Icc 1 K₀, localM .restartZero sync x0 α β₁ β₂ ε K g t κ i =
      ∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s • g t s i := by
  simp_rw [localM_restartZero_eq_sum]
  have hswap : ∑ κ ∈ Finset.Icc 1 K₀, ∑ s ∈ Finset.Icc 1 κ, ((1 - β₁) * β₁ ^ (κ - s)) • g t s i =
      ∑ s ∈ Finset.Icc 1 K₀, ∑ κ ∈ Finset.Icc s K₀, ((1 - β₁) * β₁ ^ (κ - s)) • g t s i := by
    rw [Finset.sum_sigma' (Finset.Icc 1 K₀) (fun κ ↦ Finset.Icc 1 κ),
      Finset.sum_sigma' (Finset.Icc 1 K₀) (fun s ↦ Finset.Icc s K₀)]
    refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩)
      (fun _ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
      (fun _ hp ↦ by simp only [Finset.mem_sigma, Finset.mem_Icc] at hp ⊢; omega)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  rw [hswap]; refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [← Finset.sum_smul, sum_geom_sub_eq_restartWeight β₁ (Finset.mem_Icc.mp hs).2]

/-- Intra-round adaptive step-size variation contribution to the round-boundary model increment
under `mom = .restartZero` and constant local period `K₀`. -/
noncomputable def restartStepVar (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d))
    (α β₁ β₂ ε : ℝ) (K₀ : ℕ) (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    EuclideanSpace ℝ (Fin d) :=
  - α • ((1 / (N : ℝ)) • ∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀,
    hadamard (localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i)
      (localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i -
        localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i))

/-- Definitional unfolding of `restartStepVar`. -/
theorem restartStepVar_def (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d))
    (α β₁ β₂ ε : ℝ) (K₀ : ℕ) (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    restartStepVar sync x0 α β₁ β₂ ε K₀ g t =
      - α • ((1 / (N : ℝ)) • ∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀,
        hadamard (localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i)
          (localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i -
            localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i)) := by
  rw [restartStepVar]

/-- Exact round-boundary decomposition of `x_{t+1} - x_t` under `mom = .restartZero` into the
round-start preconditioned weighted gradient sum and the intra-round step-size variation sum. -/
theorem roundState_succ_x_sub_restartZero (hN : 0 < N) (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K₀ : ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).x -
        (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x =
      - α • (∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s •
          ((1 / (N : ℝ)) • ∑ i : Fin N,
            hadamard (g t s i)
              (vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat))) -
        α • ((1 / (N : ℝ)) • ∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀,
          hadamard (localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i)
            (localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i -
              localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let rs := fun τ ↦ roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g τ
  let lm := localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t
  let lη := localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t
  have hx_end : ∀ i : Fin N, (localRollout .restartZero α β₁ β₂ (rs t) (fun k ↦ g t k i) K₀).x =
      (rs t).x - ∑ κ ∈ Finset.Icc 1 K₀, α • hadamard (lm κ i) (lη κ i) := fun i ↦ by
    simpa only [localX_def, Nat.add_sub_cancel, localTrace_def] using
      localX_eq_roundState_x_sub_sum (mom := .restartZero) (sync := sync) (x0 := x0) (α := α)
        (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) (g := g) t (by omega : 1 ≤ K₀ + 1) i
  have hm_sum : ∀ (i : Fin N) (j : Fin d), ∑ κ ∈ Finset.Icc 1 K₀, lm κ i j =
      ∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s * g t s i j := fun i j ↦ by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j)
      (sum_localM_restartZero_eq sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g K₀ t i)
    simpa only [euclid_sum_apply, PiLp.smul_apply, smul_eq_mul] using h
  have heta0 : ∀ (i : Fin N) (j : Fin d), lη 0 i j = vecInvSqrt (rs t).vHat j := fun i j ↦ by
    dsimp only [lη, rs]; rw [localEta_apply, localVHat_zero, vecInvSqrt_apply]
  ext j; set xt_j := (rs t).x j; set η0 := vecInvSqrt (rs t).vHat j; dsimp only [rs] at hx_end
  rw [PiLp.sub_apply, roundState_succ, serverUpdate_x]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply]
  simp_rw [hx_end, PiLp.sub_apply, euclid_sum_apply, PiLp.smul_apply, smul_eq_mul, hadamard_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change 1 / (N : ℝ) * ((N : ℝ) * xt_j -
      ∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀, α * (lm κ i j * lη κ i j)) - xt_j = _
  rw [show 1 / (N : ℝ) * ((N : ℝ) * xt_j - ∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀,
      α * (lm κ i j * lη κ i j)) - xt_j = -(1 / (N : ℝ)) * ∑ i : Fin N,
      ∑ κ ∈ Finset.Icc 1 K₀, α * (lm κ i j * lη κ i j) by field_simp [hNpos.ne']; ring]
  have hcl : ∀ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀, α * (lm κ i j * lη κ i j) =
      α * ((∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s * (g t s i j * η0)) +
        ∑ κ ∈ Finset.Icc 1 K₀, lm κ i j * (lη κ i j - lη 0 i j)) := fun i ↦ by
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_congr rfl (fun κ _ ↦ by
        change lm κ i j * lη κ i j = lm κ i j * η0 + lm κ i j * (lη κ i j - lη 0 i j)
        rw [heta0 i j]; ring),
      Finset.sum_add_distrib, ← Finset.sum_mul, hm_sum i j, Finset.sum_mul]
    congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp_rw [hcl, ← Finset.mul_sum, Finset.sum_add_distrib]; rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [show ∑ s ∈ Finset.Icc 1 K₀,
      restartWeight β₁ K₀ s * (1 / (N : ℝ) * ∑ i : Fin N, g t s i j * η0) =
      (1 / (N : ℝ)) * ∑ s ∈ Finset.Icc 1 K₀,
        restartWeight β₁ K₀ s * ∑ i : Fin N, g t s i j * η0 by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  change -(1 / (N : ℝ)) * (α * (∑ s ∈ Finset.Icc 1 K₀, _ + _)) = _; ring

/-- Reindexing identity equating the flattened squared-gradient sum over `Finset.Icc 1 (K₀ * T)`
with the round-and-step double sum over `barLocalX` for constant local period `K₀ > 0`. -/
theorem sum_Icc_norm_sq_globalGrad_flatXBar_eq {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {mom : MomentumStrategy} {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α β₁ β₂ ε : ℝ} {K₀ : ℕ} (hK₀ : 0 < K₀)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (T : ℕ) :
    ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g r)‖ ^ 2 =
      ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t k)‖ ^ 2 := by
  have hK : ∀ τ : ℕ, 0 < (fun _ : ℕ ↦ K₀) τ := fun _ ↦ hK₀
  rw [show K₀ * T = cumSteps (fun _ ↦ K₀) T by rw [cumSteps_const, Nat.mul_comm],
    sum_Icc_cumSteps_eq hK T]
  refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  rw [flatXBar_cumSteps_add hK t (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2]

end RolloutDecomposition

/-! ### 2. Round-Start Second-Moment Monotonicity and Step-Size Variation Bounds -/

section SecondMomentAndStepVar
variable {d N : ℕ}

/-- Unified across both `sync = .average` and `sync = .maximize`, the client-averaged round-end
increase in `localVHat` is bounded above by the server round-to-round increment of `vHat`. -/
theorem avg_localVHat_sub_roundState_vHat_le (hN : 0 < N) {mom : MomentumStrategy}
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K₀ : ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin d) :
    (1 / (N : ℝ)) * ∑ i : Fin N, (localVHat mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i j -
        (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) ≤
      (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
        (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sub, show (1 / (N : ℝ)) * ((N : ℝ) *
      (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) =
      (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j by field_simp [hNpos.ne']]
  refine sub_le_sub_right ?_ _; rw [roundState_succ, serverUpdate_vHat]
  cases sync with
  | average => simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, localVHat_def,
      localTrace_def, le_refl]
  | maximize =>
    set rs := roundState mom .maximize x0 α β₁ β₂ ε (fun _ ↦ K₀) g t
    have hle : ∀ i : Fin N, localVHat mom .maximize x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i j ≤
        clientVecMax rs.vHat
          (fun i' ↦ (localRollout mom α β₁ β₂ rs (fun k ↦ g t k i') K₀).vHat) j := fun i ↦ by
      rw [localVHat_def, localTrace_def]
      exact le_clientVecMax_apply rs.vHat
        (fun i' ↦ (localRollout mom α β₁ β₂ rs (fun k ↦ g t k i') K₀).vHat) i j
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hle i) (by positivity)).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne'])

private theorem roundState_vHat_step_nonneg (hN : 0 < N) {mom : MomentumStrategy}
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K₀ : ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin d) :
    0 ≤ (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
      (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j :=
  (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr
    (roundState_vHat_le_localVHat t K₀ i j))).trans
    (avg_localVHat_sub_roundState_vHat_le hN sync x0 α β₁ β₂ ε K₀ g t j)

private theorem sum_range_roundState_vHat_sub_le (hN : 0 < N) {mom : MomentumStrategy}
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε G_inf : ℝ} {K₀ : ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε)
    (hεG : ε ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (T : ℕ) (j : Fin d) :
    ∑ t ∈ Finset.range T, ((roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
        (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) ≤ G_inf ^ 2 - ε ^ 2 := by
  rw [Finset.sum_range_sub
    (fun t ↦ (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) T,
    roundState_zero, initServerState_vHat, constVec_apply]
  linarith [(roundState_vHat_bounds (mom := mom) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (K := fun _ ↦ K₀) hN hβ₂0 hβ₂1 hε hεG hg T j).2]

/-- Cumulative round-averaged `L¹` increase of `localVHat ... t K₀ i` over
`(roundState ... t).vHat` is bounded by `d * (G_inf ^ 2 - ε ^ 2)` across both `sync = .average`
and `sync = .maximize`. -/
theorem sum_range_avg_norm_l1_localVHat_sub_roundState_le (hN : 0 < N) {mom : MomentumStrategy}
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε G_inf : ℝ} {K₀ : ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε)
    (hεG : ε ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (T : ℕ) :
    ∑ t ∈ Finset.range T, (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖WithLp.toLp 1 (localVHat mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i -
          (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat).ofLp‖ ≤
      (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  have hround : ∀ t : ℕ, (1 / (N : ℝ)) * ∑ i : Fin N,
        ‖WithLp.toLp 1 (localVHat mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i -
          (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat).ofLp‖ ≤
      ∑ j : Fin d, ((roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
        (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) := fun t ↦ by
    simp_rw [norm_toLp_one_eq_sum, PiLp.sub_apply]; rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sub_nonneg.mpr
      (roundState_vHat_le_localVHat t K₀ i j))]
    exact avg_localVHat_sub_roundState_vHat_le hN sync x0 α β₁ β₂ ε K₀ g t j
  refine (Finset.sum_le_sum fun t _ ↦ hround t).trans ?_; rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ ↦ sum_range_roundState_vHat_sub_le hN hβ₂0 hβ₂1 hε hεG hg T
    j).trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

private theorem abs_restartStepVar_apply_le (hN : 0 < N) (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε G_inf : ℝ) (K₀ : ℕ)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε)
    (hG : 0 ≤ G_inf) (hg : IsBoundedTrajectoryGrad g G_inf) (t : ℕ) (j : Fin d) :
    |restartStepVar sync x0 α β₁ β₂ ε K₀ g t j| ≤ (|α| * (K₀ : ℝ) * G_inf / (2 * ε ^ 3)) *
        ((roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
          (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; rw [restartStepVar_def]
  simp only [PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply, PiLp.sub_apply,
    abs_neg, abs_mul, abs_of_pos (one_div_pos.mpr hNpos)]
  set s_t := (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j
  have hcl : ∀ i : Fin N, |∑ κ ∈ Finset.Icc 1 K₀,
      localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i j *
        (localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i j -
          localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i j)| ≤
      ((K₀ : ℝ) * G_inf / (2 * ε ^ 3)) *
        (localVHat .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i j - s_t) := fun i ↦ by
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (g := fun _ ↦ G_inf /
      (2 * ε ^ 3) * (localVHat .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i j - s_t))
      fun κ hκ ↦ ?_)).trans ?_
    · rw [abs_mul]
      have hm := abs_localM_le (mom := .restartZero) (sync := sync) (x0 := x0) (α := α) (β₂ := β₂)
        (ε := ε) (K := fun _ ↦ K₀) hN hβ₁0 hβ₁1 hG hg t κ i j
      have hlip : |localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i j -
          localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i j| ≤ (1 / (2 * ε ^ 3)) *
            (localVHat .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t K₀ i j - s_t) := by
        rw [localEta_apply, localEta_apply, localVHat_zero]
        have h1 := abs_inv_sqrt_sub_le hε
          (eps_sq_le_localVHat (mom := .restartZero) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := fun _ ↦ K₀) (g := g) hN t κ i j)
          (eps_sq_le_roundState_vHat (mom := .restartZero) (sync := sync) (x0 := x0) (α := α)
            (β₁ := β₁) (β₂ := β₂) (K := fun _ ↦ K₀) (g := g) hN t j)
        rw [abs_sub_comm s_t, abs_of_nonneg (sub_nonneg.mpr
          (roundState_vHat_le_localVHat t κ i j))] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right
          (localVHat_mono_k t (Finset.mem_Icc.mp hκ).2 i j) s_t) (by positivity))
      exact (mul_le_mul hm hlip (abs_nonneg _) hG).trans_eq (by ring)
    · rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      rcases Nat.eq_zero_or_pos K₀ with rfl | _ <;> [simp; exact le_of_eq (by ring)]
  have havg : (1 / (N : ℝ)) * |∑ i : Fin N, ∑ κ ∈ Finset.Icc 1 K₀,
      localM .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i j *
        (localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t κ i j -
          localEta .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t 0 i j)| ≤
      ((K₀ : ℝ) * G_inf / (2 * ε ^ 3)) *
        ((roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j - s_t) := by
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hcl i).trans_eq (Finset.mul_sum ..).symm))
      (by positivity)).trans ?_
    rw [← mul_assoc, mul_comm (1 / (N : ℝ)), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (avg_localVHat_sub_roundState_vHat_le hN sync x0 α β₁ β₂ ε K₀ g t j) (by positivity)
  exact (mul_le_mul_of_nonneg_left havg (abs_nonneg α)).trans_eq (by ring)

/-- Cumulative `L¹` norm bound on the intra-round step-size variation vector `restartStepVar`
summed over `t ∈ Finset.range T`, unified across `sync = .average` and `sync = .maximize`. -/
theorem sum_range_norm_l1_restartStepVar_le (hN : 0 < N) {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε G_inf : ℝ} {K₀ : ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg : IsBoundedTrajectoryGrad g G_inf) (T : ℕ) :
    ∑ t ∈ Finset.range T, ‖WithLp.toLp 1 (restartStepVar sync x0 α β₁ β₂ ε K₀ g t).ofLp‖ ≤
      |α| * (K₀ : ℝ) * G_inf / (2 * ε ^ 3) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG; simp_rw [norm_toLp_one_eq_sum]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦
    (|α| * (K₀ : ℝ) * G_inf / (2 * ε ^ 3)) * (G_inf ^ 2 - ε ^ 2)) fun j _ ↦ ?_).trans_eq ?_
  · refine ((Finset.sum_le_sum fun t _ ↦ abs_restartStepVar_apply_le hN sync x0 α β₁ β₂ ε G_inf K₀
      g hβ₁0 hβ₁1 hε hG hg t j).trans_eq (Finset.mul_sum ..).symm).trans (mul_le_mul_of_nonneg_left
        (sum_range_roundState_vHat_sub_le hN hβ₂0 hβ₂1 hε hεG hg T j) (by positivity))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Cumulative squared Euclidean `L²` norm bound on `restartStepVar` summed over
`t ∈ Finset.range T`, unified across `sync = .average` and `sync = .maximize`. -/
theorem sum_range_norm_sq_restartStepVar_le (hN : 0 < N) {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε G_inf : ℝ} {K₀ : ℕ}
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hg : IsBoundedTrajectoryGrad g G_inf) (T : ℕ) :
    ∑ t ∈ Finset.range T, ‖restartStepVar sync x0 α β₁ β₂ ε K₀ g t‖ ^ 2 ≤
      α ^ 2 * (K₀ : ℝ) ^ 2 * G_inf ^ 2 / (4 * ε ^ 6) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 := by
  have hG : 0 ≤ G_inf := hε.le.trans hεG
  simp_rw [EuclideanSpace.real_norm_sq_eq]; rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦
    (α ^ 2 * (K₀ : ℝ) ^ 2 * G_inf ^ 2 / (4 * ε ^ 6)) * (G_inf ^ 2 - ε ^ 2) ^ 2)
    fun j _ ↦ ?_).trans_eq ?_
  · have hpt : ∀ t ∈ Finset.range T, (restartStepVar sync x0 α β₁ β₂ ε K₀ g t j) ^ 2 ≤
        (α ^ 2 * (K₀ : ℝ) ^ 2 * G_inf ^ 2 / (4 * ε ^ 6)) *
          ((roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
            (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j) ^ 2 :=
      fun t _ ↦ by
        rw [← sq_abs (restartStepVar sync x0 α β₁ β₂ ε K₀ g t j)]
        exact (pow_le_pow_left₀ (abs_nonneg _) (abs_restartStepVar_apply_le hN sync x0 α β₁ β₂ ε
          G_inf K₀ g hβ₁0 hβ₁1 hε hG hg t j) 2).trans_eq
          (by rw [mul_pow, div_pow, mul_pow, mul_pow, sq_abs]; ring)
    have hnn : ∀ t ∈ Finset.range T,
        0 ≤ (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).vHat j -
          (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j :=
      fun t _ ↦ roundState_vHat_step_nonneg hN sync x0 α β₁ β₂ ε K₀ g t j
    refine ((Finset.sum_le_sum hpt).trans_eq (Finset.mul_sum ..).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_sq_le_sq_sum_of_nonneg hnn).trans
        (pow_le_pow_left₀ (Finset.sum_nonneg hnn)
          (sum_range_roundState_vHat_sub_le hN hβ₂0 hβ₂1 hε hεG hg T j) 2)) (by positivity))
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end SecondMomentAndStepVar

/-! ### 3. Martingale Orthogonality and Round-Boundary Telescoping Convergence Bound -/

section PointwiseRoundAlgebra
variable {d N : ℕ}

private theorem inner_hadamard_vecSqrt_eq' {v : EuclideanSpace ℝ (Fin d)} (hv : ∀ j, 0 ≤ v j)
    (u w : EuclideanSpace ℝ (Fin d)) :
    ⟪u, hadamard w v⟫ = ⟪hadamard u (vecSqrt v), hadamard w (vecSqrt v)⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hadamard_apply, vecSqrt_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc w j * v j * u j = w j * (Real.sqrt (v j) * Real.sqrt (v j)) * u j := by
        rw [Real.mul_self_sqrt (hv j)]
    _ = w j * Real.sqrt (v j) * (u j * Real.sqrt (v j)) := by ring

private theorem norm_sq_hadamard_vecSqrt_ge {v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hv0 : ∀ j, 0 ≤ v j) (hvc : ∀ j, c ≤ v j) (u : EuclideanSpace ℝ (Fin d)) :
    c * ‖u‖ ^ 2 ≤ ‖hadamard u (vecSqrt v)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, hadamard_apply, vecSqrt_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_pow, Real.sq_sqrt (hv0 j), mul_comm]
  exact mul_le_mul_of_nonneg_left (hvc j) (sq_nonneg (u j))

private theorem norm_sq_hadamard_le_mul_vecSqrt {v : EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hv0 : ∀ j, 0 ≤ v j) (hvc : ∀ j, v j ≤ c) (u : EuclideanSpace ℝ (Fin d)) :
    ‖hadamard u v‖ ^ 2 ≤ c * ‖hadamard u (vecSqrt v)‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, hadamard_apply, vecSqrt_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_; rw [mul_pow, mul_pow, Real.sq_sqrt (hv0 j),
    show (u j) ^ 2 * (v j) ^ 2 = v j * ((u j) ^ 2 * v j) by ring]
  exact mul_le_mul_of_nonneg_right (hvc j) (mul_nonneg (sq_nonneg (u j)) (hv0 j))

private theorem abs_inner_le_inf_mul_l1' (u v : EuclideanSpace ℝ (Fin d))
    {U : ℝ} (hu : ∀ j, |u j| ≤ U) : |⟪u, v⟫| ≤ U * ‖WithLp.toLp 1 v.ofLp‖ := by
  rw [PiLp.inner_apply]; refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
    ?_)).trans_eq (by rw [← Finset.mul_sum, norm_toLp_one_eq_sum])
  exact (by simp only [RCLike.inner_apply, conj_trivial, abs_mul]; ring :
    |⟪u.ofLp j, v.ofLp j⟫| = |u.ofLp j| * |v.ofLp j|).trans_le
    (mul_le_mul_of_nonneg_right (hu j) (abs_nonneg _))

/-- Smoothness bridge relating `‖∇ (globalObj f) (barLocalX ... t s)‖ ^ 2` to the round-start
squared gradient norm `‖∇ (globalObj f) ((roundState ... t).x)‖ ^ 2` plus intra-round drift. -/
theorem half_norm_sq_grad_barLocalX_le (hN : 0 < N) {mom : MomentumStrategy}
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf : ℝ} {K₀ : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hg : IsBoundedTrajectoryGrad g G_inf)
    (t : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ K₀) :
    (1 / 2 : ℝ) *
        ‖∇ (globalObj f) (barLocalX mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 ≤
      ‖∇ (globalObj f) (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x‖ ^ 2 +
        L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
  have hglob := hasLipschitzGrad_globalObj hN hsmooth
  set xb := barLocalX mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s
  set xt := (roundState mom sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x
  have htri : ‖∇ (globalObj f) xb‖ ^ 2 ≤
      2 * ‖∇ (globalObj f) xt‖ ^ 2 + 2 * ‖∇ (globalObj f) xb - ∇ (globalObj f) xt‖ ^ 2 := by
    have h := norm_add_sq_le_two (∇ (globalObj f) xt) (∇ (globalObj f) xb - ∇ (globalObj f) xt)
    rwa [add_sub_cancel] at h
  have hlip : ‖∇ (globalObj f) xb - ∇ (globalObj f) xt‖ ^ 2 ≤ L ^ 2 * ‖xb - xt‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (hglob.lipschitz xb xt) 2).trans_eq (mul_pow L _ 2)
  have hdr := norm_sq_barLocalX_sub_roundState_x_le (mom := mom) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) (g := g) hN hβ₁0 hβ₁1 hε hG hg t hs1 hs2
  have hmul := (mul_le_mul_of_nonneg_left hdr (sq_nonneg L)).trans_eq (by ring :
    L ^ 2 * (α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) =
      L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2)
  linarith

private theorem deterministic_step_inner_le (hN : 0 < N) {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf : ℝ} {K₀ : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i))) (hα_pos : 0 < α)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hg : IsBoundedTrajectoryGrad g G_inf)
    (t : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ K₀) :
    let xt := (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x
    let η0 := vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat
    let barGs := (1 / (N : ℝ)) • ∑ i : Fin N,
      ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)
    (- α * restartWeight β₁ K₀ s) * ⟪∇ (globalObj f) xt, (1 / (N : ℝ)) • ∑ i : Fin N,
        hadamard (∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0⟫ ≤
      - (α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
          (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 -
        (α / 2) * restartWeight β₁ K₀ s * ‖hadamard barGs (vecSqrt η0)‖ ^ 2 +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 := by
  intro xt η0 barGs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hG_pos : 0 < G_inf := hε.trans_le hεG
  have hw_lo := one_sub_le_restartWeight (K₀ := K₀) (s := s) hβ₁0 hβ₁1.le
  have hw_hi := restartWeight_le_one hβ₁0 K₀ s; have hw_nn := restartWeight_nonneg hβ₁0 hβ₁1.le K₀ s
  have hη0_bd : ∀ j : Fin d, 0 ≤ η0 j ∧ 1 / G_inf ≤ η0 j ∧ η0 j ≤ 1 / ε := fun j ↦ by
    have hb := localEta_bounds (mom := .restartZero) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
      (K := fun _ ↦ K₀) hN hβ₂0 hβ₂1 hε hεG hg t 0 ⟨0, hN⟩ j
    rw [localEta_def, localVHat_zero] at hb
    exact ⟨(by positivity : 0 ≤ 1 / G_inf).trans hb.1, hb.1, hb.2⟩
  have havg_had : ((1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0) =
      hadamard barGs η0 := by
    ext j; simp only [barGs, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply,
      Finset.sum_mul, mul_assoc]
  rw [havg_had, inner_hadamard_vecSqrt_eq' (fun j ↦ (hη0_bd j).1), inner_eq_half_norm_sq,
    show hadamard (∇ (globalObj f) xt) (vecSqrt η0) - hadamard barGs (vecSqrt η0) =
      hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0) by
    ext j; simp only [PiLp.sub_apply, hadamard_apply]; ring]
  have ht1 : (α * (1 - β₁) / (2 * G_inf)) * ‖∇ (globalObj f) xt‖ ^ 2 ≤
      (α / 2) * restartWeight β₁ K₀ s * ‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2 := by
    have h0 : (α / 2) * ((1 - β₁) * ((1 / G_inf) * ‖∇ (globalObj f) xt‖ ^ 2)) ≤
        (α / 2) * (restartWeight β₁ K₀ s * ‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hw_lo (norm_sq_hadamard_vecSqrt_ge
        (fun j ↦ (hη0_bd j).1) (fun j ↦ (hη0_bd j).2.1) (∇ (globalObj f) xt))
        (by positivity) hw_nn) (by positivity)
    exact h0.trans_eq' (by ring) |>.trans_eq (by ring)
  have ht2 : -(α * (1 - β₁) / (2 * G_inf)) * ‖∇ (globalObj f) xt‖ ^ 2 ≤
      -(α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
          (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) := by
    have hbr := half_norm_sq_grad_barLocalX_le (mom := .restartZero) (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K₀ := K₀)
      hN hsmooth hβ₁0 hβ₁1 hε hG_pos.le hg t hs1 hs2
    have hfac : 0 ≤ α * (1 - β₁) / (2 * G_inf) :=
      div_nonneg (mul_nonneg hα_pos.le (sub_nonneg.mpr hβ₁1.le)) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hbr hfac
    have hrem : (α * (1 - β₁) / (2 * G_inf)) * (L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) *
        G_inf ^ 2 / ε ^ 2) ≤ L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) := by
      rw [show (α * (1 - β₁) / (2 * G_inf)) *
          (L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) =
          ((1 - β₁) * G_inf * ε) * (L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) / (2 * ε ^ 3))
        by field_simp [hG_pos.ne', hε.ne'], show L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) *
          G_inf ^ 2 / (2 * ε ^ 3) = G_inf ^ 2 *
          (L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) / (2 * ε ^ 3)) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 - β₁ ≤ 1)
        (mul_nonneg hG_pos.le hε.le)]
    linarith [show (α * (1 - β₁) / (2 * G_inf)) * ((1 / 2 : ℝ) * ‖∇ (globalObj f)
        (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2) =
      (α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
        (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 by ring]
  have ht3 : (α / 2) * restartWeight β₁ K₀ s *
      ‖hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0)‖ ^ 2 ≤
      L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) := by
    have hdiff : ∀ i : Fin N, Differentiable ℝ (f i) :=
      fun i ↦ (hasLipschitzGrad_gradient_iff.mp (hsmooth i)).2.1
    have hnorm_diff : ‖∇ (globalObj f) xt - barGs‖ ^ 2 ≤
        L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 := by
      rw [show ∇ (globalObj f) xt - barGs = (1 / (N : ℝ)) • ∑ i : Fin N,
          (∇ (f i) xt - ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i))
        by rw [gradient_globalObj hdiff xt, ← smul_sub, ← Finset.sum_sub_distrib]]
      refine (norm_avg_sq_le _).trans ((mul_le_mul_of_nonneg_left (Finset.sum_le_sum
        (g := fun _ ↦ L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2) fun i _ ↦ by
          have hlip := (pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz xt
            (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) 2).trans_eq
            (mul_pow L _ 2)
          rw [norm_sub_rev xt] at hlip
          exact hlip.trans ((mul_le_mul_of_nonneg_left (norm_sq_localX_sub_roundState_x_le
            (mom := .restartZero) (sync := sync) (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂)
            (ε := ε) (K := fun _ ↦ K₀) (g := g) hN hβ₁0 hβ₁1 hε hG_pos.le hg t hs1 hs2 i)
            (sq_nonneg L)).trans_eq (by ring))) (by positivity)).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']))
    have hhad : ‖hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0)‖ ^ 2 ≤
        (1 / ε) * ‖∇ (globalObj f) xt - barGs‖ ^ 2 := by
      refine (norm_hadamard_sq_le_of_abs_le _ _ (B := 1 / Real.sqrt ε) (by positivity)
        fun j ↦ ?_).trans_eq (by rw [one_div_pow, Real.sq_sqrt hε.le])
      rw [vecSqrt_apply, abs_of_nonneg (Real.sqrt_nonneg _), one_div, ← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (by simpa only [one_div] using (hη0_bd j).2.2)
    calc (α / 2) * restartWeight β₁ K₀ s *
          ‖hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0)‖ ^ 2
        ≤ (α / 2) * (1 * ((1 / ε) *
            (L ^ 2 * α ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hw_hi (hhad.trans
            (mul_le_mul_of_nonneg_left hnorm_diff (by positivity)))
            (sq_nonneg _) zero_le_one) (by positivity)
      _ = L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) := by ring
  rw [show -α * restartWeight β₁ K₀ s * ((1 / 2 : ℝ) *
      (‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2 + ‖hadamard barGs (vecSqrt η0)‖ ^ 2 -
        ‖hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0)‖ ^ 2)) =
      -((α / 2) * restartWeight β₁ K₀ s * ‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2) -
        (α / 2) * restartWeight β₁ K₀ s * ‖hadamard barGs (vecSqrt η0)‖ ^ 2 +
        (α / 2) * restartWeight β₁ K₀ s *
          ‖hadamard (∇ (globalObj f) xt - barGs) (vecSqrt η0)‖ ^ 2 by ring]
  have h12 : -(α / 2 * restartWeight β₁ K₀ s * ‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2) ≤
      -(α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
        (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) := by
    have ht1' : -(α / 2 * restartWeight β₁ K₀ s *
        ‖hadamard (∇ (globalObj f) xt) (vecSqrt η0)‖ ^ 2) ≤
        -(α * (1 - β₁) / (2 * G_inf) * ‖∇ (globalObj f) xt‖ ^ 2) := neg_le_neg ht1
    linarith [ht1', ht2]
  have h123 := (add_le_add h12 ht3).trans_eq (by ring :
    (-(α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
      (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 +
      L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3)) +
      L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) =
    -(α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
      (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 +
      L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3)
  linarith [h123]

private theorem deterministic_round_descent_le (hN : 0 < N) {sync : SecondMomentSync}
    {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf : ℝ} {K₀ : ℕ}
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hgrad_bd : ∀ x : EuclideanSpace ℝ (Fin d), ‖(∇ (globalObj f) x).ofLp‖ ≤ G_inf)
    (hα_pos : 0 < α) (hα_le : 4 * (K₀ : ℝ) * L * α ≤ ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    {g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)} (hg : IsBoundedTrajectoryGrad g G_inf) (t : ℕ) :
    let xt := (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x
    let xt1 := (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).x
    let η0 := vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat
    let Z : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦
      restartWeight β₁ K₀ s • ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (g t s i -
        ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0)
    (α * (1 - β₁) / (4 * G_inf)) * ∑ s ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2 ≤
      globalObj f xt - globalObj f xt1 +
        (∑ s ∈ Finset.Icc 1 K₀, (- α) * ⟪∇ (globalObj f) xt, Z s⟫) +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 3 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 +
        G_inf * ‖WithLp.toLp 1 (restartStepVar sync x0 α β₁ β₂ ε K₀ g t).ofLp‖ +
        L * ‖restartStepVar sync x0 α β₁ β₂ ε K₀ g t‖ ^ 2 +
        2 * L * α ^ 2 * ‖∑ s ∈ Finset.Icc 1 K₀, Z s‖ ^ 2 := by
  intro xt xt1 η0 Z
  have hglob := hasLipschitzGrad_globalObj hN hsmooth
  have hL_nn : 0 ≤ L := hglob.nonneg; have hG : 0 ≤ G_inf := hε.le.trans hεG
  set Δ := restartStepVar sync x0 α β₁ β₂ ε K₀ g t
  let barG : ℕ → EuclideanSpace ℝ (Fin d) := fun s ↦ (1 / (N : ℝ)) • ∑ i : Fin N,
    ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)
  let U := ∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s •
    ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (g t s i) η0)
  let Dm := ∑ s ∈ Finset.Icc 1 K₀, restartWeight β₁ K₀ s • hadamard (barG s) η0
  let Mm := ∑ s ∈ Finset.Icc 1 K₀, Z s
  have hstep_eq : xt1 - xt = - α • U + Δ := by
    dsimp only [xt1, xt, U, Δ, η0]
    rw [roundState_succ_x_sub_restartZero hN sync x0 α β₁ β₂ ε K₀ g t, restartStepVar_def]
    ext j; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hU_eq : U = Dm + Mm := by
    dsimp only [U, Dm, Mm, Z, barG]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; ext j
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply, hadamard_apply,
      PiLp.sub_apply, Finset.sum_mul, mul_assoc, ← mul_add, ← Finset.sum_add_distrib]
    congr 2; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hdesc := hglob.apply_le_add_inner_add_div_norm_sq xt xt1
  rw [hstep_eq, inner_add_right, real_inner_smul_right] at hdesc
  have hΔ_in : ⟪∇ (globalObj f) xt, Δ⟫ ≤ G_inf * ‖WithLp.toLp 1 Δ.ofLp‖ :=
    (le_abs_self _).trans (abs_inner_le_inf_mul_l1' _ _ ((norm_ofLp_le_iff hG).mp (hgrad_bd xt)))
  have hη0_bd : ∀ j : Fin d, 0 ≤ η0 j ∧ η0 j ≤ 1 / ε := fun j ↦ by
    have hb := localEta_nonneg_and_le (mom := .restartZero) (sync := sync) (x0 := x0) (α := α)
      (β₁ := β₁) (β₂ := β₂) (K := fun _ ↦ K₀) (g := g) hN hε t 0 ⟨0, hN⟩ j
    rwa [localEta_def, localVHat_zero] at hb
  have hDm_sq : ‖Dm‖ ^ 2 ≤ ∑ s ∈ Finset.Icc 1 K₀, ((K₀ : ℝ) / ε) * restartWeight β₁ K₀ s *
      ‖hadamard (barG s) (vecSqrt η0)‖ ^ 2 := by
    have h1 := norm_sum_sq_le (Finset.Icc 1 K₀) (fun s ↦ restartWeight β₁ K₀ s •
      hadamard (barG s) η0)
    rw [Nat.card_Icc, Nat.add_sub_cancel, Finset.mul_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun s _ ↦ ?_)
    have hw_nn := restartWeight_nonneg hβ₁0 hβ₁1.le K₀ s
    have hw_hi := restartWeight_le_one hβ₁0 K₀ s
    rw [norm_smul, mul_pow, Real.norm_of_nonneg hw_nn]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul (by nlinarith) (norm_sq_hadamard_le_mul_vecSqrt
      (fun j ↦ (hη0_bd j).1) (fun j ↦ (hη0_bd j).2) (barG s)) (sq_nonneg _) hw_nn)
      (Nat.cast_nonneg K₀)).trans_eq (by ring)
  have hquad : L / 2 * ‖- α • U + Δ‖ ^ 2 ≤ (∑ s ∈ Finset.Icc 1 K₀,
      (2 * (K₀ : ℝ) * L * α ^ 2 / ε) * restartWeight β₁ K₀ s *
        ‖hadamard (barG s) (vecSqrt η0)‖ ^ 2) + 2 * L * α ^ 2 * ‖Mm‖ ^ 2 + L * ‖Δ‖ ^ 2 := by
    have h1 := (norm_add_sq_le_two (- α • U) Δ).trans_eq (by
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_neg, sq_abs])
    have h2 : ‖U‖ ^ 2 ≤ 2 * ‖Dm‖ ^ 2 + 2 * ‖Mm‖ ^ 2 := by rw [hU_eq]; exact norm_add_sq_le_two Dm Mm
    have h3 : 2 * L * α ^ 2 * ‖Dm‖ ^ 2 ≤ ∑ s ∈ Finset.Icc 1 K₀, (2 * (K₀ : ℝ) * L * α ^ 2 / ε) *
        restartWeight β₁ K₀ s * ‖hadamard (barG s) (vecSqrt η0)‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hDm_sq (by positivity)).trans_eq (by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ L / 2 by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ L * α ^ 2 by positivity)]
  have hin_split : -α * ⟪∇ (globalObj f) xt, U⟫ =
      (∑ s ∈ Finset.Icc 1 K₀, (- α) * ⟪∇ (globalObj f) xt, Z s⟫) +
      ∑ s ∈ Finset.Icc 1 K₀, (- α * restartWeight β₁ K₀ s) * ⟪∇ (globalObj f) xt,
        (1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0⟫ := by
    dsimp only [U, Z]; rw [inner_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hgs : ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (g t s i) η0) =
        ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (g t s i -
          ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0) +
        ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard
          (∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0) := by
      ext j; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
        hadamard_apply, PiLp.sub_apply, ← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hgs, smul_add, inner_add_right]; simp only [real_inner_smul_right]; ring
  have hin_det : (∑ s ∈ Finset.Icc 1 K₀, (- α * restartWeight β₁ K₀ s) * ⟪∇ (globalObj f) xt,
        (1 / (N : ℝ)) • ∑ i : Fin N,
          hadamard (∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0⟫) +
      (∑ s ∈ Finset.Icc 1 K₀, (2 * (K₀ : ℝ) * L * α ^ 2 / ε) * restartWeight β₁ K₀ s *
        ‖hadamard (barG s) (vecSqrt η0)‖ ^ 2) ≤
      - ((α * (1 - β₁) / (4 * G_inf)) * ∑ s ∈ Finset.Icc 1 K₀, ‖∇ (globalObj f)
          (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2) +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 3 * (d : ℝ) * G_inf ^ 2 / ε ^ 3 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum (g := fun s ↦ -((α * (1 - β₁) / (4 * G_inf)) * ‖∇ (globalObj f)
        (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s)‖ ^ 2) +
        L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 3) fun s hs ↦ ?_).trans_eq ?_
    · have hd := deterministic_step_inner_le (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (ε := ε) (K₀ := K₀) hN hsmooth hα_pos hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg t
        (Finset.mem_Icc.mp hs).1 (Finset.mem_Icc.mp hs).2
      have hcoef : 2 * (K₀ : ℝ) * L * α ^ 2 / ε ≤ α / 2 := by
        rw [div_le_div_iff₀ hε two_pos]; nlinarith [mul_le_mul_of_nonneg_left hα_le hα_pos.le]
      have hcan : (2 * (K₀ : ℝ) * L * α ^ 2 / ε - α / 2) *
          (restartWeight β₁ K₀ s * ‖hadamard (barG s) (vecSqrt η0)‖ ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcoef)
          (mul_nonneg (restartWeight_nonneg hβ₁0 hβ₁1.le K₀ s) (sq_nonneg _))
      dsimp only at hd; dsimp only [xt, η0, barG] at hd ⊢; linarith
    · rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_const,
        Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  linarith

end PointwiseRoundAlgebra

section StochasticRoundDescent
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {sync : SecondMomentSync}
  {x0 : EuclideanSpace ℝ (Fin d)} {α β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
  {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
  {ξ : Ω → ℕ → ℕ → Fin N → Ξ}

private theorem integrable_fun_add {α_dom : Type*} [MeasurableSpace α_dom] {μ : Measure α_dom}
    {g₁ g₂ : α_dom → ℝ} (h₁ : Integrable g₁ μ) (h₂ : Integrable g₂ μ) :
    Integrable (fun x ↦ g₁ x + g₂ x) μ := h₁.add h₂

private theorem integrable_finset_sum_real {α_dom ι : Type*} [MeasurableSpace α_dom]
    (μ : Measure α_dom) (s : Finset ι) (F : ι → α_dom → ℝ) (hF : ∀ i ∈ s, Integrable (F i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, F i ω) μ ∧
      (∫ ω, (∑ i ∈ s, F i ω) ∂μ) = ∑ i ∈ s, ∫ ω, F i ω ∂μ := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]; have ha_int := hF a (Finset.mem_insert_self a s)
    obtain ⟨hs_int, hs_eq⟩ := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact ⟨integrable_fun_add ha_int hs_int, (integral_add ha_int hs_int).trans (by rw [hs_eq])⟩

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] [IsProbabilityMeasure P]
  [∀ i, IsProbabilityMeasure (D i)] in
private theorem vecInvSqrt_roundState_vHat_bounds (hN : 0 < N) (hε : 0 < ε)
    (g : ℕ → ℕ → Fin N → EuclideanSpace ℝ (Fin d)) (t : ℕ) (j : Fin d) :
    0 ≤ vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j ∧
      vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat j ≤ 1 / ε := by
  have hb := localEta_nonneg_and_le (mom := .restartZero) (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (K := fun _ ↦ K₀) (g := g) hN hε t 0 ⟨0, hN⟩ j
  rwa [localEta_def, localVHat_zero] at hb

omit [MeasurableSpace Ω] [MeasurableSpace Ξ] [IsProbabilityMeasure P]
  [∀ i, IsProbabilityMeasure (D i)] in
private theorem norm_hadamard_diff_le {u v η : EuclideanSpace ℝ (Fin d)}
    (hε : 0 < ε) (hG : 0 ≤ G_inf) (hu : ∀ j, |u j| ≤ G_inf) (hv : ∀ j, |v j| ≤ G_inf)
    (hη : ∀ j, 0 ≤ η j ∧ η j ≤ 1 / ε) : ‖hadamard (u - v) η‖ ≤ 2 * Real.sqrt d * G_inf / ε := by
  rw [← Real.sqrt_sq (norm_nonneg _),
    ← Real.sqrt_sq (show 0 ≤ 2 * Real.sqrt d * G_inf / ε by positivity)]
  refine Real.sqrt_le_sqrt ?_
  rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d),
    show (2 : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 2 / ε ^ 2 = (d : ℝ) * (2 * G_inf / ε) ^ 2 by ring]
  refine norm_sq_le_card_mul_sq fun j ↦ ?_
  rw [hadamard_apply, PiLp.sub_apply, abs_mul, abs_of_nonneg (hη j).1]
  have hsub : |u j - v j| ≤ 2 * G_inf := (abs_sub (u j) (v j)).trans (by linarith [hu j, hv j])
  exact (mul_le_mul hsub (hη j).2 (hη j).1 (by linarith)).trans_eq (by ring)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem norm_hadamard_gradSample_sub_le (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf) (hε : 0 < ε)
    {η : EuclideanSpace ℝ (Fin d)} (hη : ∀ j, 0 ≤ η j ∧ η j ≤ 1 / ε)
    (i : Fin N) (x : EuclideanSpace ℝ (Fin d)) (ξ_i : Ξ) :
    ‖hadamard (gradSample i x ξ_i - ∇ (f i) x) η‖ ≤ 2 * Real.sqrt d * G_inf / ε :=
  norm_hadamard_diff_le hε hG (fun j ↦ (abs_apply_le_norm_ofLp _ j).trans (hbound i x ξ_i))
    (fun j ↦ (abs_apply_le_norm_ofLp _ j).trans (norm_ofLp_grad_le hG hg_meas hunbiased hbound i x))
    hη

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (D i)] in
private noncomputable def restartZeroMeanStep (sync : SecondMomentSync)
    (x0 : EuclideanSpace ℝ (Fin d)) (α β₁ β₂ ε : ℝ) (K₀ : ℕ)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : Ω → ℕ → ℕ → Fin N → Ξ) (t s : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  let g := realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)
  let η0 := vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat
  restartWeight β₁ K₀ s • ((1 / (N : ℝ)) • ∑ i : Fin N,
    hadamard (g t s i - ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) η0)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [∀ i, IsProbabilityMeasure (D i)] in
private theorem factorsThroughSamples_restartZeroMeanStep
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (t : ℕ) {s m : ℕ} (hs1 : 1 ≤ s) (hsm : s ≤ m) :
    FactorsThroughSamples ξ (pastSampleSet (fun _ ↦ K₀) t m)
      (restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s) := by
  set S := pastSampleSet (N := N) (fun _ ↦ K₀) t m
  have hη0 := ((factorsThroughSamples_roundState_vHat (mom := .restartZero) (sync := sync)
    (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) hg_meas ξ t).comp
      measurable_vecInvSqrt).mono (pastSampleSet_mono_k _ t (Nat.zero_le m))
  have hcl : ∀ i : Fin N, FactorsThroughSamples ξ S (fun ω ↦
      let g := realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)
      hadamard (g t s i - ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i))
        (vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat)) := by
    intro i
    have hx := (factorsThroughSamples_localX (mom := .restartZero) (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) hg_meas ξ t s i).mono
      (pastSampleSet_mono_k _ t (Nat.sub_le_of_le_add (le_trans hsm (Nat.le_add_right m 1))))
    have hsamp := FactorsThroughSamples.sample ξ
      ((mem_pastSampleSet (fun _ ↦ K₀) t m (t, s, i)).mpr (Or.inr ⟨rfl, hs1, hsm⟩))
    have hg_s : FactorsThroughSamples ξ S (fun ω ↦ realizedGrad .restartZero sync x0 α β₁ β₂ ε
        (fun _ ↦ K₀) gradSample (ξ ω) t s i) := by
      simpa only [Function.uncurry, ← realizedGrad_eq_gradSample_localX] using
        (hx.prodMk hsamp).comp (hg_meas i)
    exact (((hg_s.prodMk (hx.comp (hsmooth i).continuous_grad.measurable)).comp
      (measurable_fst.sub measurable_snd)).prodMk hη0).comp measurable_hadamard
  exact (FactorsThroughSamples.pi hcl).comp (((Finset.measurable_sum Finset.univ
    fun i _ ↦ measurable_pi_apply i).const_smul (1 / (N : ℝ))).const_smul (restartWeight β₁ K₀ s))

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem norm_step_avg_noise_le (hN : 0 < N) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf) {η : EuclideanSpace ℝ (Fin d)}
    (hη : ∀ j, 0 ≤ η j ∧ η j ≤ 1 / ε) (w : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (batch : Fin N → Ξ) :
    ‖w • ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (gradSample i (x i) (batch i) -
        ∇ (f i) (x i)) η)‖ ≤ |w| * (2 * Real.sqrt d * G_inf / ε) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum (g := fun _ ↦ 2 * Real.sqrt d * G_inf / ε) fun i _ ↦
      norm_hadamard_gradSample_sub_le hG hg_meas hunbiased hbound hε hη i _ _))
    (by positivity)) (abs_nonneg _)).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNpos.ne'])

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem norm_restartZeroMeanStep_le (hN : 0 < N) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf) (t s : ℕ) (ω : Ω) :
    ‖restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ≤
      |restartWeight β₁ K₀ s| * (2 * Real.sqrt d * G_inf / ε) := by
  simpa only [restartZeroMeanStep, realizedGrad_eq_gradSample_localX] using norm_step_avg_noise_le
    hN hε hG hg_meas hunbiased hbound (vecInvSqrt_roundState_vHat_bounds (sync := sync)
      (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K₀ := K₀) hN hε _ t)
    (restartWeight β₁ K₀ s) _ (fun i ↦ ξ ω t s i)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] in
private theorem integral_hadamard_noise_eq_zero (hG : 0 ≤ G_inf)
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (i : Fin N) (x w : EuclideanSpace ℝ (Fin d)) :
    (∫ s, hadamard (gradSample i x s - ∇ (f i) x) w ∂(D i)) = 0 := by
  have hgm : Measurable (gradSample i x) := (hg_meas i).comp (measurable_const.prodMk measurable_id)
  have hint_g := integrable_of_measurable_of_norm_ofLp_le (ν := D i) hG hgm (hbound i x)
  have hint_h : Integrable (fun s ↦ hadamard (gradSample i x s - ∇ (f i) x) w) (D i) :=
    integrable_of_measurable_of_norm_ofLp_le (G_inf := 2 * G_inf * ‖w.ofLp‖)
      (mul_nonneg (by linarith) (norm_nonneg w.ofLp))
      (measurable_hadamard.comp ((hgm.sub measurable_const).prodMk measurable_const)) fun s ↦
        (norm_ofLp_le_iff (mul_nonneg (by linarith) (norm_nonneg w.ofLp))).mpr fun j ↦ by
          rw [hadamard_apply, PiLp.sub_apply, abs_mul]
          have h1 := (abs_apply_le_norm_ofLp _ j).trans (hbound i x s)
          have h2 := (abs_apply_le_norm_ofLp _ j).trans
            (norm_ofLp_grad_le hG hg_meas hunbiased hbound i x)
          exact mul_le_mul ((abs_sub _ _).trans (by linarith)) (abs_apply_le_norm_ofLp w j)
            (abs_nonneg _) (by linarith)
  ext j; rw [integral_eval_euclidean hint_h j, PiLp.zero_apply]
  have hint_gj : Integrable (fun s ↦ gradSample i x s j) (D i) :=
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integrable_comp hint_g
  simp_rw [hadamard_apply, PiLp.sub_apply]
  rw [integral_mul_const, integral_sub hint_gj (integrable_const _), integral_const,
    ← integral_eval_euclidean hint_g j, hunbiased i x, probReal_univ, one_smul, sub_self, zero_mul]

private theorem measurable_step_avg_noise
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i))) {A : Type*}
    [MeasurableSpace A] (hx : A → Fin N → EuclideanSpace ℝ (Fin d))
    (hη : A → EuclideanSpace ℝ (Fin d)) (hx_m : ∀ i, Measurable (fun a ↦ hx a i))
    (hη_m : Measurable hη) (w : ℝ) :
    Measurable (Function.uncurry fun a (batch : Fin N → Ξ) ↦ w • ((1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (gradSample i (hx a i) (batch i) - ∇ (f i) (hx a i)) (hη a))) := by
  have hcl : ∀ i : Fin N, Measurable (fun p : A × (Fin N → Ξ) ↦
      hadamard (gradSample i (hx p.1 i) (p.2 i) - ∇ (f i) (hx p.1 i)) (hη p.1)) := fun i ↦
    measurable_hadamard.comp ((((hg_meas i).comp (((hx_m i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))).sub
        ((hsmooth i).continuous_grad.measurable.comp ((hx_m i).comp measurable_fst))).prodMk
      (hη_m.comp measurable_fst))
  exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hcl i).const_smul (1 / (N : ℝ))).const_smul w

private theorem integral_inner_restartZeroMeanStep_eq_zero (hN : 0 < N) (hε : 0 < ε)
    (hG : 0 ≤ G_inf) (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) (t : ℕ) {s : ℕ} (hs1 : 1 ≤ s)
    {u : Ω → EuclideanSpace ℝ (Fin d)}
    (hu : FactorsThroughSamples ξ (pastSampleSet (fun _ ↦ K₀) t (s - 1)) u)
    {B_u : ℝ} (hB_u : 0 ≤ B_u) (hu_bd : ∀ ω, ‖u ω‖ ≤ B_u) :
    Integrable (fun ω ↦ ⟪u ω, restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω⟫) P ∧
      (∫ ω, ⟪u ω, restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω⟫ ∂P) = 0 := by
  let AType := EuclideanSpace ℝ (Fin d) × (Fin N → EuclideanSpace ℝ (Fin d)) ×
    EuclideanSpace ℝ (Fin d)
  let H : Ω → AType := fun ω ↦
    let g := realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)
    (u ω, fun i ↦ localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i,
      vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat)
  have hH : FactorsThroughSamples ξ (pastSampleSet (fun _ ↦ K₀) t (s - 1)) H :=
    hu.prodMk ((FactorsThroughSamples.pi (factorsThroughSamples_localX hg_meas ξ t s)).prodMk
      (((factorsThroughSamples_roundState_vHat hg_meas ξ t).comp measurable_vecInvSqrt).mono
        (pastSampleSet_mono_k _ t (Nat.zero_le (s - 1)))))
  let Ψ : AType → (Fin N → Ξ) → ℝ := fun a batch ↦
    ⟪a.1, restartWeight β₁ K₀ s • ((1 / (N : ℝ)) • ∑ i : Fin N,
      hadamard (gradSample i (a.2.1 i) (batch i) - ∇ (f i) (a.2.1 i)) a.2.2)⟫
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    continuous_inner.measurable.comp ((measurable_fst.comp measurable_fst).prodMk
      (measurable_step_avg_noise hsmooth hg_meas (fun a : AType ↦ a.2.1) (fun a : AType ↦ a.2.2)
        (fun i ↦ (measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))
        (measurable_snd.comp measurable_snd) (restartWeight β₁ K₀ s)))
  set B_z : ℝ := |restartWeight β₁ K₀ s| * (2 * Real.sqrt d * G_inf / ε)
  have hη : ∀ ω, ∀ j, 0 ≤ vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t).vHat j ∧
      vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t).vHat j ≤
        1 / ε := fun ω ↦ vecInvSqrt_roundState_vHat_bounds (sync := sync) (x0 := x0) (α := α)
    (β₁ := β₁) (β₂ := β₂) (K₀ := K₀) hN hε _ t
  have hΨ_bd : ∀ ω batch, |Ψ (H ω) batch| ≤ B_u * B_z := fun ω batch ↦
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (hu_bd ω) (norm_step_avg_noise_le hN hε hG
      hg_meas hunbiased hbound (hη ω) _ _ batch) (norm_nonneg _) hB_u)
  obtain ⟨hint_P, _, hdec⟩ := integral_step_decouple_of_range_bound hξ_meas hξ_indep hξ_ident
    hH (fun i ↦ not_mem_pastSampleSet_pred (fun _ ↦ K₀) t hs1 i) hΨ_meas (by positivity) hΨ_bd
  rw [show (fun ω ↦ ⟪u ω, restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω⟫) =
      fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω t s i) from funext fun ω ↦ by
    dsimp only [Ψ, H, restartZeroMeanStep]; congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [realizedGrad_eq_gradSample_localX]]
  refine ⟨hint_P, hdec.trans (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ω ↦ ?_))⟩
  change (∫ batch, Ψ (H ω) batch ∂Measure.pi D) = 0; let x := (H ω).2.1; let η0 := (H ω).2.2
  let zi : Fin N → Ξ → EuclideanSpace ℝ (Fin d) :=
    fun i ξ_i ↦ hadamard (gradSample i (x i) ξ_i - ∇ (f i) (x i)) η0
  have hzi_meas : ∀ i, Measurable (zi i) := fun i ↦ measurable_hadamard.comp
    ((((hg_meas i).comp (measurable_const.prodMk measurable_id)).sub measurable_const).prodMk
      measurable_const)
  have hzi_bd : ∀ i ξ_i, ‖zi i ξ_i‖ ≤ 2 * Real.sqrt d * G_inf / ε :=
    fun i ξ_i ↦ norm_hadamard_gradSample_sub_le hG hg_meas hunbiased hbound hε (hη ω) i _ _
  rw [show (fun batch : Fin N → Ξ ↦ Ψ (H ω) batch) =
      fun batch ↦ (restartWeight β₁ K₀ s / (N : ℝ)) * ∑ i : Fin N, ⟪u ω, zi i (batch i)⟫
    from funext fun batch ↦ by
      dsimp only [Ψ, H, zi, x, η0]; rw [real_inner_smul_right, real_inner_smul_right, inner_sum]
      ring, integral_const_mul]
  have hint_each : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun batch : Fin N → Ξ ↦ ⟪u ω, zi i (batch i)⟫) (Measure.pi D) := fun i _ ↦
    Integrable.of_bound (continuous_inner.measurable.comp
      (measurable_const.prodMk ((hzi_meas i).comp (measurable_pi_apply i)))).aestronglyMeasurable
      (B_u * (2 * Real.sqrt d * G_inf / ε)) (Filter.Eventually.of_forall fun batch ↦
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hu_bd ω) (hzi_bd i (batch i)) (norm_nonneg _) hB_u))
  rw [(integrable_finset_sum_real (Measure.pi D) Finset.univ _ hint_each).2]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [integral_pi_eval D i (g := fun ξ_i ↦ ⟪u ω, zi i ξ_i⟫)
    (continuous_inner.measurable.comp (measurable_const.prodMk (hzi_meas i)))]
  have hint_zi : Integrable (zi i) (D i) := Integrable.of_bound
    (hzi_meas i).aestronglyMeasurable (2 * Real.sqrt d * G_inf / ε)
    (Filter.Eventually.of_forall (hzi_bd i))
  have hcomm : (∫ ξ_i, ⟪u ω, zi i ξ_i⟫ ∂(D i)) = ⟪u ω, ∫ ξ_i, zi i ξ_i ∂(D i)⟫ := by
    simpa only [innerSL_apply_apply] using
      (innerSL ℝ (u ω) : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).integral_comp_comm hint_zi
  rw [hcomm, integral_hadamard_noise_eq_zero hG hg_meas hunbiased hbound i (x i) η0,
    inner_zero_right]

private theorem integral_norm_sq_restartZeroMeanStep_le
    (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) (t : ℕ) {s : ℕ} (hs1 : 1 ≤ s) :
    Integrable (fun ω ↦ ‖restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2) P ∧
      (∫ ω, ‖restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2 ∂P) ≤
        (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hw_nn := restartWeight_nonneg hβ₁0 hβ₁1.le K₀ s
  have hw_hi := restartWeight_le_one hβ₁0 K₀ s; have hw_sq : restartWeight β₁ K₀ s ^ 2 ≤ 1 := by
    nlinarith
  let AType := (Fin N → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)
  let H : Ω → AType := fun ω ↦
    let g := realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)
    (fun i ↦ localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i,
      vecInvSqrt (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat)
  have hH : FactorsThroughSamples ξ (pastSampleSet (fun _ ↦ K₀) t (s - 1)) H :=
    (FactorsThroughSamples.pi (factorsThroughSamples_localX hg_meas ξ t s)).prodMk
      (((factorsThroughSamples_roundState_vHat hg_meas ξ t).comp measurable_vecInvSqrt).mono
        (pastSampleSet_mono_k _ t (Nat.zero_le (s - 1))))
  let Ψ : AType → (Fin N → Ξ) → ℝ := fun a batch ↦ ‖restartWeight β₁ K₀ s • ((1 / (N : ℝ)) •
    ∑ i : Fin N, hadamard (gradSample i (a.1 i) (batch i) - ∇ (f i) (a.1 i)) a.2)‖ ^ 2
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    (measurable_step_avg_noise hsmooth hg_meas (fun a : AType ↦ a.1) (fun a : AType ↦ a.2)
      (fun i ↦ (measurable_pi_apply i).comp measurable_fst) measurable_snd
      (restartWeight β₁ K₀ s)).norm.pow_const 2
  set B_sq : ℝ := (2 * Real.sqrt d * G_inf / ε) ^ 2
  have hΨ_bd : ∀ ω batch, |Ψ (H ω) batch| ≤ B_sq := fun ω batch ↦ by
    rw [abs_of_nonneg (sq_nonneg _)]
    have hnb := (norm_step_avg_noise_le hN hε hG hg_meas hunbiased hbound
      (vecInvSqrt_roundState_vHat_bounds (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
        (β₂ := β₂) (K₀ := K₀) hN hε
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t)
      (restartWeight β₁ K₀ s) (H ω).1 batch).trans
      (mul_le_of_le_one_left (by positivity) (by rwa [abs_of_nonneg hw_nn]))
    exact pow_le_pow_left₀ (norm_nonneg _) hnb 2
  obtain ⟨hint_P, hint_pi, hdec⟩ := integral_step_decouple_of_range_bound hξ_meas hξ_indep
    hξ_ident hH (fun i ↦ not_mem_pastSampleSet_pred (fun _ ↦ K₀) t hs1 i) hΨ_meas
    (by positivity) hΨ_bd
  rw [show (fun ω ↦ ‖restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2) =
      fun ω ↦ Ψ (H ω) (fun i ↦ ξ ω t s i) from funext fun ω ↦ by
    dsimp only [Ψ, H, restartZeroMeanStep]; congr 4
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [realizedGrad_eq_gradSample_localX]]
  refine ⟨hint_P, hdec.trans_le ?_⟩
  have hint_outer : Integrable (fun ω ↦ ∫ batch, Ψ (H ω) batch ∂Measure.pi D) P :=
    Integrable.of_bound ((hΨ_meas.stronglyMeasurable.integral_prod_right.measurable).comp
      (hH.measurable hξ_meas)).aestronglyMeasurable B_sq (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs]
        have hnm := norm_integral_le_integral_norm (fun batch ↦ Ψ (H ω) batch) (μ := Measure.pi D)
        simp only [Real.norm_eq_abs] at hnm
        exact hnm.trans ((integral_mono (hint_pi ω).abs (integrable_const _) (hΨ_bd ω)).trans_eq
          (by rw [integral_const, probReal_univ, one_smul])))
  refine (integral_mono hint_outer (integrable_const ((d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)))
    fun ω ↦ ?_).trans_eq (by simp)
  let x := (H ω).1; let η0 := (H ω).2
  let zi : Fin N → Ξ → EuclideanSpace ℝ (Fin d) :=
    fun i ξ_i ↦ hadamard (gradSample i (x i) ξ_i - ∇ (f i) (x i)) η0
  have hη := vecInvSqrt_roundState_vHat_bounds (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
    (β₂ := β₂) (K₀ := K₀) hN hε
    (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t
  have hzi_meas : ∀ i, Measurable (zi i) := fun i ↦ measurable_hadamard.comp
    ((((hg_meas i).comp (measurable_const.prodMk measurable_id)).sub measurable_const).prodMk
      measurable_const)
  have hzi_bd : ∀ i ξ_i, ‖zi i ξ_i‖ ≤ 2 * Real.sqrt d * G_inf / ε :=
    fun i ξ_i ↦ norm_hadamard_gradSample_sub_le hG hg_meas hunbiased hbound hε hη i _ _
  rw [show (fun batch : Fin N → Ξ ↦ Ψ (H ω) batch) =
      fun batch ↦ (restartWeight β₁ K₀ s ^ 2 * (1 / (N : ℝ)) ^ 2) *
        ‖∑ i : Fin N, zi i (batch i)‖ ^ 2 from funext fun batch ↦ by
      dsimp only [Ψ, H, zi, x, η0]; rw [norm_smul, norm_smul, mul_pow, mul_pow,
        Real.norm_of_nonneg hw_nn, Real.norm_of_nonneg (one_div_nonneg.mpr hNpos.le), mul_assoc],
    integral_const_mul, integral_pi_norm_sq_sum_eq D zi hzi_meas hzi_bd
      (fun i ↦ integral_hadamard_noise_eq_zero hG hg_meas hunbiased hbound i (x i) η0)]
  have hterm : ∀ i : Fin N, (∫ ξ_i, ‖zi i ξ_i‖ ^ 2 ∂(D i)) ≤ (d : ℝ) * σ ^ 2 / ε ^ 2 := fun i ↦ by
    have hint_lhs : Integrable (fun ξ_i ↦ ‖zi i ξ_i‖ ^ 2) (D i) :=
      Integrable.of_bound ((hzi_meas i).norm.pow_const 2).aestronglyMeasurable B_sq
        (Filter.Eventually.of_forall fun ξ_i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) (hzi_bd i ξ_i) 2)
    have hgm : Measurable (gradSample i (x i)) :=
      (hg_meas i).comp (measurable_const.prodMk measurable_id)
    have hint_diff : Integrable (fun ξ_i ↦ ‖gradSample i (x i) ξ_i - ∇ (f i) (x i)‖ ^ 2) (D i) :=
      Integrable.of_bound ((hgm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
        ((d : ℝ) * (2 * G_inf) ^ 2) (Filter.Eventually.of_forall fun ξ_i ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          refine norm_sq_le_card_mul_sq fun j ↦ ?_; rw [PiLp.sub_apply]
          have h1 := (abs_apply_le_norm_ofLp _ j).trans (hbound i (x i) ξ_i)
          have h2 := (abs_apply_le_norm_ofLp _ j).trans
            (norm_ofLp_grad_le hG hg_meas hunbiased hbound i (x i))
          exact ((abs_sub _ _).trans (add_le_add h1 h2)).trans_eq (by ring))
    have hη_sq : ‖η0‖ ^ 2 ≤ (d : ℝ) / ε ^ 2 := (norm_sq_le_card_mul_sq (G := 1 / ε) fun j ↦ by
      rw [abs_of_nonneg (hη j).1]; exact (hη j).2).trans_eq (by ring)
    refine (integral_mono hint_lhs (hint_diff.const_mul _) fun ξ_i ↦ (norm_hadamard_sq_le_mul _
      _).trans ((mul_le_mul_of_nonneg_left hη_sq (sq_nonneg _)).trans_eq (mul_comm _ _))).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hvar i (x i)) (by positivity)).trans_eq (by ring)
  have hsum_le := (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  calc (restartWeight β₁ K₀ s ^ 2 * (1 / (N : ℝ)) ^ 2) * ∑ i : Fin N, ∫ ξ_i, ‖zi i ξ_i‖ ^ 2 ∂(D i)
      ≤ (1 * (1 / (N : ℝ)) ^ 2) * ((N : ℝ) * ((d : ℝ) * σ ^ 2 / ε ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hw_sq (sq_nonneg _)) hsum_le
          (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
    _ = (d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2) := by field_simp [hNpos.ne', hε.ne']

private theorem integral_norm_sq_sum_restartZeroMeanStep_le
    (hN : 0 < N) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hε : 0 < ε) (hG : 0 ≤ G_inf)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) (t m : ℕ) :
    Integrable (fun ω ↦ ‖∑ s ∈ Finset.Icc 1 m,
          restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2) P ∧
      (∫ ω, ‖∑ s ∈ Finset.Icc 1 m,
          restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2 ∂P) ≤
        (m : ℝ) * ((d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)) := by
  induction m with | zero => simp | succ m ih =>
    obtain ⟨ih_int, ih_le⟩ := ih
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    let Sm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      ∑ s ∈ Finset.Icc 1 m, restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω
    let Zm1 := restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t (m + 1)
    have hSm_fac : FactorsThroughSamples ξ (pastSampleSet (fun _ ↦ K₀) t ((m + 1) - 1)) Sm := by
      rw [Nat.add_sub_cancel, show Sm = fun ω ↦ ∑ s : Finset.Icc 1 m,
          restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s.1 ω from funext fun ω ↦
        (Finset.sum_attach (Finset.Icc 1 m) _).symm]
      exact (FactorsThroughSamples.pi fun s ↦ factorsThroughSamples_restartZeroMeanStep hsmooth
        hg_meas t (Finset.mem_Icc.mp s.2).1 (Finset.mem_Icc.mp s.2).2).comp
        (Finset.measurable_sum Finset.univ fun s _ ↦ measurable_pi_apply s)
    have hSm_bd : ∀ ω, ‖Sm ω‖ ≤ (m : ℝ) * (2 * Real.sqrt d * G_inf / ε) := fun ω ↦
      (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ 2 * Real.sqrt d * G_inf / ε)
        fun s _ ↦ (norm_restartZeroMeanStep_le (sync := sync) (x0 := x0) (α := α) (β₁ := β₁)
          (β₂ := β₂) (K₀ := K₀) (ξ := ξ) hN hε hG hg_meas hunbiased hbound t s ω).trans
          (mul_le_of_le_one_left (by positivity) (by
            rw [abs_of_nonneg (restartWeight_nonneg hβ₁0 hβ₁1.le K₀ s)]
            exact restartWeight_le_one hβ₁0 K₀ s))).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
    obtain ⟨hcr_int, hcr_zero⟩ := integral_inner_restartZeroMeanStep_eq_zero (sync := sync)
      (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (K₀ := K₀) hN hε hG hsmooth hg_meas hunbiased
      hbound hξ_meas hξ_indep hξ_ident t (by omega : 1 ≤ m + 1) hSm_fac (by positivity) hSm_bd
    obtain ⟨hzm_int, hzm_le⟩ := integral_norm_sq_restartZeroMeanStep_le (sync := sync) (x0 := x0)
      (α := α) (β₂ := β₂) (K₀ := K₀) hN hβ₁0 hβ₁1 hε hG hsmooth hg_meas hunbiased hvar hbound
      hξ_meas hξ_indep hξ_ident t (by omega : 1 ≤ m + 1)
    rw [show (fun ω ↦ ‖∑ s ∈ Finset.Icc 1 (m + 1),
          restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2) =
        fun ω ↦ (‖Zm1 ω‖ ^ 2 + ‖Sm ω‖ ^ 2) + 2 * ⟪Sm ω, Zm1 ω⟫ from funext fun ω ↦ by
      rw [hIcc, Finset.sum_insert (by simp [Finset.mem_Icc])]
      dsimp only [Sm, Zm1]; rw [norm_add_sq_real, real_inner_comm]; ring]
    refine ⟨integrable_fun_add (integrable_fun_add hzm_int ih_int) (hcr_int.const_mul 2), ?_⟩
    rw [integral_add (integrable_fun_add hzm_int ih_int) (hcr_int.const_mul 2),
      integral_add hzm_int ih_int, integral_const_mul, hcr_zero, mul_zero, add_zero,
      Nat.cast_add, Nat.cast_one, add_mul, one_mul]; linarith

/-- Explicit finite-`T` convergence bound for FedLALR with momentum restart (`mom = .restartZero`),
unified across both `sync = .average` and `sync = .maximize`, under step-size condition `0 < α`
and `4 * (K₀ : ℝ) * L * α ≤ ε`. -/
theorem restart_momentum_convergence_bound
    (hN : 0 < N) (hK₀ : 0 < K₀) {T : ℕ} (hT : 0 < T) (hα_pos : 0 < α)
    (hα_le : 4 * (K₀ : ℝ) * L * α ≤ ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P) ≤
      4 * G_inf * (globalObj f x0 - f_star) / ((1 - β₁) * α * (K₀ : ℝ) * (T : ℝ)) +
        8 * G_inf * L * (d : ℝ) * σ ^ 2 / ((1 - β₁) * ε ^ 2) * (α / (N : ℝ)) +
        4 * L ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 3 / ((1 - β₁) * ε ^ 3) * α ^ 2 +
        2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3) * (1 / (T : ℝ)) +
        L * (K₀ : ℝ) * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          ((1 - β₁) * ε ^ 6) * (α / (T : ℝ)) := by
  have hG_pos : 0 < G_inf := hε.trans_le hεG; have hG : 0 ≤ G_inf := hG_pos.le
  have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1; have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hL_nn : 0 ≤ L := (hasLipschitzGrad_globalObj hN hsmooth).nonneg
  have hgrad_bd := norm_ofLp_globalGrad_le hN hG hsmooth hg_meas hunbiased hbound
  set c_lhs : ℝ := α * (1 - β₁) / (4 * G_inf)
  set C_const : ℝ := (globalObj f x0 - f_star) +
    (T : ℝ) * (L ^ 2 * α ^ 3 * (K₀ : ℝ) ^ 3 * (d : ℝ) * G_inf ^ 2 / ε ^ 3) +
    α * (K₀ : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) +
    L * (α ^ 2 * (K₀ : ℝ) ^ 2 * G_inf ^ 2 / (4 * ε ^ 6) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2)
  let crossTerm : ℕ → ℕ → Ω → ℝ := fun t s ω ↦ (- α) *
    ⟪∇ (globalObj f) (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t).x,
      restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω⟫
  let martTerm : ℕ → Ω → ℝ := fun t ω ↦
    ‖∑ s ∈ Finset.Icc 1 K₀, restartZeroMeanStep sync x0 α β₁ β₂ ε K₀ f gradSample ξ t s ω‖ ^ 2
  have hpt_T : ∀ ω : Ω, c_lhs * (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
      ‖∇ (globalObj f) (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t k)‖ ^ 2) ≤
      C_const + (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Icc 1 K₀, crossTerm t s ω) +
        2 * L * α ^ 2 * ∑ t ∈ Finset.range T, martTerm t ω := fun ω ↦ by
    set g := realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)
    have hg : IsBoundedTrajectoryGrad g G_inf := isBoundedTrajectoryGrad_realizedGrad hbound (ξ ω)
    have hsum_rnd := Finset.sum_le_sum (s := Finset.range T) fun t _ ↦
      deterministic_round_descent_le (sync := sync) (x0 := x0) (f := f) (g := g)
        hN hsmooth hgrad_bd hα_pos hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg t
    dsimp only at hsum_rnd; rw [← Finset.mul_sum] at hsum_rnd
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum_rnd
    have htel : ∑ t ∈ Finset.range T,
        (globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x -
          globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).x) ≤
        globalObj f x0 - f_star := by
      have h1 := Finset.sum_range_sub
        (fun t ↦ globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x) T
      have h2 : ∑ t ∈ Finset.range T, (globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε
            (fun _ ↦ K₀) g (t + 1)).x - globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε
            (fun _ ↦ K₀) g t).x) = - ∑ t ∈ Finset.range T,
          (globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x -
            globalObj f (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g (t + 1)).x) := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [roundState_zero, initServerState_x] at h1
      linarith [hf_low (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g T).x]
    have hl1 := (mul_le_mul_of_nonneg_left (sum_range_norm_l1_restartStepVar_le (sync := sync)
      (x0 := x0) (g := g) hN hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg T) hG).trans_eq
      (by rw [abs_of_pos hα_pos]; ring :
        G_inf * (|α| * (K₀ : ℝ) * G_inf / (2 * ε ^ 3) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2)) =
          α * (K₀ : ℝ) * G_inf ^ 2 / (2 * ε ^ 3) * (d : ℝ) * (G_inf ^ 2 - ε ^ 2))
    have hl2 := mul_le_mul_of_nonneg_left (sum_range_norm_sq_restartStepVar_le (sync := sync)
      (x0 := x0) (α := α) (K₀ := K₀) (g := g) hN hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hg T) hL_nn
    have hc_eq : (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Icc 1 K₀, crossTerm t s ω) =
        (- α) * ∑ t ∈ Finset.range T, ∑ s ∈ Finset.Icc 1 K₀,
          ⟪∇ (globalObj f) (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).x,
            restartWeight β₁ K₀ s • ((1 / (N : ℝ)) • ∑ i : Fin N, hadamard (g t s i -
              ∇ (f i) (localX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t s i)) (vecInvSqrt
                (roundState .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) g t).vHat))⟫ := by
      simp_rw [crossTerm, restartZeroMeanStep, Finset.mul_sum]; rfl
    rw [hc_eq]; change _ ≤ _ + _ + 2 * L * α ^ 2 * ∑ t ∈ Finset.range T, martTerm t ω at hsum_rnd
    dsimp only [c_lhs, C_const] at hsum_rnd ⊢; linarith
  have hint_grad_sum : Integrable (fun ω ↦ ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
      ‖∇ (globalObj f) (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) (realizedGrad
        .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) t k)‖ ^ 2) P := by
    rw [show (fun ω ↦ ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀, ‖∇ (globalObj f) (barLocalX
        .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) (realizedGrad .restartZero sync x0 α β₁ β₂ ε
          (fun _ ↦ K₀) gradSample (ξ ω)) t k)‖ ^ 2) = fun ω ↦ ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) (realizedGrad
          .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω)) r)‖ ^ 2
      from funext fun ω ↦ (sum_Icc_norm_sq_globalGrad_flatXBar_eq hK₀ _ T).symm]
    exact (integrable_finset_sum_real P (Finset.Icc 1 (K₀ * T)) _ fun r _ ↦
      integrable_norm_sq_globalGrad_flatXBar hN hG hsmooth hg_meas hunbiased hbound hξ_meas r).1
  have hcross_all : ∀ t : ℕ, ∀ s ∈ Finset.Icc 1 K₀,
      Integrable (crossTerm t s) P ∧ (∫ ω, crossTerm t s ω ∂P) = 0 := fun t s hs ↦ by
    have hxt_fac := ((factorsThroughSamples_roundState_x (mom := .restartZero) (sync := sync)
      (x0 := x0) (α := α) (β₁ := β₁) (β₂ := β₂) (ε := ε) (K := fun _ ↦ K₀) hg_meas ξ t).comp
        (hasLipschitzGrad_globalObj hN hsmooth).continuous_grad.measurable).mono
      (pastSampleSet_mono_k (fun _ ↦ K₀) t (Nat.zero_le (s - 1)))
    have hxt_bd : ∀ ω : Ω, ‖∇ (globalObj f) (roundState .restartZero sync x0 α β₁ β₂ ε
        (fun _ ↦ K₀) (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample
          (ξ ω)) t).x‖ ≤ Real.sqrt d * G_inf := fun ω ↦ by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hG)]
      refine Real.sqrt_le_sqrt ?_; rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
      exact norm_sq_le_card_mul_sq ((norm_ofLp_le_iff hG).mp (hgrad_bd _))
    obtain ⟨hi, hz⟩ := integral_inner_restartZeroMeanStep_eq_zero (sync := sync) (x0 := x0)
      (α := α) (β₁ := β₁) (β₂ := β₂) (K₀ := K₀) hN hε hG hsmooth hg_meas hunbiased hbound hξ_meas
      hξ_indep hξ_ident t (Finset.mem_Icc.mp hs).1 hxt_fac (by positivity) hxt_bd
    exact ⟨hi.const_mul (- α), (integral_const_mul (- α) _).trans (by rw [hz, mul_zero])⟩
  obtain ⟨hint_cross_tot, hcross_tot_eq⟩ := integrable_finset_sum_real P (Finset.range T)
    (fun t ω ↦ ∑ s ∈ Finset.Icc 1 K₀, crossTerm t s ω) fun t _ ↦
      (integrable_finset_sum_real P (Finset.Icc 1 K₀) (crossTerm t)
        fun s hs ↦ (hcross_all t s hs).1).1
  have hcross_tot_zero :
      (∫ ω, (∑ t ∈ Finset.range T, ∑ s ∈ Finset.Icc 1 K₀, crossTerm t s ω) ∂P) = 0 := by
    rw [hcross_tot_eq]; refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [(integrable_finset_sum_real P (Finset.Icc 1 K₀) (crossTerm t)
      fun s hs ↦ (hcross_all t s hs).1).2]
    exact Finset.sum_eq_zero fun s hs ↦ (hcross_all t s hs).2
  have hmart_all := fun t ↦ integral_norm_sq_sum_restartZeroMeanStep_le (sync := sync) (x0 := x0)
    (α := α) (β₂ := β₂) (K₀ := K₀) hN hβ₁0 hβ₁1 hε hG hsmooth hg_meas hunbiased hvar hbound
    hξ_meas hξ_indep hξ_ident t K₀
  obtain ⟨hint_mart_tot, hmart_tot_eq⟩ := integrable_finset_sum_real P (Finset.range T) martTerm
    fun t _ ↦ (hmart_all t).1
  have hmart_tot_le : (∫ ω, (∑ t ∈ Finset.range T, martTerm t ω) ∂P) ≤
      (T : ℝ) * ((K₀ : ℝ) * ((d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2))) := by
    rw [hmart_tot_eq]; exact (Finset.sum_le_sum fun t _ ↦ (hmart_all t).2).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  have hint_rhs := integrable_fun_add (integrable_fun_add (integrable_const C_const) hint_cross_tot)
    (hint_mart_tot.const_mul (2 * L * α ^ 2))
  have hexp := integral_mono (hint_grad_sum.const_mul c_lhs) hint_rhs hpt_T
  rw [integral_const_mul, integral_add (integrable_fun_add (integrable_const C_const)
      hint_cross_tot) (hint_mart_tot.const_mul (2 * L * α ^ 2)),
    integral_add (integrable_const C_const) hint_cross_tot, integral_const, probReal_univ,
    one_smul, hcross_tot_zero, add_zero, integral_const_mul] at hexp
  have hexp2 : c_lhs * (∫ ω, (∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
      ‖∇ (globalObj f) (barLocalX .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
        (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
        t k)‖ ^ 2) ∂P) ≤ C_const + (2 * L * α ^ 2) *
          ((T : ℝ) * ((K₀ : ℝ) * ((d : ℝ) * σ ^ 2 / ((N : ℝ) * ε ^ 2)))) := by
    linarith [mul_le_mul_of_nonneg_left hmart_tot_le (show 0 ≤ 2 * L * α ^ 2 by positivity)]
  rw [integral_const_mul]
  refine ((mul_le_mul_of_nonneg_left hexp2 (by positivity :
      0 ≤ (4 * G_inf) / ((1 - β₁) * α * (K₀ : ℝ) * (T : ℝ)))).trans_eq' ?_).trans_eq ?_
  · dsimp only [c_lhs]; field_simp [hG_pos.ne', h1β.ne', hα_pos.ne', hK₀_pos.ne', hT_pos.ne']
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; dsimp only [C_const]
    field_simp [hG_pos.ne', h1β.ne', hα_pos.ne', hK₀_pos.ne', hT_pos.ne', hε.ne', hNpos.ne']; ring

/-- Flattened-trajectory (`flatXBar`) form of `restart_momentum_convergence_bound` over
`Finset.Icc 1 (K₀ * T)`. -/
theorem restart_momentum_convergence_bound_flatXBar
    (hN : 0 < N) (hK₀ : 0 < K₀) {T : ℕ} (hT : 0 < T) (hα_pos : 0 < α)
    (hα_le : 4 * (K₀ : ℝ) * L * α ≤ ε) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂)
    (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) :
    (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .restartZero sync x0 α β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          r)‖ ^ 2 ∂P) ≤
      4 * G_inf * (globalObj f x0 - f_star) / ((1 - β₁) * α * (K₀ : ℝ) * (T : ℝ)) +
        8 * G_inf * L * (d : ℝ) * σ ^ 2 / ((1 - β₁) * ε ^ 2) * (α / (N : ℝ)) +
        4 * L ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 3 / ((1 - β₁) * ε ^ 3) * α ^ 2 +
        2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3) * (1 / (T : ℝ)) +
        L * (K₀ : ℝ) * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
          ((1 - β₁) * ε ^ 6) * (α / (T : ℝ)) := by
  simp_rw [sum_Icc_norm_sq_globalGrad_flatXBar_eq hK₀ _ T]
  exact restart_momentum_convergence_bound hN hK₀ hT hα_pos hα_le hβ₁0 hβ₁1 hβ₂0 hβ₂1
    hε hεG hf_low hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident

end StochasticRoundDescent

/-! ### 4. Unconditional `O(1 / √(N K₀ T))` Linear Speedup and Non-Vacuous Witness -/

section LinearSpeedup
variable {d N : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Fin N → Measure Ξ} [∀ i, IsProbabilityMeasure (D i)]
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}

/-- Uniform-in-`(N, K₀, T)` linear speedup for FedLALR with momentum restart
(`mom = .restartZero`, `4-Analysis.tex:93-105`): `C > 0` depends only on
`(d, L, G_inf, σ, β₁, ε, Δ₀)` and is explicitly independent of `N`, `K₀`, and `T`. -/
theorem restart_momentum_linear_speedup_uniform
    {d : ℕ} {L G_inf σ β₁ β₂ ε Δ₀ : ℝ} (hL : 0 < L) (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1)
    (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf) (hΔ₀ : 0 ≤ Δ₀) :
    ∃ C > (0 : ℝ), ∀ {N K₀ : ℕ} {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
      {P : Measure Ω} [IsProbabilityMeasure P] {D : Fin N → Measure Ξ}
      [∀ i, IsProbabilityMeasure (D i)] {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
      {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)} {α : ℕ → ℝ} {f_star : ℝ}
      {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
      {ξ : Ω → ℕ → ℕ → Fin N → Ξ}, 0 < N → 0 < K₀ → (∀ x, f_star ≤ globalObj f x) →
      globalObj f x0 - f_star ≤ Δ₀ → (∀ i, TauCeti.HasLipschitzGrad L (f i) (∇ (f i))) →
      (∀ i, Measurable (Function.uncurry (gradSample i))) →
      (∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x) →
      (∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2) →
      (∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf) →
      (∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) →
      ProbabilityTheory.iIndepFun (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P →
      (∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i) →
      (∀ T, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) →
      ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
        (∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
            ‖∇ (globalObj f) (barLocalX .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
              (realizedGrad .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
                gradSample (ξ ω)) t k)‖ ^ 2 ∂P) ≤
          C / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) := by
  have hG_pos : 0 < G_inf := hε.trans_le hεG; have h1β : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  let C : ℝ :=
    4 * G_inf * Δ₀ / (1 - β₁) + 8 * G_inf * L * (d : ℝ) * σ ^ 2 / ((1 - β₁) * ε ^ 2) + 1
  refine ⟨C, by positivity, fun {N K₀ Ω Ξ _ _ P _ D _ f sync x0 α f_star gradSample ξ} hN hK₀
      hf_low hΔ hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hK₀_pos : (0 : ℝ) < K₀ := Nat.cast_pos.mpr hK₀
  set B_min : ℝ := min (3 * ε / (20 * L)) (ε / (4 * (K₀ : ℝ) * L))
  have hB_pos : 0 < B_min := lt_min (by positivity) (by positivity)
  set C₁ : ℝ := 4 * G_inf * (globalObj f x0 - f_star) / (1 - β₁) +
    8 * G_inf * L * (d : ℝ) * σ ^ 2 / ((1 - β₁) * ε ^ 2)
  let R : ℕ → ℝ := fun T ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T,
    ∑ k ∈ Finset.Icc 1 K₀, ‖∇ (globalObj f) (barLocalX .restartZero sync x0 (α T) β₁ β₂ ε
      (fun _ ↦ K₀) (realizedGrad .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample
        (ξ ω)) t k)‖ ^ 2 ∂P
  have hev := const_bound_eventually_le_inv_sqrt hN hK₀ (R := R) (C₁ := C₁)
    (C₂ := 4 * L ^ 2 * (K₀ : ℝ) ^ 2 * (d : ℝ) * G_inf ^ 3 / ((1 - β₁) * ε ^ 3))
    (C₃ := 2 * (K₀ : ℝ) * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) / ((1 - β₁) * ε ^ 3))
    (C₄ := L * (K₀ : ℝ) ^ 2 * G_inf ^ 3 * (d : ℝ) * (G_inf ^ 2 - ε ^ 2) ^ 2 /
      ((N : ℝ) * (1 - β₁) * ε ^ 6))
    (eventually_atTop.mpr ⟨max 1 ⌈(N : ℝ) / ((K₀ : ℝ) * B_min ^ 2)⌉₊, fun T hT ↦ ?_⟩) zero_lt_one
  · rcases eventually_atTop.mp hev with ⟨T₀, hT₀⟩
    have hC1_le : C₁ + 1 ≤ C := by dsimp only [C₁, C]; gcongr
    exact ⟨T₀, fun T hT ↦ (hT₀ T hT).trans (div_le_div_of_nonneg_right hC1_le (Real.sqrt_nonneg _))⟩
  · have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hT)
    have hquot_le : (N : ℝ) / ((K₀ : ℝ) * (T : ℝ)) ≤ B_min ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 := (div_le_iff₀ (by positivity : 0 < (K₀ : ℝ) * B_min ^ 2)).mp
        ((Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right 1 _).trans hT)))
      linarith [show (T : ℝ) * ((K₀ : ℝ) * B_min ^ 2) = B_min ^ 2 * ((K₀ : ℝ) * (T : ℝ)) by ring]
    have hsqrt_le := (Real.sqrt_le_sqrt hquot_le).trans_eq (Real.sqrt_sq hB_pos.le)
    have hα_eq : α T = Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) := by
      rw [hα T]; exact min_eq_left (hsqrt_le.trans (min_le_left _ _))
    have hα_pos : 0 < α T := by rw [hα_eq]; exact Real.sqrt_pos.mpr (by positivity)
    have hα_step : 4 * (K₀ : ℝ) * L * (α T) ≤ ε := by
      linarith [(le_div_iff₀ (by positivity : 0 < 4 * (K₀ : ℝ) * L)).mp
        (hα_eq.le.trans (hsqrt_le.trans (min_le_right _ _)))]
    refine (restart_momentum_convergence_bound hN hK₀ hT_pos hα_pos hα_step hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
      hεG hf_low hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident).trans_eq ?_
    set sN := Real.sqrt (N : ℝ); set sKT := Real.sqrt ((K₀ : ℝ) * (T : ℝ))
    have hsN_pos : 0 < sN := Real.sqrt_pos.mpr hN_pos
    have hsKT_pos : 0 < sKT := Real.sqrt_pos.mpr (by positivity)
    have hrpow : ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) ^ (3 / 2 : ℝ) =
        ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ))) * (sN / sKT) := by
      rw [show (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add (by positivity),
        Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_div hN_pos.le]
    rw [show Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ)) = sN * sKT by
        rw [mul_assoc, Real.sqrt_mul hN_pos.le], hrpow,
      show (α T) ^ 2 = (N : ℝ) / ((K₀ : ℝ) * (T : ℝ)) by rw [hα_eq, Real.sq_sqrt (by positivity)],
      show α T = sN / sKT by rw [hα_eq, Real.sqrt_div hN_pos.le], ← Real.sq_sqrt hN_pos.le,
      show (T : ℝ) = sKT ^ 2 / (K₀ : ℝ) by
        field_simp [hK₀_pos.ne']; rw [Real.sq_sqrt (by positivity)]; ring]
    dsimp only [C₁, sN]; field_simp [hsN_pos.ne', hsKT_pos.ne', hK₀_pos.ne', h1β.ne', hε.ne']

/-- Unconditional `O(1 / √(N K₀ T))` linear speedup for FedLALR with momentum restart
(`mom = .restartZero`) under `α T = min (√(N / (K₀ T))) (3 ε / (20 L))`, unified across both
`sync = .average` and `sync = .maximize`. -/
theorem restart_momentum_linear_speedup
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj f) (barLocalX .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          t k)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  obtain ⟨C, _, hU⟩ := restart_momentum_linear_speedup_uniform (d := d) hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε
    hεG (sub_nonneg.mpr (hf_low x0))
  obtain ⟨T₀, hT₀⟩ := hU hN hK₀ hf_low le_rfl hsmooth hg_meas hunbiased hvar hbound hξ_meas
    hξ_indep hξ_ident hα
  refine isBigO_iff.mpr ⟨C, eventually_atTop.mpr ⟨T₀, fun T hT ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    Real.norm_of_nonneg (by positivity)]
  exact (hT₀ T hT).trans_eq (mul_one_div _ _).symm

/-- Flattened-trajectory (`flatXBar`) form of `restart_momentum_linear_speedup` over
`Finset.Icc 1 (K₀ * T)`. -/
theorem restart_momentum_linear_speedup_flatXBar
    {sync : SecondMomentSync} {x0 : EuclideanSpace ℝ (Fin d)}
    {α : ℕ → ℝ} {β₁ β₂ ε L G_inf σ f_star : ℝ} {K₀ : ℕ}
    {gradSample : Fin N → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : Ω → ℕ → ℕ → Fin N → Ξ} (hN : 0 < N) (hK₀ : 0 < K₀) (hL : 0 < L)
    (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hε : 0 < ε) (hεG : ε ≤ G_inf)
    (hf_low : ∀ x : EuclideanSpace ℝ (Fin d), f_star ≤ globalObj f x)
    (hsmooth : ∀ i : Fin N, TauCeti.HasLipschitzGrad L (f i) (∇ (f i)))
    (hg_meas : ∀ i : Fin N, Measurable (Function.uncurry (gradSample i)))
    (hunbiased : ∀ i x, (∫ s, gradSample i x s ∂(D i)) = ∇ (f i) x)
    (hvar : ∀ i x, (∫ s, ‖gradSample i x s - ∇ (f i) x‖ ^ 2 ∂(D i)) ≤ σ ^ 2)
    (hbound : ∀ i x s, ‖(gradSample i x s).ofLp‖ ≤ G_inf)
    (hξ_meas : ∀ t k i, Measurable (fun ω ↦ ξ ω t k i)) (hξ_indep : ProbabilityTheory.iIndepFun
      (fun p : ℕ × ℕ × Fin N ↦ fun ω ↦ ξ ω p.1 p.2.1 p.2.2) P)
    (hξ_ident : ∀ t k i, P.map (fun ω ↦ ξ ω t k i) = D i)
    (hα : ∀ T : ℕ, α T = min (Real.sqrt ((N : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * ε / (20 * L))) :
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ r ∈ Finset.Icc 1 (K₀ * T),
        ‖∇ (globalObj f) (flatXBar .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀)
          (realizedGrad .restartZero sync x0 (α T) β₁ β₂ ε (fun _ ↦ K₀) gradSample (ξ ω))
          r)‖ ^ 2 ∂P)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((N : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  simp_rw [sum_Icc_norm_sq_globalGrad_flatXBar_eq hK₀ _]
  exact restart_momentum_linear_speedup hN hK₀ hL hβ₁0 hβ₁1 hβ₂0 hβ₂1 hε hεG hf_low
    hsmooth hg_meas hunbiased hvar hbound hξ_meas hξ_indep hξ_ident hα

end LinearSpeedup

/-- Non-vacuous concrete instantiation of `restart_momentum_linear_speedup` on the multi-client
(`N = 2`), multi-dimensional (`d = 2`), smooth non-convex heterogeneous federated problem
`witnessObj` with positive-variance unbiased stochastic gradients `witnessGradSample` on
`witnessMeasure` and local period `K₀ > 0`. -/
theorem witness_restart_momentum_linear_speedup
    (sync : SecondMomentSync) (x0 : EuclideanSpace ℝ (Fin 2)) {K₀ : ℕ} (hK₀ : 0 < K₀) :
    let α : ℕ → ℝ := fun T ↦
      min (Real.sqrt ((2 : ℝ) / ((K₀ : ℝ) * (T : ℝ)))) (3 * (1 / 4 : ℝ) / (20 * (1 / 4 : ℝ)))
    (fun T : ℕ ↦ ∫ ω, (1 / ((K₀ : ℝ) * (T : ℝ))) * ∑ t ∈ Finset.range T, ∑ k ∈ Finset.Icc 1 K₀,
        ‖∇ (globalObj witnessObj)
          (barLocalX .restartZero sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) (fun _ ↦ K₀)
            (realizedGrad .restartZero sync x0 (α T) (1 / 2) (1 / 2) (1 / 4) (fun _ ↦ K₀)
              witnessGradSample (witnessStream ω)) t k)‖ ^ 2 ∂witnessMeasure)
      =O[Filter.atTop] (fun T : ℕ ↦ 1 / Real.sqrt ((2 : ℝ) * (K₀ : ℝ) * (T : ℝ))) := by
  intro α; simpa only [Nat.cast_ofNat] using
    restart_momentum_linear_speedup (N := 2) (d := 2) (f_star := 0) (by decide) hK₀ (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      witnessObj_globalObj_nonneg hasLipschitzGrad_witnessObj measurable_witnessGradSample
      integral_witnessGradSample (fun i x ↦ (variance_witnessGradSample_le_and_ne_zero i x).1)
      norm_ofLp_witnessGradSample_le measurable_witnessStream iIndepFun_witnessStream
      map_witnessStream (fun _ ↦ rfl)

end Papers.arxiv_2309_09719

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
S. Emre Tuna, "Synchronization via impulsive deadbeat coupling", arXiv:2308.10237 (v1),
https://arxiv.org/abs/2308.10237. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2308_10237.Deadbeat
public import Papers.arxiv_2308_10237.ImpulsiveDynamics
public import Papers.arxiv_2308_10237.Laplacian

import PaperLib.Analysis.Matrix.HenriciPerturbation
import PaperLib.Analysis.Matrix.SchurTriangular
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Synchronization via Impulsive Deadbeat Coupling: Main Theorems

This module formalizes the main synchronization theorems of S. Emre Tuna,
*"Synchronization via impulsive deadbeat coupling"* (`arXiv:2308.10237v1`):

1. **Limiting infinite-coupling (`μ = ∞`) finite-time deadbeat synchronization**: the limiting
   one-period propagator `infiniteCouplingPropagator`, its exact closed-form powers
   `infiniteCouplingPropagator_pow`, consensus at step `n` under the deadbeat constraint
   `((1 - B * K) * exp (T • A)) ^ n = 0` (`infiniteCouplingPropagator_pow_n_agentState_eq`),
   continuous-time trajectory synchronization for all `t > n * T` and `t ≥ n * T`
   (`infiniteCouplingTrajectory_agentState_eq_of_gt`,
   `infiniteCouplingTrajectory_agentState_eq_of_ge`), and the `μ → ∞` convergence of finite-`μ`
   propagators and post-`nT` agent differences (`tendsto_finiteCouplingPropagator_atTop`,
   `tendsto_agentState_sub_atTop_of_gt_n_mul_period`).
2. **Time-varying communication topology deadbeat synchronization**: algebraic decomposition
   of the rank-one consensus propagator `rankOneConsensusPropagator_eq_add_kronecker`,
   pairwise error evolution `agentState_rankOneConsensusPropagator_mulVec_sub`, and exact
   `n`-step consensus under arbitrary time-varying spanning-tree Laplacians
   (`timeVaryingInfiniteCouplingState_agentState_eq_of_ge`).
3. **Asymptotic synchronization above the logarithmic Schur perturbation threshold**:
   spectral-radius power decay for complex matrices with spectrum in the open unit disc,
   block-triangular Kronecker spectral localization, the general Laplacian threshold theorem
   `isSynchronousNetwork_of_laplacian_mu_gt_log_bound`, the directed spanning-tree out-Laplacian
   main theorem `isSynchronousNetwork_of_mu_gt_log_bound`, its normalized deadbeat gain
   specialization `isSynchronousNetwork_normalizedDeadbeatGain_of_mu_gt_log_bound`, the `q ≤ 1`
   case `isSynchronousNetwork_of_le_one`, and the coupled harmonic oscillator benchmark
   `harmonicOscillator_isSynchronousNetwork`.

## Main declarations

- `infiniteCouplingPropagator`, `infiniteCouplingPropagator_def`, `infiniteCouplingPropagator_pow`,
  `infiniteCouplingPropagator_pow_n_agentState_eq`, `infiniteCouplingTrajectory`,
  `infiniteCouplingTrajectory_def`, `infiniteCouplingTrajectory_of_mem_Ico`,
  `infiniteCouplingTrajectory_agentState_eq_of_ge`,
  `infiniteCouplingTrajectory_agentState_eq_of_gt`,
  `outLaplacian_infiniteCouplingTrajectory_agentState_eq_of_gt`,
  `tendsto_finiteCouplingPropagator_atTop`, `tendsto_agentState_sub_atTop_of_gt_n_mul_period`.
- `rankOneConsensusPropagator`, `rankOneConsensusPropagator_def`,
  `rankOneConsensusPropagator_eq_add_kronecker`, `agentState_rankOneConsensusPropagator_mulVec_sub`,
  `timeVaryingInfiniteCouplingState`, `timeVaryingInfiniteCouplingState_zero`,
  `timeVaryingInfiniteCouplingState_succ`, `timeVaryingInfiniteCouplingState_agentState_sub_eq_pow`,
  `timeVaryingInfiniteCouplingState_agentState_eq_of_ge`.
- `isSynchronousNetwork_of_laplacian_mu_gt_log_bound`, `isSynchronousNetwork_of_mu_gt_log_bound`,
  `isSynchronousNetwork_normalizedDeadbeatGain_of_mu_gt_log_bound`,
  `isSynchronousNetwork_of_le_one`, `harmonicOscillator_isSynchronousNetwork`.

## Source correspondence

Corresponds to `arXiv:2308.10237v1` (`oblique.tex`):
- Section 1 (`sec:intro`, lines 76–79): `harmonicOscillator_isSynchronousNetwork`.
- Section 4, `\label{thm:adumbration}` and `\eqref{eqn:TVG}` (lines 416–448):
  `infiniteCouplingPropagator`, `infiniteCouplingPropagator_pow`,
  `infiniteCouplingPropagator_pow_n_agentState_eq`, `infiniteCouplingTrajectory`,
  `infiniteCouplingTrajectory_agentState_eq_of_ge`,
  `infiniteCouplingTrajectory_agentState_eq_of_gt`,
  `outLaplacian_infiniteCouplingTrajectory_agentState_eq_of_gt`,
  `tendsto_finiteCouplingPropagator_atTop`, `tendsto_agentState_sub_atTop_of_gt_n_mul_period`.
- Section 4, time-varying Laplacian observation (lines 451–491):
  `rankOneConsensusPropagator`, `rankOneConsensusPropagator_eq_add_kronecker`,
  `agentState_rankOneConsensusPropagator_mulVec_sub`, `timeVaryingInfiniteCouplingState`,
  `timeVaryingInfiniteCouplingState_agentState_sub_eq_pow`,
  `timeVaryingInfiniteCouplingState_agentState_eq_of_ge`.
- Section 4, `\eqref{eqn:mu}`, `\eqref{eqn:ksi}` (lines 402–411, 494–571):
  `isSynchronousNetwork_of_laplacian_mu_gt_log_bound`, `isSynchronousNetwork_of_mu_gt_log_bound`,
  `isSynchronousNetwork_normalizedDeadbeatGain_of_mu_gt_log_bound`,
  `isSynchronousNetwork_of_le_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10237

open Filter Matrix
open scoped Kronecker Topology

/-! ### 1. Limiting `μ = ∞` Finite-Time Deadbeat Synchronization -/

section InfiniteCoupling

/-- The limiting one-period discrete propagator as `μ → ∞`:
`(1 ℓᵀ) ⊗ₖ exp (T • A) + (1 - 1 ℓᵀ) ⊗ₖ ((1 - B * K) * exp (T • A))`, where `ℓ = laplacianLeftVec Γ`.
-/
noncomputable def infiniteCouplingPropagator {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (T : ℝ) :
    Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
  Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ) ⊗ₖ NormedSpace.exp (T • A) +
    (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ)) ⊗ₖ
      ((1 - B * K) * NormedSpace.exp (T • A))

/-- Definitional unfolding of `infiniteCouplingPropagator`. -/
theorem infiniteCouplingPropagator_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (T : ℝ) :
    infiniteCouplingPropagator A B K Γ T =
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ) ⊗ₖ NormedSpace.exp (T • A) +
        (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ)) ⊗ₖ
          ((1 - B * K) * NormedSpace.exp (T • A)) :=
  rfl

private lemma vecMulVec_one_idem {q : ℕ} {ℓ : Fin q → ℝ}
    (hℓ : dotProduct ℓ (fun _ : Fin q ↦ (1 : ℝ)) = 1) :
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ *
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ =
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ := by
  have hsum : ∑ k : Fin q, ℓ k = 1 := by simpa [dotProduct, mul_one] using hℓ
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.vecMulVec_apply, one_mul, ← Finset.sum_mul, hsum]

private lemma vecMulVec_one_mul_one_sub {q : ℕ} {ℓ : Fin q → ℝ}
    (hℓ : dotProduct ℓ (fun _ : Fin q ↦ (1 : ℝ)) = 1) :
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ *
      (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) = 0 := by
  rw [Matrix.mul_sub, Matrix.mul_one, vecMulVec_one_idem hℓ, sub_self]

private lemma one_sub_mul_vecMulVec_one {q : ℕ} {ℓ : Fin q → ℝ}
    (hℓ : dotProduct ℓ (fun _ : Fin q ↦ (1 : ℝ)) = 1) :
    (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) *
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, vecMulVec_one_idem hℓ, sub_self]

private lemma one_sub_vecMulVec_one_idem {q : ℕ} {ℓ : Fin q → ℝ}
    (hℓ : dotProduct ℓ (fun _ : Fin q ↦ (1 : ℝ)) = 1) :
    (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) *
      (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) =
    1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    vecMulVec_one_idem hℓ, sub_self, sub_zero]

/-- Exact closed-form `k`-th power (`1 ≤ k`) of `infiniteCouplingPropagator` when `ℓᵀ 1 = 1`:
`P_∞ ^ k = (1 ℓᵀ) ⊗ₖ (exp (T • A) ^ k) + (1 - 1 ℓᵀ) ⊗ₖ (((1 - B * K) * exp (T • A)) ^ k)`. -/
theorem infiniteCouplingPropagator_pow {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    {Γ : Matrix (Fin q) (Fin q) ℝ} (T : ℝ)
    (hℓ : dotProduct (laplacianLeftVec Γ) (fun _ : Fin q ↦ (1 : ℝ)) = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    infiniteCouplingPropagator A B K Γ T ^ k =
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ) ⊗ₖ
        (NormedSpace.exp (T • A) ^ k) +
      (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ)) ⊗ₖ
        (((1 - B * K) * NormedSpace.exp (T • A)) ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  let Pproj : Matrix (Fin q) (Fin q) ℝ :=
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) (laplacianLeftVec Γ)
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  let M : Matrix (Fin n) (Fin n) ℝ := (1 - B * K) * NormedSpace.exp (T • A)
  induction m with
  | zero => simp [infiniteCouplingPropagator_def]
  | succ m ih =>
    rw [pow_succ, ih (Nat.le_add_left 1 m)]
    change (Pproj ⊗ₖ (F ^ (m + 1)) + (1 - Pproj) ⊗ₖ (M ^ (m + 1))) *
      (Pproj ⊗ₖ F + (1 - Pproj) ⊗ₖ M) =
      Pproj ⊗ₖ (F ^ (m + 1 + 1)) + (1 - Pproj) ⊗ₖ (M ^ (m + 1 + 1))
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      vecMulVec_one_idem hℓ, vecMulVec_one_mul_one_sub hℓ, one_sub_mul_vecMulVec_one hℓ,
      one_sub_vecMulVec_one_idem hℓ, zero_kronecker, zero_kronecker, add_zero, zero_add,
      ← pow_succ, ← pow_succ]

/-- Under the deadbeat condition `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`) and `ℓᵀ 1 = 1`,
the `n`-th iterate of `infiniteCouplingPropagator` drives all agents to the exact same state. -/
theorem infiniteCouplingPropagator_pow_n_agentState_eq {q n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (T : ℝ)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (hℓ : dotProduct (laplacianLeftVec Γ) (fun _ : Fin q ↦ (1 : ℝ)) = 1)
    (x₀ : Fin q × Fin n → ℝ) (i j : Fin q) :
    agentState ((infiniteCouplingPropagator A B K Γ T ^ n) *ᵥ x₀) i =
      agentState ((infiniteCouplingPropagator A B K Γ T ^ n) *ᵥ x₀) j := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  rw [infiniteCouplingPropagator_pow A B K T hℓ hn, hdeadbeat, kronecker_zero, add_zero]
  ext α
  simp only [agentState_def, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.vecMulVec_apply, one_mul, Fintype.sum_prod_type]

/-- Canonical continuous-time trajectory in the limiting `μ = ∞` regime: free evolution
`exp ((t - k T) • (1 ⊗ₖ A))` on each interval `[k T, (k + 1) T)` with discrete consensus jumps
`infiniteCouplingPropagator` at `t = k T`. -/
noncomputable def infiniteCouplingTrajectory {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (T : ℝ) (x₀ : Fin q × Fin n → ℝ) (t : ℝ) :
    Fin q × Fin n → ℝ :=
  let k : ℕ := ⌊t / T⌋₊
  NormedSpace.exp ((t - (k : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
    ((infiniteCouplingPropagator A B K Γ T ^ k) *ᵥ x₀)

/-- Definitional unfolding of `infiniteCouplingTrajectory`. -/
theorem infiniteCouplingTrajectory_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) (T : ℝ) (x₀ : Fin q × Fin n → ℝ) (t : ℝ) :
    infiniteCouplingTrajectory A B K Γ T x₀ t =
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
        ((infiniteCouplingPropagator A B K Γ T ^ ⌊t / T⌋₊) *ᵥ x₀) :=
  rfl

/-- Evaluation of `infiniteCouplingTrajectory` on `[k T, (k + 1) T)` for `0 < T`. -/
theorem infiniteCouplingTrajectory_of_mem_Ico {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ)
    (Γ : Matrix (Fin q) (Fin q) ℝ) {T : ℝ} (hT : 0 < T)
    (x₀ : Fin q × Fin n → ℝ) {k : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ico ((k : ℝ) * T) (((k + 1 : ℕ) : ℝ) * T)) :
    infiniteCouplingTrajectory A B K Γ T x₀ t =
      NormedSpace.exp ((t - (k : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
        ((infiniteCouplingPropagator A B K Γ T ^ k) *ᵥ x₀) := by
  have hk_floor : ⌊t / T⌋₊ = k := by
    refine Nat.floor_eq_iff (div_nonneg (le_trans (by positivity) ht.1) hT.le) |>.mpr ?_
    refine ⟨(le_div_iff₀ hT).mpr ht.1, ?_⟩
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mpr ht.2
  simp only [infiniteCouplingTrajectory_def, hk_floor]

private lemma exp_one_kronecker_real {q n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    NormedSpace.exp ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ M) =
      (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ NormedSpace.exp M := by
  have hid := exp_neg_smul_kronecker_mul_exp_one_kronecker_of_idempotent
    (0 : Matrix (Fin q) (Fin q) ℝ) (Matrix.one_mul (1 : Matrix (Fin n) (Fin n) ℝ)) M 0 1
  simp only [neg_zero, zero_smul, zero_kronecker, NormedSpace.exp_zero, Matrix.one_mul,
    sub_self, add_zero, one_smul] at hid
  exact hid

/-- **Theorem 2 (`μ = ∞` exact deadbeat synchronization on `t ≥ n T`)**: under the deadbeat
condition `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`, `0 < T`) and `ℓᵀ 1 = 1`, the limiting
`μ = ∞` trajectory satisfies `x_i(t) = x_j(t)` for all `(i, j)` and all `t ≥ n T`. -/
theorem infiniteCouplingTrajectory_agentState_eq_of_ge {q n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {T : ℝ} (hT : 0 < T)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (hℓ : dotProduct (laplacianLeftVec Γ) (fun _ : Fin q ↦ (1 : ℝ)) = 1)
    (x₀ : Fin q × Fin n → ℝ) {t : ℝ} (ht : (n : ℝ) * T ≤ t) (i j : Fin q) :
    agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) i =
      agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) j := by
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht
  have hn_le : n ≤ ⌊t / T⌋₊ := Nat.le_floor ((le_div_iff₀ hT).mpr ht)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn_le
  have hk_mem : t ∈ Set.Ico ((⌊t / T⌋₊ : ℝ) * T) (((⌊t / T⌋₊ + 1 : ℕ) : ℝ) * T) := by
    refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht_nonneg hT.le)), ?_⟩
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  rw [infiniteCouplingTrajectory_of_mem_Ico A B K Γ hT x₀ hk_mem]
  have hexp_kron :
      NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) =
        (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • A) := by
    rw [← kronecker_smul, exp_one_kronecker_real]
  rw [hexp_kron, agentState_one_kronecker_mulVec, agentState_one_kronecker_mulVec]
  congr 1
  rw [hd, pow_add, ← Matrix.mulVec_mulVec]
  exact infiniteCouplingPropagator_pow_n_agentState_eq T hdeadbeat hℓ
    ((infiniteCouplingPropagator A B K Γ T ^ d) *ᵥ x₀) i j

/-- **Theorem 2 (`μ = ∞` exact deadbeat synchronization on `t > n T`)**: under the deadbeat
condition `((1 - B * K) * exp (T • A)) ^ n = 0` (`n ≥ 1`, `0 < T`) and `ℓᵀ 1 = 1`, the limiting
`μ = ∞` trajectory satisfies `x_i(t) = x_j(t)` for all `(i, j)` and all `t > n T`. -/
theorem infiniteCouplingTrajectory_agentState_eq_of_gt {q n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {T : ℝ} (hT : 0 < T)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (hℓ : dotProduct (laplacianLeftVec Γ) (fun _ : Fin q ↦ (1 : ℝ)) = 1)
    (x₀ : Fin q × Fin n → ℝ) {t : ℝ} (ht : (n : ℝ) * T < t) (i j : Fin q) :
    agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) i =
      agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) j :=
  infiniteCouplingTrajectory_agentState_eq_of_ge hT hdeadbeat hℓ x₀ ht.le i j

/-- **Theorem 2 specialized to a spanning-tree out-Laplacian `γ.outLaplacian` (`t > n T`)**. -/
theorem outLaplacian_infiniteCouplingTrajectory_agentState_eq_of_gt {q n : ℕ} [NeZero q] [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {γ : Matrix (Fin q) (Fin q) ℝ} {T : ℝ} (hT : 0 < T)
    (hγ : γ.IsNonnegWeightMatrix) (htree : HasDirectedSpanningTree γ)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (x₀ : Fin q × Fin n → ℝ) {t : ℝ} (ht : (n : ℝ) * T < t) (i j : Fin q) :
    agentState (infiniteCouplingTrajectory A B K γ.outLaplacian T x₀ t) i =
      agentState (infiniteCouplingTrajectory A B K γ.outLaplacian T x₀ t) j :=
  infiniteCouplingTrajectory_agentState_eq_of_gt hT hdeadbeat
    (laplacianLeftVec_outLaplacian_dotProduct_one hγ htree) x₀ ht i j

/-- Convergence of the finite-`μ` discrete one-period propagator to `infiniteCouplingPropagator`
as `μ → +∞`. -/
theorem tendsto_finiteCouplingPropagator_atTop {q n : ℕ} [NeZero q] [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} (T : ℝ)
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0) :
    Tendsto (fun μ : ℝ ↦
      NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)))
      atTop (nhds (infiniteCouplingPropagator A B K Γ T)) := by
  have hexpΓ := tendsto_exp_neg_smul_laplacian hone hmult hpos
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  let M : Matrix (Fin n) (Fin n) ℝ := (1 - B * K) * NormedSpace.exp (T • A)
  have hcont1 : Continuous (fun E : Matrix (Fin q) (Fin q) ℝ ↦ E ⊗ₖ F) := by
    refine continuous_pi fun p ↦ continuous_pi fun r ↦ ?_
    change Continuous (fun E : Matrix (Fin q) (Fin q) ℝ ↦ E p.1 r.1 * F p.2 r.2)
    exact (continuous_apply_apply p.1 r.1).mul continuous_const
  have hcont2 : Continuous (fun E : Matrix (Fin q) (Fin q) ℝ ↦ (1 - E) ⊗ₖ M) := by
    refine continuous_pi fun p ↦ continuous_pi fun r ↦ ?_
    change Continuous (fun E : Matrix (Fin q) (Fin q) ℝ ↦ ((1 - E) p.1 r.1) * M p.2 r.2)
    exact (continuous_const.sub (continuous_apply_apply p.1 r.1)).mul continuous_const
  have hlim : Tendsto (fun μ : ℝ ↦
      NormedSpace.exp ((-μ) • Γ) ⊗ₖ F + (1 - NormedSpace.exp ((-μ) • Γ)) ⊗ₖ M)
      atTop (nhds (infiniteCouplingPropagator A B K Γ T)) :=
    (hcont1.tendsto _ |>.comp hexpΓ).add (hcont2.tendsto _ |>.comp hexpΓ)
  refine hlim.congr fun μ ↦ ?_
  exact (exp_neg_smul_kronecker_mul_exp_one_kronecker Γ μ T hdeadbeat).symm

private lemma continuous_finset_sum_helper {α ι M : Type*} [TopologicalSpace α]
    [AddCommMonoid M] [TopologicalSpace M] [ContinuousAdd M]
    (s : Finset ι) {f : ι → α → M} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a : α ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simp only [Finset.sum_insert hi]
    exact h1.add h2

/-- Asymptotic `μ → +∞` limit of Theorem 2 on finite-`μ` trajectories: for any fixed `t > n T`,
the pairwise agent difference `x_{μ, i}(t) - x_{μ, j}(t)` converges to `0` as `μ → +∞`. -/
theorem tendsto_agentState_sub_atTop_of_gt_n_mul_period {q n : ℕ} [NeZero q] [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {T : ℝ} (hT : 0 < T)
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (x₀ : Fin q × Fin n → ℝ) {t : ℝ} (ht : (n : ℝ) * T < t) (i j : Fin q) :
    Tendsto (fun μ : ℝ ↦
      agentState (impulsiveNetworkTrajectory A B K Γ μ T x₀ t) i -
        agentState (impulsiveNetworkTrajectory A B K Γ μ T x₀ t) j)
      atTop (nhds 0) := by
  have ht_nonneg : 0 ≤ t := le_trans (by positivity) ht.le
  have hk_mem : t ∈ Set.Ico ((⌊t / T⌋₊ : ℝ) * T) (((⌊t / T⌋₊ + 1 : ℕ) : ℝ) * T) := by
    refine ⟨(le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg ht_nonneg hT.le)), ?_⟩
    simpa [Nat.cast_add] using (div_lt_iff₀ hT).mp (Nat.lt_floor_add_one (t / T))
  have hprop := tendsto_finiteCouplingPropagator_atTop T hone hmult hpos hdeadbeat
  have hpow : Tendsto (fun μ : ℝ ↦
      (NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
        NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))) ^ ⌊t / T⌋₊)
      atTop (nhds (infiniteCouplingPropagator A B K Γ T ^ ⌊t / T⌋₊)) :=
    hprop.pow ⌊t / T⌋₊
  have htraj_lim : Tendsto (fun μ : ℝ ↦ impulsiveNetworkTrajectory A B K Γ μ T x₀ t)
      atTop (nhds (infiniteCouplingTrajectory A B K Γ T x₀ t)) := by
    have hcont_mul : Continuous (fun Q : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ ↦
        NormedSpace.exp ((t - (⌊t / T⌋₊ : ℝ) * T) • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A)) *ᵥ
          (Q *ᵥ x₀)) := by
      refine continuous_pi fun p ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finset_sum_helper Finset.univ fun p' _ ↦ continuous_const.mul ?_
      refine continuous_finset_sum_helper Finset.univ fun p'' _ ↦ ?_
      exact (continuous_apply_apply p' p'').mul continuous_const
    have hlim := (hcont_mul.tendsto _).comp hpow
    refine hlim.congr fun μ ↦ ?_
    dsimp only [Function.comp_def]
    rw [impulsiveNetworkTrajectory_of_mem_Ico A B K Γ μ hT x₀ hk_mem]
  have hcont_diff : Continuous (fun x : Fin q × Fin n → ℝ ↦ agentState x i - agentState x j) :=
    (continuous_pi fun α ↦ continuous_apply (i, α)).sub
      (continuous_pi fun α ↦ continuous_apply (j, α))
  have hdiff_lim := (hcont_diff.tendsto _).comp htraj_lim
  have heq_inf : agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) i -
      agentState (infiniteCouplingTrajectory A B K Γ T x₀ t) j = 0 :=
    sub_eq_zero.mpr (infiniteCouplingTrajectory_agentState_eq_of_gt hT hdeadbeat
      (laplacianLeftVec_dotProduct_one hmult) x₀ ht i j)
  rwa [heq_inf] at hdiff_lim

end InfiniteCoupling

/-! ### 2. Time-Varying Topology Deadbeat Synchronization -/

section TimeVaryingTopology

/-- One-step `μ = ∞` consensus propagator associated with a normalized left eigenvector `ℓ`:
`(1 ℓᵀ) ⊗ₖ exp (T • A) + (1 - 1 ℓᵀ) ⊗ₖ ((1 - B * K) * exp (T • A))`. -/
noncomputable def rankOneConsensusPropagator {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : Fin q → ℝ) : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
  Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ ⊗ₖ NormedSpace.exp (T • A) +
    (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) ⊗ₖ
      ((1 - B * K) * NormedSpace.exp (T • A))

/-- Definitional unfolding of `rankOneConsensusPropagator`. -/
theorem rankOneConsensusPropagator_def {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : Fin q → ℝ) :
    rankOneConsensusPropagator A B K T ℓ =
      Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ ⊗ₖ NormedSpace.exp (T • A) +
        (1 - Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ) ⊗ₖ
          ((1 - B * K) * NormedSpace.exp (T • A)) :=
  rfl

/-- Algebraic rearrangement of `rankOneConsensusPropagator`:
`(1 ℓᵀ) ⊗ₖ exp (T • A) + (1 - 1 ℓᵀ) ⊗ₖ ((1 - B * K) * exp (T • A)) =
1 ⊗ₖ ((1 - B * K) * exp (T • A)) + (1 ℓᵀ) ⊗ₖ (B * K * exp (T • A))`. -/
theorem rankOneConsensusPropagator_eq_add_kronecker {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : Fin q → ℝ) :
    rankOneConsensusPropagator A B K T ℓ =
      (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ ((1 - B * K) * NormedSpace.exp (T • A)) +
        Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ ⊗ₖ (B * K * NormedSpace.exp (T • A)) := by
  rw [rankOneConsensusPropagator_def]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases hij : i₁ = j₁ <;>
    simp [Matrix.kroneckerMap_apply, Matrix.sub_mul, hij] <;> ring

/-- Pairwise disagreement evolution under `rankOneConsensusPropagator`: for any `ℓ : Fin q → ℝ` and
any pair `(i, j)`, `(P_k x)_i - (P_k x)_j = ((1 - B * K) * exp (T • A)) *ᵥ (x_i - x_j)`. -/
theorem agentState_rankOneConsensusPropagator_mulVec_sub {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : Fin q → ℝ) (x : Fin q × Fin n → ℝ) (i j : Fin q) :
    agentState (rankOneConsensusPropagator A B K T ℓ *ᵥ x) i -
        agentState (rankOneConsensusPropagator A B K T ℓ *ᵥ x) j =
      ((1 - B * K) * NormedSpace.exp (T • A)) *ᵥ (agentState x i - agentState x j) := by
  rw [rankOneConsensusPropagator_eq_add_kronecker, Matrix.add_mulVec,
    agentState_add, agentState_add, agentState_one_kronecker_mulVec,
    agentState_one_kronecker_mulVec]
  have hrank :
      agentState ((Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ ⊗ₖ
        (B * K * NormedSpace.exp (T • A))) *ᵥ x) i =
      agentState ((Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℝ)) ℓ ⊗ₖ
        (B * K * NormedSpace.exp (T • A))) *ᵥ x) j := by
    ext α
    simp only [agentState_def, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, one_mul, Fintype.sum_prod_type]
  rw [hrank, add_sub_add_right_eq_sub, Matrix.mulVec_sub]

/-- Discrete-time trajectory `x[k]` under time-varying `μ = ∞` consensus propagators determined
by a sequence of left eigenvectors `ℓ : ℕ → Fin q → ℝ`. -/
noncomputable def timeVaryingInfiniteCouplingState {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : ℕ → Fin q → ℝ) (x₀ : Fin q × Fin n → ℝ) : ℕ → Fin q × Fin n → ℝ
  | 0 => x₀
  | k + 1 => rankOneConsensusPropagator A B K T (ℓ k) *ᵥ
      timeVaryingInfiniteCouplingState A B K T ℓ x₀ k

/-- Initial condition `x[0] = x₀` for `timeVaryingInfiniteCouplingState`. -/
@[simp]
theorem timeVaryingInfiniteCouplingState_zero {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : ℕ → Fin q → ℝ) (x₀ : Fin q × Fin n → ℝ) :
    timeVaryingInfiniteCouplingState A B K T ℓ x₀ 0 = x₀ :=
  rfl

/-- One-step recurrence for `timeVaryingInfiniteCouplingState`. -/
@[simp]
theorem timeVaryingInfiniteCouplingState_succ {q n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin 1) ℝ) (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ)
    (ℓ : ℕ → Fin q → ℝ) (x₀ : Fin q × Fin n → ℝ) (k : ℕ) :
    timeVaryingInfiniteCouplingState A B K T ℓ x₀ (k + 1) =
      rankOneConsensusPropagator A B K T (ℓ k) *ᵥ
        timeVaryingInfiniteCouplingState A B K T ℓ x₀ k :=
  rfl

/-- Closed-form `k`-step pairwise error evolution under time-varying `μ = ∞` topologies:
`x_i[k] - x_j[k] = (((1 - B * K) * exp (T • A)) ^ k) *ᵥ (x_i[0] - x_j[0])`. -/
theorem timeVaryingInfiniteCouplingState_agentState_sub_eq_pow {q n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (T : ℝ) (ℓ : ℕ → Fin q → ℝ)
    (x₀ : Fin q × Fin n → ℝ) (k : ℕ) (i j : Fin q) :
    agentState (timeVaryingInfiniteCouplingState A B K T ℓ x₀ k) i -
        agentState (timeVaryingInfiniteCouplingState A B K T ℓ x₀ k) j =
      (((1 - B * K) * NormedSpace.exp (T • A)) ^ k) *ᵥ (agentState x₀ i - agentState x₀ j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [timeVaryingInfiniteCouplingState_succ,
      agentState_rankOneConsensusPropagator_mulVec_sub, ih, Matrix.mulVec_mulVec, ← pow_succ']

/-- **Time-varying topology deadbeat consensus**: under `((1 - B * K) * exp (T • A)) ^ n = 0`,
exact finite-time synchronization `x_i[k] = x_j[k]` holds for every `k ≥ n` even when the
communication topology varies arbitrarily from period to period. -/
theorem timeVaryingInfiniteCouplingState_agentState_eq_of_ge {q n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {T : ℝ}
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    (ℓ : ℕ → Fin q → ℝ) (x₀ : Fin q × Fin n → ℝ) {k : ℕ} (hk : n ≤ k) (i j : Fin q) :
    agentState (timeVaryingInfiniteCouplingState A B K T ℓ x₀ k) i =
      agentState (timeVaryingInfiniteCouplingState A B K T ℓ x₀ k) j := by
  apply sub_eq_zero.mp
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [timeVaryingInfiniteCouplingState_agentState_sub_eq_pow, add_comm, pow_add, hdeadbeat,
    Matrix.mul_zero, Matrix.zero_mulVec]

end TimeVaryingTopology

/-! ### 3. Main Asymptotic Synchronization Theorem (`Theorem 1`) -/

section MainTheorem

open scoped Matrix.Norms.L2Operator

private lemma tendsto_pow_atTop_zero_of_isUpperTriangular {m : ℕ}
    {T : Matrix (Fin m) (Fin m) ℂ} (hT : T.IsUpperTriangular)
    (hdiag : ∀ i : Fin m, ‖T i i‖ < 1) :
    Tendsto (fun k : ℕ ↦ T ^ k) atTop (nhds 0) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact tendsto_const_nhds.congr fun k ↦ Subsingleton.elim _ _
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    let r : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i : Fin m ↦ ‖T i i‖
    have hr_lt : r < 1 :=
      (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hdiag i
    have hr_nonneg : 0 ≤ r :=
      le_trans (norm_nonneg _) (Finset.le_sup' (fun i : Fin m ↦ ‖T i i‖) (Finset.mem_univ ⟨0, hm⟩))
    let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun p : Fin m × Fin m ↦ ‖T p.1 p.2‖
    have hM_nonneg : 0 ≤ M :=
      le_trans (norm_nonneg _)
        (Finset.le_sup' (fun p : Fin m × Fin m ↦ ‖T p.1 p.2‖)
          (Finset.mem_univ (⟨0, hm⟩, ⟨0, hm⟩)))
    let δ : ℝ := (1 - r) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let denom : ℝ := (m : ℝ) * M + 1
    have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
    let ε : ℝ := min 1 (δ / denom)
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ_pos hdenom_pos)
    have hε_le_one : ε ≤ 1 := min_le_left _ _
    have hε_bound : (m : ℝ) * M * ε ≤ δ := by
      have h1 : ε ≤ δ / denom := min_le_right _ _
      calc
        (m : ℝ) * M * ε ≤ (m : ℝ) * M * (δ / denom) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = δ * (((m : ℝ) * M) / denom) := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one hdenom_pos).mpr (by dsimp [denom]; linarith)) hδ_pos.le
        _ = δ := mul_one δ
    let S : Matrix (Fin m) (Fin m) ℂ := diagonal fun i : Fin m ↦ (ε : ℂ) ^ (i : ℕ)
    let Sinv : Matrix (Fin m) (Fin m) ℂ := diagonal fun i : Fin m ↦ ((ε : ℂ) ^ (i : ℕ))⁻¹
    have hεℂ_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
    have hS_mul_Sinv : S * Sinv = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [S, Sinv, mul_inv_cancel₀ (pow_ne_zero _ hεℂ_ne)]
      · simp [S, Sinv, hij]
    let T' : Matrix (Fin m) (Fin m) ℂ := Sinv * T * S
    have hT_conj : ∀ k : ℕ, T ^ k = S * T' ^ k * Sinv := fun k ↦ by
      have hSinv_mul_S : Sinv * S = 1 := by
        ext i j
        by_cases hij : i = j
        · subst hij; simp [S, Sinv, inv_mul_cancel₀ (pow_ne_zero _ hεℂ_ne)]
        · simp [S, Sinv, hij]
      induction k with
      | zero => simp [hS_mul_Sinv]
      | succ k ih =>
        calc
          T ^ (k + 1) = T ^ k * T := pow_succ T k
          _ = (S * T' ^ k * Sinv) * (T * (S * Sinv)) := by rw [ih, hS_mul_Sinv, Matrix.mul_one]
          _ = S * (T' ^ k * (Sinv * T * S)) * Sinv := by simp only [Matrix.mul_assoc]
          _ = S * T' ^ (k + 1) * Sinv := by rw [← pow_succ T' k]
    have hT'_entry : ∀ i j : Fin m, T' i j =
        if j < i then 0 else ((ε : ℂ) ^ ((j : ℕ) - (i : ℕ))) * T i j := fun i j ↦ by
      change ∑ a : Fin m, (∑ b : Fin m, Sinv i b * T b a) * S a j = _
      simp only [S, Sinv, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      split_ifs with hji
      · rw [hT hji, mul_zero, zero_mul]
      · have hij : (i : ℕ) ≤ (j : ℕ) := Nat.not_lt.mp hji
        have hpow : (ε : ℂ) ^ (j : ℕ) =
            (ε : ℂ) ^ (i : ℕ) * (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) := by
          rw [← pow_add, Nat.add_sub_of_le hij]
        rw [hpow]
        have hne : (ε : ℂ) ^ (i : ℕ) ≠ 0 := pow_ne_zero _ hεℂ_ne
        calc
          ((ε : ℂ) ^ (i : ℕ))⁻¹ * T i j * ((ε : ℂ) ^ (i : ℕ) * (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)))
            = (((ε : ℂ) ^ (i : ℕ))⁻¹ * (ε : ℂ) ^ (i : ℕ)) *
                ((ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) * T i j) := by ring
          _ = (ε : ℂ) ^ ((j : ℕ) - (i : ℕ)) * T i j := by rw [inv_mul_cancel₀ hne, one_mul]
    let ρ : ℝ := (1 + r) / 2
    have hρ_nonneg : 0 ≤ ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
    have hrow_sum : ∀ i : Fin m, ∑ j : Fin m, ‖T' i j‖ ≤ ρ := fun i ↦ by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag_i : ‖T' i i‖ ≤ r := by
        rw [hT'_entry i i]
        simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, pow_zero, one_mul]
        exact Finset.le_sup' (fun a : Fin m ↦ ‖T a a‖) (Finset.mem_univ i)
      have hoff_i : ∀ j ∈ Finset.univ.erase i, ‖T' i j‖ ≤ M * ε := fun j hj ↦ by
        have hjne : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [hT'_entry i j]
        split_ifs with hji
        · rw [norm_zero]; positivity
        · have hij : i < j := lt_of_le_of_ne (not_lt.mp hji) hjne.symm
          have hsub_pos : 1 ≤ (j : ℕ) - (i : ℕ) := Nat.sub_pos_of_lt hij
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
          have hpow_le : ε ^ ((j : ℕ) - (i : ℕ)) ≤ ε ^ 1 :=
            pow_le_pow_of_le_one hε_pos.le hε_le_one hsub_pos
          rw [pow_one] at hpow_le
          have hM_le : ‖T i j‖ ≤ M :=
            Finset.le_sup' (fun p : Fin m × Fin m ↦ ‖T p.1 p.2‖) (Finset.mem_univ (i, j))
          calc
            ε ^ ((j : ℕ) - (i : ℕ)) * ‖T i j‖ ≤ ε * M :=
              mul_le_mul hpow_le hM_le (norm_nonneg _) hε_pos.le
            _ = M * ε := mul_comm _ _
      have hoff_sum : ∑ j ∈ Finset.univ.erase i, ‖T' i j‖ ≤ (m : ℝ) * M * ε := by
        calc
          ∑ j ∈ Finset.univ.erase i, ‖T' i j‖ ≤ ∑ _j ∈ Finset.univ.erase i, M * ε :=
            Finset.sum_le_sum hoff_i
          _ = ((Finset.univ.erase i).card : ℝ) * (M * ε) := by simp
          _ ≤ (m : ℝ) * (M * ε) := by
            gcongr
            exact le_trans Finset.card_erase_le (by simp)
          _ = (m : ℝ) * M * ε := by ring
      calc
        ‖T' i i‖ + ∑ j ∈ Finset.univ.erase i, ‖T' i j‖ ≤ r + (m : ℝ) * M * ε :=
          add_le_add hdiag_i hoff_sum
        _ ≤ r + δ := add_le_add_right hε_bound r
        _ = ρ := by dsimp [δ, ρ]; ring
    have hT'_pow_entry : ∀ (k : ℕ) (i j : Fin m), ‖(T' ^ k) i j‖ ≤ ρ ^ k := by
      intro k
      induction k with
      | zero =>
        intro i j
        rw [pow_zero, pow_zero]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      | succ k ih =>
        intro i j
        rw [pow_succ', pow_succ', Matrix.mul_apply]
        calc
          ‖∑ b : Fin m, T' i b * (T' ^ k) b j‖ ≤ ∑ b : Fin m, ‖T' i b * (T' ^ k) b j‖ :=
            norm_sum_le _ _
          _ = ∑ b : Fin m, ‖T' i b‖ * ‖(T' ^ k) b j‖ := by
            refine Finset.sum_congr rfl fun b _ ↦ norm_mul _ _
          _ ≤ ∑ b : Fin m, ‖T' i b‖ * ρ ^ k := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (ih b j) (norm_nonneg _)
          _ = (∑ b : Fin m, ‖T' i b‖) * ρ ^ k := by rw [← Finset.sum_mul]
          _ ≤ ρ * ρ ^ k := mul_le_mul_of_nonneg_right (hrow_sum i) (pow_nonneg hρ_nonneg k)
    have hT'_pow_lim : Tendsto (fun k : ℕ ↦ T' ^ k) atTop (nhds 0) := by
      change Tendsto (fun k : ℕ ↦ fun i j : Fin m ↦ (T' ^ k) i j) atTop
        (nhds (fun _ _ : Fin m ↦ (0 : ℂ)))
      rw [tendsto_pi_nhds]
      intro i
      rw [tendsto_pi_nhds]
      intro j
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have habs : |ρ| < 1 := abs_lt.mpr ⟨by linarith, hρ_lt⟩
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ hT'_pow_entry k i j)
        (tendsto_pow_atTop_nhds_zero_iff.mpr habs)
    have hcont : Continuous (fun X : Matrix (Fin m) (Fin m) ℂ ↦ S * X * Sinv) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hlim := (hcont.tendsto 0).comp hT'_pow_lim
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ (hT_conj k).symm

private lemma tendsto_pow_atTop_zero_of_spectrum_norm_lt_one {ι : Type*}
    [Fintype ι] [DecidableEq ι] (Φ : Matrix ι ι ℂ)
    (hspec : ∀ φ ∈ spectrum ℂ Φ, ‖φ‖ < 1) :
    Tendsto (fun k : ℕ ↦ Φ ^ k) atTop (nhds 0) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ :=
    Matrix.reindexAlgEquiv ℂ ℂ e.symm Φ
  obtain ⟨W, hW, hT_upper⟩ := exists_mem_unitaryGroup_isUpperTriangular Φ'
  let T : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ := star W * Φ' * W
  have hdiag : ∀ i : Fin (Fintype.card ι), ‖T i i‖ < 1 := by
    intro i
    have hSchur : star W * Φ' * W = diagonal (diag T) + (T - diagonal (diag T)) := by
      simp [T]
    have hN_strict : ∀ a b : Fin (Fintype.card ι), b ≤ a → (T - diagonal (diag T)) a b = 0 := by
      intro a b hba
      rcases hba.lt_or_eq with hlt | rfl
      · simp only [Matrix.sub_apply, diagonal_apply, ne_of_gt hlt, ↓reduceIte, sub_zero]
        exact hT_upper hlt
      · simp
    have hspec_eq := spectrum_eq_range_diag_of_schur hW hSchur (isDiag_diagonal _) hN_strict
    have hmem' : T i i ∈ spectrum ℂ Φ' := by
      rw [hspec_eq]
      exact ⟨i, by simp⟩
    have halg_eq : spectrum ℂ Φ' = spectrum ℂ Φ :=
      AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) Φ
    rw [halg_eq] at hmem'
    exact hspec (T i i) hmem'
  have hT_lim := tendsto_pow_atTop_zero_of_isUpperTriangular hT_upper hdiag
  have hΦ'_conj : ∀ k : ℕ, Φ' ^ k = W * T ^ k * star W := fun k ↦ by
    have hW_star : W * star W = 1 := mem_unitaryGroup_iff.mp hW
    have hstar_W : star W * W = 1 := mem_unitaryGroup_iff'.mp hW
    induction k with
    | zero => simp [hW_star]
    | succ k ih =>
      calc
        Φ' ^ (k + 1) = Φ' ^ k * Φ' := pow_succ Φ' k
        _ = (W * T ^ k * star W) * (Φ' * (W * star W)) := by rw [ih, hW_star, Matrix.mul_one]
        _ = W * (T ^ k * (star W * Φ' * W)) * star W := by simp only [Matrix.mul_assoc]
        _ = W * T ^ (k + 1) * star W := by rw [← pow_succ T k]
  have hΦ'_lim : Tendsto (fun k : ℕ ↦ Φ' ^ k) atTop (nhds 0) := by
    have hcont : Continuous (fun X : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ↦
        W * X * star W) :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have hlim := (hcont.tendsto 0).comp hT_lim
    rw [Matrix.mul_zero, Matrix.zero_mul] at hlim
    exact hlim.congr fun k ↦ (hΦ'_conj k).symm
  have hcont_re : Continuous
      (fun X : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ↦
        Matrix.reindexAlgEquiv ℂ ℂ e X) := by
    refine continuous_pi fun a ↦ continuous_pi fun b ↦ ?_
    change Continuous (fun X : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ ↦
      X (e.symm a) (e.symm b))
    exact continuous_apply_apply (e.symm a) (e.symm b)
  have hlim := (hcont_re.tendsto 0).comp hΦ'_lim
  have hre0 : Matrix.reindexAlgEquiv ℂ ℂ e
      (0 : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℂ) = 0 := map_zero _
  rw [hre0] at hlim
  refine hlim.congr fun k ↦ ?_
  dsimp only [Function.comp_def, Φ']
  rw [map_pow]
  ext a b
  simp

private lemma isUnit_of_blockUpperTriangular {m n : ℕ}
    {M : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ}
    (hupper : ∀ r₁ r₂ : Fin m, r₂ < r₁ → ∀ α β : Fin n, M (r₁, α) (r₂, β) = 0)
    (hdiag : ∀ r : Fin m, IsUnit (Matrix.of fun α β : Fin n ↦ M (r, α) (r, β))) :
    IsUnit M := by
  have hinj : Function.Injective M.mulVec := by
    intro v₁ v₂ hveq
    have hv : M *ᵥ (v₁ - v₂) = 0 := by
      rw [Matrix.mulVec_sub, hveq, sub_self]
    have hv0 : v₁ - v₂ = 0 := by
      set v := v₁ - v₂
      have hv_zero : ∀ d : ℕ, ∀ r : Fin m, m - 1 - (r : ℕ) ≤ d → ∀ α : Fin n, v (r, α) = 0 := by
        intro d
        induction d with
        | zero =>
          intro r hr α
          let Dr : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ M (r, a) (r, b)
          have hDr_vec : (Dr *ᵥ fun b : Fin n ↦ v (r, b)) = 0 := by
            ext a
            have ha := congrFun hv (r, a)
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at ha
            rw [Finset.sum_eq_single r] at ha
            · simpa [Dr, Matrix.mulVec, dotProduct] using ha
            · intro r' _ hr'
              rcases lt_trichotomy r' r with hlt | rfl | hgt
              · simp [hupper r r' hlt]
              · exact absurd rfl hr'
              · have hlt_nat : (r : ℕ) < (r' : ℕ) := hgt
                have := r'.isLt
                omega
            · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
          obtain ⟨U_r, hUr⟩ := hdiag r
          have hinv_Dr : (↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Dr = 1 := by
            dsimp [Dr]
            rw [← hUr, Units.inv_mul]
          have hvec0 : (fun b : Fin n ↦ v (r, b)) = 0 := by
            calc
              (fun b : Fin n ↦ v (r, b)) = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ :=
                (Matrix.one_mulVec _).symm
              _ = ((↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Dr) *ᵥ _ := by rw [hinv_Dr]
              _ = (↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (Dr *ᵥ _) :=
                (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hDr_vec, Matrix.mulVec_zero]
          exact congrFun hvec0 α
        | succ d ih =>
          intro r hr α
          let Dr : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b ↦ M (r, a) (r, b)
          have hDr_vec : (Dr *ᵥ fun b : Fin n ↦ v (r, b)) = 0 := by
            ext a
            have ha := congrFun hv (r, a)
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at ha
            rw [Finset.sum_eq_single r] at ha
            · simpa [Dr, Matrix.mulVec, dotProduct] using ha
            · intro r' _ hr'
              rcases lt_trichotomy r' r with hlt | rfl | hgt
              · simp [hupper r r' hlt]
              · exact absurd rfl hr'
              · have hr'_le : m - 1 - (r' : ℕ) ≤ d := by
                  have hlt_nat : (r : ℕ) < (r' : ℕ) := hgt
                  have := r'.isLt
                  omega
                have hzero_r' : ∀ β : Fin n, v (r', β) = 0 := ih r' hr'_le
                simp [hzero_r']
            · intro hr_mem; exact absurd (Finset.mem_univ r) hr_mem
          obtain ⟨U_r, hUr⟩ := hdiag r
          have hinv_Dr : (↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Dr = 1 := by
            dsimp [Dr]
            rw [← hUr, Units.inv_mul]
          have hvec0 : (fun b : Fin n ↦ v (r, b)) = 0 := by
            calc
              (fun b : Fin n ↦ v (r, b)) = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ _ :=
                (Matrix.one_mulVec _).symm
              _ = ((↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) * Dr) *ᵥ _ := by rw [hinv_Dr]
              _ = (↑U_r⁻¹ : Matrix (Fin n) (Fin n) ℂ) *ᵥ (Dr *ᵥ _) :=
                (Matrix.mulVec_mulVec _ _ _).symm
              _ = 0 := by rw [hDr_vec, Matrix.mulVec_zero]
          exact congrFun hvec0 α
      ext ⟨r, α⟩
      exact hv_zero (m - 1 - (r : ℕ)) r (le_refl _) α
    exact sub_eq_zero.mp hv0
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj

private lemma mem_spectrum_blockUpperTriangular_kronecker {m n : ℕ}
    {Λ : Matrix (Fin m) (Fin m) ℂ} (hΛ : Λ.IsUpperTriangular)
    (M₀ M₁ : Matrix (Fin n) (Fin n) ℂ) {φ : ℂ}
    (hφ : φ ∈ spectrum ℂ ((1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ M₀ + Λ ⊗ₖ M₁)) :
    ∃ r : Fin m, φ ∈ spectrum ℂ (M₀ + Λ r r • M₁) := by
  by_contra hall
  push Not at hall
  let Φ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
    (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ M₀ + Λ ⊗ₖ M₁
  have hunit : IsUnit (Matrix.scalar (Fin m × Fin n) φ - Φ) := by
    refine isUnit_of_blockUpperTriangular (fun r₁ r₂ hr₂₁ α β ↦ ?_) (fun r ↦ ?_)
    · have hne : r₁ ≠ r₂ := ne_of_gt hr₂₁
      simp [Φ, Matrix.scalar_apply, hne, hΛ hr₂₁]
    · have hblock : (Matrix.of fun α β : Fin n ↦
          (Matrix.scalar (Fin m × Fin n) φ - Φ) (r, α) (r, β)) =
          Matrix.scalar (Fin n) φ - (M₀ + Λ r r • M₁) := by
        ext α β
        by_cases hαβ : α = β <;> simp [Φ, Matrix.scalar_apply, hαβ]
      rw [hblock]
      have hnot := hall r
      rwa [spectrum.mem_iff, not_not] at hnot
  exact hφ hunit

private lemma pow_isUpperTriangular_and_diag {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : Λ.IsUpperTriangular) (k : ℕ) :
    (Λ ^ k).IsUpperTriangular ∧ ∀ r : Fin m, (Λ ^ k) r r = (Λ r r) ^ k := by
  induction k with
  | zero =>
    refine ⟨fun i j hji ↦ Matrix.one_apply_ne (ne_of_gt hji), fun r ↦ by simp⟩
  | succ k ih =>
    rcases ih with ⟨htri, hdiag⟩
    refine ⟨?_, ?_⟩
    · intro i j hji
      rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      by_cases hbi : b < i
      · rw [htri hbi, zero_mul]
      · have hib : i ≤ b := not_lt.mp hbi
        have hjb : j < b := lt_of_lt_of_le hji hib
        rw [hΛ hjb, mul_zero]
    · intro r
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [hdiag r, pow_succ]
      · intro b _ hbr
        rcases lt_trichotomy b r with hlt | rfl | hgt
        · rw [htri hlt, zero_mul]
        · exact absurd rfl hbr
        · rw [hΛ hgt, mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr

section UpperTriangularExp
open scoped Matrix.Norms.Operator

private lemma exp_isUpperTriangular {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : Λ.IsUpperTriangular) :
    (NormedSpace.exp Λ).IsUpperTriangular := by
  intro i j hji
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Λ
  let eval_ij : Matrix (Fin m) (Fin m) ℂ →+ ℂ :=
    { toFun := fun X ↦ X i j
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous eval_ij := (continuous_apply_apply i j : Continuous eval_ij)
  have hij_sum : HasSum (fun _ : ℕ ↦ (0 : ℂ)) ((NormedSpace.exp Λ) i j) := by
    refine (hseries.map eval_ij hcont).congr_fun fun k ↦ ?_
    change (0 : ℂ) = ((k.factorial⁻¹ : ℂ) • Λ ^ k) i j
    rw [Matrix.smul_apply, (pow_isUpperTriangular_and_diag hΛ k).1 hji, smul_zero]
  exact hij_sum.unique hasSum_zero

private lemma exp_diag_of_isUpperTriangular {m : ℕ} {Λ : Matrix (Fin m) (Fin m) ℂ}
    (hΛ : Λ.IsUpperTriangular) (r : Fin m) :
    (NormedSpace.exp Λ) r r = Complex.exp (Λ r r) := by
  have hseries := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) Λ
  let eval_rr : Matrix (Fin m) (Fin m) ℂ →+ ℂ :=
    { toFun := fun X ↦ X r r
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous eval_rr := (continuous_apply_apply r r : Continuous eval_rr)
  have hrr_sum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℂ) • (Λ r r) ^ k)
      ((NormedSpace.exp Λ) r r) := by
    refine (hseries.map eval_rr hcont).congr_fun fun k ↦ ?_
    change (k.factorial⁻¹ : ℂ) • (Λ r r) ^ k = ((k.factorial⁻¹ : ℂ) • Λ ^ k) r r
    rw [Matrix.smul_apply, (pow_isUpperTriangular_and_diag hΛ k).2 r]
  rw [Complex.exp_eq_exp_ℂ]
  exact hrr_sum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (Λ r r))

end UpperTriangularExp

private lemma spectrum_norm_lt_one_of_laplacian_mu_gt_log_bound {q n : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hμ_pos : 0 < μ)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    {Q N : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hSchur : star Q *
      (((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N)
    {Λ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ}
    (hΛ_tri : Λ.IsUpperTriangular)
    (hΛ_ge : ∀ r : Fin (q - 1), secondSmallestLaplacianRe Γ ≤ (Λ r r).re)
    (hlam2_pos : 0 < secondSmallestLaplacianRe Γ)
    (hμ : Real.log (‖B * K * NormedSpace.exp (T • A)‖ *
        ∑ k ∈ Finset.range n, ‖N‖ ^ k) /
      secondSmallestLaplacianRe Γ < μ) :
    ∀ φ ∈ spectrum ℂ
      ((1 : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ) ⊗ₖ
          (((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) +
        NormedSpace.exp ((-μ : ℂ) • Λ) ⊗ₖ
          ((B * K * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ))),
      ‖φ‖ < 1 := by
  let M₁ : Matrix (Fin n) (Fin n) ℝ := B * K * NormedSpace.exp (T • A)
  let M₀ℂ : Matrix (Fin n) (Fin n) ℂ :=
    ((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)
  let M₁ℂ : Matrix (Fin n) (Fin n) ℂ := M₁.map (algebraMap ℝ ℂ)
  let EΛ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ := NormedSpace.exp ((-μ : ℂ) • Λ)
  have hM₁_pos : 0 < ‖M₁‖ := l2_opNorm_mul_exp_pos_of_one_sub_mul_exp_pow_eq_zero hdeadbeat
  have hsumN_pos : 0 < ∑ k ∈ Finset.range n, ‖N‖ ^ k := by
    have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    have hmem0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = ‖N‖ ^ 0 := (pow_zero _).symm
      _ ≤ ∑ k ∈ Finset.range n, ‖N‖ ^ k :=
        Finset.single_le_sum (fun k _ ↦ pow_nonneg (norm_nonneg N) k) hmem0
  have hC_pos : 0 < ‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k := mul_pos hM₁_pos hsumN_pos
  have hlog_lt : Real.log (‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k) <
      μ * secondSmallestLaplacianRe Γ :=
    (div_lt_iff₀ hlam2_pos).mp hμ
  have hexp_bound : Real.exp (-μ * secondSmallestLaplacianRe Γ) *
      (‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k) < 1 := by
    have h1 : ‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k <
        Real.exp (μ * secondSmallestLaplacianRe Γ) := by
      rw [← Real.exp_log hC_pos]
      exact Real.exp_lt_exp.mpr hlog_lt
    calc
      Real.exp (-μ * secondSmallestLaplacianRe Γ) *
          (‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k)
        < Real.exp (-μ * secondSmallestLaplacianRe Γ) *
            Real.exp (μ * secondSmallestLaplacianRe Γ) :=
          mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
      _ = Real.exp (-μ * secondSmallestLaplacianRe Γ + μ * secondSmallestLaplacianRe Γ) :=
          (Real.exp_add _ _).symm
      _ = 1 := by simp
  intro φ hφ
  have hμΛ_tri : ((-μ : ℂ) • Λ).IsUpperTriangular := fun i j hji ↦ by
    simp [hΛ_tri hji]
  have hEΛ_tri : EΛ.IsUpperTriangular := exp_isUpperTriangular hμΛ_tri
  obtain ⟨r, hr⟩ := mem_spectrum_blockUpperTriangular_kronecker hEΛ_tri M₀ℂ M₁ℂ hφ
  refine norm_lt_one_of_mem_spectrum_perturbation_of_schur_nilpotent hQ hN hSchur hr ?_
  have hEΛ_rr : EΛ r r = Complex.exp ((-μ : ℂ) * Λ r r) := by
    simpa [EΛ] using exp_diag_of_isUpperTriangular hμΛ_tri r
  have hnorm_EΛ : ‖EΛ r r‖ = Real.exp (-μ * (Λ r r).re) := by
    rw [hEΛ_rr, Complex.norm_exp]
    simp [Complex.mul_re]
  have hpert_norm : ‖EΛ r r • M₁ℂ‖ ≤
      Real.exp (-μ * secondSmallestLaplacianRe Γ) * ‖M₁‖ := by
    rw [norm_smul, hnorm_EΛ, l2_opNorm_map_ofReal]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg M₁)
    nlinarith [hΛ_ge r, hμ_pos]
  calc
    ‖EΛ r r • M₁ℂ‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k
      ≤ (Real.exp (-μ * secondSmallestLaplacianRe Γ) * ‖M₁‖) *
          ∑ k ∈ Finset.range n, ‖N‖ ^ k :=
        mul_le_mul_of_nonneg_right hpert_norm
          (Finset.sum_nonneg fun k _ ↦ pow_nonneg (norm_nonneg N) k)
    _ = Real.exp (-μ * secondSmallestLaplacianRe Γ) *
          (‖M₁‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k) := by ring
    _ < 1 := hexp_bound

/-- **Main Synchronization Theorem (`Theorem 1` on a general network Laplacian `Γ`)**:
For `1 < q`, `n ≥ 1`, `0 < T`, `0 < μ`, a Laplacian `Γ` (`Γ *ᵥ 1 = 0`, simple zero eigenvalue,
positive real parts on all nonzero eigenvalues), deadbeat feedback
`((1 - B * K) * exp (T • A)) ^ n = 0`, and strict upper-triangular Schur form
`star Q * (((1 - B * K) * exp (T • A)).map ofReal) * Q = N`,
if `μ > Real.log (‖B * K * exp (T • A)‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k) /
  secondSmallestLaplacianRe Γ`,
then the periodic impulsive network `(A, B, K, Γ, μ, T)` is synchronous. -/
theorem isSynchronousNetwork_of_laplacian_mu_gt_log_bound {q n : ℕ} (hq : 1 < q) [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {Γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T) (hμ_pos : 0 < μ)
    (hone : Γ *ᵥ (fun _ ↦ (1 : ℝ)) = 0)
    (hmult : Polynomial.rootMultiplicity 0 Γ.charpoly = 1)
    (hpos : ∀ z ∈ (Γ.charpoly.map (algebraMap ℝ ℂ)).roots, z ≠ 0 → 0 < z.re)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    {Q N : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hSchur : star Q *
      (((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N)
    (hμ : Real.log (‖B * K * NormedSpace.exp (T • A)‖ *
        ∑ k ∈ Finset.range n, ‖N‖ ^ k) /
      secondSmallestLaplacianRe Γ < μ) :
    IsSynchronousNetwork A B K Γ μ T := by
  obtain ⟨U, V, Λ, hΛ_tri, hdecomp, _, _, _, _, hV_exp, hΛ_ge, _⟩ :=
    exists_laplacian_upperTriangular_decomp hq hone hmult hpos
  let F : Matrix (Fin n) (Fin n) ℝ := NormedSpace.exp (T • A)
  let M₀ : Matrix (Fin n) (Fin n) ℝ := (1 - B * K) * F
  let M₁ : Matrix (Fin n) (Fin n) ℝ := B * K * F
  let M₀ℂ : Matrix (Fin n) (Fin n) ℂ := M₀.map (algebraMap ℝ ℂ)
  let M₁ℂ : Matrix (Fin n) (Fin n) ℂ := M₁.map (algebraMap ℝ ℂ)
  let EΛ : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ := NormedSpace.exp ((-μ : ℂ) • Λ)
  let Φ : Matrix (Fin (q - 1) × Fin n) (Fin (q - 1) × Fin n) ℂ :=
    (1 : Matrix (Fin (q - 1)) (Fin (q - 1)) ℂ) ⊗ₖ M₀ℂ + EΛ ⊗ₖ M₁ℂ
  have hΦ_spec : ∀ φ ∈ spectrum ℂ Φ, ‖φ‖ < 1 :=
    spectrum_norm_lt_one_of_laplacian_mu_gt_log_bound hμ_pos hdeadbeat hQ hN hSchur
      hΛ_tri hΛ_ge (secondSmallestLaplacianRe_pos hq hmult hpos) hμ
  have hΦ_pow_lim : Tendsto (fun k : ℕ ↦ Φ ^ k) atTop (nhds 0) :=
    tendsto_pow_atTop_zero_of_spectrum_norm_lt_one Φ hΦ_spec
  refine isSynchronousNetwork_of_discrete_tendsto_sub hT fun x₀ i j ↦ ?_
  let P : Matrix (Fin q × Fin n) (Fin q × Fin n) ℝ :=
    NormedSpace.exp ((-μ) • (Γ ⊗ₖ (B * K))) *
      NormedSpace.exp (T • ((1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ A))
  have hP_split : P = (1 : Matrix (Fin q) (Fin q) ℝ) ⊗ₖ M₀ +
      NormedSpace.exp ((-μ) • Γ) ⊗ₖ M₁ := by
    dsimp [P, M₀, M₁, F]
    rw [exp_neg_smul_kronecker_mul_exp_one_kronecker Γ μ T hdeadbeat]
    ext ⟨r, α⟩ ⟨s, β⟩
    by_cases hrs : r = s <;>
      simp [Matrix.kroneckerMap_apply, Matrix.sub_mul, hrs] <;> ring
  let Pℂ : Matrix (Fin q × Fin n) (Fin q × Fin n) ℂ := P.map (algebraMap ℝ ℂ)
  have hPℂ_split : Pℂ = (1 : Matrix (Fin q) (Fin q) ℂ) ⊗ₖ M₀ℂ +
      (NormedSpace.exp ((-μ) • Γ)).map (algebraMap ℝ ℂ) ⊗ₖ M₁ℂ := by
    ext ⟨r, α⟩ ⟨s, β⟩
    by_cases hrs : r = s <;>
      simp [Pℂ, hP_split, M₀ℂ, M₁ℂ, Matrix.kroneckerMap_apply, hrs]
  let Vkron : Matrix (Fin (q - 1) × Fin n) (Fin q × Fin n) ℂ :=
    Vᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  let Ukron : Matrix (Fin q × Fin n) (Fin (q - 1) × Fin n) ℂ :=
    U ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)
  have hintertwine : Vkron * Pℂ = Φ * Vkron := by
    dsimp [Vkron, Φ]
    rw [hPℂ_split, Matrix.mul_add, Matrix.add_mul,
      ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hV_exp μ,
      Matrix.one_mul, Matrix.mul_one]
  have hintertwine_pow : ∀ k : ℕ, Vkron * Pℂ ^ k = Φ ^ k * Vkron := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mul_assoc, hintertwine, Matrix.mul_assoc, ih,
        ← Matrix.mul_assoc, ← pow_succ']
  let Pprojℂ : Matrix (Fin q) (Fin q) ℂ :=
    Matrix.vecMulVec (fun _ : Fin q ↦ (1 : ℂ)) (fun r : Fin q ↦ (laplacianLeftVec Γ r : ℂ))
  have hproj_kron : (1 : Matrix (Fin q × Fin n) (Fin q × Fin n) ℂ) =
      Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + Ukron * Vkron := by
    dsimp [Ukron, Vkron]
    rw [← mul_kronecker_mul, Matrix.mul_one, ← add_kronecker, hdecomp, one_kronecker_one]
  let x₀ℂ : Fin q × Fin n → ℂ := fun p ↦ (x₀ p : ℂ)
  have hdiff_repr : ∀ k : ℕ, ∀ α : Fin n,
      (((P ^ k) *ᵥ x₀) (i, α) - ((P ^ k) *ᵥ x₀) (j, α) : ℂ) =
      (Ukron *ᵥ ((Φ ^ k) *ᵥ (Vkron *ᵥ x₀ℂ))) (i, α) -
        (Ukron *ᵥ ((Φ ^ k) *ᵥ (Vkron *ᵥ x₀ℂ))) (j, α) := by
    intro k α
    have hvec_map : ∀ p : Fin q × Fin n, (((P ^ k) *ᵥ x₀) p : ℂ) = ((Pℂ ^ k) *ᵥ x₀ℂ) p := by
      intro p
      have hpow_map : Pℂ ^ k = (P ^ k).map (algebraMap ℝ ℂ) := by
        simpa only [RingHom.mapMatrix_apply] using (map_pow (algebraMap ℝ ℂ).mapMatrix P k).symm
      rw [hpow_map]
      simp [Matrix.mulVec, dotProduct, x₀ℂ]
    rw [hvec_map (i, α), hvec_map (j, α)]
    have hsplit_vec : (Pℂ ^ k) *ᵥ x₀ℂ =
        (Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) +
          Ukron *ᵥ ((Φ ^ k) *ᵥ (Vkron *ᵥ x₀ℂ)) := by
      calc
        (Pℂ ^ k) *ᵥ x₀ℂ = (1 : Matrix (Fin q × Fin n) (Fin q × Fin n) ℂ) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) :=
          (Matrix.one_mulVec _).symm
        _ = (Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ) + Ukron * Vkron) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) := by
          rw [hproj_kron]
        _ = (Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) +
              Ukron *ᵥ (Vkron *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ)) := by
          rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec]
        _ = (Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) +
              Ukron *ᵥ ((Φ ^ k) *ᵥ (Vkron *ᵥ x₀ℂ)) := by
          have h1 : Vkron *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ) = (Vkron * Pℂ ^ k) *ᵥ x₀ℂ :=
            Matrix.mulVec_mulVec x₀ℂ Vkron (Pℂ ^ k)
          have h2 : (Φ ^ k * Vkron) *ᵥ x₀ℂ = (Φ ^ k) *ᵥ (Vkron *ᵥ x₀ℂ) :=
            (Matrix.mulVec_mulVec x₀ℂ (Φ ^ k) Vkron).symm
          rw [h1, hintertwine_pow k, h2]
    have hPproj_eq : ((Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ)) (i, α) =
        ((Pprojℂ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) *ᵥ ((Pℂ ^ k) *ᵥ x₀ℂ)) (j, α) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Pprojℂ,
        Matrix.vecMulVec_apply, one_mul, Fintype.sum_prod_type]
    rw [hsplit_vec]
    simp only [Pi.add_apply, hPproj_eq, add_sub_add_left_eq_sub]
  have hcont_re_diff :
      Continuous (fun Y : Matrix (Fin (q - 1) × Fin n) (Fin (q - 1) × Fin n) ℂ ↦
        fun α : Fin n ↦
          ((Ukron *ᵥ (Y *ᵥ (Vkron *ᵥ x₀ℂ))) (i, α) -
            (Ukron *ᵥ (Y *ᵥ (Vkron *ᵥ x₀ℂ))) (j, α)).re) := by
    refine continuous_pi fun α ↦ Complex.continuous_re.comp ?_
    have hcont_entry : ∀ a : Fin q, Continuous
        (fun Y : Matrix (Fin (q - 1) × Fin n) (Fin (q - 1) × Fin n) ℂ ↦
          (Ukron *ᵥ (Y *ᵥ (Vkron *ᵥ x₀ℂ))) (a, α)) := fun a ↦ by
      simp only [Matrix.mulVec, dotProduct]
      refine continuous_finset_sum_helper Finset.univ fun p _ ↦ continuous_const.mul ?_
      refine continuous_finset_sum_helper Finset.univ fun p' _ ↦ ?_
      exact (continuous_apply_apply p p').mul continuous_const
    exact (hcont_entry i).sub (hcont_entry j)
  have hlim_ℂ := (hcont_re_diff.tendsto 0).comp hΦ_pow_lim
  have hzero_val : (fun α : Fin n ↦
      ((Ukron *ᵥ ((0 : Matrix (Fin (q - 1) × Fin n) (Fin (q - 1) × Fin n) ℂ) *ᵥ
        (Vkron *ᵥ x₀ℂ))) (i, α) -
      (Ukron *ᵥ ((0 : Matrix (Fin (q - 1) × Fin n) (Fin (q - 1) × Fin n) ℂ) *ᵥ
        (Vkron *ᵥ x₀ℂ))) (j, α)).re) = 0 := by
    ext α
    simp
  rw [hzero_val] at hlim_ℂ
  refine hlim_ℂ.congr fun k ↦ ?_
  dsimp only [Function.comp_def]
  ext α
  have hre := congrArg Complex.re (hdiff_repr k α)
  simpa [agentState_def, P, neg_smul] using hre.symm

/-- **Main Synchronization Theorem (`Theorem 1`) on a directed spanning-tree network**:
For `1 < q`, `n ≥ 1`, `0 < T`, `0 < μ`, a nonnegative weight matrix `γ` having a directed spanning
tree (`Γ = γ.outLaplacian`), deadbeat feedback `((1 - B * K) * exp (T • A)) ^ n = 0`, and strict
upper-triangular Schur form `star Q * (((1 - B * K) * exp (T • A)).map ofReal) * Q = N`, if
`μ > Real.log (‖B * K * exp (T • A)‖ * ∑ k ∈ Finset.range n, ‖N‖ ^ k) /`
`secondSmallestLaplacianRe Γ`, then the periodic impulsive network `(A, B, K, γ.outLaplacian, μ, T)`
is synchronous. -/
theorem isSynchronousNetwork_of_mu_gt_log_bound {q n : ℕ} (hq : 1 < q) [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {K : Matrix (Fin 1) (Fin n) ℝ} {γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T) (hμ_pos : 0 < μ)
    (hγ : γ.IsNonnegWeightMatrix) (htree : HasDirectedSpanningTree γ)
    (hdeadbeat : ((1 - B * K) * NormedSpace.exp (T • A)) ^ n = 0)
    {Q N : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hSchur : star Q *
      (((1 - B * K) * NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N)
    (hμ : Real.log (‖B * K * NormedSpace.exp (T • A)‖ *
        ∑ k ∈ Finset.range n, ‖N‖ ^ k) /
      secondSmallestLaplacianRe γ.outLaplacian < μ) :
    IsSynchronousNetwork A B K γ.outLaplacian μ T := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨hmult, hpos⟩ := (hasDirectedSpanningTree_iff_simple_zero_and_pos_re hγ).mp htree
  exact isSynchronousNetwork_of_laplacian_mu_gt_log_bound hq hT hμ_pos
    (outLaplacian_mulVec_one γ) hmult hpos hdeadbeat hQ hN hSchur hμ

/-- **Main Synchronization Theorem (`Theorem 1`) with explicit normalized deadbeat gain**:
when `(exp (T • A), B)` is controllable and `K = normalizedDeadbeatGain A B T`, synchronization
holds for every `μ > 0` exceeding the Schur perturbation threshold. -/
theorem isSynchronousNetwork_normalizedDeadbeatGain_of_mu_gt_log_bound {q n : ℕ}
    (hq : 1 < q) [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin 1) ℝ}
    {γ : Matrix (Fin q) (Fin q) ℝ} {μ T : ℝ}
    (hT : 0 < T) (hμ_pos : 0 < μ)
    (hγ : γ.IsNonnegWeightMatrix) (htree : HasDirectedSpanningTree γ)
    (hctrl : IsControllable (NormedSpace.exp (T • A)) B)
    {Q N : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ unitaryGroup (Fin n) ℂ)
    (hN : ∀ i j : Fin n, j ≤ i → N i j = 0)
    (hSchur : star Q *
      (((1 - B * normalizedDeadbeatGain A B T) *
        NormedSpace.exp (T • A)).map (algebraMap ℝ ℂ)) * Q = N)
    (hμ : Real.log (‖B * normalizedDeadbeatGain A B T * NormedSpace.exp (T • A)‖ *
        ∑ k ∈ Finset.range n, ‖N‖ ^ k) /
      secondSmallestLaplacianRe γ.outLaplacian < μ) :
    IsSynchronousNetwork A B (normalizedDeadbeatGain A B T) γ.outLaplacian μ T :=
  isSynchronousNetwork_of_mu_gt_log_bound hq hT hμ_pos hγ htree
    (one_sub_mul_normalizedDeadbeatGain_mul_exp_pow_eq_zero hctrl) hQ hN hSchur hμ

/-- Degenerate single-agent (`q ≤ 1`) synchronization: every network with at most one agent is
trivially synchronous for all parameters. -/
theorem isSynchronousNetwork_of_le_one {q n : ℕ} (hq : q ≤ 1)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin 1) ℝ)
    (K : Matrix (Fin 1) (Fin n) ℝ) (Γ : Matrix (Fin q) (Fin q) ℝ) (μ T : ℝ) :
    IsSynchronousNetwork A B K Γ μ T := by
  intro x _ i j
  have hij : i = j := Fin.ext (by omega)
  subst hij
  simp

/-- **Coupled harmonic oscillator synchronization (`Section 1` & `Theorem 1` benchmark)**: for the
two-oscillator network `A = [[0, -1], [1, 0]]`, `B = [[1], [0]]`, `K = [[1, 0]]`,
`γ = symmTwoWeight`, and `T = π / 2`, Theorem 1 guarantees asymptotic synchronization whenever
`Real.log 2 / 2 < μ`. -/
theorem harmonicOscillator_isSynchronousNetwork {μ : ℝ} (hμ : Real.log 2 / 2 < μ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0
    let B : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let K : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    IsSynchronousNetwork A B K symmTwoWeight.outLaplacian μ (Real.pi / 2) := by
  intro A B K
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hμ_pos : 0 < μ := by linarith
  obtain ⟨_, _, _, hdeadbeat⟩ := harmonicOscillator_deadbeat_pi_div_two
  obtain ⟨hnn, htree, _, hre2, _⟩ := symmTwoWeight_properties
  have hexp : NormedSpace.exp ((Real.pi / 2) • A) = A := harmonicOscillator_exp_pi_div_two
  let Q : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i ≠ j then 1 else 0
  let N : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0
  have hQ : Q ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hN : ∀ i j : Fin 2, j ≤ i → N i j = 0 := by
    intro i j hji
    fin_cases i <;> fin_cases j <;> simp at hji <;> simp [N]
  have hSchur : star Q *
      (((1 - B * K) * NormedSpace.exp ((Real.pi / 2) • A)).map (algebraMap ℝ ℂ)) * Q = N := by
    rw [hexp]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, N, A, B, K, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two]
  have hnorm_BKA : ‖B * K * NormedSpace.exp ((Real.pi / 2) • A)‖ = 1 := by
    rw [hexp]
    let M : Matrix (Fin 2) (Fin 2) ℝ := B * K * A
    have hM_mulVec : ∀ (v : Fin 2 → ℝ) (i : Fin 2), (M *ᵥ v) i = if i = 0 then -v 1 else 0 := by
      intro v i
      fin_cases i <;>
        simp [M, A, B, K, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]
    have hM_apply : ∀ (x : EuclideanSpace ℝ (Fin 2)),
        ‖(toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
            LinearMap.toContinuousLinearMap M x‖ = |x.ofLp 1| := by
      intro x
      change ‖WithLp.toLp 2 (M *ᵥ x.ofLp)‖ = |x.ofLp 1|
      refine (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, sq_abs, Fin.sum_univ_two]
      simp only [hM_mulVec, ↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs, neg_sq,
        sq (0 : ℝ), mul_zero, add_zero]
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ((toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
        LinearMap.toContinuousLinearMap M).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul, hM_apply x]
      have hsq : |x.ofLp 1| ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]
        simp only [Real.norm_eq_abs, sq_abs]
        nlinarith [sq_nonneg (x.ofLp 0)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg x)).mp hsq
    · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁_norm : ‖e₁‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₁]
      have hle := M.l2_opNorm_mulVec e₁
      rw [he₁_norm, mul_one] at hle
      have hMe₁ : ‖(toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap M e₁‖ = 1 := by
        rw [hM_apply e₁]
        simp [e₁]
      exact hMe₁.symm.trans_le hle
  have hnorm_N : ‖N‖ = 1 := by
    have hN_mulVec : ∀ (v : Fin 2 → ℂ) (i : Fin 2), (N *ᵥ v) i = if i = 0 then v 1 else 0 := by
      intro v i
      fin_cases i <;> simp [N, Matrix.mulVec, dotProduct]
    have hN_apply : ∀ (x : EuclideanSpace ℂ (Fin 2)),
        ‖(toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)).trans
            LinearMap.toContinuousLinearMap N x‖ = ‖x.ofLp 1‖ := by
      intro x
      change ‖WithLp.toLp 2 (N *ᵥ x.ofLp)‖ = ‖x.ofLp 1‖
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [hN_mulVec]
    refine le_antisymm ?_ ?_
    · rw [l2_opNorm_def]
      refine ((toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)).trans
        LinearMap.toContinuousLinearMap N).opNorm_le_bound zero_le_one fun x ↦ ?_
      rw [one_mul, hN_apply x]
      have hsq : ‖x.ofLp 1‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        nlinarith [sq_nonneg ‖x.ofLp 0‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp hsq
    · let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have he₁_norm : ‖e₁‖ = 1 := by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [e₁]
      have hle := N.l2_opNorm_mulVec e₁
      rw [he₁_norm, mul_one] at hle
      have hNe₁ : ‖(toEuclideanLin (𝕜 := ℂ) (m := Fin 2) (n := Fin 2)).trans
          LinearMap.toContinuousLinearMap N e₁‖ = 1 := by
        rw [hN_apply e₁]
        simp [e₁]
      exact hNe₁.symm.trans_le hle
  refine isSynchronousNetwork_of_mu_gt_log_bound (by decide) Real.pi_div_two_pos hμ_pos hnn htree
    hdeadbeat hQ hN hSchur ?_
  rw [hnorm_BKA, hre2, hnorm_N]
  have hsum2 : (∑ k ∈ Finset.range 2, (1 : ℝ) ^ k) = 2 := by
    simp
  rw [one_mul, hsum2]
  exact hμ

end MainTheorem

end Papers.arxiv_2308_10237

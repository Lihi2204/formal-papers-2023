module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Chenzheng Guo, Jing Zhao, Qiao-Li Dong, "A stochastic two-step inertial Bregman proximal
alternating linearized minimization algorithm for nonconvex and nonsmooth problems",
arXiv:2307.05287 (v1), https://arxiv.org/abs/2307.05287. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2307_05287.Estimators
public import Papers.arxiv_2307_05287.Minibatch

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL1
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# SAGA Variance Bounds for STiBPALM

Formalizes the SAGA variance-reduction analysis (Appendix A, Lemmas A.2–A.4, and the SAGA half of
Proposition 3.1) for `arXiv:2307.05287v1` under standard Lean axioms.

## Source correspondence & errata
- Prop. 3.1: `isVarianceReducedEstimator_saga`,
  `isVarianceReducedEstimator_saga_of_gamma_ge`.
- Lemma A.2 (`\label{lem52}`, `(A.3)`–`(A.8)`): `saga_mse_x_bound`, `saga_l1_x_bound`,
  `saga_mse_y_bound`, `saga_mse_y_bound_of_ge`, `saga_l1_y_bound`, `saga_l1_y_bound_of_ge`.
- `(A.9)`, Lemmas A.3–A.4: `sagaV`, `vUpsilon_sagaV_eq`,
  `vGamma_sagaV_eq`, `saga_geom_decay`, `saga_estimator_conv`.
- Errata: in `(A.7)`–`(A.8)` and Prop. 3.1, `‖x_{k+1} - x_k‖²` carries `8 M² / b` without `γ²`, so
  `V₁ = 16 N² γ² / b` and `V₂ = 4 N γ / √b` require `1 ≤ 2 γ²`; we prove unconditional sharp bounds
  `V₁ = 8 N² max 1 (2 γ²) / b`, `V₂ = 4 N max (1 / √2) γ / √b` and unsquared `Γ_k` in `(A.9)`.
-/

public section

open Filter InnerProductSpace MeasureTheory Set
open scoped ENNReal NNReal Topology RealInnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2307_05287

/-! ### 1. SAGA Execution Setup and Variance-Tracking Vector -/

/-- Uniform `b`-element minibatch sampling without replacement from `Fin n`, independent of `m`. -/
structure IsUniformMinibatch {n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (m : MeasurableSpace Ω) (μ : @Measure Ω mΩ) (b : ℕ) (I : Ω → Finset (Fin n)) : Prop where
  /-- Almost surely `I ω` is a `b`-element subset of `Fin n`. -/
  ae_mem : ∀ᵐ ω ∂μ, I ω ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n))
  /-- Level sets `{ω | I ω = B}` are `mΩ`-measurable. -/
  measurableSet_eq : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
    MeasurableSet[mΩ] {ω | I ω = B}
  /-- Level sets `{ω | I ω = B}` are independent of `m`. -/
  indep : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
    ∀ A, MeasurableSet[m] A → μ (A ∩ {ω | I ω = B}) = μ A * μ {ω | I ω = B}
  /-- Uniform probability `μ.real {ω | I ω = B} = ((powersetCard b univ).card : ℝ)⁻¹`. -/
  prob_eq : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
    μ.real {ω | I ω = B} = ((Finset.powersetCard b (Finset.univ : Finset (Fin n))).card : ℝ)⁻¹

/-- Stochastic execution predicate for the SAGA gradient estimator in STiBPALM along a bounded
iterate sequence `z` with intermediate filtration `ℱ k ≤ ℱx k ≤ ℱ (k + 1)`. -/
structure IsSAGARun {n : ℕ} {Ex Ey : Type*}
    [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
    [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule) (b : ℕ)
    (ℱ ℱx : Filtration ℕ mΩ) (μ : Measure Ω)
    (z : ℕ → Ω → BlockSpace Ex Ey) (estX : ℕ → Ω → Ex) (estY : ℕ → Ω → Ey)
    (Ix Iy : ℕ → Ω → Finset (Fin n))
    (φ : ℕ → Fin n → Ω → Ex) (ξ : ℕ → Fin n → Ω → Ey) (M L : ℝ) : Prop where
  /-- Minibatch size lower bound `1 ≤ b`. -/ hb1 : 1 ≤ b
  /-- Minibatch size upper bound `b ≤ n`. -/ hbn : b ≤ n
  /-- Strict positivity `0 < M`. -/ hM_pos : 0 < M
  /-- Trajectory partial-gradient Lipschitz bound. -/ hA41 : Assumption41 P z L
  /-- Lower filtration inclusion `ℱ k ≤ ℱx k`. -/ hℱ_le_ℱx : ∀ k, ℱ k ≤ ℱx k
  /-- Upper filtration inclusion `ℱx k ≤ ℱ (k + 1)`. -/ hℱx_le_succ : ∀ k, ℱx k ≤ ℱ (k + 1)
  /-- Strong adaptedness of `z` to `ℱ`. -/ adapted_z : StronglyAdapted ℱ z
  /-- `x_{k+1}` is `ℱx k`-strongly measurable. -/
  sm_x_succ_ℱx : ∀ k, StronglyMeasurable[ℱx k] (fun ω ↦ (z (k + 1) ω).fst)
  /-- Adaptedness of `φ`. -/ adapted_φ : ∀ j, StronglyAdapted ℱ (fun k ω ↦ φ k j ω)
  /-- Adaptedness of `ξ`. -/ adapted_ξ : ∀ j, StronglyAdapted ℱ (fun k ω ↦ ξ k j ω)
  /-- Initialization `φ_0^j = x_0`. -/ φ_zero : ∀ j ω, φ 0 j ω = (z 0 ω).fst
  /-- Initialization `ξ_0^j = y_0`. -/ ξ_zero : ∀ j ω, ξ 0 j ω = (z 0 ω).snd
  /-- SAGA `x`-table update `(A.1)`. -/
  φ_succ : ∀ k j ω, φ (k + 1) j ω =
    sagaUpdateTable (Ix k ω) (fun i ↦ φ k i ω) (extrapX sched (fun m ↦ (z m ω).fst) k) j
  /-- SAGA `y`-table update `(A.1)`. -/
  ξ_succ : ∀ k j ω, ξ (k + 1) j ω =
    sagaUpdateTable (Iy k ω) (fun i ↦ ξ k i ω) (extrapY sched (fun m ↦ (z m ω).snd) k) j
  /-- SAGA `x`-gradient estimator `(A.1)`. -/
  estX_eq : ∀ k ω, estX k ω = sagaGradX P.gradHX b (Ix k ω) (fun j ↦ φ k j ω)
    (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd
  /-- SAGA `y`-gradient estimator `(A.1)`. -/
  estY_eq : ∀ k ω, estY k ω = sagaGradY P.gradHY b (Iy k ω) (fun j ↦ ξ k j ω)
    (z (k + 1) ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k)
  /-- Uniform `I_k^x` indep. of `ℱ k`. -/ unif_Ix : ∀ k, IsUniformMinibatch (ℱ k) μ b (Ix k)
  /-- Uniform `I_k^y` indep. of `ℱx k`. -/ unif_Iy : ∀ k, IsUniformMinibatch (ℱx k) μ b (Iy k)
  /-- Bounded product domain `B₁ × B₂` on which every component gradient is `M`-Lipschitz. -/
  bdd_lip : ∃ (B₁ : Set Ex) (B₂ : Set Ey), Bornology.IsBounded B₁ ∧ Bornology.IsBounded B₂ ∧
    (∀ k ω, (z k ω).fst ∈ B₁ ∧ extrapX sched (fun m ↦ (z m ω).fst) k ∈ B₁ ∧
      (z k ω).snd ∈ B₂ ∧ extrapY sched (fun m ↦ (z m ω).snd) k ∈ B₂) ∧
    ∀ i : Fin n, ∀ z₁ ∈ {w : BlockSpace Ex Ey | w.fst ∈ B₁ ∧ w.snd ∈ B₂},
      ∀ z₂ ∈ {w : BlockSpace Ex Ey | w.fst ∈ B₁ ∧ w.snd ∈ B₂},
        ‖mkBlock (P.gradHX i z₁.fst z₁.snd) (P.gradHY i z₁.fst z₁.snd) -
          mkBlock (P.gradHX i z₂.fst z₂.snd) (P.gradHY i z₂.fst z₂.snd)‖ ≤ M * ‖z₁ - z₂‖

section SharedVars
variable {n : ℕ} {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey] {Ω : Type*}

section SagaV
variable (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule) (b : ℕ)
  (z : ℕ → Ω → BlockSpace Ex Ey) (φ : ℕ → Fin n → Ω → Ex) (ξ : ℕ → Fin n → Ω → Ey)

/-- SAGA variance-tracking vector `v_k ∈ ℝ^{n+n}` matching `(A.9)`. -/
noncomputable def sagaV (k : ℕ) (i : Fin (n + n)) (ω : Ω) : ℝ :=
  Fin.addCases
    (fun j ↦ (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHX j
      (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd - P.gradHX j (φ k j ω) (z k ω).snd‖)
    (fun j ↦ 2 * (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHY j
      (z k ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖) i

/-- Definitional unfolding of `sagaV`. -/
theorem sagaV_def (k : ℕ) (i : Fin (n + n)) (ω : Ω) :
    sagaV P sched b z φ ξ k i ω = Fin.addCases
      (fun j ↦ (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHX j
        (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd - P.gradHX j (φ k j ω) (z k ω).snd‖)
      (fun j ↦ 2 * (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHY j (z k ω).fst
        (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖) i := by rfl

@[simp, grind =] theorem sagaV_castAdd (k : ℕ) (j : Fin n) (ω : Ω) :
    sagaV P sched b z φ ξ k (Fin.castAdd n j) ω = (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHX j
      (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd - P.gradHX j (φ k j ω) (z k ω).snd‖ := by
  rw [sagaV_def, Fin.addCases_left]

/-- Second-block entry of `sagaV` at index `Fin.natAdd n j`. -/
theorem sagaV_natAdd (k : ℕ) (j : Fin n) (ω : Ω) :
    sagaV P sched b z φ ξ k (Fin.natAdd n j) ω = 2 * (Real.sqrt ((b : ℝ) * n))⁻¹ * ‖P.gradHY j
      (z k ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ := by
  rw [sagaV_def, Fin.addCases_right]

/-- Pointwise nonnegativity of `sagaV`. -/
theorem sagaV_nonneg (k : ℕ) (i : Fin (n + n)) (ω : Ω) : 0 ≤ sagaV P sched b z φ ξ k i ω :=
  Fin.addCases (fun _ ↦ by rw [sagaV_castAdd]; positivity)
    (fun _ ↦ by rw [sagaV_natAdd]; positivity) i

private noncomputable abbrev sumVx2 (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin n, (sagaV P sched b z φ ξ k (Fin.castAdd n j) ω) ^ 2
private noncomputable abbrev sumVy2 (k : ℕ) (ω : Ω) : ℝ :=
  ∑ j : Fin n, (sagaV P sched b z φ ξ k (Fin.natAdd n j) ω) ^ 2
private lemma sumVx2_eq (k : ℕ) (ω : Ω) : sumVx2 P sched b z φ ξ k ω = (1 / ((b : ℝ) * n)) *
    ∑ j : Fin n, ‖P.gradHX j (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd -
      P.gradHX j (φ k j ω) (z k ω).snd‖ ^ 2 := by
  dsimp only [sumVx2]; simp_rw [sagaV_castAdd, mul_pow, inv_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)), ← Finset.mul_sum, one_div]
private lemma sumVy2_eq (k : ℕ) (ω : Ω) : sumVy2 P sched b z φ ξ k ω = (4 / ((b : ℝ) * n)) *
    ∑ j : Fin n, ‖P.gradHY j (z k ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k) -
      P.gradHY j (z k ω).fst (ξ k j ω)‖ ^ 2 := by
  dsimp only [sumVy2]; simp_rw [sagaV_natAdd, mul_pow, inv_pow,
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg b) (Nat.cast_nonneg n)), ← Finset.mul_sum]; ring
private lemma sum_sagaV_natAdd (k : ℕ) (ω : Ω) : ∑ j : Fin n, sagaV P sched b z φ ξ k
    (Fin.natAdd n j) ω = (2 / Real.sqrt ((b : ℝ) * n)) * ∑ j : Fin n, ‖P.gradHY j (z k ω).fst
      (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ := by
  simp_rw [sagaV_natAdd, mul_assoc, ← Finset.mul_sum]; ring

/-- Exact formula `(A.9)` for `Υ_k = vUpsilon (n + n) (sagaV ...) k ω`. -/
theorem vUpsilon_sagaV_eq (k : ℕ) (ω : Ω) :
    vUpsilon (n + n) (sagaV P sched b z φ ξ) k ω = (1 / ((b : ℝ) * n)) * ∑ j : Fin n,
      (‖P.gradHX j (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd -
          P.gradHX j (φ k j ω) (z k ω).snd‖ ^ 2 +
        4 * ‖P.gradHY j (z k ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k) -
          P.gradHY j (z k ω).fst (ξ k j ω)‖ ^ 2) := by
  rw [vUpsilon_def, Fin.sum_univ_add, show _ + _ = sumVx2 P sched b z φ ξ k ω +
    sumVy2 P sched b z φ ξ k ω from rfl, sumVx2_eq, sumVy2_eq, Finset.sum_add_distrib,
    ← Finset.mul_sum]; ring

/-- Repaired formula `(A.9)` for `Γ_k = vGamma (n + n) (sagaV ...) k ω` (unsquared norms). -/
theorem vGamma_sagaV_eq (k : ℕ) (ω : Ω) :
    vGamma (n + n) (sagaV P sched b z φ ξ) k ω = (1 / Real.sqrt ((b : ℝ) * n)) * ∑ j : Fin n,
      (‖P.gradHX j (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd -
          P.gradHX j (φ k j ω) (z k ω).snd‖ +
        2 * ‖P.gradHY j (z k ω).fst (extrapY sched (fun m ↦ (z m ω).snd) k) -
          P.gradHY j (z k ω).fst (ξ k j ω)‖) := by
  rw [vGamma_def, Fin.sum_univ_add, sum_sagaV_natAdd]
  simp_rw [sagaV_castAdd, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
end SagaV

/-! ### 2. Internal Algebraic, Conditional Jensen, Boundedness, and Integrability Helpers -/

variable {mΩ : MeasurableSpace Ω} {P : StandingAssumptions n Ex Ey} {sched : InertialSchedule}
  {b : ℕ} {ℱ ℱx : Filtration ℕ mΩ} {μ : Measure Ω} {z : ℕ → Ω → BlockSpace Ex Ey}
  {estX : ℕ → Ω → Ex} {estY : ℕ → Ω → Ey} {Ix Iy : ℕ → Ω → Finset (Fin n)}
  {φ : ℕ → Fin n → Ω → Ex} {ξ : ℕ → Fin n → Ω → Ey} {M L : ℝ}

private abbrev uPt (sched : InertialSchedule) (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) :=
  extrapX sched (fun m ↦ (z m ω).fst) k
private abbrev vPt (sched : InertialSchedule) (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) :=
  extrapY sched (fun m ↦ (z m ω).snd) k
private abbrev gxDiff (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (φ : ℕ → Fin n → Ω → Ex) (k : ℕ) (j : Fin n) (ω : Ω) :=
  P.gradHX j (uPt sched z k ω) (z k ω).snd - P.gradHX j (φ k j ω) (z k ω).snd
private abbrev gy1Diff (P : StandingAssumptions n Ex Ey) (sched : InertialSchedule)
    (z : ℕ → Ω → BlockSpace Ex Ey) (ξ : ℕ → Fin n → Ω → Ey) (k : ℕ) (j : Fin n) (ω : Ω) :=
  P.gradHY j (z (k + 1) ω).fst (vPt sched z k ω) - P.gradHY j (z (k + 1) ω).fst (ξ k j ω)
private noncomputable abbrev d2 (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) : ℝ :=
  ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
    ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2
private noncomputable abbrev d1 (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) : ℝ :=
  ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
    ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖

private lemma norm_sub_le_two_mul {E : Type*} [SeminormedAddCommGroup E] {a b : E} {G : ℝ}
    (ha : ‖a‖ ≤ G) (hb : ‖b‖ ≤ G) : ‖a - b‖ ≤ 2 * G := (norm_sub_le a b).trans (by linarith)
private lemma norm_sub_sq_le_eps {E : Type*} [SeminormedAddCommGroup E] {ε : ℝ} (hε : 0 < ε)
    (a b c : E) : ‖a - c‖ ^ 2 ≤ (1 + ε) * ‖a - b‖ ^ 2 + (1 + ε⁻¹) * ‖b - c‖ ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [sub_add_sub_cancel] using norm_add_le (a - b) (b - c)) 2
  have hmul : (Real.sqrt ε * ‖a - b‖ - (Real.sqrt ε)⁻¹ * ‖b - c‖) ^ 2 =
      ε * ‖a - b‖ ^ 2 - 2 * ‖a - b‖ * ‖b - c‖ + ε⁻¹ * ‖b - c‖ ^ 2 := by
    rw [sub_sq, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hε.le]; field_simp
  linarith [sq_nonneg (Real.sqrt ε * ‖a - b‖ - (Real.sqrt ε)⁻¹ * ‖b - c‖)]
private lemma norm_sub_sq_le_eps2 {E : Type*} [SeminormedAddCommGroup E] {ε u v : ℝ} (hε : 0 < ε)
    {a b c d : E} (hab : ‖a - b‖ ^ 2 ≤ u) (hcd : ‖c - d‖ ^ 2 ≤ v) :
    ‖a - d‖ ^ 2 ≤ (1 + ε) ^ 2 * ‖b - c‖ ^ 2 + (1 + ε) * (1 + ε⁻¹) * v + (1 + ε⁻¹) * u := by
  have h1 := norm_sub_sq_le_eps hε d b a; rw [norm_sub_rev d a, norm_sub_rev d b, norm_sub_rev b a]
    at h1
  have h2 := mul_le_mul_of_nonneg_left (norm_sub_sq_le_eps hε b c d) (by positivity : 0 ≤ 1 + ε)
  nlinarith [mul_le_mul_of_nonneg_left hcd (by positivity : 0 ≤ (1 + ε) * (1 + ε⁻¹)),
    mul_le_mul_of_nonneg_left hab (by positivity : 0 ≤ 1 + ε⁻¹)]
private lemma norm_sub_sq_le_four {E : Type*} [SeminormedAddCommGroup E] (a b c d e : E) :
    ‖a - e‖ ^ 2 ≤ 4 * ‖a - b‖ ^ 2 + 4 * ‖b - c‖ ^ 2 + 4 * ‖c - d‖ ^ 2 + 4 * ‖d - e‖ ^ 2 := by
  linarith [norm_sub_sq_le_eps one_pos a c e, norm_sub_sq_le_eps one_pos a b c,
    norm_sub_sq_le_eps one_pos c d e]
private lemma scaled_sum_le {n b : ℕ} (hb : 0 < (b : ℝ)) (hn : 0 < (n : ℝ)) {s α β : ℝ}
    (hs : 0 ≤ s) {f g : Fin n → ℝ} (hle : ∀ j, f j ≤ α * g j + β) :
    (s / ((b : ℝ) * n)) * ∑ j : Fin n, f j ≤
      (s * α / ((b : ℝ) * n)) * (∑ j : Fin n, g j) + s * β / b := by
  have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hle j)
    (div_nonneg hs (mul_nonneg hb.le hn.le))
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at h1; exact h1.trans_eq (by field_simp [hb.ne', hn.ne'])
private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) : Real.sqrt (∑ i ∈ s, (a i) ^ 2) ≤ ∑ i ∈ s, a i := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg ha)]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_sq]; nlinarith [ha x (Finset.mem_cons_self x t),
      Finset.sum_nonneg (s := t) fun i hi ↦ ha i (Finset.mem_cons_of_mem hi),
      ih fun i hi ↦ ha i (Finset.mem_cons_of_mem hi)]
private lemma sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
  nlinarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
private lemma sqrt_sq_add_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Real.sqrt (a ^ 2 + (b ^ 2 + c ^ 2)) ≤ a + (b + c) :=
  (Real.sqrt_le_left (by positivity)).mpr (by nlinarith)
private lemma one_div_sqrt_two_le_of_sq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : 1 ≤ 2 * γ ^ 2) :
    1 / Real.sqrt 2 ≤ γ := (div_le_iff₀ (Real.sqrt_pos.mpr zero_lt_two)).mpr
  (le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith) (by positivity))
private lemma gradHY_lip_sq (j : Fin n) {x : Ex} (y₁ y₂ : Ey) (hL : P.lipX x ≤ L) :
    ‖P.gradHY j x y₁ - P.gradHY j x y₂‖ ^ 2 ≤ L ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
  simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
    ((P.lip_gradHY j x y₁ y₂).trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))) 2
private lemma saga_decay_setup {b n : ℕ} {M L γ₁ γ₂ t ε B : ℝ} (hb1 : 1 ≤ b) (hbn : b ≤ n)
    (hM : 0 < M) (hL : 0 < L) (ht : t = (b : ℝ) / n) (hε : ε = t / 6)
    (hB : B = (n : ℝ) * max M L ^ 2 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) / b ^ 2) :
    0 < ε ∧ t ≤ 1 ∧ (1 + ε) ^ 2 * (1 - t) ≤ 1 - (b : ℝ) / (2 * n) ∧
      (1 + ε) ^ 3 * (1 - t) ≤ 1 - (b : ℝ) / (2 * n) ∧
      (2 + ε + 3 * (1 + 2 * γ₁ ^ 2)) * ((1 + ε⁻¹) * M ^ 2 / b) ≤ 42 * B ∧
      (6 * (γ₁ ^ 2 + γ₂ ^ 2)) * ((1 + ε⁻¹) * M ^ 2 / b) ≤ 42 * B ∧
      (4 * ((1 + ε) * (2 + ε) * (1 - t))) * ((1 + ε⁻¹) * M ^ 2 / b) ≤ 56 * B ∧
      (12 * (1 + 2 * γ₁ ^ 2)) * ((1 + ε⁻¹) * L ^ 2 / b) ≤ 84 * B ∧
      (24 * (γ₁ ^ 2 + γ₂ ^ 2)) * ((1 + ε⁻¹) * L ^ 2 / b) ≤ 168 * B := by
  subst ht hε hB; set t : ℝ := (b : ℝ) / n
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr hb1; have hbn_r : (b : ℝ) ≤ n := Nat.cast_le.mpr hbn
  have hn : (0 : ℝ) < n := hb.trans_le hbn_r; have ht0 : 0 < t := div_pos hb hn
  have ht1 : t ≤ 1 := (div_le_one hn).mpr hbn_r; have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hinv : 1 + (t / 6)⁻¹ ≤ 7 * n / b := by
    rw [show (t / 6)⁻¹ = 6 * n / b by dsimp [t]; field_simp [hb.ne', hn.ne']]
    linarith [(one_le_div hb).mpr hbn_r, show 7 * (n : ℝ) / b = n / b + 6 * n / b by ring]
  have hcb : ∀ {a c k K : ℝ}, 7 * c = k → 0 ≤ a → a ≤ c * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) → 0 ≤ K →
      K ≤ max M L → a * ((1 + (t / 6)⁻¹) * K ^ 2 / b) ≤
        k * ((n : ℝ) * max M L ^ 2 * (1 + 2 * γ₁ ^ 2 + γ₂ ^ 2) / b ^ 2) :=
    fun hk h0 ha hK0 hK ↦ (div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul ha hinv
      (by positivity) (h0.trans ha)) (pow_le_pow_left₀ hK0 hK 2) (sq_nonneg _)
      (mul_nonneg (h0.trans ha) (by positivity))) hb.le).trans_eq' (by ring)
      |>.trans_eq (by rw [← hk]; ring)
  have hhalf : 1 - t / 2 = 1 - (b : ℝ) / (2 * n) := by dsimp [t]; ring
  have hq := sq_nonneg γ₁; have hr := sq_nonneg γ₂; have ht2 := sq_nonneg t
  have ht3 := pow_nonneg ht0.le 3; have ht4 := pow_nonneg ht0.le 4
  exact ⟨by positivity, ht1, by rw [← hhalf]; ring_nf; linarith, by rw [← hhalf]; ring_nf; linarith,
    hcb (by norm_num : (7 : ℝ) * 6 = 42) (by positivity) (by linarith) hM.le (le_max_left _ _),
    hcb (by norm_num : (7 : ℝ) * 6 = 42) (by positivity) (by linarith) hM.le (le_max_left _ _),
    hcb (by norm_num : (7 : ℝ) * 8 = 56) (by positivity) (by ring_nf; linarith) hM.le
      (le_max_left _ _),
    hcb (by norm_num : (7 : ℝ) * 12 = 84) (by positivity) (by linarith) hL.le (le_max_right _ _),
    hcb (by norm_num : (7 : ℝ) * 24 = 168) (by positivity) (by linarith) hL.le (le_max_right _ _)⟩
section
omit [InnerProductSpace ℝ Ex] [CompleteSpace Ex] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
private lemma norm_fst_sub_sq_le (a b : BlockSpace Ex Ey) : ‖a.fst - b.fst‖ ^ 2 ≤ ‖a - b‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (by simpa [WithLp.sub_fst] using norm_fst_le_block (a - b)) 2
private lemma norm_snd_sub_sq_le (a b : BlockSpace Ex Ey) : ‖a.snd - b.snd‖ ^ 2 ≤ ‖a - b‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (by simpa [WithLp.sub_snd] using norm_snd_le_block (a - b)) 2
private lemma histAt_proj_sub_sq_le (z₀ : ℕ → BlockSpace Ex Ey) (j₁ j₂ : ℤ) :
    ‖histAt (fun m ↦ (z₀ m).fst) j₁ - histAt (fun m ↦ (z₀ m).fst) j₂‖ ^ 2 ≤
      ‖histAt z₀ j₁ - histAt z₀ j₂‖ ^ 2 ∧
    ‖histAt (fun m ↦ (z₀ m).snd) j₁ - histAt (fun m ↦ (z₀ m).snd) j₂‖ ^ 2 ≤
      ‖histAt z₀ j₁ - histAt z₀ j₂‖ ^ 2 := by
  have h : ∀ j, histAt (fun m ↦ (z₀ m).fst) j = (histAt z₀ j).fst ∧
      histAt (fun m ↦ (z₀ m).snd) j = (histAt z₀ j).snd := fun j ↦ by
    simp only [histAt_def]; split_ifs <;> exact ⟨rfl, rfl⟩
  rw [(h j₁).1, (h j₂).1, (h j₁).2, (h j₂).2]
  exact ⟨norm_fst_sub_sq_le _ _, norm_snd_sub_sq_le _ _⟩
end
private lemma extrap_diff_sq_le {E : Type*} [SeminormedAddCommGroup E]
    {u x : ℕ → E} {γ₁ γ₂ a b c : ℝ} (k : ℕ)
    (hu : ∀ j, ‖u j - x j‖ ^ 2 ≤ 2 * γ₁ ^ 2 * ‖x j - histAt x ((j : ℤ) - 1)‖ ^ 2 +
      2 * γ₂ ^ 2 * ‖histAt x ((j : ℤ) - 1) - histAt x ((j : ℤ) - 2)‖ ^ 2)
    (ha : ‖x (k + 1) - x k‖ ^ 2 ≤ a) (hb : ‖x k - histAt x ((k : ℤ) - 1)‖ ^ 2 ≤ b)
    (hc : ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖ ^ 2 ≤ c) :
    ‖u (k + 1) - u k‖ ^ 2 ≤ 3 * (1 + 2 * γ₁ ^ 2) * a + 6 * (γ₁ ^ 2 + γ₂ ^ 2) * (b + c) := by
  have h1 := norm_sub_sq_le_eps (show (0 : ℝ) < 2 by norm_num) (u (k + 1)) (x (k + 1)) (u k)
  have h2 := norm_sub_sq_le_eps one_pos (x (k + 1)) (x k) (u k); rw [norm_sub_rev (x k) (u k)] at h2
  have hu1 := hu (k + 1); rw [show (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) by omega,
    show (((k + 1 : ℕ) : ℤ) - 2) = (k : ℤ) - 1 by omega, histAt_natCast] at hu1
  nlinarith [hu k, sq_nonneg γ₁, sq_nonneg γ₂,
    sq_nonneg ‖histAt x ((k : ℤ) - 1) - histAt x ((k : ℤ) - 2)‖]
omit [CompleteSpace Ex] [CompleteSpace Ey] in
private lemma extrap_block_diff_sq_le (z : ℕ → Ω → BlockSpace Ex Ey) (k : ℕ) (ω : Ω) :
    ‖uPt sched z (k + 1) ω - uPt sched z k ω‖ ^ 2 ≤
      3 * (1 + 2 * sched.γ₁ ^ 2) * ‖z (k + 1) ω - z k ω‖ ^ 2 +
      6 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) * d2 z k ω ∧
    ‖vPt sched z (k + 1) ω - vPt sched z k ω‖ ^ 2 ≤
      3 * (1 + 2 * sched.γ₁ ^ 2) * ‖z (k + 1) ω - z k ω‖ ^ 2 +
      6 * (sched.γ₁ ^ 2 + sched.γ₂ ^ 2) * d2 z k ω := by
  have hp1 := histAt_proj_sub_sq_le (fun m ↦ z m ω) k ((k : ℤ) - 1)
  have hp2 := histAt_proj_sub_sq_le (fun m ↦ z m ω) ((k : ℤ) - 1) ((k : ℤ) - 2)
  simp only [d2, histAt_natCast] at hp1 ⊢
  exact ⟨extrap_diff_sq_le k (norm_extrapX_sub_sq_le sched _) (norm_fst_sub_sq_le _ _) hp1.1 hp2.1,
    extrap_diff_sq_le k (norm_extrapY_sub_sq_le sched _) (norm_snd_sub_sq_le _ _) hp1.2 hp2.2⟩
private lemma sm_grad_pair {m : MeasurableSpace Ω} (P : StandingAssumptions n Ex Ey) (i : Fin n)
    {fx : Ω → Ex} {fy : Ω → Ey} (hfx : StronglyMeasurable[m] fx) (hfy : StronglyMeasurable[m] fy) :
    StronglyMeasurable[m] (fun ω ↦ P.gradHX i (fx ω) (fy ω)) ∧
      StronglyMeasurable[m] (fun ω ↦ P.gradHY i (fx ω) (fy ω)) := by
  let e := WithLp.homeomorphProd 2 Ex Ey
  have hc := ((P.continuous_gradHTerm i).comp ((show (fun w : Ex × Ey ↦ mkBlock w.1 w.2) = e.symm
    from funext fun _ ↦ e.injective (by rw [Homeomorph.apply_symm_apply, ← Homeomorph.coe_toEquiv,
      WithLp.toEquiv_homeomorphProd, mkBlock_def]; rfl)) ▸ e.symm.continuous))
    |>.comp_stronglyMeasurable (hfx.prodMk hfy)
  exact ⟨by simpa only [Function.comp_apply, mkBlock_fst, mkBlock_snd] using
      (WithLp.continuous_fst 2 Ex Ey).comp_stronglyMeasurable hc,
    by simpa only [Function.comp_apply, mkBlock_fst, mkBlock_snd] using
      (WithLp.continuous_snd 2 Ex Ey).comp_stronglyMeasurable hc⟩
private lemma sm_extrap_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : ℕ → Ω → E} (hx : StronglyAdapted ℱ x) (c₁ c₂ : ℝ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ x k ω + c₁ • (x k ω - histAt (fun m ↦ x m ω) ((k : ℤ) - 1)) +
      c₂ • (histAt (fun m ↦ x m ω) ((k : ℤ) - 1) - histAt (fun m ↦ x m ω) ((k : ℤ) - 2))) :=
  ((hx k).add (((hx k).sub (StronglyMeasurable.histAt hx k 1)).const_smul c₁)).add
    (((StronglyMeasurable.histAt hx k 1).sub (StronglyMeasurable.histAt hx k 2)).const_smul c₂)
private lemma norm_minibatch_sub_avg_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Fin n → E} {C : ℝ} {B : Finset (Fin n)} (hn : 0 < n) (hb1 : 1 ≤ b) (hB : B.card = b)
    (hg : ∀ j, ‖g j‖ ≤ C) : ‖(b : ℝ)⁻¹ • ∑ i ∈ B, g i - (n : ℝ)⁻¹ • ∑ j : Fin n, g j‖ ≤ 2 * C := by
  have havg : ∀ (s : Finset (Fin n)) (m : ℕ), 0 < (m : ℝ) → s.card = m →
      ‖(m : ℝ)⁻¹ • ∑ i ∈ s, g i‖ ≤ C := fun s m hm hc ↦ by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm.le)]
    exact (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ hg i))
      (inv_nonneg.mpr hm.le)).trans_eq (by
        rw [Finset.sum_const, hc, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul])
  exact norm_sub_le_two_mul (havg B b (Nat.cast_pos.mpr hb1) hB)
    (havg Finset.univ n (Nat.cast_pos.mpr hn) (by simp))
private lemma ae_eq_sum_indicator {m : MeasurableSpace Ω} {I : Ω → Finset (Fin n)}
    (hI : IsUniformMinibatch m μ b I) (fB : Finset (Fin n) → Ω → ℝ) :
    (fun ω ↦ fB (I ω) ω) =ᵐ[μ] fun ω ↦ ∑ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
      {ω' | I ω' = B}.indicator (fB B) ω := by
  filter_upwards [hI.ae_mem] with ω hω
  rw [Finset.sum_eq_single (I ω) (fun B _ hne ↦ Set.indicator_of_notMem (by simp [hne.symm]) _)
    (fun hnot ↦ absurd hω hnot), Set.indicator_of_mem rfl]
private lemma condExp_fun_add {m : MeasurableSpace Ω} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) : μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω :=
  condExp_add hf hg m
private lemma condExp_fun_mul {m : MeasurableSpace Ω} (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω := condExp_smul c f m

section Prob
variable [IsProbabilityMeasure μ]
private lemma condExp_le_sqrt_condExp_sq {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {f : Ω → ℝ}
    (hf_nn : ∀ ω, 0 ≤ f ω) (hf_int : Integrable f μ) (hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) μ) :
    μ[f | m] ≤ᵐ[μ] fun ω ↦ Real.sqrt (μ[fun ω' ↦ (f ω') ^ 2 | m] ω) := by
  have hq : ∀ q : ℚ, ∀ᵐ ω ∂μ, 2 * (q : ℝ) * μ[f | m] ω - (q : ℝ) ^ 2 ≤
      μ[fun ω' ↦ (f ω') ^ 2 | m] ω := fun q ↦ by
    have hq1 := hf_int.const_mul (2 * (q : ℝ)); have hq2 := integrable_const (μ := μ) ((q : ℝ) ^ 2)
    filter_upwards [condExp_sub hq1 hq2 m, condExp_fun_mul (μ := μ) (m := m) (2 * (q : ℝ)) f,
      condExp_mono (hq1.sub hq2) hf2_int (ae_of_all _ fun ω ↦ by
        dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (f ω - q)]) (m := m)] with ω h1 h2 h4
    dsimp only [Pi.sub_apply] at h1 h4
    linarith [congr_fun (condExp_const hm ((q : ℝ) ^ 2) (μ := μ)) ω]
  filter_upwards [ae_all_iff.mpr hq, condExp_nonneg (m := m) (ae_of_all μ hf_nn)] with ω hω _
  refine Real.le_sqrt_of_sq_le ?_; by_contra hlt; push Not at hlt
  set a := μ[f | m] ω; set c := μ[fun ω' ↦ (f ω') ^ 2 | m] ω
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show a - Real.sqrt (a ^ 2 - c) < a by
    linarith [Real.sqrt_pos.mpr (sub_pos.mpr hlt)])
  nlinarith [hω q, (sq_lt_sq' (by linarith) (by linarith) : (a - q) ^ 2 < _).trans_eq
    (Real.sq_sqrt (sub_pos.mpr hlt).le)]
private lemma integral_le_sqrt_integral_sq {f : Ω → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun ω ↦ (f ω) ^ 2) μ) : ∫ ω, f ω ∂μ ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂μ) := by
  refine Real.le_sqrt_of_sq_le ?_; set c := ∫ ω, f ω ∂μ
  have h1 : Integrable (fun ω ↦ (f ω) ^ 2 - 2 * c * f ω) μ := hf2.sub (hf.const_mul _)
  have h0 := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg (f ω - c)
  rw [show (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ ((f ω) ^ 2 - 2 * c * f ω) + c ^ 2 by ext ω; ring,
    integral_add h1 (integrable_const _), integral_sub hf2 (hf.const_mul _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at h0
  dsimp only [c] at h0; linarith
private lemma integrable_norm_and_sq_of_bdd {E : Type*} [SeminormedAddCommGroup E] {f : Ω → E}
    (hf_sm : StronglyMeasurable f) {C : ℝ} (hC : ∀ ω, ‖f ω‖ ≤ C) :
    Integrable (fun ω ↦ ‖f ω‖) μ ∧ Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  ⟨.mono' (integrable_const C) hf_sm.norm.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hC ω),
   .mono' (integrable_const (C ^ 2)) (hf_sm.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun ω ↦
    by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hC ω) 2)⟩
private lemma minibatch_err_props {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {I : Ω → Finset (Fin n)} {g : Fin n → Ω → E} {C : ℝ}
    (hb1 : 1 ≤ b) (hbn : b ≤ n) (hI : IsUniformMinibatch m μ b I)
    (hg_sm : ∀ j, StronglyMeasurable[m] (g j)) (hg_bdd : ∀ j ω, ‖g j ω‖ ≤ C) :
    (Integrable (fun ω ↦ ‖(b : ℝ)⁻¹ • (∑ i ∈ I ω, g i ω) - (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω‖) μ ∧
      Integrable (fun ω ↦ ‖(b : ℝ)⁻¹ • (∑ i ∈ I ω, g i ω) - (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω‖ ^ 2)
        μ) ∧
    μ[fun ω ↦ ‖(b : ℝ)⁻¹ • (∑ i ∈ I ω, g i ω) - (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω‖ ^ 2 | m] ≤ᵐ[μ]
      fun ω ↦ (1 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖g j ω‖ ^ 2 := by
  let hB : Finset (Fin n) → Ω → ℝ := fun B ω ↦
    ‖(b : ℝ)⁻¹ • (∑ i ∈ B, g i ω) - (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω‖
  have hsmB : ∀ B : Finset (Fin n), StronglyMeasurable[m]
      (fun ω ↦ (b : ℝ)⁻¹ • (∑ i ∈ B, g i ω) - (n : ℝ)⁻¹ • ∑ j : Fin n, g j ω) := fun B ↦
    ((Finset.stronglyMeasurable_fun_sum B fun i _ ↦ hg_sm i).const_smul _).sub
      ((Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ hg_sm j).const_smul _)
  have hi : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
      Integrable (hB B) μ ∧ Integrable (fun ω ↦ (hB B ω) ^ 2) μ := fun B hBm ↦
    integrable_norm_and_sq_of_bdd ((hsmB B).mono hm) (C := 2 * C) fun ω ↦
      norm_minibatch_sub_avg_le (by omega) hb1 (Finset.mem_powersetCard.mp hBm).2 (hg_bdd · ω)
  refine ⟨⟨(integrable_finsetSum _ fun B hBm ↦ (hi B hBm).1.indicator
      (hI.measurableSet_eq B hBm)).congr (ae_eq_sum_indicator hI hB).symm,
    (integrable_finsetSum _ fun B hBm ↦ (hi B hBm).2.indicator
      (hI.measurableSet_eq B hBm)).congr (ae_eq_sum_indicator hI fun B ω ↦ (hB B ω) ^ 2).symm⟩, ?_⟩
  filter_upwards [condExp_finset_indep_eq_sum hm hI.ae_mem hI.measurableSet_eq hI.indep hI.prob_eq
    (g := fun B ω ↦ (hB B ω) ^ 2) (fun B _ ↦ (hsmB B).norm.pow 2) (fun B hBm ↦ (hi B hBm).2)]
    with ω hω
  rw [hω, ← Finset.mul_sum]; exact avg_powersetCard_norm_sub_sq_le hb1 hbn (g · ω)
private lemma condExp_le_table_decay_add {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {I : Ω → Finset (Fin n)} {h : Fin n → Ω → ℝ} {f g : Ω → ℝ} {c : ℝ} (hbn : b ≤ n)
    (hI : IsUniformMinibatch m μ b I) (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hh_sm : ∀ j, StronglyMeasurable[m] (h j)) (hh_int : ∀ j, Integrable (h j) μ)
    (hle : ∀ ω, f ω ≤ c * (∑ j : Fin n, if j ∉ I ω then h j ω else 0) + g ω) :
    μ[f | m] ≤ᵐ[μ] fun ω ↦ c * (1 - (b : ℝ) / n) * (∑ j : Fin n, h j ω) + μ[g | m] ω := by
  let fB : Finset (Fin n) → Ω → ℝ := fun B ω ↦ ∑ j : Fin n, if j ∉ B then h j ω else 0
  have hfB : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)), Integrable (fB B) μ :=
    fun B _ ↦ integrable_finsetSum _ fun j _ ↦ by by_cases hj : j ∈ B <;> simp [hj, hh_int j]
  have hint : Integrable (fun ω ↦ fB (I ω) ω) μ := (integrable_finsetSum _ fun B hBm ↦
    (hfB B hBm).indicator (hI.measurableSet_eq B hBm)).congr (ae_eq_sum_indicator hI fB).symm
  filter_upwards [condExp_mono (m := m) hf_int ((hint.const_mul c).add hg_int) (ae_of_all _ hle),
    condExp_fun_add (m := m) (hint.const_mul c) hg_int, condExp_fun_mul (μ := μ) (m := m) c _,
    condExp_finset_indep_eq_sum hm hI.ae_mem hI.measurableSet_eq hI.indep hI.prob_eq (fun B _ ↦
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
        by_cases hj : j ∈ B <;> simp [hj, stronglyMeasurable_const, hh_sm j]) hfB]
    with ω hmo ha hs hdec
  have hsum : μ[fun ω' ↦ fB (I ω') ω' | m] ω = (1 - (b : ℝ) / n) * ∑ j : Fin n, h j ω := by
    rw [hdec, ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun j _ ↦ sum_powersetCard_ite_notMem (b := b) j (h j ω),
      ← Finset.mul_sum, ← mul_assoc, mul_comm (1 - (b : ℝ) / n),
      inv_mul_cancel_left₀ (Nat.cast_pos.mpr (card_powersetCard_univ_pos hbn)).ne']
  have hmo' : μ[f | m] ω ≤ μ[fun ω' ↦ c * fB (I ω') ω' + g ω' | m] ω := hmo
  rw [hsum, ← mul_assoc] at hs; linarith
private lemma condExp_add_det_smul {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {det h : Ω → ℝ} (c : ℝ)
    (hdet_sm : StronglyMeasurable[m] det) (hdet_int : Integrable det μ) (hh_int : Integrable h μ) :
    μ[fun ω ↦ det ω + c * h ω | m] =ᵐ[μ] fun ω ↦ det ω + c * μ[h | m] ω := by
  filter_upwards [condExp_fun_add (m := m) hdet_int (hh_int.const_mul c),
    condExp_fun_mul (μ := μ) (m := m) c h] with ω ha hs
  linarith [congr_fun (condExp_of_stronglyMeasurable hm hdet_sm hdet_int) ω]
private lemma condExp_tower_add_smul {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₁₂ : m₁ ≤ m₂)
    (hm₂ : m₂ ≤ mΩ) {f det h : Ω → ℝ} (c : ℝ) (hdet_sm : StronglyMeasurable[m₁] det)
    (hdet_int : Integrable det μ) (hh_int : Integrable h μ)
    (hle : μ[f | m₂] ≤ᵐ[μ] fun ω ↦ det ω + c * h ω) :
    μ[f | m₁] ≤ᵐ[μ] fun ω ↦ det ω + c * μ[h | m₁] ω := by
  filter_upwards [condExp_condExp_of_le (μ := μ) (f := f) hm₁₂ hm₂,
    condExp_mono (m := m₁) integrable_condExp (hdet_int.add (hh_int.const_mul c)) hle,
    condExp_add_det_smul hm₁ c hdet_sm hdet_int hh_int] with ω h1 hmo heq
  have hmo' : μ[μ[f | m₂] | m₁] ω ≤ μ[fun ω' ↦ det ω' + c * h ω' | m₁] ω := hmo; linarith
end Prob

section RunProb
variable (hrun : IsSAGARun P sched b ℱ ℱx μ z estX estY Ix Iy φ ξ M L)
include hrun
private lemma IsSAGARun.sm_x (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ (z k ω).fst) :=
  (WithLp.continuous_fst 2 Ex Ey).comp_stronglyMeasurable (hrun.adapted_z k)
private lemma IsSAGARun.sm_y (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ (z k ω).snd) :=
  (WithLp.continuous_snd 2 Ex Ey).comp_stronglyMeasurable (hrun.adapted_z k)
private lemma IsSAGARun.sm_u (k : ℕ) : StronglyMeasurable[ℱ k] (uPt sched z k) :=
  (show uPt sched z k = _ from funext fun _ ↦ extrapX_def sched _ k) ▸
    sm_extrap_aux (E := Ex) (fun m ↦ hrun.sm_x m) (sched.γ₁seq k) (sched.γ₂seq k) k
private lemma IsSAGARun.sm_v (k : ℕ) : StronglyMeasurable[ℱ k] (vPt sched z k) :=
  (show vPt sched z k = _ from funext fun _ ↦ extrapY_def sched _ k) ▸
    sm_extrap_aux (E := Ey) (fun m ↦ hrun.sm_y m) (sched.μ₁seq k) (sched.μ₂seq k) k
variable [IsProbabilityMeasure μ]
private lemma IsSAGARun.bdd_and_lip :
    ∃ (B₁ : Set Ex) (B₂ : Set Ey) (R G : ℝ),
      (∀ k ω, (z k ω).fst ∈ B₁ ∧ uPt sched z k ω ∈ B₁ ∧ (z k ω).snd ∈ B₂ ∧ vPt sched z k ω ∈ B₂) ∧
      (∀ k j ω, φ k j ω ∈ B₁ ∧ ξ k j ω ∈ B₂) ∧ (∀ j ω, ‖histAt (fun m ↦ z m ω) j‖ ≤ R) ∧
      (∀ i : Fin n, ∀ x ∈ B₁, ∀ y ∈ B₂, ‖P.gradHX i x y‖ ≤ G ∧ ‖P.gradHY i x y‖ ≤ G) ∧
      (∀ i : Fin n, ∀ x₁ ∈ B₁, ∀ y₁ ∈ B₂, ∀ x₂ ∈ B₁, ∀ y₂ ∈ B₂,
        ‖P.gradHX i x₁ y₁ - P.gradHX i x₂ y₂‖ ^ 2 ≤ M ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) ∧
        ‖P.gradHY i x₁ y₁ - P.gradHY i x₂ y₂‖ ^ 2 ≤ M ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hmem, hlip⟩ := hrun.bdd_lip
  obtain ⟨ω₀⟩ : Nonempty Ω := by_contra fun h ↦ one_ne_zero (α := ℝ≥0∞) (by
    rw [not_nonempty_iff] at h; simpa [Set.eq_empty_of_isEmpty] using (measure_univ (μ := μ)).symm)
  set z₀ := z 0 ω₀; obtain ⟨r₁, hr₁⟩ := hB₁.subset_closedBall (0 : Ex)
  obtain ⟨r₂, hr₂⟩ := hB₂.subset_closedBall (0 : Ey); set R := max r₁ 0 + max r₂ 0
  have hbm : ∀ w : BlockSpace Ex Ey, w.fst ∈ B₁ → w.snd ∈ B₂ → ‖w‖ ≤ R := fun w h1 h2 ↦
    (norm_block_le_add w).trans (add_le_add
      ((by simpa [Metric.mem_closedBall] using hr₁ h1 : ‖w.fst‖ ≤ r₁).trans (le_max_left _ _))
      ((by simpa [Metric.mem_closedBall] using hr₂ h2 : ‖w.snd‖ ≤ r₂).trans (le_max_left _ _)))
  let g0 := fun j ↦ mkBlock (P.gradHX j z₀.fst z₀.snd) (P.gradHY j z₀.fst z₀.snd)
  have hmb : ∀ {x y}, x ∈ B₁ → y ∈ B₂ → mkBlock x y ∈ {w : BlockSpace Ex Ey | w.fst ∈ B₁ ∧
      w.snd ∈ B₂} ∧ ‖mkBlock x y‖ ≤ R := fun hx hy ↦ ⟨by simp [mkBlock_fst, mkBlock_snd, hx, hy],
    hbm _ (by simp [mkBlock_fst, hx]) (by simp [mkBlock_snd, hy])⟩
  refine ⟨B₁, B₂, R, (∑ i : Fin n, ‖g0 i‖) + M * (2 * R), hmem, fun k j ω ↦ by
      induction k with
      | zero => rw [hrun.φ_zero, hrun.ξ_zero]; exact ⟨(hmem 0 ω).1, (hmem 0 ω).2.2.1⟩
      | succ k ih => rw [hrun.φ_succ, hrun.ξ_succ, sagaUpdateTable_def, sagaUpdateTable_def]
                     exact ⟨by split_ifs; exacts [(hmem k ω).2.1, ih.1],
                       by split_ifs; exacts [(hmem k ω).2.2.2, ih.2]⟩,
    fun j ω ↦ by simp only [histAt_def]; split_ifs <;> exact hbm _ (hmem _ ω).1 (hmem _ ω).2.2.1,
    fun i x hx y hy ↦ ?_, fun i x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ ?_⟩
  · have htri := (norm_le_norm_sub_add _ (g0 i)).trans (add_le_add
      ((hlip i _ (hmb hx hy).1 z₀ ⟨(hmem 0 ω₀).1, (hmem 0 ω₀).2.2.1⟩).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le_two_mul (hmb hx hy).2
          (hbm z₀ (hmem 0 ω₀).1 (hmem 0 ω₀).2.2.1)) hrun.hM_pos.le))
      (Finset.single_le_sum (f := fun j ↦ ‖g0 j‖) (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)))
    simp only [mkBlock_fst, mkBlock_snd] at htri; rw [add_comm] at htri
    exact ⟨by simpa [mkBlock_fst] using (norm_fst_le_block _).trans htri,
      by simpa [mkBlock_snd] using (norm_snd_le_block _).trans htri⟩
  · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hlip i _ (hmb hx₁ hy₁).1 _ (hmb hx₂ hy₂).1) 2
    simp only [mul_pow, norm_block_sub_sq, mkBlock_fst, mkBlock_snd] at h1
    exact ⟨by linarith [sq_nonneg ‖P.gradHY i x₁ y₁ - P.gradHY i x₂ y₂‖],
      by linarith [sq_nonneg ‖P.gradHX i x₁ y₁ - P.gradHX i x₂ y₂‖]⟩
private lemma IsSAGARun.sm_bdd_gx (k : ℕ) :
    (∀ j, StronglyMeasurable[ℱ k] (gxDiff P sched z φ k j)) ∧
      ∃ C, ∀ j ω, ‖gxDiff P sched z φ k j ω‖ ≤ C := by
  obtain ⟨_, _, _, G, hmem, htab, _, hBG, _⟩ := hrun.bdd_and_lip
  exact ⟨fun j ↦ (sm_grad_pair P j (hrun.sm_u k) (hrun.sm_y k)).1.sub
      (sm_grad_pair P j (hrun.adapted_φ j k) (hrun.sm_y k)).1, 2 * G, fun j ω ↦ norm_sub_le_two_mul
      (hBG j _ (hmem k ω).2.1 _ (hmem k ω).2.2.1).1 (hBG j _ (htab k j ω).1 _ (hmem k ω).2.2.1).1⟩
private lemma IsSAGARun.sm_bdd_gy1 (k : ℕ) :
    (∀ j, StronglyMeasurable[ℱx k] (gy1Diff P sched z ξ k j)) ∧
      ∃ C, ∀ j ω, ‖gy1Diff P sched z ξ k j ω‖ ≤ C := by
  obtain ⟨_, _, _, G, hmem, htab, _, hBG, _⟩ := hrun.bdd_and_lip
  exact ⟨fun j ↦ (sm_grad_pair P j (hrun.sm_x_succ_ℱx k)
      ((hrun.sm_v k).mono (hrun.hℱ_le_ℱx k))).2.sub (sm_grad_pair P j (hrun.sm_x_succ_ℱx k)
      ((hrun.adapted_ξ j k).mono (hrun.hℱ_le_ℱx k))).2, 2 * G, fun j ω ↦ norm_sub_le_two_mul
      (hBG j _ (hmem (k + 1) ω).1 _ (hmem k ω).2.2.2).2
      (hBG j _ (hmem (k + 1) ω).1 _ (htab k j ω).2).2⟩
private lemma IsSAGARun.sm_sagaV (k : ℕ) (i : Fin (n + n)) :
    StronglyMeasurable[ℱ k] (fun ω ↦ sagaV P sched b z φ ξ k i ω) :=
  Fin.addCases (fun j ↦ by simp_rw [sagaV_castAdd]; exact ((hrun.sm_bdd_gx k).1 j).norm.const_mul _)
    (fun j ↦ by simp_rw [sagaV_natAdd]; exact (((sm_grad_pair P j (hrun.sm_x k) (hrun.sm_v k)).2.sub
      (sm_grad_pair P j (hrun.sm_x k) (hrun.adapted_ξ j k)).2).norm).const_mul _) i
private lemma IsSAGARun.sm_sumVy2 (k : ℕ) : StronglyMeasurable[ℱ k] (sumVy2 P sched b z φ ξ k) :=
  Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ (hrun.sm_sagaV k (Fin.natAdd n j)).pow 2
private lemma IsSAGARun.estX_props (k : ℕ) :
    (Integrable (fun ω ↦ ‖estX k ω - P.fullGradHX (uPt sched z k ω) (z k ω).snd‖) μ ∧
      Integrable (fun ω ↦ ‖estX k ω - P.fullGradHX (uPt sched z k ω) (z k ω).snd‖ ^ 2) μ) ∧
    μ[fun ω ↦ ‖estX k ω - P.fullGradHX (uPt sched z k ω) (z k ω).snd‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖gxDiff P sched z φ k j ω‖ ^ 2 := by
  obtain ⟨hsm, _, hC⟩ := hrun.sm_bdd_gx k
  simpa only [show ∀ ω, estX k ω - P.fullGradHX (uPt sched z k ω) (z k ω).snd =
      (b : ℝ)⁻¹ • (∑ i ∈ Ix k ω, gxDiff P sched z φ k i ω) -
      (n : ℝ)⁻¹ • ∑ j : Fin n, gxDiff P sched z φ k j ω from fun ω ↦ by
    rw [hrun.estX_eq, sagaGradX_def, StandingAssumptions.fullGradHX_def, one_div, one_div]
    simp_rw [Finset.sum_sub_distrib, smul_sub]; abel] using
    minibatch_err_props (b := b) (μ := μ) (ℱ.le k) hrun.hb1 hrun.hbn (hrun.unif_Ix k) hsm hC
private lemma IsSAGARun.estY_props (k : ℕ) :
    (Integrable (fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖) μ ∧
      Integrable (fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖ ^ 2) μ) ∧
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖ ^ 2 | ℱx k] ≤ᵐ[μ]
      fun ω ↦ (1 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖gy1Diff P sched z ξ k j ω‖ ^ 2 := by
  obtain ⟨hsm, _, hC⟩ := hrun.sm_bdd_gy1 k
  simpa only [show ∀ ω, estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω) =
      (b : ℝ)⁻¹ • (∑ i ∈ Iy k ω, gy1Diff P sched z ξ k i ω) -
      (n : ℝ)⁻¹ • ∑ j : Fin n, gy1Diff P sched z ξ k j ω from fun ω ↦ by
    rw [hrun.estY_eq, sagaGradY_def, StandingAssumptions.fullGradHY_def, one_div, one_div]
    simp_rw [Finset.sum_sub_distrib, smul_sub]; abel] using
    minibatch_err_props (b := b) (μ := μ) ((hrun.hℱx_le_succ k).trans (ℱ.le (k + 1)))
      hrun.hb1 hrun.hbn (hrun.unif_Iy k) hsm hC
private lemma IsSAGARun.integrable_hist_diff (k a c : ℕ) :
    Integrable (fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) -
        histAt (fun m ↦ z m ω) ((k : ℤ) - c)‖) μ ∧
      Integrable (fun ω ↦ ‖histAt (fun m ↦ z m ω) ((k : ℤ) - a) -
        histAt (fun m ↦ z m ω) ((k : ℤ) - c)‖ ^ 2) μ := by
  obtain ⟨_, _, R, _, _, _, hhist, _, _⟩ := hrun.bdd_and_lip
  exact integrable_norm_and_sq_of_bdd (((StronglyMeasurable.histAt hrun.adapted_z k a).mono
    (ℱ.le k)).sub ((StronglyMeasurable.histAt hrun.adapted_z k c).mono (ℱ.le k))) (C := 2 * R)
    fun ω ↦ norm_sub_le_two_mul (hhist _ ω) (hhist _ ω)
private lemma IsSAGARun.integrable_z_diff (k : ℕ) :
    Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖) μ ∧
      Integrable (fun ω ↦ ‖z (k + 1) ω - z k ω‖ ^ 2) μ := by
  simpa only [Nat.cast_zero, sub_zero, Nat.cast_one, show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
    histAt_natCast] using hrun.integrable_hist_diff (k + 1) 0 1
private lemma IsSAGARun.integrable_sagaV (k : ℕ) (i : Fin (n + n)) :
    Integrable (fun ω ↦ sagaV P sched b z φ ξ k i ω) μ ∧
      Integrable (fun ω ↦ (sagaV P sched b z φ ξ k i ω) ^ 2) μ := by
  obtain ⟨_, _, _, G, hmem, htab, _, hBG, _⟩ := hrun.bdd_and_lip
  have heq : ∀ ω, ‖sagaV P sched b z φ ξ k i ω‖ = sagaV P sched b z φ ξ k i ω := fun ω ↦
    Real.norm_of_nonneg (sagaV_nonneg _ _ _ _ _ _ _ _ _)
  simpa only [heq] using integrable_norm_and_sq_of_bdd (μ := μ) ((hrun.sm_sagaV k i).mono (ℱ.le k))
    (C := 2 * (Real.sqrt ((b : ℝ) * n))⁻¹ * (2 * G)) fun ω ↦ by
      rw [heq ω]; have hs := inv_nonneg.mpr (Real.sqrt_nonneg ((b : ℝ) * n))
      refine Fin.addCases (fun j ↦ by
        rw [sagaV_castAdd]; nlinarith [norm_sub_le_two_mul (hBG j _ (hmem k ω).2.1 _
          (hmem k ω).2.2.1).1 (hBG j _ (htab k j ω).1 _ (hmem k ω).2.2.1).1,
          norm_nonneg (gxDiff P sched z φ k j ω)]) (fun j ↦ by
        rw [sagaV_natAdd]; nlinarith [norm_sub_le_two_mul (hBG j _ (hmem k ω).1 _
          (hmem k ω).2.2.2).2 (hBG j _ (hmem k ω).1 _ (htab k j ω).2).2]) i
private lemma IsSAGARun.int_sumV2 (k : ℕ) :
    Integrable (sumVx2 P sched b z φ ξ k) μ ∧ Integrable (sumVy2 P sched b z φ ξ k) μ :=
  ⟨integrable_finsetSum Finset.univ fun j _ ↦ (hrun.integrable_sagaV k (Fin.castAdd n j)).2,
   integrable_finsetSum Finset.univ fun j _ ↦ (hrun.integrable_sagaV k (Fin.natAdd n j)).2⟩
private lemma IsSAGARun.sm_and_int_d (k : ℕ) : StronglyMeasurable[ℱ k] (d2 z k) ∧
    Integrable (d2 z k) μ ∧ StronglyMeasurable[ℱ k] (d1 z k) ∧ Integrable (d1 z k) μ := by
  let hh := StronglyMeasurable.histAt hrun.adapted_z k; let hi := hrun.integrable_hist_diff k
  have hh0 := hh 0; have hi0 := hi 0 1; have hi1 := hi 1 2
  simp only [Nat.cast_zero, sub_zero] at hh0 hi0
  exact ⟨((hh0.sub (hh 1)).norm.pow 2).add (((hh 1).sub (hh 2)).norm.pow 2), hi0.2.add hi1.2,
    (hh0.sub (hh 1)).norm.add ((hh 1).sub (hh 2)).norm, hi0.1.add hi1.1⟩

/-! ### 3. Main SAGA Variance Bounds (Lemmas A.2–A.4 and Proposition 3.1) -/

/-- **SAGA `x`-block conditional MSE bound (Lemma A.2, `(A.3)`)**. -/
theorem saga_mse_x_bound (k : ℕ) :
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ ^ 2 | ℱ k]
      ≤ᵐ[μ] fun ω ↦ (1 / ((b : ℝ) * n)) * ∑ j : Fin n,
        ‖P.gradHX j (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd -
          P.gradHX j (φ k j ω) (z k ω).snd‖ ^ 2 := (hrun.estX_props k).2

/-- **SAGA `x`-block conditional `L¹` bound (Lemma A.2, `(A.4)`)**. -/
theorem saga_l1_x_bound (k : ℕ) :
    μ[fun ω ↦
      ‖estX k ω - P.fullGradHX (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd‖ | ℱ k]
      ≤ᵐ[μ] fun ω ↦ (1 / Real.sqrt ((b : ℝ) * n)) * ∑ j : Fin n,
        ‖P.gradHX j (extrapX sched (fun m ↦ (z m ω).fst) k) (z k ω).snd -
          P.gradHX j (φ k j ω) (z k ω).snd‖ := by
  have herr := (hrun.estX_props k).1
  filter_upwards [condExp_le_sqrt_condExp_sq (ℱ.le k) (fun _ ↦ norm_nonneg _) herr.1 herr.2,
    saga_mse_x_bound hrun k] with ω h1 h2
  refine (h1.trans (Real.sqrt_le_sqrt h2)).trans ?_
  rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, ← one_div]
  exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_le_sum _ fun _ _ ↦ norm_nonneg _) (by positivity)

private lemma saga_cond_x_mse_y_bound (k : ℕ) :
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖ ^ 2 | ℱx k] ≤ᵐ[μ]
      fun ω ↦ sumVy2 P sched b z φ ξ k ω +
        (8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b) *
          (‖z (k + 1) ω - z k ω‖ ^ 2 + d2 z k ω) := by
  obtain ⟨_, _, _, _, hmem, htab, _, _, hlip⟩ := hrun.bdd_and_lip
  have hb : (0 : ℝ) < b := Nat.cast_pos.mpr hrun.hb1
  let N := max M L; let γ := max sched.γ₁ sched.γ₂; let V₁ := 8 * N ^ 2 * max 1 (2 * γ ^ 2) / b
  have hM2 := pow_le_pow_left₀ hrun.hM_pos.le (le_max_left M L) 2
  have hL2 := pow_le_pow_left₀ hrun.hA41.L_pos.le (le_max_right M L) 2
  have hc1 : 8 * M ^ 2 / b ≤ V₁ :=
    div_le_div_of_nonneg_right (by nlinarith [le_max_left (1 : ℝ) (2 * γ ^ 2)]) hb.le
  have hc2 : 4 * (M ^ 2 + L ^ 2) * (2 * γ ^ 2) / b ≤ V₁ := div_le_div_of_nonneg_right
    (by nlinarith [le_max_right (1 : ℝ) (2 * γ ^ 2), sq_nonneg γ]) hb.le
  filter_upwards [(hrun.estY_props k).2] with ω hω
  refine hω.trans ?_; rw [sumVy2_eq]
  set xk := (z k ω).fst; set xk1 := (z (k + 1) ω).fst
  set yk := (z k ω).snd; set vk := vPt sched z k ω
  have hsum := scaled_sum_le hb (Nat.cast_pos.mpr P.hn) zero_le_one (α := 4)
    (β := 8 * M ^ 2 * ‖xk1 - xk‖ ^ 2 + 4 * (M ^ 2 + L ^ 2) * ‖vk - yk‖ ^ 2)
    (f := fun j ↦ ‖P.gradHY j xk1 vk - P.gradHY j xk1 (ξ k j ω)‖ ^ 2)
    (g := fun j ↦ ‖P.gradHY j xk vk - P.gradHY j xk (ξ k j ω)‖ ^ 2) fun j ↦ by
      have ht1 := (hlip j xk1 (hmem (k + 1) ω).1 vk (hmem k ω).2.2.2 xk (hmem k ω).1 yk
        (hmem k ω).2.2.1).2
      have ht2 := gradHY_lip_sq (P := P) (L := L) j yk vk (hrun.hA41.lip_le k ω).2.1
      have ht4 := (hlip j xk (hmem k ω).1 (ξ k j ω) (htab k j ω).2 xk1 (hmem (k + 1) ω).1
        (ξ k j ω) (htab k j ω).2).2
      rw [norm_sub_rev yk vk] at ht2
      rw [norm_sub_rev xk xk1, sub_self, norm_zero, zero_pow two_ne_zero, add_zero] at ht4
      linarith [norm_sub_sq_le_four (P.gradHY j xk1 vk) (P.gradHY j xk yk) (P.gradHY j xk vk)
        (P.gradHY j xk (ξ k j ω)) (P.gradHY j xk1 (ξ k j ω))]
  have hvk : ‖vk - yk‖ ^ 2 ≤ 2 * γ ^ 2 * d2 z k ω := by
    have hy1 := (histAt_proj_sub_sq_le (fun m ↦ z m ω) k ((k : ℤ) - 1)).2
    have hy2 := (histAt_proj_sub_sq_le (fun m ↦ z m ω) ((k : ℤ) - 1) ((k : ℤ) - 2)).2
    rw [histAt_natCast] at hy1; dsimp only [d2]; rw [mul_add]
    exact (norm_extrapY_sub_sq_le sched (fun m ↦ (z m ω).snd) k).trans (add_le_add
      (mul_le_mul (by linarith [pow_le_pow_left₀ sched.γ₁_nonneg (le_max_left _ sched.γ₂) 2])
        hy1 (sq_nonneg _) (by positivity))
      (mul_le_mul (by linarith [pow_le_pow_left₀ sched.γ₂_nonneg (le_max_right sched.γ₁ _) 2])
        hy2 (sq_nonneg _) (by positivity)))
  have hd2 : 0 ≤ d2 z k ω := by dsimp [d2]; positivity
  rw [one_mul, one_mul, show (8 * M ^ 2 * ‖xk1 - xk‖ ^ 2 + 4 * (M ^ 2 + L ^ 2) * ‖vk - yk‖ ^ 2) / b
    = (8 * M ^ 2 / b) * ‖xk1 - xk‖ ^ 2 + (4 * (M ^ 2 + L ^ 2) / b) * ‖vk - yk‖ ^ 2 by ring] at hsum
  dsimp only [V₁, N, γ, gy1Diff, vPt, xk, xk1, yk, vk] at hc1 hc2 hvk hsum ⊢
  nlinarith [norm_fst_sub_sq_le (z (k + 1) ω) (z k ω), sq_nonneg ‖z (k + 1) ω - z k ω‖,
    show 0 ≤ 8 * M ^ 2 / b by positivity,
    (mul_le_mul_of_nonneg_left hvk (by positivity : 0 ≤ 4 * (M ^ 2 + L ^ 2) / b)).trans
      ((mul_le_mul_of_nonneg_right hc2 hd2).trans_eq' (by ring))]

/-- **SAGA `y`-block conditional MSE bound** (unconditional sharp constant). -/
theorem saga_mse_y_bound (k : ℕ) :
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (4 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖P.gradHY j (z k ω).fst
          (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ ^ 2 +
      (8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2) := by
  let c₁ : ℝ := 8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b
  have hd := hrun.sm_and_int_d k
  filter_upwards [condExp_tower_add_smul
    (f := fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖ ^ 2)
    (det := fun ω ↦ sumVy2 P sched b z φ ξ k ω + c₁ * d2 z k ω)
    (ℱ.le k) (hrun.hℱ_le_ℱx k) ((hrun.hℱx_le_succ k).trans (ℱ.le (k + 1))) c₁
    ((hrun.sm_sumVy2 k).add (hd.1.const_mul c₁)) ((hrun.int_sumV2 k).2.add (hd.2.1.const_mul c₁))
    (hrun.integrable_z_diff k).2 ((saga_cond_x_mse_y_bound hrun k).mono fun ω hω ↦ by
      dsimp only [c₁]; linarith)] with ω hω
  rw [sumVy2_eq] at hω; dsimp only [c₁, d2] at hω; linarith

/-- **SAGA `y`-block conditional MSE bound under `1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2`**. -/
theorem saga_mse_y_bound_of_ge (hγ : 1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2) (k : ℕ) :
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY sched (fun m ↦ (z m ω).snd) k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (4 / ((b : ℝ) * n)) * ∑ j : Fin n, ‖P.gradHY j (z k ω).fst
          (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ ^ 2 +
      (16 * max M L ^ 2 * max sched.γ₁ sched.γ₂ ^ 2 / b) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2) := by
  simpa only [show 8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b =
    16 * max M L ^ 2 * max sched.γ₁ sched.γ₂ ^ 2 / b by rw [max_eq_right hγ]; ring] using
    saga_mse_y_bound hrun k

/-- **SAGA `y`-block conditional `L¹` bound** (unconditional sharp constant). -/
theorem saga_l1_y_bound (k : ℕ) :
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY sched (fun m ↦ (z m ω).snd) k)‖ | ℱ k] ≤ᵐ[μ] fun ω ↦
      (2 / Real.sqrt ((b : ℝ) * n)) * ∑ j : Fin n, ‖P.gradHY j (z k ω).fst
          (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ +
      (4 * max M L * max (1 / Real.sqrt 2) (max sched.γ₁ sched.γ₂) / Real.sqrt b) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖) := by
  let N := max M L; let γ := max sched.γ₁ sched.γ₂
  let c₁ : ℝ := 8 * N ^ 2 * max 1 (2 * γ ^ 2) / b
  let c₂ : ℝ := 4 * N * max (1 / Real.sqrt 2) γ / Real.sqrt b
  have hN_nn : 0 ≤ N := hrun.hM_pos.le.trans (le_max_left _ _)
  have hγ_nn : 0 ≤ γ := sched.γ₁_nonneg.trans (le_max_left _ _)
  have hc_sqrt : Real.sqrt c₁ = c₂ := by
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    have hmax : max 1 (2 * γ ^ 2) = 2 * max (1 / Real.sqrt 2) γ ^ 2 := by
      rcases le_total (1 / Real.sqrt 2) γ with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith [pow_le_pow_left₀ (by positivity) h 2])]
      · rw [max_eq_left h, max_eq_left (by nlinarith [pow_le_pow_left₀ hγ_nn h 2]), h2]; norm_num
    rw [show c₁ = c₂ ^ 2 by dsimp [c₁, c₂]; rw [hmax, div_pow, Real.sq_sqrt (by positivity)]; ring,
      Real.sqrt_sq (by dsimp [c₂]; positivity)]
  have hd := hrun.sm_and_int_d k; have herr := (hrun.estY_props k).1
  filter_upwards [condExp_tower_add_smul
    (f := fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst (vPt sched z k ω)‖)
    (det := fun ω ↦ (∑ j : Fin n, sagaV P sched b z φ ξ k (Fin.natAdd n j) ω) + c₂ * d1 z k ω)
    (ℱ.le k) (hrun.hℱ_le_ℱx k) ((hrun.hℱx_le_succ k).trans (ℱ.le (k + 1))) c₂
    ((Finset.stronglyMeasurable_fun_sum _ fun j _ ↦ hrun.sm_sagaV k _).add (hd.2.2.1.const_mul c₂))
    ((integrable_finsetSum _ fun j _ ↦ (hrun.integrable_sagaV k _).1).add (hd.2.2.2.const_mul c₂))
    (hrun.integrable_z_diff k).1 (by
      filter_upwards [condExp_le_sqrt_condExp_sq ((hrun.hℱx_le_succ k).trans (ℱ.le (k + 1)))
        (fun _ ↦ norm_nonneg _) herr.1 herr.2, saga_cond_x_mse_y_bound hrun k] with ω h1 h2
      have hsq2 : Real.sqrt (c₁ * (‖z (k + 1) ω - z k ω‖ ^ 2 + d2 z k ω)) ≤
          c₂ * (‖z (k + 1) ω - z k ω‖ + d1 z k ω) := by
        rw [Real.sqrt_mul (by dsimp [c₁]; positivity), hc_sqrt]
        exact mul_le_mul_of_nonneg_left (sqrt_sq_add_le (norm_nonneg _) (norm_nonneg _)
          (norm_nonneg _)) (by dsimp [c₂]; positivity)
      exact (h1.trans ((Real.sqrt_le_sqrt (by dsimp [c₁, N, γ]; exact h2)).trans
        ((sqrt_add_le_add_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg
          (by dsimp [c₁]; positivity) (by dsimp [d2]; positivity))).trans (add_le_add
            (sqrt_sum_sq_le_sum _ fun _ _ ↦ sagaV_nonneg _ _ _ _ _ _ _ _ _) hsq2)))).trans_eq
        (by ring))] with ω hω
  rw [sum_sagaV_natAdd] at hω; dsimp only [c₂, N, γ, d1] at hω; linarith

/-- **SAGA `y`-block conditional `L¹` bound under `1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2`**. -/
theorem saga_l1_y_bound_of_ge (hγ : 1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2) (k : ℕ) :
    μ[fun ω ↦ ‖estY k ω - P.fullGradHY (z (k + 1) ω).fst
        (extrapY sched (fun m ↦ (z m ω).snd) k)‖ | ℱ k] ≤ᵐ[μ] fun ω ↦
      (2 / Real.sqrt ((b : ℝ) * n)) * ∑ j : Fin n, ‖P.gradHY j (z k ω).fst
          (extrapY sched (fun m ↦ (z m ω).snd) k) - P.gradHY j (z k ω).fst (ξ k j ω)‖ +
      (4 * max M L * max sched.γ₁ sched.γ₂ / Real.sqrt b) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖) := by
  have hle := one_div_sqrt_two_le_of_sq (le_trans sched.γ₁_nonneg (le_max_left _ _)) hγ
  simpa only [show 4 * max M L * max (1 / Real.sqrt 2) (max sched.γ₁ sched.γ₂) / Real.sqrt b =
    4 * max M L * max sched.γ₁ sched.γ₂ / Real.sqrt b by rw [max_eq_right hle]] using
    saga_l1_y_bound hrun k

private lemma saga_geom_decay_x (k : ℕ) :
    μ[sumVx2 P sched b z φ ξ (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - (b : ℝ) / (2 * n)) * sumVx2 P sched b z φ ξ k ω +
      (42 * ((n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2)) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω + d2 z k ω) := by
  obtain ⟨_, _, _, _, hmem, htab, _, _, hlip⟩ := hrun.bdd_and_lip
  obtain ⟨hsm, _, hC⟩ := hrun.sm_bdd_gx k; set t : ℝ := (b : ℝ) / n; set ε : ℝ := t / 6
  set B : ℝ := (n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2
  obtain ⟨hε_pos, _, hdecay, _, hc1, hc2, _, _, _⟩ := saga_decay_setup (γ₁ := sched.γ₁)
    (γ₂ := sched.γ₂) hrun.hb1 hrun.hbn hrun.hM_pos hrun.hA41.L_pos (t := t) (ε := ε) (B := B)
    rfl rfl rfl
  have hpw : ∀ ω, sumVx2 P sched b z φ ξ (k + 1) ω ≤ ((1 + ε) ^ 2 / ((b : ℝ) * n)) *
      (∑ j : Fin n, if j ∉ Ix k ω then ‖gxDiff P sched z φ k j ω‖ ^ 2 else 0) +
      (42 * B * d2 z k ω + 42 * B * ‖z (k + 1) ω - z k ω‖ ^ 2) := fun ω ↦ by
    rw [sumVx2_eq]; set uk := uPt sched z k ω; set uk1 := uPt sched z (k + 1) ω
    set yk := (z k ω).snd; set yk1 := (z (k + 1) ω).snd
    have hsum := scaled_sum_le (Nat.cast_pos.mpr hrun.hb1) (Nat.cast_pos.mpr P.hn) zero_le_one
      (α := (1 + ε) ^ 2)
      (β := (2 + ε) * (1 + ε⁻¹) * M ^ 2 * ‖yk1 - yk‖ ^ 2 + (1 + ε⁻¹) * M ^ 2 * ‖uk1 - uk‖ ^ 2)
      (f := fun j ↦ ‖P.gradHX j uk1 yk1 - P.gradHX j (φ (k + 1) j ω) yk1‖ ^ 2)
      (g := fun j ↦ if j ∉ Ix k ω then ‖P.gradHX j uk yk - P.gradHX j (φ k j ω) yk‖ ^ 2 else 0)
      fun j ↦ by
        have hl1 := (hlip j (φ (k + 1) j ω) (htab (k + 1) j ω).1 yk (hmem k ω).2.2.1
          (φ (k + 1) j ω) (htab (k + 1) j ω).1 yk1 (hmem (k + 1) ω).2.2.1).1
        rw [norm_sub_rev yk yk1, sub_self, norm_zero, zero_pow two_ne_zero, zero_add] at hl1
        have h2 := norm_sub_sq_le_eps2 hε_pos (hlip j uk1 (hmem (k + 1) ω).2.1 yk1
          (hmem (k + 1) ω).2.2.1 uk (hmem k ω).2.1 yk (hmem k ω).2.2.1).1 hl1
        rw [show ‖P.gradHX j uk yk - P.gradHX j (φ (k + 1) j ω) yk‖ ^ 2 =
            if j ∉ Ix k ω then ‖P.gradHX j uk yk - P.gradHX j (φ k j ω) yk‖ ^ 2 else 0 by
          rw [hrun.φ_succ, sagaUpdateTable_def]; split_ifs <;> simp_all [uk]] at h2
        linarith [show (1 + ε) * (1 + ε⁻¹) * (M ^ 2 * ‖yk1 - yk‖ ^ 2) + (1 + ε⁻¹) *
          (M ^ 2 * (‖uk1 - uk‖ ^ 2 + ‖yk1 - yk‖ ^ 2)) =
          (2 + ε) * (1 + ε⁻¹) * M ^ 2 * ‖yk1 - yk‖ ^ 2 + (1 + ε⁻¹) * M ^ 2 * ‖uk1 - uk‖ ^ 2 by ring]
    have hu := (extrap_block_diff_sq_le (sched := sched) z k ω).1
    have hy := norm_snd_sub_sq_le (z (k + 1) ω) (z k ω)
    rw [one_mul, show 1 * ((2 + ε) * (1 + ε⁻¹) * M ^ 2 * ‖yk1 - yk‖ ^ 2 + (1 + ε⁻¹) * M ^ 2 *
        ‖uk1 - uk‖ ^ 2) / b = (2 + ε) * ((1 + ε⁻¹) * M ^ 2 / b) * ‖yk1 - yk‖ ^ 2 +
        ((1 + ε⁻¹) * M ^ 2 / b) * ‖uk1 - uk‖ ^ 2 by ring] at hsum
    dsimp only [gxDiff, uPt, uk1, uk, yk1, yk] at hsum hu hy ⊢
    nlinarith [show 0 ≤ (1 + ε⁻¹) * M ^ 2 / b by positivity,
      show 0 ≤ (2 + ε) * ((1 + ε⁻¹) * M ^ 2 / b) by positivity,
      show 0 ≤ d2 z k ω by dsimp [d2]; positivity, sq_nonneg ‖z (k + 1) ω - z k ω‖]
  have hd := hrun.sm_and_int_d k
  filter_upwards [condExp_le_table_decay_add (ℱ.le k) hrun.hbn (hrun.unif_Ix k)
      (hrun.int_sumV2 (k + 1)).1 ((hd.2.1.const_mul (42 * B)).add
        ((hrun.integrable_z_diff k).2.const_mul (42 * B))) (fun j ↦ (hsm j).norm.pow 2)
      (fun j ↦ (integrable_norm_and_sq_of_bdd ((hsm j).mono (ℱ.le k)) (hC j)).2) hpw,
    condExp_add_det_smul (ℱ.le k) (42 * B) (hd.1.const_mul (42 * B))
      (hd.2.1.const_mul (42 * B)) (hrun.integrable_z_diff k).2] with ω hω hdet
  have hω' : μ[sumVx2 P sched b z φ ξ (k + 1) | ℱ k] ω ≤ ((1 + ε) ^ 2 / ((b : ℝ) * n)) *
      (1 - (b : ℝ) / n) * (∑ j : Fin n, ‖gxDiff P sched z φ k j ω‖ ^ 2) +
      μ[fun ω' ↦ 42 * B * d2 z k ω' + 42 * B * ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω := hω
  rw [show ((1 + ε) ^ 2 / ((b : ℝ) * n)) * (1 - (b : ℝ) / n) * (∑ j : Fin n,
      ‖gxDiff P sched z φ k j ω‖ ^ 2) = ((1 + ε) ^ 2 * (1 - t)) * sumVx2 P sched b z φ ξ k ω by
    rw [sumVx2_eq]; dsimp [t]; ring] at hω'
  nlinarith [(Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ sumVx2 P sched b z φ ξ k ω)]

private lemma saga_geom_decay_y (k : ℕ) :
    μ[sumVy2 P sched b z φ ξ (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - (b : ℝ) / (2 * n)) * sumVy2 P sched b z φ ξ k ω +
      (168 * ((n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2)) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω + d2 z k ω) := by
  obtain ⟨_, _, _, _, hmem, htab, _, _, hlip⟩ := hrun.bdd_and_lip
  obtain ⟨hsm, _, hC⟩ := hrun.sm_bdd_gy1 k; set t : ℝ := (b : ℝ) / n; set ε : ℝ := t / 6
  set B : ℝ := (n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2
  obtain ⟨hε_pos, ht_le, _, hdecay, _, _, hc1, hc2, hcy1⟩ := saga_decay_setup (γ₁ := sched.γ₁)
    (γ₂ := sched.γ₂) hrun.hb1 hrun.hbn hrun.hM_pos hrun.hA41.L_pos (t := t) (ε := ε) (B := B)
    rfl rfl rfl
  let gRem : Ω → ℝ := fun ω ↦ 168 * B * d2 z k ω + 84 * B * ‖z (k + 1) ω - z k ω‖ ^ 2
  let hSub : Ω → ℝ := sumVy2 P sched b z φ ξ (k + 1) - gRem
  have hpw : ∀ ω, sumVy2 P sched b z φ ξ (k + 1) ω ≤ (4 * (1 + ε) / ((b : ℝ) * n)) *
      (∑ j : Fin n, if j ∉ Iy k ω then ‖gy1Diff P sched z ξ k j ω‖ ^ 2 else 0) + gRem ω := by
    intro ω; rw [sumVy2_eq]; set xk1 := (z (k + 1) ω).fst; set vk := vPt sched z k ω
    set vk1 := vPt sched z (k + 1) ω
    have hsum := scaled_sum_le (Nat.cast_pos.mpr hrun.hb1) (Nat.cast_pos.mpr P.hn)
      (by norm_num : (0 : ℝ) ≤ 4) (α := 1 + ε) (β := (1 + ε⁻¹) * L ^ 2 * ‖vk1 - vk‖ ^ 2)
      (f := fun j ↦ ‖P.gradHY j xk1 vk1 - P.gradHY j xk1 (ξ (k + 1) j ω)‖ ^ 2)
      (g := fun j ↦ if j ∉ Iy k ω then ‖P.gradHY j xk1 vk - P.gradHY j xk1 (ξ k j ω)‖ ^ 2 else 0)
      fun j ↦ by
        have ha := norm_sub_sq_le_eps hε_pos (P.gradHY j xk1 (ξ (k + 1) j ω))
          (P.gradHY j xk1 vk) (P.gradHY j xk1 vk1)
        rw [norm_sub_rev (P.gradHY j xk1 (ξ (k + 1) j ω)) (P.gradHY j xk1 vk1),
          norm_sub_rev (P.gradHY j xk1 (ξ (k + 1) j ω)) (P.gradHY j xk1 vk),
          norm_sub_rev (P.gradHY j xk1 vk) (P.gradHY j xk1 vk1), show ‖P.gradHY j xk1 vk -
            P.gradHY j xk1 (ξ (k + 1) j ω)‖ ^ 2 = if j ∉ Iy k ω then
              ‖P.gradHY j xk1 vk - P.gradHY j xk1 (ξ k j ω)‖ ^ 2 else 0 by
            rw [hrun.ξ_succ, sagaUpdateTable_def]; split_ifs <;> simp_all [vk]] at ha
        nlinarith [gradHY_lip_sq (P := P) (L := L) j vk1 vk (hrun.hA41.lip_le k ω).2.2,
          show 0 ≤ 1 + ε⁻¹ by positivity]
    have hv := (extrap_block_diff_sq_le (sched := sched) z k ω).2
    rw [show 4 * ((1 + ε⁻¹) * L ^ 2 * ‖vk1 - vk‖ ^ 2) / b =
        4 * ((1 + ε⁻¹) * L ^ 2 / b) * ‖vk1 - vk‖ ^ 2 by ring] at hsum
    dsimp only [gRem, gy1Diff, vPt, vk1, vk, xk1] at hsum hv ⊢
    nlinarith [show 0 ≤ (1 + ε⁻¹) * L ^ 2 / b by positivity,
      show 0 ≤ d2 z k ω by dsimp [d2]; positivity, sq_nonneg ‖z (k + 1) ω - z k ω‖]
  have hd := hrun.sm_and_int_d k; have hΔ_int := (hrun.integrable_z_diff k).2
  have hgRem : Integrable gRem μ := (hd.2.1.const_mul (168 * B)).add (hΔ_int.const_mul (84 * B))
  have hℱx_le : ℱx k ≤ mΩ := (hrun.hℱx_le_succ k).trans (ℱ.le (k + 1))
  let vy : Ω → ℝ := fun ω ↦ (1 - (b : ℝ) / (2 * n)) * sumVy2 P sched b z φ ξ k ω
  have hstep1 : μ[hSub | ℱx k] ≤ᵐ[μ] fun ω ↦ vy ω + 56 * B * ‖z (k + 1) ω - z k ω‖ ^ 2 := by
    filter_upwards [condExp_le_table_decay_add hℱx_le hrun.hbn (hrun.unif_Iy k)
        (hrun.int_sumV2 (k + 1)).2 hgRem (fun j ↦ (hsm j).norm.pow 2)
        (fun j ↦ (integrable_norm_and_sq_of_bdd ((hsm j).mono hℱx_le) (hC j)).2) hpw,
      condExp_sub (hrun.int_sumV2 (k + 1)).2 hgRem (ℱx k)] with ω hω hsub
    set xk := (z k ω).fst; set xk1 := (z (k + 1) ω).fst; set vk := vPt sched z k ω
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht_le
    have hsum := scaled_sum_le (Nat.cast_pos.mpr hrun.hb1) (Nat.cast_pos.mpr P.hn)
      (by positivity : 0 ≤ 4 * (1 + ε) * (1 - t)) (α := (1 + ε) ^ 2)
      (β := (2 + ε) * (1 + ε⁻¹) * M ^ 2 * ‖xk1 - xk‖ ^ 2)
      (f := fun j ↦ ‖P.gradHY j xk1 vk - P.gradHY j xk1 (ξ k j ω)‖ ^ 2)
      (g := fun j ↦ ‖P.gradHY j xk vk - P.gradHY j xk (ξ k j ω)‖ ^ 2) fun j ↦ by
        have hl1 := (hlip j xk (hmem k ω).1 (ξ k j ω) (htab k j ω).2 xk1 (hmem (k + 1) ω).1
          (ξ k j ω) (htab k j ω).2).2
        have hl2 := (hlip j xk1 (hmem (k + 1) ω).1 vk (hmem k ω).2.2.2 xk (hmem k ω).1 vk
          (hmem k ω).2.2.2).2
        simp only [norm_sub_rev xk xk1, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
          at hl1 hl2
        linarith [norm_sub_sq_le_eps2 hε_pos hl2 hl1, show (1 + ε) * (1 + ε⁻¹) *
          (M ^ 2 * ‖xk1 - xk‖ ^ 2) + (1 + ε⁻¹) * (M ^ 2 * ‖xk1 - xk‖ ^ 2) =
          (2 + ε) * (1 + ε⁻¹) * M ^ 2 * ‖xk1 - xk‖ ^ 2 by ring]
    have hsum' : (4 * (1 + ε) / ((b : ℝ) * n)) * (1 - (b : ℝ) / n) *
        (∑ j : Fin n, ‖P.gradHY j xk1 vk - P.gradHY j xk1 (ξ k j ω)‖ ^ 2) ≤
        ((1 + ε) ^ 3 * (1 - t)) * sumVy2 P sched b z φ ξ k ω +
        (4 * ((1 + ε) * (2 + ε) * (1 - t))) * ((1 + ε⁻¹) * M ^ 2 / b) * ‖xk1 - xk‖ ^ 2 :=
      (hsum.trans_eq (by rw [sumVy2_eq]; dsimp [t]; ring)).trans_eq' (by dsimp [t]; ring)
    dsimp only [Pi.pow_apply, Pi.sub_apply, hSub, vy, gy1Diff, vPt, xk, xk1, vk] at hω hsub hsum' ⊢
    nlinarith [norm_fst_sub_sq_le (z (k + 1) ω) (z k ω), sq_nonneg ‖z (k + 1) ω - z k ω‖,
      show 0 ≤ 4 * ((1 + ε) * (2 + ε) * (1 - t)) * ((1 + ε⁻¹) * M ^ 2 / b) by positivity,
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ sumVy2 P sched b z φ ξ k ω)]
  filter_upwards [condExp_tower_add_smul (f := hSub) (det := vy) (ℱ.le k) (hrun.hℱ_le_ℱx k) hℱx_le
      (56 * B) ((hrun.sm_sumVy2 k).const_mul _) ((hrun.int_sumV2 k).2.const_mul _) hΔ_int hstep1,
    condExp_sub (hrun.int_sumV2 (k + 1)).2 hgRem (ℱ k), condExp_add_det_smul (ℱ.le k) (84 * B)
      (hd.1.const_mul (168 * B)) (hd.2.1.const_mul (168 * B)) hΔ_int,
    condExp_nonneg (m := ℱ k) (ae_of_all μ fun ω ↦ sq_nonneg ‖z (k + 1) ω - z k ω‖)]
    with ω htw hsub hg hnn
  dsimp only [Pi.zero_apply, Pi.sub_apply, hSub, vy, gRem] at htw hsub hnn ⊢
  nlinarith [show 0 ≤ B by dsimp [B]; positivity]

/-- **Conditional geometric decay of `Υ_k` (Lemma A.3, `(A.10)`–`(A.13)`)**. -/
theorem saga_geom_decay (k : ℕ) :
    μ[vUpsilon (n + n) (sagaV P sched b z φ ξ) (k + 1) | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - (b : ℝ) / (2 * n)) * vUpsilon (n + n) (sagaV P sched b z φ ξ) k ω +
      (408 * n * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2) *
        (μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k] ω +
          ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 +
          ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖ ^ 2) := by
  rw [show vUpsilon (n + n) (sagaV P sched b z φ ξ) (k + 1) =
      fun ω ↦ sumVx2 P sched b z φ ξ (k + 1) ω + sumVy2 P sched b z φ ξ (k + 1) ω from
    funext fun ω ↦ (vUpsilon_def _ _ _ _).trans (Fin.sum_univ_add _)]
  filter_upwards [condExp_fun_add (m := ℱ k) (hrun.int_sumV2 (k + 1)).1 (hrun.int_sumV2 (k + 1)).2,
    saga_geom_decay_x hrun k, saga_geom_decay_y hrun k, condExp_nonneg (m := ℱ k)
      (ae_of_all μ fun ω ↦ sq_nonneg ‖z (k + 1) ω - z k ω‖)] with ω hadd hx hy hnn
  rw [(vUpsilon_def _ _ _ _).trans (Fin.sum_univ_add _)]
  dsimp only [Pi.zero_apply, sumVx2, sumVy2, d2] at hx hy hnn ⊢
  set B := (n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2
  nlinarith [show 0 ≤ B by positivity,
    show 408 * (n : ℝ) * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2 = 408 * B by
      dsimp [B]; ring,
    sq_nonneg ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖,
    sq_nonneg ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 1) - histAt (fun m ↦ z m ω) ((k : ℤ) - 2)‖]

/-- **Estimator convergence (Lemma A.4, `(A.14)`–`(A.15)`)**: if `𝔼 ‖z_k - z_{k-1}‖² → 0`, then
`𝔼 Υ_k → 0` and `𝔼 Γ_k → 0` as `k → ∞`. -/
theorem saga_estimator_conv
    (hstep : Tendsto (fun k : ℕ ↦
      ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ ω, vUpsilon (n + n) (sagaV P sched b z φ ξ) k ω ∂μ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ ∫ ω, vGamma (n + n) (sagaV P sched b z φ ξ) k ω ∂μ) atTop (𝓝 0) := by
  let u : ℕ → ℝ := fun k ↦ ∫ ω, vUpsilon (n + n) (sagaV P sched b z φ ξ) k ω ∂μ
  let d : ℕ → ℝ := fun k ↦
    ∫ ω, ‖histAt (fun m ↦ z m ω) k - histAt (fun m ↦ z m ω) ((k : ℤ) - 1)‖ ^ 2 ∂μ
  let C : ℝ := 408 * n * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2
  let r : ℝ := 1 - (b : ℝ) / (2 * n); let a : ℕ → ℝ := fun k ↦ C * (d (k + 1) + d k + d (k - 1))
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr P.hn
  have hr0 : 0 ≤ r := sub_nonneg.mpr ((div_le_one (by positivity)).mpr
    (by linarith [Nat.cast_le (α := ℝ).mpr hrun.hbn]))
  have hr1 : r < 1 := sub_lt_self 1 (div_pos (Nat.cast_pos.mpr hrun.hb1) (by positivity))
  have hint_u : ∀ k, Integrable (vUpsilon (n + n) (sagaV P sched b z φ ξ) k) μ := fun k ↦
    (funext fun ω ↦ vUpsilon_def _ _ _ _ : vUpsilon (n + n) _ k = _) ▸
      integrable_finsetSum _ fun i _ ↦ (hrun.integrable_sagaV k i).2
  have hrec : ∀ k, u (k + 1) ≤ r * u k + a k := fun k ↦ by
    have hi0 := (hrun.integrable_hist_diff k 0 1).2; have hi1 := (hrun.integrable_hist_diff k 1 2).2
    simp only [Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat] at hi0 hi1
    let cz : Ω → ℝ := μ[fun ω' ↦ ‖z (k + 1) ω' - z k ω'‖ ^ 2 | ℱ k]
    have hf2 : Integrable (fun ω ↦ C * (cz ω + d2 z k ω)) μ :=
      ((integrable_condExp (f := _)).add (hrun.sm_and_int_d k).2.1).const_mul C
    have hmono := integral_mono_ae
      (integrable_condExp (f := vUpsilon (n + n) (sagaV P sched b z φ ξ) (k + 1)) (m := ℱ k))
      (((hint_u k).const_mul r).add hf2) ((saga_geom_decay hrun k).mono fun ω hω ↦ by
        dsimp only [Pi.add_apply, cz, d2, r, C]; linarith)
    simp only [Pi.add_apply] at hmono
    rwa [integral_condExp (ℱ.le k), integral_add ((hint_u k).const_mul r) hf2, integral_const_mul,
      integral_const_mul, integral_add integrable_condExp (hrun.sm_and_int_d k).2.1,
      show ∫ ω, cz ω ∂μ + ∫ ω, d2 z k ω ∂μ = d (k + 1) + d k + d (k - 1) by
        dsimp only [d2]; rw [integral_add hi0 hi1, integral_condExp (ℱ.le k), ← add_assoc]
        refine congrArg₂ (· + ·) (congrArg (· + _) (integral_congr_ae (ae_of_all _ fun ω ↦ by
          dsimp only; rw [show (((k + 1 : ℕ) : ℤ) - 1) = k by omega, histAt_natCast,
            histAt_natCast]))) (integral_congr_ae (ae_of_all _ fun ω ↦ by cases k with
          | zero => simp [histAt_of_nonpos]
          | succ m => dsimp only; rw [show (((m + 1 : ℕ) : ℤ) - 1) = m by omega,
              show (((m + 1 : ℕ) : ℤ) - 2) = (m : ℤ) - 1 by omega]; rfl))] at hmono
  have hsum_le : ∀ k, u k ≤ ∑ l ∈ Finset.range k, r ^ (k - 1 - l) * a l := fun k ↦ by
    induction k with
    | zero => simp [u, show vUpsilon (n + n) (sagaV P sched b z φ ξ) 0 = 0 from funext fun ω ↦ by
        rw [vUpsilon_sagaV_eq]; simp [extrapX_zero, extrapY_zero, hrun.φ_zero, hrun.ξ_zero]]
    | succ k ih =>
      refine ((hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hr0) le_rfl)).trans_eq ?_
      rw [Finset.mul_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero,
        one_mul]
      exact congrArg (· + a k) (Finset.sum_congr rfl fun l hl ↦ by
        rw [← mul_assoc, ← pow_succ', show k - 1 - l + 1 = k - l by
          have := Finset.mem_range.mp hl; omega])
  have hu_lim : Tendsto u atTop (𝓝 0) := squeeze_zero
    (fun k ↦ integral_nonneg fun ω ↦ vUpsilon_nonneg _ _ k ω) hsum_le
    (tendsto_geom_conv_zero hr0 hr1 (fun k ↦ mul_nonneg (by dsimp [C]; positivity)
        (add_nonneg (add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _)) (integral_nonneg fun _ ↦ sq_nonneg _)))
      (by have hdm1 : Tendsto (fun k ↦ d (k - 1)) atTop (𝓝 0) :=
            (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.add_sub_cancel] using hstep)
          simpa only [a, add_zero, mul_zero] using
            ((((tendsto_add_atTop_iff_nat 1).mpr hstep).add hstep).add hdm1).const_mul C))
  refine ⟨hu_lim, squeeze_zero (fun k ↦ integral_nonneg fun ω ↦
    vGamma_nonneg _ (sagaV_nonneg P sched b z φ ξ) k ω) (fun k ↦ ?_) (by
      simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp
        (by simpa only [mul_zero] using hu_lim.const_mul ((n + n : ℕ) : ℝ)))⟩
  have hgeq : vGamma (n + n) (sagaV P sched b z φ ξ) k =
      fun ω ↦ ∑ i : Fin (n + n), sagaV P sched b z φ ξ k i ω := funext fun ω ↦ vGamma_def _ _ _ _
  have hg2 : Integrable (fun ω ↦ (vGamma (n + n) (sagaV P sched b z φ ξ) k ω) ^ 2) μ :=
    .mono' ((hint_u k).const_mul _) (((hgeq ▸ Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (hrun.sm_sagaV k i).mono (ℱ.le k)).pow 2).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact vGamma_sq_le (n + n) _ k ω)
  exact (integral_le_sqrt_integral_sq (hgeq ▸ integrable_finsetSum _ fun i _ ↦
    (hrun.integrable_sagaV k i).1) hg2).trans (by
      rw [Function.comp_apply, ← integral_const_mul]
      exact Real.sqrt_le_sqrt (integral_mono hg2 ((hint_u k).const_mul _) (vGamma_sq_le _ _ k)))

/-- **Proposition 3.1 (SAGA variance-reduced estimator, unconditional sharp constants)**. -/
theorem isVarianceReducedEstimator_saga :
    IsVarianceReducedEstimator P sched ℱ μ z estX estY (n + n) (sagaV P sched b z φ ξ)
      (8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b)
      (4 * max M L * max (1 / Real.sqrt 2) (max sched.γ₁ sched.γ₂) / Real.sqrt b)
      (408 * n * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2)
      ((b : ℝ) / (2 * n)) where
  V₁_nonneg := by have := hrun.hM_pos; positivity
  V₂_nonneg := by have := hrun.hM_pos; positivity
  V_Υ_nonneg := by have := hrun.hM_pos; positivity
  ρ_mem := ⟨div_pos (Nat.cast_pos.mpr hrun.hb1) (by have := P.hn; positivity),
    (div_le_one (by have := P.hn; positivity)).mpr
      (by linarith [Nat.cast_le (α := ℝ).mpr hrun.hbn, Nat.cast_pos (α := ℝ).mpr P.hn])⟩
  v_nonneg := sagaV_nonneg P sched b z φ ξ
  adapted_v i k := hrun.sm_sagaV k i
  integrable_v_sq k i := (hrun.integrable_sagaV k i).2
  integrable_v k i := (hrun.integrable_sagaV k i).1
  integrable_err_sq k := (hrun.estX_props k).1.2.add (hrun.estY_props k).1.2
  integrable_err k := (hrun.estX_props k).1.1.add (hrun.estY_props k).1.1
  integrable_diff_sq k := (hrun.integrable_z_diff k).2
  integrable_diff k := (hrun.integrable_z_diff k).1
  mse_bound k := by
    filter_upwards [condExp_fun_add (m := ℱ k) (hrun.estX_props k).1.2 (hrun.estY_props k).1.2,
      saga_mse_x_bound hrun k, saga_mse_y_bound hrun k] with ω hadd hx hy
    rw [vUpsilon_sagaV_eq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
      show 1 / ((b : ℝ) * n) * 4 = 4 / ((b : ℝ) * n) by ring]
    nlinarith [show 0 ≤ 8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b by
        have := hrun.hM_pos; positivity,
      sq_nonneg ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖]
  l1_bound k := by
    filter_upwards [condExp_fun_add (m := ℱ k) (hrun.estX_props k).1.1 (hrun.estY_props k).1.1,
      saga_l1_x_bound hrun k, saga_l1_y_bound hrun k] with ω hadd hx hy
    rw [vGamma_sagaV_eq, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add, ← mul_assoc,
      show 1 / Real.sqrt ((b : ℝ) * n) * 2 = 2 / Real.sqrt ((b : ℝ) * n) by ring]
    nlinarith [show 0 ≤ 4 * max M L * max (1 / Real.sqrt 2) (max sched.γ₁ sched.γ₂) / Real.sqrt b
        by have := hrun.hM_pos; positivity,
      norm_nonneg (histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3))]
  geom_decay k := (saga_geom_decay hrun k).mono fun ω hω ↦ by
    nlinarith [show 0 ≤ 408 * n * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2 by
        positivity,
      sq_nonneg ‖histAt (fun m ↦ z m ω) ((k : ℤ) - 2) - histAt (fun m ↦ z m ω) ((k : ℤ) - 3)‖]
  estimator_conv := saga_estimator_conv hrun

/-- **Proposition 3.1 (SAGA variance-reduced estimator under `1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2`)**,
recovering the paper's exact constants `V₁ = 16 * N² * γ² / b` and `V₂ = 4 * N * γ / √b`. -/
theorem isVarianceReducedEstimator_saga_of_gamma_ge (hγ : 1 ≤ 2 * max sched.γ₁ sched.γ₂ ^ 2) :
    IsVarianceReducedEstimator P sched ℱ μ z estX estY (n + n) (sagaV P sched b z φ ξ)
      (16 * max M L ^ 2 * max sched.γ₁ sched.γ₂ ^ 2 / b)
      (4 * max M L * max sched.γ₁ sched.γ₂ / Real.sqrt b)
      (408 * n * max M L ^ 2 * (1 + 2 * sched.γ₁ ^ 2 + sched.γ₂ ^ 2) / b ^ 2)
      ((b : ℝ) / (2 * n)) := by
  have hle := one_div_sqrt_two_le_of_sq (le_trans sched.γ₁_nonneg (le_max_left _ _)) hγ
  simpa only [show 8 * max M L ^ 2 * max 1 (2 * max sched.γ₁ sched.γ₂ ^ 2) / b =
      16 * max M L ^ 2 * max sched.γ₁ sched.γ₂ ^ 2 / b by rw [max_eq_right hγ]; ring,
    show 4 * max M L * max (1 / Real.sqrt 2) (max sched.γ₁ sched.γ₂) / Real.sqrt b =
      4 * max M L * max sched.γ₁ sched.γ₂ / Real.sqrt b by rw [max_eq_right hle]] using
    isVarianceReducedEstimator_saga hrun
end RunProb
end SharedVars

end Papers.arxiv_2307_05287

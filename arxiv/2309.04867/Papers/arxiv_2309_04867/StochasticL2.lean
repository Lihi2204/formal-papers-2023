module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_04867/README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2309_04867.L2Analysis

import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Finite-Sample Analysis Under the $\ell_2$ Norm with Affine Stochastic Noise

This module formalizes the stochastic Krasnoselskii–Mann iteration for the two-dimensional
rotation operator under the $\ell_2$ norm in the presence of affine-variance martingale-difference
noise, establishing the finite-sample mean-square error bound and an explicit nontrivial
probability-space witness:

- `HasAffineNoiseBound`, `hasAffineNoiseBound_def`, `hasAffineNoiseBound_iff`: affine-variance
  martingale-difference noise assumption
  $\mathbb{E}[\|\omega_k\|^2 \mid \mathcal{F}_k] \le A + B \|x_k\|^2$ with $A > 0$ and $B \ge 0$.
- `stochKmL2Step`, `stochKmL2Step_def`, `stochKmL2Step_apply`, `stochKmL2Seq`,
  `stochKmL2Seq_def`, `stochKmL2Seq_zero`, `stochKmL2Seq_one`, `stochKmL2Seq_succ_of_pos`,
  `stronglyMeasurable_stochKmL2Seq`, `memLp_stochKmL2Seq`: stochastic $\ell_2$ Krasnoselskii–Mann
  iteration, its adaptedness, and its $L^2$ integrability.
- `norm_stochKmL2Step_sq`, `condExp_norm_sq_succ_ae_le`, `integral_norm_sq_succ_le`: one-step
  norm-square identity via `l2ContractionFactor` and conditional/total expectation recursions.
- `stoch_l2_finite_sample_bound`, `stoch_l2_finite_sample_bound_of_nonneg_B`: finite-sample
  mean-square error bound for constant step size $\alpha \in (0, 1)$, angle
  $\theta \in (0, 2\pi)$, and variance growth $B < (1 - \mu) / \alpha^2$.
- `exists_nontrivial_stoch_l2_witness`: explicit nontrivial witness on the uniform probability
  space over `Bool` satisfying all hypotheses of `stoch_l2_finite_sample_bound` simultaneously.

## Main declarations

- `HasAffineNoiseBound`, `hasAffineNoiseBound_def`, `hasAffineNoiseBound_iff`
- `stochKmL2Step`, `stochKmL2Step_def`, `stochKmL2Step_apply`
- `stochKmL2Seq`, `stochKmL2Seq_def`, `stochKmL2Seq_zero`, `stochKmL2Seq_one`,
  `stochKmL2Seq_succ_of_pos`, `stronglyMeasurable_stochKmL2Seq`, `memLp_stochKmL2Seq`
- `stochL2Rate`, `stochL2Rate_def`, `stochL2Rate_nonneg`, `stochL2Rate_lt_one`
- `norm_stochKmL2Step_sq`, `condExp_norm_sq_succ_ae_le`, `integral_norm_sq_succ_le`
- `stoch_l2_finite_sample_bound`, `stoch_l2_finite_sample_bound_of_nonneg_B`
- `exists_nontrivial_stoch_l2_witness`

## Source correspondence

Anchored to Section 3 and Section 3.1 of Mi Zhou, *"Finite-sample analysis
of rotation operator under $l_2$ norm and $l_\infty$ norm"* (`arXiv:2309.04867v1`):
- Assumption 1: `HasAffineNoiseBound`, `hasAffineNoiseBound_def`,
  `hasAffineNoiseBound_iff`.
- Stochastic $\ell_2$ KM iteration: `stochKmL2Step`, `stochKmL2Seq`,
  `stronglyMeasurable_stochKmL2Seq`, `memLp_stochKmL2Seq`.
- Theorem 9 (`\eqref{eqn:2normnoise}`): `stochL2Rate`, `stochL2Rate_nonneg`, `stochL2Rate_lt_one`,
  `norm_stochKmL2Step_sq`, `condExp_norm_sq_succ_ae_le`, `integral_norm_sq_succ_le`,
  `stoch_l2_finite_sample_bound`, `stoch_l2_finite_sample_bound_of_nonneg_B`.
- Joint intended-domain non-vacuity witness: `exists_nontrivial_stoch_l2_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04867

open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

noncomputable section

/-! ### Affine-Variance Martingale-Difference Noise Assumption -/

section NoiseAssumption

/-- Affine-variance martingale-difference noise condition for a noise process $\omega$ relative
to a state process $x$, filtration $\mathcal{F}$, measure $\mu$, and variance constants $A > 0$
and $B \ge 0$: $\omega$ is a square-integrable martingale-difference sequence satisfying
$\mathbb{E}_\mu[\|\omega_k\|^2 \mid \mathcal{F}_k] \le A + B \|x_k\|^2$ $\mu$-a.e. for all
$k \in \mathbb{N}$. -/
def HasAffineNoiseBound {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℕ → Ω → E) (x : ℕ → Ω → E) (ℱ : MeasureTheory.Filtration ℕ mΩ)
    (μ : MeasureTheory.Measure Ω) (A B : ℝ) : Prop :=
  0 < A ∧ 0 ≤ B ∧ MeasureTheory.IsMartingaleDifference ω ℱ μ ∧
    (∀ k, MeasureTheory.MemLp (ω k) 2 μ) ∧
    ∀ k, μ[fun u ↦ ‖ω k u‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun u ↦ A + B * ‖x k u‖ ^ 2

/-- Definitional equality for `HasAffineNoiseBound`. -/
theorem hasAffineNoiseBound_def {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : ℕ → Ω → E) (x : ℕ → Ω → E) (ℱ : MeasureTheory.Filtration ℕ mΩ)
    (μ : MeasureTheory.Measure Ω) (A B : ℝ) :
    HasAffineNoiseBound ω x ℱ μ A B =
      (0 < A ∧ 0 ≤ B ∧ MeasureTheory.IsMartingaleDifference ω ℱ μ ∧
        (∀ k, MeasureTheory.MemLp (ω k) 2 μ) ∧
        ∀ k, μ[fun u ↦ ‖ω k u‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun u ↦ A + B * ‖x k u‖ ^ 2) :=
  rfl

/-- Unfolding equivalence for `HasAffineNoiseBound`. -/
@[simp, grind =]
theorem hasAffineNoiseBound_iff {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ω : ℕ → Ω → E} {x : ℕ → Ω → E} {ℱ : MeasureTheory.Filtration ℕ mΩ}
    {μ : MeasureTheory.Measure Ω} {A B : ℝ} :
    HasAffineNoiseBound ω x ℱ μ A B ↔
      0 < A ∧ 0 ≤ B ∧ MeasureTheory.IsMartingaleDifference ω ℱ μ ∧
        (∀ k, MeasureTheory.MemLp (ω k) 2 μ) ∧
        ∀ k, μ[fun u ↦ ‖ω k u‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun u ↦ A + B * ‖x k u‖ ^ 2 :=
  Iff.rfl

end NoiseAssumption

/-! ### Stochastic $\ell_2$ Krasnoselskii–Mann Iteration -/

section Iteration

/-- One-step stochastic Krasnoselskii–Mann update for the two-dimensional Euclidean rotation
operator with angle $\theta$, step size $\alpha$, current iterate $x \in \mathbb{R}^2$, and noise
vector $w \in \mathbb{R}^2$: $(1 - \alpha) x + \alpha (R(\theta) x + w)$. -/
def stochKmL2Step (θ α : ℝ) (x w : Euclid2) : Euclid2 :=
  (1 - α) • x + α • (rotL2 θ x + w)

/-- Definitional equality for `stochKmL2Step`. -/
theorem stochKmL2Step_def (θ α : ℝ) (x w : Euclid2) :
    stochKmL2Step θ α x w = (1 - α) • x + α • (rotL2 θ x + w) :=
  rfl

/-- Evaluation formula for `stochKmL2Step`. -/
@[simp, grind =]
theorem stochKmL2Step_apply (θ α : ℝ) (x w : Euclid2) :
    stochKmL2Step θ α x w = (1 - α) • x + α • (rotL2 θ x + w) :=
  rfl

/-- Stochastic Krasnoselskii–Mann iterate sequence in $\mathbb{R}^2$ initialized at $x_1$ (with
$x_0 = x_1$) driven by noise process $\omega$, rotation angle $\theta$, and constant step size
$\alpha$: $x_{k+1}(u) = (1 - \alpha) x_k(u) + \alpha (R(\theta) x_k(u) + \omega_k(u))$ for
$k \ge 1$. -/
def stochKmL2Seq {Ω : Type*} (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ) :
    ℕ → Ω → Euclid2
  | 0 => fun _ ↦ x₁
  | 1 => fun _ ↦ x₁
  | n + 2 => fun u ↦ stochKmL2Step θ α (stochKmL2Seq x₁ ω θ α (n + 1) u) (ω (n + 1) u)

/-- Definitional recurrence equation for `stochKmL2Seq`. -/
theorem stochKmL2Seq_def {Ω : Type*} (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ) (k : ℕ) :
    stochKmL2Seq x₁ ω θ α k =
      match k with
      | 0 => fun _ ↦ x₁
      | 1 => fun _ ↦ x₁
      | n + 2 => fun u ↦ stochKmL2Step θ α (stochKmL2Seq x₁ ω θ α (n + 1) u) (ω (n + 1) u) := by
  cases k with
  | zero => rfl
  | succ m =>
    cases m with
    | zero => rfl
    | succ n => rfl

/-- Value of `stochKmL2Seq` at index `0`. -/
@[simp, grind =]
theorem stochKmL2Seq_zero {Ω : Type*} (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ) :
    stochKmL2Seq x₁ ω θ α 0 = fun _ ↦ x₁ :=
  rfl

/-- Initial value of `stochKmL2Seq` at index `1`. -/
@[simp, grind =]
theorem stochKmL2Seq_one {Ω : Type*} (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ) :
    stochKmL2Seq x₁ ω θ α 1 = fun _ ↦ x₁ :=
  rfl

/-- One-step recurrence for `stochKmL2Seq` at all positive indices $k \ge 1$. -/
theorem stochKmL2Seq_succ_of_pos {Ω : Type*} (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ)
    {k : ℕ} (hk : 1 ≤ k) (u : Ω) :
    stochKmL2Seq x₁ ω θ α (k + 1) u =
      stochKmL2Step θ α (stochKmL2Seq x₁ ω θ α k u) (ω k u) := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨n, rfl⟩
  rfl

/-- Every iterate `stochKmL2Seq x₁ ω θ α k` is strongly $\mathcal{F}_k$-measurable whenever
$\omega$ is a martingale-difference sequence with respect to $(\mathcal{F}, \mu)$. -/
theorem stronglyMeasurable_stochKmL2Seq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x₁ : Euclid2) {ω : ℕ → Ω → Euclid2} (θ α : ℝ)
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    (hd : MeasureTheory.IsMartingaleDifference ω ℱ μ) (k : ℕ) :
    StronglyMeasurable[ℱ k] (stochKmL2Seq x₁ ω θ α k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · rw [stochKmL2Seq_zero]
      exact MeasureTheory.stronglyMeasurable_const
    · rw [stochKmL2Seq_one]
      exact MeasureTheory.stronglyMeasurable_const
    · have hx : StronglyMeasurable[ℱ (n + 1)] (stochKmL2Seq x₁ ω θ α (n + 1)) :=
        ih (n + 1) (Nat.lt_succ_self _)
      have hx' : StronglyMeasurable[ℱ (n + 2)] (stochKmL2Seq x₁ ω θ α (n + 1)) :=
        hx.mono (ℱ.mono (Nat.le_succ _))
      have hrot :
          StronglyMeasurable[ℱ (n + 2)] (fun u ↦ rotL2 θ (stochKmL2Seq x₁ ω θ α (n + 1) u)) :=
        (rotL2 θ).continuous.comp_stronglyMeasurable hx'
      have hω : StronglyMeasurable[ℱ (n + 2)] (ω (n + 1)) := hd.stronglyMeasurable_succ (n + 1)
      have hstep : stochKmL2Seq x₁ ω θ α (n + 2) = fun u ↦
          (1 - α) • stochKmL2Seq x₁ ω θ α (n + 1) u +
            α • (rotL2 θ (stochKmL2Seq x₁ ω θ α (n + 1) u) + ω (n + 1) u) := by
        funext u
        rw [stochKmL2Seq_succ_of_pos x₁ ω θ α (Nat.succ_pos n), stochKmL2Step_apply]
      rw [hstep]
      exact (hx'.const_smul (1 - α)).add ((hrot.add hω).const_smul α)

/-- Every iterate `stochKmL2Seq x₁ ω θ α k` belongs to $L^2(\mu)$ on a probability space
whenever each noise term $\omega_n$ belongs to $L^2(\mu)$. -/
theorem memLp_stochKmL2Seq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) (θ α : ℝ)
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    (hω : ∀ k, MeasureTheory.MemLp (ω k) 2 μ) (k : ℕ) :
    MeasureTheory.MemLp (stochKmL2Seq x₁ ω θ α k) 2 μ := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | n
    · rw [stochKmL2Seq_zero]
      exact MeasureTheory.memLp_const x₁
    · rw [stochKmL2Seq_one]
      exact MeasureTheory.memLp_const x₁
    · have hx : MeasureTheory.MemLp (stochKmL2Seq x₁ ω θ α (n + 1)) 2 μ :=
        ih (n + 1) (Nat.lt_succ_self _)
      have hrot :
          MeasureTheory.MemLp (fun u ↦ rotL2 θ (stochKmL2Seq x₁ ω θ α (n + 1) u)) 2 μ :=
        hx.of_le_mul ((rotL2 θ).continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun u ↦ by rw [norm_rotL2, one_mul])
      have hstep : stochKmL2Seq x₁ ω θ α (n + 2) = fun u ↦
          (1 - α) • stochKmL2Seq x₁ ω θ α (n + 1) u +
            α • (rotL2 θ (stochKmL2Seq x₁ ω θ α (n + 1) u) + ω (n + 1) u) := by
        funext u
        rw [stochKmL2Seq_succ_of_pos x₁ ω θ α (Nat.succ_pos n), stochKmL2Step_apply]
      rw [hstep]
      exact (hx.const_smul (1 - α)).add ((hrot.add (hω (n + 1))).const_smul α)

end Iteration

/-! ### Contraction Rate, One-Step Norm Identity, and Expectation Recursions -/

section FiniteSampleBound

private lemma inner_self_rotL2 (θ : ℝ) (x : Euclid2) :
    ⟪x, rotL2 θ x⟫_ℝ = Real.cos θ * ‖x‖ ^ 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, rotL2_zero, rotL2_one, norm_euclid2_sq]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

/-- Exact one-step squared $\ell_2$-norm expansion for `stochKmL2Step θ α x w`. -/
theorem norm_stochKmL2Step_sq (θ α : ℝ) (x w : Euclid2) :
    ‖stochKmL2Step θ α x w‖ ^ 2 =
      l2ContractionFactor θ α * ‖x‖ ^ 2 + 2 * α * ⟪(1 - α) • x + α • rotL2 θ x, w⟫_ℝ +
        α ^ 2 * ‖w‖ ^ 2 := by
  set y : Euclid2 := (1 - α) • x + α • rotL2 θ x
  have hstep : stochKmL2Step θ α x w = y + α • w := by
    rw [stochKmL2Step_apply, smul_add, ← add_assoc]
  have hy_sq : ‖y‖ ^ 2 = l2ContractionFactor θ α * ‖x‖ ^ 2 := by
    dsimp only [y]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, norm_rotL2, inner_smul_left, inner_smul_right,
      conj_trivial, inner_self_rotL2, l2ContractionFactor_def]
    ring
  rw [hstep, norm_add_sq_real, hy_sq, inner_smul_right, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

/-- One-step conditional expectation recursion for the squared $\ell_2$ norm of an adapted
stochastic Krasnoselskii–Mann sequence under the affine-variance martingale-difference noise
condition. -/
theorem condExp_norm_sq_succ_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.SigmaFiniteFiltration μ ℱ]
    {ω x : ℕ → Ω → Euclid2} {θ α A B : ℝ}
    (hAss : HasAffineNoiseBound ω x ℱ μ A B)
    (hx_adapt : MeasureTheory.StronglyAdapted ℱ x)
    (hx_L2 : ∀ n, MeasureTheory.MemLp (x n) 2 μ)
    (hx_rec : ∀ n ≥ 1, ∀ u, x (n + 1) u = stochKmL2Step θ α (x n u) (ω n u))
    {k : ℕ} (hk : 1 ≤ k) :
    μ[fun u ↦ ‖x (k + 1) u‖ ^ 2 | ℱ k] ≤ᵐ[μ]
      fun u ↦ (l2ContractionFactor θ α + α ^ 2 * B) * ‖x k u‖ ^ 2 + A * α ^ 2 := by
  obtain ⟨_, _, hd, hω_L2, hvar⟩ := hAss
  let Y : Ω → Euclid2 := fun u ↦ (1 - α) • x k u + α • rotL2 θ (x k u)
  have hY_meas : StronglyMeasurable[ℱ k] Y :=
    ((hx_adapt k).const_smul (1 - α)).add
      (((rotL2 θ).continuous.comp_stronglyMeasurable (hx_adapt k)).const_smul α)
  have hrot_L2 : MeasureTheory.MemLp (fun u ↦ rotL2 θ (x k u)) 2 μ :=
    (hx_L2 k).of_le_mul
      ((rotL2 θ).continuous.comp_aestronglyMeasurable (hx_L2 k).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u ↦ by rw [norm_rotL2, one_mul])
  have hY_L2 : MeasureTheory.MemLp Y 2 μ :=
    ((hx_L2 k).const_smul (1 - α)).add (hrot_L2.const_smul α)
  let f₁ : Ω → ℝ := fun u ↦ l2ContractionFactor θ α * ‖x k u‖ ^ 2
  let f₂ : Ω → ℝ := fun u ↦ 2 * α * ⟪Y u, ω k u⟫_ℝ
  let f₃ : Ω → ℝ := fun u ↦ α ^ 2 * ‖ω k u‖ ^ 2
  have hsplit : (fun u ↦ ‖x (k + 1) u‖ ^ 2) = (f₁ + f₂) + f₃ := by
    funext u
    rw [hx_rec k hk u, norm_stochKmL2Step_sq]
    rfl
  have hf₁_meas : StronglyMeasurable[ℱ k] f₁ := ((hx_adapt k).norm.pow 2).const_mul _
  have hf₁_int : MeasureTheory.Integrable f₁ μ :=
    ((hx_L2 k).integrable_norm_pow (by norm_num)).const_mul _
  have hinner_int : MeasureTheory.Integrable (fun u ↦ ⟪Y u, ω k u⟫_ℝ) μ :=
    hd.integrable_inner_left hY_L2 (hω_L2 k)
  have hf₂_int : MeasureTheory.Integrable f₂ μ := hinner_int.const_mul (2 * α)
  have hω_sq_int : MeasureTheory.Integrable (fun u ↦ ‖ω k u‖ ^ 2) μ :=
    (hω_L2 k).integrable_norm_pow (by norm_num)
  have hf₃_int : MeasureTheory.Integrable f₃ μ := hω_sq_int.const_mul (α ^ 2)
  have hc₁ : μ[f₁ | ℱ k] = f₁ :=
    MeasureTheory.condExp_of_stronglyMeasurable (ℱ.le k) hf₁_meas hf₁_int
  have hc₂ : μ[f₂ | ℱ k] =ᵐ[μ] 0 := by
    have hsmul₂ : f₂ = (2 * α) • fun u ↦ ⟪Y u, ω k u⟫_ℝ := by
      funext u
      simp [f₂, smul_eq_mul, mul_assoc]
    rw [hsmul₂]
    filter_upwards [MeasureTheory.condExp_smul (2 * α) (fun u ↦ ⟪Y u, ω k u⟫_ℝ) (ℱ k),
      hd.condExp_inner_left_ae_eq_zero hY_meas hY_L2 (hω_L2 k)] with u h1 h2
    simp only [Pi.smul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, smul_zero]
  have hc₃ : μ[f₃ | ℱ k] ≤ᵐ[μ] fun u ↦ α ^ 2 * (A + B * ‖x k u‖ ^ 2) := by
    have hsmul₃ : f₃ = (α ^ 2) • fun u ↦ ‖ω k u‖ ^ 2 := by
      funext u
      simp [f₃, smul_eq_mul]
    rw [hsmul₃]
    filter_upwards [MeasureTheory.condExp_smul (α ^ 2) (fun u ↦ ‖ω k u‖ ^ 2) (ℱ k),
      hvar k] with u h1 h2
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg α)
  have hadd :
      μ[fun u ↦ ‖x (k + 1) u‖ ^ 2 | ℱ k] =ᵐ[μ] (μ[f₁ | ℱ k] + μ[f₂ | ℱ k]) + μ[f₃ | ℱ k] := by
    rw [hsplit]
    exact (MeasureTheory.condExp_add (hf₁_int.add hf₂_int) hf₃_int (ℱ k)).trans
      ((MeasureTheory.condExp_add hf₁_int hf₂_int (ℱ k)).add Filter.EventuallyEq.rfl)
  filter_upwards [hadd, hc₂, hc₃] with u ha h2 h3
  have ha' : μ[fun v ↦ ‖x (k + 1) v‖ ^ 2 | ℱ k] u =
      l2ContractionFactor θ α * ‖x k u‖ ^ 2 + μ[f₃ | ℱ k] u := by
    simpa only [Pi.add_apply, Pi.zero_apply, hc₁, h2, add_zero] using ha
  rw [ha']
  calc
    l2ContractionFactor θ α * ‖x k u‖ ^ 2 + μ[f₃ | ℱ k] u
      ≤ l2ContractionFactor θ α * ‖x k u‖ ^ 2 + α ^ 2 * (A + B * ‖x k u‖ ^ 2) := by gcongr
    _ = (l2ContractionFactor θ α + α ^ 2 * B) * ‖x k u‖ ^ 2 + A * α ^ 2 := by ring

/-- One-step unconditional mean-square recursion for an adapted stochastic Krasnoselskii–Mann
sequence under the affine-variance martingale-difference noise condition. -/
theorem integral_norm_sq_succ_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {ω x : ℕ → Ω → Euclid2} {θ α A B : ℝ}
    (hAss : HasAffineNoiseBound ω x ℱ μ A B)
    (hx_adapt : MeasureTheory.StronglyAdapted ℱ x)
    (hx_L2 : ∀ n, MeasureTheory.MemLp (x n) 2 μ)
    (hx_rec : ∀ n ≥ 1, ∀ u, x (n + 1) u = stochKmL2Step θ α (x n u) (ω n u))
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, ‖x (k + 1) u‖ ^ 2 ∂μ ≤
      (l2ContractionFactor θ α + α ^ 2 * B) * (∫ u, ‖x k u‖ ^ 2 ∂μ) + A * α ^ 2 := by
  have hcond := condExp_norm_sq_succ_ae_le hAss hx_adapt hx_L2 hx_rec hk
  have hx_sq_int : MeasureTheory.Integrable (fun u ↦ ‖x k u‖ ^ 2) μ :=
    (hx_L2 k).integrable_norm_pow (by norm_num)
  have hrhs_int : MeasureTheory.Integrable
      (fun u ↦ (l2ContractionFactor θ α + α ^ 2 * B) * ‖x k u‖ ^ 2 + A * α ^ 2) μ :=
    (hx_sq_int.const_mul _).add (MeasureTheory.integrable_const _)
  have hmono : ∫ u, μ[fun v ↦ ‖x (k + 1) v‖ ^ 2 | ℱ k] u ∂μ ≤
      ∫ u, ((l2ContractionFactor θ α + α ^ 2 * B) * ‖x k u‖ ^ 2 + A * α ^ 2) ∂μ :=
    MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp hrhs_int hcond
  rw [MeasureTheory.integral_condExp (ℱ.le k)] at hmono
  rw [MeasureTheory.integral_add (hx_sq_int.const_mul _) (MeasureTheory.integrable_const _),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, smul_eq_mul, one_mul] at hmono
  exact hmono

private lemma l2ContractionFactor_add_sq_mul_lt_one {θ α B : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hα : α ∈ Set.Ioo 0 1)
    (hB : B < (1 - l2ContractionFactor θ α) / α ^ 2) :
    l2ContractionFactor θ α + α ^ 2 * B < 1 := by
  have hμ : l2ContractionFactor θ α < 1 := l2ContractionFactor_lt_one hθ hα
  have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα.1
  linarith [(lt_div_iff₀ hα2).mp hB]

private lemma stoch_l2_finite_sample_bound_aux {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hα : α ∈ Set.Ioo 0 1)
    (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) {A B : ℝ}
    (hAss : HasAffineNoiseBound ω (stochKmL2Seq x₁ ω θ α) ℱ μ A B)
    (hB_nonneg : 0 ≤ B) (hB_lt : B < (1 - l2ContractionFactor θ α) / α ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, ‖stochKmL2Seq x₁ ω θ α k u - 0‖ ^ 2 ∂μ ≤
      (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1) * ‖x₁ - 0‖ ^ 2 +
        A * α ^ 2 * (1 - (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1)) /
          (1 - (l2ContractionFactor θ α + α ^ 2 * B)) := by
  simp_rw [sub_zero]
  set q : ℝ := l2ContractionFactor θ α + α ^ 2 * B
  have hq_nonneg : 0 ≤ q :=
    add_nonneg (l2ContractionFactor_nonneg θ α) (mul_nonneg (sq_nonneg α) hB_nonneg)
  have hq_lt_one : q < 1 := l2ContractionFactor_add_sq_mul_lt_one hθ hα hB_lt
  have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq_lt_one.ne'
  have hx_adapt : MeasureTheory.StronglyAdapted ℱ (stochKmL2Seq x₁ ω θ α) :=
    stronglyMeasurable_stochKmL2Seq x₁ θ α hAss.2.2.1
  have hx_L2 : ∀ n, MeasureTheory.MemLp (stochKmL2Seq x₁ ω θ α n) 2 μ :=
    memLp_stochKmL2Seq x₁ ω θ α hAss.2.2.2.1
  have hx_rec : ∀ n ≥ 1, ∀ u,
      stochKmL2Seq x₁ ω θ α (n + 1) u =
        stochKmL2Step θ α (stochKmL2Seq x₁ ω θ α n u) (ω n u) :=
    fun n hn u ↦ stochKmL2Seq_succ_of_pos x₁ ω θ α hn u
  rcases Nat.exists_eq_add_of_le' hk with ⟨m, rfl⟩
  clear hk
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero =>
    simp only [zero_add, pow_zero, one_mul, sub_self, mul_zero, zero_div, add_zero]
    have hx1 : (fun u ↦ ‖stochKmL2Seq x₁ ω θ α 1 u‖ ^ 2) = fun _ ↦ ‖x₁‖ ^ 2 := by
      funext u
      rw [stochKmL2Seq_one]
    rw [hx1, MeasureTheory.integral_const, MeasureTheory.probReal_univ,
      smul_eq_mul, one_mul]
  | succ m ih =>
    have hstep := integral_norm_sq_succ_le hAss hx_adapt hx_L2 hx_rec (Nat.succ_pos m)
    have hmul : q * (∫ u, ‖stochKmL2Seq x₁ ω θ α (m + 1) u‖ ^ 2 ∂μ) + A * α ^ 2 ≤
        q * (q ^ m * ‖x₁‖ ^ 2 + A * α ^ 2 * (1 - q ^ m) / (1 - q)) + A * α ^ 2 :=
      add_le_add_left (mul_le_mul_of_nonneg_left ih hq_nonneg) (A * α ^ 2)
    have halg : q * (q ^ m * ‖x₁‖ ^ 2 + A * α ^ 2 * (1 - q ^ m) / (1 - q)) + A * α ^ 2 =
        q ^ (m + 1) * ‖x₁‖ ^ 2 + A * α ^ 2 * (1 - q ^ (m + 1)) / (1 - q) := by
      field_simp
      ring
    exact hstep.trans (hmul.trans_eq halg)

/-- Finite-sample mean-square error bound for the stochastic $\ell_2$ Krasnoselskii–Mann
iteration under affine-variance martingale-difference noise with $B > 0$ and
$B < (1 - \mu(\theta, \alpha)) / \alpha^2$. -/
theorem stoch_l2_finite_sample_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hα : α ∈ Set.Ioo 0 1)
    (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) {A B : ℝ}
    (hAss : HasAffineNoiseBound ω (stochKmL2Seq x₁ ω θ α) ℱ μ A B)
    (hB_pos : 0 < B) (hB_lt : B < (1 - l2ContractionFactor θ α) / α ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, ‖stochKmL2Seq x₁ ω θ α k u - 0‖ ^ 2 ∂μ ≤
      (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1) * ‖x₁ - 0‖ ^ 2 +
        A * α ^ 2 * (1 - (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1)) /
          (1 - (l2ContractionFactor θ α + α ^ 2 * B)) :=
  stoch_l2_finite_sample_bound_aux hθ hα x₁ ω hAss hB_pos.le hB_lt hk

/-- Finite-sample mean-square error bound for the stochastic $\ell_2$ Krasnoselskii–Mann
iteration under affine-variance martingale-difference noise allowing $B \ge 0$ with
$B < (1 - \mu(\theta, \alpha)) / \alpha^2$. -/
theorem stoch_l2_finite_sample_bound_of_nonneg_B {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : MeasureTheory.Filtration ℕ mΩ} {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ]
    {θ α : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (hα : α ∈ Set.Ioo 0 1)
    (x₁ : Euclid2) (ω : ℕ → Ω → Euclid2) {A B : ℝ}
    (hAss : HasAffineNoiseBound ω (stochKmL2Seq x₁ ω θ α) ℱ μ A B)
    (hB_lt : B < (1 - l2ContractionFactor θ α) / α ^ 2)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ u, ‖stochKmL2Seq x₁ ω θ α k u - 0‖ ^ 2 ∂μ ≤
      (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1) * ‖x₁ - 0‖ ^ 2 +
        A * α ^ 2 * (1 - (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1)) /
          (1 - (l2ContractionFactor θ α + α ^ 2 * B)) :=
  stoch_l2_finite_sample_bound_aux hθ hα x₁ ω hAss hAss.2.1 hB_lt hk

end FiniteSampleBound

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

section Witness

private def witnessFiltration :
    MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | 1 => ⊥
    | _ + 2 => ⊤
  mono' i j hij := by
    rcases i with _ | _ | _
    · exact bot_le
    · exact bot_le
    · rcases j with _ | _ | _
      · omega
      · omega
      · exact le_rfl
  le' i := by
    rcases i with _ | _ | _
    · exact bot_le
    · exact bot_le
    · exact le_top

private def witnessPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool ↦ (2⁻¹ : ℝ≥0∞))
    (by simpa using ENNReal.mul_inv_cancel (by norm_num) (by norm_num))

private def witnessMeasure : MeasureTheory.Measure Bool :=
  witnessPMF.toMeasure

private lemma isProbabilityMeasure_witnessMeasure :
    MeasureTheory.IsProbabilityMeasure witnessMeasure :=
  PMF.toMeasure.isProbabilityMeasure witnessPMF

private lemma integral_witnessMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Bool → E) :
    ∫ b, f b ∂witnessMeasure = (1 / 2 : ℝ) • f true + (1 / 2 : ℝ) • f false := by
  rw [witnessMeasure, PMF.integral_eq_sum, Fintype.sum_bool]
  simp [witnessPMF]

private def witnessNoise : ℕ → Bool → Euclid2
  | 0 => 0
  | 1 => Set.indicator {true} (fun _ ↦ mkEuclid2 1 0) +
      Set.indicator {false} (fun _ ↦ mkEuclid2 (-1) 0)
  | _ + 2 => 0

private lemma memLp_witnessNoise (k : ℕ) :
    MeasureTheory.MemLp (witnessNoise k) 2 witnessMeasure := by
  let : MeasureTheory.IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rcases k with _ | _ | _
  · exact MeasureTheory.MemLp.zero
  · exact ((MeasureTheory.memLp_const _).indicator
        (MeasurableSet.singleton true).nullMeasurableSet).add
      ((MeasureTheory.memLp_const _).indicator
        (MeasurableSet.singleton false).nullMeasurableSet)
  · exact MeasureTheory.MemLp.zero

private lemma isMartingaleDifference_witnessNoise :
    MeasureTheory.IsMartingaleDifference witnessNoise witnessFiltration witnessMeasure := by
  let : MeasureTheory.IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rw [MeasureTheory.isMartingaleDifference_iff]
  refine ⟨fun k ↦ ?_, fun k ↦ (memLp_witnessNoise k).integrable one_le_two, fun k ↦ ?_⟩
  · rcases k with _ | _ | _
    · exact MeasureTheory.stronglyMeasurable_zero
    · exact (MeasureTheory.stronglyMeasurable_const.indicator (MeasurableSet.singleton true)).add
        (MeasureTheory.stronglyMeasurable_const.indicator (MeasurableSet.singleton false))
    · exact MeasureTheory.stronglyMeasurable_zero
  · rcases k with _ | _ | n
    · rw [show witnessNoise 0 = 0 from rfl, MeasureTheory.condExp_zero]
    · change witnessMeasure[witnessNoise 1 | ⊥] =ᵐ[witnessMeasure] 0
      rw [MeasureTheory.condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_witnessMeasure]
      refine euclid2_ext ?_ ?_ <;> simp [witnessNoise]
    · rw [show witnessNoise (n + 2) = 0 from rfl, MeasureTheory.condExp_zero]

private lemma norm_witnessNoise_one_sq (b : Bool) :
    ‖witnessNoise 1 b‖ ^ 2 = 1 := by
  rw [norm_euclid2_sq]
  cases b
  · simp [witnessNoise]
  · simp [witnessNoise]

private lemma hasAffineNoiseBound_witness :
    HasAffineNoiseBound witnessNoise
      (stochKmL2Seq (mkEuclid2 1 0) witnessNoise (Real.pi / 2) (1 / 2))
      witnessFiltration witnessMeasure 1 (1 / 4) := by
  let : MeasureTheory.IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  rw [hasAffineNoiseBound_iff]
  refine ⟨by norm_num, by norm_num, isMartingaleDifference_witnessNoise,
    memLp_witnessNoise, fun k ↦ ?_⟩
  rcases k with _ | _ | n
  · have hzero : (fun u ↦ ‖witnessNoise 0 u‖ ^ 2) = 0 := by
      funext u
      simp [witnessNoise]
    rw [hzero, MeasureTheory.condExp_zero]
    refine Filter.Eventually.of_forall fun u ↦ ?_
    positivity
  · have hconst : (fun u ↦ ‖witnessNoise 1 u‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
      funext norm_witnessNoise_one_sq
    rw [hconst, MeasureTheory.condExp_const (witnessFiltration.le 1)]
    refine Filter.Eventually.of_forall fun u ↦ ?_
    have hnonneg : 0 ≤ (1 / 4 : ℝ) *
        ‖stochKmL2Seq (mkEuclid2 1 0) witnessNoise (Real.pi / 2) (1 / 2) 1 u‖ ^ 2 := by
      positivity
    linarith
  · have hzero : (fun u ↦ ‖witnessNoise (n + 2) u‖ ^ 2) = 0 := by
      funext u
      simp [witnessNoise]
    rw [hzero, MeasureTheory.condExp_zero]
    refine Filter.Eventually.of_forall fun u ↦ ?_
    positivity

/-- Joint intended-domain non-vacuity witness on the nontrivial uniform probability space over
`Bool`, exhibiting an active initial state, nontrivial martingale-difference noise at active step
`k = 1` (so the trajectory itself is genuinely random), and parameters satisfying every hypothesis
and conclusion of `stoch_l2_finite_sample_bound` simultaneously. -/
theorem exists_nontrivial_stoch_l2_witness :
    ∃ (ℱ : MeasureTheory.Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (μ : MeasureTheory.Measure Bool)
      (θ α : ℝ) (x₁ : Euclid2) (ω : ℕ → Bool → Euclid2) (A B : ℝ),
      MeasureTheory.IsProbabilityMeasure μ ∧
      θ ∈ Set.Ioo 0 (2 * Real.pi) ∧
      α ∈ Set.Ioo 0 1 ∧
      x₁ ≠ 0 ∧
      ω 1 ≠ 0 ∧
      stochKmL2Seq x₁ ω θ α 2 true ≠ stochKmL2Seq x₁ ω θ α 2 false ∧
      HasAffineNoiseBound ω (stochKmL2Seq x₁ ω θ α) ℱ μ A B ∧
      0 < B ∧
      B < (1 - l2ContractionFactor θ α) / α ^ 2 ∧
      ∀ k ≥ 1, ∫ u, ‖stochKmL2Seq x₁ ω θ α k u - 0‖ ^ 2 ∂μ ≤
        (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1) * ‖x₁ - 0‖ ^ 2 +
          A * α ^ 2 * (1 - (l2ContractionFactor θ α + α ^ 2 * B) ^ (k - 1)) /
            (1 - (l2ContractionFactor θ α + α ^ 2 * B)) := by
  let : MeasureTheory.IsProbabilityMeasure witnessMeasure := isProbabilityMeasure_witnessMeasure
  have hθ : Real.pi / 2 ∈ Set.Ioo 0 (2 * Real.pi) :=
    ⟨Real.pi_div_two_pos, by linarith [Real.pi_pos]⟩
  have hα : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hx1_ne : mkEuclid2 1 0 ≠ 0 := by
    intro h
    have h0 : mkEuclid2 1 0 0 = (0 : Euclid2) 0 := congr_arg (fun v ↦ v 0) h
    simp at h0
  have hω1_ne : witnessNoise 1 ≠ 0 := by
    intro h
    have h0 : witnessNoise 1 true 0 = (0 : Euclid2) 0 := congr_arg (fun f ↦ f true 0) h
    simp [witnessNoise] at h0
  have htraj_rand :
      stochKmL2Seq (mkEuclid2 1 0) witnessNoise (Real.pi / 2) (1 / 2) 2 true ≠
        stochKmL2Seq (mkEuclid2 1 0) witnessNoise (Real.pi / 2) (1 / 2) 2 false := by
    intro h
    have h0 := congr_arg (fun v : Euclid2 ↦ v 0) h
    simp [stochKmL2Seq, stochKmL2Step, witnessNoise] at h0
    linarith
  have hrate : l2ContractionFactor (Real.pi / 2) (1 / 2) = 1 / 2 := by
    rw [l2ContractionFactor_def, Real.cos_pi_div_two]
    norm_num
  have hB_lt :
      (1 / 4 : ℝ) < (1 - l2ContractionFactor (Real.pi / 2) (1 / 2)) / (1 / 2 : ℝ) ^ 2 := by
    rw [hrate]
    norm_num
  refine ⟨witnessFiltration, witnessMeasure, Real.pi / 2, 1 / 2, mkEuclid2 1 0, witnessNoise,
    1, 1 / 4, isProbabilityMeasure_witnessMeasure, hθ, hα, hx1_ne, hω1_ne, htraj_rand,
    hasAffineNoiseBound_witness, by norm_num, hB_lt, fun k hk ↦ ?_⟩
  exact stoch_l2_finite_sample_bound hθ hα (mkEuclid2 1 0) witnessNoise
    hasAffineNoiseBound_witness (by norm_num) hB_lt hk

end Witness

end

end Papers.arxiv_2309_04867

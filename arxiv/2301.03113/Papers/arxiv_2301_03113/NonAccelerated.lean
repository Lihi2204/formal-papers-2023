module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, Yang Luo, "Randomized
   Block-Coordinate Optimistic Gradient Algorithms for Root-Finding Problems", arXiv:2301.03113v5,
   https://arxiv.org/abs/2301.03113v5, DOI: https://doi.org/10.1287/moor.2024.0414. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03113.Basic
public import Papers.arxiv_2301_03113.NonAcceleratedBase

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund

/-!
# Convergence Analysis of the Non-Accelerated RCOG Method

This module formalizes the one-iteration Lyapunov descent lemma, ergodic sublinear convergence
theorems, explicit uniform and non-uniform stepsize specializations, and Robbins–Siegmund
almost-sure residual convergence for the non-accelerated Randomized Block-Coordinate Optimistic
Gradient (RCOG) scheme, following Quoc Tran-Dinh and Yang Luo, *Randomized Block-Coordinate
Optimistic Gradient Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`,
DOI `10.1287/moor.2024.0414`):

- **Block-dependent one-iteration descent**: `rcog_one_iter_descent`,
  lifted from `rcogBlock_one_step_sum_descent` via `rcogBlock_condExp_potential_eq_sum`.
- **Block-dependent ergodic convergence**:
  `rcogBlock_stepsize_upper_valid`, `rcog_stepsize_lower_bound_necessary`, `rcog_convergence`, and
  its star-monotone ($\rho = 0$) specialization `rcog_convergence_starMonotone`.
- **Scalar global-Lipschitz and fixed-point convergence**: `rcog_convergence_globalLipschitz` and
  `rcog_fixedPoint_convergence` (used by `FedOG`).
- **Simple stepsizes, almost-sure convergence, and non-uniform sampling**:
  `rcog_simple_block_stepsize_valid`, `rcog_simple_stepsize_rate`, `rcog_almost_sure`,
  `rcog_simple_almost_sure`, and `rcog_nonuniform_stepsize_rate`.

## Main declarations

- `rcog_one_iter_descent`
- `rcogBlock_stepsize_upper_valid`, `rcog_stepsize_lower_bound_necessary`
- `rcog_convergence`, `rcog_convergence_starMonotone`
- `rcog_convergence_globalLipschitz`, `rcog_fixedPoint_convergence`
- `rcog_simple_block_stepsize_valid`, `rcog_simple_stepsize_rate`
- `rcog_almost_sure`, `rcog_simple_almost_sure`
- `rcog_nonuniform_stepsize_rate`

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- , : `rcog_one_iter_descent`.
- , , ,
  : `rcogBlock_stepsize_upper_valid`, `rcog_convergence`,
  `rcog_convergence_starMonotone`.
- , : `rcog_simple_block_stepsize_valid`,
  `rcog_simple_stepsize_rate`, `rcog_almost_sure`, `rcog_simple_almost_sure`.
- : `rcog_nonuniform_stepsize_rate`.
- Global-Lipschitz and fixed-point specializations: `rcog_convergence_globalLipschitz`,
  `rcog_fixedPoint_convergence`.

## Formalization notes

- **Stepsize lower bound in Theorem 1** (, ,
  lines 642 and 666): Equation  states
  $L_i\rho_i < \kappa_i\sqrt{p_i}\bigl[1 - \frac{(1+\sigma_i)(1-\gamma_i)}{\gamma_i p_i}\bigr]$ and
  $0 < \eta_i \le \frac{\kappa_i\sqrt{p_i}}{\gamma_i L_i}$, omitting the lower bound
  $\eta_i > \frac{\rho_i p_i}{\gamma_i p_i - (1+\sigma_i)(1-\gamma_i)}$ that the paper's own proof
  explicitly imposes on line 666 to ensure $\psi_i > 0$. When $\rho_i > 0$, sufficiently small
  $\eta_i > 0$ satisfy  while making $\psi_i < 0$
  (`rcog_stepsize_lower_bound_necessary`). `rcog_convergence` includes this exact lower bound from
  line 666 (which holds automatically when $\rho_i \le 0$ as in `rcog_convergence_starMonotone`,
  and holds at the upper endpoint $\eta_i = \frac{\kappa_i\sqrt{p_i}}{\gamma_i L_i}$ under
   by `rcogBlock_stepsize_upper_valid` and
  `rcog_simple_block_stepsize_valid`).
- **Sharp exponent extremum in Remark 2 for $0 < \nu < 1$** (, line 710):
  For $p_i = L_i^\nu / S_\nu$ with $\psi_i = L_i^{2\nu - 2} / (16 S_\nu^2)$, when $\nu \ge 1$ the
  exponent $2\nu - 2 \ge 0$ yields $\psi_{\min} = L_{\min}^{2\nu - 2} / (16 S_\nu^2)$ and the
  stated denominator $L_{\min}^{\nu - 1}$. When $0 < \nu < 1$, the exponent $2\nu - 2 < 0$ is
  negative, so $t \mapsto t^{2\nu - 2}$ is decreasing on $(0, \infty)$ and
  $\psi_{\min} = L_{\max}^{2\nu - 2} / (16 S_\nu^2)$, giving the sharp denominator
  $L_{\max}^{\nu - 1}$ rather than $L_{\min}^{\nu - 1}$. `rcog_nonuniform_stepsize_rate` proves
  all three regimes ($\nu = 1$, $1 \le \nu$, and $0 < \nu < 1$).
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace MeasureTheory

/-! ### Conditional One-Iteration Descent (Lemma 1) -/

section OneIterDescent

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- **One-iteration conditional Lyapunov descent for block-dependent RCOG**: conditioned on
$\mathcal{F}_k$, the block-dependent Lyapunov potential $\mathcal{P}_{k+1}$ obeys
$\mathbb{E}[\mathcal{P}_{k+1} \mid \mathcal{F}_k] \le \mathcal{P}_k - \sum_i \psi_i \|[Gx^k]_i\|^2$
almost surely whenever $L_i^2 \gamma_i^2 \eta_i^2 (2 - p_i + 2\sigma_i) \le p_i \sigma_i$. -/
theorem rcog_one_iter_descent
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ ρ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L) (hWM : IsWeightedWeakMinty G xStar ρ)
    (hσ : ∀ i, 0 ≤ σ i) (hη : ∀ i, 0 < η i) (hγ_pos : ∀ i, 0 < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hparam : ∀ i, L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) ≤ p i * σ i)
    (x₀ : PiLp 2 E) (k : ℕ) :
    μ[fun ω' ↦ rcogBlockPotential G η γ σ xStar
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
        (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦ rcogBlockPotential G η γ σ xStar
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)
        (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k) -
        ∑ i, rcogBlockPsi p η γ ρ σ i *
          ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 := by
  refine (rcogBlock_condExp_potential_eq_sum G η γ σ xStar x₀ hsamp k).mono fun ω' hω' ↦ ?_
  rw [hω']
  exact rcogBlock_one_step_sum_descent hxStar hLip hWM hsamp.pos hsamp.sum_eq_one hσ hη
    hγ_pos hγ_lt hparam _ _

end OneIterDescent

/-! ### Stepsize Feasibility and Theorem 1 Counterexample Note -/

section StepsizeFeasibility

/-- **Feasibility of the upper endpoint stepsize under **: whenever
$p_i, L_i, \sigma_i > 0$, $\frac{1+\sigma_i}{1+\sigma_i+p_i} < \gamma_i < 1$, and
$L_i\rho_i < \kappa_i\sqrt{p_i}\bigl(1 - \frac{(1+\sigma_i)(1-\gamma_i)}{\gamma_i p_i}\bigr)$
with $\kappa_i = \sqrt{\sigma_i / (2(1+\sigma_i))}$, the upper-endpoint stepsize
$\eta_i = \frac{\kappa_i\sqrt{p_i}}{\gamma_i L_i}$ is strictly positive and strictly exceeds the
lower bound $\frac{\rho_i p_i}{\gamma_i p_i - (1+\sigma_i)(1-\gamma_i)}$, so the admissible
stepsize interval in Theorem 1 is nonempty and `rcogBlockPsi` is positive. -/
theorem rcogBlock_stepsize_upper_valid {ι : Type*} {p L σ γ ρ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i) (hσ : ∀ i, 0 < σ i)
    (hγ_low : ∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hρ : ∀ i, L i * ρ i <
      Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) *
        (1 - (1 + σ i) * (1 - γ i) / (γ i * p i))) :
    let η : ι → ℝ := fun i ↦
      Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i)
    (∀ i, 0 < η i) ∧
      (∀ i, ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i) ∧
      (∀ i, 0 < rcogBlockPsi p η γ ρ σ i) := by
  intro η
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦
    lt_trans (div_pos (by linarith [hσ i]) (by linarith [hσ i, hp i])) (hγ_low i)
  have hη_pos : ∀ i, 0 < η i := fun i ↦ by
    dsimp only [η]
    have hκ : 0 < Real.sqrt (σ i / (2 * (1 + σ i))) :=
      Real.sqrt_pos.mpr (div_pos (hσ i) (by linarith [hσ i]))
    have hsp : 0 < Real.sqrt (p i) := Real.sqrt_pos.mpr (hp i)
    exact div_pos (mul_pos hκ hsp) (mul_pos (hγ_pos i) (hL i))
  have hη_low : ∀ i, ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i := by
    intro i
    have hden_pos : 0 < 1 + σ i + p i := by linarith [hσ i, hp i]
    have hgap : 0 < γ i * p i - (1 + σ i) * (1 - γ i) := by
      have hmul : 1 + σ i < γ i * (1 + σ i + p i) := (div_lt_iff₀ hden_pos).mp (hγ_low i)
      linarith
    have hγi : 0 < γ i := hγ_pos i
    have hpi : 0 < p i := hp i
    have hLi : 0 < L i := hL i
    rw [div_lt_iff₀ hgap]
    dsimp only [η]
    have hbrack :
        1 - (1 + σ i) * (1 - γ i) / (γ i * p i) =
          (γ i * p i - (1 + σ i) * (1 - γ i)) / (γ i * p i) := by
      field_simp [hγi.ne', hpi.ne']
    have hρi := hρ i
    rw [hbrack] at hρi
    have hmul := mul_lt_mul_of_pos_right hρi (div_pos hpi hLi)
    have hlhs : L i * ρ i * (p i / L i) = ρ i * p i := by
      field_simp [hLi.ne']
    have hrhs :
        Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) *
            ((γ i * p i - (1 + σ i) * (1 - γ i)) / (γ i * p i)) * (p i / L i) =
          Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i) *
            (γ i * p i - (1 + σ i) * (1 - γ i)) := by
      field_simp [hγi.ne', hpi.ne', hLi.ne']
    linarith
  refine ⟨hη_pos, hη_low, fun i ↦ rcogBlockPsi_pos (hp i) (hσ i) (hγ_low i) (hγ_lt i)
    (hη_pos i) (hη_low i)⟩

/-- **Necessity of the lower bound on $\eta_i$ in Theorem 1**: for $n = 1$, $p_0 = 1$, $L_0 = 1$,
$\sigma_0 = 1$, $\gamma_0 = 4/5$, $\rho_0 = 1/8$, and $\eta_0 = 1/10$, all inequalities in
 hold yet `rcogBlockPsi p η γ ρ σ 0 < 0`. -/
theorem rcog_stepsize_lower_bound_necessary :
    let p : Fin 1 → ℝ := fun _ ↦ 1
    let L : Fin 1 → ℝ := fun _ ↦ 1
    let σ : Fin 1 → ℝ := fun _ ↦ 1
    let γ : Fin 1 → ℝ := fun _ ↦ 4 / 5
    let ρ : Fin 1 → ℝ := fun _ ↦ 1 / 8
    let η : Fin 1 → ℝ := fun _ ↦ 1 / 10
    (∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) ∧
      (∀ i, γ i < 1) ∧
      (∀ i, L i * ρ i <
        Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) *
          (1 - (1 + σ i) * (1 - γ i) / (γ i * p i))) ∧
      (∀ i, 0 < η i) ∧
      (∀ i, η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i)) ∧
      rcogBlockPsi p η γ ρ σ 0 < 0 := by
  have hsqrt : Real.sqrt ((1 : ℝ) / (2 * (1 + 1))) = 1 / 2 := by
    rw [show (1 : ℝ) / (2 * (1 + 1)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num, fun _ ↦ ?_, fun _ ↦ by norm_num,
    fun _ ↦ ?_, ?_⟩
  · simp only [hsqrt, Real.sqrt_one]
    norm_num
  · simp only [hsqrt, Real.sqrt_one]
    norm_num
  · rw [rcogBlockPsi_def]
    norm_num

end StepsizeFeasibility

/-! ### Main Convergence Theorems (Theorem 1 and Specializations) -/

section Convergence

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

private lemma norm_add_sq_le_two_mul_local {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsub : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_sub_sq_real] at *
  linarith

omit [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private lemma rcogBlock_param_of_eta_high {p L σ η γ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i) (hσ : ∀ i, 0 < σ i)
    (hγ_pos : ∀ i, 0 < γ i) (hη_pos : ∀ i, 0 < η i)
    (hη_high : ∀ i, η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i))
    (i : ι) :
    L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 * (1 + σ i)) ≤ p i * σ i := by
  have hγL : 0 < γ i * L i := mul_pos (hγ_pos i) (hL i)
  have hmul : γ i * L i * η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) := by
    calc γ i * L i * η i
        ≤ γ i * L i * (Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i)) :=
          mul_le_mul_of_nonneg_left (hη_high i) hγL.le
      _ = Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) := mul_div_cancel₀ _ hγL.ne'
  have hsq : (γ i * L i * η i) ^ 2 ≤
      (Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i)) ^ 2 :=
    pow_le_pow_left₀ (mul_pos hγL (hη_pos i)).le hmul 2
  have h2σ : 0 < 2 * (1 + σ i) := by linarith [hσ i]
  have hrhs : (Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i)) ^ 2 =
      σ i / (2 * (1 + σ i)) * p i := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (hσ i).le h2σ.le), Real.sq_sqrt (hp i).le]
  rw [hrhs] at hsq
  have hsq2 : L i ^ 2 * γ i ^ 2 * η i ^ 2 ≤ σ i * p i / (2 * (1 + σ i)) := by
    have heq1 : (γ i * L i * η i) ^ 2 = L i ^ 2 * γ i ^ 2 * η i ^ 2 := by ring
    have heq2 : σ i / (2 * (1 + σ i)) * p i = σ i * p i / (2 * (1 + σ i)) := by ring
    linarith
  have hfin := (le_div_iff₀ h2σ).mp hsq2
  linarith

/-- **Convergence of the block-dependent non-accelerated RCOG method**:
under block-coordinate Lipschitz continuity (`IsBlockLipschitz`) and block-weighted weak Minty
conditions (`IsWeightedWeakMinty`), proves $\psi_i > 0$, $\psi_{\min} > 0$, full-expectation
Lyapunov descent
$\mathbb{E}[\mathcal{P}_{k+1}] \le \mathbb{E}[\mathcal{P}_k] - \sum_i \psi_i
\mathbb{E}[\|[Gx^k]_i\|^2]$, and the ergodic convergence bound
$\frac{\psi_{\min}}{K+1}\sum_{k=0}^K \mathbb{E}[\|Gx^k\|^2] \le
\frac{1}{K+1}\sum_{k=0}^K \sum_i \psi_i \mathbb{E}[\|[Gx^k]_i\|^2] \le
\frac{3\|x^0 - x^\star\|^2}{K+1}$. -/
theorem rcog_convergence
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ ρ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L) (hL : ∀ i, 0 < L i)
    (hWM : IsWeightedWeakMinty G xStar ρ)
    (hσ : ∀ i, 0 < σ i)
    (hγ_low : ∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hη_pos : ∀ i, 0 < η i)
    (hη_low : ∀ i, ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i)
    (hη_high : ∀ i, η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i))
    (x₀ : PiLp 2 E) :
    (∀ i, 0 < rcogBlockPsi p η γ ρ σ i) ∧
      (0 < rcogBlockPsiMin p η γ ρ σ) ∧
      (∀ k : ℕ,
        ∫ ω', rcogBlockPotential G η γ σ xStar
            (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
            (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) ∂μ ≤
          ∫ ω', rcogBlockPotential G η γ σ xStar
            (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)
            (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k) ∂μ -
          ∑ i, rcogBlockPsi p η γ ρ σ i *
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ) ∧
      (∀ K : ℕ,
        rcogBlockPsiMin p η γ ρ σ / (K + 1 : ℝ) *
            ∑ k ∈ Finset.range (K + 1),
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∑ i, rcogBlockPsi p η γ ρ σ i *
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ∧
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∑ i, rcogBlockPsi p η γ ρ σ i *
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
          3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ)) := by
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦
    lt_trans (div_pos (by linarith [hσ i]) (by linarith [hσ i, hsamp.pos i])) (hγ_low i)
  have hψ_pos : ∀ i, 0 < rcogBlockPsi p η γ ρ σ i := fun i ↦
    rcogBlockPsi_pos (hsamp.pos i) (hσ i) (hγ_low i) (hγ_lt i) (hη_pos i) (hη_low i)
  have hψMin_pos : 0 < rcogBlockPsiMin p η γ ρ σ := rcogBlockPsiMin_pos hψ_pos
  have h2σ_bound : ∀ i, L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 * (1 + σ i)) ≤ p i * σ i :=
    rcogBlock_param_of_eta_high hsamp.pos hL hσ hγ_pos hη_pos hη_high
  have hparam : ∀ i, L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) ≤ p i * σ i := by
    intro i
    have hnonneg : 0 ≤ L i ^ 2 * γ i ^ 2 * η i ^ 2 := by positivity
    have hstep : L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) ≤
        L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 * (1 + σ i)) :=
      mul_le_mul_of_nonneg_left (by linarith [hsamp.pos i]) hnonneg
    exact hstep.trans (h2σ_bound i)
  let x : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') n
  let xP : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') n
  let P : ℕ → Ω → ℝ := fun n ω' ↦ rcogBlockPotential G η γ σ xStar (x n ω') (xP n ω')
  let ψ : ι → ℝ := rcogBlockPsi p η γ ρ σ
  have hP_int : ∀ n, MeasureTheory.Integrable (P n) μ := fun n ↦
    hsamp.integrable_of_rcogBlockPair G η γ x₀ n
      (fun st ↦ rcogBlockPotential G η γ σ xStar st.1 st.2)
  have hGi_int : ∀ n i, MeasureTheory.Integrable (fun ω' ↦ ‖G (x n ω') i‖ ^ 2) μ := fun n i ↦
    hsamp.integrable_of_rcogBlockPair G η γ x₀ n (fun st ↦ ‖G st.1 i‖ ^ 2)
  have hdesc : ∀ k : ℕ,
      ∫ ω', P (k + 1) ω' ∂μ ≤
        ∫ ω', P k ω' ∂μ - ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ := by
    intro k
    have hcond := rcog_one_iter_descent hsamp hxStar hLip hWM (fun i ↦ (hσ i).le) hη_pos
      hγ_pos hγ_lt hparam x₀ k
    have hsum_int :
        MeasureTheory.Integrable (fun ω' ↦ ∑ i, ψ i * ‖G (x k ω') i‖ ^ 2) μ :=
      MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ (hGi_int k i).const_mul (ψ i)
    have hsub_int :
        MeasureTheory.Integrable (fun ω' ↦ P k ω' - ∑ i, ψ i * ‖G (x k ω') i‖ ^ 2) μ :=
      (hP_int k).sub hsum_int
    have hmono := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp hsub_int hcond
    rw [MeasureTheory.integral_condExp (ℱ.le k), MeasureTheory.integral_sub (hP_int k) hsum_int,
      MeasureTheory.integral_finsetSum Finset.univ
        (fun i _ ↦ (hGi_int k i).const_mul (ψ i))] at hmono
    simp_rw [MeasureTheory.integral_const_mul] at hmono
    exact hmono
  have hP0_le : rcogBlockPotential G η γ σ xStar x₀ x₀ ≤ 3 * ‖x₀ - xStar‖ ^ 2 := by
    rw [rcogBlockPotential_self, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simp only [PiLp.sub_apply, PiLp.add_apply, blockScale_apply]
    have hsplit : x₀ i + (γ i * η i) • G x₀ i - xStar i =
        (x₀ i - xStar i) + (γ i * η i) • (G x₀ i - G xStar i) := by
      rw [hxStar, PiLp.zero_apply, sub_zero]
      abel
    have hsqG : ‖G x₀ i - G xStar i‖ ^ 2 ≤ L i ^ 2 * ‖x₀ i - xStar i‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLip x₀ xStar i) 2
    have hpi_le : p i ≤ 1 := by
      calc p i ≤ ∑ j, p j :=
            Finset.single_le_sum (fun j _ ↦ (hsamp.pos j).le) (Finset.mem_univ i)
        _ = 1 := hsamp.sum_eq_one
    have hcoeff : 2 * γ i ^ 2 * η i ^ 2 * L i ^ 2 ≤ 1 := by
      have h1 := h2σ_bound i
      have h1σ : 0 < 1 + σ i := by linarith [hσ i]
      have h2 : 2 * γ i ^ 2 * η i ^ 2 * L i ^ 2 * (1 + σ i) ≤ p i * σ i := by linarith
      have h3 : p i * σ i ≤ 1 * (1 + σ i) := by nlinarith [hσ i]
      nlinarith
    calc ‖x₀ i + (γ i * η i) • G x₀ i - xStar i‖ ^ 2
        = ‖(x₀ i - xStar i) + (γ i * η i) • (G x₀ i - G xStar i)‖ ^ 2 := by rw [hsplit]
      _ ≤ 2 * ‖x₀ i - xStar i‖ ^ 2 + 2 * ‖(γ i * η i) • (G x₀ i - G xStar i)‖ ^ 2 :=
          norm_add_sq_le_two_mul_local _ _
      _ = 2 * ‖x₀ i - xStar i‖ ^ 2 + 2 * γ i ^ 2 * η i ^ 2 * ‖G x₀ i - G xStar i‖ ^ 2 := by
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring
      _ ≤ 2 * ‖x₀ i - xStar i‖ ^ 2 + 2 * γ i ^ 2 * η i ^ 2 * (L i ^ 2 * ‖x₀ i - xStar i‖ ^ 2) := by
          gcongr
      _ = (2 + 2 * γ i ^ 2 * η i ^ 2 * L i ^ 2) * ‖x₀ i - xStar i‖ ^ 2 := by ring
      _ ≤ 3 * ‖x₀ i - xStar i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  refine ⟨hψ_pos, hψMin_pos, hdesc, fun K ↦ ?_⟩
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hleft :
      rcogBlockPsiMin p η γ ρ σ / (K + 1 : ℝ) *
          ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ := by
    rw [div_eq_inv_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hK1.le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hnorm : ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ = ∑ i, ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ := by
      have heq : (fun ω' ↦ ‖G (x k ω')‖ ^ 2) = fun ω' ↦ ∑ i, ‖G (x k ω') i‖ ^ 2 := by
        ext ω'
        rw [PiLp.norm_sq_eq_of_L2]
      rw [heq]
      exact MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦ hGi_int k i
    rw [hnorm, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (rcogBlockPsiMin_le p η γ ρ σ i)
        (MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  have hright :
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ ≤
        3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) := by
    have htel :
        ∑ k ∈ Finset.range (K + 1), ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ ≤
          ∫ ω', P 0 ω' ∂μ - ∫ ω', P (K + 1) ω' ∂μ := by
      calc ∑ k ∈ Finset.range (K + 1), ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ
          ≤ ∑ k ∈ Finset.range (K + 1), (∫ ω', P k ω' ∂μ - ∫ ω', P (k + 1) ω' ∂μ) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
        _ = ∫ ω', P 0 ω' ∂μ - ∫ ω', P (K + 1) ω' ∂μ :=
            Finset.sum_range_sub' (fun k ↦ ∫ ω', P k ω' ∂μ) (K + 1)
    have hPK_nonneg : 0 ≤ ∫ ω', P (K + 1) ω' ∂μ :=
      MeasureTheory.integral_nonneg fun ω' ↦ rcogBlockPotential_nonneg (fun i ↦ (hσ i).le) _ _ _
    have hP0_int : ∫ ω', P 0 ω' ∂μ = rcogBlockPotential G η γ σ xStar x₀ x₀ := by
      have hconst : P 0 = fun _ ↦ rcogBlockPotential G η γ σ xStar x₀ x₀ := by
        ext ω'
        simp only [P, x, xP, rcogBlockSeq_zero, rcogBlockPrev_zero]
      rw [hconst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
    have hsum_le :
        ∑ k ∈ Finset.range (K + 1), ∑ i, ψ i * ∫ ω', ‖G (x k ω') i‖ ^ 2 ∂μ ≤
          3 * ‖x₀ - xStar‖ ^ 2 := by
      linarith
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK1.le)
  exact ⟨hleft, hright⟩

/-- **Star-monotone ($\rho = 0$) specialization of block-dependent non-accelerated RCOG
convergence**: when $\langle Gx, x - x^\star \rangle \ge 0$ for all $x$, any block stepsizes
satisfying $\frac{1+\sigma_i}{1+\sigma_i+p_i} < \gamma_i < 1$ and
$0 < \eta_i \le \frac{\kappa_i\sqrt{p_i}}{\gamma_i L_i}$ yield full-expectation Lyapunov descent
and the $O(1/K)$ ergodic convergence bound. -/
theorem rcog_convergence_starMonotone
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L) (hL : ∀ i, 0 < L i)
    (hMono : ∀ x, 0 ≤ ⟪G x, x - xStar⟫_ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hγ_low : ∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hη_pos : ∀ i, 0 < η i)
    (hη_high : ∀ i, η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i))
    (x₀ : PiLp 2 E) :
    (∀ i, 0 < rcogBlockPsi p η γ 0 σ i) ∧
      (0 < rcogBlockPsiMin p η γ 0 σ) ∧
      (∀ k : ℕ,
        ∫ ω', rcogBlockPotential G η γ σ xStar
            (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
            (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) ∂μ ≤
          ∫ ω', rcogBlockPotential G η γ σ xStar
            (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)
            (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k) ∂μ -
          ∑ i, rcogBlockPsi p η γ 0 σ i *
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ) ∧
      (∀ K : ℕ,
        rcogBlockPsiMin p η γ 0 σ / (K + 1 : ℝ) *
            ∑ k ∈ Finset.range (K + 1),
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∑ i, rcogBlockPsi p η γ 0 σ i *
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ∧
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∑ i, rcogBlockPsi p η γ 0 σ i *
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 ∂μ ≤
          3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ)) := by
  have hWM : IsWeightedWeakMinty G xStar 0 := by
    rw [isWeightedWeakMinty_iff]
    intro x
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] using hMono x
  have hη_low : ∀ i, (0 : ι → ℝ) i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i := fun i ↦ by
    simpa only [Pi.zero_apply, zero_mul, zero_div] using hη_pos i
  exact rcog_convergence hsamp hxStar hLip hL hWM hσ hγ_low hγ_lt hη_pos hη_low hη_high x₀

/-- **Convergence of the scalar-stepsize non-accelerated RCOG method under global Lipschitz
continuity and weak Minty conditions**: proves $\psi > 0$, full-expectation Lyapunov descent, and
the $O(1/K)$ ergodic squared-residual rate whenever $G$ is globally $L$-Lipschitz with $L > 0$,
$\frac{\max(0, \rho)}{\omega} < \gamma \le \frac{\sqrt{p_{\min}}}{2\omega L}$, and
$\gamma < \eta < \gamma + \frac{(\omega\gamma - \rho) p_{\min}}{2\omega}$. -/
theorem rcog_convergence_globalLipschitz
    {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {L ω η γ ρ : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hL : 0 < L)
    (hWM : IsWeakMinty G xStar ρ)
    (hω : 0 < ω) (hγ_low : max 0 ρ / ω < γ)
    (hγ_high : γ ≤ Real.sqrt (rcogPMin p) / (2 * ω * L))
    (hη_low : γ < η) (hη_high : η < γ + (ω * γ - ρ) * rcogPMin p / (2 * ω))
    (x₀ : PiLp 2 E) :
    0 < rcogPsi ω η γ ρ (rcogPMin p) ∧
      (∀ k : ℕ,
        ∫ ω', rcogPotential G ω γ (fun _ ↦ 1) xStar
            (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
            (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) ∂μ ≤
          ∫ ω', rcogPotential G ω γ (fun _ ↦ 1) xStar
            (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
            (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) ∂μ -
          rcogPsi ω η γ ρ (rcogPMin p) *
            ∫ ω', ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
      (∀ K : ℕ,
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          5 * ‖x₀ - xStar‖ ^ 2 / (2 * rcogPsi ω η γ ρ (rcogPMin p) * (K + 1 : ℝ))) := by
  have hpMin_pos : 0 < rcogPMin p := rcogPMin_pos hsamp.pos
  have hψ_pos : 0 < rcogPsi ω η γ ρ (rcogPMin p) :=
    rcogPsi_pos hω hpMin_pos hη_low hη_high
  have hγ_pos : 0 < γ :=
    lt_of_le_of_lt (div_nonneg (le_max_left 0 ρ) hω.le) hγ_low
  have hparam : 4 * ω ^ 2 * γ ^ 2 * L ^ 2 ≤ rcogPMin p := by
    have hden : 0 < 2 * ω * L := by positivity
    have hmul : 2 * ω * L * γ ≤ Real.sqrt (rcogPMin p) := by
      calc 2 * ω * L * γ ≤ 2 * ω * L * (Real.sqrt (rcogPMin p) / (2 * ω * L)) :=
            mul_le_mul_of_nonneg_left hγ_high hden.le
        _ = Real.sqrt (rcogPMin p) := mul_div_cancel₀ _ hden.ne'
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [Real.sq_sqrt hpMin_pos.le] at hsq
    linarith
  have hcond := fun k ↦
    rcog_one_iter_descent_globalLipschitz hsamp hLip hWM hω hη_low hparam x₀ k
  have hP0 : rcogPotential G ω γ (fun _ ↦ 1) xStar x₀ x₀ ≤ (5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
    refine rcogPotential_self_le_of_zero hxStar ?_
    have hsq : ‖G x₀ - G xStar‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hLip x₀ xStar) 2
    have hpMin_le1 : rcogPMin p ≤ 1 :=
      rcogPMin_le_one (fun i ↦ (hsamp.pos i).le) hsamp.sum_eq_one
    have hcoeff : 2 * (ω * γ) ^ 2 * L ^ 2 ≤ 1 / 2 := by linarith
    calc 2 * (ω * γ) ^ 2 * ‖G x₀ - G xStar‖ ^ 2
        ≤ 2 * (ω * γ) ^ 2 * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (2 * (ω * γ) ^ 2 * L ^ 2) * ‖x₀ - xStar‖ ^ 2 := by ring
      _ ≤ (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  exact ⟨hψ_pos, rcog_integral_descent_and_rate hsamp hω hη_low hψ_pos hcond hP0⟩

/-- **Fixed-point convergence of non-accelerated RCOG under Lipschitz continuity and weak Minty
conditions**: applying RCOG to $G(x) = x - Tx$ for an $L$-Lipschitz
operator $T$ ($L \ge 0$) with a fixed point $x^\star = T x^\star$ satisfying the weak Minty
inequality $\langle x - Tx, x - x^\star \rangle \ge -\rho \|x - Tx\|^2$ gives $\psi > 0$,
Lyapunov descent, and the $O(1/K)$ ergodic fixed-point residual rate. -/
theorem rcog_fixedPoint_convergence
    {T : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {L ω η γ ρ : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : Function.IsFixedPt T xStar)
    (hLip : ∀ x y, ‖T x - T y‖ ≤ L * ‖x - y‖) (hL : 0 ≤ L)
    (hWM : IsWeakMinty (fun x ↦ x - T x) xStar ρ)
    (hω : 0 < ω) (hγ_low : max 0 ρ / ω < γ)
    (hγ_high : γ ≤ Real.sqrt (rcogPMin p) / (2 * ω * (1 + L)))
    (hη_low : γ < η) (hη_high : η < γ + (ω * γ - ρ) * rcogPMin p / (2 * ω))
    (x₀ : PiLp 2 E) :
    let G : PiLp 2 E → PiLp 2 E := fun x ↦ x - T x
    0 < rcogPsi ω η γ ρ (rcogPMin p) ∧
      (∀ k : ℕ,
        ∫ ω', rcogPotential G ω γ (fun _ ↦ 1) xStar
            (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
            (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) ∂μ ≤
          ∫ ω', rcogPotential G ω γ (fun _ ↦ 1) xStar
            (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
            (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) ∂μ -
          rcogPsi ω η γ ρ (rcogPMin p) *
            ∫ ω', ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
      (∀ K : ℕ,
        (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
          5 * ‖x₀ - xStar‖ ^ 2 / (2 * rcogPsi ω η γ ρ (rcogPMin p) * (K + 1 : ℝ))) := by
  let G : PiLp 2 E → PiLp 2 E := fun x ↦ x - T x
  have hG0 : G xStar = 0 := sub_eq_zero.mpr hxStar.eq.symm
  have hGLip : ∀ x y, ‖G x - G y‖ ≤ (1 + L) * ‖x - y‖ := fun x y ↦ by
    have hsub : G x - G y = (x - y) - (T x - T y) := by
      dsimp only [G]
      abel
    calc ‖G x - G y‖ = ‖(x - y) - (T x - T y)‖ := by rw [hsub]
      _ ≤ ‖x - y‖ + ‖T x - T y‖ := norm_sub_le _ _
      _ ≤ ‖x - y‖ + L * ‖x - y‖ := add_le_add_right (hLip x y) _
      _ = (1 + L) * ‖x - y‖ := by ring
  exact rcog_convergence_globalLipschitz hsamp hG0 hGLip (by linarith) hWM
    hω hγ_low hγ_high hη_low hη_high x₀

end Convergence

/-! ### Simple Stepsizes, Almost-Sure Convergence, and Non-Uniform Sampling (Remarks 1 & 2) -/

section Remarks

/-- **Simple block-dependent stepsize feasibility** (, lines 687–689):
for general block weights $\sigma_i > 0$, Lipschitz constants $L_i > 0$, probabilities $p_i > 0$,
and weak-Minty constants satisfying $2 L_i \rho_i < \kappa_i \sqrt{p_i}$ with
$\kappa_i = \sqrt{\sigma_i / (2(1+\sigma_i))}$, the simple stepsizes
$\gamma_i = \frac{2(1+\sigma_i)}{2(1+\sigma_i) + p_i}$ and
$\eta_i = \frac{\kappa_i \sqrt{p_i}}{L_i}\bigl(1 + \frac{p_i}{2(1+\sigma_i)}\bigr)$ satisfy
all stepsize and positivity requirements of Theorem 1. -/
theorem rcog_simple_block_stepsize_valid {ι : Type*} {p L σ ρ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i) (hσ : ∀ i, 0 < σ i)
    (hρ : ∀ i, 2 * L i * ρ i < Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i)) :
    let γ : ι → ℝ := fun i ↦ 2 * (1 + σ i) / (2 * (1 + σ i) + p i)
    let η : ι → ℝ := fun i ↦
      Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / L i *
        (1 + p i / (2 * (1 + σ i)))
    (∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) ∧
      (∀ i, γ i < 1) ∧
      (∀ i, 0 < η i) ∧
      (∀ i, η i = Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i)) ∧
      (∀ i, L i * ρ i <
        Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) *
          (1 - (1 + σ i) * (1 - γ i) / (γ i * p i))) ∧
      (∀ i, ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i) := by
  intro γ η
  have hγ_low : ∀ i, (1 + σ i) / (1 + σ i + p i) < γ i := fun i ↦ by
    dsimp only [γ]
    have hd1 : 0 < 1 + σ i + p i := by linarith [hσ i, hp i]
    have hd2 : 0 < 2 * (1 + σ i) + p i := by linarith [hσ i, hp i]
    rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [hσ i, hp i]
  have hγ_lt : ∀ i, γ i < 1 := fun i ↦ by
    dsimp only [γ]
    rw [div_lt_one (by linarith [hσ i, hp i])]
    linarith [hp i]
  have hη_eq : ∀ i, η i = Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i) := by
    intro i
    dsimp only [γ, η]
    have h1σ : 1 + σ i ≠ 0 := by linarith [hσ i]
    have hden : 2 * (1 + σ i) + p i ≠ 0 := by linarith [hσ i, hp i]
    have hLi : L i ≠ 0 := (hL i).ne'
    field_simp [h1σ, hden, hLi]
  have hhalf : ∀ i, 1 - (1 + σ i) * (1 - γ i) / (γ i * p i) = 1 / 2 := by
    intro i
    have h1σ : 1 + σ i ≠ 0 := by linarith [hσ i]
    have hden : 2 * (1 + σ i) + p i ≠ 0 := by linarith [hσ i, hp i]
    have hpi : p i ≠ 0 := (hp i).ne'
    have h1m : 1 - γ i = p i / (2 * (1 + σ i) + p i) := by
      dsimp only [γ]
      field_simp [hden]
      ring
    have hfrac : (1 + σ i) * (1 - γ i) / (γ i * p i) = 1 / 2 := by
      rw [h1m]
      dsimp only [γ]
      rw [mul_div_assoc', div_div, mul_comm (2 * (1 + σ i) / _), mul_div_assoc',
        mul_div_cancel₀ _ hden]
      field_simp [h1σ, hpi]
    linarith
  have hρ' : ∀ i, L i * ρ i <
      Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) *
        (1 - (1 + σ i) * (1 - γ i) / (γ i * p i)) := fun i ↦ by
    rw [hhalf i]
    linarith [hρ i]
  have hup := rcogBlock_stepsize_upper_valid hp hL hσ hγ_low hγ_lt hρ'
  refine ⟨hγ_low, hγ_lt, fun i ↦ ?_, hη_eq, hρ', fun i ↦ ?_⟩
  · rw [hη_eq i]
    exact hup.1 i
  · rw [hη_eq i]
    exact hup.2.1 i

private lemma rcogBlockPsi_sigma_one_zero {ι : Type*} {p L η γ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L i)) (i : ι) :
    rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = p i ^ 2 / (16 * L i ^ 2) := by
  have hpi : 0 < p i := hp i
  have hLi : 0 < L i := hL i
  have h4p : (4 : ℝ) + p i ≠ 0 := by linarith
  have hsq : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt hpi.le
  rw [rcogBlockPsi_def, hγ i, hη i]
  have halg :
      2 * (4 / (4 + p i)) * ((4 + p i) * Real.sqrt (p i) / (8 * L i)) * (1 - 4 / (4 + p i)) *
          ((4 + p i) * Real.sqrt (p i) / (8 * L i) - (0 : ι → ℝ) i / (4 / (4 + p i)) -
            (4 + p i) * Real.sqrt (p i) / (8 * L i) * (1 + 1) * (1 - 4 / (4 + p i)) /
              (4 / (4 + p i) * p i)) =
        p i * Real.sqrt (p i) ^ 2 / (16 * L i ^ 2) := by
    simp only [Pi.zero_apply, zero_div, sub_zero]
    field_simp [h4p, hpi.ne', hLi.ne']
    ring
  rw [halg, hsq]
  ring

private lemma rcogBlock_sigma_one_stepsize_hyps {ι : Type*} {p L η γ : ι → ℝ}
    (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L i)) :
    (∀ i, (1 + (1 : ℝ)) / (1 + 1 + p i) < γ i) ∧
      (∀ i, γ i < 1) ∧
      (∀ i, 0 < η i) ∧
      (∀ i, η i ≤
        Real.sqrt ((1 : ℝ) / (2 * (1 + 1))) * Real.sqrt (p i) / (γ i * L i)) := by
  have hsqrt : Real.sqrt ((1 : ℝ) / (2 * (1 + 1))) = 1 / 2 := by
    rw [show (1 : ℝ) / (2 * (1 + 1)) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hγ i]
    rw [div_lt_div_iff₀ (by linarith [hp i]) (by linarith [hp i])]
    linarith [hp i]
  · rw [hγ i, div_lt_one (by linarith [hp i])]
    linarith [hp i]
  · rw [hη i]
    have hsp : 0 < Real.sqrt (p i) := Real.sqrt_pos.mpr (hp i)
    have h4p : 0 < 4 + p i := by linarith [hp i]
    have h8L : 0 < 8 * L i := by linarith [hL i]
    positivity
  · rw [hη i, hγ i, hsqrt]
    have h4p : (4 : ℝ) + p i ≠ 0 := by linarith [hp i]
    have hLi : L i ≠ 0 := (hL i).ne'
    apply le_of_eq
    field_simp [h4p, hLi]
    ring

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [Nonempty ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

omit [Nonempty ι] in
private lemma rcogBlock_best_iterate_le_sqrt_avg
    {G : PiLp 2 E → PiLp 2 E} {p η γ : ι → ℝ} {iSeq : ℕ → Ω → ι}
    (hsamp : IsBlockSampling p iSeq ℱ μ) (x₀ : PiLp 2 E) (K : ℕ) :
    Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
        (fun k ↦ ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ∂μ) ≤
      Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
        ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) := by
  let x : ℕ → Ω → PiLp 2 E := fun k ω' ↦ rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k
  let s : Finset ℕ := Finset.range (K + 1)
  have hsne : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
  let m : ℝ := s.inf' hsne (fun k ↦ ∫ ω', ‖G (x k ω')‖ ∂μ)
  have hm_nonneg : 0 ≤ m := by
    rw [Finset.le_inf'_iff]
    intro k _
    exact MeasureTheory.integral_nonneg fun ω' ↦ norm_nonneg _
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have hbest_sq : m ^ 2 ≤ (K + 1 : ℝ)⁻¹ * ∑ k ∈ s, ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ := by
    have hsum_le : (K + 1 : ℝ) * m ^ 2 ≤ ∑ k ∈ s, ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ := by
      have hcard : (K + 1 : ℝ) * m ^ 2 = ∑ _k ∈ s, m ^ 2 := by simp [s]
      rw [hcard]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hle : m ≤ ∫ ω', ‖G (x k ω')‖ ∂μ :=
        Finset.inf'_le (fun j ↦ ∫ ω', ‖G (x j ω')‖ ∂μ) hk
      have hf1 : MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω')‖) μ :=
        hsamp.integrable_of_rcogBlockPair G η γ x₀ k (fun st ↦ ‖G st.1‖)
      have hf2 : MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω')‖ ^ 2) μ :=
        hsamp.integrable_of_rcogBlockPair G η γ x₀ k (fun st ↦ ‖G st.1‖ ^ 2)
      calc m ^ 2 ≤ (∫ ω', ‖G (x k ω')‖ ∂μ) ^ 2 := pow_le_pow_left₀ hm_nonneg hle 2
        _ ≤ ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ := sq_integral_le_integral_sq hf1 hf2
    calc m ^ 2 = (K + 1 : ℝ)⁻¹ * ((K + 1 : ℝ) * m ^ 2) := by
          rw [inv_mul_cancel_left₀ hK1.ne']
      _ ≤ (K + 1 : ℝ)⁻¹ * ∑ k ∈ s, ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hK1.le)
  change m ≤ Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ s, ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ)
  rw [← Real.sqrt_sq hm_nonneg]
  exact Real.sqrt_le_sqrt hbest_sq

/-- **Explicit simple stepsize rate under uniform sampling and star-monotonicity**: when
$p_i = 1 / |\iota|$, $L_i = L > 0$, $\rho = 0$, $\sigma_i = 1$, $\gamma_i = \frac{4}{4 + p_i}$,
and $\eta_i = \frac{(4 + p_i)\sqrt{p_i}}{8 L}$, every block descent weight equals
$\psi_i = (16 |\iota|^2 L^2)^{-1}$ and for all $K \in \mathbb{N}$,
$\min_{0 \le k \le K} \mathbb{E}[\|Gx^k\|] \le
\bigl(\frac{1}{K+1}\sum_{k=0}^K \mathbb{E}[\|Gx^k\|^2]\bigr)^{1/2} \le
\frac{4\sqrt{3}\,|\iota| L \|x^0 - x^\star\|}{\sqrt{K+1}}$. -/
theorem rcog_simple_stepsize_rate
    {G : PiLp 2 E → PiLp 2 E} {p η γ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E} {L : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hp : ∀ i, p i = (Fintype.card ι : ℝ)⁻¹)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G (fun _ ↦ L)) (hL : 0 < L)
    (hMono : ∀ x, 0 ≤ ⟪G x, x - xStar⟫_ℝ)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L))
    (x₀ : PiLp 2 E) :
    (∀ i, rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = (16 * (Fintype.card ι : ℝ) ^ 2 * L ^ 2)⁻¹) ∧
      ∀ K : ℕ,
        Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
            (fun k ↦ ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ∂μ) ≤
          Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
        Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          4 * Real.sqrt 3 * (Fintype.card ι : ℝ) * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hψ_eq : ∀ i, rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = (16 * n ^ 2 * L ^ 2)⁻¹ := fun i ↦ by
    rw [rcogBlockPsi_sigma_one_zero (L := fun _ ↦ L) hsamp.pos (fun _ ↦ hL) hγ hη i, hp i]
    dsimp only [n]
    field_simp [hn_pos.ne', hL.ne']
  have hψMin_eq : rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) = (16 * n ^ 2 * L ^ 2)⁻¹ := by
    rw [rcogBlockPsiMin_def, show rcogBlockPsi p η γ 0 (fun _ ↦ 1) =
      fun _ ↦ (16 * n ^ 2 * L ^ 2)⁻¹ from funext hψ_eq, Finset.inf'_const]
  have ⟨hγ_low, hγ_lt, hη_pos, hη_high⟩ :=
    rcogBlock_sigma_one_stepsize_hyps (L := fun _ ↦ L) hsamp.pos (fun _ ↦ hL) hγ hη
  have ⟨_, hψMin_pos, _, hrate⟩ :=
    rcog_convergence_starMonotone hsamp hxStar hLip (fun _ ↦ hL) hMono
      (fun _ ↦ zero_lt_one) hγ_low hγ_lt hη_pos hη_high x₀
  refine ⟨hψ_eq, fun K ↦ ⟨rcogBlock_best_iterate_le_sqrt_avg hsamp x₀ K, ?_⟩⟩
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have havg :
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ ≤
        (4 * Real.sqrt 3 * n * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ)) ^ 2 := by
    have hK := (hrate K).1.trans (hrate K).2
    have hmul :
        rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) *
            ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) := by
      have hlhs :
          rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) *
              ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
                ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) =
            rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) / (K + 1 : ℝ) *
              ∑ k ∈ Finset.range (K + 1),
                ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ := by
        ring
      linarith
    have hdiv := (le_div_iff₀' hψMin_pos).mpr hmul
    have hrhs_eq :
        3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) / rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) =
          (4 * Real.sqrt 3 * n * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ)) ^ 2 := by
      rw [hψMin_eq, div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hK1.le]
      field_simp [hn_pos.ne', hL.ne', hK1.ne']
      ring
    linarith
  have hrhs_nonneg : 0 ≤ 4 * Real.sqrt 3 * n * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ) := by
    positivity
  calc Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
          ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ)
      ≤ Real.sqrt ((4 * Real.sqrt 3 * n * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ)) ^ 2) :=
        Real.sqrt_le_sqrt havg
    _ = 4 * Real.sqrt 3 * n * L * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ) :=
        Real.sqrt_sq hrhs_nonneg

/-- **Almost-sure residual summability and convergence of block-dependent RCOG**
(, line 702): applying the Robbins–Siegmund almost-supermartingale theorem
(`MeasureTheory.IsAlmostSupermartingale.ae_summable_and_exists_tendsto`) to the conditional
Lyapunov descent in `rcog_one_iter_descent` yields $\sum_{k=0}^\infty \|Gx^k\|^2 < \infty$ and
$\lim_{k \to \infty} \|Gx^k\| = 0$ almost surely. -/
theorem rcog_almost_sure
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ ρ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L) (hL : ∀ i, 0 < L i)
    (hWM : IsWeightedWeakMinty G xStar ρ)
    (hσ : ∀ i, 0 < σ i)
    (hγ_low : ∀ i, (1 + σ i) / (1 + σ i + p i) < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hη_pos : ∀ i, 0 < η i)
    (hη_low : ∀ i, ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i)
    (hη_high : ∀ i, η i ≤ Real.sqrt (σ i / (2 * (1 + σ i))) * Real.sqrt (p i) / (γ i * L i))
    (x₀ : PiLp 2 E) :
    ∀ᵐ ω' ∂μ,
      Summable (fun k ↦ ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2) ∧
        Filter.Tendsto (fun k ↦ ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖)
          Filter.atTop (nhds 0) := by
  have hγ_pos : ∀ i, 0 < γ i := fun i ↦
    lt_trans (div_pos (by linarith [hσ i]) (by linarith [hσ i, hsamp.pos i])) (hγ_low i)
  have hψ_pos : ∀ i, 0 < rcogBlockPsi p η γ ρ σ i := fun i ↦
    rcogBlockPsi_pos (hsamp.pos i) (hσ i) (hγ_low i) (hγ_lt i) (hη_pos i) (hη_low i)
  have hψMin_pos : 0 < rcogBlockPsiMin p η γ ρ σ := rcogBlockPsiMin_pos hψ_pos
  have hparam : ∀ i, L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) ≤ p i * σ i := by
    intro i
    have h2σ := rcogBlock_param_of_eta_high hsamp.pos hL hσ hγ_pos hη_pos hη_high i
    have hnonneg : 0 ≤ L i ^ 2 * γ i ^ 2 * η i ^ 2 := by positivity
    exact (mul_le_mul_of_nonneg_left (by linarith [hsamp.pos i]) hnonneg).trans h2σ
  let x : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') n
  let xP : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') n
  let V : ℕ → Ω → ℝ := fun n ω' ↦ rcogBlockPotential G η γ σ xStar (x n ω') (xP n ω')
  let ψMin : ℝ := rcogBlockPsiMin p η γ ρ σ
  let D : ℕ → Ω → ℝ := fun n ω' ↦ ψMin * ‖G (x n ω')‖ ^ 2
  have hV_adp : MeasureTheory.StronglyAdapted ℱ V := fun k ↦ by
    obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
    have hEq : V k = fun ω' ↦ rcogBlockPotential G η γ σ xStar (f (histMap iSeq k ω')).1
        (f (histMap iSeq k ω')).2 := by
      ext ω'
      simp only [V, x, xP, rcogBlockSeq_def, rcogBlockPrev_def, hf]
    rw [hEq]
    exact hsamp.stronglyMeasurable_of_hist k
      (fun v ↦ rcogBlockPotential G η γ σ xStar (f v).1 (f v).2)
  have hD_adp : MeasureTheory.StronglyAdapted ℱ D := fun k ↦ by
    obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
    have hEq : D k = fun ω' ↦ ψMin * ‖G (f (histMap iSeq k ω')).1‖ ^ 2 := by
      ext ω'
      simp only [D, x, rcogBlockSeq_def, hf]
    rw [hEq]
    exact hsamp.stronglyMeasurable_of_hist k (fun v ↦ ψMin * ‖G (f v).1‖ ^ 2)
  have hASM : MeasureTheory.IsAlmostSupermartingale V 0 D 0 ℱ μ := by
    rw [MeasureTheory.isAlmostSupermartingale_iff]
    refine ⟨hV_adp, fun _ ↦ MeasureTheory.stronglyMeasurable_const, hD_adp,
      fun _ ↦ MeasureTheory.stronglyMeasurable_const, ?_, ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, ?_⟩
    · intro k
      exact hsamp.integrable_of_rcogBlockPair G η γ x₀ k
        (fun st ↦ rcogBlockPotential G η γ σ xStar st.1 st.2)
    · intro k
      exact Filter.Eventually.of_forall fun ω' ↦
        rcogBlockPotential_nonneg (fun i ↦ (hσ i).le) _ _ _
    · intro k
      exact Filter.Eventually.of_forall fun ω' ↦ mul_nonneg hψMin_pos.le (sq_nonneg _)
    · intro k
      refine (rcog_one_iter_descent hsamp hxStar hLip hWM (fun i ↦ (hσ i).le) hη_pos
        hγ_pos hγ_lt hparam x₀ k).mono fun ω' hω' ↦ ?_
      have hlb : D k ω' ≤ ∑ i, rcogBlockPsi p η γ ρ σ i * ‖G (x k ω') i‖ ^ 2 := by
        dsimp only [D, ψMin]
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_right (rcogBlockPsiMin_le p η γ ρ σ i) (sq_nonneg _)
      have hrew : (1 + (0 : ℕ → Ω → ℝ) k ω') * V k ω' - D k ω' + (0 : ℕ → Ω → ℝ) k ω' =
          V k ω' - D k ω' := by
        simp only [Pi.zero_apply]
        ring
      dsimp only
      rw [hrew]
      exact hω'.trans (sub_le_sub_left hlb _)
  obtain ⟨hDSum, _⟩ := hASM.ae_summable_and_exists_tendsto
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)
  filter_upwards [hDSum] with ω' hω'
  have hsumG : Summable (fun k ↦ ‖G (x k ω')‖ ^ 2) := by
    have hmul := hω'.mul_left ψMin⁻¹
    refine hmul.congr fun k ↦ ?_
    dsimp only [D]
    exact inv_mul_cancel_left₀ hψMin_pos.ne' _
  have htendSq : Filter.Tendsto (fun k ↦ ‖G (x k ω')‖ ^ 2) Filter.atTop (nhds 0) :=
    hsumG.tendsto_atTop_zero
  have htend : Filter.Tendsto (fun k ↦ ‖G (x k ω')‖) Filter.atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htendSq
    rw [Real.sqrt_zero] at hcomp
    exact hcomp.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  exact ⟨hsumG, htend⟩

/-- **Almost-sure residual convergence under the simple Remark 1 stepsizes**
(, line 702): under star-monotonicity with $\sigma_i = 1$,
$\gamma_i = \frac{4}{4 + p_i}$, and $\eta_i = \frac{(4 + p_i)\sqrt{p_i}}{8 L_i}$,
$\sum_{k=0}^\infty \|Gx^k\|^2 < \infty$ and $\lim_{k \to \infty} \|Gx^k\| = 0$ almost surely. -/
theorem rcog_simple_almost_sure
    {G : PiLp 2 E → PiLp 2 E} {p L η γ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L) (hL : ∀ i, 0 < L i)
    (hMono : ∀ x, 0 ≤ ⟪G x, x - xStar⟫_ℝ)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L i))
    (x₀ : PiLp 2 E) :
    ∀ᵐ ω' ∂μ,
      Summable (fun k ↦ ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2) ∧
        Filter.Tendsto (fun k ↦ ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖)
          Filter.atTop (nhds 0) := by
  have hWM : IsWeightedWeakMinty G xStar 0 := by
    rw [isWeightedWeakMinty_iff]
    intro x
    simpa only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, neg_zero] using hMono x
  have ⟨hγ_low, hγ_lt, hη_pos, hη_high⟩ :=
    rcogBlock_sigma_one_stepsize_hyps hsamp.pos hL hγ hη
  have hη_low : ∀ i, (0 : ι → ℝ) i * p i / (γ i * p i - (1 + (1 : ℝ)) * (1 - γ i)) < η i :=
    fun i ↦ by simpa only [Pi.zero_apply, zero_mul, zero_div] using hη_pos i
  exact rcog_almost_sure hsamp hxStar hLip hL hWM (fun _ ↦ zero_lt_one) hγ_low hγ_lt
    hη_pos hη_low hη_high x₀

/-- **Explicit non-uniform stepsize rate under star-monotonicity** (,
lines 706–711): for any $\nu > 0$ with $S_\nu = \sum_j L_j^\nu$, $p_i = L_i^\nu / S_\nu$,
$\sigma_i = 1$, $\gamma_i = \frac{4}{4 + p_i}$, and $\eta_i = \frac{(4 + p_i)\sqrt{p_i}}{8 L_i}$,
every block descent weight equals $\psi_i = \frac{L_i^{2\nu - 2}}{16 S_\nu^2}$, and the
best-iterate and RMS expected residuals satisfy:
- for $\nu = 1$: $\le \frac{4\sqrt{3}\, S_1 \|x^0 - x^\star\|}{\sqrt{K+1}}$;
- for $\nu \ge 1$: $\le \frac{4\sqrt{3}\, S_\nu \|x^0 - x^\star\|}{L_{\min}^{\nu - 1} \sqrt{K+1}}$;
- for $0 < \nu < 1$: $\le \frac{4\sqrt{3}\, S_\nu \|x^0 - x^\star\|}{L_{\max}^{\nu -
  1} \sqrt{K+1}}$. -/
theorem rcog_nonuniform_stepsize_rate
    {G : PiLp 2 E → PiLp 2 E} {p L η γ : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {ν : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i = L i ^ ν / ∑ j : ι, L j ^ ν)
    (hxStar : G xStar = 0)
    (hLip : IsBlockLipschitz G L)
    (hMono : ∀ x, 0 ≤ ⟪G x, x - xStar⟫_ℝ)
    (hγ : ∀ i, γ i = 4 / (4 + p i))
    (hη : ∀ i, η i = (4 + p i) * Real.sqrt (p i) / (8 * L i))
    (x₀ : PiLp 2 E) :
    let Sν : ℝ := ∑ j : ι, L j ^ ν
    let LMin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
    let LMax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
    (∀ i, rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = L i ^ (2 * ν - 2) / (16 * Sν ^ 2)) ∧
      (ν = 1 → ∀ K : ℕ,
        Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
            (fun k ↦ ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ∂μ) ≤
          Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
        Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / Real.sqrt (K + 1 : ℝ)) ∧
      (1 ≤ ν → ∀ K : ℕ,
        Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
            (fun k ↦ ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ∂μ) ≤
          Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
        Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (LMin ^ (ν - 1) * Real.sqrt (K + 1 : ℝ))) ∧
      (ν < 1 → ∀ K : ℕ,
        Finset.inf' (Finset.range (K + 1)) ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ K)⟩
            (fun k ↦ ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ∂μ) ≤
          Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ∧
        Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (LMax ^ (ν - 1) * Real.sqrt (K + 1 : ℝ))) := by
  let Sν : ℝ := ∑ j : ι, L j ^ ν
  let LMin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  let LMax : ℝ := Finset.univ.sup' Finset.univ_nonempty L
  have hSν_pos : 0 < Sν := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (Real.rpow_pos_of_pos (hL i₀) ν)
      (Finset.single_le_sum (fun j _ ↦ (Real.rpow_pos_of_pos (hL j) ν).le) (Finset.mem_univ i₀))
  have hLMin_pos : 0 < LMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hL i
  have hLMax_pos : 0 < LMax := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact (hL i₀).trans_le (Finset.le_sup' L (Finset.mem_univ i₀))
  have hψ_eq : ∀ i, rcogBlockPsi p η γ 0 (fun _ ↦ 1) i = L i ^ (2 * ν - 2) / (16 * Sν ^ 2) := by
    intro i
    rw [rcogBlockPsi_sigma_one_zero hsamp.pos hL hγ hη i, hp i, div_pow]
    have hpow2 : (L i ^ ν) ^ 2 = L i ^ (2 * ν) := by
      rw [← Real.rpow_natCast (L i ^ ν) 2, ← Real.rpow_mul (hL i).le, Nat.cast_ofNat, mul_comm]
    have hdivL : L i ^ (2 * ν) / L i ^ 2 = L i ^ (2 * ν - 2) := by
      rw [← Real.rpow_natCast (L i) 2, ← Real.rpow_sub (hL i), Nat.cast_ofNat]
    calc (L i ^ ν) ^ 2 / Sν ^ 2 / (16 * L i ^ 2)
        = (L i ^ (2 * ν) / L i ^ 2) / (16 * Sν ^ 2) := by
          rw [hpow2]
          field_simp [hSν_pos.ne', (hL i).ne']
      _ = L i ^ (2 * ν - 2) / (16 * Sν ^ 2) := by rw [hdivL]
  have ⟨hγ_low, hγ_lt, hη_pos, hη_high⟩ :=
    rcogBlock_sigma_one_stepsize_hyps hsamp.pos hL hγ hη
  have ⟨_, hψMin_pos, _, hrate⟩ :=
    rcog_convergence_starMonotone hsamp hxStar hLip hL hMono
      (fun _ ↦ zero_lt_one) hγ_low hγ_lt hη_pos hη_high x₀
  have hrate_from_lb : ∀ (B : ℝ), 0 < B →
      B ^ (2 * ν - 2) / (16 * Sν ^ 2) ≤ rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) →
      ∀ K : ℕ,
        Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (B ^ (ν - 1) * Real.sqrt (K + 1 : ℝ)) := by
    intro B hB_pos hψMin_lb K
    have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
    have hBpow_pos : 0 < B ^ (ν - 1) := Real.rpow_pos_of_pos hB_pos (ν - 1)
    have hB2_pos : 0 < B ^ (2 * ν - 2) / (16 * Sν ^ 2) :=
      div_pos (Real.rpow_pos_of_pos hB_pos _) (by positivity)
    have hK := (hrate K).1.trans (hrate K).2
    have hmul :
        rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) *
            ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
              ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) ≤
          3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) := by
      have hlhs :
          rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) *
              ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
                ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ) =
            rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) / (K + 1 : ℝ) *
              ∑ k ∈ Finset.range (K + 1),
                ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ := by
        ring
      linarith
    have havg1 := (le_div_iff₀' hψMin_pos).mpr hmul
    have havg2 :
        3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) / rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) ≤
          3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) / (B ^ (2 * ν - 2) / (16 * Sν ^ 2)) :=
      div_le_div_of_nonneg_left (by positivity) hB2_pos hψMin_lb
    have hBsq : (B ^ (ν - 1)) ^ 2 = B ^ (2 * ν - 2) := by
      rw [← Real.rpow_natCast (B ^ (ν - 1)) 2, ← Real.rpow_mul hB_pos.le, Nat.cast_ofNat]
      congr 1
      ring
    have hrhs_eq :
        3 * ‖x₀ - xStar‖ ^ 2 / (K + 1 : ℝ) / (B ^ (2 * ν - 2) / (16 * Sν ^ 2)) =
          (4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (B ^ (ν - 1) * Real.sqrt (K + 1 : ℝ))) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt hK1.le, hBsq]
      field_simp [hSν_pos.ne', hK1.ne', (Real.rpow_pos_of_pos hB_pos (2 * ν - 2)).ne']
      ring
    have hrhs_nonneg :
        0 ≤ 4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (B ^ (ν - 1) * Real.sqrt (K + 1 : ℝ)) := by
      positivity
    calc Real.sqrt ((K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1),
            ∫ ω', ‖G (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)‖ ^ 2 ∂μ)
        ≤ Real.sqrt ((4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ /
            (B ^ (ν - 1) * Real.sqrt (K + 1 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (havg1.trans (by linarith))
      _ = 4 * Real.sqrt 3 * Sν * ‖x₀ - xStar‖ / (B ^ (ν - 1) * Real.sqrt (K + 1 : ℝ)) :=
          Real.sqrt_sq hrhs_nonneg
  have hge1 : 1 ≤ ν →
      LMin ^ (2 * ν - 2) / (16 * Sν ^ 2) ≤ rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) := fun h1 ↦ by
    rw [rcogBlockPsiMin_def, Finset.le_inf'_iff]
    intro i _
    rw [hψ_eq i]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow hLMin_pos.le (Finset.inf'_le L (Finset.mem_univ i)) (by linarith))
      (by positivity)
  have hlt1 : ν < 1 →
      LMax ^ (2 * ν - 2) / (16 * Sν ^ 2) ≤ rcogBlockPsiMin p η γ 0 (fun _ ↦ 1) := fun h1 ↦ by
    rw [rcogBlockPsiMin_def, Finset.le_inf'_iff]
    intro i _
    rw [hψ_eq i]
    exact div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_nonpos (hL i) (Finset.le_sup' L (Finset.mem_univ i)) (by linarith))
      (by positivity)
  refine ⟨hψ_eq, ?_, ?_, ?_⟩
  · intro h1 K
    refine ⟨rcogBlock_best_iterate_le_sqrt_avg hsamp x₀ K, ?_⟩
    have h := hrate_from_lb LMin hLMin_pos (hge1 (le_of_eq h1.symm)) K
    dsimp only [Sν] at h
    simpa only [h1, sub_self, Real.rpow_zero, one_mul] using h
  · intro h1 K
    exact ⟨rcogBlock_best_iterate_le_sqrt_avg hsamp x₀ K,
      hrate_from_lb LMin hLMin_pos (hge1 h1) K⟩
  · intro h1 K
    exact ⟨rcogBlock_best_iterate_le_sqrt_avg hsamp x₀ K,
      hrate_from_lb LMax hLMax_pos (hlt1 h1) K⟩

end Remarks

end Papers.arxiv_2301_03113

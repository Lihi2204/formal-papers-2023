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

/-!
# Foundations for Non-Accelerated RCOG Convergence Analysis

This module provides the deterministic algebra, Lyapunov potentials, block-coordinate scaling
operators, scalar and block-dependent non-accelerated Randomized Block-Coordinate Optimistic
Gradient (RCOG) recurrences, and conditional-expectation lifting helpers used in the convergence
analysis of Quoc Tran-Dinh and Yang Luo, *Randomized Block-Coordinate Optimistic Gradient
Algorithms for Root-Finding Problems* (`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):

- **Scalar RCOG infrastructure** (used by global-Lipschitz RCOG and `FedOG`): `rcogPotential`,
  `rcogStep`, `rcogRhoBar`, `rcogPMin`, `rcogPsi`, deterministic one-step descent
  (`rcog_one_step_sum_le_preLipschitz`, `rcog_one_step_sum_descent_globalLipschitz`), conditional
  and full-expectation descent helpers (`rcog_condExp_potential_eq_sum`,
  `rcog_one_iter_descent_globalLipschitz`, `rcog_integral_descent_and_rate`), midpoint feasibility
  (`rcog_midpoint_stepsize_valid`), non-uniform sampling comparisons, and Jensen's inequality
  (`sq_integral_le_integral_sq`).
- **Block-dependent RCOG infrastructure**: blockwise scaling (`blockScale`),
  the block-dependent recurrence (`rcogBlockPair`, `rcogBlockSeq`, `rcogBlockPrev`,
  `rcogBlockStep`), finite-history factorization and integrability (`rcogBlockPair_eq_of_eq_lt`,
  `exists_hist_rcogBlockPair`, `IsBlockSampling.integrable_of_rcogBlockPair`), Lyapunov potential
  and descent weights (`rcogBlockPotential`, `rcogBlockPsi`, `rcogBlockPsiMin`), deterministic
  one-step block descent (`rcogBlock_one_step_sum_le_preLipschitz`,
  `rcogBlock_one_step_sum_descent`), and conditional expectation lifting
  (`rcogBlock_condExp_potential_eq_sum`).

## Main declarations

- Scalar RCOG: `rcogPotential`, `rcogPotential_self_le_of_zero`, `rcogStep`, `rcogRhoBar`,
  `rcogPMin`, `rcogPsi`, `rcog_midpoint_stepsize_valid`, `rcogRhoBar_nonuniform_eq`,
  `rcogRhoBar_unif_le_nonuniform`, `rcogRhoBar_unif_lt_nonuniform`, `rcogPMin_nonuniform`,
  `rcog_one_step_sum_le_preLipschitz`, `rcog_one_step_sum_descent_globalLipschitz`,
  `rcog_condExp_potential_eq_sum`, `rcog_one_iter_descent_globalLipschitz`,
  `rcog_integral_descent_and_rate`, `sq_integral_le_integral_sq`.
- Block-dependent RCOG: `blockScale`, `rcogBlockPair`, `rcogBlockSeq`, `rcogBlockPrev`,
  `rcogBlockStep`, `rcogBlockPair_eq_of_eq_lt`, `exists_hist_rcogBlockPair`,
  `IsBlockSampling.integrable_of_rcogBlockPair`, `rcogBlockPotential`, `rcogBlockPsi`,
  `rcogBlockPsiMin`, `rcogBlock_one_step_sum_le_preLipschitz`,
  `rcogBlock_one_step_sum_descent`, `rcogBlock_condExp_potential_eq_sum`.

## Source correspondence

Anchored to `ARBC_Method_AcceptedVersion.tex`
(`arXiv:2301.03113v5`, DOI `10.1287/moor.2024.0414`):
- Section 3.2: `rcogBlockPair`, `rcogBlockSeq`, `rcogBlockPrev`,
  `rcogBlockStep`.
- Section 3.3: `blockScale`, `rcogBlockPotential`, `rcogBlockPsi`,
  `rcogBlockPsiMin`, `rcogBlock_one_step_sum_le_preLipschitz`, `rcogBlock_one_step_sum_descent`,
  `rcogBlock_condExp_potential_eq_sum`.
-/

public section

namespace Papers.arxiv_2301_03113

open scoped InnerProductSpace MeasureTheory

/-! ### Scalar RCOG Potential, Step Map, and Constants -/

section ScalarPotential

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Lyapunov potential $\mathcal{P}(x, x^-) = \|x + \omega\gamma G(x^-) - x^\star\|^2 +
\|x - x^-\|_\sigma^2$ for the scalar-stepsize non-accelerated RCOG method. -/
@[expose] noncomputable def rcogPotential (G : PiLp 2 E → PiLp 2 E) (ω γ : ℝ) (σ : ι → ℝ)
    (xStar x xPrev : PiLp 2 E) : ℝ :=
  ‖x + (ω * γ) • G xPrev - xStar‖ ^ 2 + weightedNormSq σ (x - xPrev)

/-- Definitional equality for `rcogPotential`. -/
theorem rcogPotential_def (G : PiLp 2 E → PiLp 2 E) (ω γ : ℝ) (σ : ι → ℝ)
    (xStar x xPrev : PiLp 2 E) :
    rcogPotential G ω γ σ xStar x xPrev =
      ‖x + (ω * γ) • G xPrev - xStar‖ ^ 2 + weightedNormSq σ (x - xPrev) := rfl

/-- Evaluating `rcogPotential` at equal iterates $x^- = x$ drops the difference penalty term. -/
@[simp, grind =]
theorem rcogPotential_self (G : PiLp 2 E → PiLp 2 E) (ω γ : ℝ) (σ : ι → ℝ)
    (xStar x : PiLp 2 E) :
    rcogPotential G ω γ σ xStar x x = ‖x + (ω * γ) • G x - xStar‖ ^ 2 := by
  rw [rcogPotential_def, sub_self, weightedNormSq_zero, add_zero]

/-- The scalar RCOG Lyapunov potential is nonnegative whenever all block weights
$\sigma_i \ge 0$. -/
theorem rcogPotential_nonneg {G : PiLp 2 E → PiLp 2 E} {ω γ : ℝ} {σ : ι → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (xStar x xPrev : PiLp 2 E) :
    0 ≤ rcogPotential G ω γ σ xStar x xPrev :=
  add_nonneg (sq_nonneg _) (weightedNormSq_nonneg hσ _)

end ScalarPotential

section ScalarStepMap

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- One-step deterministic block update $x - \frac{\omega}{p_i}(\eta G_{[i]} x -
\gamma G_{[i]} x^-)$ of the scalar-stepsize RCOG method when block `i` is selected. -/
@[expose] noncomputable def rcogStep (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω η γ : ℝ)
    (x xPrev : PiLp 2 E) (i : ι) : PiLp 2 E :=
  x - (ω / p i) • (η • blockProj i (G x) - γ • blockProj i (G xPrev))

/-- Definitional equality for `rcogStep`. -/
theorem rcogStep_def (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω η γ : ℝ)
    (x xPrev : PiLp 2 E) (i : ι) :
    rcogStep G p ω η γ x xPrev i =
      x - (ω / p i) • (η • blockProj i (G x) - γ • blockProj i (G xPrev)) := rfl

/-- Displacement `rcogStep G p ω η γ x xPrev i - x` produced by a single RCOG block update. -/
@[simp, grind =]
theorem rcogStep_sub_self (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω η γ : ℝ)
    (x xPrev : PiLp 2 E) (i : ι) :
    rcogStep G p ω η γ x xPrev i - x =
      -((ω / p i) • (η • blockProj i (G x) - γ • blockProj i (G xPrev))) := by
  rw [rcogStep_def, sub_sub_cancel_left]

/-- The `(k + 1)`-th iterate of `rcogSeq` applies `rcogStep` to the `k`-th iterate pair using
block index `iSeq k`. -/
theorem rcogSeq_succ_eq_rcogStep (G : PiLp 2 E → PiLp 2 E) (p : ι → ℝ) (ω η γ : ℝ)
    (x₀ : PiLp 2 E) (iSeq : ℕ → ι) (k : ℕ) :
    rcogSeq G p ω η γ x₀ iSeq (k + 1) =
      rcogStep G p ω η γ (rcogSeq G p ω η γ x₀ iSeq k)
        (rcogPrev G p ω η γ x₀ iSeq k) (iSeq k) := by
  rw [rcogSeq_succ, rcogStep_def]

end ScalarStepMap

section ScalarConstants

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Weak Minty stepsize threshold $\bar{\rho} = \min_i \frac{\sqrt{p_i}}{2 L_i}$. -/
@[expose] noncomputable def rcogRhoBar (p L : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.sqrt (p i) / (2 * L i))

/-- Definitional equality for `rcogRhoBar`. -/
theorem rcogRhoBar_def (p L : ι → ℝ) :
    rcogRhoBar p L =
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ Real.sqrt (p i) / (2 * L i)) := rfl

/-- For constant probabilities and Lipschitz constants, `rcogRhoBar` evaluates to
$\frac{\sqrt{p_0}}{2 L_0}$. -/
@[simp]
theorem rcogRhoBar_const (p₀ L₀ : ℝ) :
    rcogRhoBar (fun _ : ι ↦ p₀) (fun _ ↦ L₀) = Real.sqrt p₀ / (2 * L₀) := by
  rw [rcogRhoBar_def, Finset.inf'_const]

/-- `rcogRhoBar p L` is bounded above by $\frac{\sqrt{p_i}}{2 L_i}$ for every block `i`. -/
theorem rcogRhoBar_le (p L : ι → ℝ) (i : ι) :
    rcogRhoBar p L ≤ Real.sqrt (p i) / (2 * L i) :=
  Finset.inf'_le (fun j ↦ Real.sqrt (p j) / (2 * L j)) (Finset.mem_univ i)

/-- `rcogRhoBar p L` is strictly positive when all $p_i > 0$ and $L_i > 0$. -/
theorem rcogRhoBar_pos {p L : ι → ℝ} (hp : ∀ i, 0 < p i) (hL : ∀ i, 0 < L i) :
    0 < rcogRhoBar p L := by
  rw [rcogRhoBar_def, Finset.lt_inf'_iff]
  exact fun i _ ↦ div_pos (Real.sqrt_pos.mpr (hp i)) (mul_pos two_pos (hL i))

/-- Minimum block sampling probability $p_{\min} = \min_i p_i$. -/
@[expose] noncomputable def rcogPMin (p : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty p

/-- Definitional equality for `rcogPMin`. -/
theorem rcogPMin_def (p : ι → ℝ) : rcogPMin p = Finset.univ.inf' Finset.univ_nonempty p := rfl

/-- For a constant probability vector, `rcogPMin` equals that constant. -/
@[simp]
theorem rcogPMin_const (c : ℝ) : rcogPMin (fun _ : ι ↦ c) = c := by
  rw [rcogPMin_def, Finset.inf'_const]

/-- `rcogPMin p` is bounded above by `p i` for every block `i`. -/
theorem rcogPMin_le (p : ι → ℝ) (i : ι) : rcogPMin p ≤ p i :=
  Finset.inf'_le p (Finset.mem_univ i)

/-- `rcogPMin p` is strictly positive whenever all block probabilities are positive. -/
theorem rcogPMin_pos {p : ι → ℝ} (hp : ∀ i, 0 < p i) : 0 < rcogPMin p := by
  rw [rcogPMin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hp i

/-- Any probability distribution on a nonempty finite index set has `rcogPMin p ≤ 1`. -/
theorem rcogPMin_le_one {p : ι → ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i = 1) :
    rcogPMin p ≤ 1 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact (rcogPMin_le p i₀).trans
    ((Finset.single_le_sum (fun i _ ↦ hp0 i) (Finset.mem_univ i₀)).trans_eq hp1)

/-- Descent rate constant $\psi = 2\omega(\eta - \gamma)\big(\omega\gamma - \rho -
\frac{2\omega(\eta - \gamma)}{p_{\min}}\big)$ for scalar-stepsize non-accelerated RCOG. -/
@[expose] noncomputable def rcogPsi (ω η γ ρ pMin : ℝ) : ℝ :=
  2 * ω * (η - γ) * (ω * γ - ρ - 2 * ω * (η - γ) / pMin)

/-- Definitional equality for `rcogPsi`. -/
theorem rcogPsi_def (ω η γ ρ pMin : ℝ) :
    rcogPsi ω η γ ρ pMin = 2 * ω * (η - γ) * (ω * γ - ρ - 2 * ω * (η - γ) / pMin) := rfl

/-- When $\eta = \gamma$, `rcogPsi` vanishes. -/
@[simp, grind =]
theorem rcogPsi_self (ω γ ρ pMin : ℝ) : rcogPsi ω γ γ ρ pMin = 0 := by rw [rcogPsi_def]; ring

/-- Positivity of `rcogPsi` when $\omega > 0$, $p_{\min} > 0$, and
$\gamma < \eta < \gamma + \frac{(\omega\gamma - \rho) p_{\min}}{2\omega}$. -/
theorem rcogPsi_pos {ω η γ ρ pMin : ℝ} (hω : 0 < ω) (hpMin : 0 < pMin)
    (hη_low : γ < η) (hη_high : η < γ + (ω * γ - ρ) * pMin / (2 * ω)) :
    0 < rcogPsi ω η γ ρ pMin := by
  rw [rcogPsi_def]
  have hdiff : 0 < η - γ := sub_pos.mpr hη_low
  have h1 : 0 < 2 * ω * (η - γ) := by positivity
  have h2 : 2 * ω * (η - γ) / pMin < ω * γ - ρ := by
    have hlt : η - γ < (ω * γ - ρ) * pMin / (2 * ω) := by linarith
    have hmul : 2 * ω * (η - γ) < (ω * γ - ρ) * pMin := by
      have h2ω : 0 < 2 * ω := by positivity
      calc 2 * ω * (η - γ) < 2 * ω * ((ω * γ - ρ) * pMin / (2 * ω)) :=
            mul_lt_mul_of_pos_left hlt h2ω
        _ = (ω * γ - ρ) * pMin := mul_div_cancel₀ _ h2ω.ne'
    exact (div_lt_iff₀ hpMin).mpr hmul
  exact mul_pos h1 (sub_pos.mpr h2)

/-- **Midpoint stepsize feasibility**: whenever $\omega > 0$, $p_{\min} > 0$, $\bar{\rho} > 0$,
and $\rho < \bar{\rho}$, the midpoint stepsizes $\gamma = \frac{\max(0, \rho) +
\bar{\rho}}{2\omega}$
and $\eta = \gamma + \frac{(\omega\gamma - \rho) p_{\min}}{4\omega}$ satisfy the scalar RCOG
stepsize inequalities. -/
theorem rcog_midpoint_stepsize_valid {ω ρ ρBar pMin : ℝ}
    (hω : 0 < ω) (hpMin : 0 < pMin) (hρBar : 0 < ρBar) (hρ : ρ < ρBar) :
    let γ : ℝ := (max 0 ρ + ρBar) / (2 * ω)
    let η : ℝ := γ + (ω * γ - ρ) * pMin / (4 * ω)
    max 0 ρ / ω < γ ∧ γ ≤ ρBar / ω ∧ γ < η ∧
      η < γ + (ω * γ - ρ) * pMin / (2 * ω) := by
  have hmax : max 0 ρ < ρBar := max_lt hρBar hρ
  have h2ω : 0 < 2 * ω := by positivity
  have h4ω : 0 < 4 * ω := by positivity
  have hγ_low : max 0 ρ / ω < (max 0 ρ + ρBar) / (2 * ω) := by
    rw [div_lt_div_iff₀ hω h2ω]
    nlinarith
  have hγ_high : (max 0 ρ + ρBar) / (2 * ω) ≤ ρBar / ω := by
    rw [div_le_div_iff₀ h2ω hω]
    nlinarith
  have hωγ_gt : ρ < ω * ((max 0 ρ + ρBar) / (2 * ω)) := by
    have h1 : max 0 ρ < ω * ((max 0 ρ + ρBar) / (2 * ω)) := (div_lt_iff₀' hω).mp hγ_low
    exact lt_of_le_of_lt (le_max_right 0 ρ) h1
  have hdiff_pos : 0 < ω * ((max 0 ρ + ρBar) / (2 * ω)) - ρ := sub_pos.mpr hωγ_gt
  have hstep_pos : 0 < (ω * ((max 0 ρ + ρBar) / (2 * ω)) - ρ) * pMin / (4 * ω) := by positivity
  refine ⟨hγ_low, hγ_high, by linarith, ?_⟩
  have hhalf :
      (ω * ((max 0 ρ + ρBar) / (2 * ω)) - ρ) * pMin / (2 * ω) =
        2 * ((ω * ((max 0 ρ + ρBar) / (2 * ω)) - ρ) * pMin / (4 * ω)) := by
    field_simp [hω.ne']
    ring
  linarith

/-- For the non-uniform distribution $p_i = L_i^2 / \sum_j L_j^2$ with $L_i > 0$, the RCOG
threshold equals $\bar{\rho} = \bigl(2 \sqrt{\sum_j L_j^2}\bigr)^{-1}$. -/
theorem rcogRhoBar_nonuniform_eq {p L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i = L i ^ 2 / ∑ j : ι, L j ^ 2) :
    rcogRhoBar p L = (2 * Real.sqrt (∑ j : ι, L j ^ 2))⁻¹ := by
  have hS_pos : 0 < ∑ j : ι, L j ^ 2 := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (sq_pos_of_pos (hL i₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ i₀))
  have hterm : ∀ i : ι,
      Real.sqrt (p i) / (2 * L i) = (2 * Real.sqrt (∑ j : ι, L j ^ 2))⁻¹ := by
    intro i
    rw [hp i, Real.sqrt_div (sq_nonneg (L i)), Real.sqrt_sq (hL i).le]
    have hsqrt_pos : 0 < Real.sqrt (∑ j : ι, L j ^ 2) := Real.sqrt_pos.mpr hS_pos
    field_simp [(hL i).ne', hsqrt_pos.ne']
  have hfun : (fun i : ι ↦ Real.sqrt (p i) / (2 * L i)) =
      fun _ : ι ↦ (2 * Real.sqrt (∑ j : ι, L j ^ 2))⁻¹ := funext hterm
  rw [rcogRhoBar_def, hfun, Finset.inf'_const]

private lemma rcogRhoBar_unif_term_eq {L : ι → ℝ} (hL : ∀ i, 0 < L i) (i : ι) :
    Real.sqrt (Fintype.card ι : ℝ)⁻¹ / (2 * L i) =
      (2 * (Real.sqrt (Fintype.card ι : ℝ) * L i))⁻¹ := by
  rw [Real.sqrt_inv]
  have hsn : 0 < Real.sqrt (Fintype.card ι : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  field_simp [hsn.ne', (hL i).ne']

/-- The non-uniform threshold $\bar{\rho}$ for $p_i = L_i^2 / \sum_j L_j^2$ is at least as large
as the uniform-sampling threshold $\min_i \frac{1}{2\sqrt{|\iota|} L_i}$. -/
theorem rcogRhoBar_unif_le_nonuniform {p L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i = L i ^ 2 / ∑ j : ι, L j ^ 2) :
    rcogRhoBar (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) L ≤ rcogRhoBar p L := by
  rw [rcogRhoBar_nonuniform_eq hL hp]
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : 0 < ∑ j : ι, L j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hL iMax))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ iMax))
  have hS_le : ∑ j : ι, L j ^ 2 ≤ n * L iMax ^ 2 := by
    calc ∑ j : ι, L j ^ 2
        ≤ ∑ _j : ι, L iMax ^ 2 := Finset.sum_le_sum fun j _ ↦
          pow_le_pow_left₀ (hL j).le (hiMax ▸ Finset.le_sup' L (Finset.mem_univ j)) 2
      _ = n * L iMax ^ 2 := by simp [n]
  have hsqrt_le : Real.sqrt (∑ j : ι, L j ^ 2) ≤ Real.sqrt n * L iMax := by
    calc Real.sqrt (∑ j : ι, L j ^ 2) ≤ Real.sqrt (n * L iMax ^ 2) := Real.sqrt_le_sqrt hS_le
      _ = Real.sqrt n * L iMax := by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (hL iMax).le]
  calc rcogRhoBar (fun _ : ι ↦ n⁻¹) L ≤ Real.sqrt n⁻¹ / (2 * L iMax) := rcogRhoBar_le _ L iMax
    _ = (2 * (Real.sqrt n * L iMax))⁻¹ := rcogRhoBar_unif_term_eq hL iMax
    _ ≤ (2 * Real.sqrt (∑ j : ι, L j ^ 2))⁻¹ :=
        inv_anti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hS_pos)) (by linarith)

/-- When the block Lipschitz constants are not all equal, the non-uniform threshold $\bar{\rho}$
for $p_i = L_i^2 / \sum_j L_j^2$ is strictly larger than the uniform-sampling threshold. -/
theorem rcogRhoBar_unif_lt_nonuniform {p L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i = L i ^ 2 / ∑ j : ι, L j ^ 2) (hne : ∃ i j : ι, L i ≠ L j) :
    rcogRhoBar (fun _ : ι ↦ (Fintype.card ι : ℝ)⁻¹) L < rcogRhoBar p L := by
  rw [rcogRhoBar_nonuniform_eq hL hp]
  obtain ⟨iMax, _, hiMax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty L
  obtain ⟨a, b, hab⟩ := hne
  have hlt_ex : ∃ j : ι, L j < L iMax := by
    by_contra hall; push Not at hall
    exact hab ((le_antisymm (hiMax ▸ Finset.le_sup' L (Finset.mem_univ a)) (hall a)).trans
      (le_antisymm (hiMax ▸ Finset.le_sup' L (Finset.mem_univ b)) (hall b)).symm)
  obtain ⟨j₀, hj₀⟩ := hlt_ex
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hS_pos : 0 < ∑ j : ι, L j ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_pos (hL iMax))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ iMax))
  have hS_lt : ∑ j : ι, L j ^ 2 < n * L iMax ^ 2 := by
    calc ∑ j : ι, L j ^ 2
        < ∑ _j : ι, L iMax ^ 2 := Finset.sum_lt_sum
          (fun j _ ↦ pow_le_pow_left₀ (hL j).le (hiMax ▸ Finset.le_sup' L (Finset.mem_univ j)) 2)
          ⟨j₀, Finset.mem_univ j₀, pow_lt_pow_left₀ hj₀ (hL j₀).le two_ne_zero⟩
      _ = n * L iMax ^ 2 := by simp [n]
  have hsqrt_lt : Real.sqrt (∑ j : ι, L j ^ 2) < Real.sqrt n * L iMax := by
    calc Real.sqrt (∑ j : ι, L j ^ 2) < Real.sqrt (n * L iMax ^ 2) :=
          Real.sqrt_lt_sqrt hS_pos.le hS_lt
      _ = Real.sqrt n * L iMax := by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq (hL iMax).le]
  calc rcogRhoBar (fun _ : ι ↦ n⁻¹) L ≤ Real.sqrt n⁻¹ / (2 * L iMax) := rcogRhoBar_le _ L iMax
    _ = (2 * (Real.sqrt n * L iMax))⁻¹ := rcogRhoBar_unif_term_eq hL iMax
    _ < (2 * Real.sqrt (∑ j : ι, L j ^ 2))⁻¹ :=
        inv_strictAnti₀ (mul_pos two_pos (Real.sqrt_pos.mpr hS_pos)) (by linarith)

/-- Minimum sampling probability for the non-uniform distribution $p_i = L_i^2 / \sum_j L_j^2$:
$p_{\min} = \frac{(\min_i L_i)^2}{\sum_j L_j^2}$. -/
theorem rcogPMin_nonuniform {p L : ι → ℝ} (hL : ∀ i, 0 < L i)
    (hp : ∀ i, p i = L i ^ 2 / ∑ j : ι, L j ^ 2) :
    rcogPMin p = (Finset.univ.inf' Finset.univ_nonempty L) ^ 2 / ∑ j : ι, L j ^ 2 := by
  let LMin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  let S : ℝ := ∑ j : ι, L j ^ 2
  have hS_pos : 0 < S := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact lt_of_lt_of_le (sq_pos_of_pos (hL i₀))
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (L j)) (Finset.mem_univ i₀))
  obtain ⟨iMin, _, hiMin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty L
  apply le_antisymm
  · calc rcogPMin p ≤ p iMin := rcogPMin_le p iMin
      _ = LMin ^ 2 / S := by dsimp only [LMin, S]; rw [hp iMin, hiMin]
  · rw [rcogPMin_def, Finset.le_inf'_iff]
    intro i _
    rw [hp i]
    have hLMin_nonneg : 0 ≤ LMin := by
      dsimp only [LMin]; rw [hiMin]; exact (hL iMin).le
    have hLe : LMin ≤ L i := Finset.inf'_le L (Finset.mem_univ i)
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hLMin_nonneg hLe 2) hS_pos.le

end ScalarConstants

/-! ### Scalar Deterministic and Probabilistic Descent Helpers -/

section ScalarDescent

private lemma norm_add_sq_le_two_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (a b : V) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have hsub : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real, norm_sub_sq_real] at *
  linarith

private lemma rcog_first_term_identity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (ω η γ : ℝ) (xStar x gx gxPrev : V) :
    ‖x + (ω * γ) • gx - xStar‖ ^ 2 -
        2 * ω * ⟪x + (ω * γ) • gx - xStar, η • gx - γ • gxPrev⟫_ℝ =
      ‖x + (ω * γ) • gxPrev - xStar‖ ^ 2 -
        2 * ω * (η - γ) * ⟪gx, x - xStar⟫_ℝ -
        2 * ω ^ 2 * γ * (η - γ) * ‖gx‖ ^ 2 -
        ω ^ 2 * γ ^ 2 * ‖gx - gxPrev‖ ^ 2 := by
  have hrew1 : x + (ω * γ) • gx - xStar = (x - xStar) + (ω * γ) • gx := by abel
  have hrew2 : x + (ω * γ) • gxPrev - xStar = (x - xStar) + (ω * γ) • gxPrev := by abel
  rw [hrew1, hrew2, norm_add_sq_real (x - xStar) ((ω * γ) • gx),
    norm_add_sq_real (x - xStar) ((ω * γ) • gxPrev), norm_sub_sq_real gx gxPrev,
    norm_smul, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs,
    inner_add_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
    inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm gx (x - xStar),
    real_inner_comm gxPrev (x - xStar)]
  simp only [conj_trivial]
  ring

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Upper bound on the initial scalar RCOG potential
$\mathcal{P}_0 \le \frac{5}{2}\|x_0 - x^\star\|^2$ when $G x^\star = 0$ and
$2(\omega\gamma)^2 \|G x_0 - G x^\star\|^2 \le \frac{1}{2}\|x_0 - x^\star\|^2$. -/
theorem rcogPotential_self_le_of_zero
    {G : PiLp 2 E → PiLp 2 E} {xStar x₀ : PiLp 2 E} {ω γ : ℝ}
    (hxStar : G xStar = 0)
    (hbound : 2 * (ω * γ) ^ 2 * ‖G x₀ - G xStar‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) :
    rcogPotential G ω γ (fun _ ↦ 1) xStar x₀ x₀ ≤ (5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by
  rw [rcogPotential_self]
  have hsplit : x₀ + (ω * γ) • G x₀ - xStar = (x₀ - xStar) + (ω * γ) • (G x₀ - G xStar) := by
    rw [hxStar, sub_zero]
    abel
  calc ‖x₀ + (ω * γ) • G x₀ - xStar‖ ^ 2
      = ‖(x₀ - xStar) + (ω * γ) • (G x₀ - G xStar)‖ ^ 2 := by rw [hsplit]
    _ ≤ 2 * ‖x₀ - xStar‖ ^ 2 + 2 * ‖(ω * γ) • (G x₀ - G xStar)‖ ^ 2 :=
        norm_add_sq_le_two_mul _ _
    _ = 2 * ‖x₀ - xStar‖ ^ 2 + 2 * (ω * γ) ^ 2 * ‖G x₀ - G xStar‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
    _ ≤ (5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 := by linarith

/-- **Pre-Lipschitz deterministic one-step scalar RCOG inequality**: averaging `rcogPotential`
over one block update `rcogStep` weighted by block probabilities `p` under the weak Minty
condition yields the exact quadratic error and residual terms before invoking Lipschitz
continuity. -/
theorem rcog_one_step_sum_le_preLipschitz
    {G : PiLp 2 E → PiLp 2 E} {p σ : ι → ℝ} {xStar : PiLp 2 E} {ω η γ ρ : ℝ}
    (hWM : IsWeakMinty G xStar ρ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hω : 0 < ω) (hγη : γ < η) (x xPrev : PiLp 2 E) :
    ∑ i, p i * rcogPotential G ω γ σ xStar (rcogStep G p ω η γ x xPrev i) x ≤
      ‖x + (ω * γ) • G xPrev - xStar‖ ^ 2 +
        ∑ i, (ω ^ 2 * γ ^ 2 * (2 * (1 + σ i) - p i) / p i) * ‖G x i - G xPrev i‖ ^ 2 -
        2 * ω * (η - γ) *
          ∑ i, (ω * γ - ρ - ω * (η - γ) * (1 + σ i) / p i) * ‖G x i‖ ^ 2 := by
  let u : PiLp 2 E := x + (ω * γ) • G x - xStar
  let d : PiLp 2 E := η • G x - γ • G xPrev
  have hd_proj : ∀ i, η • blockProj i (G x) - γ • blockProj i (G xPrev) = blockProj i d :=
    fun i ↦ by simp only [d, blockProj_sub, blockProj_smul]
  have hterm : ∀ i,
      p i * rcogPotential G ω γ σ xStar (rcogStep G p ω η γ x xPrev i) x =
        p i * ‖u‖ ^ 2 - 2 * ω * ⟪u, blockProj i d⟫_ℝ +
          (ω ^ 2 * (1 + σ i) / p i) * ‖η • G x i - γ • G xPrev i‖ ^ 2 := by
    intro i
    have h1 : rcogStep G p ω η γ x xPrev i + (ω * γ) • G x - xStar =
        u - (ω / p i) • blockProj i d := by rw [rcogStep_def, hd_proj]; simp only [u]; abel
    have hnorm_d : ‖blockProj i d‖ ^ 2 = ‖η • G x i - γ • G xPrev i‖ ^ 2 := by
      rw [norm_blockProj_sq]; simp only [d, PiLp.sub_apply, PiLp.smul_apply]
    have hw : weightedNormSq σ (rcogStep G p ω η γ x xPrev i - x) =
        (ω / p i) ^ 2 * (σ i * ‖η • G x i - γ • G xPrev i‖ ^ 2) := by
      rw [rcogStep_sub_self, hd_proj, ← neg_smul, weightedNormSq_smul, neg_sq,
        weightedNormSq_blockProj]
      simp only [d, PiLp.sub_apply, PiLp.smul_apply]
    rw [rcogPotential_def, h1, hw, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right, hnorm_d]
    field_simp [(hp0 i).ne']; ring
  have hsum_eq :
      ∑ i, p i * rcogPotential G ω γ σ xStar (rcogStep G p ω η γ x xPrev i) x =
        ‖u‖ ^ 2 - 2 * ω * ⟪u, d⟫_ℝ +
          ∑ i, (ω ^ 2 * (1 + σ i) / p i) * ‖η • G x i - γ • G xPrev i‖ ^ 2 := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1,
      one_mul, ← Finset.mul_sum, ← inner_sum, sum_blockProj]
  have hyoung : ∀ i, ‖η • G x i - γ • G xPrev i‖ ^ 2 ≤
      2 * γ ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (η - γ) ^ 2 * ‖G x i‖ ^ 2 := by
    intro i
    have hsplit : η • G x i - γ • G xPrev i = γ • (G x i - G xPrev i) + (η - γ) • G x i := by
      rw [smul_sub, sub_smul]; abel
    rw [hsplit]
    calc ‖γ • (G x i - G xPrev i) + (η - γ) • G x i‖ ^ 2
        ≤ 2 * ‖γ • (G x i - G xPrev i)‖ ^ 2 + 2 * ‖(η - γ) • G x i‖ ^ 2 :=
          norm_add_sq_le_two_mul _ _
      _ = 2 * γ ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (η - γ) ^ 2 * ‖G x i‖ ^ 2 := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
            sq_abs, sq_abs]; ring
  have hsum_young :
      ∑ i, (ω ^ 2 * (1 + σ i) / p i) * ‖η • G x i - γ • G xPrev i‖ ^ 2 ≤
        ∑ i, (2 * ω ^ 2 * γ ^ 2 * (1 + σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 +
          ∑ i, (2 * ω ^ 2 * (η - γ) ^ 2 * (1 + σ i) / p i) * ‖G x i‖ ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hmul := mul_le_mul_of_nonneg_left (hyoung i)
      (div_nonneg (mul_nonneg (sq_nonneg ω) (show 0 ≤ 1 + σ i by linarith [hσ i])) (hp0 i).le)
    linarith [show (ω ^ 2 * (1 + σ i) / p i) *
        (2 * γ ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (η - γ) ^ 2 * ‖G x i‖ ^ 2) =
        (2 * ω ^ 2 * γ ^ 2 * (1 + σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 +
        (2 * ω ^ 2 * (η - γ) ^ 2 * (1 + σ i) / p i) * ‖G x i‖ ^ 2 by ring]
  have hid := rcog_first_term_identity ω η γ xStar x (G x) (G xPrev)
  have hwm_bound :
      -(2 * ω * (η - γ) * ⟪G x, x - xStar⟫_ℝ) ≤ 2 * ω * (η - γ) * ρ * ‖G x‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (hWM x)
      (show 0 ≤ 2 * ω * (η - γ) by linarith [mul_pos hω (sub_pos.mpr hγη)])
    linarith
  have hdiff_comb :
      (∑ i, (2 * ω ^ 2 * γ ^ 2 * (1 + σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2) -
          ω ^ 2 * γ ^ 2 * ‖G x - G xPrev‖ ^ 2 =
        ∑ i, (ω ^ 2 * γ ^ 2 * (2 * (1 + σ i) - p i) / p i) * ‖G x i - G xPrev i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [PiLp.sub_apply]; field_simp [(hp0 i).ne']
  have hgx_comb :
      2 * ω * (η - γ) * ρ * ‖G x‖ ^ 2 - 2 * ω ^ 2 * γ * (η - γ) * ‖G x‖ ^ 2 +
          ∑ i, (2 * ω ^ 2 * (η - γ) ^ 2 * (1 + σ i) / p i) * ‖G x i‖ ^ 2 =
        -(2 * ω * (η - γ) *
          ∑ i, (ω * γ - ρ - ω * (η - γ) * (1 + σ i) / p i) * ‖G x i‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith [hsum_eq, hid, hwm_bound, hsum_young, hdiff_comb, hgx_comb]

/-- **Global-Lipschitz deterministic one-step scalar RCOG descent**: specializing
`rcog_one_step_sum_le_preLipschitz` with unit weights $\sigma_i = 1$ under global $L$-Lipschitz
continuity and $4 \omega^2 \gamma^2 L^2 \le p_{\min}$. -/
theorem rcog_one_step_sum_descent_globalLipschitz [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {xStar : PiLp 2 E} {L ω η γ ρ : ℝ}
    (hLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hWM : IsWeakMinty G xStar ρ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1)
    (hω : 0 < ω) (hγη : γ < η)
    (hparam : 4 * ω ^ 2 * γ ^ 2 * L ^ 2 ≤ rcogPMin p)
    (x xPrev : PiLp 2 E) :
    ∑ i, p i * rcogPotential G ω γ (fun _ ↦ 1) xStar (rcogStep G p ω η γ x xPrev i) x ≤
      rcogPotential G ω γ (fun _ ↦ 1) xStar x xPrev -
        2 * ω * (η - γ) * ∑ i, (ω * γ - ρ - 2 * ω * (η - γ) / p i) * ‖G x i‖ ^ 2 := by
  have hpre := rcog_one_step_sum_le_preLipschitz (σ := fun _ ↦ 1) hWM hp0 hp1
    (fun _ ↦ zero_le_one) hω hγη x xPrev
  have hpMin_pos : 0 < rcogPMin p := rcogPMin_pos hp0
  have hlip_sum :
      ∑ i, (ω ^ 2 * γ ^ 2 * (2 * (1 + (1 : ℝ)) - p i) / p i) * ‖G x i - G xPrev i‖ ^ 2 ≤
        weightedNormSq (fun _ ↦ 1) (x - xPrev) := by
    calc ∑ i, (ω ^ 2 * γ ^ 2 * (2 * (1 + (1 : ℝ)) - p i) / p i) * ‖G x i - G xPrev i‖ ^ 2
        ≤ ∑ i, (4 * ω ^ 2 * γ ^ 2 / rcogPMin p) * ‖G x i - G xPrev i‖ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          have hnum : ω ^ 2 * γ ^ 2 * (2 * (1 + (1 : ℝ)) - p i) ≤ 4 * ω ^ 2 * γ ^ 2 := by
            have hle : 2 * (1 + (1 : ℝ)) - p i ≤ 4 := by linarith [hp0 i]
            have hmul := mul_le_mul_of_nonneg_left hle (mul_nonneg (sq_nonneg ω) (sq_nonneg γ))
            linarith
          calc ω ^ 2 * γ ^ 2 * (2 * (1 + (1 : ℝ)) - p i) / p i
              ≤ 4 * ω ^ 2 * γ ^ 2 / p i := div_le_div_of_nonneg_right hnum (hp0 i).le
            _ ≤ 4 * ω ^ 2 * γ ^ 2 / rcogPMin p :=
                div_le_div_of_nonneg_left (by positivity) hpMin_pos (rcogPMin_le p i)
      _ = (4 * ω ^ 2 * γ ^ 2 / rcogPMin p) * ‖G x - G xPrev‖ ^ 2 := by
          rw [← Finset.mul_sum, PiLp.norm_sq_eq_of_L2]
          simp only [PiLp.sub_apply]
      _ ≤ (4 * ω ^ 2 * γ ^ 2 / rcogPMin p) * (L ^ 2 * ‖x - xPrev‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← mul_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hLip x xPrev) 2
      _ = (4 * ω ^ 2 * γ ^ 2 * L ^ 2 / rcogPMin p) * ‖x - xPrev‖ ^ 2 := by ring
      _ ≤ 1 * ‖x - xPrev‖ ^ 2 :=
          mul_le_mul_of_nonneg_right ((div_le_one hpMin_pos).mpr hparam) (sq_nonneg _)
      _ = weightedNormSq (fun _ ↦ 1) (x - xPrev) := by rw [one_mul, weightedNormSq_one]
  have hrhs :
      ∑ i, (ω * γ - ρ - ω * (η - γ) * (1 + (1 : ℝ)) / p i) * ‖G x i‖ ^ 2 =
        ∑ i, (ω * γ - ρ - 2 * ω * (η - γ) / p i) * ‖G x i‖ ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hrhs] at hpre
  rw [rcogPotential_def]
  linarith [hpre, hlip_sum]

end ScalarDescent

section ScalarProbabilistic

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {ℱ : MeasureTheory.Filtration ℕ mΩ}

/-- Conditional expectation identity for the scalar RCOG Lyapunov potential at step `k + 1`. -/
theorem rcog_condExp_potential_eq_sum
    (G : PiLp 2 E → PiLp 2 E) {p : ι → ℝ} (σ : ι → ℝ) {iSeq : ℕ → Ω → ι}
    (xStar x₀ : PiLp 2 E) (ω η γ : ℝ) (hsamp : IsBlockSampling p iSeq ℱ μ) (k : ℕ) :
    μ[fun ω' ↦ rcogPotential G ω γ σ xStar
        (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
        (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] =ᵐ[μ]
      fun ω' ↦ ∑ i, p i * rcogPotential G ω γ σ xStar
        (rcogStep G p ω η γ (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
          (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) i)
        (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k) := by
  obtain ⟨f, hf⟩ := exists_hist_arcogPair G p ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ iSeq k
  let F : (Fin k → ι) → ι → ℝ :=
    fun v i ↦ rcogPotential G ω γ σ xStar (rcogStep G p ω η γ (f v).1 (f v).2 i) (f v).1
  have h1 : ∀ ω', rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k = (f (histMap iSeq k ω')).1 :=
    fun ω' ↦ by rw [rcogSeq_def, arcogSeq_def, hf]
  have h2 : ∀ ω', rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k = (f (histMap iSeq k ω')).2 :=
    fun ω' ↦ by rw [rcogPrev_def, arcogPrev_def, hf]
  have hL : (fun ω' ↦ rcogPotential G ω γ σ xStar
      (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
      (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))) =
      fun ω' ↦ F (histMap iSeq k ω') (iSeq k ω') := by
    ext ω'; simp only [F, rcogSeq_succ_eq_rcogStep, rcogPrev_succ, h1, h2]
  have hR : (fun ω' ↦ ∑ i, p i * F (histMap iSeq k ω') i) = fun ω' ↦ ∑ i, p i *
      rcogPotential G ω γ σ xStar (rcogStep G p ω η γ (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
        (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) i)
        (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k) := by
    ext ω'; simp only [F, h1, h2]
  rw [hL, ← hR]; exact hsamp.condExp_step_eq_sum k F

/-- **One-iteration conditional Lyapunov descent for scalar RCOG under global Lipschitz
continuity**: conditioned on $\mathcal{F}_k$, the unit-weight Lyapunov potential $\mathcal{P}_{k+1}$
obeys the one-step descent inequality whenever $G$ is globally $L$-Lipschitz and
$4\omega^2\gamma^2 L^2 \le p_{\min}$. -/
theorem rcog_one_iter_descent_globalLipschitz [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar : PiLp 2 E}
    {L ω η γ ρ : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hLip : ∀ x y, ‖G x - G y‖ ≤ L * ‖x - y‖) (hWM : IsWeakMinty G xStar ρ)
    (hω : 0 < ω) (hγη : γ < η)
    (hparam : 4 * ω ^ 2 * γ ^ 2 * L ^ 2 ≤ rcogPMin p)
    (x₀ : PiLp 2 E) (k : ℕ) :
    μ[fun ω' ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar
        (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
        (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
      fun ω' ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar
        (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
        (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) -
        2 * ω * (η - γ) *
          ∑ i, (ω * γ - ρ - 2 * ω * (η - γ) / p i) *
            ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2 := by
  refine (rcog_condExp_potential_eq_sum G (fun _ ↦ 1) xStar x₀ ω η γ hsamp k).mono
    fun ω' hω' ↦ ?_
  rw [hω']
  exact rcog_one_step_sum_descent_globalLipschitz hLip hWM hsamp.pos hsamp.sum_eq_one
    hω hγη hparam _ _

/-- Full-expectation descent and $O(1/K)$ ergodic squared-residual rate derived from conditional
Lyapunov descent for the scalar-stepsize RCOG scheme. -/
theorem rcog_integral_descent_and_rate [Nonempty ι]
    {G : PiLp 2 E → PiLp 2 E} {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {xStar x₀ : PiLp 2 E}
    {ω η γ ρ : ℝ}
    (hsamp : IsBlockSampling p iSeq ℱ μ)
    (hω : 0 < ω) (hγη : γ < η)
    (hψ_pos : 0 < rcogPsi ω η γ ρ (rcogPMin p))
    (hcond : ∀ k : ℕ,
      μ[fun ω' ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar
          (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
          (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] ≤ᵐ[μ]
        fun ω' ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar
          (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k)
          (rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') k) -
          2 * ω * (η - γ) *
            ∑ i, (ω * γ - ρ - 2 * ω * (η - γ) / p i) *
              ‖G (rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') k) i‖ ^ 2)
    (hP0 : rcogPotential G ω γ (fun _ ↦ 1) xStar x₀ x₀ ≤ (5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) :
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
  let x : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogSeq G p ω η γ x₀ (fun j ↦ iSeq j ω') n
  let xP : ℕ → Ω → PiLp 2 E := fun n ω' ↦ rcogPrev G p ω η γ x₀ (fun j ↦ iSeq j ω') n
  let P : ℕ → Ω → ℝ := fun n ω' ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar (x n ω') (xP n ω')
  let ψ : ℝ := rcogPsi ω η γ ρ (rcogPMin p)
  have hdesc : ∀ k : ℕ,
      ∫ ω', P (k + 1) ω' ∂μ ≤ ∫ ω', P k ω' ∂μ - ψ * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ := by
    intro k
    have hpMin_pos : 0 < rcogPMin p := rcogPMin_pos hsamp.pos
    have h2ω : 0 < 2 * ω * (η - γ) := mul_pos (mul_pos two_pos hω) (sub_pos.mpr hγη)
    have hae : μ[P (k + 1) | ℱ k] ≤ᵐ[μ] fun ω' ↦ P k ω' - ψ * ‖G (x k ω')‖ ^ 2 := by
      refine (hcond k).mono fun ω' hω' ↦ ?_
      have hsum_lb : ψ * ‖G (x k ω')‖ ^ 2 ≤
          2 * ω * (η - γ) * ∑ i, (ω * γ - ρ - 2 * ω * (η - γ) / p i) * ‖G (x k ω') i‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hdiv : 2 * ω * (η - γ) / p i ≤ 2 * ω * (η - γ) / rcogPMin p :=
          div_le_div_of_nonneg_left h2ω.le hpMin_pos (rcogPMin_le p i)
        have hcoeff : ψ ≤ 2 * ω * (η - γ) * (ω * γ - ρ - 2 * ω * (η - γ) / p i) :=
          mul_le_mul_of_nonneg_left (by linarith) h2ω.le
        have hmul := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖G (x k ω') i‖)
        linarith [show 2 * ω * (η - γ) * ((ω * γ - ρ - 2 * ω * (η - γ) / p i) *
            ‖G (x k ω') i‖ ^ 2) =
            (2 * ω * (η - γ) * (ω * γ - ρ - 2 * ω * (η - γ) / p i)) * ‖G (x k ω') i‖ ^ 2 by ring]
      linarith
    have hP_int : ∀ n, MeasureTheory.Integrable (P n) μ := fun n ↦
      hsamp.integrable_of_arcogPair G ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ n
        (fun st ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar st.1 st.2)
    have hG_int : MeasureTheory.Integrable (fun ω' ↦ ‖G (x k ω')‖ ^ 2) μ :=
      hsamp.integrable_of_arcogPair G ω (fun _ ↦ 0) (fun _ ↦ η) (fun _ ↦ γ) x₀ k
        (fun st ↦ ‖G st.1‖ ^ 2)
    have hsub_int : MeasureTheory.Integrable (fun ω' ↦ P k ω' - ψ * ‖G (x k ω')‖ ^ 2) μ :=
      (hP_int k).sub (hG_int.const_mul ψ)
    have hmono := MeasureTheory.integral_mono_ae MeasureTheory.integrable_condExp hsub_int hae
    rw [MeasureTheory.integral_condExp (ℱ.le k),
      MeasureTheory.integral_sub (hP_int k) (hG_int.const_mul ψ),
      MeasureTheory.integral_const_mul] at hmono
    exact hmono
  refine ⟨hdesc, fun K ↦ ?_⟩
  have hK1 : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  have htel : ψ * ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤
      ∫ ω', P 0 ω' ∂μ - ∫ ω', P (K + 1) ω' ∂μ := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (K + 1), ψ * ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ
        ≤ ∑ k ∈ Finset.range (K + 1), (∫ ω', P k ω' ∂μ - ∫ ω', P (k + 1) ω' ∂μ) :=
          Finset.sum_le_sum fun k _ ↦ by linarith [hdesc k]
      _ = ∫ ω', P 0 ω' ∂μ - ∫ ω', P (K + 1) ω' ∂μ :=
          Finset.sum_range_sub' (fun k ↦ ∫ ω', P k ω' ∂μ) (K + 1)
  have hPK_nonneg : 0 ≤ ∫ ω', P (K + 1) ω' ∂μ :=
    MeasureTheory.integral_nonneg fun ω' ↦ rcogPotential_nonneg (fun _ ↦ zero_le_one) _ _ _
  have hP0_int : ∫ ω', P 0 ω' ∂μ = rcogPotential G ω γ (fun _ ↦ 1) xStar x₀ x₀ := by
    have hconst : P 0 = fun _ ↦ rcogPotential G ω γ (fun _ ↦ 1) xStar x₀ x₀ := by
      ext ω'; simp only [P, x, xP, rcogSeq_zero, rcogPrev_zero]
    rw [hconst, MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul]
  have hψ_ne : ψ ≠ 0 := hψ_pos.ne'
  have hdiv := div_le_div_of_nonneg_right (show ψ * ∑ k ∈ Finset.range (K + 1),
      ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ ≤ (5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2 by linarith)
    (mul_pos hψ_pos hK1).le
  have hlhs : (ψ * ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ) / (ψ * (K + 1 : ℝ)) =
      (K + 1 : ℝ)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω', ‖G (x k ω')‖ ^ 2 ∂μ := by
    field_simp [hψ_ne, hK1.ne']
  have hrhs : ((5 / 2 : ℝ) * ‖x₀ - xStar‖ ^ 2) / (ψ * (K + 1 : ℝ)) =
      5 * ‖x₀ - xStar‖ ^ 2 / (2 * ψ * (K + 1 : ℝ)) := by
    field_simp [hψ_ne, hK1.ne']
  linarith

omit [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
/-- Jensen's inequality for the square function on a probability space:
$(\mathbb{E}[f])^2 \le \mathbb{E}[f^2]$. -/
theorem sq_integral_le_integral_sq {f : Ω → ℝ}
    (hf : MeasureTheory.Integrable f μ)
    (hf2 : MeasureTheory.Integrable (fun ω' ↦ f ω' ^ 2) μ) :
    (∫ ω', f ω' ∂μ) ^ 2 ≤ ∫ ω', f ω' ^ 2 ∂μ := by
  let c : ℝ := ∫ ω', f ω' ∂μ
  have h0 : 0 ≤ ∫ ω', (f ω' - c) ^ 2 ∂μ :=
    MeasureTheory.integral_nonneg fun ω' ↦ sq_nonneg _
  have hexp : (fun ω' ↦ (f ω' - c) ^ 2) = fun ω' ↦ (f ω' ^ 2 - (2 * c) * f ω') + c ^ 2 := by
    ext ω'
    ring
  have hsub_int : MeasureTheory.Integrable (fun ω' ↦ f ω' ^ 2 - (2 * c) * f ω') μ :=
    hf2.sub (hf.const_mul (2 * c))
  rw [hexp, MeasureTheory.integral_add hsub_int (MeasureTheory.integrable_const (c ^ 2)),
    MeasureTheory.integral_sub hf2 (hf.const_mul (2 * c)),
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul] at h0
  change 0 ≤ (∫ ω', f ω' ^ 2 ∂μ) - 2 * c * c + c ^ 2 at h0
  linarith

end ScalarProbabilistic

/-! ### Blockwise Scaling Operator -/

section BlockScale

variable {ι : Type*} {E : ι → Type*}

/-- Blockwise scalar multiplication $c \circ x := (c_i x_i)_{i \in \iota}$ on `PiLp 2 E`. -/
@[expose] def blockScale [∀ i, SMul ℝ (E i)] (c : ι → ℝ) (x : PiLp 2 E) : PiLp 2 E :=
  WithLp.toLp 2 (fun i ↦ c i • x i)

/-- Definitional equality for `blockScale`. -/
theorem blockScale_def [∀ i, SMul ℝ (E i)] (c : ι → ℝ) (x : PiLp 2 E) :
    blockScale c x = WithLp.toLp 2 (fun i ↦ c i • x i) :=
  rfl

/-- Block-coordinate evaluation of `blockScale`. -/
@[simp, grind =]
theorem blockScale_apply [∀ i, SMul ℝ (E i)] (c : ι → ℝ) (x : PiLp 2 E) (i : ι) :
    blockScale c x i = c i • x i :=
  rfl

/-- Blockwise scaling of zero is zero. -/
@[simp, grind =]
theorem blockScale_zero [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] (c : ι → ℝ) :
    blockScale c (0 : PiLp 2 E) = 0 := by ext i; exact smul_zero (c i)

/-- Blockwise scaling distributes over vector addition. -/
@[simp]
theorem blockScale_add [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (c : ι → ℝ) (x y : PiLp 2 E) :
    blockScale c (x + y) = blockScale c x + blockScale c y := by ext i; exact smul_add (c i) _ _

/-- Blockwise scaling distributes over vector subtraction. -/
@[simp]
theorem blockScale_sub [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (c : ι → ℝ) (x y : PiLp 2 E) :
    blockScale c (x - y) = blockScale c x - blockScale c y := by ext i; exact smul_sub (c i) _ _

/-- Applying `blockScale c` to a single-block projection scales that block by `c i`. -/
@[simp, grind =]
theorem blockScale_blockProj [∀ i, Zero (E i)] [∀ i, SMulZeroClass ℝ (E i)]
    (c : ι → ℝ) (i : ι) (x : PiLp 2 E) :
    blockScale c (blockProj i x) = c i • blockProj i x := by
  ext j; by_cases h : j = i
  · subst h; simp [blockScale_apply, blockProj_apply_self]
  · simp [blockScale_apply, blockProj_apply_ne h]

/-- Projecting a blockwise-scaled vector onto block `i` scales the projected block by `c i`. -/
@[simp, grind =]
theorem blockProj_blockScale [∀ i, Zero (E i)] [∀ i, SMulZeroClass ℝ (E i)]
    (c : ι → ℝ) (i : ι) (x : PiLp 2 E) :
    blockProj i (blockScale c x) = c i • blockProj i x := by
  ext j; by_cases h : j = i
  · subst h; simp [blockScale_apply, blockProj_apply_self]
  · simp [blockProj_apply_ne h]

/-- Summing scaled block projections reconstructs `blockScale c x`. -/
theorem sum_blockProj_blockScale [Fintype ι] [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (c : ι → ℝ) (x : PiLp 2 E) :
    ∑ i : ι, c i • blockProj i x = blockScale c x := by
  ext j
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single j]
  · simp [blockScale_apply, blockProj_apply_self]
  · intro i _ hij; simp [blockProj_apply_ne (Ne.symm hij)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Inner product with a blockwise-scaled vector on the left equals the weighted coordinate
inner-product sum $\sum_i c_i \langle x_i, y_i \rangle$. -/
theorem inner_blockScale_left [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (c : ι → ℝ) (x y : PiLp 2 E) :
    ⟪blockScale c x, y⟫_ℝ = ∑ i : ι, c i * ⟪x i, y i⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockScale_apply, real_inner_smul_left]

/-- Inner product with a blockwise-scaled vector on the right equals the weighted coordinate
inner-product sum $\sum_i c_i \langle x_i, y_i \rangle$. -/
theorem inner_blockScale_right [Fintype ι] [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (c : ι → ℝ) (x y : PiLp 2 E) :
    ⟪x, blockScale c y⟫_ℝ = ∑ i : ι, c i * ⟪x i, y i⟫_ℝ := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockScale_apply, real_inner_smul_right]

/-- Squared norm of a blockwise-scaled vector: $\|c \circ x\|^2 = \sum_i c_i^2 \|x_i\|^2$. -/
theorem norm_blockScale_sq [Fintype ι] [∀ i, SeminormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (c : ι → ℝ) (x : PiLp 2 E) :
    ‖blockScale c x‖ ^ 2 = ∑ i : ι, c i ^ 2 * ‖x i‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; exact Finset.sum_congr rfl fun i _ ↦ by
    rw [blockScale_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

end BlockScale

/-! ### Block-Dependent Non-Accelerated RCOG Recurrence -/

section BlockRcog

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
  (G : PiLp 2 E → PiLp 2 E) (p η γ : ι → ℝ) (x₀ : PiLp 2 E) (iSeq : ℕ → ι)

/-- Recursive pair $(x^k, x^{k-1})$ generated by the block-dependent non-accelerated RCOG
scheme: $x^{k+1} = x^k - \frac{\eta_{i_k}}{p_{i_k}}(G_{[i_k]} x^k -
\gamma_{i_k} G_{[i_k]} x^{k-1})$, initialized at $(x_0, x_0)$. -/
@[expose] noncomputable def rcogBlockPair : ℕ → PiLp 2 E × PiLp 2 E
  | 0 => (x₀, x₀)
  | k + 1 =>
    let st := rcogBlockPair k
    let i := iSeq k
    (st.1 - (η i / p i) • (blockProj i (G st.1) - γ i • blockProj i (G st.2)), st.1)

/-- Stepwise definitional equation for `rcogBlockPair`. -/
theorem rcogBlockPair_def :
    ∀ k : ℕ, rcogBlockPair G p η γ x₀ iSeq k = match k with
      | 0 => (x₀, x₀)
      | m + 1 =>
        let st := rcogBlockPair G p η γ x₀ iSeq m
        let i := iSeq m
        (st.1 - (η i / p i) • (blockProj i (G st.1) - γ i • blockProj i (G st.2)), st.1)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial state of `rcogBlockPair` at index `0`. -/
@[simp, grind =]
theorem rcogBlockPair_zero : rcogBlockPair G p η γ x₀ iSeq 0 = (x₀, x₀) := rfl

/-- One-step recurrence of `rcogBlockPair` at index `k + 1`. -/
@[simp, grind =]
theorem rcogBlockPair_succ (k : ℕ) :
    rcogBlockPair G p η γ x₀ iSeq (k + 1) =
      let st := rcogBlockPair G p η γ x₀ iSeq k
      let i := iSeq k
      (st.1 - (η i / p i) • (blockProj i (G st.1) - γ i • blockProj i (G st.2)), st.1) := rfl

/-- Current iterate $x^k$ of the block-dependent non-accelerated RCOG scheme. -/
@[expose] noncomputable def rcogBlockSeq (k : ℕ) : PiLp 2 E :=
  (rcogBlockPair G p η γ x₀ iSeq k).1

/-- Definitional equality for `rcogBlockSeq`. -/
theorem rcogBlockSeq_def (k : ℕ) :
    rcogBlockSeq G p η γ x₀ iSeq k = (rcogBlockPair G p η γ x₀ iSeq k).1 := rfl

/-- Initial iterate of `rcogBlockSeq` at index `0`. -/
@[simp, grind =]
theorem rcogBlockSeq_zero : rcogBlockSeq G p η γ x₀ iSeq 0 = x₀ := rfl

/-- Previous iterate $x^{k-1}$ of the block-dependent non-accelerated RCOG scheme (with
$x^{-1} = x_0$). -/
@[expose] noncomputable def rcogBlockPrev (k : ℕ) : PiLp 2 E :=
  (rcogBlockPair G p η γ x₀ iSeq k).2

/-- Definitional equality for `rcogBlockPrev`. -/
theorem rcogBlockPrev_def (k : ℕ) :
    rcogBlockPrev G p η γ x₀ iSeq k = (rcogBlockPair G p η γ x₀ iSeq k).2 := rfl

/-- Initial previous iterate of `rcogBlockPrev` at index `0`. -/
@[simp, grind =]
theorem rcogBlockPrev_zero : rcogBlockPrev G p η γ x₀ iSeq 0 = x₀ := rfl

/-- At index `k + 1`, `rcogBlockPrev` equals `rcogBlockSeq` at index `k`. -/
@[simp, grind =]
theorem rcogBlockPrev_succ (k : ℕ) :
    rcogBlockPrev G p η γ x₀ iSeq (k + 1) = rcogBlockSeq G p η γ x₀ iSeq k := rfl

/-- One-step update equation for `rcogBlockSeq` at index `k + 1`. -/
@[simp, grind =]
theorem rcogBlockSeq_succ (k : ℕ) :
    rcogBlockSeq G p η γ x₀ iSeq (k + 1) =
      rcogBlockSeq G p η γ x₀ iSeq k -
        (η (iSeq k) / p (iSeq k)) •
          (blockProj (iSeq k) (G (rcogBlockSeq G p η γ x₀ iSeq k)) -
            γ (iSeq k) • blockProj (iSeq k) (G (rcogBlockPrev G p η γ x₀ iSeq k))) := rfl

/-- One-step deterministic block update $x - \frac{\eta_i}{p_i}(G_{[i]} x -
\gamma_i G_{[i]} x^-)$ of the block-dependent RCOG method when block `i` is selected. -/
@[expose] noncomputable def rcogBlockStep (x xPrev : PiLp 2 E) (i : ι) : PiLp 2 E :=
  x - (η i / p i) • (blockProj i (G x) - γ i • blockProj i (G xPrev))

/-- Definitional equality for `rcogBlockStep`. -/
theorem rcogBlockStep_def (x xPrev : PiLp 2 E) (i : ι) :
    rcogBlockStep G p η γ x xPrev i =
      x - (η i / p i) • (blockProj i (G x) - γ i • blockProj i (G xPrev)) := rfl

/-- Displacement `rcogBlockStep G p η γ x xPrev i - x` produced by a single block update. -/
@[simp, grind =]
theorem rcogBlockStep_sub_self (x xPrev : PiLp 2 E) (i : ι) :
    rcogBlockStep G p η γ x xPrev i - x =
      -((η i / p i) • (blockProj i (G x) - γ i • blockProj i (G xPrev))) := by
  rw [rcogBlockStep_def, sub_sub_cancel_left]

/-- The `(k + 1)`-th iterate of `rcogBlockSeq` applies `rcogBlockStep` to the `k`-th iterate
pair using block index `iSeq k`. -/
theorem rcogBlockSeq_succ_eq_rcogBlockStep (k : ℕ) :
    rcogBlockSeq G p η γ x₀ iSeq (k + 1) =
      rcogBlockStep G p η γ (rcogBlockSeq G p η γ x₀ iSeq k)
        (rcogBlockPrev G p η γ x₀ iSeq k) (iSeq k) := by
  rw [rcogBlockSeq_succ, rcogBlockStep_def]

end BlockRcog

section BlockRcogHistory

variable {ι : Type*} {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- The block-dependent RCOG state at iteration `k` depends only on `iSeq j` for `j < k`. -/
theorem rcogBlockPair_eq_of_eq_lt (G : PiLp 2 E → PiLp 2 E) (p η γ : ι → ℝ)
    (x₀ : PiLp 2 E) {iSeq₁ iSeq₂ : ℕ → ι} {k : ℕ} (h : ∀ j < k, iSeq₁ j = iSeq₂ j) :
    rcogBlockPair G p η γ x₀ iSeq₁ k = rcogBlockPair G p η γ x₀ iSeq₂ k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [rcogBlockPair_succ, ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj),
      h m (Nat.lt_succ_self m)]

/-- The $k$-th block-dependent RCOG state pair $(x^k(\omega), x^{k-1}(\omega))$ factors
deterministically through the finite history `histMap iSeq k ω`. -/
theorem exists_hist_rcogBlockPair {Ω : Type*}
    (G : PiLp 2 E → PiLp 2 E) (p η γ : ι → ℝ) (x₀ : PiLp 2 E) (iSeq : ℕ → Ω → ι) (k : ℕ) :
    ∃ f : (Fin k → ι) → PiLp 2 E × PiLp 2 E,
      ∀ ω : Ω, rcogBlockPair G p η γ x₀ (fun j ↦ iSeq j ω) k = f (histMap iSeq k ω) := by
  cases k with
  | zero => exact ⟨fun _ ↦ (x₀, x₀), fun _ ↦ rfl⟩
  | succ m =>
    refine ⟨fun v ↦ rcogBlockPair G p η γ x₀
      (fun j ↦ if hj : j < m + 1 then v ⟨j, hj⟩ else v ⟨0, Nat.zero_lt_succ m⟩) (m + 1),
      fun ω ↦ rcogBlockPair_eq_of_eq_lt G p η γ x₀ fun j hj ↦ by
        simp only [hj, ↓reduceDIte, histMap_apply]⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {p : ι → ℝ} {iSeq : ℕ → Ω → ι} {ℱ : MeasureTheory.Filtration ℕ mΩ}
  {μ : MeasureTheory.Measure Ω}

/-- The $k$-th block-dependent RCOG state pair is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_rcogBlockPair
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (η γ : ι → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ rcogBlockPair G p η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
  simpa only [← hf] using h.stronglyMeasurable_of_hist k f

/-- The $k$-th block-dependent RCOG iterate $x^k$ is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_rcogBlockSeq
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (η γ : ι → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
  have hEq : (fun ω ↦ rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω) k) =
      fun ω ↦ (f (histMap iSeq k ω)).1 := by
    ext ω
    simp only [rcogBlockSeq_def, hf]
  rw [hEq]
  exact h.stronglyMeasurable_of_hist k (fun v ↦ (f v).1)

/-- The previous block-dependent RCOG iterate $x^{k-1}$ is $\mathcal{F}_k$-strongly measurable. -/
theorem IsBlockSampling.stronglyMeasurable_rcogBlockPrev
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (η γ : ι → ℝ) (x₀ : PiLp 2 E) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω) k) := by
  obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
  have hEq : (fun ω ↦ rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω) k) =
      fun ω ↦ (f (histMap iSeq k ω)).2 := by
    ext ω
    simp only [rcogBlockPrev_def, hf]
  rw [hEq]
  exact h.stronglyMeasurable_of_hist k (fun v ↦ (f v).2)

/-- Any function $\varphi(x^k, x^{k-1})$ of the $k$-th block-dependent RCOG state pair is
integrable under `μ`. -/
theorem IsBlockSampling.integrable_of_rcogBlockPair
    [MeasureTheory.IsProbabilityMeasure μ] {V : Type*} [NormedAddCommGroup V]
    (h : IsBlockSampling p iSeq ℱ μ)
    (G : PiLp 2 E → PiLp 2 E) (η γ : ι → ℝ) (x₀ : PiLp 2 E) (k : ℕ)
    (φ : PiLp 2 E × PiLp 2 E → V) :
    MeasureTheory.Integrable
      (fun ω ↦ φ (rcogBlockPair G p η γ x₀ (fun j ↦ iSeq j ω) k)) μ := by
  obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
  have hEq : (fun ω ↦ φ (rcogBlockPair G p η γ x₀ (fun j ↦ iSeq j ω) k)) =
      fun ω ↦ φ (f (histMap iSeq k ω)) := by
    ext ω
    rw [hf]
  rw [hEq]
  exact h.integrable_of_hist k (fun v ↦ φ (f v))

end BlockRcogHistory

/-! ### Block-Dependent Lyapunov Potential, Weights, and Deterministic Descent -/

section BlockPotentialAndPsi

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, SeminormedAddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Block-dependent Lyapunov potential
$\mathcal{P}(x, x^-) = \|x + (\gamma\eta) \circ G(x^-) - x^\star\|^2 + \|x - x^-\|_\sigma^2$. -/
@[expose] noncomputable def rcogBlockPotential (G : PiLp 2 E → PiLp 2 E) (η γ σ : ι → ℝ)
    (xStar x xPrev : PiLp 2 E) : ℝ :=
  ‖x + blockScale (fun i ↦ γ i * η i) (G xPrev) - xStar‖ ^ 2 + weightedNormSq σ (x - xPrev)

/-- Definitional equality for `rcogBlockPotential`. -/
theorem rcogBlockPotential_def (G : PiLp 2 E → PiLp 2 E) (η γ σ : ι → ℝ)
    (xStar x xPrev : PiLp 2 E) :
    rcogBlockPotential G η γ σ xStar x xPrev =
      ‖x + blockScale (fun i ↦ γ i * η i) (G xPrev) - xStar‖ ^ 2 +
        weightedNormSq σ (x - xPrev) :=
  rfl

/-- Evaluating `rcogBlockPotential` at equal iterates $x^- = x$ drops the difference penalty. -/
@[simp, grind =]
theorem rcogBlockPotential_self (G : PiLp 2 E → PiLp 2 E) (η γ σ : ι → ℝ)
    (xStar x : PiLp 2 E) :
    rcogBlockPotential G η γ σ xStar x x =
      ‖x + blockScale (fun i ↦ γ i * η i) (G x) - xStar‖ ^ 2 := by
  rw [rcogBlockPotential_def, sub_self, weightedNormSq_zero, add_zero]

/-- The block-dependent Lyapunov potential is nonnegative whenever all block weights
$\sigma_i \ge 0$. -/
theorem rcogBlockPotential_nonneg {G : PiLp 2 E → PiLp 2 E} {η γ σ : ι → ℝ}
    (hσ : ∀ i, 0 ≤ σ i) (xStar x xPrev : PiLp 2 E) :
    0 ≤ rcogBlockPotential G η γ σ xStar x xPrev :=
  add_nonneg (sq_nonneg _) (weightedNormSq_nonneg hσ _)

end BlockPotentialAndPsi

section BlockPsi

variable {ι : Type*}

/-- Per-block descent weight $\psi_i = 2\gamma_i\eta_i(1 - \gamma_i)
\bigl(\eta_i - \frac{\rho_i}{\gamma_i} - \frac{\eta_i(1 + \sigma_i)(1 - \gamma_i)}{\gamma_i p_i}
\bigr)$ for block-dependent RCOG. -/
@[expose] noncomputable def rcogBlockPsi (p η γ ρ σ : ι → ℝ) (i : ι) : ℝ :=
  2 * γ i * η i * (1 - γ i) *
    (η i - ρ i / γ i - η i * (1 + σ i) * (1 - γ i) / (γ i * p i))

/-- Definitional equality for `rcogBlockPsi`. -/
theorem rcogBlockPsi_def (p η γ ρ σ : ι → ℝ) (i : ι) :
    rcogBlockPsi p η γ ρ σ i =
      2 * γ i * η i * (1 - γ i) *
        (η i - ρ i / γ i - η i * (1 + σ i) * (1 - γ i) / (γ i * p i)) := rfl

/-- Equivalent expanded form of `rcogBlockPsi` when $\gamma_i \ne 0$ and $p_i \ne 0$. -/
theorem rcogBlockPsi_eq_expanded {p η γ ρ σ : ι → ℝ} {i : ι} (hγ : γ i ≠ 0) (hp : p i ≠ 0) :
    rcogBlockPsi p η γ ρ σ i =
      2 * η i * (1 - γ i) * (γ i * η i - ρ i - η i * (1 + σ i) * (1 - γ i) / p i) := by
  rw [rcogBlockPsi_def]; field_simp [hγ, hp]

/-- Positivity of `rcogBlockPsi p η γ ρ σ i` when $p_i > 0$, $\sigma_i > 0$,
$\frac{1 + \sigma_i}{1 + \sigma_i + p_i} < \gamma_i < 1$, $\eta_i > 0$, and
$\frac{\rho_i p_i}{\gamma_i p_i - (1 + \sigma_i)(1 - \gamma_i)} < \eta_i$. -/
theorem rcogBlockPsi_pos {p η γ ρ σ : ι → ℝ} {i : ι}
    (hp : 0 < p i) (hσ : 0 < σ i)
    (hγ_low : (1 + σ i) / (1 + σ i + p i) < γ i) (hγ_lt : γ i < 1)
    (hη_pos : 0 < η i)
    (hη_low : ρ i * p i / (γ i * p i - (1 + σ i) * (1 - γ i)) < η i) :
    0 < rcogBlockPsi p η γ ρ σ i := by
  have hden_pos : 0 < 1 + σ i + p i := by linarith
  have hγ_pos : 0 < γ i := lt_trans (div_pos (by linarith) hden_pos) hγ_low
  have hgap : 0 < γ i * p i - (1 + σ i) * (1 - γ i) := by
    have hmul : 1 + σ i < γ i * (1 + σ i + p i) := (div_lt_iff₀ hden_pos).mp hγ_low
    linarith
  have hbrack : 0 < η i - ρ i / γ i - η i * (1 + σ i) * (1 - γ i) / (γ i * p i) := by
    have hmul : ρ i * p i < η i * (γ i * p i - (1 + σ i) * (1 - γ i)) :=
      (div_lt_iff₀ hgap).mp hη_low
    have hrew : η i - ρ i / γ i - η i * (1 + σ i) * (1 - γ i) / (γ i * p i) =
        (η i * (γ i * p i - (1 + σ i) * (1 - γ i)) - ρ i * p i) / (γ i * p i) := by
      field_simp [hγ_pos.ne', hp.ne']; ring
    rw [hrew]; exact div_pos (sub_pos.mpr hmul) (mul_pos hγ_pos hp)
  rw [rcogBlockPsi_def]
  have h1m : 0 < 1 - γ i := sub_pos.mpr hγ_lt
  exact mul_pos (by positivity) hbrack

/-- Minimum block descent weight $\psi_{\min} = \min_{i \in \iota} \psi_i$. -/
@[expose] noncomputable def rcogBlockPsiMin [Fintype ι] [Nonempty ι] (p η γ ρ σ : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (rcogBlockPsi p η γ ρ σ)

/-- Definitional equality for `rcogBlockPsiMin`. -/
theorem rcogBlockPsiMin_def [Fintype ι] [Nonempty ι] (p η γ ρ σ : ι → ℝ) :
    rcogBlockPsiMin p η γ ρ σ = Finset.univ.inf' Finset.univ_nonempty (rcogBlockPsi p η γ ρ σ) :=
  rfl

/-- `rcogBlockPsiMin` is bounded above by every block descent weight `rcogBlockPsi ... i`. -/
theorem rcogBlockPsiMin_le [Fintype ι] [Nonempty ι] (p η γ ρ σ : ι → ℝ) (i : ι) :
    rcogBlockPsiMin p η γ ρ σ ≤ rcogBlockPsi p η γ ρ σ i :=
  Finset.inf'_le (rcogBlockPsi p η γ ρ σ) (Finset.mem_univ i)

/-- `rcogBlockPsiMin` is strictly positive whenever every block descent weight is positive. -/
theorem rcogBlockPsiMin_pos [Fintype ι] [Nonempty ι] {p η γ ρ σ : ι → ℝ}
    (hψ : ∀ i, 0 < rcogBlockPsi p η γ ρ σ i) :
    0 < rcogBlockPsiMin p η γ ρ σ := by
  rw [rcogBlockPsiMin_def, Finset.lt_inf'_iff]; exact fun i _ ↦ hψ i

end BlockPsi

section BlockDeterministicDescent

private lemma rcogBlock_first_term_identity {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (η γ : ℝ) (xStar x gx gxPrev : V) :
    ‖x + (γ * η) • gx - xStar‖ ^ 2 -
        2 * η * ⟪x + (γ * η) • gx - xStar, gx - γ • gxPrev⟫_ℝ =
      ‖x + (γ * η) • gxPrev - xStar‖ ^ 2 -
        2 * η * (1 - γ) * ⟪gx, x - xStar⟫_ℝ -
        2 * γ * η ^ 2 * (1 - γ) * ‖gx‖ ^ 2 -
        γ ^ 2 * η ^ 2 * ‖gx - gxPrev‖ ^ 2 := by
  have h := rcog_first_term_identity 1 η (γ * η) xStar x gx gxPrev
  have hsmul : η • gx - (γ * η) • gxPrev = η • (gx - γ • gxPrev) := by
    rw [smul_sub, smul_smul, mul_comm]
  rw [one_mul, hsmul, real_inner_smul_right] at h
  linarith

variable {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- **Pre-Lipschitz deterministic one-step block-dependent RCOG inequality**: averaging
`rcogBlockPotential` over one block update `rcogBlockStep` weighted by `p` under
`IsWeightedWeakMinty` and `IsBlockLipschitz` (using blockwise weak Minty via
`IsWeightedWeakMinty.blockwise_of_isBlockLipschitz`) yields the exact quadratic error and
block-weighted descent terms before applying the Lipschitz step bound. -/
theorem rcogBlock_one_step_sum_le_preLipschitz
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ ρ : ι → ℝ} {xStar : PiLp 2 E}
    (hxStar : G xStar = 0) (hLip : IsBlockLipschitz G L) (hWM : IsWeightedWeakMinty G xStar ρ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hη : ∀ i, 0 < η i) (hγ_pos : ∀ i, 0 < γ i) (hγ_lt : ∀ i, γ i < 1)
    (x xPrev : PiLp 2 E) :
    ∑ i, p i * rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ x xPrev i) x ≤
      ‖x + blockScale (fun i ↦ γ i * η i) (G xPrev) - xStar‖ ^ 2 +
        ∑ i, (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 -
        ∑ i, rcogBlockPsi p η γ ρ σ i * ‖G x i‖ ^ 2 := by
  let u : PiLp 2 E := x + blockScale (fun i ↦ γ i * η i) (G x) - xStar
  let d : ι → PiLp 2 E := fun i ↦ blockProj i (G x) - γ i • blockProj i (G xPrev)
  have hd_eq : ∀ i, d i = blockProj i (G x - γ i • G xPrev) := fun i ↦ by
    simp only [d, blockProj_sub, blockProj_smul]
  have hterm : ∀ i,
      p i * rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ x xPrev i) x =
        p i * ‖u‖ ^ 2 - 2 * η i * ⟪u i, G x i - γ i • G xPrev i⟫_ℝ +
          (η i ^ 2 * (1 + σ i) / p i) * ‖G x i - γ i • G xPrev i‖ ^ 2 := by
    intro i
    have h1 : rcogBlockStep G p η γ x xPrev i + blockScale (fun j ↦ γ j * η j) (G x) - xStar =
        u - (η i / p i) • d i := by rw [rcogBlockStep_def]; simp only [u, d]; abel
    have hnorm_d : ‖d i‖ ^ 2 = ‖G x i - γ i • G xPrev i‖ ^ 2 := by
      rw [hd_eq, norm_blockProj_sq]; simp only [PiLp.sub_apply, PiLp.smul_apply]
    have hinner_d : ⟪u, d i⟫_ℝ = ⟪u i, G x i - γ i • G xPrev i⟫_ℝ := by
      rw [hd_eq, inner_blockProj_right]; simp only [PiLp.sub_apply, PiLp.smul_apply]
    have hw : weightedNormSq σ (rcogBlockStep G p η γ x xPrev i - x) =
        (η i / p i) ^ 2 * (σ i * ‖G x i - γ i • G xPrev i‖ ^ 2) := by
      rw [rcogBlockStep_sub_self, ← neg_smul, weightedNormSq_smul, neg_sq, ← blockProj_smul,
        ← blockProj_sub, weightedNormSq_blockProj]
      simp only [PiLp.sub_apply, PiLp.smul_apply]
    rw [rcogBlockPotential_def, h1, hw, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right, hnorm_d, hinner_d]
    field_simp [(hp0 i).ne']
    ring
  have hsum_eq :
      ∑ i, p i * rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ x xPrev i) x =
        ∑ i, (‖u i‖ ^ 2 - 2 * η i * ⟪u i, G x i - γ i • G xPrev i⟫_ℝ +
          (η i ^ 2 * (1 + σ i) / p i) * ‖G x i - γ i • G xPrev i‖ ^ 2) := by
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1,
      one_mul, PiLp.norm_sq_eq_of_L2]
  have hcoord : ∀ i,
      ‖u i‖ ^ 2 - 2 * η i * ⟪u i, G x i - γ i • G xPrev i⟫_ℝ +
          (η i ^ 2 * (1 + σ i) / p i) * ‖G x i - γ i • G xPrev i‖ ^ 2 ≤
        ‖x i + (γ i * η i) • G xPrev i - xStar i‖ ^ 2 +
          (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 -
          rcogBlockPsi p η γ ρ σ i * ‖G x i‖ ^ 2 := by
    intro i
    have hui : u i = x i + (γ i * η i) • G x i - xStar i := by
      simp only [u, PiLp.sub_apply, PiLp.add_apply, blockScale_apply]
    have hid := rcogBlock_first_term_identity (η i) (γ i) (xStar i) (x i) (G x i) (G xPrev i)
    rw [← hui] at hid
    have h2η : 0 ≤ 2 * η i * (1 - γ i) :=
      mul_nonneg (mul_nonneg zero_le_two (hη i).le) (sub_nonneg.mpr (hγ_lt i).le)
    have hwm_bound : -(2 * η i * (1 - γ i) * ⟪G x i, x i - xStar i⟫_ℝ) ≤
        2 * η i * (1 - γ i) * ρ i * ‖G x i‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_left (hWM.blockwise_of_isBlockLipschitz hLip hxStar x i) h2η
      linarith
    have hyoung : ‖G x i - γ i • G xPrev i‖ ^ 2 ≤
        2 * γ i ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (1 - γ i) ^ 2 * ‖G x i‖ ^ 2 := by
      have hsplit : G x i - γ i • G xPrev i =
          γ i • (G x i - G xPrev i) + (1 - γ i) • G x i := by
        rw [smul_sub, sub_smul, one_smul]; abel
      rw [hsplit]
      calc ‖γ i • (G x i - G xPrev i) + (1 - γ i) • G x i‖ ^ 2
          ≤ 2 * ‖γ i • (G x i - G xPrev i)‖ ^ 2 + 2 * ‖(1 - γ i) • G x i‖ ^ 2 :=
            norm_add_sq_le_two_mul _ _
        _ = 2 * γ i ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (1 - γ i) ^ 2 * ‖G x i‖ ^ 2 := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
              sq_abs, sq_abs]; ring
    have hyoung_mul := mul_le_mul_of_nonneg_left hyoung
      (div_nonneg (mul_nonneg (sq_nonneg (η i)) (show 0 ≤ 1 + σ i by linarith [hσ i])) (hp0 i).le)
    have halg_diff :
        (η i ^ 2 * (1 + σ i) / p i) * (2 * γ i ^ 2 * ‖G x i - G xPrev i‖ ^ 2) -
            γ i ^ 2 * η i ^ 2 * ‖G x i - G xPrev i‖ ^ 2 =
          (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 := by
      field_simp [(hp0 i).ne']; ring
    have halg_psi :
        2 * η i * (1 - γ i) * ρ i * ‖G x i‖ ^ 2 - 2 * γ i * η i ^ 2 * (1 - γ i) * ‖G x i‖ ^ 2 +
            (η i ^ 2 * (1 + σ i) / p i) * (2 * (1 - γ i) ^ 2 * ‖G x i‖ ^ 2) =
          -(rcogBlockPsi p η γ ρ σ i * ‖G x i‖ ^ 2) := by
      rw [rcogBlockPsi_eq_expanded (hγ_pos i).ne' (hp0 i).ne']
      field_simp [(hp0 i).ne']; ring
    linarith [hid, hwm_bound, hyoung_mul, halg_diff, halg_psi,
      show (η i ^ 2 * (1 + σ i) / p i) *
          (2 * γ i ^ 2 * ‖G x i - G xPrev i‖ ^ 2 + 2 * (1 - γ i) ^ 2 * ‖G x i‖ ^ 2) =
          (η i ^ 2 * (1 + σ i) / p i) * (2 * γ i ^ 2 * ‖G x i - G xPrev i‖ ^ 2) +
          (η i ^ 2 * (1 + σ i) / p i) * (2 * (1 - γ i) ^ 2 * ‖G x i‖ ^ 2) by ring]
  have hnorm_prev : ‖x + blockScale (fun i ↦ γ i * η i) (G xPrev) - xStar‖ ^ 2 =
      ∑ i, ‖x i + (γ i * η i) • G xPrev i - xStar i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [PiLp.sub_apply, PiLp.add_apply, blockScale_apply]
  rw [hsum_eq, hnorm_prev, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ ↦ hcoord i

/-- **Block-Lipschitz deterministic one-step block-dependent RCOG descent**: specializing
`rcogBlock_one_step_sum_le_preLipschitz` under the stepsize condition
$L_i^2 \gamma_i^2 \eta_i^2 (2 - p_i + 2\sigma_i) \le p_i \sigma_i$. -/
theorem rcogBlock_one_step_sum_descent
    {G : PiLp 2 E → PiLp 2 E} {p L σ η γ ρ : ι → ℝ} {xStar : PiLp 2 E}
    (hxStar : G xStar = 0) (hLip : IsBlockLipschitz G L) (hWM : IsWeightedWeakMinty G xStar ρ)
    (hp0 : ∀ i, 0 < p i) (hp1 : ∑ i, p i = 1) (hσ : ∀ i, 0 ≤ σ i)
    (hη : ∀ i, 0 < η i) (hγ_pos : ∀ i, 0 < γ i) (hγ_lt : ∀ i, γ i < 1)
    (hparam : ∀ i, L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) ≤ p i * σ i)
    (x xPrev : PiLp 2 E) :
    ∑ i, p i * rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ x xPrev i) x ≤
      rcogBlockPotential G η γ σ xStar x xPrev -
        ∑ i, rcogBlockPsi p η γ ρ σ i * ‖G x i‖ ^ 2 := by
  have hpre := rcogBlock_one_step_sum_le_preLipschitz hxStar hLip hWM hp0 hp1 hσ hη hγ_pos
    hγ_lt x xPrev
  have hlip_sum :
      ∑ i, (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2 ≤
        weightedNormSq σ (x - xPrev) := by
    rw [weightedNormSq_def]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpi_le : p i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ (hp0 j).le) (Finset.mem_univ i)).trans_eq hp1
    have hfac_nonneg : 0 ≤ γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i :=
      div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith [hσ i]))
        (hp0 i).le
    have hsq : ‖G x i - G xPrev i‖ ^ 2 ≤ L i ^ 2 * ‖x i - xPrev i‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hLip x xPrev i) 2
    have hdiv : L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i ≤ σ i :=
      (div_le_iff₀ (hp0 i)).mpr (by linarith [hparam i])
    calc (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖G x i - G xPrev i‖ ^ 2
        ≤ (γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * (L i ^ 2 * ‖x i - xPrev i‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hfac_nonneg
      _ = (L i ^ 2 * γ i ^ 2 * η i ^ 2 * (2 - p i + 2 * σ i) / p i) * ‖x i - xPrev i‖ ^ 2 := by
          ring
      _ ≤ σ i * ‖x i - xPrev i‖ ^ 2 := mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
      _ = σ i * ‖(x - xPrev) i‖ ^ 2 := by simp only [PiLp.sub_apply]
  rw [rcogBlockPotential_def]
  linarith

/-- Conditional expectation identity for the block-dependent RCOG Lyapunov potential at step
`k + 1`. -/
theorem rcogBlock_condExp_potential_eq_sum
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {μ : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
    {ℱ : MeasureTheory.Filtration ℕ mΩ}
    (G : PiLp 2 E → PiLp 2 E) {p : ι → ℝ} (η γ σ : ι → ℝ) {iSeq : ℕ → Ω → ι}
    (xStar x₀ : PiLp 2 E) (hsamp : IsBlockSampling p iSeq ℱ μ) (k : ℕ) :
    μ[fun ω' ↦ rcogBlockPotential G η γ σ xStar
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
        (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1)) | ℱ k] =ᵐ[μ]
      fun ω' ↦ ∑ i, p i * rcogBlockPotential G η γ σ xStar
        (rcogBlockStep G p η γ (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)
          (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k) i)
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) := by
  obtain ⟨f, hf⟩ := exists_hist_rcogBlockPair G p η γ x₀ iSeq k
  let F : (Fin k → ι) → ι → ℝ :=
    fun v i ↦ rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ (f v).1 (f v).2 i) (f v).1
  have h1 : ∀ ω', rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k = (f (histMap iSeq k ω')).1 :=
    fun ω' ↦ by rw [rcogBlockSeq_def, hf]
  have h2 : ∀ ω', rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k = (f (histMap iSeq k ω')).2 :=
    fun ω' ↦ by rw [rcogBlockPrev_def, hf]
  have hL : (fun ω' ↦ rcogBlockPotential G η γ σ xStar
      (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))
      (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') (k + 1))) =
      fun ω' ↦ F (histMap iSeq k ω') (iSeq k ω') := by
    ext ω'; simp only [F, rcogBlockSeq_succ_eq_rcogBlockStep, rcogBlockPrev_succ, h1, h2]
  have hR : (fun ω' ↦ ∑ i, p i * F (histMap iSeq k ω') i) = fun ω' ↦ ∑ i, p i *
      rcogBlockPotential G η γ σ xStar (rcogBlockStep G p η γ
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k)
        (rcogBlockPrev G p η γ x₀ (fun j ↦ iSeq j ω') k) i)
        (rcogBlockSeq G p η γ x₀ (fun j ↦ iSeq j ω') k) := by
    ext ω'; simp only [F, h1, h2]
  rw [hL, ← hR]; exact hsamp.condExp_step_eq_sum k F

end BlockDeterministicDescent

end Papers.arxiv_2301_03113

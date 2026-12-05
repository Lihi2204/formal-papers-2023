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

public import Papers.arxiv_2309_01795.Lemmas
public import Papers.arxiv_2309_01795.Drift

/-!
# Linear Convergence of Composite Federated Learning

Step-size regime, one-step Lyapunov contraction,
Theorem 3.7, and Corollary 3.8 from
Jiaojiao Zhang, Jiang Hu, and Mikael Johansson,
*Composite federated learning with heterogeneous data*, `arXiv:2309.01795v1`.

## Main declarations

* `Papers.arxiv_2309_01795.StepSizeChoice`: step-size regime `\label{eq:stepsize}`
  ($\tilde{\eta} = \eta \eta_g \tau \le \mu / (150 L^2)$ and $\eta_g = \sqrt{n}$).
* `Papers.arxiv_2309_01795.expectLyapunovOmega`: expected Lyapunov potential
  $\mathbb{E}[\Omega^{r+1}]$.
* `Papers.arxiv_2309_01795.lyapunov_one_step_contraction`: one-step Lyapunov contraction
  `\label{eqn:Lypnv}` under bounded subgradients (`BoundedSubgradRegularizer B_g g`).
* `Papers.arxiv_2309_01795.compositeFL_linear_convergence`: **Theorem 3.7**,
  linear convergence of $\mathbb{E}[\Omega^{R+1}]$ to a variance-and-subgradient neighborhood.
* `Papers.arxiv_2309_01795.lyapunov_one_step_contraction_indicator` and
  `Papers.arxiv_2309_01795.compositeFL_linear_convergence_indicator`:
  **Corollary 3.8**, eliminating the $B_g^2$ neighborhood term when
  $g = I_{\mathcal{C}}$ and $\nabla f(x^\star) = 0$ (`Assumption 3.4`).

## Source correspondence

* Section 3: `StepSizeChoice`.
* Section 3, Appendix: `expectLyapunovOmega`, `lyapunov_one_step_contraction`,
  `compositeFL_linear_convergence`.
* Section 3, Appendix Proof of Corollary 3.8: `lyapunov_one_step_contraction_indicator`,
  `compositeFL_linear_convergence_indicator`.

## Formalization Notes

See `README.md#formalization-notes` regarding the second branch of Assumption 3.2 and the
constant $B_g$ in Theorem 3.7.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory MeasureTheory

namespace Papers.arxiv_2309_01795

section StepSizeRegime

/-- **Step-size condition (`\label{eq:stepsize}`, Eq. `(7)`)**:
$\tilde{\eta} := \eta \eta_g \tau \le \frac{\mu}{150 L^2}$ and $\eta_g = \sqrt{n}$, with
$\eta > 0$ and $\eta_g > 0$. -/
def StepSizeChoice (μ L : ℝ) (η η_g : ℝ≥0) (τ n : ℕ) : Prop :=
  0 < η ∧ 0 < η_g ∧ tEta (η : ℝ) (η_g : ℝ) τ ≤ μ / (150 * L ^ 2) ∧ (η_g : ℝ) = Real.sqrt (n : ℝ)

/-- Defining formula for `StepSizeChoice`. -/
theorem stepSizeChoice_def (μ L : ℝ) (η η_g : ℝ≥0) (τ n : ℕ) :
    StepSizeChoice μ L η η_g τ n =
      (0 < η ∧ 0 < η_g ∧ tEta (η : ℝ) (η_g : ℝ) τ ≤ μ / (150 * L ^ 2) ∧
        (η_g : ℝ) = Real.sqrt (n : ℝ)) := rfl

/-- Logical equivalence characterizing `StepSizeChoice`. -/
@[simp]
theorem stepSizeChoice_iff {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ} :
    StepSizeChoice μ L η η_g τ n ↔
      0 < η ∧ 0 < η_g ∧ tEta (η : ℝ) (η_g : ℝ) τ ≤ μ / (150 * L ^ 2) ∧
        (η_g : ℝ) = Real.sqrt (n : ℝ) := Iff.rfl

private lemma stepSizeChoice_tEta_pos {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ} [NeZero τ]
    (hstep : StepSizeChoice μ L η η_g τ n) :
    0 < tEta (η : ℝ) (η_g : ℝ) τ :=
  NNReal.coe_pos.2 (tEtaNNReal_pos hstep.1 hstep.2.1 τ)

private lemma stepSizeChoice_eta_g_sq {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    (hstep : StepSizeChoice μ L η η_g τ n) :
    (η_g : ℝ) ^ 2 = (n : ℝ) := by
  rw [hstep.2.2.2, Real.sq_sqrt (Nat.cast_nonneg n)]

private lemma stepSizeChoice_eta_g_ge_one {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ} [NeZero n]
    (hstep : StepSizeChoice μ L η η_g τ n) :
    1 ≤ (η_g : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  rw [hstep.2.2.2, ← Real.sqrt_one]
  exact Real.sqrt_le_sqrt hn1

private lemma stepSizeChoice_tEta_mul_L_le {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    tEta (η : ℝ) (η_g : ℝ) τ * L ≤ (150 : ℝ)⁻¹ := by
  have h1 := mul_le_mul_of_nonneg_right hstep.2.2.1 hL.le
  have h2 : μ / (150 * L ^ 2) * L = (μ / L) * (150 : ℝ)⁻¹ := by
    field_simp [hL.ne']
  have h3 : μ / L ≤ 1 := (div_le_one hL).2 hμL
  have h4 : (μ / L) * (150 : ℝ)⁻¹ ≤ 1 * (150 : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  linarith

private lemma stepSizeChoice_tEta_L_sq_div_mu_le {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    (hμ : 0 < μ) (hL : 0 < L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ ≤ (150 : ℝ)⁻¹ := by
  have h1 := mul_le_mul_of_nonneg_right hstep.2.2.1 (div_nonneg (sq_nonneg L) hμ.le)
  have h2 : μ / (150 * L ^ 2) * (L ^ 2 / μ) = (150 : ℝ)⁻¹ := by
    field_simp [hμ.ne', hL.ne']
  have h3 : tEta (η : ℝ) (η_g : ℝ) τ * (L ^ 2 / μ) =
      tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ := by ring
  linarith

private lemma stepSizeChoice_eta_le_four_sqrt_two {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    [NeZero τ] [NeZero n] (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    (η : ℝ) ≤ (4 * Real.sqrt 2 * L * (τ : ℝ))⁻¹ := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hstep.1
  have hηg_ge1 : 1 ≤ (η_g : ℝ) := stepSizeChoice_eta_g_ge_one hstep
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have htL := stepSizeChoice_tEta_mul_L_le hμ hL hμL hstep
  have h1 : (η : ℝ) * (τ : ℝ) * L ≤ tEta (η : ℝ) (η_g : ℝ) τ * L := by
    rw [tEta_def]
    have hm := mul_le_mul_of_nonneg_left hηg_ge1 hη_pos.le
    rw [mul_one] at hm
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hτ_pos.le) hL.le
  have h2 : 4 * Real.sqrt 2 ≤ 150 := by
    have hsq : (4 * Real.sqrt 2) ^ 2 ≤ 150 ^ 2 := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc (4 * Real.sqrt 2) ^ 2 = 16 * Real.sqrt 2 ^ 2 := by ring
        _ = 32 := by rw [hsq2]; norm_num
        _ ≤ 150 ^ 2 := by norm_num
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).1 hsq
  have h3 : (η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ)) ≤ 1 := by
    have ha : (η : ℝ) * (4 * Real.sqrt 2 * L * (τ : ℝ)) =
        (4 * Real.sqrt 2) * ((η : ℝ) * (τ : ℝ) * L) := by ring
    rw [ha]
    calc (4 * Real.sqrt 2) * ((η : ℝ) * (τ : ℝ) * L)
        ≤ 150 * ((η : ℝ) * (τ : ℝ) * L) :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ 150 * (tEta (η : ℝ) (η_g : ℝ) τ * L) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ ≤ 150 * (150 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left htL (by norm_num)
      _ = 1 := by norm_num
  have hmul_inv := mul_le_mul_of_nonneg_right h3
    (inv_nonneg.2 (by positivity : (0 : ℝ) ≤ 4 * Real.sqrt 2 * L * (τ : ℝ)))
  rw [mul_inv_cancel_right₀ (by positivity : (4 * Real.sqrt 2 * L * (τ : ℝ)) ≠ 0)] at hmul_inv
  linarith

private lemma stepSizeChoice_eta_le_four {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    [NeZero τ] [NeZero n] (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    (η : ℝ) ≤ (4 * L * (τ : ℝ))⁻¹ := by
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have h := stepSizeChoice_eta_le_four_sqrt_two hμ hL hμL hstep
  have hle : 4 * L * (τ : ℝ) ≤ 4 * Real.sqrt 2 * L * (τ : ℝ) := by
    have hsq : 1 ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : (0 : ℝ) ≤ 4 * L * (τ : ℝ))
    linarith
  exact h.trans (inv_anti₀ (by positivity) hle)

private lemma stepSizeChoice_contraction_nonneg {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    0 ≤ 1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 := by
  have htL := stepSizeChoice_tEta_mul_L_le hμ hL hμL hstep
  have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by
    rw [tEta_def]; positivity
  nlinarith

private lemma stepSizeChoice_contraction_lt_one {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ} [NeZero τ]
    (hμ : 0 < μ) (hstep : StepSizeChoice μ L η η_g τ n) :
    1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 < 1 := by
  have ht := stepSizeChoice_tEta_pos hstep
  linarith [mul_pos hμ ht]

private lemma stepSizeChoice_drift_coeff_le {μ L : ℝ} {η η_g : ℝ≥0} {τ n : ℕ} [NeZero n]
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n) :
    4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 +
      (4 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 +
        2 * tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ) ≤ 308 / 22500 := by
  have hηg_ge1 : 1 ≤ (η_g : ℝ) := stepSizeChoice_eta_g_ge_one hstep
  have htL := stepSizeChoice_tEta_mul_L_le hμ hL hμL hstep
  have htL2 := stepSizeChoice_tEta_L_sq_div_mu_le hμ hL hstep
  norm_num at htL2
  have htL_sq : tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 ≤ 1 / 22500 := by
    have heq : tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 = (tEta (η : ℝ) (η_g : ℝ) τ * L) ^ 2 := by
      ring
    have hnn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ * L := by
      rw [tEta_def]; positivity
    have hp := pow_le_pow_left₀ hnn htL 2
    norm_num at hp
    rwa [heq]
  have heta_tau_le : (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤
      tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 := by
    have hsq : 1 ≤ (η_g : ℝ) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg ((η : ℝ) * (τ : ℝ) * L))
    have heq : (η_g : ℝ) ^ 2 * ((η : ℝ) * (τ : ℝ) * L) ^ 2 =
        tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 := by
      rw [tEta_def]; ring
    linarith
  have hsum : 4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 +
      (4 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 +
        2 * tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ) =
      4 * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) +
      4 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2) +
      2 * (tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ) := by ring
  rw [hsum]
  linarith

end StepSizeRegime

section ConvergenceTheorems

variable {Ω H : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {n : ℕ}

/-- Expected Lyapunov potential $\mathbb{E}[\Omega^{r+1}]$. -/
def expectLyapunovOmega (P : Measure Ω) (grad : Fin n → H → H) (g : H → EReal)
    (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H) (G : Ω → ℕ → ℕ → Fin n → H → H)
    (xStar : H) (r : ℕ) : ℝ :=
  ∫ ω, lyapunovOmega grad g η η_g τ (x₀ ω) (G ω) xStar r ∂P

omit [CompleteSpace H] in
/-- Defining formula for `expectLyapunovOmega`. -/
theorem expectLyapunovOmega_def (P : Measure Ω) (grad : Fin n → H → H) (g : H → EReal)
    (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H) (G : Ω → ℕ → ℕ → Fin n → H → H)
    (xStar : H) (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar r =
      ∫ ω, lyapunovOmega grad g η η_g τ (x₀ ω) (G ω) xStar r ∂P := rfl

omit [CompleteSpace H] in
theorem expectLyapunovOmega_nonneg (P : Measure Ω) (grad : Fin n → H → H) (g : H → EReal)
    (η η_g : ℝ≥0) (τ : ℕ) (x₀ : Ω → H) (G : Ω → ℕ → ℕ → Fin n → H → H)
    (xStar : H) (r : ℕ) :
    0 ≤ expectLyapunovOmega P grad g η η_g τ x₀ G xStar r :=
  integral_nonneg fun ω ↦ lyapunovOmega_nonneg grad g η η_g τ (x₀ ω) (G ω) xStar r

private lemma expectLyapunovOmega_eq_add {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g) (τ : ℕ) [NeZero τ]
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (xStar : H) (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar r =
      ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar‖ ^ 2 ∂P +
      (n : ℝ)⁻¹ * ∫ ω, ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P := by
  have hmem := memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r
  have hu_int : Integrable (fun ω ↦
      ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar‖ ^ 2) P := by
    have hm : MemLp (fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar) 2 P :=
      hmem.2.2.1.sub (memLp_const xStar)
    simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hlam_int : Integrable (fun ω ↦ ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2) P := by
    classical
    have hper : ∀ i : Fin n, Integrable (fun ω ↦
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2) P := by
      intro i
      have hm : MemLp (fun ω ↦
          lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
            avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)) 2 P := by
        refine (hmem.2.2.2.2.2 i).sub ?_
        simp only [avgVec_def]
        have hsum : MemLp (fun ω ↦ ∑ j : Fin n,
            lambdaVec grad g η η_g τ (x₀ ω) (G ω) r j) 2 P := by
          have hind : ∀ s : Finset (Fin n),
              MemLp (fun ω ↦ ∑ j ∈ s, lambdaVec grad g η η_g τ (x₀ ω) (G ω) r j) 2 P := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | @insert a s ha ih =>
                have heq : (fun ω ↦ ∑ j ∈ insert a s, lambdaVec grad g η η_g τ (x₀ ω) (G ω) r j) =
                    fun ω ↦ lambdaVec grad g η η_g τ (x₀ ω) (G ω) r a +
                      ∑ j ∈ s, lambdaVec grad g η η_g τ (x₀ ω) (G ω) r j := by
                  ext ω; simp [Finset.sum_insert ha]
                rw [heq]
                exact (hmem.2.2.2.2.2 a).add ih
          exact hind Finset.univ
        exact hsum.const_smul ((n : ℝ)⁻¹)
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hind : ∀ s : Finset (Fin n), Integrable (fun ω ↦ ∑ i ∈ s,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2) P := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
          have heq : (fun ω ↦ ∑ i ∈ insert a s,
              ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
                avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2) =
              fun ω ↦ ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r a -
                avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 +
              ∑ i ∈ s, ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
                avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 := by
            ext ω; simp [Finset.sum_insert ha]
          rw [heq]
          exact (hper a).add ih
    exact hind Finset.univ
  unfold expectLyapunovOmega
  simp only [lyapunovOmega_def]
  rw [integral_add hu_int (hlam_int.const_mul _), integral_const_mul]

omit [CompleteSpace H] in
private lemma lyapunovOmega_eq_zero_of_subsingleton [Subsingleton H]
    (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ)
    (x₀ : H) (G : ℕ → ℕ → Fin n → H → H) (xStar : H) (r : ℕ) :
    lyapunovOmega grad g η η_g τ x₀ G xStar r = 0 := by
  rw [lyapunovOmega_def]
  have h1 : preProxGlobal g η η_g τ x₀ G r - xStar = 0 :=
    sub_eq_zero.2 (Subsingleton.elim _ _)
  have h2 : ∀ i : Fin n,
      lambdaVec grad g η η_g τ x₀ G r i - avgVec (lambdaVec grad g η η_g τ x₀ G r) = 0 :=
    fun _ ↦ sub_eq_zero.2 (Subsingleton.elim _ _)
  simp [h1, h2]

omit [CompleteSpace H] in
private lemma expectLyapunovOmega_eq_zero_of_subsingleton [Subsingleton H]
    (P : Measure Ω) (grad : Fin n → H → H) (g : H → EReal) (η η_g : ℝ≥0) (τ : ℕ)
    (x₀ : Ω → H) (G : Ω → ℕ → ℕ → Fin n → H → H) (xStar : H) (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar r = 0 := by
  unfold expectLyapunovOmega
  simp [lyapunovOmega_eq_zero_of_subsingleton]

omit [CompleteSpace H] in
private lemma norm_add_sq_le_two_mul_vec (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_add_sq_real a b
  have h2 : 0 ≤ ‖a - b‖ ^ 2 := sq_nonneg _
  have h3 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
  linarith

private lemma linear_recurrence_bound {V : ℕ → ℝ} {ρ c : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hc0 : 0 ≤ c)
    (hrec : ∀ r : ℕ, V (r + 1) ≤ ρ * V r + c) (R : ℕ) :
    V R ≤ ρ ^ R * V 0 + c / (1 - ρ) := by
  have h1mρ : 0 < 1 - ρ := sub_pos.2 hρ1
  induction R with
  | zero =>
      simp only [pow_zero, one_mul]
      have hdiv : 0 ≤ c / (1 - ρ) := div_nonneg hc0 h1mρ.le
      linarith
  | succ R ih =>
      have hstep := hrec R
      have hmul := mul_le_mul_of_nonneg_left ih hρ0
      have halg : ρ * (ρ ^ R * V 0 + c / (1 - ρ)) + c ≤
          ρ ^ (R + 1) * V 0 + c / (1 - ρ) := by
        have hdiff : (ρ ^ (R + 1) * V 0 + c / (1 - ρ)) -
            (ρ * (ρ ^ R * V 0 + c / (1 - ρ)) + c) = 0 := by
          rw [pow_succ']
          field_simp [h1mρ.ne']
          ring
        linarith
      linarith

/-- Expected squared gradient bound $\mathbb{E}[\|\nabla f(u^r)\|^2] \le
2 L^2 \mathbb{E}[\|u^r - x^\star\|^2] + 2 B_{\mathrm{opt}}$. -/
private lemma expect_norm_avgGrad_sq_le [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L B_opt : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hopt_grad : ‖avgGrad grad xStar‖ ^ 2 ≤ B_opt)
    (r : ℕ) :
    ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P ≤
      2 * L ^ 2 * ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar‖ ^ 2 ∂P +
      2 * B_opt := by
  have hL_nn : 0 ≤ L := hf.2.1.le
  obtain ⟨u_r, hu_r_def⟩ : ∃ u_r : Ω → H,
      u_r = fun ω ↦ preProxGlobal g η η_g τ (x₀ ω) (G ω) r := ⟨_, rfl⟩
  have hf_sm := avgObj_hasLipschitzGrad hf
  have hmem : MemLp u_r 2 P := by
    rw [hu_r_def]
    exact (memLp_iterates hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r).2.2.1
  have hmeas : StronglyMeasurable[ℱ r 0] u_r := by
    rw [hu_r_def]
    exact (stronglyMeasurable_iterates hψ hconv hlsc hη hηg τ hsg r).2.2.1
  have hpt_g : ∀ ω : Ω,
      ‖avgGrad grad (u_r ω)‖ ^ 2 ≤
        2 * L ^ 2 * ‖u_r ω - xStar‖ ^ 2 + 2 * B_opt := by
    intro ω
    have hdec : avgGrad grad (u_r ω) =
        (avgGrad grad (u_r ω) - avgGrad grad xStar) + avgGrad grad xStar := by abel
    have h2 := norm_add_sq_le_two_mul_vec (H := H)
      (avgGrad grad (u_r ω) - avgGrad grad xStar) (avgGrad grad xStar)
    rw [← hdec] at h2
    have hlip := hf_sm.lipschitz (u_r ω) xStar
    have hlip_sq : ‖avgGrad grad (u_r ω) - avgGrad grad xStar‖ ^ 2 ≤
        L ^ 2 * ‖u_r ω - xStar‖ ^ 2 := by
      calc ‖avgGrad grad (u_r ω) - avgGrad grad xStar‖ ^ 2
          ≤ (L * ‖u_r ω - xStar‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = L ^ 2 * ‖u_r ω - xStar‖ ^ 2 := by ring
    calc ‖avgGrad grad (u_r ω)‖ ^ 2
        ≤ 2 * ‖avgGrad grad (u_r ω) - avgGrad grad xStar‖ ^ 2 +
          2 * ‖avgGrad grad xStar‖ ^ 2 := h2
      _ ≤ 2 * (L ^ 2 * ‖u_r ω - xStar‖ ^ 2) + 2 * B_opt :=
          add_le_add (mul_le_mul_of_nonneg_left hlip_sq (by norm_num))
            (mul_le_mul_of_nonneg_left hopt_grad (by norm_num))
      _ = 2 * L ^ 2 * ‖u_r ω - xStar‖ ^ 2 + 2 * B_opt := by ring
  have hu_int : Integrable (fun ω ↦ ‖u_r ω - xStar‖ ^ 2) P := by
    have hm : MemLp (fun ω ↦ u_r ω - xStar) 2 P := hmem.sub (memLp_const xStar)
    have hi := hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hfun : (fun ω ↦ ‖u_r ω - xStar‖ ^ ENNReal.toReal 2) = (fun ω ↦ ‖u_r ω - xStar‖ ^ 2) :=
      funext fun ω ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rwa [hfun] at hi
  have hg_int : Integrable (fun ω ↦ ‖avgGrad grad (u_r ω)‖ ^ 2) P := by
    have hm : MemLp (fun ω ↦ avgGrad grad (u_r ω)) 2 P := by
      refine MemLp.mono' ((hmem.norm.const_mul L).add (memLp_const ‖avgGrad grad 0‖))
        ((hf_sm.continuous_grad.comp_stronglyMeasurable
          (hmeas.mono (hsg.le_ambient r 0))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      have hd := hf_sm.lipschitz (u_r ω) 0
      rw [sub_zero] at hd
      have htri : ‖avgGrad grad (u_r ω)‖ ≤
          ‖avgGrad grad (u_r ω) - avgGrad grad 0‖ + ‖avgGrad grad 0‖ := by
        rw [add_comm]; exact norm_le_insert' _ _
      exact htri.trans (add_le_add_left hd _)
    have hi := hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hfun : (fun ω ↦ ‖avgGrad grad (u_r ω)‖ ^ ENNReal.toReal 2) =
        (fun ω ↦ ‖avgGrad grad (u_r ω)‖ ^ 2) :=
      funext fun ω ↦ by simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rwa [hfun] at hi
  have hmono := integral_mono hg_int
    ((hu_int.const_mul (2 * L ^ 2)).add (integrable_const (2 * B_opt))) hpt_g
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hu_int.const_mul _) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, one_smul] at hmono
  have heq_g : ∫ ω, ‖avgGrad grad (u_r ω)‖ ^ 2 ∂P =
      ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P := by
    rw [hu_r_def]
  have heq_u : ∫ ω, ‖u_r ω - xStar‖ ^ 2 ∂P =
      ∫ ω, ‖preProxGlobal g η η_g τ (x₀ ω) (G ω) r - xStar‖ ^ 2 ∂P := by
    rw [hu_r_def]
  rwa [heq_g, heq_u] at hmono

/-- Pure-scalar algebraic combination of Lemmas 3.4, 3.5, and 3.6. -/
private lemma contraction_scalar_combine [NeZero n] {μ L B_step B_opt σ : ℝ} {b : ℕ}
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ]
    (hμ_pos : 0 < μ) (hL_pos : 0 < L) (hμL : μ ≤ L)
    (hstep : StepSizeChoice μ L η η_g τ n)
    (hB_step_nn : 0 ≤ B_step) (hσ_nn : 0 ≤ σ ^ 2 / (b : ℝ))
    {E_u1 E_u0 E_du E_lam1 E_lam0 E_grad0 D : ℝ}
    (hE_du_nn : 0 ≤ E_du) (hE_lam0_nn : 0 ≤ E_lam0)
    (hE_grad0_nn : 0 ≤ E_grad0) (hE_u0_nn : 0 ≤ E_u0)
    (hlem34 : E_lam1 - 2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * E_du ≤
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 * D +
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ)))
    (hlem35 : E_u1 -
      2 * tEta (η : ℝ) (η_g : ℝ) τ * (L / 2 - (4 * tEta (η : ℝ) (η_g : ℝ) τ)⁻¹) * E_du ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 2) * E_u0 +
      4 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ * (σ ^ 2 / (b : ℝ)) +
      (4 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * L ^ 2 + 2 * tEta (η : ℝ) (η_g : ℝ) τ * L ^ 2 / μ) *
        ((n : ℝ) * (τ : ℝ))⁻¹ * D)
    (hdrift : D ≤
      2 * (32 * (τ : ℝ) * E_lam0 +
        32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * E_grad0 +
        8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ))) +
      2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_step))
    (hgrad_bound : E_grad0 ≤ 2 * L ^ 2 * E_u0 + 2 * B_opt) :
    E_u1 + (n : ℝ)⁻¹ * E_lam1 ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) * (E_u0 + (n : ℝ)⁻¹ * E_lam0) +
      10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
      2 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_opt +
      (16 : ℝ)⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_step := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  have hnt_pos : 0 < (n : ℝ) * (τ : ℝ) := mul_pos hn_pos hτ_pos
  have hηg_sq : (η_g : ℝ) ^ 2 = (n : ℝ) := stepSizeChoice_eta_g_sq hstep
  have htL := stepSizeChoice_tEta_mul_L_le hμ_pos hL_pos hμL hstep
  have hCD := stepSizeChoice_drift_coeff_le hμ_pos hL_pos hμL hstep
  set te := tEta (η : ℝ) (η_g : ℝ) τ
  have hte_pos : 0 < te := stepSizeChoice_tEta_pos hstep
  have hte_ne : te ≠ 0 := hte_pos.ne'
  have hte_ratio : (te / (η_g : ℝ)) ^ 2 = te ^ 2 / (n : ℝ) := by
    calc (te / (η_g : ℝ)) ^ 2 = te ^ 2 / (η_g : ℝ) ^ 2 := by ring
      _ = te ^ 2 / (n : ℝ) := by rw [hηg_sq]
  have heta_tau_sq : (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 = te ^ 2 / (n : ℝ) := by
    have h1 : (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (η_g : ℝ) ^ 2 = te ^ 2 := by
      simp only [te, tEta_def]; ring
    rw [hηg_sq] at h1
    field_simp [hn_pos.ne']
    linarith
  have heta_tau : (η : ℝ) ^ 2 * (τ : ℝ) = te ^ 2 / ((n : ℝ) * (τ : ℝ)) := by
    calc (η : ℝ) ^ 2 * (τ : ℝ) = ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * (τ : ℝ)⁻¹ := by
          field_simp [hτ_pos.ne']
      _ = (te ^ 2 / (n : ℝ)) * (τ : ℝ)⁻¹ := by rw [heta_tau_sq]
      _ = te ^ 2 / ((n : ℝ) * (τ : ℝ)) := by field_simp [hn_pos.ne', hτ_pos.ne']
  have h34_scaled : (n : ℝ)⁻¹ * E_lam1 -
      2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * E_du ≤
      (4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * (((n : ℝ) * (τ : ℝ))⁻¹ * D) +
      4 * (η : ℝ) ^ 2 * (τ : ℝ) * (σ ^ 2 / (b : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hlem34 (inv_nonneg.2 hn_pos.le)
    have hl : (n : ℝ)⁻¹ * (E_lam1 - 2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * (n : ℝ) * E_du) =
        (n : ℝ)⁻¹ * E_lam1 - 2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 * E_du := by
      field_simp [hn_pos.ne']
    have hr : (n : ℝ)⁻¹ * (4 * (η : ℝ) ^ 2 * (τ : ℝ) * L ^ 2 * D +
        4 * (η : ℝ) ^ 2 * (τ : ℝ) * (n : ℝ) * (σ ^ 2 / (b : ℝ))) =
        (4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * (((n : ℝ) * (τ : ℝ))⁻¹ * D) +
        4 * (η : ℝ) ^ 2 * (τ : ℝ) * (σ ^ 2 / (b : ℝ)) := by
      field_simp [hn_pos.ne', hτ_pos.ne']
    rwa [hl, hr] at hm
  have hdu_coeff_neg : 2 * te * (L / 2 - (4 * te)⁻¹) +
      2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 ≤ 0 := by
    have hsub : 2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 =
        2 * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * L ^ 2 := by ring
    rw [hsub, heta_tau_sq]
    have h1 : 2 * te * (L / 2 - (4 * te)⁻¹) = te * L - (2 : ℝ)⁻¹ := by
      field_simp [hte_ne]; ring
    have h2 : 2 * (te ^ 2 / (n : ℝ)) * L ^ 2 ≤ 2 * (te * L) ^ 2 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
      have hdiv : te ^ 2 / (n : ℝ) ≤ te ^ 2 := div_le_self (sq_nonneg te) hn1
      nlinarith [sq_nonneg L]
    have h3 : (te * L) ^ 2 ≤ ((150 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ (by positivity) htL 2
    linarith
  set CD := 4 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2 +
    (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ)
  have hCD_nn : 0 ≤ CD := by positivity
  have hsum_34_35 : E_u1 + (n : ℝ)⁻¹ * E_lam1 ≤
      (1 - μ * te / 2) * E_u0 +
      CD * (((n : ℝ) * (τ : ℝ))⁻¹ * D) +
      (4 * (η : ℝ) ^ 2 * (τ : ℝ) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹) *
        (σ ^ 2 / (b : ℝ)) := by
    have hdrop : (2 * te * (L / 2 - (4 * te)⁻¹) +
        2 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * L ^ 2) * E_du ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hdu_coeff_neg hE_du_nn
    have hassoc : (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) *
        ((n : ℝ) * (τ : ℝ))⁻¹ * D =
        (4 * te ^ 2 * L ^ 2 + 2 * te * L ^ 2 / μ) * (((n : ℝ) * (τ : ℝ))⁻¹ * D) := by ring
    linarith
  have hD_avg : ((n : ℝ) * (τ : ℝ))⁻¹ * D ≤
      64 * ((n : ℝ)⁻¹ * E_lam0) +
      64 * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * E_grad0 +
      16 * ((η : ℝ) ^ 2 * (τ : ℝ)) * (σ ^ 2 / (b : ℝ)) +
      2 * (te / (η_g : ℝ)) ^ 2 * B_step := by
    have hm := mul_le_mul_of_nonneg_left hdrift (inv_nonneg.2 hnt_pos.le)
    have hr : ((n : ℝ) * (τ : ℝ))⁻¹ *
        (2 * (32 * (τ : ℝ) * E_lam0 +
          32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) * E_grad0 +
          8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ))) +
        2 * ((n : ℝ) * (τ : ℝ) * (te / (η_g : ℝ)) ^ 2 * B_step)) =
        64 * ((n : ℝ)⁻¹ * E_lam0) +
        64 * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * E_grad0 +
        16 * ((η : ℝ) ^ 2 * (τ : ℝ)) * (σ ^ 2 / (b : ℝ)) +
        2 * (te / (η_g : ℝ)) ^ 2 * B_step := by
      field_simp [hn_pos.ne', hτ_pos.ne']
      ring
    rwa [hr] at hm
  have hCD_D : CD * (((n : ℝ) * (τ : ℝ))⁻¹ * D) ≤
      (1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) +
      (te ^ 2 / (n : ℝ)) * E_grad0 +
      (te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) +
      (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step := by
    have h1 := mul_le_mul_of_nonneg_left hD_avg hCD_nn
    have h64CD_one : 64 * CD ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hCD (by norm_num : (0 : ℝ) ≤ 64)
      linarith
    have h64CD_contr : 64 * CD ≤ 1 - μ * te / 3 := by
      have hmu_te : μ * te ≤ (150 : ℝ)⁻¹ := by
        have hm := mul_le_mul_of_nonneg_right hμL hte_pos.le
        have hcomm : L * te = te * L := mul_comm L te
        linarith
      have h64 := mul_le_mul_of_nonneg_left hCD (by norm_num : (0 : ℝ) ≤ 64)
      linarith
    have ht1 : CD * (64 * ((n : ℝ)⁻¹ * E_lam0)) ≤
        (1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) := by
      have heq : CD * (64 * ((n : ℝ)⁻¹ * E_lam0)) = (64 * CD) * ((n : ℝ)⁻¹ * E_lam0) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right h64CD_contr
        (mul_nonneg (inv_nonneg.2 hn_pos.le) hE_lam0_nn)
    have ht2 : CD * (64 * ((η : ℝ) ^ 2 * (τ : ℝ) ^ 2) * E_grad0) ≤
        (te ^ 2 / (n : ℝ)) * E_grad0 := by
      rw [heta_tau_sq]
      have heq : CD * (64 * (te ^ 2 / (n : ℝ)) * E_grad0) =
          (64 * CD) * ((te ^ 2 / (n : ℝ)) * E_grad0) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right h64CD_one
        (mul_nonneg (div_nonneg (sq_nonneg te) hn_pos.le) hE_grad0_nn)
      linarith
    have ht3 : CD * (16 * ((η : ℝ) ^ 2 * (τ : ℝ)) * (σ ^ 2 / (b : ℝ))) ≤
        (te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) := by
      rw [heta_tau]
      have h16CD : 16 * CD ≤ 1 := by linarith
      have heq : CD * (16 * (te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ))) =
          (16 * CD) * ((te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ))) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right h16CD
        (mul_nonneg (div_nonneg (sq_nonneg te) hnt_pos.le) hσ_nn)
      linarith
    have ht4 : CD * (2 * (te / (η_g : ℝ)) ^ 2 * B_step) ≤
        (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step := by
      rw [hte_ratio]
      have h2CD : 2 * CD ≤ (16 : ℝ)⁻¹ := by linarith
      have heq : CD * (2 * (te ^ 2 / (n : ℝ)) * B_step) =
          (2 * CD) * ((te ^ 2 / (n : ℝ)) * B_step) := by ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_right h2CD
        (mul_nonneg (div_nonneg (sq_nonneg te) hn_pos.le) hB_step_nn)
      linarith
    linarith
  have hgrad_scaled : (te ^ 2 / (n : ℝ)) * E_grad0 ≤
      (2 * te ^ 2 * L ^ 2 / (n : ℝ)) * E_u0 + 2 * (te ^ 2 / (n : ℝ)) * B_opt := by
    have hm := mul_le_mul_of_nonneg_left hgrad_bound (div_nonneg (sq_nonneg te) hn_pos.le)
    have hr : (te ^ 2 / (n : ℝ)) * (2 * L ^ 2 * E_u0 + 2 * B_opt) =
        (2 * te ^ 2 * L ^ 2 / (n : ℝ)) * E_u0 + 2 * (te ^ 2 / (n : ℝ)) * B_opt := by ring
    rwa [hr] at hm
  have hu0_coeff : 1 - μ * te / 2 + 2 * te ^ 2 * L ^ 2 / (n : ℝ) ≤
      1 - μ * te / 3 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
    have hdiv : 2 * te ^ 2 * L ^ 2 / (n : ℝ) ≤ 2 * te ^ 2 * L ^ 2 :=
      div_le_self (by positivity) hn1
    have hstep_le : te * L ^ 2 ≤ μ / 150 := by
      have h := mul_le_mul_of_nonneg_right hstep.2.2.1 (sq_nonneg L)
      have heq : μ / (150 * L ^ 2) * L ^ 2 = μ / 150 := by field_simp [hL_pos.ne']
      rwa [heq] at h
    have hquad : 2 * te ^ 2 * L ^ 2 ≤ 2 * te * (μ / 150) := by
      have heq : 2 * te ^ 2 * L ^ 2 = 2 * te * (te * L ^ 2) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hstep_le (mul_nonneg (by norm_num) hte_pos.le)
    have h75 : 2 * te * (μ / 150) ≤ μ * te / 6 := by
      have hpos : 0 ≤ μ * te := mul_nonneg hμ_pos.le hte_pos.le
      have heq1 : 2 * te * (μ / 150) = (2 / 150 : ℝ) * (μ * te) := by ring
      have heq2 : μ * te / 6 = (1 / 6 : ℝ) * (μ * te) := by ring
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_right (by norm_num) hpos
    have hsub : 1 - μ * te / 2 + μ * te / 6 = 1 - μ * te / 3 := by ring
    calc 1 - μ * te / 2 + 2 * te ^ 2 * L ^ 2 / (n : ℝ)
        ≤ 1 - μ * te / 2 + 2 * te ^ 2 * L ^ 2 := add_le_add_right hdiv _
      _ ≤ 1 - μ * te / 2 + 2 * te * (μ / 150) := add_le_add_right hquad _
      _ ≤ 1 - μ * te / 2 + μ * te / 6 := add_le_add_right h75 _
      _ = 1 - μ * te / 3 := hsub
  have hnoise_coeff : 4 * (η : ℝ) ^ 2 * (τ : ℝ) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ +
      te ^ 2 / ((n : ℝ) * (τ : ℝ)) ≤
      10 * te ^ 2 / ((n : ℝ) * (τ : ℝ)) := by
    have h4 : 4 * (η : ℝ) ^ 2 * (τ : ℝ) = 4 * ((η : ℝ) ^ 2 * (τ : ℝ)) := by ring
    rw [h4, heta_tau]
    have heq : 4 * (te ^ 2 / ((n : ℝ) * (τ : ℝ))) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ +
        te ^ 2 / ((n : ℝ) * (τ : ℝ)) = 9 * (te ^ 2 / ((n : ℝ) * (τ : ℝ))) := by ring
    have h10 : 10 * te ^ 2 / ((n : ℝ) * (τ : ℝ)) = 10 * (te ^ 2 / ((n : ℝ) * (τ : ℝ))) := by ring
    rw [heq, h10]
    have hnn : 0 ≤ te ^ 2 / ((n : ℝ) * (τ : ℝ)) := div_nonneg (sq_nonneg te) hnt_pos.le
    exact mul_le_mul_of_nonneg_right (by norm_num) hnn
  have hCD_D2 : CD * (((n : ℝ) * (τ : ℝ))⁻¹ * D) ≤
      (1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) +
      ((2 * te ^ 2 * L ^ 2 / (n : ℝ)) * E_u0 + 2 * (te ^ 2 / (n : ℝ)) * B_opt) +
      (te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) +
      (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step :=
    hCD_D.trans (add_le_add_left (add_le_add_left (add_le_add_right hgrad_scaled _) _) _)
  calc E_u1 + (n : ℝ)⁻¹ * E_lam1
      ≤ (1 - μ * te / 2) * E_u0 +
        CD * (((n : ℝ) * (τ : ℝ))⁻¹ * D) +
        (4 * (η : ℝ) ^ 2 * (τ : ℝ) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹) *
          (σ ^ 2 / (b : ℝ)) := hsum_34_35
    _ ≤ (1 - μ * te / 2) * E_u0 +
        ((1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) +
          ((2 * te ^ 2 * L ^ 2 / (n : ℝ)) * E_u0 + 2 * (te ^ 2 / (n : ℝ)) * B_opt) +
          (te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) +
          (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step) +
        (4 * (η : ℝ) ^ 2 * (τ : ℝ) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹) *
          (σ ^ 2 / (b : ℝ)) :=
        add_le_add_left (add_le_add_right hCD_D2 _) _
    _ = (1 - μ * te / 2 + 2 * te ^ 2 * L ^ 2 / (n : ℝ)) * E_u0 +
        (1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) +
        (4 * (η : ℝ) ^ 2 * (τ : ℝ) + 4 * te ^ 2 * ((n : ℝ) * (τ : ℝ))⁻¹ +
          te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) +
        2 * (te ^ 2 / (n : ℝ)) * B_opt +
        (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step := by ring
    _ ≤ (1 - μ * te / 3) * E_u0 +
        (1 - μ * te / 3) * ((n : ℝ)⁻¹ * E_lam0) +
        (10 * te ^ 2 / ((n : ℝ) * (τ : ℝ))) * (σ ^ 2 / (b : ℝ)) +
        2 * (te ^ 2 / (n : ℝ)) * B_opt +
        (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step :=
        add_le_add_left (add_le_add_left (add_le_add
          (add_le_add_left (mul_le_mul_of_nonneg_right hu0_coeff hE_u0_nn) _)
          (mul_le_mul_of_nonneg_right hnoise_coeff hσ_nn)) _) _
    _ = (1 - μ * te / 3) * (E_u0 + (n : ℝ)⁻¹ * E_lam0) +
        10 * te ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
        2 * (te ^ 2 / (n : ℝ)) * B_opt +
        (16 : ℝ)⁻¹ * (te ^ 2 / (n : ℝ)) * B_step := by ring

/-- Shared combination step for Theorem 3.7 and Corollary 3.8
(`\label{eq:Lambda-34-IC}` + `\label{eq:x-x*-35-IC}`). -/
private theorem lyapunov_one_step_contraction_core [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L B_step B_opt : ℝ}
    {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad)
    (hψ : VariationalAnalysis.IsProperPotential g) (hconv : Convex ℝ {q : H × ℝ | g q.1 ≤ q.2})
    (hlsc : LowerSemicontinuous g) {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ]
    (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (hB_step_nn : 0 ≤ B_step) (_hB_opt_nn : 0 ≤ B_opt)
    (hopt_grad : ‖avgGrad grad xStar‖ ^ 2 ≤ B_opt)
    (hdrift_bound : ∀ r : ℕ,
      ∑ i : Fin n, ∑ t ∈ Finset.range τ,
        ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      2 * (32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
        ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
          avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
        ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
      8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ))) +
      2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_step))
    (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar (r + 1) ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar r +
      10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
      2 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_opt +
      (16 : ℝ)⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_step := by
  have hη : 0 < η := hstep.1
  have hηg : 0 < η_g := hstep.2.1
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  have hσ_nn : 0 ≤ σ ^ 2 / (b : ℝ) := by positivity
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · simp only [expectLyapunovOmega_eq_zero_of_subsingleton, mul_zero, zero_add]
    have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by rw [tEta_def]; positivity
    positivity
  · have hμL : μ ≤ L := mu_le_L hf
    have hlem34 := expect_lambda_diff_sq_sub_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ r
    have hlem35 := expect_preProx_sub_opt_sq_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
      hxStar_top hmin r
    dsimp only at hlem35
    have hswap : ∑ t ∈ Finset.range τ, ∑ i : Fin n,
          ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P =
        ∑ i : Fin n, ∑ t ∈ Finset.range τ,
          ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P := Finset.sum_comm
    rw [hswap] at hlem34
    have hgrad_bound := expect_norm_avgGrad_sq_le hf hψ hconv hlsc hη hηg τ hsg hmem_x₀
      hopt_grad r
    have hlyap1 := expectLyapunovOmega_eq_add hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ xStar (r + 1)
    have hlyap0 := expectLyapunovOmega_eq_add hf hψ hconv hlsc hη hηg τ hsg hmem_x₀ xStar r
    rw [hlyap1, hlyap0]
    exact contraction_scalar_combine hμ_pos hL_pos hμL hstep hB_step_nn hσ_nn
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      (integral_nonneg fun _ ↦ sq_nonneg _)
      hlem34 hlem35 (hdrift_bound r) hgrad_bound

private lemma sum_zSeq_dist_sq_le_of_bounded [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L B_g : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    {g : H → EReal} (hf : LocalSmoothStrongConvex μ L f grad)
    (hg : BoundedSubgradRegularizer B_g g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (hη_bound : (η : ℝ) ≤ (4 * Real.sqrt 2 * L * (τ : ℝ))⁻¹)
    (r : ℕ) :
    ∑ i : Fin n, ∑ t ∈ Finset.range τ,
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
    2 * (32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
    32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
      ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
    8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ))) +
    2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * (2 * B_g ^ 2)) := by
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hηg
  have hBg_nn : 0 ≤ B_g := hg.1
  have hmem := memLp_iterates hf hg.2.1 hg.2.2.1 hg.2.2.2.1 hη hηg τ hsg hmem_x₀ r
  have hpt : ∀ (i : Fin n) (t : ℕ) (ω : Ω), t < τ →
      ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ≤
        2 * ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 +
        2 * ((tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2) := by
    intro i t ω ht
    have hdisp : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i‖ ≤
        (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) * B_g := by
      cases t with
      | zero =>
          simp only [zSeq_zero, zHatSeq_zero, sub_self, norm_zero]
          rw [tEta_def]
          positivity
      | succ t' =>
          have hb := norm_proximalOp_sub_le hg (localStepNNReal_pos hη t')
            (zHatSeq g η η_g τ (x₀ ω) (G ω) r (t' + 1) i)
          rw [coe_localStepNNReal] at hb
          have ht_le : ((t' + 1 : ℕ) : ℝ) ≤ (τ : ℝ) := by exact_mod_cast Nat.le_of_lt ht
          have hstep_le : ((t' + 1 : ℝ)) * (η : ℝ) ≤ tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ) := by
            rw [tEta_def]
            have hcast : ((t' + 1 : ℕ) : ℝ) = (t' + 1 : ℝ) := by push_cast; ring
            rw [← hcast]
            have hmul := mul_le_mul_of_nonneg_right ht_le hη_pos.le
            have heq : (τ : ℝ) * (η : ℝ) = (η : ℝ) * (η_g : ℝ) * (τ : ℝ) / (η_g : ℝ) := by
              field_simp [hηg_pos.ne']
            rwa [heq] at hmul
          have h_eq : zSeq g η η_g τ (x₀ ω) (G ω) r (t' + 1) i =
              VariationalAnalysis.proximalOp g (localStepNNReal η t')
                (zHatSeq g η η_g τ (x₀ ω) (G ω) r (t' + 1) i) := rfl
          rw [h_eq]
          exact hb.trans (mul_le_mul_of_nonneg_right hstep_le hBg_nn)
    have hdec : zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r =
        (zSeq g η η_g τ (x₀ ω) (G ω) r t i - zHatSeq g η η_g τ (x₀ ω) (G ω) r t i) +
        (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r) := by abel
    have h2 := norm_add_sq_le_two_mul_vec
      (zSeq g η η_g τ (x₀ ω) (G ω) r t i - zHatSeq g η η_g τ (x₀ ω) (G ω) r t i)
      (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r)
    rw [← hdec] at h2
    have hsq : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i‖ ^ 2 ≤
        (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2 := by
      have hr : ((tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) * B_g) ^ 2 =
          (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2 := by ring
      nlinarith [norm_nonneg (zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        zHatSeq g η η_g τ (x₀ ω) (G ω) r t i)]
    linarith
  have hint_pt : ∀ (i : Fin n) (t : ℕ), t < τ →
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      2 * ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P +
      2 * ((tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2) := by
    intro i t ht
    have hz_int : Integrable (fun ω ↦
        ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) P := by
      have hm := (hmem.2.2.2.2.1 t i).sub hmem.2.2.1
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hzHat_int : Integrable (fun ω ↦
        ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) P := by
      have hm := (hmem.2.2.2.1 t i).sub hmem.2.2.1
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hm := integral_mono hz_int
      ((hzHat_int.const_mul 2).add
        (integrable_const (2 * ((tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2))))
      (fun ω ↦ hpt i t ω ht)
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (hzHat_int.const_mul 2) (integrable_const _), integral_const_mul,
      integral_const] at hm
    simpa using hm
  have hsum_all : ∑ i : Fin n, ∑ t ∈ Finset.range τ,
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      2 * ∑ i : Fin n, ∑ t ∈ Finset.range τ,
        ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P +
      2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2) := by
    calc ∑ i : Fin n, ∑ t ∈ Finset.range τ,
          ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P
        ≤ ∑ i : Fin n, ∑ t ∈ Finset.range τ,
            (2 * ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
              preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P +
            2 * ((tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t ht ↦
            hint_pt i t (Finset.mem_range.1 ht)
      _ = 2 * ∑ i : Fin n, ∑ t ∈ Finset.range τ,
            ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
              preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P +
          2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * B_g ^ 2) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
          ring
  have hd := expect_local_drift_sum_sq_le hf hg hη hηg τ hsg hmem_x₀ hη_bound r
  rw [Finset.sum_comm] at hd
  have hm := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
  linarith

private lemma sum_zSeq_dist_sq_le_of_indicator [NeZero n] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H}
    {C : Set H} {g : H → EReal} (hf : LocalSmoothStrongConvex μ L f grad)
    (hg : IndicatorConvexRegularizer C g) {η η_g : ℝ≥0} (hη : 0 < η) (hηg : 0 < η_g)
    (τ : ℕ) [NeZero τ] {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H}
    {G : Ω → ℕ → ℕ → Fin n → H → H} {σ : ℝ} {b : ℕ}
    (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) (hη_bound : (η : ℝ) ≤ (4 * L * (τ : ℝ))⁻¹)
    (r : ℕ) :
    ∑ i : Fin n, ∑ t ∈ Finset.range τ,
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
    2 * (32 * (τ : ℝ) * ∫ ω, ∑ i : Fin n,
      ‖lambdaVec grad g η η_g τ (x₀ ω) (G ω) r i -
        avgVec (lambdaVec grad g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
    32 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 3 * (n : ℝ) *
      ∫ ω, ‖avgGrad grad (preProxGlobal g η η_g τ (x₀ ω) (G ω) r)‖ ^ 2 ∂P +
    8 * (η : ℝ) ^ 2 * (τ : ℝ) ^ 2 * (n : ℝ) * (σ ^ 2 / (b : ℝ))) +
    2 * ((n : ℝ) * (τ : ℝ) * (tEta (η : ℝ) (η_g : ℝ) τ / (η_g : ℝ)) ^ 2 * 0) := by
  have hmem := memLp_iterates hf hg.isProperPotential hg.convex_epigraph hg.lowerSemicontinuous
    hη hηg τ hsg hmem_x₀ r
  have hpt : ∀ (i : Fin n) (t : ℕ) (ω : Ω),
      ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ≤
        ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 := by
    intro i t ω
    have hnonexp : ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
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
    nlinarith [norm_nonneg (zSeq g η η_g τ (x₀ ω) (G ω) r t i -
      preProxGlobal g η η_g τ (x₀ ω) (G ω) r),
      norm_nonneg (zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r)]
  have hint_pt : ∀ (i : Fin n) (t : ℕ),
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P := by
    intro i t
    have hz_int : Integrable (fun ω ↦
        ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i - preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) P := by
      have hm := (hmem.2.2.2.2.1 t i).sub hmem.2.2.1
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    have hzHat_int : Integrable (fun ω ↦
        ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2) P := by
      have hm := (hmem.2.2.2.1 t i).sub hmem.2.2.1
      simpa [Real.rpow_two] using hm.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
    exact integral_mono hz_int hzHat_int (hpt i t)
  have hsum_nn : 0 ≤ ∑ i : Fin n, ∑ t ∈ Finset.range τ,
      ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hsum_le : ∑ i : Fin n, ∑ t ∈ Finset.range τ,
      ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
        preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
      2 * ∑ i : Fin n, ∑ t ∈ Finset.range τ,
        ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
          preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P := by
    have h1 : ∑ i : Fin n, ∑ t ∈ Finset.range τ,
          ∫ ω, ‖zSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P ≤
        ∑ i : Fin n, ∑ t ∈ Finset.range τ,
          ∫ ω, ‖zHatSeq g η η_g τ (x₀ ω) (G ω) r t i -
            preProxGlobal g η η_g τ (x₀ ω) (G ω) r‖ ^ 2 ∂P :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hint_pt i t
    linarith
  have hd := expect_local_drift_sum_sq_le_of_indicator hf hg hη hηg τ hsg hmem_x₀ hη_bound r
  rw [Finset.sum_comm] at hd
  have hm := mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2)
  simp only [mul_zero, add_zero]
  linarith

/-- **One-step Lyapunov contraction (`\label{eqn:Lypnv}`, lines 867–876)**:
under Assumptions 3.1, 3.2 (bounded subgradient `B_g`), and 3.3, if
$\tilde{\eta} = \eta \eta_g \tau \le \mu / (150 L^2)$ and $\eta_g = \sqrt{n}$, then
$$\mathbb{E}[\Omega^{r+2}] \le \left(1 - \frac{\mu\tilde{\eta}}{3}\right)\mathbb{E}[\Omega^{r+1}] +
10\tilde{\eta}^2 \frac{\sigma^2}{n \tau b} + \frac{7\tilde{\eta}^2}{n} B_g^2.$$ -/
theorem lyapunov_one_step_contraction [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L B_g : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : BoundedSubgradRegularizer B_g g)
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ] (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar (r + 1) ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar r +
      10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
      7 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2 := by
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · simp only [expectLyapunovOmega_eq_zero_of_subsingleton, mul_zero, zero_add]
    have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by rw [tEta_def]; positivity
    positivity
  · have hμL : μ ≤ L := mu_le_L hf
    rcases hg with ⟨hBg_nn, hψ, hconv, hlsc, hsub_bound⟩
    have hg' : BoundedSubgradRegularizer B_g g := ⟨hBg_nn, hψ, hconv, hlsc, hsub_bound⟩
    have hopt_norm : ‖avgGrad grad xStar‖ ≤ B_g :=
      norm_avgGrad_le_of_isMin hf hg' hmin
    have hopt_sq : ‖avgGrad grad xStar‖ ^ 2 ≤ B_g ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hopt_norm 2
    have hcore := lyapunov_one_step_contraction_core hf hψ hconv hlsc hstep hsg hmem_x₀
      hxStar_top hmin (by positivity) (sq_nonneg B_g) hopt_sq
      (sum_zSeq_dist_sq_le_of_bounded hf hg' hstep.1 hstep.2.1 τ hsg hmem_x₀
        (stepSizeChoice_eta_le_four_sqrt_two hμ_pos hL_pos hμL hstep)) r
    have hBg_term : 2 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2 +
        (16 : ℝ)⁻¹ * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * (2 * B_g ^ 2) ≤
        7 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2 := by
      have hnn : 0 ≤ (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2 := by
        have := hn_pos.le
        positivity
      linarith
    linarith

/-- **Theorem 3.7 (`\label{thm: g}`, Eq. `(8)`)**:
under Assumptions 3.1, 3.2 (bounded subgradient `B_g`), and 3.3, if
$\tilde{\eta} = \eta \eta_g \tau \le \mu / (150 L^2)$ and $\eta_g = \sqrt{n}$, then for every
$R \in \mathbb{N}$ (representing $R+1$ communication rounds, with index `0` corresponding to
$\Omega^1$ and index `R` corresponding to $\Omega^{R+1}$),
$$\mathbb{E}[\Omega^{R+1}] \le
\left(1 - \frac{\mu\tilde{\eta}}{3}\right)^R \mathbb{E}[\Omega^1] +
\frac{30\eta\eta_g}{\mu}\frac{\sigma^2}{nb} +
\frac{21\tau\eta\eta_g}{\mu n} B_g^2.$$ -/
theorem compositeFL_linear_convergence [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L B_g : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : BoundedSubgradRegularizer B_g g)
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ] (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (R : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar R ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) ^ R *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar 0 +
      (30 * (η : ℝ) * (η_g : ℝ) / μ) * (σ ^ 2 / ((n : ℝ) * (b : ℝ))) +
      (21 * (τ : ℝ) * (η : ℝ) * (η_g : ℝ) / (μ * (n : ℝ))) * B_g ^ 2 := by
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hstep.1
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hstep.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · simp only [expectLyapunovOmega_eq_zero_of_subsingleton, mul_zero, zero_add]
    positivity
  · have hμL : μ ≤ L := mu_le_L hf
    have hρ0 : 0 ≤ 1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 :=
      stepSizeChoice_contraction_nonneg hμ_pos hL_pos hμL hstep
    have hρ1 : 1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 < 1 :=
      stepSizeChoice_contraction_lt_one hμ_pos hstep
    have hc0 : 0 ≤ 10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
        7 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2 := by
      have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by rw [tEta_def]; positivity
      have hσ_nn : 0 ≤ σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ)) := by positivity
      have hn_nn : 0 ≤ (n : ℝ) := hn_pos.le
      positivity
    have hrec := linear_recurrence_bound (V := expectLyapunovOmega P grad g η η_g τ x₀ G xStar)
      hρ0 hρ1 hc0
      (fun r ↦ by
        have h := lyapunov_one_step_contraction hf hg hstep hsg hmem_x₀ hxStar_top hmin r
        linarith) R
    have hstat : (10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
        7 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * B_g ^ 2) /
        (1 - (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3)) =
        (30 * (η : ℝ) * (η_g : ℝ) / μ) * (σ ^ 2 / ((n : ℝ) * (b : ℝ))) +
        (21 * (τ : ℝ) * (η : ℝ) * (η_g : ℝ) / (μ * (n : ℝ))) * B_g ^ 2 := by
      rw [tEta_def]
      field_simp [hμ_pos.ne', hη_pos.ne', hηg_pos.ne', hn_pos.ne', hτ_pos.ne']
      ring
    linarith

/-- **One-step Lyapunov contraction for convex indicator regularizers (`\label{eq:Lambda-34-IC}`
and `\label{eq:x-x*-35-IC}`, lines 924–944)**:
when $g = I_{\mathcal{C}}$ for a nonempty closed convex set $\mathcal{C} \subseteq H$ and
$\nabla f(x^\star) = 0$ (`Assumption 3.4`), the $B_g^2$ residual vanishes. -/
theorem lyapunov_one_step_contraction_indicator [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {C : Set H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : IndicatorConvexRegularizer C g)
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ] (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (hopt : InteriorOptimalGradZero grad xStar) (r : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar (r + 1) ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar r +
      10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) := by
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · simp only [expectLyapunovOmega_eq_zero_of_subsingleton, mul_zero, zero_add]
    have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by rw [tEta_def]; positivity
    positivity
  · have hμL : μ ≤ L := mu_le_L hf
    have hopt_sq : ‖avgGrad grad xStar‖ ^ 2 ≤ 0 := by
      rw [hopt, norm_zero]
      norm_num
    have hcore := lyapunov_one_step_contraction_core hf hg.isProperPotential hg.convex_epigraph
      hg.lowerSemicontinuous hstep hsg hmem_x₀ hxStar_top hmin le_rfl le_rfl hopt_sq
      (sum_zSeq_dist_sq_le_of_indicator hf hg hstep.1 hstep.2.1 τ hsg hmem_x₀
        (stepSizeChoice_eta_le_four hμ_pos hL_pos hμL hstep)) r
    simp only [mul_zero, add_zero] at hcore
    exact hcore

/-- **Sharp convergence rate for convex indicator regularizers without interiority (`\label{thm: g}`
indicator branch)**: when $g = I_{\mathcal{C}}$ for a nonempty closed convex set
$\mathcal{C} \subseteq H$ without requiring $\nabla f(x^\star) = 0$ or a finite uniform bound on
$\partial I_{\mathcal{C}}$, $\mathbb{E}[\Omega^{R+1}]$ converges linearly to a neighborhood
governed solely by $\sigma^2/(nb)$ and $\|\nabla f(x^\star)\|^2$. -/
theorem compositeFL_linear_convergence_indicator_general [NeZero n]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {C : Set H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : IndicatorConvexRegularizer C g)
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ] (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (R : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar R ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) ^ R *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar 0 +
      (30 * (η : ℝ) * (η_g : ℝ) / μ) * (σ ^ 2 / ((n : ℝ) * (b : ℝ))) +
      (6 * (τ : ℝ) * (η : ℝ) * (η_g : ℝ) / (μ * (n : ℝ))) * ‖avgGrad grad xStar‖ ^ 2 := by
  have hμ_pos : 0 < μ := hf.1
  have hL_pos : 0 < L := hf.2.1
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hstep.1
  have hηg_pos : (0 : ℝ) < (η_g : ℝ) := NNReal.coe_pos.2 hstep.2.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne τ))
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · have h0R : expectLyapunovOmega P grad g η η_g τ x₀ G xStar R = 0 := by
      unfold expectLyapunovOmega
      simp [lyapunovOmega_eq_zero_of_subsingleton]
    have h00 : expectLyapunovOmega P grad g η η_g τ x₀ G xStar 0 = 0 := by
      unfold expectLyapunovOmega
      simp [lyapunovOmega_eq_zero_of_subsingleton]
    rw [h0R, h00, mul_zero, zero_add]
    positivity
  · have hμL : μ ≤ L := mu_le_L hf
    have hρ0 : 0 ≤ 1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 :=
      stepSizeChoice_contraction_nonneg hμ_pos hL_pos hμL hstep
    have hρ1 : 1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3 < 1 :=
      stepSizeChoice_contraction_lt_one hμ_pos hstep
    have hc0 : 0 ≤ 10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
        2 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * ‖avgGrad grad xStar‖ ^ 2 := by
      have ht_nn : 0 ≤ tEta (η : ℝ) (η_g : ℝ) τ := by rw [tEta_def]; positivity
      have hσ_nn : 0 ≤ σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ)) := by positivity
      have hn_nn : 0 ≤ (n : ℝ) := hn_pos.le
      positivity
    have hrec := linear_recurrence_bound (V := expectLyapunovOmega P grad g η η_g τ x₀ G xStar)
      hρ0 hρ1 hc0
      (fun r ↦ by
        have h := lyapunov_one_step_contraction_core hf hg.isProperPotential hg.convex_epigraph
          hg.lowerSemicontinuous hstep hsg hmem_x₀ hxStar_top hmin le_rfl (sq_nonneg _) le_rfl
          (sum_zSeq_dist_sq_le_of_indicator hf hg hstep.1 hstep.2.1 τ hsg hmem_x₀
            (stepSizeChoice_eta_le_four hμ_pos hL_pos hμL hstep)) r
        simp only [mul_zero, add_zero] at h
        linarith) R
    have hstat : (10 * tEta (η : ℝ) (η_g : ℝ) τ ^ 2 * (σ ^ 2 / ((n : ℝ) * (τ : ℝ) * (b : ℝ))) +
        2 * (tEta (η : ℝ) (η_g : ℝ) τ ^ 2 / (n : ℝ)) * ‖avgGrad grad xStar‖ ^ 2) /
        (1 - (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3)) =
        (30 * (η : ℝ) * (η_g : ℝ) / μ) * (σ ^ 2 / ((n : ℝ) * (b : ℝ))) +
        (6 * (τ : ℝ) * (η : ℝ) * (η_g : ℝ) / (μ * (n : ℝ))) * ‖avgGrad grad xStar‖ ^ 2 := by
      rw [tEta_def]
      field_simp [hμ_pos.ne', hη_pos.ne', hηg_pos.ne', hn_pos.ne', hτ_pos.ne']
      ring
    linarith

/-- **Corollary 3.8**:
under Assumptions 3.1, 3.2 (convex indicator regularizer $g = I_{\mathcal{C}}$), 3.3, and 3.4
($\nabla f(x^\star) = 0$), if $\tilde{\eta} = \eta \eta_g \tau \le \mu / (150 L^2)$ and
$\eta_g = \sqrt{n}$, then for every $R \in \mathbb{N}$,
$$\mathbb{E}[\Omega^{R+1}] \le
\left(1 - \frac{\mu\tilde{\eta}}{3}\right)^R \mathbb{E}[\Omega^1] +
\frac{30\eta\eta_g}{\mu}\frac{\sigma^2}{nb}.$$ -/
theorem compositeFL_linear_convergence_indicator [NeZero n] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ L : ℝ} {f : Fin n → H → ℝ} {grad : Fin n → H → H} {C : Set H} {g : H → EReal}
    (hf : LocalSmoothStrongConvex μ L f grad) (hg : IndicatorConvexRegularizer C g)
    {η η_g : ℝ≥0} {τ : ℕ} [NeZero τ] (hstep : StepSizeChoice μ L η η_g τ n)
    {ℱ : ℕ → ℕ → MeasurableSpace Ω} {x₀ : Ω → H} {G : Ω → ℕ → ℕ → Fin n → H → H}
    {σ : ℝ} {b : ℕ} (hsg : FilteredStochasticGradients P ℱ grad g η η_g τ x₀ G σ b)
    (hmem_x₀ : MemLp x₀ 2 P) {xStar : H} (hxStar_top : g xStar ≠ ⊤)
    (hmin : ∀ z : H,
      TauCeti.erealCompositeObj (avgObj f) g xStar ≤ TauCeti.erealCompositeObj (avgObj f) g z)
    (hopt : InteriorOptimalGradZero grad xStar) (R : ℕ) :
    expectLyapunovOmega P grad g η η_g τ x₀ G xStar R ≤
      (1 - μ * tEta (η : ℝ) (η_g : ℝ) τ / 3) ^ R *
        expectLyapunovOmega P grad g η η_g τ x₀ G xStar 0 +
      (30 * (η : ℝ) * (η_g : ℝ) / μ) * (σ ^ 2 / ((n : ℝ) * (b : ℝ))) := by
  have hgen := compositeFL_linear_convergence_indicator_general hf hg hstep hsg hmem_x₀
    hxStar_top hmin R
  rw [hopt, norm_zero] at hgen
  simpa using hgen

end ConvergenceTheorems

end Papers.arxiv_2309_01795

end

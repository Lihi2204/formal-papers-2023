module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zifan Wang, Yulong Gao, Siyi Wang, Michael
   M. Zavlanos, Alessandro Abate, Karl H. Johansson, "Policy Evaluation in Distributional LQR",
   arXiv:2303.13657, https://arxiv.org/abs/2303.13657. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13657.TailBounds
public import Mathlib.Probability.CDF

/-!
# Theorem 2: Return CDF Approximation Bounds and Pointwise Convergence

This module completes the core distribution convergence results of Section 3.2 (`3_Main.tex`,
Theorem 2 and Eqs. (9)–(15)) of Z. Wang, Y. Gao, S. Wang, M. M. Zavlanos, A. Abate, and
K. H. Johansson, *Policy Evaluation in Distributional LQR* (`arXiv:2303.13657v1`):

1. **Combined $O(\gamma^N)$ $L^1$ tail bound (`3_Main.tex`, lines 133–171)**:
   - `tailL1BoundConst`, `approxBoundConst`, `integral_abs_returnTail_le`,
   - `returnExact_ae_eq_returnApprox_add_returnTail`, `integrable_returnExact`,
     `tendsto_integral_abs_returnTail_zero`.
2. **Cumulative distribution functions (`3_Main.tex`, Section 3.2)**:
   - `returnExactCDF` ($F^K_x$) and `returnApproxCDF` ($F^K_{x,N}$), defined via
     `ProbabilityTheory.cdf` of the pushforward laws of $G^K(x)$ and $G^K_N(x)$.
3. **CDF approximation bounds and pointwise convergence in distribution (`3_Main.tex`, Theorem 2)**:
   - `cdf_sub_cdf_add_eq_integral_of_indepFun` (Eq. (11)),
   - `abs_cdf_add_sub_cdf_le_of_indepFun` and `iSup_abs_cdf_add_sub_cdf_le_of_indepFun`
     (Eq. (12)),
   - `theorem2_cdf_approx_bound_of_indepFun` and `theorem2_iSup_cdf_approx_bound_of_indepFun`
     (Eq. (10)),
   - `cdf_add_sandwich_of_pos`, `abs_cdf_add_sub_cdf_le_two_mul_sqrt`,
     `iSup_abs_cdf_add_sub_cdf_le_two_mul_sqrt`, `theorem2_cdf_approx_bound_sqrt`, and
     `theorem2_iSup_cdf_approx_bound_sqrt` (unconditional Kolmogorov smoothing bounds requiring no
     independence between $G^K_N(x)$ and $Y_N$),
   - `tendsto_returnApproxCDF_of_continuousAt` (pointwise convergence in distribution at every
     continuity point of $F^K_x$).
-/

public section

namespace Papers.arxiv_2303_13657

open Matrix MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n]
variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. Combined $O(\gamma^N)$ $L^1$ Tail Bound and Almost-Sure Decomposition -/

section CombinedTailBound

variable [DecidableEq n]

/-- The prefactor constant
$$B(P, \gamma, \rho_K, \sigma_0, \mu_0, x) =
  \|P\|_2 \sigma_0^2 \frac{\gamma}{1 - \gamma}
  + 2 \mu_0 \|P\|_2 \|x\|_2 \frac{\gamma}{1 - \gamma \rho_K}
  + 2 \mu_0^2 \|P\|_2 \frac{\gamma \rho_K}{(1 - \gamma)(1 - \rho_K)}$$
bounding $\gamma^{-N} \mathbb{E}|Y_N|$ in Theorem 2 (`3_Main.tex`, lines 168–170). -/
noncomputable def tailL1BoundConst (P : Matrix n n ℝ) (γ ρ_K σ₀ μ₀ : ℝ) (x : n → ℝ) : ℝ :=
  ‖P‖ * σ₀ ^ 2 * (γ / (1 - γ)) +
    2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ / (1 - γ * ρ_K)) +
    2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K)))

theorem tailL1BoundConst_def (P : Matrix n n ℝ) (γ ρ_K σ₀ μ₀ : ℝ) (x : n → ℝ) :
    tailL1BoundConst P γ ρ_K σ₀ μ₀ x =
      ‖P‖ * σ₀ ^ 2 * (γ / (1 - γ)) +
        2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ / (1 - γ * ρ_K)) +
        2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K))) := by
  rfl

/-- For a positive-semidefinite matrix $P$ on a nonempty state index type `n`, `tailL1BoundConst`
coincides with the $\lambda_{\max}(P)$ formula in `3_Main.tex`, lines 168–169. -/
theorem tailL1BoundConst_eq_eigenvalues₀_zero [Nonempty n] {P : Matrix n n ℝ}
    (hP : P.PosSemidef) (γ ρ_K σ₀ μ₀ : ℝ) (x : n → ℝ) :
    tailL1BoundConst P γ ρ_K σ₀ μ₀ x =
      hP.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ * σ₀ ^ 2 * (γ / (1 - γ)) +
        2 * μ₀ * ‖P‖ * ‖WithLp.toLp 2 x‖ * (γ / (1 - γ * ρ_K)) +
        2 * μ₀ ^ 2 * ‖P‖ * (γ * ρ_K / ((1 - γ) * (1 - ρ_K))) := by
  rw [tailL1BoundConst_def, hP.l2_opNorm_eq_eigenvalues₀_zero]

theorem tailL1BoundConst_nonneg (P : Matrix n n ℝ) {γ ρ_K σ₀ μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ0 : 0 ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (x : n → ℝ) :
    0 ≤ tailL1BoundConst P γ ρ_K σ₀ μ₀ x := by
  rw [tailL1BoundConst_def]
  have h1 : 0 ≤ 1 - γ := sub_nonneg.mpr hγ1.le
  have h2 : 0 ≤ 1 - ρ_K := sub_nonneg.mpr hρ1.le
  have hγρ : γ * ρ_K ≤ 1 := by
    calc γ * ρ_K ≤ γ * 1 := mul_le_mul_of_nonneg_left hρ1.le hγ0
      _ ≤ 1 := by linarith
  have h3 : 0 ≤ 1 - γ * ρ_K := sub_nonneg.mpr hγρ
  positivity

/-- The constant $C = L_0 \cdot B(P, \gamma, \rho_K, \sigma_0, \mu_0, x)$ from the proof of
Theorem 2 (`3_Main.tex`, lines 168–170). -/
noncomputable def approxBoundConst (P : Matrix n n ℝ) (γ ρ_K σ₀ μ₀ L₀ : ℝ) (x : n → ℝ) : ℝ :=
  L₀ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x

theorem approxBoundConst_def (P : Matrix n n ℝ) (γ ρ_K σ₀ μ₀ L₀ : ℝ) (x : n → ℝ) :
    approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x = L₀ * tailL1BoundConst P γ ρ_K σ₀ μ₀ x := by
  rfl

/-- **Almost-sure summability of all three infinite series in $G^K(x)$, integrability of
$Y_N = G^K(x) - G^K_N(x)$, and combined $L^1$ tail bound (`3_Main.tex`, Eqs. (13)–(15))**:
Under the moment and stability assumptions of Theorem 2, all three infinite series defining
`returnExact` are almost surely absolutely summable, `returnTail` is integrable, and
$$\mathbb{E}|Y_N| = \int |G^K(x) - G^K_N(x)|\,d\mu
  \le B(P, \gamma, \rho_K, \sigma_0, \mu_0, x)\,\gamma^N.$$ -/
theorem integral_abs_returnTail_le (P A_K : Matrix n n ℝ) (x : n → ℝ) {γ ρ_K σ₀ μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    (∀ᵐ ω ∂μ,
        Summable (quadNoiseTerm P γ (fun k ↦ w k ω)) ∧
        Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) x) ∧
        Summable (crossNoiseTerm P A_K γ (fun k ↦ w k ω))) ∧
      Integrable (returnTail P A_K γ N w x) μ ∧
      (∫ ω, |returnTail P A_K γ N w x ω| ∂μ) ≤
        tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N := by
  obtain ⟨_, hsum1_0, _, _⟩ :=
    integral_abs_quadNoiseTail_le P hγ0 hγ1 hw_meas hw_sq_int hw_sq_le 0
  obtain ⟨_, hsum2_0, _, _, _⟩ :=
    integral_abs_linearStateTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hw_norm_int hw_norm_le 0
  obtain ⟨_, hsum3_0, _, _⟩ :=
    integral_abs_crossNoiseTail_le P A_K hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hindep hw_norm_int hw_norm_le 0
  have hae_sum : ∀ᵐ ω ∂μ,
      Summable (quadNoiseTerm P γ (fun k ↦ w k ω)) ∧
      Summable (linearStateTerm P A_K γ (fun k ↦ w k ω) x) ∧
      Summable (crossNoiseTerm P A_K γ (fun k ↦ w k ω)) := by
    filter_upwards [hsum1_0, hsum2_0, hsum3_0] with ω h1 h2 h3
    refine ⟨?_, ?_, ?_⟩
    · change Summable (fun t ↦ quadNoiseTerm P γ (fun k ↦ w k ω) t)
      simpa only [quadNoiseTerm_def, Nat.add_zero] using h1
    · change Summable (fun t ↦ linearStateTerm P A_K γ (fun k ↦ w k ω) x t)
      simpa only [linearStateTerm_def, Nat.add_zero] using h2
    · change Summable (fun t ↦ crossNoiseTerm P A_K γ (fun k ↦ w k ω) t)
      simpa only [crossNoiseTerm_def, Nat.add_zero] using h3
  obtain ⟨_, _, hint1, hle1⟩ :=
    integral_abs_quadNoiseTail_le P hγ0 hγ1 hw_meas hw_sq_int hw_sq_le N
  obtain ⟨_, _, hint2, _, hle2⟩ :=
    integral_abs_linearStateTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hw_norm_int hw_norm_le N
  obtain ⟨_, _, hint3, hle3⟩ :=
    integral_abs_crossNoiseTail_le P A_K hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hindep hw_norm_int hw_norm_le N
  have htail_eq : returnTail P A_K γ N w x = fun ω ↦
      γ ^ N * (quadNoiseTail P γ (fun k ↦ w k ω) N +
        2 * linearStateTail P A_K γ (fun k ↦ w k ω) x N +
        2 * crossNoiseTail P A_K γ (fun k ↦ w k ω) N) := by
    ext ω
    rw [returnTail_apply]
    exact returnTailPath_eq_pow_mul P A_K γ N (fun k ↦ w k ω) x
  have hint_tail : Integrable (returnTail P A_K γ N w x) μ := by
    rw [htail_eq]
    exact ((hint1.add (hint2.const_mul 2)).add (hint3.const_mul 2)).const_mul (γ ^ N)
  have hbound : (∫ ω, |returnTail P A_K γ N w x ω| ∂μ) ≤
      tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N := by
    have h12_int := hint1.abs.add (hint2.abs.const_mul 2)
    have h123_int := h12_int.add (hint3.abs.const_mul 2)
    calc (∫ ω, |returnTail P A_K γ N w x ω| ∂μ)
        ≤ ∫ ω, γ ^ N * ((|quadNoiseTail P γ (fun k ↦ w k ω) N| +
            2 * |linearStateTail P A_K γ (fun k ↦ w k ω) x N|) +
            2 * |crossNoiseTail P A_K γ (fun k ↦ w k ω) N|) ∂μ := by
          refine integral_mono_ae hint_tail.abs (h123_int.const_mul (γ ^ N)) ?_
          filter_upwards with ω
          rw [returnTail_apply, returnTailPath_eq_pow_mul, abs_mul,
            abs_of_nonneg (pow_nonneg hγ0 N)]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 N)
          have ha1 := abs_add_le (quadNoiseTail P γ (fun k ↦ w k ω) N +
            2 * linearStateTail P A_K γ (fun k ↦ w k ω) x N)
            (2 * crossNoiseTail P A_K γ (fun k ↦ w k ω) N)
          have ha2 := abs_add_le (quadNoiseTail P γ (fun k ↦ w k ω) N)
            (2 * linearStateTail P A_K γ (fun k ↦ w k ω) x N)
          rw [abs_mul (2 : ℝ), abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] at ha1 ha2
          linarith
      _ = γ ^ N * ((∫ ω, |quadNoiseTail P γ (fun k ↦ w k ω) N| ∂μ) +
            2 * (∫ ω, |linearStateTail P A_K γ (fun k ↦ w k ω) x N| ∂μ) +
            2 * (∫ ω, |crossNoiseTail P A_K γ (fun k ↦ w k ω) N| ∂μ)) := by
          rw [integral_const_mul]
          congr 1
          have hadd1 := integral_add h12_int (hint3.abs.const_mul 2)
          have hadd2 := integral_add hint1.abs (hint2.abs.const_mul 2)
          dsimp only [Pi.add_apply] at hadd1 hadd2
          rw [hadd1, hadd2, integral_const_mul, integral_const_mul]
      _ ≤ γ ^ N * tailL1BoundConst P γ ρ_K σ₀ μ₀ x := by
          rw [tailL1BoundConst_def]
          exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add hle1 hle2) hle3)
            (pow_nonneg hγ0 N)
      _ = tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N := mul_comm _ _
  exact ⟨hae_sum, hint_tail, hbound⟩

/-- Under the hypotheses of Theorem 2, $G^K(x) = G^K_N(x) + Y_N$ holds almost everywhere with
respect to $\mu$. -/
theorem returnExact_ae_eq_returnApprox_add_returnTail (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    returnExact P A_K γ w x =ᵐ[μ]
      fun ω ↦ returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω := by
  obtain ⟨hae_sum, _, _⟩ :=
    integral_abs_returnTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  filter_upwards [hae_sum] with ω ⟨h1, h2, h3⟩
  rw [returnExact_apply, returnApprox_apply, returnTail_apply]
  exact returnExactPath_eq_returnApproxPath_add_returnTailPath P A_K γ N (fun k ↦ w k ω) x h1 h2 h3

/-- Under the assumptions of Theorem 2 on a probability space, the exact infinite-horizon return
`returnExact P A_K γ w x` is integrable. -/
theorem integrable_returnExact (P A_K : Matrix n n ℝ) (x : n → ℝ) {γ ρ_K σ₀ μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) :
    Integrable (returnExact P A_K γ w x) μ := by
  obtain ⟨_, hint0, _⟩ := integral_abs_returnTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le 0
  have hae := returnExact_ae_eq_returnApprox_add_returnTail P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le 0
  have hint_rhs :
      Integrable (fun ω ↦ returnApprox P A_K γ 0 w x ω + returnTail P A_K γ 0 w x ω) μ := by
    have heq : (fun ω ↦ returnApprox P A_K γ 0 w x ω + returnTail P A_K γ 0 w x ω) =
        fun ω ↦ x ⬝ᵥ (P *ᵥ x) + returnTail P A_K γ 0 w x ω := by ext ω; simp
    rw [heq]
    exact (integrable_const (x ⬝ᵥ (P *ᵥ x))).add hint0
  exact hint_rhs.congr hae.symm

/-- **$L^1$ convergence of the truncation remainder $Y_N = G^K(x) - G^K_N(x)$ to $0$**:
Under the hypotheses of Theorem 2, $\mathbb{E}|Y_N| \to 0$ as $N \to \infty$. -/
theorem tendsto_integral_abs_returnTail_zero (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k))
    (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) :
    Tendsto (fun N : ℕ ↦ ∫ ω, |returnTail P A_K γ N w x ω| ∂μ) atTop (𝓝 0) := by
  refine squeeze_zero (fun N ↦ integral_nonneg fun _ ↦ abs_nonneg _)
    (fun N ↦ (integral_abs_returnTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
      hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N).2.2) ?_
  simpa only [mul_zero] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).const_mul (tailL1BoundConst P γ ρ_K σ₀ μ₀ x)

end CombinedTailBound

/-! ### 2. Cumulative Distribution Functions of Exact and Approximate Returns -/

section ReturnCDF

variable [DecidableEq n]

/-- Measurability of `returnApprox P A_K γ N w x` on `Ω` when each `w k` is measurable. -/
theorem measurable_returnApprox (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    {w : ℕ → Ω → n → ℝ} (hw : ∀ k, Measurable (w k)) (x : n → ℝ) :
    Measurable (returnApprox P A_K γ N w x) := by
  rw [returnApprox_def]
  exact (measurable_returnApproxPath_seq P A_K γ N x).comp (measurable_pi_iff.mpr hw)

/-- Measurability of `returnExact P A_K γ w x` on `Ω` when each `w k` is measurable. -/
theorem measurable_returnExact (P A_K : Matrix n n ℝ) (γ : ℝ)
    {w : ℕ → Ω → n → ℝ} (hw : ∀ k, Measurable (w k)) (x : n → ℝ) :
    Measurable (returnExact P A_K γ w x) := by
  rw [returnExact_def]
  exact (measurable_returnExactPath_seq P A_K γ x).comp (measurable_pi_iff.mpr hw)

/-- Measurability of `returnTail P A_K γ N w x` on `Ω` when each `w k` is measurable. -/
theorem measurable_returnTail (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    {w : ℕ → Ω → n → ℝ} (hw : ∀ k, Measurable (w k)) (x : n → ℝ) :
    Measurable (returnTail P A_K γ N w x) := by
  rw [returnTail_def]
  exact (measurable_returnTailPath_seq P A_K γ N x).comp (measurable_pi_iff.mpr hw)

/-- The cumulative distribution function $F^K_x(z) = \mathbb{P}(G^K(x) \le z)$ of the exact
infinite-horizon discounted return `returnExact P A_K γ w x` under measure `μ`
(`3_Main.tex`, Section 3.2). -/
noncomputable def returnExactCDF (P A_K : Matrix n n ℝ) (γ : ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) : StieltjesFunction ℝ :=
  cdf (μ.map (returnExact P A_K γ w x))

theorem returnExactCDF_def (P A_K : Matrix n n ℝ) (γ : ℝ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) :
    returnExactCDF P A_K γ w x μ = cdf (μ.map (returnExact P A_K γ w x)) := by
  rfl

/-- The cumulative distribution function $F^K_{x,N}(z) = \mathbb{P}(G^K_N(x) \le z)$ of the
$N$-parameter truncated return `returnApprox P A_K γ N w x` under measure `μ`
(`3_Main.tex`, Section 3.2, Eq. (9)). -/
noncomputable def returnApproxCDF (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) : StieltjesFunction ℝ :=
  cdf (μ.map (returnApprox P A_K γ N w x))

theorem returnApproxCDF_def (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    (w : ℕ → Ω → n → ℝ) (x : n → ℝ) (μ : Measure Ω) :
    returnApproxCDF P A_K γ N w x μ = cdf (μ.map (returnApprox P A_K γ N w x)) := by
  rfl

/-- Evaluation of `returnExactCDF` as a real probability $\mu(G^K(x) \le z)$. -/
theorem returnExactCDF_apply (P A_K : Matrix n n ℝ) (γ : ℝ)
    {w : ℕ → Ω → n → ℝ} (x : n → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (z : ℝ) :
    returnExactCDF P A_K γ w x μ z =
      μ.real {ω | returnExact P A_K γ w x ω ≤ z} := by
  have hmeas : Measurable (returnExact P A_K γ w x) := measurable_returnExact P A_K γ hw x
  have : IsProbabilityMeasure (μ.map (returnExact P A_K γ w x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [returnExactCDF_def, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
  rfl

/-- Evaluation of `returnApproxCDF` as a real probability $\mu(G^K_N(x) \le z)$. -/
theorem returnApproxCDF_apply (P A_K : Matrix n n ℝ) (γ : ℝ) (N : ℕ)
    {w : ℕ → Ω → n → ℝ} (x : n → ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hw : ∀ k, Measurable (w k)) (z : ℝ) :
    returnApproxCDF P A_K γ N w x μ z =
      μ.real {ω | returnApprox P A_K γ N w x ω ≤ z} := by
  have hmeas : Measurable (returnApprox P A_K γ N w x) := measurable_returnApprox P A_K γ N hw x
  have : IsProbabilityMeasure (μ.map (returnApprox P A_K γ N w x)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).mpr inferInstance
  rw [returnApproxCDF_def, cdf_eq_real, map_measureReal_apply hmeas measurableSet_Iic]
  rfl

end ReturnCDF

/-! ### 3. CDF Error Bounds and Pointwise Convergence in Distribution (`3_Main.tex`, Theorem 2) -/

section CDFConvergence

/-- **Convolution identity for independent additive decomposition (`3_Main.tex`, Eq. (11))**:
If $X$ and $Y$ are independent real random variables on a probability space $(\Omega, \mu)$, then
for every $z \in \mathbb{R}$,
$$F_X(z) - F_{X+Y}(z) = \int_\Omega \left(F_X(z) - F_X(z - Y(\omega))\right)\,d\mu(\omega).$$ -/
theorem cdf_sub_cdf_add_eq_integral_of_indepFun {X Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY : Measurable Y)
    (hind : IndepFun X Y μ) (z : ℝ) :
    cdf (μ.map X) z - cdf (μ.map (fun ω ↦ X ω + Y ω)) z =
      ∫ ω, (cdf (μ.map X) z - cdf (μ.map X) (z - Y ω)) ∂μ := by
  have hXY : Measurable (fun ω ↦ X ω + Y ω) := hX.add hY
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (fun ω ↦ X ω + Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have hprod : μ.map (fun ω ↦ (Y ω, X ω)) = (μ.map Y).prod (μ.map X) :=
    (indepFun_iff_map_prod_eq_prod_map_map hY.aemeasurable hX.aemeasurable).mp hind.symm
  set s : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 + p.1 ≤ z}
  have hs_meas : MeasurableSet s :=
    measurableSet_le (measurable_snd.add measurable_fst) measurable_const
  have hpre : (fun ω ↦ (Y ω, X ω)) ⁻¹' s = (fun ω ↦ X ω + Y ω) ⁻¹' Set.Iic z := rfl
  have hslice : ∀ t : ℝ, Prod.mk t ⁻¹' s = Set.Iic (z - t) := fun t ↦ by
    ext u; dsimp [s]; simp only [Set.mem_Iic, le_sub_iff_add_le]
  have hlint : μ ((fun ω ↦ X ω + Y ω) ⁻¹' Set.Iic z) =
      ∫⁻ ω, ENNReal.ofReal (cdf (μ.map X) (z - Y ω)) ∂μ := by
    calc μ ((fun ω ↦ X ω + Y ω) ⁻¹' Set.Iic z)
        = (μ.map (fun ω ↦ (Y ω, X ω))) s := by
          rw [Measure.map_apply (hY.prodMk hX) hs_meas, hpre]
      _ = ((μ.map Y).prod (μ.map X)) s := by rw [hprod]
      _ = ∫⁻ t, (μ.map X) (Prod.mk t ⁻¹' s) ∂(μ.map Y) := Measure.prod_apply hs_meas
      _ = ∫⁻ t, ENNReal.ofReal (cdf (μ.map X) (z - t)) ∂(μ.map Y) :=
          lintegral_congr fun t ↦ by rw [hslice t, ← ofReal_cdf (μ.map X) (z - t)]
      _ = ∫⁻ ω, ENNReal.ofReal (cdf (μ.map X) (z - Y ω)) ∂μ := by
          have hm : Measurable (fun t : ℝ ↦ ENNReal.ofReal (cdf (μ.map X) (z - t))) :=
            ENNReal.measurable_ofReal.comp
              ((monotone_cdf (μ.map X)).measurable.comp (measurable_const.sub measurable_id))
          exact lintegral_map hm hY
  have hint_shift : Integrable (fun ω ↦ cdf (μ.map X) (z - Y ω)) μ := by
    refine Integrable.of_bound
      (((monotone_cdf (μ.map X)).measurable.comp (measurable_const.sub hY)).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  have hcdf_add : cdf (μ.map (fun ω ↦ X ω + Y ω)) z =
      ∫ ω, cdf (μ.map X) (z - Y ω) ∂μ := by
    rw [cdf_eq_real, map_measureReal_apply hXY measurableSet_Iic,
      measureReal_def, hlint,
      ← integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun ω ↦ cdf_nonneg (μ.map X) (z - Y ω))
        hint_shift.1]
  rw [hcdf_add, integral_sub (integrable_const _) hint_shift, integral_const]
  simp

/-- **Lipschitz convolution CDF bound (`3_Main.tex`, Eq. (12))**:
If $X$ and $Y$ are independent, $Y$ is measurable and integrable, and the CDF of $X$ is
$L_0$-Lipschitz ($|F_X(a) - F_X(b)| \le L_0 |a - b|$), then for every $z \in \mathbb{R}$,
$$|F_{X+Y}(z) - F_X(z)| \le L_0 \mathbb{E}|Y|.$$ -/
theorem abs_cdf_add_sub_cdf_le_of_indepFun {X Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY_meas : Measurable Y)
    (hY : Integrable Y μ) (hind : IndepFun X Y μ) {L₀ : ℝ}
    (hLip : ∀ a b : ℝ, |cdf (μ.map X) a - cdf (μ.map X) b| ≤ L₀ * |a - b|) (z : ℝ) :
    |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z| ≤
      L₀ * ∫ ω, |Y ω| ∂μ := by
  rw [abs_sub_comm, cdf_sub_cdf_add_eq_integral_of_indepFun hX hY_meas hind z]
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hint_diff : Integrable (fun ω ↦ cdf (μ.map X) z - cdf (μ.map X) (z - Y ω)) μ := by
    refine (integrable_const _).sub ?_
    refine Integrable.of_bound
      (((monotone_cdf (μ.map X)).measurable.comp
        (measurable_const.sub hY_meas)).aestronglyMeasurable)
      1 (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg _ _)]
    exact cdf_le_one _ _
  calc |∫ ω, (cdf (μ.map X) z - cdf (μ.map X) (z - Y ω)) ∂μ|
      ≤ ∫ ω, |cdf (μ.map X) z - cdf (μ.map X) (z - Y ω)| ∂μ :=
        Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _
    _ ≤ ∫ ω, L₀ * |Y ω| ∂μ := by
        refine integral_mono_ae hint_diff.abs (hY.abs.const_mul L₀)
          (Eventually.of_forall fun ω ↦ ?_)
        simpa only [sub_sub_cancel] using hLip z (z - Y ω)
    _ = L₀ * ∫ ω, |Y ω| ∂μ := integral_const_mul _ _

/-- **Unconditional Markov/Slutsky CDF sandwich (no independence required between $X$ and $Y$)**:
For any measurable real random variables $X, Y$ on a probability space $(\Omega, \mu)$ with $Y$
integrable and any $\varepsilon > 0$ and $z \in \mathbb{R}$:
1. $F_{X+Y}(z) - F_X(z + \varepsilon) \le \varepsilon^{-1} \mathbb{E}|Y|$ and
   $F_X(z - \varepsilon) - F_{X+Y}(z) \le \varepsilon^{-1} \mathbb{E}|Y|$;
2. $F_X(z) - F_{X+Y}(z + \varepsilon) \le \varepsilon^{-1} \mathbb{E}|Y|$ and
   $F_{X+Y}(z - \varepsilon) - F_X(z) \le \varepsilon^{-1} \mathbb{E}|Y|$. -/
theorem cdf_add_sandwich_of_pos {X Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hX : Measurable X) (hY_meas : Measurable Y) (hY_int : Integrable Y μ)
    {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) (z + ε) ≤ (∫ ω, |Y ω| ∂μ) / ε ∧
      cdf (μ.map X) (z - ε) - cdf (μ.map (fun ω ↦ X ω + Y ω)) z ≤ (∫ ω, |Y ω| ∂μ) / ε ∧
      cdf (μ.map X) z - cdf (μ.map (fun ω ↦ X ω + Y ω)) (z + ε) ≤ (∫ ω, |Y ω| ∂μ) / ε ∧
      cdf (μ.map (fun ω ↦ X ω + Y ω)) (z - ε) - cdf (μ.map X) z ≤ (∫ ω, |Y ω| ∂μ) / ε := by
  have hXY : Measurable (fun ω ↦ X ω + Y ω) := hX.add hY_meas
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map (fun ω ↦ X ω + Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff hXY.aemeasurable).mpr inferInstance
  have hmarkov : μ.real {ω | ε ≤ |Y ω|} ≤ (∫ ω, |Y ω| ∂μ) / ε := by
    rw [le_div_iff₀ hε, mul_comm, measureReal_def]
    exact mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _) hY_int.abs ε
  have hcdfX : ∀ u, cdf (μ.map X) u = μ.real {ω | X ω ≤ u} := fun u ↦ by
    rw [cdf_eq_real, map_measureReal_apply hX measurableSet_Iic]; rfl
  have hcdfXY : ∀ u, cdf (μ.map (fun ω ↦ X ω + Y ω)) u = μ.real {ω | X ω + Y ω ≤ u} := fun u ↦ by
    rw [cdf_eq_real, map_measureReal_apply hXY measurableSet_Iic]; rfl
  have hsub1 : {ω | X ω + Y ω ≤ z} ⊆ {ω | X ω ≤ z + ε} ∪ {ω | ε ≤ |Y ω|} := by
    intro ω (hω : X ω + Y ω ≤ z)
    by_cases h : ε ≤ |Y ω|
    · exact Or.inr h
    · have hlt := abs_lt.mp (not_le.mp h)
      exact Or.inl (show X ω ≤ z + ε by linarith)
  have hsub2 : {ω | X ω ≤ z - ε} ⊆ {ω | X ω + Y ω ≤ z} ∪ {ω | ε ≤ |Y ω|} := by
    intro ω (hω : X ω ≤ z - ε)
    by_cases h : ε ≤ |Y ω|
    · exact Or.inr h
    · have hlt := abs_lt.mp (not_le.mp h)
      exact Or.inl (show X ω + Y ω ≤ z by linarith)
  have hsub3 : {ω | X ω ≤ z} ⊆ {ω | X ω + Y ω ≤ z + ε} ∪ {ω | ε ≤ |Y ω|} := by
    intro ω (hω : X ω ≤ z)
    by_cases h : ε ≤ |Y ω|
    · exact Or.inr h
    · have hlt := abs_lt.mp (not_le.mp h)
      exact Or.inl (show X ω + Y ω ≤ z + ε by linarith)
  have hsub4 : {ω | X ω + Y ω ≤ z - ε} ⊆ {ω | X ω ≤ z} ∪ {ω | ε ≤ |Y ω|} := by
    intro ω (hω : X ω + Y ω ≤ z - ε)
    by_cases h : ε ≤ |Y ω|
    · exact Or.inr h
    · have hlt := abs_lt.mp (not_le.mp h)
      exact Or.inl (show X ω ≤ z by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcdfXY z, hcdfX (z + ε)]
    have hle := (measureReal_mono hsub1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  · rw [hcdfX (z - ε), hcdfXY z]
    have hle := (measureReal_mono hsub2 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  · rw [hcdfX z, hcdfXY (z + ε)]
    have hle := (measureReal_mono hsub3 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith
  · rw [hcdfXY (z - ε), hcdfX z]
    have hle := (measureReal_mono hsub4 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
    linarith

/-- **Unconditional Lipschitz CDF bound via Kolmogorov smoothing**:
If $F_X$ is $L_0$-Lipschitz (with $L_0 \ge 0$), then without assuming independence of $X$ and $Y$:
1. for every $\varepsilon > 0$,
   $|F_{X+Y}(z) - F_X(z)| \le L_0 \varepsilon + \varepsilon^{-1} \mathbb{E}|Y|$;
2. optimizing over $\varepsilon > 0$ gives
   $|F_{X+Y}(z) - F_X(z)| \le 2 \sqrt{L_0 \mathbb{E}|Y|}$. -/
theorem abs_cdf_add_sub_cdf_le_two_mul_sqrt {X Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY_meas : Measurable Y) (hY_int : Integrable Y μ)
    {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hLip : ∀ a b : ℝ, |cdf (μ.map X) a - cdf (μ.map X) b| ≤ L₀ * |a - b|) (z : ℝ) :
    (∀ ε > 0, |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z| ≤
        L₀ * ε + (∫ ω, |Y ω| ∂μ) / ε) ∧
      |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z| ≤
        2 * Real.sqrt (L₀ * ∫ ω, |Y ω| ∂μ) := by
  have hfor_eps : ∀ ε > 0, |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z| ≤
      L₀ * ε + (∫ ω, |Y ω| ∂μ) / ε := by
    intro ε hε
    obtain ⟨h1, h2, _, _⟩ := cdf_add_sandwich_of_pos hX hY_meas hY_int hε z
    have hlip_plus : cdf (μ.map X) (z + ε) - cdf (μ.map X) z ≤ L₀ * ε := by
      have h := (le_abs_self _).trans (hLip (z + ε) z)
      simpa only [add_sub_cancel_left, abs_of_pos hε] using h
    have hlip_minus : cdf (μ.map X) z - cdf (μ.map X) (z - ε) ≤ L₀ * ε := by
      have h := (le_abs_self _).trans (hLip z (z - ε))
      simpa only [sub_sub_cancel, abs_of_pos hε] using h
    rw [abs_sub_le_iff]
    exact ⟨by linarith, by linarith⟩
  refine ⟨hfor_eps, ?_⟩
  have : IsProbabilityMeasure (μ.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  set E := ∫ ω, |Y ω| ∂μ
  have hE_nonneg : 0 ≤ E := integral_nonneg fun _ ↦ abs_nonneg _
  by_cases hL_pos : 0 < L₀
  · by_cases hE_pos : 0 < E
    · set ε := Real.sqrt (E / L₀)
      have hε_pos : 0 < ε := Real.sqrt_pos.mpr (div_pos hE_pos hL_pos)
      have h1 := hfor_eps ε hε_pos
      have heq : L₀ * ε + E / ε = 2 * Real.sqrt (L₀ * E) := by
        dsimp [ε]
        rw [Real.sqrt_div hE_nonneg, Real.sqrt_mul hL₀]
        have hsqL : Real.sqrt L₀ * Real.sqrt L₀ = L₀ := Real.mul_self_sqrt hL₀
        have hsqE : Real.sqrt E * Real.sqrt E = E := Real.mul_self_sqrt hE_nonneg
        have hL_ne : Real.sqrt L₀ ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        have hE_ne : Real.sqrt E ≠ 0 := (Real.sqrt_pos.mpr hE_pos).ne'
        calc L₀ * (Real.sqrt E / Real.sqrt L₀) + E / (Real.sqrt E / Real.sqrt L₀)
            = (Real.sqrt L₀ * Real.sqrt L₀) * (Real.sqrt E / Real.sqrt L₀) +
                (Real.sqrt E * Real.sqrt E) / (Real.sqrt E / Real.sqrt L₀) := by
              rw [hsqL, hsqE]
          _ = 2 * (Real.sqrt L₀ * Real.sqrt E) := by field_simp [hL_ne, hE_ne]; ring
      rwa [heq] at h1
    · have hE_zero : E = 0 := le_antisymm (not_lt.mp hE_pos) hE_nonneg
      rw [hE_zero, mul_zero, Real.sqrt_zero, mul_zero]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      rw [zero_add]
      have h := hfor_eps (δ / L₀) (div_pos hδ hL_pos)
      rw [hE_zero, zero_div, add_zero, mul_div_cancel₀ _ hL_pos.ne'] at h
      exact h
  · have hL_zero : L₀ = 0 := le_antisymm (not_lt.mp hL_pos) hL₀
    have hconst : (cdf (μ.map X) : ℝ → ℝ) = fun _ ↦ cdf (μ.map X) 0 := by
      ext a
      have h := hLip a 0
      rw [hL_zero, zero_mul] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have h0 : Tendsto (cdf (μ.map X)) atBot (𝓝 (cdf (μ.map X) 0)) := by
      rw [hconst]; exact tendsto_const_nhds
    have h1 : Tendsto (cdf (μ.map X)) atTop (𝓝 (cdf (μ.map X) 0)) := by
      rw [hconst]; exact tendsto_const_nhds
    have heq0 : cdf (μ.map X) 0 = 0 := tendsto_nhds_unique h0 (tendsto_cdf_atBot _)
    have heq1 : cdf (μ.map X) 0 = 1 := tendsto_nhds_unique h1 (tendsto_cdf_atTop _)
    linarith

variable [DecidableEq n]

private lemma returnTail_l1_and_map_returnExact (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω}
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ) :
    Integrable (returnTail P A_K γ N w x) μ ∧
      (∫ ω, |returnTail P A_K γ N w x ω| ∂μ) ≤ tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N ∧
      μ.map (returnExact P A_K γ w x) =
        μ.map (fun ω ↦ returnApprox P A_K γ N w x ω + returnTail P A_K γ N w x ω) := by
  obtain ⟨_, hint_tail, htail_le⟩ := integral_abs_returnTail_le P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  have hae := returnExact_ae_eq_returnApprox_add_returnTail P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  exact ⟨hint_tail, htail_le, Measure.map_congr hae⟩

/-- **Theorem 2 CDF error bound under independence of $G^K_N(x)$ and $Y_N$
(`3_Main.tex`, Theorem 2 and Eqs. (10)–(12))**:
Under the moment and stability assumptions of Theorem 2, if the CDF $F^K_{x,N}$ is $L_0$-Lipschitz
and $G^K_N(x)$ and $Y_N = G^K(x) - G^K_N(x)$ are independent, then for every $z \in \mathbb{R}$,
$$|F^K_x(z) - F^K_{x,N}(z)| \le L_0 \mathbb{E}|Y_N| \le C \gamma^N,$$
where $C = \mathrm{approxBoundConst}\ P\ \gamma\ \rho_K\ \sigma_0\ \mu_0\ L_0\ x$. -/
theorem theorem2_cdf_approx_bound_of_indepFun (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ L₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hL₀ : 0 ≤ L₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ)
    (hind_tail : IndepFun (returnApprox P A_K γ N w x) (returnTail P A_K γ N w x) μ)
    (hLip : ∀ a b : ℝ,
      |returnApproxCDF P A_K γ N w x μ a - returnApproxCDF P A_K γ N w x μ b| ≤ L₀ * |a - b|)
    (z : ℝ) :
    |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z| ≤
      approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N := by
  obtain ⟨hint_tail, htail_le, hmap⟩ := returnTail_l1_and_map_returnExact P A_K x hγ0 hγ1 hρ hρ1
    hμ₀ hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  have h1 : |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z| ≤
      L₀ * ∫ ω, |returnTail P A_K γ N w x ω| ∂μ := by
    rw [returnExactCDF_def, returnApproxCDF_def, hmap]
    exact abs_cdf_add_sub_cdf_le_of_indepFun (measurable_returnApprox P A_K γ N hw_meas x)
      (measurable_returnTail P A_K γ N hw_meas x) hint_tail hind_tail hLip z
  calc |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z|
      ≤ L₀ * ∫ ω, |returnTail P A_K γ N w x ω| ∂μ := h1
    _ ≤ L₀ * (tailL1BoundConst P γ ρ_K σ₀ μ₀ x * γ ^ N) :=
        mul_le_mul_of_nonneg_left htail_le hL₀
    _ = approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N := by rw [approxBoundConst_def, mul_assoc]

/-- **Unconditional Theorem 2 CDF error bound (no independence required between
$G^K_N(x)$ and $Y_N$)**:
Under the moment and stability assumptions of Theorem 2, if $F^K_{x,N}$ is $L_0$-Lipschitz, then
for every $z \in \mathbb{R}$,
$$|F^K_x(z) - F^K_{x,N}(z)| \le 2 \sqrt{L_0 \mathbb{E}|Y_N|} \le 2 \sqrt{C \gamma^N},$$
where $C = \mathrm{approxBoundConst}\ P\ \gamma\ \rho_K\ \sigma_0\ \mu_0\ L_0\ x$. -/
theorem theorem2_cdf_approx_bound_sqrt (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ L₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hL₀ : 0 ≤ L₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ)
    (hLip : ∀ a b : ℝ,
      |returnApproxCDF P A_K γ N w x μ a - returnApproxCDF P A_K γ N w x μ b| ≤ L₀ * |a - b|)
    (z : ℝ) :
    |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z| ≤
      2 * Real.sqrt (approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N) := by
  obtain ⟨hint_tail, htail_le, hmap⟩ := returnTail_l1_and_map_returnExact P A_K x hγ0 hγ1 hρ hρ1
    hμ₀ hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  have h1 : |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z| ≤
      2 * Real.sqrt (L₀ * ∫ ω, |returnTail P A_K γ N w x ω| ∂μ) := by
    rw [returnExactCDF_def, returnApproxCDF_def, hmap]
    exact (abs_cdf_add_sub_cdf_le_two_mul_sqrt (measurable_returnApprox P A_K γ N hw_meas x)
      (measurable_returnTail P A_K γ N hw_meas x) hint_tail hL₀ hLip z).2
  refine h1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) zero_le_two)
  rw [approxBoundConst_def, mul_assoc]
  exact mul_le_mul_of_nonneg_left htail_le hL₀

/-- **Pointwise convergence in distribution (`3_Main.tex`, Section 3.2, line 91)**:
Under the moment and stability assumptions of Theorem 2 (with zero Lipschitz or density
assumptions on $w_k$ or $G^K_N(x)$), at every continuity point $z \in \mathbb{R}$ of the exact
return CDF $F^K_x$, $\lim_{N \to \infty} F^K_{x,N}(z) = F^K_x(z)$. -/
theorem tendsto_returnApproxCDF_of_continuousAt (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀)
    {z : ℝ} (hcont : ContinuousAt (returnExactCDF P A_K γ w x μ) z) :
    Tendsto (fun N : ℕ ↦ returnApproxCDF P A_K γ N w x μ z) atTop
      (𝓝 (returnExactCDF P A_K γ w x μ z)) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨ε, hε_pos, hε_ball⟩ := hcont (δ / 2) (half_pos hδ)
  set ε' := ε / 2
  have hε'_pos : 0 < ε' := half_pos hε_pos
  have hplus : |returnExactCDF P A_K γ w x μ (z + ε') - returnExactCDF P A_K γ w x μ z| <
      δ / 2 := by
    apply hε_ball
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hε'_pos]
    exact half_lt_self hε_pos
  have hminus : |returnExactCDF P A_K γ w x μ (z - ε') - returnExactCDF P A_K γ w x μ z| <
      δ / 2 := by
    apply hε_ball
    rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hε'_pos]
    exact half_lt_self hε_pos
  have hlim := (tendsto_integral_abs_returnTail_zero P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le).div_const ε'
  rw [zero_div, Metric.tendsto_nhds] at hlim
  filter_upwards [hlim (δ / 2) (half_pos hδ)] with N hN
  rw [Real.dist_eq, sub_zero] at hN
  obtain ⟨hint_tail, _, hmap⟩ := returnTail_l1_and_map_returnExact P A_K x hγ0 hγ1 hρ hρ1 hμ₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N
  obtain ⟨_, _, h3, h4⟩ := cdf_add_sandwich_of_pos (measurable_returnApprox P A_K γ N hw_meas x)
    (measurable_returnTail P A_K γ N hw_meas x) hint_tail hε'_pos z
  rw [← hmap, ← returnExactCDF_def, ← returnApproxCDF_def] at h3 h4
  have hN' : (∫ ω, |returnTail P A_K γ N w x ω| ∂μ) / ε' < δ / 2 := (le_abs_self _).trans_lt hN
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp hminus).1], by linarith [(abs_lt.mp hplus).2]⟩

/-- **Supremum-norm convolution CDF bound (`3_Main.tex`, Eq. (12))**:
$$\sup_{z \in \mathbb{R}} |F_{X+Y}(z) - F_X(z)| \le L_0 \mathbb{E}|Y|.$$ -/
theorem iSup_abs_cdf_add_sub_cdf_le_of_indepFun {X Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY_meas : Measurable Y)
    (hY : Integrable Y μ) (hind : IndepFun X Y μ) {L₀ : ℝ}
    (hLip : ∀ a b : ℝ, |cdf (μ.map X) a - cdf (μ.map X) b| ≤ L₀ * |a - b|) :
    (⨆ z : ℝ, |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z|) ≤
      L₀ * ∫ ω, |Y ω| ∂μ :=
  ciSup_le fun z ↦ abs_cdf_add_sub_cdf_le_of_indepFun hX hY_meas hY hind hLip z

/-- **Unconditional supremum-norm CDF bound via Kolmogorov smoothing**:
$$\sup_{z \in \mathbb{R}} |F_{X+Y}(z) - F_X(z)| \le 2 \sqrt{L_0 \mathbb{E}|Y|}.$$ -/
theorem iSup_abs_cdf_add_sub_cdf_le_two_mul_sqrt {X Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hX : Measurable X) (hY_meas : Measurable Y)
    (hY_int : Integrable Y μ) {L₀ : ℝ} (hL₀ : 0 ≤ L₀)
    (hLip : ∀ a b : ℝ, |cdf (μ.map X) a - cdf (μ.map X) b| ≤ L₀ * |a - b|) :
    (⨆ z : ℝ, |cdf (μ.map (fun ω ↦ X ω + Y ω)) z - cdf (μ.map X) z|) ≤
      2 * Real.sqrt (L₀ * ∫ ω, |Y ω| ∂μ) :=
  ciSup_le fun z ↦
    (abs_cdf_add_sub_cdf_le_two_mul_sqrt hX hY_meas hY_int hL₀ hLip z).2

/-- **Supremum-norm Theorem 2 CDF error bound under independence (`3_Main.tex`, Eq. (10))**:
$$\sup_{z \in \mathbb{R}} |F^K_x(z) - F^K_{x,N}(z)| \le C \gamma^N,$$
where $C = \mathrm{approxBoundConst}\ P\ \gamma\ \rho_K\ \sigma_0\ \mu_0\ L_0\ x$. -/
theorem theorem2_iSup_cdf_approx_bound_of_indepFun (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ L₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hL₀ : 0 ≤ L₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ)
    (hind_tail : IndepFun (returnApprox P A_K γ N w x) (returnTail P A_K γ N w x) μ)
    (hLip : ∀ a b : ℝ,
      |returnApproxCDF P A_K γ N w x μ a - returnApproxCDF P A_K γ N w x μ b| ≤ L₀ * |a - b|) :
    (⨆ z : ℝ, |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z|) ≤
      approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N :=
  ciSup_le fun z ↦ theorem2_cdf_approx_bound_of_indepFun P A_K x hγ0 hγ1 hρ hρ1 hμ₀ hL₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N hind_tail hLip z

/-- **Unconditional supremum-norm Theorem 2 CDF error bound (no independence required)**:
$$\sup_{z \in \mathbb{R}} |F^K_x(z) - F^K_{x,N}(z)| \le 2 \sqrt{C \gamma^N}.$$ -/
theorem theorem2_iSup_cdf_approx_bound_sqrt (P A_K : Matrix n n ℝ) (x : n → ℝ)
    {γ ρ_K σ₀ μ₀ L₀ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hρ : ‖A_K‖ ≤ ρ_K) (hρ1 : ρ_K < 1)
    (hμ₀ : 0 ≤ μ₀) (hL₀ : 0 ≤ L₀) {w : ℕ → Ω → n → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hw_meas : ∀ k, Measurable (w k)) (hindep : iIndepFun w μ)
    (hw_sq_int : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ)
    (hw_sq_le : ∀ k, (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) ≤ σ₀ ^ 2)
    (hw_norm_int : ∀ k, Integrable (fun ω ↦ ‖WithLp.toLp 2 (w k ω)‖) μ)
    (hw_norm_le : ∀ k, (∫ ω, ‖WithLp.toLp 2 (w k ω)‖ ∂μ) ≤ μ₀) (N : ℕ)
    (hLip : ∀ a b : ℝ,
      |returnApproxCDF P A_K γ N w x μ a - returnApproxCDF P A_K γ N w x μ b| ≤ L₀ * |a - b|) :
    (⨆ z : ℝ, |returnExactCDF P A_K γ w x μ z - returnApproxCDF P A_K γ N w x μ z|) ≤
      2 * Real.sqrt (approxBoundConst P γ ρ_K σ₀ μ₀ L₀ x * γ ^ N) :=
  ciSup_le fun z ↦ theorem2_cdf_approx_bound_sqrt P A_K x hγ0 hγ1 hρ hρ1 hμ₀ hL₀
    hw_meas hindep hw_sq_int hw_sq_le hw_norm_int hw_norm_le N hLip z

end CDFConvergence

end Papers.arxiv_2303_13657

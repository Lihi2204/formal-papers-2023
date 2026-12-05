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

public import Papers.arxiv_2303_13657.ExactReturn

/-!
# Stage-Cost Series Convergence and Expectation Identity $\mathbb{E}[G^K(x)] = V^K(x)$

This module connects the exact infinite-horizon random return `returnExact` (`3_Main.tex` Eq. (7))
back to the original discounted LQR stage-cost series and expected value function `V^K(x)`
(`2_Proble.tex` Eqs. (3)–(4) and lines 33 and 63):

1. **Stage-cost series equivalence (`ae_hasSum_closedLoopStageCost_returnExact`)**:
   under Schur stability of $A_K$, $\gamma \in [0, 1)$, symmetric discounted Lyapunov solution
   $P = Q_K + \gamma A_K^\top P A_K$, and finite disturbance second moment, the discounted
   stage-cost sum $\sum_{t=0}^\infty \gamma^t x_t^\top Q_K x_t$ converges almost surely to
   `returnExact P A_K γ w x`.
2. **Expectation equivalence $\mathbb{E}[G^K(x)] = V^K(x)$ (`2_Proble.tex`, line 63)**:
   - `integrable_returnExact_of_isSchurStable`,
   - `integral_returnExact_eq_quadraticValueFunction`: for zero-mean i.i.d. disturbances with
     finite second-moment matrix $\Sigma_w = \mathbb{E}[v v^\top]$ and Schur-stable $A_K$,
     $$\mathbb{E}[G^K(x)] = x^\top P x + \frac{\gamma}{1-\gamma} \mathrm{Tr}(P \Sigma_w) = V^K(x).$$

## Source correspondence

- `2_Proble.tex`, lines 18–34 and 58–69 (Eqs. (3)–(5)).
- `3_Main.tex`, lines 4–7.
-/

public section

namespace Papers.arxiv_2303_13657

open MeasureTheory ProbabilityTheory Matrix Filter
open scoped Matrix Topology Matrix.Norms.L2Operator

section StageCostAndExpectation

variable {Ω n : Type*} [MeasurableSpace Ω] [Fintype n] [DecidableEq n]

/-- **Stage-cost series equivalence (`2_Proble.tex` Eq. (4) & unnumbered `3_Main.tex` line 6)**:
Under Schur stability of $A_K$, discount factor $\gamma \in [0, 1)$, symmetric discounted Lyapunov
solution $P = Q_K + \gamma A_K^\top P A_K$, and finite disturbance second moment
$\int v^\top v\,d\mathcal{D}(v) < \infty$, the infinite discounted stage-cost series
$\sum_{t=0}^\infty \gamma^t x_t^\top Q_K x_t$ along `closedLoopTrajectory A_K w x` converges
almost surely to `returnExact P A_K γ w x`. -/
theorem ae_hasSum_closedLoopStageCost_returnExact
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    {Q_K P A_K : Matrix n n ℝ} {γ : ℝ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hPsymm : P.IsSymm) (hLyap : IsDiscountedLyapunovSol Q_K A_K γ P)
    (hAK : A_K.IsSchurStable) {w : ℕ → Ω → n → ℝ}
    (hw_law : ∀ k, HasLaw (w k) D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (x : n → ℝ) :
    ∀ᵐ ω ∂μ, HasSum
      (fun t : ℕ ↦
        γ ^ t * (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
          (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t)))
      (returnExact P A_K γ w x ω) := by
  have : IsProbabilityMeasure D :=
    (hw_law 0).map_eq ▸ (Measure.isProbabilityMeasure_map_iff (hw_law 0).aemeasurable).mpr
      inferInstance
  obtain ⟨M, _, ρ, hρ_mem, hpow⟩ := isSchurStable_iff_exists_mulVec_norm_bound.mp hAK
  have hρ0 : 0 ≤ ρ := hρ_mem.1.le
  have hρ1 : ρ < 1 := hρ_mem.2
  set σ₂ : ℝ := ∫ v : n → ℝ, v ⬝ᵥ v ∂D
  have hσ₂ : 0 ≤ σ₂ := integral_nonneg fun v ↦ by rw [← norm_toLp_sq_eq_dotProduct]; positivity
  have hw_sq : ∀ k, Integrable (fun ω ↦ w k ω ⬝ᵥ w k ω) μ ∧ (∫ ω, w k ω ⬝ᵥ w k ω ∂μ) = σ₂ := by
    intro k
    have hcont : Continuous (fun v : n → ℝ ↦ v ⬝ᵥ v) := by fun_prop
    refine ⟨(integrable_map_measure hcont.aestronglyMeasurable (hw_law k).aemeasurable).mp
        ((hw_law k).map_eq.symm ▸ hD_sq), ?_⟩
    rw [← integral_map (hw_law k).aemeasurable hcont.aestronglyMeasurable, (hw_law k).map_eq]
  have hae_ret := ae_summable_returnExact_of_isSchurStable (P := P) hγ0 hγ1 hAK (hw_law 0)
    hw_law hD_sq x
  set F : ℕ → Ω → ℝ :=
    fun N ω ↦ γ ^ N * ‖WithLp.toLp 2 (closedLoopTrajectory A_K (fun k ↦ w k ω) x N)‖ ^ 2
  have hF_meas : ∀ N, AEMeasurable (F N) μ := fun N ↦ by
    have htraj_meas : Measurable (fun seq : ℕ → n → ℝ ↦ closedLoopTrajectory A_K seq x N) := by
      have hconv : (fun seq : ℕ → n → ℝ ↦ closedLoopTrajectory A_K seq x N) =
          fun seq ↦ (A_K ^ N) *ᵥ x + ∑ τ ∈ Finset.range N, (A_K ^ (N - 1 - τ)) *ᵥ seq τ :=
        funext fun seq ↦ closedLoopTrajectory_eq_add_sum A_K seq x N
      rw [hconv, measurable_pi_iff]
      intro i
      simp only [Pi.add_apply, Finset.sum_apply, mulVec, dotProduct]
      refine measurable_const.add (Finset.measurable_sum (Finset.range N) fun τ _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply τ)))
    have hnorm_seq : Measurable (fun seq : ℕ → n → ℝ ↦
        γ ^ N * ‖WithLp.toLp 2 (closedLoopTrajectory A_K seq x N)‖ ^ 2) :=
      measurable_const.mul ((measurable_norm_toLp.comp htraj_meas).pow_const 2)
    exact hnorm_seq.comp_aemeasurable (aemeasurable_pi_iff.mpr fun j ↦ (hw_law j).aemeasurable)
  have hsum_ρ : ∀ N : ℕ, (∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ)) ≤ 1 / (1 - ρ) := by
    intro N
    rw [Finset.sum_range_reflect (fun i : ℕ ↦ ρ ^ i) N]
    calc ∑ i ∈ Finset.range N, ρ ^ i
        ≤ ∑' i : ℕ, ρ ^ i :=
          (summable_geometric_of_lt_one hρ0 hρ1).sum_le_tsum (Finset.range N)
            (fun _ _ ↦ pow_nonneg hρ0 _)
      _ = 1 / (1 - ρ) := by rw [tsum_geometric_of_lt_one hρ0 hρ1, one_div]
  set G : ℕ → Ω → ℝ := fun N ω ↦
    γ ^ N * (2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
      2 * M ^ 2 / (1 - ρ) * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω))
  have hF_le_G : ∀ N ω, |F N ω| ≤ G N ω := by
    intro N ω
    have hF0 : 0 ≤ F N ω := mul_nonneg (pow_nonneg hγ0 N) (sq_nonneg _)
    rw [abs_of_nonneg hF0]
    dsimp [F, G]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 N)
    set xN := closedLoopTrajectory A_K (fun k ↦ w k ω) x N
    have hnorm_sum : ‖WithLp.toLp 2 (∑ τ ∈ Finset.range N, (A_K ^ (N - 1 - τ)) *ᵥ w τ ω)‖ ≤
        M * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := by
      have hmap : WithLp.toLp 2 (∑ τ ∈ Finset.range N, (A_K ^ (N - 1 - τ)) *ᵥ w τ ω) =
          ∑ τ ∈ Finset.range N, WithLp.toLp 2 ((A_K ^ (N - 1 - τ)) *ᵥ w τ ω) := by
        ext i; simp
      rw [hmap, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun τ _ ↦ ?_)
      calc ‖WithLp.toLp 2 ((A_K ^ (N - 1 - τ)) *ᵥ w τ ω)‖
          ≤ M * ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := hpow (N - 1 - τ) (w τ ω)
        _ = M * (ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖) := mul_assoc _ _ _
    have hnorm_xN : ‖WithLp.toLp 2 xN‖ ≤
        M * ρ ^ N * ‖WithLp.toLp 2 x‖ +
          M * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := by
      have hconv : WithLp.toLp 2 xN =
          WithLp.toLp 2 ((A_K ^ N) *ᵥ x) +
            WithLp.toLp 2 (∑ τ ∈ Finset.range N, (A_K ^ (N - 1 - τ)) *ᵥ w τ ω) := by
        ext i; simp [xN, closedLoopTrajectory_eq_add_sum]
      rw [hconv]
      exact (norm_add_le _ _).trans (add_le_add (hpow N x) hnorm_sum)
    have hsq_xN : ‖WithLp.toLp 2 xN‖ ^ 2 ≤
        2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
          2 * (M * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖) ^ 2 := by
      set a := M * ρ ^ N * ‖WithLp.toLp 2 x‖
      set b := M * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖
      have hab : ‖WithLp.toLp 2 xN‖ ^ 2 ≤ (a + b) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_xN 2
      have h2 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
      exact hab.trans h2
    have hcs : (∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖) ^ 2 ≤
        (1 / (1 - ρ)) * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω) := by
      have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
        (fun τ ↦ Real.sqrt (ρ ^ (N - 1 - τ)))
        (fun τ ↦ Real.sqrt (ρ ^ (N - 1 - τ)) * ‖WithLp.toLp 2 (w τ ω)‖)
      have hlhs : (∑ τ ∈ Finset.range N,
          Real.sqrt (ρ ^ (N - 1 - τ)) *
            (Real.sqrt (ρ ^ (N - 1 - τ)) * ‖WithLp.toLp 2 (w τ ω)‖)) =
          ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖ := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← mul_assoc, Real.mul_self_sqrt (pow_nonneg hρ0 _)]
      have hrhs1 : (∑ τ ∈ Finset.range N, Real.sqrt (ρ ^ (N - 1 - τ)) ^ 2) =
          ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) := by
        refine Finset.sum_congr rfl fun τ _ ↦ Real.sq_sqrt (pow_nonneg hρ0 _)
      have hrhs2 : (∑ τ ∈ Finset.range N,
          (Real.sqrt (ρ ^ (N - 1 - τ)) * ‖WithLp.toLp 2 (w τ ω)‖) ^ 2) =
          ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω) := by
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [mul_pow, Real.sq_sqrt (pow_nonneg hρ0 _), norm_toLp_sq_eq_dotProduct]
      rw [hlhs, hrhs1, hrhs2] at hcs0
      refine hcs0.trans (mul_le_mul_of_nonneg_right (hsum_ρ N) ?_)
      exact Finset.sum_nonneg fun τ _ ↦
        mul_nonneg (pow_nonneg hρ0 _) (by rw [← norm_toLp_sq_eq_dotProduct]; positivity)
    calc ‖WithLp.toLp 2 xN‖ ^ 2
        ≤ 2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
            2 * M ^ 2 *
              (∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * ‖WithLp.toLp 2 (w τ ω)‖) ^ 2 := by
          nlinarith [hsq_xN]
      _ ≤ 2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
            2 * M ^ 2 * ((1 / (1 - ρ)) *
              ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs (by positivity))
      _ = 2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
            2 * M ^ 2 / (1 - ρ) *
              ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω) := by ring
  have hG_int : ∀ N, Integrable (G N) μ := fun N ↦
    ((integrable_const _).add
      ((integrable_finsetSum (Finset.range N) fun τ _ ↦
        (hw_sq τ).1.const_mul _).const_mul _)).const_mul _
  have hF_int : ∀ N, Integrable (F N) μ := fun N ↦
    (hG_int N).mono' (hF_meas N).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ Real.norm_eq_abs _ ▸ hF_le_G N ω)
  set c : ℝ := 2 * M ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 + 2 * M ^ 2 * σ₂ / (1 - ρ) ^ 2
  have hF_le : ∀ N, (∫ ω, |F N ω| ∂μ) ≤ γ ^ N * c := fun N ↦ by
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
    have hint_term : ∀ τ ∈ Finset.range N,
        Integrable (fun ω ↦ ρ ^ (N - 1 - τ) * (w τ ω ⬝ᵥ w τ ω)) μ :=
      fun τ _ ↦ (hw_sq τ).1.const_mul _
    calc (∫ ω, |F N ω| ∂μ)
        ≤ ∫ ω, G N ω ∂μ := integral_mono_ae (hF_int N).abs (hG_int N)
            (Eventually.of_forall (hF_le_G N))
      _ = γ ^ N * (2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 +
            2 * M ^ 2 / (1 - ρ) * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * σ₂) := by
          dsimp [G]
          rw [integral_const_mul, integral_add (integrable_const _)
              ((integrable_finsetSum (Finset.range N) hint_term).const_mul _),
            integral_const, probReal_univ, one_smul, integral_const_mul,
            integral_finsetSum (Finset.range N) hint_term]
          refine congrArg (γ ^ N * ·) (congrArg (2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 + ·)
            (congrArg (2 * M ^ 2 / (1 - ρ) * ·) ?_))
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [integral_const_mul, (hw_sq τ).2]
      _ ≤ γ ^ N * c := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hγ0 N)
          have hρN : ρ ^ (2 * N) ≤ 1 := pow_le_one₀ hρ0 hρ1.le
          have hterm1 : 2 * (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 ≤
              2 * M ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
            have hle : (M * ρ ^ N * ‖WithLp.toLp 2 x‖) ^ 2 =
                M ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 * ρ ^ (2 * N) := by
              rw [mul_pow, mul_pow, ← pow_mul, mul_comm 2 N]; ring
            rw [hle]
            nlinarith [mul_nonneg (sq_nonneg M) (sq_nonneg ‖WithLp.toLp 2 x‖)]
          have hterm2 : 2 * M ^ 2 / (1 - ρ) * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * σ₂ ≤
              2 * M ^ 2 * σ₂ / (1 - ρ) ^ 2 := by
            have hsum_σ : (∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * σ₂) ≤
                1 / (1 - ρ) * σ₂ := by
              rw [← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right (hsum_ρ N) hσ₂
            calc 2 * M ^ 2 / (1 - ρ) * ∑ τ ∈ Finset.range N, ρ ^ (N - 1 - τ) * σ₂
                ≤ 2 * M ^ 2 / (1 - ρ) * (1 / (1 - ρ) * σ₂) :=
                  mul_le_mul_of_nonneg_left hsum_σ (by positivity)
              _ = 2 * M ^ 2 * σ₂ / (1 - ρ) ^ 2 := by field_simp [h1ρ.ne']
          exact add_le_add hterm1 hterm2
  have hb : Summable (fun N : ℕ ↦ γ ^ N * c) := (summable_geometric_of_lt_one hγ0 hγ1).mul_right c
  have hae_F : ∀ᵐ ω ∂μ, Summable (fun N ↦ F N ω) :=
    (ae_summable_and_integral_abs_tsum_le hF_int hF_le hb).2.1
  filter_upwards [hae_F, hae_ret.1, hae_ret.2.1, hae_ret.2.2.2.2] with ω hFω h1ω h2ω h3ω
  have hF_tend : Tendsto (fun N ↦ F N ω) atTop (𝓝 0) := hFω.tendsto_atTop_zero
  have hterm_tend : Tendsto
      (fun N ↦ γ ^ N * (closedLoopTrajectory A_K (fun k ↦ w k ω) x N ⬝ᵥ
        (P *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x N))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_) (by simpa using hF_tend.const_mul ‖P‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 N)]
    calc γ ^ N * |closedLoopTrajectory A_K (fun k ↦ w k ω) x N ⬝ᵥ
            (P *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x N)|
        ≤ γ ^ N * (‖P‖ *
            (closedLoopTrajectory A_K (fun k ↦ w k ω) x N ⬝ᵥ
              closedLoopTrajectory A_K (fun k ↦ w k ω) x N)) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_self_mulVec_le_opNorm P _) (pow_nonneg hγ0 N)
      _ = ‖P‖ * F N ω := by dsimp [F]; rw [norm_toLp_sq_eq_dotProduct]; ring
  have hQ_summ : Summable (fun t : ℕ ↦
      γ ^ t * (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
        (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t))) := by
    refine Summable.of_norm_bounded (hFω.mul_left ‖Q_K‖) fun t ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    calc γ ^ t * |closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
            (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t)|
        ≤ γ ^ t * (‖Q_K‖ *
            (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
              closedLoopTrajectory A_K (fun k ↦ w k ω) x t)) :=
          mul_le_mul_of_nonneg_left (abs_dotProduct_self_mulVec_le_opNorm Q_K _) (pow_nonneg hγ0 t)
      _ = ‖Q_K‖ * F t ω := by dsimp [F]; rw [norm_toLp_sq_eq_dotProduct]; ring
  have happrox_tend : Tendsto
      (fun N ↦ returnApproxPath P A_K γ N (fun k ↦ w k ω) x) atTop
      (𝓝 (returnExact P A_K γ w x ω)) := by
    rw [returnExact_apply, returnExactPath_def]
    simp_rw [returnApproxPath_def]
    exact ((tendsto_const_nhds.add h1ω.hasSum.tendsto_sum_nat).add
      (tendsto_const_nhds.mul h2ω.hasSum.tendsto_sum_nat)).add
      (tendsto_const_nhds.mul h3ω.hasSum.tendsto_sum_nat)
  have hpart_eq : (fun N ↦ ∑ t ∈ Finset.range N,
      γ ^ t * (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
        (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t))) =
      fun N ↦ returnApproxPath P A_K γ N (fun k ↦ w k ω) x -
        γ ^ N * (closedLoopTrajectory A_K (fun k ↦ w k ω) x N ⬝ᵥ
          (P *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x N)) := by
    ext N
    exact eq_sub_of_add_eq
      (sum_closedLoopStageCost_add_terminal_eq_returnApproxPath hPsymm hLyap (fun k ↦ w k ω) x N)
  have hpart_tend : Tendsto (fun N ↦ ∑ t ∈ Finset.range N,
      γ ^ t * (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
        (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t))) atTop
      (𝓝 (returnExact P A_K γ w x ω)) := by
    rw [hpart_eq]
    simpa only [sub_zero] using happrox_tend.sub hterm_tend
  have heq : (∑' t : ℕ,
      γ ^ t * (closedLoopTrajectory A_K (fun k ↦ w k ω) x t ⬝ᵥ
        (Q_K *ᵥ closedLoopTrajectory A_K (fun k ↦ w k ω) x t))) =
      returnExact P A_K γ w x ω :=
    tendsto_nhds_unique hQ_summ.hasSum.tendsto_sum_nat hpart_tend
  exact heq ▸ hQ_summ.hasSum

/-- **Integrability of `returnExact` under Schur stability**:
If $A_K$ is Schur stable (`A_K.IsSchurStable`), $\gamma \in [0, 1)$, and $\{w_k\}$ are
identically distributed with law $D$ having finite second moment
$\int v^\top v\,dD(v) < \infty$, then `returnExact P A_K γ w x` is $\mu$-integrable. -/
theorem integrable_returnExact_of_isSchurStable
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    (P A_K : Matrix n n ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hAK : A_K.IsSchurStable)
    {w : ℕ → Ω → n → ℝ} (hw_law : ∀ k, HasLaw (w k) D μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (x : n → ℝ) :
    Integrable (returnExact P A_K γ w x) μ := by
  obtain ⟨_, _, _, hint1⟩ := quadNoiseTerm_integrable_and_summable_norm P hγ0 hγ1 hw_law hD_sq
  obtain ⟨_, _, _, hint2⟩ :=
    linearStateTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq x
  obtain ⟨_, _, _, hint3⟩ :=
    crossNoiseTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq
  have heq : returnExact P A_K γ w x = fun ω ↦
      ((x ⬝ᵥ (P *ᵥ x) + ∑' k : ℕ, quadNoiseTerm P γ (fun j ↦ w j ω) k) +
        2 * ∑' k : ℕ, linearStateTerm P A_K γ (fun j ↦ w j ω) x k) +
        2 * ∑' k : ℕ, crossNoiseTerm P A_K γ (fun j ↦ w j ω) k := by
    ext ω; rw [returnExact_apply, returnExactPath_def]
  rw [heq]
  exact (((integrable_const _).add hint1).add (hint2.const_mul 2)).add (hint3.const_mul 2)

omit [DecidableEq n] in
private lemma memLp_coord_of_integrable_dotProduct
    {D : Measure (n → ℝ)} (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (i : n) :
    MemLp (fun v : n → ℝ ↦ v i) 2 D := by
  have hm : AEStronglyMeasurable (fun v : n → ℝ ↦ v i) D :=
    (measurable_pi_apply i).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hm]
  refine hD_sq.mono' ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)

omit [DecidableEq n] in
private lemma hasLaw_memLp_coord
    {μ : Measure Ω} {D : Measure (n → ℝ)} {X : Ω → n → ℝ}
    (hX : HasLaw X D μ) (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D) (i : n) :
    MemLp (fun ω ↦ X ω i) 2 μ := by
  have hm_D : AEStronglyMeasurable (fun v : n → ℝ ↦ v i) D :=
    (measurable_pi_apply i).aestronglyMeasurable
  have hm_X : AEStronglyMeasurable (fun ω ↦ X ω i) μ :=
    ((measurable_pi_apply i).comp_aemeasurable hX.aemeasurable).aestronglyMeasurable
  have hsq_D : Integrable (fun v : n → ℝ ↦ v i ^ 2) D :=
    (memLp_two_iff_integrable_sq hm_D).mp (memLp_coord_of_integrable_dotProduct hD_sq i)
  rw [memLp_two_iff_integrable_sq hm_X]
  exact (integrable_map_measure ((measurable_pi_apply i).pow_const 2).aestronglyMeasurable
    hX.aemeasurable).mp (hX.map_eq.symm ▸ hsq_D)

omit [DecidableEq n] in
private lemma measurable_matrix_mulVec (M : Matrix n n ℝ) :
    Measurable (fun v : n → ℝ ↦ M *ᵥ v) := by
  rw [measurable_pi_iff]
  intro i
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (measurable_pi_apply j)

omit [DecidableEq n] in
private lemma integrable_matrix_mulVec_apply {μ : Measure Ω} (M : Matrix n n ℝ)
    {X : Ω → n → ℝ} (hX : ∀ j, Integrable (fun ω ↦ X ω j) μ) (i : n) :
    Integrable (fun ω ↦ (M *ᵥ X ω) i) μ := by
  have hpt : (fun ω ↦ (M *ᵥ X ω) i) = fun ω ↦ ∑ j : n, M i j * X ω j := by
    ext ω; simp [mulVec, dotProduct]
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hX j).const_mul (M i j)

/-- **Expectation equivalence $\mathbb{E}[G^K(x)] = V^K(x)$ (`2_Proble.tex`, line 63)**:
If $A_K$ is Schur stable (`A_K.IsSchurStable`), $\gamma \in [0, 1)$, and
$\{w_k\}_{k \in \mathbb{N}}$ are mutually independent random variables with common law $D$ having
zero mean ($\int v_i\,dD(v) = 0$) and finite second moment ($\int v^\top v\,dD(v) < \infty$), then
$$\mathbb{E}[G^K(x)]
  = x^\top P x + \frac{\gamma}{1 - \gamma} \mathrm{Tr}(P \Sigma_w)
  = \mathrm{quadraticValueFunction}\ P\ (\mathrm{vecSecondMoment}\ D\ \mathrm{id})\ \gamma\ x.$$ -/
theorem integral_returnExact_eq_quadraticValueFunction
    {μ : Measure Ω} [IsProbabilityMeasure μ] {D : Measure (n → ℝ)}
    (P A_K : Matrix n n ℝ) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hAK : A_K.IsSchurStable)
    {w : ℕ → Ω → n → ℝ} (hw_law : ∀ k, HasLaw (w k) D μ) (hindep : iIndepFun w μ)
    (hD_sq : Integrable (fun v : n → ℝ ↦ v ⬝ᵥ v) D)
    (hD_mean : ∀ i : n, ∫ v : n → ℝ, v i ∂D = 0) (x : n → ℝ) :
    (∫ ω, returnExact P A_K γ w x ω ∂μ) =
      quadraticValueFunction P (vecSecondMoment D id) γ x := by
  obtain ⟨h1_int, h1_sum, _, hint1⟩ :=
    quadNoiseTerm_integrable_and_summable_norm P hγ0 hγ1 hw_law hD_sq
  obtain ⟨h2_int, h2_sum, _, hint2⟩ :=
    linearStateTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq x
  obtain ⟨h3_int, h3_sum, _, hint3⟩ :=
    crossNoiseTerm_integrable_and_summable_norm P A_K hγ0 hγ1 hAK hw_law hD_sq
  have hw_mem : ∀ k (i : n), MemLp (fun ω ↦ w k ω i) 2 μ :=
    fun k i ↦ hasLaw_memLp_coord (hw_law k) hD_sq i
  have hw_mean : ∀ k (i : n), ∫ ω, w k ω i ∂μ = 0 := fun k i ↦ by
    have heq : (∫ ω, w k ω i ∂μ) = ∫ v : n → ℝ, v i ∂(μ.map (w k)) :=
      (integral_map (hw_law k).aemeasurable (measurable_pi_apply i).aestronglyMeasurable).symm
    rw [heq, (hw_law k).map_eq, hD_mean i]
  have hS_eq : ∀ k, vecSecondMoment μ (w k) = vecSecondMoment D id := fun k ↦ by
    ext i j
    rw [vecSecondMoment_apply, vecSecondMoment_apply]
    have heq : (∫ ω, w k ω i * w k ω j ∂μ) = ∫ v : n → ℝ, v i * v j ∂(μ.map (w k)) :=
      (integral_map (hw_law k).aemeasurable
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable).symm
    rw [heq, (hw_law k).map_eq]
    rfl
  have hI1 : (∫ ω, ∑' k : ℕ, quadNoiseTerm P γ (fun j ↦ w j ω) k ∂μ) =
      (γ / (1 - γ)) * (P * vecSecondMoment D id).trace := by
    rw [← integral_tsum_of_summable_integral_norm h1_int h1_sum]
    have hterm : (fun k : ℕ ↦ ∫ ω, quadNoiseTerm P γ (fun j ↦ w j ω) k ∂μ) =
        fun k : ℕ ↦ (γ * (P * vecSecondMoment D id).trace) * γ ^ k := by
      ext k
      simp_rw [quadNoiseTerm_def]
      rw [integral_const_mul, integral_dotProduct_mulVec_eq_trace_vecSecondMoment P (hw_mem k),
        hS_eq k, pow_succ']
      ring
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hγ0 hγ1]
    ring
  have hI2 : (∫ ω, ∑' k : ℕ, linearStateTerm P A_K γ (fun j ↦ w j ω) x k ∂μ) = 0 := by
    rw [← integral_tsum_of_summable_integral_norm h2_int h2_sum]
    have hzero : ∀ k : ℕ, (∫ ω, linearStateTerm P A_K γ (fun j ↦ w j ω) x k ∂μ) = 0 := by
      intro k
      set u : n → ℝ := P *ᵥ ((A_K ^ (k + 1)) *ᵥ x)
      have hint_i : ∀ i : n, Integrable (fun ω ↦ w k ω i * u i) μ :=
        fun i ↦ ((hw_mem k i).integrable one_le_two).mul_const (u i)
      have hpt : (fun ω ↦ linearStateTerm P A_K γ (fun j ↦ w j ω) x k) =
          fun ω ↦ γ ^ (k + 1) * ∑ i : n, w k ω i * u i := by
        ext ω; simp [linearStateTerm_def, dotProduct, u]
      rw [hpt, integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
      have hsum0 : (∑ i : n, ∫ ω, w k ω i * u i ∂μ) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [integral_mul_const, hw_mean k i, zero_mul]
      rw [hsum0, mul_zero]
    simp_rw [hzero]
    exact tsum_zero
  have hI3 : (∫ ω, ∑' k : ℕ, crossNoiseTerm P A_K γ (fun j ↦ w j ω) k ∂μ) = 0 := by
    rw [← integral_tsum_of_summable_integral_norm h3_int h3_sum]
    have hzero : ∀ k : ℕ, (∫ ω, crossNoiseTerm P A_K γ (fun j ↦ w j ω) k ∂μ) = 0 := by
      intro k
      have hpt : (fun ω ↦ crossNoiseTerm P A_K γ (fun j ↦ w j ω) k) =
          fun ω ↦ γ ^ (k + 1) * ∑ τ ∈ Finset.range k, ∑ i : n,
            w k ω i * (((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i) := by
        ext ω
        rw [crossNoiseTerm_def, crossNoiseInnerSum_def, mulVec_sum, dotProduct_sum]
        congr 1
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        simp only [dotProduct, mulVec_mulVec]
      have hint_pair : ∀ τ ∈ Finset.range k, ∀ i : n,
          Integrable (fun ω ↦ w k ω i * (((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i)) μ := by
        intro τ hτ i
        have hne : k ≠ τ := Nat.ne_of_gt (Finset.mem_range.mp hτ)
        have hf_int : Integrable (fun ω ↦ w k ω i) μ := (hw_mem k i).integrable one_le_two
        have hg_meas : Measurable (fun v : n → ℝ ↦ ((P * (A_K ^ (k - τ))) *ᵥ v) i) :=
          (measurable_pi_apply i).comp (measurable_matrix_mulVec (P * (A_K ^ (k - τ))))
        have hg_int : Integrable (fun ω ↦ ((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i) μ :=
          integrable_matrix_mulVec_apply (P * (A_K ^ (k - τ)))
            (fun j ↦ (hw_mem τ j).integrable one_le_two) i
        have hind : IndepFun (fun ω ↦ w k ω i)
            (fun ω ↦ ((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i) μ :=
          (hindep.indepFun hne).comp (measurable_pi_apply i) hg_meas
        exact hind.integrable_mul hf_int hg_int
      have hint_τ : ∀ τ ∈ Finset.range k,
          Integrable (fun ω ↦ ∑ i : n,
            w k ω i * (((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i)) μ :=
        fun τ hτ ↦ integrable_finsetSum Finset.univ fun i _ ↦ hint_pair τ hτ i
      rw [hpt, integral_const_mul, integral_finsetSum (Finset.range k) hint_τ]
      have hsum0 : (∑ τ ∈ Finset.range k,
          ∫ ω, (∑ i : n, w k ω i * (((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i)) ∂μ) = 0 := by
        refine Finset.sum_eq_zero fun τ hτ ↦ ?_
        rw [integral_finsetSum Finset.univ fun i _ ↦ hint_pair τ hτ i]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : k ≠ τ := Nat.ne_of_gt (Finset.mem_range.mp hτ)
        have hf_int : Integrable (fun ω ↦ w k ω i) μ := (hw_mem k i).integrable one_le_two
        have hg_meas : Measurable (fun v : n → ℝ ↦ ((P * (A_K ^ (k - τ))) *ᵥ v) i) :=
          (measurable_pi_apply i).comp (measurable_matrix_mulVec (P * (A_K ^ (k - τ))))
        have hg_int : Integrable (fun ω ↦ ((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i) μ :=
          integrable_matrix_mulVec_apply (P * (A_K ^ (k - τ)))
            (fun j ↦ (hw_mem τ j).integrable one_le_two) i
        have hind : IndepFun (fun ω ↦ w k ω i)
            (fun ω ↦ ((P * (A_K ^ (k - τ))) *ᵥ w τ ω) i) μ :=
          (hindep.indepFun hne).comp (measurable_pi_apply i) hg_meas
        rw [hind.integral_fun_mul_eq_mul_integral hf_int.1 hg_int.1, hw_mean k i, zero_mul]
      rw [hsum0, mul_zero]
    simp_rw [hzero]
    exact tsum_zero
  have hint_eq : (∫ ω, returnExact P A_K γ w x ω ∂μ) =
      ∫ ω, ((x ⬝ᵥ (P *ᵥ x) + ∑' k : ℕ, quadNoiseTerm P γ (fun j ↦ w j ω) k) +
        2 * ∑' k : ℕ, linearStateTerm P A_K γ (fun j ↦ w j ω) x k) +
        2 * ∑' k : ℕ, crossNoiseTerm P A_K γ (fun j ↦ w j ω) k ∂μ := by
    congr 1; ext ω; rw [returnExact_apply, returnExactPath_def]
  have hadd1 := integral_add
    (((integrable_const (x ⬝ᵥ (P *ᵥ x))).add hint1).add (hint2.const_mul 2)) (hint3.const_mul 2)
  have hadd2 := integral_add ((integrable_const (x ⬝ᵥ (P *ᵥ x))).add hint1) (hint2.const_mul 2)
  have hadd3 := integral_add (integrable_const (x ⬝ᵥ (P *ᵥ x))) hint1
  dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
  rw [hint_eq, hadd1, hadd2, hadd3, integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, hI1, hI2, hI3, quadraticValueFunction_def]
  ring

end StageCostAndExpectation

end Papers.arxiv_2303_13657

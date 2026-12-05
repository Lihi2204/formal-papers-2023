module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakov Medvedovsky, Eran Treister, Tirza
   Routtenberg, "Efficient Graph Laplacian Estimation by Proximal Newton", arXiv:2302.06434
   (v3), https://arxiv.org/abs/2302.06434. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Topology.Sequences
public import Papers.arxiv_2302_06434.FixedPoint
public import Papers.arxiv_2302_06434.SufficientDecrease

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Order.MonotoneConvergence
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Topology.Instances.Matrix

/-!
# Global Convergence to Stationary Points (`arXiv:2302.06434v3`)

Subsequence stationarity (`Lemma 4`), global convergence (`Theorem 2`), and a joint `p = 2`
non-vacuity witness for Medvedovsky–Treister–Routtenberg (`arXiv:2302.06434v3`).

## Main declarations

- `lemma4_subseries_stationary`: subsequence stationarity, showing
  that the limit `\bar L` of any convergent subsequence `\{L^{(t_j)}\}` lies in `\mathcal{R} \cap
  \mathcal{L}` and satisfies `StationaryPoint`, and `F(L^{(t)}) \to F(\bar L)`.
- `theorem2_limit_point_stationary`: every cluster/limit point of the proximal quadratic + Armijo
  backtracking sequence lies in `\mathcal{L}` and is a KKT stationary point.
- `theorem2_exists_stationary_limit_point`: existence of a convergent subsequence whose limit
  `\bar L \in \mathcal{L}` is KKT stationary with `F(L^{(t)}) \to F(\bar L)`.
- `joint_nonvacuity_proxNewton_witness`: concrete `p = 2` empirical-covariance witness jointly
  satisfying all hypotheses of `theorem2_exists_stationary_limit_point`.
- `joint_nonvacuity_applies_theorem2`: explicit application of both
  `theorem2_exists_stationary_limit_point` and `theorem2_limit_point_stationary` to the `p = 2`
  witness from `joint_nonvacuity_proxNewton_witness`.

## Source correspondence

Corresponds to Subsection 3.1 (`\label{Thm2}`, `paper_AISTATS2024_CameraReady_476.tex:387-390`)
and Subsection D.5 (`\label{sec10:convergence}`,
`paper_AISTATS2024_CameraReady_476.tex:1146-1167`) of
`paper_AISTATS2024_CameraReady_476.tex` (`arXiv:2302.06434v3`).

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv_2302_06434/README.md` (and
`ErrataCounterexamples.lean`) for the curvature lower bound `\gamma^{-1} < \lambda_{\min}^M`
required in `\label{Thm2}`, the positive-definite Loewner sandwich
`0 \prec \lambda_{\min}^M I \preceq M^{(t)} \preceq \lambda_{\max}^M I` in
`\label{lem:subseries}`, and the standing positivity hypothesis `\eqref{eq:assumption}` from
`\label{lem:bounds}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_06434

open scoped Matrix BigOperators Matrix.Norms.Frobenius Topology
open Filter

/-! ### Subsequence Stationarity and Theorem 2 -/

section ConvergenceProof

private lemma proximal_sequence_sublevel_and_step_tendsto {p : ℕ} (hp : 2 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {γ lam lamMinM c₁ α₀ β : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hlamMinM : 0 < lamMinM) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {L_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {M_seq : ℕ → Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {Δ_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hL₀ : L_seq 0 ∈ feasibleLaplacianSet p) (hL₀pd : (L_seq 0 + Jmat p).PosDef)
    (hM_lo : ∀ t, (M_seq t - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hΔ_feas : ∀ t, L_seq t + Δ_seq t ∈ feasibleLaplacianSet p)
    (hΔ_min : ∀ t, ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L_seq t + Δ ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S (L_seq t) (M_seq t) γ lam (Δ_seq t) ≤
        proxSubproblemObj p S (L_seq t) (M_seq t) γ lam Δ)
    (hL_succ : ∀ t, L_seq (t + 1) =
      L_seq t + backtrackingStep p S (L_seq t) γ lam (Δ_seq t) c₁ α₀ β • Δ_seq t) :
    (∀ t, L_seq t ∈ sublevelSet p S γ lam (L_seq 0)) ∧
      (∃ f_lim : ℝ, Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t)) atTop (𝓝 f_lim)) ∧
      Tendsto Δ_seq atTop (𝓝 0) := by
  obtain ⟨_, hpd_all, _, hcomp⟩ := lemma1_spectral_bounds hp hγ hlam hv hL₀ hL₀pd
  obtain ⟨α_min, _, c_dec, hc_dec_pos, hstep⟩ :=
    lemma3_sufficient_decrease hp hγ hlam hv hL₀ hL₀pd hlamMinM hc₁_pos hc₁_lt
      hα₀_pos hα₀_le hβ_pos hβ_lt
  have hmem : ∀ t, L_seq t ∈ sublevelSet p S γ lam (L_seq 0) := by
    intro t
    induction t with
    | zero => exact mem_sublevelSet_iff.mpr ⟨hL₀, le_rfl⟩
    | succ t ih =>
      rw [hL_succ t]
      exact (hstep (L_seq t) ih (M_seq t) (Δ_seq t) (hM_lo t) (hΔ_feas t) (hΔ_min t)).2.2.2.2.2.2
  have hdec_step : ∀ t, mcpObj p S γ lam (L_seq (t + 1)) - mcpObj p S γ lam (L_seq t) ≤
      -c_dec * ‖Δ_seq t‖ ^ 2 := by
    intro t
    rw [hL_succ t]
    exact (hstep (L_seq t) (hmem t) (M_seq t) (Δ_seq t) (hM_lo t) (hΔ_feas t)
      (hΔ_min t)).2.2.2.2.2.1
  have hanti : Antitone (fun t ↦ mcpObj p S γ lam (L_seq t)) := by
    refine antitone_nat_of_succ_le fun t ↦ ?_
    have hnn : 0 ≤ c_dec * ‖Δ_seq t‖ ^ 2 := by positivity
    linarith [hdec_step t]
  have hcont_sub : ContinuousOn (mcpObj p S γ lam) (sublevelSet p S γ lam (L_seq 0)) :=
    (continuousOn_mcpObj_posDef p S γ lam).mono hpd_all
  obtain ⟨lb, hlb⟩ := (hcomp.image_of_continuousOn hcont_sub).bddBelow
  have hbdd : BddBelow (Set.range (fun t ↦ mcpObj p S γ lam (L_seq t))) :=
    ⟨lb, by rintro _ ⟨t, rfl⟩; exact hlb ⟨L_seq t, hmem t, rfl⟩⟩
  have htend_f : Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t)) atTop
      (𝓝 (⨅ t, mcpObj p S γ lam (L_seq t))) :=
    tendsto_atTop_ciInf hanti hbdd
  have hdiff_tend : Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t) - mcpObj p S γ lam (L_seq (t + 1)))
      atTop (𝓝 0) := by
    have hshift : Tendsto (fun t ↦ mcpObj p S γ lam (L_seq (t + 1))) atTop
        (𝓝 (⨅ t, mcpObj p S γ lam (L_seq t))) := htend_f.comp (tendsto_add_atTop_nat 1)
    simpa only [sub_self] using htend_f.sub hshift
  have hnorm_sq_tend : Tendsto (fun t ↦ ‖Δ_seq t‖ ^ 2) atTop (𝓝 0) := by
    have hmul_tend : Tendsto (fun t ↦ c_dec * ‖Δ_seq t‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun t ↦ by positivity) (fun t ↦ by linarith [hdec_step t]) hdiff_tend
    simpa [hc_dec_pos.ne'] using hmul_tend.const_mul c_dec⁻¹
  have hnorm_tend : Tendsto (fun t ↦ ‖Δ_seq t‖) atTop (𝓝 0) := by
    have hcont_sqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq_tend
    have heq : ((fun x : ℝ ↦ √x) ∘ fun t ↦ ‖Δ_seq t‖ ^ 2) = fun t ↦ ‖Δ_seq t‖ := by
      ext t
      exact Real.sqrt_sq (norm_nonneg (Δ_seq t))
    rw [heq, Real.sqrt_zero] at hcont_sqrt
    exact hcont_sqrt
  have hΔ_tend : Tendsto Δ_seq atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_tend
  exact ⟨hmem, ⟨_, htend_f⟩, hΔ_tend⟩

/-- Subsequence stationarity (`Lemma 4`,
`paper_AISTATS2024_CameraReady_476.tex:1150-1156`): for the proximal quadratic minimization +
Armijo backtracking sequence under `0 \prec \lambda_{\min}^M I \preceq M^{(t)} \preceq
\lambda_{\max}^M I`, `0 < c_1 < 1 - (\gamma \lambda_{\min}^M)^{-1}` (with `0 < \gamma,
\lambda_{\min}^M`, enforcing `\gamma^{-1} < \lambda_{\min}^M`), and `[\mathcal{P}^*(S)]_k > 0`,
the limit `\bar L` of any convergent subsequence `\{L^{(t_j)}\}` lies in `\mathcal{R} \cap
\mathcal{L}` and is a KKT stationary point (`StationaryPoint`) of
`\eqref{minimization problem final}`, and `F(L^{(t)}) \to F(\bar L)`. -/
theorem lemma4_subseries_stationary {p : ℕ} (hp : 2 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {γ lam lamMinM lamMaxM c₁ α₀ β : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hlamMinM : 0 < lamMinM) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {L_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {M_seq : ℕ → Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {Δ_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hL₀ : L_seq 0 ∈ feasibleLaplacianSet p) (hL₀pd : (L_seq 0 + Jmat p).PosDef)
    (hM_lo : ∀ t, (M_seq t - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hM_hi : ∀ t, (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - M_seq t).PosSemidef)
    (hΔ_feas : ∀ t, L_seq t + Δ_seq t ∈ feasibleLaplacianSet p)
    (hΔ_min : ∀ t, ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L_seq t + Δ ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S (L_seq t) (M_seq t) γ lam (Δ_seq t) ≤
        proxSubproblemObj p S (L_seq t) (M_seq t) γ lam Δ)
    (hL_succ : ∀ t, L_seq (t + 1) =
      L_seq t + backtrackingStep p S (L_seq t) γ lam (Δ_seq t) c₁ α₀ β • Δ_seq t)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Lbar : Matrix (Fin p) (Fin p) ℝ}
    (hlim : Tendsto (fun j ↦ L_seq (φ j)) atTop (𝓝 Lbar)) :
    Lbar ∈ sublevelSet p S γ lam (L_seq 0) ∧
      Lbar ∈ connectedLaplacianSet p ∧
      StationaryPoint p S γ lam Lbar ∧
      Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t)) atTop (𝓝 (mcpObj p S γ lam Lbar)) := by
  obtain ⟨hmem, ⟨f_lim, htend_f⟩, hΔ_tend⟩ :=
    proximal_sequence_sublevel_and_step_tendsto hp hγ hlam hv hlamMinM hc₁_pos hc₁_lt
      hα₀_pos hα₀_le hβ_pos hβ_lt hL₀ hL₀pd hM_lo hΔ_feas hΔ_min hL_succ
  obtain ⟨_, hpd_all, _, hcomp⟩ := lemma1_spectral_bounds hp hγ hlam hv hL₀ hL₀pd
  have hLbar_sub : Lbar ∈ sublevelSet p S γ lam (L_seq 0) :=
    hcomp.isClosed.mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hmem (φ j))
  have hLbar_feas : Lbar ∈ feasibleLaplacianSet p := (mem_sublevelSet_iff.mp hLbar_sub).1
  have hLbar_pd : (Lbar + Jmat p).PosDef := hpd_all Lbar hLbar_sub
  have hLbar_conn : Lbar ∈ connectedLaplacianSet p :=
    (posDef_add_Jmat_iff_mem_connected (by omega) hLbar_feas).mp hLbar_pd
  have hΔ_sub : Tendsto (fun j ↦ Δ_seq (φ j)) atTop (𝓝 0) :=
    hΔ_tend.comp hφ.tendsto_atTop
  have hinv_tend : Tendsto (fun j ↦ (L_seq (φ j) + Jmat p)⁻¹) atTop (𝓝 (Lbar + Jmat p)⁻¹) := by
    have hadd : ContinuousAt (fun j : Matrix (Fin p) (Fin p) ℝ ↦ j + Jmat p) Lbar :=
      continuous_id.continuousAt.add continuousAt_const
    exact (hadd.matrix_inv hLbar_pd.det_pos.ne').tendsto.comp hlim
  have hG_lim : ∀ Δ' : Matrix (Fin p) (Fin p) ℝ, Lbar + Δ' ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S Lbar
          (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)) γ lam 0 ≤
        proxSubproblemObj p S Lbar
          (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)) γ lam Δ' := by
    intro Δ' hΔ'
    let Δ_alt : ℕ → Matrix (Fin p) (Fin p) ℝ := fun j ↦ Lbar + Δ' - L_seq (φ j)
    have hΔ_alt_feas : ∀ j, L_seq (φ j) + Δ_alt j ∈ feasibleLaplacianSet p := fun j ↦ by
      simpa [Δ_alt] using hΔ'
    have hΔ_alt_lim : Tendsto Δ_alt atTop (𝓝 Δ') := by
      simpa [Δ_alt] using (tendsto_const_nhds (x := Lbar + Δ')).sub hlim
    have hineq : ∀ j,
        (Δ_seq (φ j) * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace +
            (1 / 2 : ℝ) * lamMinM * ‖Δ_seq (φ j)‖ ^ 2 +
            mcpMatrixPenalty γ lam (L_seq (φ j) + Δ_seq (φ j)) ≤
          (Δ_alt j * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace +
            (1 / 2 : ℝ) * lamMaxM * ‖Δ_alt j‖ ^ 2 +
            mcpMatrixPenalty γ lam (Lbar + Δ') := by
      intro j
      have hopt := hΔ_min (φ j) (Δ_alt j) (hΔ_alt_feas j)
      have hlo := mul_frobenius_sq_le_of_posSemidef_sub (hM_lo (φ j)) (Δ_seq (φ j))
      have hhi := dotProduct_mulVec_le_mul_frobenius_sq_of_sub_posSemidef
        (hM_hi (φ j)) (Δ_alt j)
      rw [proxSubproblemObj_def, proxSubproblemObj_def] at hopt
      have hsum_eq : L_seq (φ j) + Δ_alt j = Lbar + Δ' := by simp [Δ_alt]
      rw [hsum_eq] at hopt
      linarith
    have hlhs_tend :
        Tendsto (fun j ↦
            (Δ_seq (φ j) * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace +
              (1 / 2 : ℝ) * lamMinM * ‖Δ_seq (φ j)‖ ^ 2 +
              mcpMatrixPenalty γ lam (L_seq (φ j) + Δ_seq (φ j))) atTop
          (𝓝 (0 + 0 + mcpMatrixPenalty γ lam Lbar)) := by
      have htr : Tendsto (fun j ↦ (Δ_seq (φ j) * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace) atTop
          (𝓝 ((0 * (S - (Lbar + Jmat p)⁻¹)).trace)) :=
        (continuous_id.matrix_trace.tendsto _).comp
          (hΔ_sub.mul (tendsto_const_nhds.sub hinv_tend))
      rw [Matrix.zero_mul, Matrix.trace_zero] at htr
      have hquad : Tendsto (fun j ↦ (1 / 2 : ℝ) * lamMinM * ‖Δ_seq (φ j)‖ ^ 2) atTop (𝓝 0) := by
        simpa using ((hΔ_sub.norm.pow 2).const_mul ((1 / 2 : ℝ) * lamMinM))
      have hpen : Tendsto (fun j ↦ mcpMatrixPenalty γ lam (L_seq (φ j) + Δ_seq (φ j))) atTop
          (𝓝 (mcpMatrixPenalty γ lam Lbar)) :=
        ((continuous_mcpMatrixPenalty p γ lam).tendsto Lbar).comp
          (by simpa using hlim.add hΔ_sub)
      exact (htr.add hquad).add hpen
    have hrhs_tend :
        Tendsto (fun j ↦
            (Δ_alt j * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace +
              (1 / 2 : ℝ) * lamMaxM * ‖Δ_alt j‖ ^ 2 +
              mcpMatrixPenalty γ lam (Lbar + Δ')) atTop
          (𝓝 ((Δ' * (S - (Lbar + Jmat p)⁻¹)).trace +
            (1 / 2 : ℝ) * lamMaxM * ‖Δ'‖ ^ 2 +
            mcpMatrixPenalty γ lam (Lbar + Δ'))) := by
      have htr : Tendsto (fun j ↦ (Δ_alt j * (S - (L_seq (φ j) + Jmat p)⁻¹)).trace) atTop
          (𝓝 ((Δ' * (S - (Lbar + Jmat p)⁻¹)).trace)) :=
        (continuous_id.matrix_trace.tendsto _).comp
          (hΔ_alt_lim.mul (tendsto_const_nhds.sub hinv_tend))
      have hquad : Tendsto (fun j ↦ (1 / 2 : ℝ) * lamMaxM * ‖Δ_alt j‖ ^ 2) atTop
          (𝓝 ((1 / 2 : ℝ) * lamMaxM * ‖Δ'‖ ^ 2)) :=
        ((hΔ_alt_lim.norm.pow 2).const_mul ((1 / 2 : ℝ) * lamMaxM))
      exact (htr.add hquad).add tendsto_const_nhds
    have hlim_ineq := le_of_tendsto_of_tendsto hlhs_tend hrhs_tend (Eventually.of_forall hineq)
    rw [proxSubproblemObj_def, proxSubproblemObj_def, Matrix.zero_mul, Matrix.trace_zero,
      Matrix.vec_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, add_zero,
      add_zero]
    have hquad_rhs :
        Δ'.vec ⬝ᵥ (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)) *ᵥ Δ'.vec =
          lamMaxM * ‖Δ'‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        ← frobenius_norm_sq_eq_vec_dotProduct]
    rw [hquad_rhs]
    linarith
  have hstat : StationaryPoint p S γ lam Lbar :=
    lemma2_fixed_point_stationary hLbar_feas hLbar_pd hγ hlam hG_lim
  have hf_sub : Tendsto (fun j ↦ mcpObj p S γ lam (L_seq (φ j))) atTop
      (𝓝 (mcpObj p S γ lam Lbar)) := by
    have hcont : ContinuousWithinAt (mcpObj p S γ lam) (sublevelSet p S γ lam (L_seq 0)) Lbar :=
      ((continuousOn_mcpObj_posDef p S γ lam).mono hpd_all) Lbar hLbar_sub
    exact hcont.tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun j ↦ hmem (φ j)))
  have hf_eq : f_lim = mcpObj p S γ lam Lbar :=
    tendsto_nhds_unique (htend_f.comp hφ.tendsto_atTop) hf_sub
  exact ⟨hLbar_sub, hLbar_conn, hstat, hf_eq ▸ htend_f⟩

/-- **Theorem 2 (`\label{Thm2}`, `paper_AISTATS2024_CameraReady_476.tex:387-390, 1161-1167`)**: any
cluster/limit point `\bar L` of the proximal quadratic + Armijo backtracking sequence
(`0 \prec \lambda_{\min}^M I \preceq M^{(t)} \preceq \lambda_{\max}^M I`, `0 < c_1 < 1 - (\gamma
\lambda_{\min}^M)^{-1}` with `0 < \gamma, \lambda_{\min}^M`, enforcing `\gamma^{-1} <
\lambda_{\min}^M`, and `[\mathcal{P}^*(S)]_k > 0`) lies in `\mathcal{L}` and is a KKT stationary
point of `\eqref{minimization problem final}`. -/
theorem theorem2_limit_point_stationary {p : ℕ} (hp : 2 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {γ lam lamMinM lamMaxM c₁ α₀ β : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hlamMinM : 0 < lamMinM) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {L_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {M_seq : ℕ → Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {Δ_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hL₀ : L_seq 0 ∈ feasibleLaplacianSet p) (hL₀pd : (L_seq 0 + Jmat p).PosDef)
    (hM_lo : ∀ t, (M_seq t - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hM_hi : ∀ t, (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - M_seq t).PosSemidef)
    (hΔ_feas : ∀ t, L_seq t + Δ_seq t ∈ feasibleLaplacianSet p)
    (hΔ_min : ∀ t, ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L_seq t + Δ ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S (L_seq t) (M_seq t) γ lam (Δ_seq t) ≤
        proxSubproblemObj p S (L_seq t) (M_seq t) γ lam Δ)
    (hL_succ : ∀ t, L_seq (t + 1) =
      L_seq t + backtrackingStep p S (L_seq t) γ lam (Δ_seq t) c₁ α₀ β • Δ_seq t)
    {Lbar : Matrix (Fin p) (Fin p) ℝ} (hcluster : MapClusterPt Lbar atTop L_seq) :
    Lbar ∈ connectedLaplacianSet p ∧
      StationaryPoint p S γ lam Lbar ∧
      Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t)) atTop (𝓝 (mcpObj p S γ lam Lbar)) := by
  obtain ⟨φ, hφ, hlim⟩ := hcluster.tendsto_subseq
  have hres := lemma4_subseries_stationary hp hγ hlam hv hlamMinM hc₁_pos hc₁_lt
    hα₀_pos hα₀_le hβ_pos hβ_lt hL₀ hL₀pd hM_lo hM_hi hΔ_feas hΔ_min hL_succ hφ hlim
  exact ⟨hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- **Theorem 2 existence form (`\label{Thm2}`,
`paper_AISTATS2024_CameraReady_476.tex:1161-1167`)**: under `0 \prec \lambda_{\min}^M I \preceq
M^{(t)} \preceq \lambda_{\max}^M I`, `0 < c_1 < 1 - (\gamma \lambda_{\min}^M)^{-1}` (with `0 <
\gamma, \lambda_{\min}^M`, enforcing `\gamma^{-1} < \lambda_{\min}^M`), and
`[\mathcal{P}^*(S)]_k > 0`, the proximal quadratic + Armijo backtracking sequence admits a
convergent subsequence whose limit `\bar L` lies in `\mathcal{L}` and satisfies `StationaryPoint`,
and `F(L^{(t)}) \to F(\bar L)`. -/
theorem theorem2_exists_stationary_limit_point {p : ℕ} (hp : 2 ≤ p)
    {S : Matrix (Fin p) (Fin p) ℝ} {γ lam lamMinM lamMaxM c₁ α₀ β : ℝ}
    (hγ : 0 < γ) (hlam : 0 ≤ lam)
    (hv : ∀ k : Fin (p * (p - 1) / 2), 0 < laplacianParamAdjoint p S k)
    (hlamMinM : 0 < lamMinM) (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < 1 - (γ * lamMinM)⁻¹)
    (hα₀_pos : 0 < α₀) (hα₀_le : α₀ ≤ 1) (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {L_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    {M_seq : ℕ → Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    {Δ_seq : ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hL₀ : L_seq 0 ∈ feasibleLaplacianSet p) (hL₀pd : (L_seq 0 + Jmat p).PosDef)
    (hM_lo : ∀ t, (M_seq t - lamMinM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ)).PosSemidef)
    (hM_hi : ∀ t, (lamMaxM • (1 : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ) - M_seq t).PosSemidef)
    (hΔ_feas : ∀ t, L_seq t + Δ_seq t ∈ feasibleLaplacianSet p)
    (hΔ_min : ∀ t, ∀ Δ : Matrix (Fin p) (Fin p) ℝ, L_seq t + Δ ∈ feasibleLaplacianSet p →
      proxSubproblemObj p S (L_seq t) (M_seq t) γ lam (Δ_seq t) ≤
        proxSubproblemObj p S (L_seq t) (M_seq t) γ lam Δ)
    (hL_succ : ∀ t, L_seq (t + 1) =
      L_seq t + backtrackingStep p S (L_seq t) γ lam (Δ_seq t) c₁ α₀ β • Δ_seq t) :
    ∃ (Lbar : Matrix (Fin p) (Fin p) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ L_seq (φ j)) atTop (𝓝 Lbar) ∧
      Lbar ∈ connectedLaplacianSet p ∧
      StationaryPoint p S γ lam Lbar ∧
      Tendsto (fun t ↦ mcpObj p S γ lam (L_seq t)) atTop (𝓝 (mcpObj p S γ lam Lbar)) := by
  obtain ⟨hmem, _, _⟩ :=
    proximal_sequence_sublevel_and_step_tendsto hp hγ hlam hv hlamMinM hc₁_pos hc₁_lt
      hα₀_pos hα₀_le hβ_pos hβ_lt hL₀ hL₀pd hM_lo hΔ_feas hΔ_min hL_succ
  obtain ⟨_, _, _, hcomp⟩ := lemma1_spectral_bounds hp hγ hlam hv hL₀ hL₀pd
  obtain ⟨Lbar, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq hmem
  have hres := lemma4_subseries_stationary hp hγ hlam hv hlamMinM hc₁_pos hc₁_lt
    hα₀_pos hα₀_le hβ_pos hβ_lt hL₀ hL₀pd hM_lo hM_hi hΔ_feas hΔ_min hL_succ hφ hlim
  exact ⟨Lbar, φ, hφ, hlim, hres.2.1, hres.2.2.1, hres.2.2.2⟩

/-- Joint non-vacuity witness for `theorem2_exists_stationary_limit_point` (`p = 2` empirical
covariance `S`, nonzero connected Laplacian `L_0 = \mathcal{P}(1/2) \in \mathcal{L}`, curvature
`M = 2 I \succ \gamma^{-1} I`, and verified Armijo/subproblem optimality). -/
theorem joint_nonvacuity_proxNewton_witness :
    let x : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let S : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.sampleSecondMoment x
    let Lstar : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1 / 2)
    let M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
      (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
    let L_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Lstar
    let M_seq : ℕ → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := fun _ ↦ M
    let Δ_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 0
    (∀ k : Fin 1, 0 < laplacianParamAdjoint 2 S k) ∧
      Lstar ∈ connectedLaplacianSet 2 ∧
      Lstar ∈ feasibleLaplacianSet 2 ∧
      (Lstar + Jmat 2).PosDef ∧
      (∀ t, (M_seq t - (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)).PosSemidef) ∧
      (∀ t, ((2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) - M_seq t).PosSemidef) ∧
      (∀ t, L_seq t + Δ_seq t ∈ feasibleLaplacianSet 2) ∧
      (∀ t, ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ, L_seq t + Δ ∈ feasibleLaplacianSet 2 →
        proxSubproblemObj 2 S (L_seq t) (M_seq t) 1 1 (Δ_seq t) ≤
          proxSubproblemObj 2 S (L_seq t) (M_seq t) 1 1 Δ) ∧
      (∀ t, L_seq (t + 1) =
        L_seq t + backtrackingStep 2 S (L_seq t) 1 1 (Δ_seq t) (1 / 4) 1 (1 / 2) • Δ_seq t) ∧
      StationaryPoint 2 S 1 1 Lstar := by
  intro x S Lstar M L_seq M_seq Δ_seq
  have hS_eq : S = ((1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S, x, TauCeti.sampleSecondMoment_apply, TauCeti.finiteMean_eq_inv_smul_sum,
        Fin.sum_univ_two]
  have hpair0 : ((lowerTriEquiv 2).symm 0).1 = (1, 0) := by
    rcases ((lowerTriEquiv 2).symm 0) with ⟨⟨a, b⟩, hab⟩
    fin_cases a <;> fin_cases b <;> simp at hab ⊢
  have hfst : ((lowerTriEquiv 2).symm 0).1.1 = 1 := congrArg Prod.fst hpair0
  have hsnd : ((lowerTriEquiv 2).symm 0).1.2 = 0 := congrArg Prod.snd hpair0
  have hadj : ∀ k : Fin 1, 0 < laplacianParamAdjoint 2 S k := by
    intro k
    fin_cases k
    dsimp
    rw [hS_eq, map_smul, Pi.smul_apply, smul_eq_mul, laplacianParamAdjoint_apply, hfst, hsnd]
    norm_num
  have hL_feas : Lstar ∈ feasibleLaplacianSet 2 :=
    (laplacianParam_mem_feasible_iff 2 _).mpr fun _ ↦ by norm_num
  have h01 : (0 : Fin 2) < 1 := Nat.zero_lt_one
  have hL_entries : Lstar 0 0 = 1 / 2 ∧ Lstar 0 1 = -(1 / 2) ∧
      Lstar 1 0 = -(1 / 2) ∧ Lstar 1 1 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [Lstar]; rw [laplacianParam_diag, Fin.sum_univ_two]; simp [h01]
    · dsimp only [Lstar]; rw [laplacianParam_apply_of_lt _ h01]
    · dsimp only [Lstar]; rw [laplacianParam_apply_of_gt _ h01]
    · dsimp only [Lstar]; rw [laplacianParam_diag, Fin.sum_univ_two]; simp [h01]
  have hLJ_eq : Lstar + Jmat 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.add_apply, Jmat_apply, hL_entries.1, hL_entries.2.1,
        hL_entries.2.2.1, hL_entries.2.2.2] <;> norm_num
  have hL_pd : (Lstar + Jmat 2).PosDef := by
    rw [hLJ_eq]
    exact Matrix.PosDef.one
  have hL_conn : Lstar ∈ connectedLaplacianSet 2 :=
    (posDef_add_Jmat_iff_mem_connected (by omega) hL_feas).mp hL_pd
  have hmin0 : ∀ Δ : Matrix (Fin 2) (Fin 2) ℝ, Lstar + Δ ∈ feasibleLaplacianSet 2 →
      proxSubproblemObj 2 S Lstar M 1 1 0 ≤ proxSubproblemObj 2 S Lstar M 1 1 Δ := by
    intro Δ hΔ
    obtain ⟨u, hu, hu_eq⟩ := laplacianParam_surjective_feasible 2 hΔ
    set w : ℝ := u 0
    have hw : 0 ≤ w := hu 0
    have hLΔ_eq : Lstar + Δ = laplacianParam 2 (fun _ ↦ w) := by
      rw [← hu_eq]
      congr 1
      ext k
      fin_cases k
      rfl
    have hΔ_eq : Δ = laplacianParam 2 (fun _ ↦ w - 1 / 2) := by
      have hsub : Lstar + Δ - Lstar = Δ := add_sub_cancel_left _ _
      rw [← hsub, hLΔ_eq]
      change laplacianParam 2 (fun _ ↦ w) - laplacianParam 2 (fun _ ↦ 1 / 2) = _
      rw [← map_sub]
      congr 1
    have hΔ_entries : Δ 0 0 = w - 1 / 2 ∧ Δ 0 1 = -(w - 1 / 2) ∧
        Δ 1 0 = -(w - 1 / 2) ∧ Δ 1 1 = w - 1 / 2 := by
      rw [hΔ_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [laplacianParam_diag, Fin.sum_univ_two]; simp [h01]
      · rw [laplacianParam_apply_of_lt _ h01]
      · rw [laplacianParam_apply_of_gt _ h01]
      · rw [laplacianParam_diag, Fin.sum_univ_two]; simp [h01]
    have hinv_eq : (Lstar + Jmat 2)⁻¹ = 1 := by rw [hLJ_eq, inv_one]
    have htr : (Δ * (S - (Lstar + Jmat 2)⁻¹)).trace = -(w - 1 / 2) := by
      rw [hinv_eq, hS_eq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
      rw [hΔ_entries.1, hΔ_entries.2.2.2]
      norm_num
      ring
    have hquad : (1 / 2 : ℝ) * (Δ.vec ⬝ᵥ M *ᵥ Δ.vec) = 4 * (w - 1 / 2) ^ 2 := by
      dsimp only [M]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.vec,
        hΔ_entries.1, hΔ_entries.2.1, hΔ_entries.2.2.1, hΔ_entries.2.2.2]
      ring
    have hpen_eq : ∀ y : ℝ, mcpMatrixPenalty (n := Fin 2) 1 1 (laplacianParam 2 (fun _ ↦ y)) =
        2 * mcpScalar 1 1 y := by
      intro y
      rw [mcpMatrixPenalty_laplacianParam, mcpVecPenalty_eq_sum]
      simp
    have hG_lhs : proxSubproblemObj 2 S Lstar M 1 1 0 = smoothObj 2 S Lstar + 3 / 4 := by
      rw [proxSubproblemObj_def, Matrix.zero_mul, Matrix.trace_zero, Matrix.vec_zero,
        Matrix.mulVec_zero, dotProduct_zero, mul_zero, add_zero, add_zero, add_zero]
      change smoothObj 2 S Lstar + mcpMatrixPenalty 1 1 (laplacianParam 2 (fun _ ↦ 1 / 2)) = _
      rw [hpen_eq (1 / 2), mcpScalar_of_le (by norm_num)]
      norm_num
    rw [hG_lhs, proxSubproblemObj_def, htr, hquad, hLΔ_eq, hpen_eq w]
    by_cases hw1 : w ≤ 1
    · rw [mcpScalar_of_le (by rw [abs_of_nonneg hw]; linarith), abs_of_nonneg hw]
      nlinarith [sq_nonneg (w - 1 / 2)]
    · push Not at hw1
      rw [mcpScalar_of_gt (by rw [abs_of_pos (by linarith)]; linarith)]
      nlinarith [sq_nonneg (w - 5 / 8)]
  have hstat : StationaryPoint 2 S 1 1 Lstar :=
    lemma2_fixed_point_stationary hL_feas hL_pd one_pos zero_le_one hmin0
  have hstep_succ : ∀ t, L_seq (t + 1) =
      L_seq t + backtrackingStep 2 S (L_seq t) 1 1 (Δ_seq t) (1 / 4) 1 (1 / 2) • Δ_seq t := by
    intro t
    simp [L_seq, Δ_seq]
  refine ⟨hadj, hL_conn, hL_feas, hL_pd,
    fun _ ↦ by rw [sub_self]; exact Matrix.PosSemidef.zero,
    fun _ ↦ by rw [sub_self]; exact Matrix.PosSemidef.zero,
    fun _ ↦ by simpa [L_seq, Δ_seq] using hL_feas,
    fun _ Δ hΔ ↦ hmin0 Δ hΔ,
    hstep_succ, hstat⟩

/-- Explicit application of both `theorem2_exists_stationary_limit_point` and
`theorem2_limit_point_stationary` to the `p = 2` empirical-covariance witness from
`joint_nonvacuity_proxNewton_witness`, deducing both the existence of a stationary limit point in
`\mathcal{L}` and stationarity plus objective convergence at `Lstar`. -/
theorem joint_nonvacuity_applies_theorem2 :
    let x : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]
    let S : Matrix (Fin 2) (Fin 2) ℝ := TauCeti.sampleSecondMoment x
    let Lstar : Matrix (Fin 2) (Fin 2) ℝ := laplacianParam 2 (fun _ ↦ 1 / 2)
    let L_seq : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ Lstar
    (∃ (Lbar : Matrix (Fin 2) (Fin 2) ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (fun j ↦ L_seq (φ j)) atTop (𝓝 Lbar) ∧
      Lbar ∈ connectedLaplacianSet 2 ∧
      StationaryPoint 2 S 1 1 Lbar ∧
      Tendsto (fun t ↦ mcpObj 2 S 1 1 (L_seq t)) atTop (𝓝 (mcpObj 2 S 1 1 Lbar))) ∧
    (Lstar ∈ connectedLaplacianSet 2 ∧
      StationaryPoint 2 S 1 1 Lstar ∧
      Tendsto (fun t ↦ mcpObj 2 S 1 1 (L_seq t)) atTop (𝓝 (mcpObj 2 S 1 1 Lstar))) := by
  intro x S Lstar L_seq
  obtain ⟨hadj, _, hL_feas, hL_pd, hM_lo, hM_hi, hΔ_feas, hΔ_min, hstep_succ, _⟩ :=
    joint_nonvacuity_proxNewton_witness
  have hL₀ : L_seq 0 ∈ feasibleLaplacianSet 2 := hL_feas
  have hL₀pd : (L_seq 0 + Jmat 2).PosDef := hL_pd
  have hexists := theorem2_exists_stationary_limit_point
    (p := 2) (S := S) (γ := 1) (lam := 1) (lamMinM := 2) (lamMaxM := 2)
    (c₁ := 1 / 4) (α₀ := 1) (β := 1 / 2)
    le_rfl one_pos zero_le_one hadj (by norm_num)
    (by norm_num) (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
    hL₀ hL₀pd hM_lo hM_hi hΔ_feas hΔ_min hstep_succ
  have hcluster : MapClusterPt Lstar atTop L_seq :=
    (tendsto_const_nhds : Tendsto L_seq atTop (𝓝 Lstar)).mapClusterPt
  have hstat_lim := theorem2_limit_point_stationary
    (p := 2) (S := S) (γ := 1) (lam := 1) (lamMinM := 2) (lamMaxM := 2)
    (c₁ := 1 / 4) (α₀ := 1) (β := 1 / 2)
    le_rfl one_pos zero_le_one hadj (by norm_num)
    (by norm_num) (by norm_num) one_pos le_rfl (by norm_num) (by norm_num)
    hL₀ hL₀pd hM_lo hM_hi hΔ_feas hΔ_min hstep_succ hcluster
  exact ⟨hexists, hstat_lim⟩

end ConvergenceProof

end Papers.arxiv_2302_06434

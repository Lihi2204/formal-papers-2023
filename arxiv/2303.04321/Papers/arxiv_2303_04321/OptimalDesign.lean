module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyan Wang, Wanchun Liu, Xiangyun Zhou,
   "Splitting Receiver with Multiple Antennas", arXiv:2303.04321 (v1),
   https://arxiv.org/abs/2303.04321. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04321.OptimalDesignReduction

/-!
# Joint Optimal Design of Splitting Ratios & Combining Coefficients
(`arXiv:2303.04321v1`, Section IV & Appendix B)

Global optimality and exact uniqueness characterization of the joint optimization problem
`\eqref{equ:MIopti}` (`Proposition 2`, eqs. `(17)–(19)`) across both
splitting (`\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, `\rho^* = \Upsilon`) and
non-splitting (`\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`, `\rho^* = 1`) regimes.

## Main declarations

- `Papers.arxiv_2303_04321.proposition2_global_opt`:
  Global upper bound `approxMI \le maxApproxMI` over arbitrary heterogeneous splitting vectors
  `\boldsymbol{\rho} \in (0, 1)^K` and non-degenerate combining weights when
  `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`.
- `Papers.arxiv_2303_04321.proposition2_boundary_opt_of_le`:
  Boundary regime global upper bound when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`.
- `Papers.arxiv_2303_04321.proposition2_tendsto_opt_of_le`:
  Boundary attainment `\lim_{\rho \to 1^-} approxMI = maxApproxMI` at the proportional
  channel-power weights when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`.
- `Papers.arxiv_2303_04321.proposition2_opt_iff`:
  Complete optimality characterization (`Proposition 2(i)–(iii)`,
  `\eqref{equ:optCC1}`): `\rho_k^* = \rho^*`, `\alpha_k^* = c_\alpha |\tilde{h}_k|^2`, and
  `\beta_k^* = c_\beta |\tilde{h}_k|^2` (`c_\alpha, c_\beta \ne 0`).

## Source correspondence

- **Section IV (`journal_wanchun.tex:293–350`)**: Optimization problem `\label{equ:MIopti}` (16)
  and Proposition 2 (`\label{proposition:prop4}`, eqs. `(17)–(20)`/`\label{equ:optCC1}`).
- **Appendix B (`journal_wanchun.tex:655–861`)**: Heterogeneous optimality reduction and complete
  uniqueness characterization.

## Formalization notes

In Appendix B (`\eqref{equ:MIendsim32}`, `journal_wanchun.tex:673`, eq. `(B.2)`),
`\partial \kappa / \partial \rho_k` is misprinted with `(1 - \rho_k^2)` instead of `(1 - \rho_k)^2`,
`\eqref{equ:MIendsi31-1}` (`journal_wanchun.tex:841`, eq. `(B.25)`) omits a square on
`\sum |\tilde{h}_{k'}|^2`, and `\eqref{equ:Hess}` (`journal_wanchun.tex:848–859`, eq. `(B.26)`)
writes off-diagonal partials as zero; see `## Formalization Notes` in
`Papers/arxiv_2303_04321/README.md`.
-/

public section

open Filter MeasureTheory Real
open scoped Topology

namespace Papers.arxiv_2303_04321

/-- **Proposition 2 (Global Optimality Over Heterogeneous Splitting Vectors, Section IV &
Appendix B)**:
when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, for any per-antenna splitting ratio
vector `\boldsymbol{\rho} \in (0, 1)^K` and arbitrary non-degenerate combining weights
`\boldsymbol{\alpha}, \boldsymbol{\beta}` (`\sum \alpha_k \ne 0`, `\sum \beta_k \ne 0`),
the high-SNR mutual information is bounded above by `\mathcal{I}_{\max}` in
`\eqref{equ:MIoptimsp1}`. -/
theorem proposition2_global_opt {K : ℕ} {P σ_A σ_cov σ_rec : ℝ} {hAbs ρ α β : Fin K → ℝ}
    (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) (hB' : sumBeta β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α β ≤
      maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
  have hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) := by
    rw [optSplittingRatio_eq_upsilon hcond]
    exact noiseFactorS_pos hA hcov hrec hu0 hu1
  refine approxMI_le_of_noiseFactorS_bound hP hA hcov hrec hρ0 hρ1 hh hA' hB' hS_opt_pos ?_
  intro r hr0 hr1
  rw [optSplittingRatio_eq_upsilon hcond]
  exact noiseFactorS_upsilon_le hA hcov hrec hcond hr0 hr1

/-- **Proposition 2 (Boundary Regime `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`
Over Heterogeneous Splitting Vectors, `\eqref{equ:oprhosp1-2}`)**:
when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2`, `\mathcal{I}_{\max}` (attained in
the limit `\rho_k \to 1`) bounds the high-SNR mutual information for all heterogeneous splitting
vectors `\boldsymbol{\rho} \in (0, 1)^K` and arbitrary non-degenerate combining weights. -/
theorem proposition2_boundary_opt_of_le {K : ℕ} {P σ_A σ_cov σ_rec : ℝ} {hAbs ρ α β : Fin K → ℝ}
    (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) (hB' : sumBeta β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α β ≤
      maxApproxMI P σ_A σ_cov σ_rec hAbs := by
  have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
    rw [optSplittingRatio_def]
    exact ite_eq_right (not_lt.mpr hcond)
  have hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) := by
    rw [hρ_opt, noiseFactorS_one]
    positivity
  have h_tendsto_one := tendsto_noiseFactorS_nhdsLT_one (σ_A := σ_A) hcov hrec
  have h_anti := noiseFactorS_strictAntiOn_Ioo_of_le hA hcov hrec hcond
  refine approxMI_le_of_noiseFactorS_bound hP hA hcov hrec hρ0 hρ1 hh hA' hB' hS_opt_pos ?_
  intro r hr0 hr1
  rw [hρ_opt, noiseFactorS_one]
  refine le_of_tendsto h_tendsto_one ?_
  filter_upwards [Ioo_mem_nhdsLT hr1] with x hx
  exact (h_anti ⟨hr0, hr1⟩ ⟨lt_trans hr0 hx.1, hx.2⟩ hx.1).le

private lemma proposition2_tendsto_opt_of_le_pos {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hcα : c_α ≠ 0) (hcβ : 0 < c_β) :
    Tendsto
      (fun ρ : ℝ ↦
        approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * hAbs k ^ 2)
          (fun k ↦ c_β * hAbs k ^ 2))
      (𝓝[<] 1) (nhds (maxApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  have hρ_opt : optSplittingRatio σ_A σ_cov σ_rec = 1 := by
    rw [optSplittingRatio_def]
    exact ite_eq_right (not_lt.mpr hcond)
  have hB : 0 < sumBeta (fun k ↦ c_β * hAbs k ^ 2) := by
    rw [sumBeta_def, ← Finset.mul_sum]
    exact mul_pos hcβ hH
  have hnum :
      ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2 = c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by
    calc
      ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2
        = ∑ k : Fin K, c_β ^ 2 * hAbs k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          field_simp [(hh k).ne']
      _ = c_β ^ 2 * ∑ k : Fin K, hAbs k ^ 2 := by rw [← Finset.mul_sum]
  have hW : 0 < ∑ k : Fin K, (c_β * hAbs k ^ 2) ^ 2 / hAbs k ^ 2 := by rw [hnum]; positivity
  have hg : gCombiningGain hAbs (fun k ↦ c_β * hAbs k ^ 2) =
      Real.logb 2 (∑ k : Fin K, hAbs k ^ 2) := by
    rw [gCombiningGain_def]
    have hsum : ∑ k : Fin K, c_β * hAbs k ^ 2 = c_β * ∑ k : Fin K, hAbs k ^ 2 := by
      rw [← Finset.mul_sum]
    rw [hnum, hsum, Real.logb_mul (sq_pos_of_pos hcβ).ne' hH.ne',
      Real.logb_mul hcβ.ne' hH.ne', sq c_β, Real.logb_mul hcβ.ne' hcβ.ne']
    ring
  have h_ev :
      (fun ρ : ℝ ↦
          approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * hAbs k ^ 2)
            (fun k ↦ c_β * hAbs k ^ 2)) =ᶠ[𝓝[<] 1]
        fun ρ : ℝ ↦
          Real.logb 2 (∑ k : Fin K, P * hAbs k ^ 2) -
            (1 / 2 : ℝ) * Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ) := by
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)] with ρ hρ
    have hα_rel : (fun k ↦ c_α * hAbs k ^ 2) = fun k ↦ (c_α / c_β) * (c_β * hAbs k ^ 2) := by
      ext k; field_simp [hcβ.ne']
    rw [hα_rel, approxMI_uniform_rho_proportional hP hA hcov hrec hρ.1 hρ.2 hh
      (div_ne_zero hcα hcβ.ne') hB hW, hg, ← Finset.mul_sum, Real.logb_mul hP.ne' hH.ne']
    ring
  rw [tendsto_congr' h_ev, maxApproxMI_def, hρ_opt, noiseFactorS_one]
  have hS1_pos : (0 : ℝ) < (σ_cov ^ 2 + σ_A ^ 2) ^ 2 := by positivity
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.logb 2 x) ((σ_cov ^ 2 + σ_A ^ 2) ^ 2) := by
    simp only [Real.logb]
    exact (Real.continuousAt_log hS1_pos.ne').div_const _
  exact tendsto_const_nhds.sub
    (tendsto_const_nhds.mul (hcont.tendsto.comp (tendsto_noiseFactorS_nhdsLT_one hcov hrec)))

/-- **Proposition 2 (Boundary Regime Attainment,
`\eqref{equ:oprhosp1-2}`)**: when `\sigma_{\mathrm{cov}}^2 \le 4\sigma_{\mathrm{rec}}^2` and
`\alpha_k^* = c_\alpha |\tilde{h}_k|^2`, `\beta_k^* = c_\beta |\tilde{h}_k|^2`,
`approxMI` converges to `maxApproxMI` as `\rho \to 1^-`. -/
theorem proposition2_tendsto_opt_of_le {K : ℕ} {P σ_A σ_cov σ_rec c_α c_β : ℝ}
    {hAbs : Fin K → ℝ} (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : σ_cov ^ 2 ≤ 4 * σ_rec ^ 2) (hh : ∀ k, 0 < hAbs k)
    (hH : 0 < ∑ k : Fin K, hAbs k ^ 2) (hcα : c_α ≠ 0) (hcβ : c_β ≠ 0) :
    Tendsto
      (fun ρ : ℝ ↦
        approxMI P σ_A σ_cov σ_rec hAbs (fun _ ↦ ρ) (fun k ↦ c_α * hAbs k ^ 2)
          (fun k ↦ c_β * hAbs k ^ 2))
      (𝓝[<] 1) (nhds (maxApproxMI P σ_A σ_cov σ_rec hAbs)) := by
  rcases lt_or_gt_of_ne hcβ with hcβ_neg | hcβ_pos
  · have hneg : (fun k ↦ c_β * hAbs k ^ 2) = fun k ↦ -((-c_β) * hAbs k ^ 2) := by
      ext k; ring
    simp_rw [hneg, approxMI_neg_beta]
    exact proposition2_tendsto_opt_of_le_pos hP hA hcov hrec hcond hh hH hcα (neg_pos.mpr hcβ_neg)
  · exact proposition2_tendsto_opt_of_le_pos hP hA hcov hrec hcond hh hH hcα hcβ_pos

/-- **Proposition 2 (Complete Optimality Characterization,
eqs. `(17)–(20)`, `\eqref{equ:optCC1}`)**:
when `\sigma_{\mathrm{cov}}^2 > 4\sigma_{\mathrm{rec}}^2`, a feasible receiver configuration
`(\boldsymbol{\rho}, \boldsymbol{\alpha}, \boldsymbol{\beta})` with `\rho_k \in (0, 1)`,
`\sum \alpha_k \ne 0`, and `\sum \beta_k \ne 0` achieves `\mathcal{I}_{\max}` if and only if
1. all antennas share the identical optimal splitting ratio `\rho_k = \rho^* = \Upsilon`, and
2. `\alpha_k = c_\alpha |\tilde{h}_k|^2` and `\beta_k = c_\beta |\tilde{h}_k|^2` for nonzero
   constants `c_\alpha, c_\beta`. -/
theorem proposition2_opt_iff {K : ℕ} {P σ_A σ_cov σ_rec : ℝ} {hAbs ρ α β : Fin K → ℝ}
    (hP : 0 < P) (hA : 0 < σ_A) (hcov : 0 < σ_cov) (hrec : 0 < σ_rec)
    (hcond : 4 * σ_rec ^ 2 < σ_cov ^ 2) (hρ0 : ∀ k, 0 < ρ k) (hρ1 : ∀ k, ρ k < 1)
    (hh : ∀ k, 0 < hAbs k) (hA' : sumAlpha α ≠ 0) (hB' : sumBeta β ≠ 0) :
    approxMI P σ_A σ_cov σ_rec hAbs ρ α β = maxApproxMI P σ_A σ_cov σ_rec hAbs ↔
      (∀ k, ρ k = optSplittingRatio σ_A σ_cov σ_rec) ∧
        ∃ c_α c_β : ℝ, c_α ≠ 0 ∧ c_β ≠ 0 ∧
          (∀ k, α k = c_α * hAbs k ^ 2) ∧ (∀ k, β k = c_β * hAbs k ^ 2) := by
  have hH_pos : 0 < ∑ k : Fin K, hAbs k ^ 2 := hetero_H_pos hh hA'
  refine ⟨fun heq ↦ ?_, ?_⟩
  · set H : ℝ := ∑ k : Fin K, hAbs k ^ 2
    set Sx : ℝ := heteroSx hAbs α
    set U : ℝ := heteroU hAbs ρ α
    set V : ℝ := heteroV hAbs ρ β
    set ρ_bar : ℝ := heteroEffectiveRho hAbs ρ α
    set A : ℝ := paramA P σ_cov σ_rec hAbs ρ α β
    set t_bar : ℝ := heteroTBar σ_cov σ_rec ρ_bar
    set VQ : ℝ := heteroVQ P σ_A σ_cov hAbs ρ α
    set VIM : ℝ := heteroVIM P σ_A σ_cov σ_rec hAbs ρ α β
    have hU_pos : 0 < U := heteroU_pos hρ0 hρ1 hh hA'
    have hV_pos : 0 < V := heteroV_pos hρ0 hρ1 hh hB'
    have hH_ne : (∑ k : Fin K, hAbs k ^ 2) ≠ 0 := hH_pos.ne'
    have hU_ne : heteroU hAbs ρ α ≠ 0 := hU_pos.ne'
    obtain ⟨hρb0, hρb1⟩ := heteroEffectiveRho_mem_Ioo hρ0 hρ1 hh hA' hB'
    have hU_rho : U = 1 / (H * ρ_bar) := by
      dsimp only [ρ_bar, H, U]
      rw [heteroEffectiveRho_def]
      field_simp [hH_ne, hU_ne]
    obtain ⟨hVQ_pos, hVIM_pos, hVQ_eq, hVIM_term1, hdiv_le, hVQ_lb, hVIM_lb, hprod_eq, hA_sq,
      hlog_mono, happrox⟩ := hetero_reduction_ineqs (P := P) (σ_A := σ_A) (σ_cov := σ_cov)
      (σ_rec := σ_rec) hP hA hcov hrec hρ0 hρ1 hh hA' hB'
    obtain ⟨⟨hu0, hu1⟩, _⟩ := upsilonRoot_mem_Ioo_and_phiRoot_gt_one hA hcov hrec hcond
    have hS_ρ_pos : 0 < noiseFactorS σ_A σ_cov σ_rec ρ_bar :=
      noiseFactorS_pos hA hcov hrec hρb0 hρb1
    have hS_opt_pos : 0 < noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) := by
      rw [optSplittingRatio_eq_upsilon hcond]
      exact noiseFactorS_pos hA hcov hrec hu0 hu1
    have hS_opt :
        noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) ≤
          noiseFactorS σ_A σ_cov σ_rec ρ_bar := by
      rw [optSplittingRatio_eq_upsilon hcond]
      exact noiseFactorS_upsilon_le hA hcov hrec hcond hρb0 hρb1
    have hlog_S :
        Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) ≤
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) :=
      (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos).mpr hS_opt
    have hPH : ∑ k : Fin K, P * hAbs k ^ 2 = P * H := by rw [← Finset.mul_sum]
    have heq2 :
        (1 / 2 : ℝ) * Real.logb 2 (1 + A ^ 2) -
            (1 / 2 : ℝ) * Real.logb 2 VQ - (1 / 2 : ℝ) * Real.logb 2 VIM =
          Real.logb 2 (P * H) -
            (1 / 2 : ℝ) *
              Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) := by
      dsimp only [A, VQ, VIM]
      rw [← happrox, heq, maxApproxMI_def, hPH]
    have hlog_S_eq :
        Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec)) =
          Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar) := by
      linarith only [heq2, hlog_mono, hlog_S]
    have hS_eq :
        noiseFactorS σ_A σ_cov σ_rec (optSplittingRatio σ_A σ_cov σ_rec) =
          noiseFactorS σ_A σ_cov σ_rec ρ_bar :=
      Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hS_opt_pos hS_ρ_pos hlog_S_eq
    rw [optSplittingRatio_eq_upsilon hcond] at hS_eq
    have hρb_eq : ρ_bar = upsilonRoot σ_A σ_cov σ_rec :=
      (noiseFactorS_upsilon_eq_iff hA hcov hrec hcond hρb0 hρb1).mp hS_eq
    have hlog_prod_eq :
        Real.logb 2 (1 + A ^ 2) +
            (-2 * Real.logb 2 (P * H) + Real.logb 2 (noiseFactorS σ_A σ_cov σ_rec ρ_bar)) =
          Real.logb 2 VQ + Real.logb 2 VIM := by
      linarith only [heq2, hlog_S_eq]
    have h1A : 0 < 1 + A ^ 2 := by positivity
    have h1t : 0 < 1 + t_bar := by dsimp only [t_bar]; rw [heteroTBar_def]; positivity
    have hprod_val_pos :
        0 < (1 + A ^ 2) * ((1 / (P * H)) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) := by
      positivity
    have hprod_vq_pos : 0 < VQ * VIM := mul_pos hVQ_pos hVIM_pos
    have hprod_eq' :
        (1 + A ^ 2) * ((1 / (P * H)) ^ 2 * noiseFactorS σ_A σ_cov σ_rec ρ_bar) = VQ * VIM := by
      refine Real.logb_injOn_pos (by norm_num : (1 : ℝ) < 2) hprod_val_pos hprod_vq_pos ?_
      rw [one_div ((P * H)), Real.logb_mul h1A.ne'
          (mul_pos (sq_pos_of_pos (inv_pos.mpr (mul_pos hP hH_pos))) hS_ρ_pos).ne',
        Real.logb_mul (sq_pos_of_pos (inv_pos.mpr (mul_pos hP hH_pos))).ne' hS_ρ_pos.ne',
        Real.logb_pow, Real.logb_inv,
        Real.logb_mul hVQ_pos.ne' hVIM_pos.ne']
      norm_num
      linarith only [hlog_prod_eq]
    set L1 : ℝ := (1 / (P * H)) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar)
    set L2 : ℝ := ((1 + A ^ 2) / (P * H)) * (σ_A ^ 2 + (σ_cov ^ 2 / ρ_bar) / (1 + t_bar))
    have hL1_pos : 0 < L1 := by positivity
    have hL2_pos : 0 < L2 := by positivity
    have hL12_eq : L1 * L2 = VQ * VIM := by dsimp only [L1, L2]; rw [hprod_eq, hprod_eq']
    have hVQ_eq_L1 : L1 = VQ := by
      refine le_antisymm hVQ_lb (not_lt.mp fun hlt ↦ ?_)
      have h1 : L1 * L2 < VQ * L2 := mul_lt_mul_of_pos_right hlt hL2_pos
      have h2 : VQ * L2 ≤ VQ * VIM := mul_le_mul_of_nonneg_left hVIM_lb hVQ_pos.le
      linarith only [h1, h2, hL12_eq]
    have hVIM_eq_L2 : L2 = VIM := by
      refine le_antisymm hVIM_lb (not_lt.mp fun hlt ↦ ?_)
      have h1 : L1 * L2 < L1 * VIM := mul_lt_mul_of_pos_left hlt hL1_pos
      have h2 : L1 * VIM ≤ VQ * VIM := mul_le_mul_of_nonneg_right hVQ_lb hVIM_pos.le
      linarith only [h1, h2, hL12_eq]
    have hSx_eq_inv : 1 / Sx = H := by
      have hVQ_eq' : VQ = Sx / P * σ_A ^ 2 + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := hVQ_eq
      have h1 : (1 / H) * (σ_A ^ 2 / P) = Sx * (σ_A ^ 2 / P) := by
        have hv := hVQ_eq_L1
        dsimp only [L1] at hv
        rw [hVQ_eq'] at hv
        have hlin :
            (1 / H) * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) =
              Sx * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
          calc
            (1 / H) * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)
              = 1 / (P * H) * (σ_A ^ 2 + σ_cov ^ 2 / ρ_bar) := by ring
            _ = Sx / P * σ_A ^ 2 + 1 / (P * H) * (σ_cov ^ 2 / ρ_bar) := hv
            _ = Sx * (σ_A ^ 2 / P) + (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by ring
        linarith only [hlin]
      have hfac_ne : σ_A ^ 2 / P ≠ 0 := by positivity
      have h1H : 1 / H = Sx := mul_right_cancel₀ hfac_ne h1
      rw [← h1H, one_div_one_div]
    have hx_prop : ∀ i j : Fin K,
        (α i / (sumAlpha α * hAbs i)) / hAbs i = (α j / (sumAlpha α * hAbs j)) / hAbs j := by
      have h := (hetero_Sx_cs_and_iff hh hA').2.mp hSx_eq_inv
      intro i j
      have hij := h i j
      have h1 : (α i / (sumAlpha α * hAbs i) * hAbs i) / hAbs i ^ 2 =
          (α i / (sumAlpha α * hAbs i)) / hAbs i := by
        field_simp [hA', (hh i).ne']
      have h2 : (α j / (sumAlpha α * hAbs j) * hAbs j) / hAbs j ^ 2 =
          (α j / (sumAlpha α * hAbs j)) / hAbs j := by
        field_simp [hA', (hh j).ne']
      rw [← h1, ← h2]
      exact hij
    have hx_val : ∀ k : Fin K, α k / (sumAlpha α * hAbs k) = hAbs k / H := by
      intro k
      have hx_sum : ∑ j : Fin K, (α j / (sumAlpha α * hAbs j)) * hAbs j = 1 := by
        calc
          ∑ j : Fin K, (α j / (sumAlpha α * hAbs j)) * hAbs j = ∑ j : Fin K, α j / sumAlpha α :=
            Finset.sum_congr rfl fun j _ ↦ by field_simp [hA', (hh j).ne']
          _ = (∑ j : Fin K, α j) / sumAlpha α := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [← sumAlpha_def]; exact div_self hA'
      have hsum_k :
          (∑ j : Fin K, hAbs j ^ 2) * ((α k / (sumAlpha α * hAbs k)) / hAbs k) = 1 := by
        calc
          (∑ j : Fin K, hAbs j ^ 2) * ((α k / (sumAlpha α * hAbs k)) / hAbs k)
            = ∑ j : Fin K, hAbs j ^ 2 * ((α k / (sumAlpha α * hAbs k)) / hAbs k) :=
              Finset.sum_mul _ _ _
          _ = ∑ j : Fin K, hAbs j ^ 2 * ((α j / (sumAlpha α * hAbs j)) / hAbs j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hx_prop k j]
          _ = ∑ j : Fin K, (α j / (sumAlpha α * hAbs j)) * hAbs j :=
              Finset.sum_congr rfl fun j _ ↦ by field_simp [hA', (hh j).ne']
          _ = 1 := hx_sum
      have hmul := congrArg (· * hAbs k) hsum_k
      rw [mul_assoc, div_mul_cancel₀ _ (hh k).ne', one_mul] at hmul
      rw [div_eq_div_iff (mul_ne_zero hA' (hh k).ne') hH_pos.ne']
      calc
        α k * H = ((∑ j : Fin K, hAbs j ^ 2) * (α k / (sumAlpha α * hAbs k))) *
            (sumAlpha α * hAbs k) := by
          change α k * ∑ j : Fin K, hAbs j ^ 2 = _
          field_simp [hA', (hh k).ne']
        _ = hAbs k * (sumAlpha α * hAbs k) := by rw [hmul]
    have hA_eq_t : A ^ 2 = t_bar := by
      have hv := hVIM_eq_L2
      dsimp only [L2] at hv
      have hterm2_eq :
          ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) =
            (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
        rw [mul_add] at hv
        have hle2 :
            ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) ≤
              (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by
          have hfac : 0 ≤ (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := by positivity
          calc
            ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar))
              = ((1 + A ^ 2) / (1 + t_bar)) * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)) := by ring
            _ ≤ 1 * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)) :=
                mul_le_mul_of_nonneg_right hdiv_le hfac
            _ = (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) := one_mul _
        linarith only [hVIM_term1, hv, hle2]
      have hfac_ne : (1 / (P * H)) * (σ_cov ^ 2 / ρ_bar) ≠ 0 := by positivity
      have hdiv_eq : (1 + A ^ 2) / (1 + t_bar) = 1 := by
        apply mul_right_cancel₀ hfac_ne
        calc
          ((1 + A ^ 2) / (1 + t_bar)) * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar))
            = ((1 + A ^ 2) / (P * H)) * ((σ_cov ^ 2 / ρ_bar) / (1 + t_bar)) := by ring
          _ = 1 * ((1 / (P * H)) * (σ_cov ^ 2 / ρ_bar)) := by rw [hterm2_eq, one_mul]
      have h1_eq : 1 + A ^ 2 = 1 + t_bar := (div_eq_one_iff_eq h1t.ne').mp hdiv_eq
      linarith only [h1_eq]
    have hUV_eq : 1 / U + 1 / V = H := by
      have ha := hA_eq_t
      dsimp only [A] at ha
      dsimp only [U, V] at ha ⊢
      rw [hA_sq, div_eq_mul_one_div (heteroU hAbs ρ α) (heteroV hAbs ρ β)] at ha
      have hU_rho' : heteroU hAbs ρ α = 1 / (H * ρ_bar) := hU_rho
      rw [hU_rho'] at ha
      have hc_ne : σ_cov ^ 2 / (2 * σ_rec ^ 2) ≠ 0 := by positivity
      have h_inner : (1 / (H * ρ_bar)) * (1 / heteroV hAbs ρ β) = (1 - ρ_bar) / ρ_bar := by
        apply mul_left_cancel₀ hc_ne
        have ht_def : (σ_cov ^ 2 / (2 * σ_rec ^ 2)) * ((1 - ρ_bar) / ρ_bar) = t_bar := by
          dsimp only [t_bar]
          rw [heteroTBar_def]
          ring
        linarith only [ha, ht_def]
      have hV_eq_inv : 1 / heteroV hAbs ρ β = H * (1 - ρ_bar) := by
        have hmul : (1 / (H * ρ_bar)) * (1 / heteroV hAbs ρ β) * (H * ρ_bar) =
            ((1 - ρ_bar) / ρ_bar) * (H * ρ_bar) := congrArg (· * (H * ρ_bar)) h_inner
        have hL : (1 / (H * ρ_bar)) * (1 / heteroV hAbs ρ β) * (H * ρ_bar) =
            1 / heteroV hAbs ρ β := by
          rw [mul_right_comm, one_div_mul_cancel (mul_ne_zero hH_pos.ne' hρb0.ne'), one_mul]
        have hR : ((1 - ρ_bar) / ρ_bar) * (H * ρ_bar) = H * (1 - ρ_bar) := by
          have hρb_ne : ρ_bar ≠ 0 := hρb0.ne'
          field_simp [hρb_ne]
        linarith only [hmul, hL, hR]
      have hU_eq_inv : 1 / heteroU hAbs ρ α = H * ρ_bar := by rw [hU_rho', one_div_one_div]
      linarith only [hV_eq_inv, hU_eq_inv]
    have hsum_UV :
        (∑ k : Fin K, ρ k * hAbs k ^ 2) + (∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2) = H := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hU_cs := (hetero_U_cs_and_iff hρ0 hρ1 hh hA').1
    have hV_cs := (hetero_V_cs_and_iff hρ0 hρ1 hh hB').1
    have hU_cs_eq : 1 / U = ∑ k : Fin K, ρ k * hAbs k ^ 2 := by
      linarith only [hU_cs, hV_cs, hUV_eq, hsum_UV]
    have hV_cs_eq : 1 / V = ∑ k : Fin K, (1 - ρ k) * hAbs k ^ 2 := by
      linarith only [hU_cs, hV_cs, hUV_eq, hsum_UV]
    have hρ_const : ∀ i j : Fin K, ρ i = ρ j := by
      have h := (hetero_U_cs_and_iff hρ0 hρ1 hh hA').2.mp hU_cs_eq
      intro i j
      have hij := h i j
      have h1 : (α i / (sumAlpha α * hAbs i) * hAbs i) / (ρ i * hAbs i ^ 2) =
          1 / (H * ρ i) := by
        have hxi := hx_val i
        field_simp [hA', (hh i).ne', (hρ0 i).ne', hH_pos.ne'] at hxi ⊢
        linarith only [hxi]
      have h2 : (α j / (sumAlpha α * hAbs j) * hAbs j) / (ρ j * hAbs j ^ 2) =
          1 / (H * ρ j) := by
        have hxj := hx_val j
        field_simp [hA', (hh j).ne', (hρ0 j).ne', hH_pos.ne'] at hxj ⊢
        linarith only [hxj]
      rw [h1, h2, div_eq_div_iff (mul_ne_zero hH_pos.ne' (hρ0 i).ne')
        (mul_ne_zero hH_pos.ne' (hρ0 j).ne')] at hij
      exact mul_left_cancel₀ hH_pos.ne' (by linarith only [hij])
    have hρ_all : ∀ k : Fin K, ρ k = optSplittingRatio σ_A σ_cov σ_rec := by
      intro k
      have hsum_ρ : H * ρ k = ∑ j : Fin K, ρ j * hAbs j ^ 2 := by
        calc
          H * ρ k = ∑ j : Fin K, hAbs j ^ 2 * ρ k := by
            change (∑ j : Fin K, hAbs j ^ 2) * ρ k = _
            exact Finset.sum_mul _ _ _
          _ = ∑ j : Fin K, ρ j * hAbs j ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hρ_const k j, mul_comm]
      have h1 : H * ρ k = H * ρ_bar := by
        have hU_inv : 1 / U = H * ρ_bar := by rw [hU_rho, one_div_one_div]
        linarith only [hU_cs_eq, hU_inv, hsum_ρ]
      rw [optSplittingRatio_eq_upsilon hcond, ← hρb_eq]
      exact mul_left_cancel₀ hH_pos.ne' h1
    have hy_prop : ∀ i j : Fin K,
        (β i / (sumBeta β * hAbs i)) / hAbs i = (β j / (sumBeta β * hAbs j)) / hAbs j := by
      have h := (hetero_V_cs_and_iff hρ0 hρ1 hh hB').2.mp hV_cs_eq
      intro i j
      have hij := h i j
      have hρi : 1 - ρ i = 1 - optSplittingRatio σ_A σ_cov σ_rec := by rw [hρ_all i]
      have hρj : 1 - ρ j = 1 - optSplittingRatio σ_A σ_cov σ_rec := by rw [hρ_all j]
      have h1 : (β i / (sumBeta β * hAbs i) * hAbs i) / ((1 - ρ i) * hAbs i ^ 2) =
          ((β i / (sumBeta β * hAbs i)) / hAbs i) / (1 - optSplittingRatio σ_A σ_cov σ_rec) := by
        rw [hρi]
        field_simp [hB', (hh i).ne', (sub_pos.mpr (hρ1 i)).ne']
      have h2 : (β j / (sumBeta β * hAbs j) * hAbs j) / ((1 - ρ j) * hAbs j ^ 2) =
          ((β j / (sumBeta β * hAbs j)) / hAbs j) / (1 - optSplittingRatio σ_A σ_cov σ_rec) := by
        rw [hρj]
        field_simp [hB', (hh j).ne', (sub_pos.mpr (hρ1 j)).ne']
      have h1_ne : 1 - optSplittingRatio σ_A σ_cov σ_rec ≠ 0 := by
        rw [← hρi]
        exact (sub_pos.mpr (hρ1 i)).ne'
      rw [h1, h2] at hij
      exact (div_left_inj₀ h1_ne).mp hij
    have hy_val : ∀ k : Fin K, β k / (sumBeta β * hAbs k) = hAbs k / H := by
      intro k
      have hy_sum : ∑ j : Fin K, (β j / (sumBeta β * hAbs j)) * hAbs j = 1 := by
        calc
          ∑ j : Fin K, (β j / (sumBeta β * hAbs j)) * hAbs j = ∑ j : Fin K, β j / sumBeta β :=
            Finset.sum_congr rfl fun j _ ↦ by field_simp [hB', (hh j).ne']
          _ = (∑ j : Fin K, β j) / sumBeta β := (Finset.sum_div _ _ _).symm
          _ = 1 := by rw [← sumBeta_def]; exact div_self hB'
      have hsum_k :
          (∑ j : Fin K, hAbs j ^ 2) * ((β k / (sumBeta β * hAbs k)) / hAbs k) = 1 := by
        calc
          (∑ j : Fin K, hAbs j ^ 2) * ((β k / (sumBeta β * hAbs k)) / hAbs k)
            = ∑ j : Fin K, hAbs j ^ 2 * ((β k / (sumBeta β * hAbs k)) / hAbs k) :=
              Finset.sum_mul _ _ _
          _ = ∑ j : Fin K, hAbs j ^ 2 * ((β j / (sumBeta β * hAbs j)) / hAbs j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hy_prop k j]
          _ = ∑ j : Fin K, (β j / (sumBeta β * hAbs j)) * hAbs j :=
              Finset.sum_congr rfl fun j _ ↦ by field_simp [hB', (hh j).ne']
          _ = 1 := hy_sum
      have hmul := congrArg (· * hAbs k) hsum_k
      rw [mul_assoc, div_mul_cancel₀ _ (hh k).ne', one_mul] at hmul
      rw [div_eq_div_iff (mul_ne_zero hB' (hh k).ne') hH_pos.ne']
      calc
        β k * H = ((∑ j : Fin K, hAbs j ^ 2) * (β k / (sumBeta β * hAbs k))) *
            (sumBeta β * hAbs k) := by
          change β k * ∑ j : Fin K, hAbs j ^ 2 = _
          field_simp [hB', (hh k).ne']
        _ = hAbs k * (sumBeta β * hAbs k) := by rw [hmul]
    refine ⟨hρ_all, sumAlpha α / H, sumBeta β / H, div_ne_zero hA' hH_pos.ne',
      div_ne_zero hB' hH_pos.ne', fun k ↦ ?_, fun k ↦ ?_⟩
    · have hk := hx_val k
      rw [div_eq_div_iff (mul_ne_zero hA' (hh k).ne') hH_pos.ne'] at hk
      calc
        α k = (α k * H) / H := (mul_div_cancel_right₀ _ hH_pos.ne').symm
        _ = (hAbs k * (sumAlpha α * hAbs k)) / H := by rw [hk]
        _ = sumAlpha α / H * hAbs k ^ 2 := by ring
    · have hk := hy_val k
      rw [div_eq_div_iff (mul_ne_zero hB' (hh k).ne') hH_pos.ne'] at hk
      calc
        β k = (β k * H) / H := (mul_div_cancel_right₀ _ hH_pos.ne').symm
        _ = (hAbs k * (sumBeta β * hAbs k)) / H := by rw [hk]
        _ = sumBeta β / H * hAbs k ^ 2 := by ring
  · rintro ⟨hρ_all, c_α, c_β, hcα, hcβ, hα_all, hβ_all⟩
    have hρ_fun : ρ = fun _ ↦ optSplittingRatio σ_A σ_cov σ_rec := funext hρ_all
    have hα_fun : α = fun k ↦ c_α * hAbs k ^ 2 := funext hα_all
    have hβ_fun : β = fun k ↦ c_β * hAbs k ^ 2 := funext hβ_all
    rw [hρ_fun, hα_fun, hβ_fun]
    exact proposition2_eval_opt hP hA hcov hrec hcond hh hH_pos hcα hcβ

end Papers.arxiv_2303_04321

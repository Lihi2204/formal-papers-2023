module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marios Papachristou, M. Amin Rahimian,
   "Differentially Private Distributed Estimation and Learning", arXiv:2306.15865 (v1),
   https://arxiv.org/abs/2306.15865v1, DOI: https://doi.org/10.1080/24725854.2024.2337068.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2306_15865.OnlineLearning

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Heterogeneous Privacy Budgets

This module formalizes Appendix C.3 and Table 2 of Marios Papachristou and M. Amin Rahimian,
*Differentially Private Distributed Estimation and Learning* (`arXiv:2306.15865v1`), covering
heterogeneous Table 2 bounds (MVUE and online Signal/Network DP), joint eavesdropper privacy,
centralized water-filling optimality with Proposition C.3 and Table 2 errata, and
local-neighborhood allocation.

## Main declarations

- `Papers.arxiv_2306_15865.heterogeneous_mvue_totalError_laplace`,
  `Papers.arxiv_2306_15865.heterogeneous_mvue_networkDP_totalError_laplace`,
  `Papers.arxiv_2306_15865.erratum_table2_mvue_missing_sqrt_n`,
  `Papers.arxiv_2306_15865.heterogeneous_onlineSignalDP_totalError_laplace`,
  `Papers.arxiv_2306_15865.heterogeneous_onlineNetworkDP_totalError_laplace`: Table 2 bounds and
  counterexample to Table 2's omitted $\sqrt{n}$ CoD factor.
- `Papers.arxiv_2306_15865.heteroProductLaplace`,
  `Papers.arxiv_2306_15865.heteroProductLaplace_isApproxIndistinguishable`: global privacy.
- `Papers.arxiv_2306_15865.heteroPrivacyObj`,
  `Papers.arxiv_2306_15865.IsHeteroBudgetFeasible`,
  `Papers.arxiv_2306_15865.waterfillingBudget`,
  `Papers.arxiv_2306_15865.paperClosedFormBudget`,
  `Papers.arxiv_2306_15865.erratum_propC3_closed_form_suboptimal`,
  `Papers.arxiv_2306_15865.erratum_propC3_ratio_le_one_fails`,
  `Papers.arxiv_2306_15865.heteroBudget_waterfilling_existsUnique`,
  `Papers.arxiv_2306_15865.heteroBudget_isMinOn_of_waterfilling`,
  `Papers.arxiv_2306_15865.heteroBudget_lower_bound`: centralized Prop C.3 & errata.
- `Papers.arxiv_2306_15865.IsLocalHeteroBudgetFeasible`,
  `Papers.arxiv_2306_15865.isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible`,
  `Papers.arxiv_2306_15865.convexOn_heteroPrivacyObj`,
  `Papers.arxiv_2306_15865.convex_isLocalHeteroBudgetFeasible`,
  `Papers.arxiv_2306_15865.heteroBudget_joint_witness`: local problem and $K_2$ witness.

## Source correspondence

From `linear_updates.tex` (`arXiv:2306.15865v1`, Appendix C.3,
lines 939--1050): `\label{tab:detailed_bounds_heterogeneous}`, and
`\label{supp:eq:heterogeneous_eps_nbr}`.

## Formalization Notes

1. Table `\label{tab:detailed_bounds_heterogeneous}` (line 952, MVUE) writes
   $O((\beta^\star)^t M_n + (1 + (\beta^\star)^t)\sum_i \Delta_i/\varepsilon_i)$, omitting the
   $\sqrt{n}$ factor on $(\beta^\star)^t M_n$ (`erratum_table2_mvue_missing_sqrt_n`).
2. In Proposition `\label{proposition:benefit-of-heterogenity}` (lines 1030--1038), the closed form
   $\min\{\varepsilon_{i,\max}, n\varepsilon\sqrt{\Delta_i}/\sum_j\sqrt{\Delta_j}\}$
   is strictly suboptimal when a cap binds while $\sum_i x_i \le n\varepsilon$ remains slack
   (`erratum_propC3_closed_form_suboptimal`); exact water-filling
   $\min\{\varepsilon_{i,\max}, \sqrt{\Delta_i/\lambda}\}$ is the unique minimizer.
3. The ratio bound $\sum_i(\Delta_i/x_i^\star)/\sum_i(\Delta_i/\varepsilon)\le 1$ requires
   $\varepsilon \le \varepsilon_{i,\max}$ for all $i$ (`erratum_propC3_ratio_le_one_fails`).
-/

public section

namespace Papers.arxiv_2306_15865

open MeasureTheory ProbabilityTheory Matrix SimpleGraph TauCeti.Probability
open scoped InnerProductSpace

/-! ### 1. Heterogeneous Table 2 Error Bounds (`tab:detailed_bounds_heterogeneous`) -/

private lemma sqrt_sum_sq_le_sum {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i : ι, 0 ≤ f i) :
    Real.sqrt (∑ i : ι, f i ^ 2) ≤ ∑ i : ι, f i :=
  Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ hf i,
    Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ hf i⟩

private lemma mvue_cop_bound_tight {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S) {d : Fin n → Ω → ℝ}
    (hL2 : ∀ i : Fin n, MemLp (d i) 2 P) (hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ ↦ nonPrivateMVUE A ξ s t) ≤
      (1 + spectralBeta A hA ^ t) * Real.sqrt (∑ j : Fin n, variance (d j) P) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have hβ_nn := spectralBeta_nonneg A hA
  have hL2_norm : MemLp (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) 2 P := by
    rw [show (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) = fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖
      from funext fun ω ↦ by rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]]
    exact memLp_pow_mulVec (A ^ t) hL2
  have hsq := mvue_cop_sq_bound hA hDS ξ s hL2 hmean huncorr t
  have hcoeff_le : 1 / (n : ℝ) + ((n : ℝ) - 1) / (n : ℝ) * spectralBeta A hA ^ (2 * t) ≤
      (1 + spectralBeta A hA ^ t) ^ 2 := by
    have h1n : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
    have h2n : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
    have hsq_pow : spectralBeta A hA ^ (2 * t) = (spectralBeta A hA ^ t) ^ 2 := by
      rw [← pow_mul, mul_comm 2 t, pow_mul]
    nlinarith [pow_nonneg hβ_nn t, pow_nonneg hβ_nn (2 * t),
      mul_le_mul_of_nonneg_right h2n (pow_nonneg hβ_nn (2 * t))]
  have hvar_nn : 0 ≤ ∑ j : Fin n, variance (d j) P :=
    Finset.sum_nonneg fun j _ ↦ variance_nonneg _ _
  have hfac_nn : 0 ≤ 1 + spectralBeta A hA ^ t := add_nonneg zero_le_one (pow_nonneg hβ_nn t)
  rw [expectedL2Error_def]
  exact (integral_le_sqrt_integral_sq hL2_norm).trans ((Real.sqrt_le_sqrt
    (hsq.trans (mul_le_mul_of_nonneg_right hcoeff_le hvar_nn))).trans_eq (by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hfac_nn]))

/-- Heterogeneous-budget Table 2 Total Error bounds (both sharp $\ell_2$ and $\ell_1$) for
distributed MVUE with zero-mean uncorrelated noise $d_i \sim \mathrm{Lap}(0, \Delta_i /
\varepsilon_i)$, tightening the CoD term to $\sqrt{n}(\beta^\star)^t M_n$ and the CoP multiplier
to $\sqrt{2}(1 + (\beta^\star)^t)$. -/
theorem heterogeneous_mvue_totalError_laplace {S : Type*} {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : S → ℝ) (s : Fin n → S)
    {Δ ε : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 < Δ i) (hε : ∀ i : Fin n, 0 < ε i)
    {d : Fin n → Ω → ℝ}
    (hd_law : ∀ i : Fin n, HasLaw (d i) (laplaceMeasure 0 (Δ i / ε i)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE ξ s) ≤
        Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s +
          Real.sqrt 2 * (1 + spectralBeta A hA ^ t) *
            Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2) ∧
      expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
          (fun _ _ ↦ centralizedMVUE ξ s) ≤
        Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s +
          Real.sqrt 2 * (1 + spectralBeta A hA ^ t) * ∑ i : Fin n, Δ i / ε i := by
  have hb : ∀ i : Fin n, 0 < Δ i / ε i := fun i ↦ div_pos (hΔ i) (hε i)
  have hd_L2 : ∀ i : Fin n, MemLp (d i) 2 P :=
    fun i ↦ (hd_law i).memLp (memLp_two_id_laplaceMeasure_zero (Δ i / ε i))
  have hmean : ∀ i : Fin n, ∫ ω, d i ω ∂P = 0 :=
    fun i ↦ by rw [(hd_law i).integral_eq, integral_id_laplaceMeasure (hb i) 0]
  have hvar : ∀ i : Fin n, variance (d i) P = 2 * (Δ i / ε i) ^ 2 :=
    fun i ↦ by rw [(hd_law i).variance_eq, variance_id_laplaceMeasure (hb i) 0]
  have hXY : Integrable (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
      toEuclid (nonPrivateMVUE A ξ s t)‖) P := by
    rw [show (fun ω ↦ ‖toEuclid (privateMVUE A ξ s (fun j ↦ d j ω) t) -
        toEuclid (nonPrivateMVUE A ξ s t)‖) = fun ω ↦ ‖toEuclid ((A ^ t) *ᵥ (fun j ↦ d j ω))‖
      from funext fun ω ↦ by rw [← toEuclid_sub, privateMVUE_sub_nonPrivateMVUE]]
    exact (memLp_pow_mulVec (A ^ t) hd_L2).integrable one_le_two
  have hYZ : Integrable (fun _ : Ω ↦ ‖toEuclid (nonPrivateMVUE A ξ s t) -
      toEuclid (fun _ ↦ centralizedMVUE ξ s)‖) P := integrable_const _
  have htri := expectedL2Error_triangle P hXY hYZ
  have hcop := mvue_cop_bound_tight hA hDS ξ s hd_L2 hmean huncorr t
  have hcod : expectedL2Error P (fun _ ↦ nonPrivateMVUE A ξ s t)
      (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s := by
    rw [expectedL2Error_def, integral_const, probReal_univ, one_smul, ← consensusVec_eq_toEuclid]
    exact nonPrivateMVUE_sub_consensus_norm_le hA hDS ξ s t
  rw [show Real.sqrt (∑ i : Fin n, variance (d i) P) =
      Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2) by
    simp_rw [hvar, ← Finset.mul_sum]; rw [Real.sqrt_mul (by norm_num)]] at hcop
  have hte1 : expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
      (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s +
        Real.sqrt 2 * (1 + spectralBeta A hA ^ t) *
          Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2) := by linarith [htri, hcop, hcod]
  have hfac_nn : 0 ≤ Real.sqrt 2 * (1 + spectralBeta A hA ^ t) := mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg zero_le_one (pow_nonneg (spectralBeta_nonneg A hA) t))
  exact ⟨hte1, hte1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sqrt_sum_sq_le_sum (fun i : Fin n ↦ Δ i / ε i) fun i ↦ (hb i).le) hfac_nn))⟩

/-- Heterogeneous-budget Network DP specialization of `heterogeneous_mvue_totalError_laplace`:
each agent satisfies `IsMetricNetworkDP` at scale
$\max\{\max_{j \in \mathcal{N}_i} a_{ij}, \Delta_i\} / \varepsilon_i$ for budget
$\varepsilon_i > 0$. -/
theorem heterogeneous_mvue_networkDP_totalError_laplace {n : ℕ} [NeZero n] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : ℝ → ℝ) (s : Fin n → ℝ)
    {Δ ε : Fin n → ℝ} (hξ : ∀ i : Fin n, HasGlobalSensitivity ξ (Δ i))
    (hε : ∀ i : Fin n, 0 < ε i) (hb_pos : ∀ i : Fin n, 0 < max (maxNeighborWeight G A i) (Δ i))
    {d : Fin n → Ω → ℝ} (hd_law : ∀ i : Fin n,
      HasLaw (d i) (laplaceMeasure 0 (max (maxNeighborWeight G A i) (Δ i) / ε i)) P)
    (huncorr : Pairwise fun i j : Fin n ↦ cov[d i, d j; P] = 0) (t : ℕ) :
    (∀ i : Fin n, IsMetricNetworkDP ξ
      (fun ν_nbr : G.neighborSet i → ℝ ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) (Δ i) / ε i)) (ε i)) ∧
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s +
        Real.sqrt 2 * (1 + spectralBeta A hA ^ t) *
          Real.sqrt (∑ i : Fin n, (max (maxNeighborWeight G A i) (Δ i) / ε i) ^ 2) ∧
    expectedL2Error P (fun ω ↦ privateMVUE A ξ s (fun j ↦ d j ω) t)
        (fun _ _ ↦ centralizedMVUE ξ s) ≤
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat ξ s +
        Real.sqrt 2 * (1 + spectralBeta A hA ^ t) *
          ∑ i : Fin n, max (maxNeighborWeight G A i) (Δ i) / ε i :=
  have hA_nn : ∀ i j : Fin n, G.Adj i j → 0 ≤ A i j :=
    fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS
  have hte := heterogeneous_mvue_totalError_laplace hA hDS ξ s hb_pos hε hd_law huncorr t
  ⟨fun i ↦ (onlineNetworkDP_step_isMetricNetworkDP G i (hA_nn i) (hξ i) (hb_pos i) (hε i)
    (le_refl 1)).1, hte.1, hte.2⟩

private lemma spectralBeta_le_of_orthogonal_contraction {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hcontr : ∀ w : EuclideanSpace ℝ (Fin n), ⟪unitConsensusVec n, w⟫_ℝ = 0 →
      ‖toEuclid (A *ᵥ w.ofLp)‖ ≤ r * ‖w‖) :
    spectralBeta A hA ≤ r := by
  by_cases hn2 : 2 ≤ n
  · set hH := Matrix.isHermitian_iff_isSymm.mpr hA
    let σ : Fin (Fintype.card (Fin n)) ≃ Fin n :=
      Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k₀ : Fin (Fintype.card (Fin n)) := Fin.cast (Fintype.card_fin n).symm ⟨0, by omega⟩
    have heig_rel (j : Fin n) : hH.eigenvalues j = hH.eigenvalues₀ (σ.symm j) := by
      simp [Matrix.IsHermitian.eigenvalues, σ]
    have hu_eig (j : Fin n) :
        (hH.eigenvalues j - 1) * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ = 0 := by
      have h1 : ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ =
          hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := by
        calc ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ
            = ⟪hH.eigenvectorBasis j, toEuclid (A *ᵥ (unitConsensusVec n).ofLp)⟫_ℝ := by
              rw [mulVec_unitConsensusVec hDS, toEuclid_ofLp]
          _ = ⟪toEuclid (A *ᵥ (hH.eigenvectorBasis j).ofLp), unitConsensusVec n⟫_ℝ :=
              inner_toEuclid_mulVec_symm hA _ _
          _ = hH.eigenvalues j * ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ := by
              rw [hH.mulVec_eigenvectorBasis j, toEuclid_smul, toEuclid_ofLp,
                inner_smul_left, conj_trivial]
      linarith
    have hnorm_e (j : Fin n) : ‖hH.eigenvectorBasis j‖ = 1 :=
      hH.eigenvectorBasis.orthonormal.1 j
    have heig_abs (j : Fin n) (h0 : ⟪unitConsensusVec n, hH.eigenvectorBasis j⟫_ℝ = 0) :
        |hH.eigenvalues j| ≤ r := by
      have h1 := hcontr (hH.eigenvectorBasis j) h0
      rw [hH.mulVec_eigenvectorBasis j, toEuclid_smul, toEuclid_ofLp, norm_smul,
        Real.norm_eq_abs, hnorm_e j, mul_one] at h1
      exact h1.trans (by rw [mul_one])
    rw [spectralBeta_eq_sup_tail A hA hn2]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    have hk_ge : 1 ≤ k.val := (Finset.mem_filter.mp hk).2
    let j := σ k
    have hj_val : hH.eigenvalues j = hH.eigenvalues₀ k := by
      rw [heig_rel j]; simp [j]
    rw [← hj_val]
    by_cases hj1 : hH.eigenvalues j = 1
    · exfalso
      have hk0_lt : k₀ < k := Fin.lt_def.mpr (by simp only [Fin.val_cast, k₀]; exact hk_ge)
      have hk_le1 : hH.eigenvalues₀ k₀ ≤ 1 :=
        (le_abs_self _).trans (abs_eigenvalues₀_le_one_of_mem_doublyStochastic hA hDS k₀)
      have hk0_eq1 : hH.eigenvalues₀ k₀ = 1 :=
        le_antisymm hk_le1 ((hj_val.symm ▸ hj1) ▸ hH.eigenvalues₀_antitone hk0_lt.le)
      let j₀ := σ k₀
      have hj₀_eq1 : hH.eigenvalues j₀ = 1 := by rw [heig_rel j₀]; simpa [j₀] using hk0_eq1
      have hj_ne : j₀ ≠ j := fun h ↦ by
        have hkk : k₀ = k := σ.injective h
        rw [hkk] at hk0_lt; exact lt_irrefl _ hk0_lt
      let w : EuclideanSpace ℝ (Fin n) :=
        ⟪hH.eigenvectorBasis j, unitConsensusVec n⟫_ℝ • hH.eigenvectorBasis j₀ -
          ⟪hH.eigenvectorBasis j₀, unitConsensusVec n⟫_ℝ • hH.eigenvectorBasis j
      have hw_orth : ⟪unitConsensusVec n, w⟫_ℝ = 0 := by
        dsimp only [w]
        rw [inner_sub_right, inner_smul_right, inner_smul_right,
          real_inner_comm (unitConsensusVec n) (hH.eigenvectorBasis j₀),
          real_inner_comm (unitConsensusVec n) (hH.eigenvectorBasis j)]
        ring
      have hw_eig : A *ᵥ w.ofLp = w.ofLp := by
        dsimp only [w]
        rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, Matrix.mulVec_sub,
          Matrix.mulVec_smul, Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j₀,
          hH.mulVec_eigenvectorBasis j, hj₀_eq1, hj1, one_smul, one_smul]
      have hw_zero : w = 0 := by
        have hcw := hcontr w hw_orth
        rw [hw_eig, toEuclid_ofLp] at hcw
        exact norm_eq_zero.mp (le_antisymm (by nlinarith [norm_nonneg w]) (norm_nonneg w))
      have horth_jj : ⟪hH.eigenvectorBasis j₀, hH.eigenvectorBasis j⟫_ℝ = 0 :=
        hH.eigenvectorBasis.orthonormal.2 hj_ne
      have hself_j0 : ⟪hH.eigenvectorBasis j₀, hH.eigenvectorBasis j₀⟫_ℝ = 1 := by
        rw [real_inner_self_eq_norm_sq, hnorm_e j₀, one_pow]
      have hj_perp : ⟪unitConsensusVec n, hH.eigenvectorBasis j⟫_ℝ = 0 := by
        have hinner := congrArg (fun x ↦ ⟪hH.eigenvectorBasis j₀, x⟫_ℝ) hw_zero
        dsimp only [w] at hinner
        rw [inner_sub_right, inner_smul_right, inner_smul_right,
          hself_j0, horth_jj, mul_one, mul_zero, sub_zero, inner_zero_right] at hinner
        rw [real_inner_comm]; exact hinner
      linarith [heig_abs j hj_perp, abs_of_pos (by linarith : (0 : ℝ) < hH.eigenvalues j)]
    · have hj_perp : ⟪unitConsensusVec n, hH.eigenvectorBasis j⟫_ℝ = 0 := by
        rw [real_inner_comm]; exact (mul_eq_zero.mp (hu_eig j)).resolve_left (sub_ne_zero.mpr hj1)
      exact heig_abs j hj_perp
  · rw [spectralBeta_def, dite_eq_right hn2]; exact hr0

/-- Erratum for Table `\label{tab:detailed_bounds_heterogeneous}` (line 952, MVUE): writing
$O((\beta^\star)^t M_n)$ omits the $\sqrt{n}$ factor in
$\|\vec{\mu}_t - \mathbf{1}\hat{m}_\theta\|_2 = \sqrt{n}(\beta^\star)^t M_n$. On $K_{2k}$ with a
positive symmetric doubly stochastic matrix satisfying $\beta^\star(A) = 1/2$, $M_n = 1$, and zero
noise, the exact error exceeds $C (\beta^\star)^t M_n$ for every constant $C$ and every round $t$
once $2k > C^2$. -/
theorem erratum_table2_mvue_missing_sqrt_n (C : ℝ) :
    let k := Nat.ceil (C ^ 2) + 1
    let n := k + k
    let G : SimpleGraph (Fin n) := ⊤
    let A : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
      if (i.1 < k) = (j.1 < k) then 3 / (4 * (k : ℝ)) else 1 / (4 * (k : ℝ))
    let s : Fin n → ℝ := fun i ↦ if i.1 < k then 1 else -1
    ∃ (_ : NeZero n) (hA : A.IsSymm),
      2 ≤ n ∧ IsGraphCompatible G A ∧ A ∈ doublyStochastic ℝ (Fin n) ∧
        spectralBeta A hA = 1 / 2 ∧ maxAbsStat id s = 1 ∧
        (∀ t : ℕ, expectedL2Error (Measure.dirac ()) (fun _ ↦ privateMVUE A id s 0 t)
            (fun _ _ ↦ centralizedMVUE id s) =
          Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat id s) ∧
        (∀ t : ℕ, C * (spectralBeta A hA ^ t * maxAbsStat id s) <
          expectedL2Error (Measure.dirac ()) (fun _ ↦ privateMVUE A id s 0 t)
            (fun _ _ ↦ centralizedMVUE id s)) := by
  intro k n G A s
  have hk_pos : 0 < k := Nat.succ_pos _
  have hk_r : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have : NeZero n := ⟨by omega⟩
  have hA : A.IsSymm := Matrix.ext fun i j ↦ by
    rw [Matrix.transpose_apply]; dsimp [A]; simp only [eq_comm (a := i.1 < k)]
  have hcompat : IsGraphCompatible G A := isGraphCompatible_iff.mpr fun i j hij hadj ↦
    False.elim (hadj (by simp [G, hij]))
  have hA_cc (i : Fin n) (hi : i.1 < k) (j : Fin k) :
      A i (Fin.castAdd k j) = 3 / (4 * (k : ℝ)) := by
    dsimp [A]; split_ifs with h
    · rfl
    · exact False.elim (h (by simp [hi, j.isLt]))
  have hA_cn (i : Fin n) (hi : i.1 < k) (j : Fin k) :
      A i (Fin.natAdd k j) = 1 / (4 * (k : ℝ)) := by
    dsimp [A]; split_ifs with h
    · exact False.elim (by simp [hi] at h)
    · rfl
  have hA_nc (i : Fin n) (hi : ¬ i.1 < k) (j : Fin k) :
      A i (Fin.castAdd k j) = 1 / (4 * (k : ℝ)) := by
    dsimp [A]; split_ifs with h
    · exact False.elim (by simp [hi] at h)
    · rfl
  have hA_nn (i : Fin n) (hi : ¬ i.1 < k) (j : Fin k) :
      A i (Fin.natAdd k j) = 3 / (4 * (k : ℝ)) := by
    dsimp [A]; split_ifs with h
    · rfl
    · exact False.elim (h (by simp [hi]))
  have hrow (i : Fin n) : ∑ j : Fin n, A i j = 1 := by
    rw [Fin.sum_univ_add (A i)]
    by_cases hi : i.1 < k
    · simp only [hA_cc i hi, hA_cn i hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hk_r.ne']; ring
    · simp only [hA_nc i hi, hA_nn i hi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hk_r.ne']; ring
  have hDS : A ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ by dsimp [A]; split_ifs <;> positivity, hrow, fun j ↦ ?_⟩
    simpa only [← hA.apply _ j] using hrow j
  have hs_c (i : Fin k) : s (Fin.castAdd k i) = 1 := by simp [s, Fin.val_castAdd, i.isLt]
  have hs_n (i : Fin k) : s (Fin.natAdd k i) = -1 := by simp [s]
  have hs_sum : ∑ i : Fin n, s i = 0 := by
    rw [Fin.sum_univ_add s]
    simp only [hs_c, hs_n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hmvue0 : centralizedMVUE id s = 0 := by simp [centralizedMVUE_def, hs_sum]
  have hMax1 : maxAbsStat id s = 1 := by
    have h1 (i : Fin n) : |s i| = 1 := by dsimp [s]; split_ifs <;> norm_num
    simp [maxAbsStat_def, h1]
  have hAs : A *ᵥ s = (1 / 2 : ℝ) • s := by
    ext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Fin.sum_univ_add (fun j ↦ A i j * s j)]
    by_cases hi : i.1 < k
    · have hsi : s i = 1 := by simp [s, hi]
      rw [hsi]
      simp only [hA_cc i hi, hA_cn i hi, hs_c, hs_n, mul_one, mul_neg_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_r.ne']; ring
    · have hsi : s i = -1 := by simp [s, hi]
      rw [hsi]
      simp only [hA_nc i hi, hA_nn i hi, hs_c, hs_n, mul_one, mul_neg_one, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hk_r.ne']; ring
  have hpow_s (t : ℕ) : (A ^ t) *ᵥ s = (1 / 2 : ℝ) ^ t • s := by
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hAs, smul_smul,
        ← pow_succ]
  have hs_orth : ⟪unitConsensusVec n, toEuclid s⟫_ℝ = 0 := by
    rw [inner_unitConsensusVec]; simp [toEuclid_apply, hs_sum]
  have hs_norm : ‖toEuclid s‖ = Real.sqrt (n : ℝ) := by
    rw [norm_toEuclid, show ∑ i : Fin n, s i ^ 2 = (n : ℝ) from by
      simp [show ∀ i : Fin n, s i ^ 2 = 1 from fun i ↦ by dsimp [s]; split_ifs <;> norm_num]]
  have hβ_ge : 1 / 2 ≤ spectralBeta A hA := by
    have hcontr := norm_mulVec_le_spectralBeta_of_orthogonal hA hDS hs_orth
    rw [ofLp_toEuclid, hAs, toEuclid_smul, norm_smul, Real.norm_of_nonneg (by norm_num)] at hcontr
    have hpos : 0 < ‖toEuclid s‖ := by rw [hs_norm]; exact Real.sqrt_pos.mpr (by positivity)
    exact (mul_le_mul_iff_left₀ hpos).mp hcontr
  have hcontr_orth (w : EuclideanSpace ℝ (Fin n)) (hw : ⟪unitConsensusVec n, w⟫_ℝ = 0) :
      ‖toEuclid (A *ᵥ w.ofLp)‖ ≤ (1 / 2 : ℝ) * ‖w‖ := by
    let s₁ := ∑ j : Fin k, w (Fin.castAdd k j)
    let s₂ := ∑ j : Fin k, w (Fin.natAdd k j)
    have hsum_w : s₁ + s₂ = 0 := by
      have h0 : ∑ j : Fin n, w j = 0 := by
        rw [inner_unitConsensusVec] at hw
        exact (mul_eq_zero.mp hw).resolve_left (by positivity)
      simpa [s₁, s₂] using (Fin.sum_univ_add (fun j ↦ w j)).symm.trans h0
    have hs₂_eq : s₂ = -s₁ := eq_neg_of_add_eq_zero_right hsum_w
    have hAw : A *ᵥ w.ofLp = (s₁ / (2 * (k : ℝ))) • s := by
      ext i; change ∑ j : Fin n, A i j * w j = (s₁ / (2 * (k : ℝ))) * s i
      rw [Fin.sum_univ_add (fun j ↦ A i j * w j)]
      by_cases hi : i.1 < k
      · have hsi : s i = 1 := by simp [s, hi]
        rw [hsi]
        simp only [hA_cc i hi, hA_cn i hi, ← Finset.mul_sum]
        change (3 / (4 * (k : ℝ))) * s₁ + (1 / (4 * (k : ℝ))) * s₂ = s₁ / (2 * (k : ℝ)) * 1
        rw [hs₂_eq]; field_simp [hk_r.ne']; ring
      · have hsi : s i = -1 := by simp [s, hi]
        rw [hsi]
        simp only [hA_nc i hi, hA_nn i hi, ← Finset.mul_sum]
        change (1 / (4 * (k : ℝ))) * s₁ + (3 / (4 * (k : ℝ))) * s₂ = s₁ / (2 * (k : ℝ)) * (-1)
        rw [hs₂_eq]; field_simp [hk_r.ne']; ring
    have hcs1 : s₁ ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, w (Fin.castAdd k j) ^ 2 := by
      simpa [s₁] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ)) (fun j ↦ w (Fin.castAdd k j))
    have hcs2 : s₁ ^ 2 ≤ (k : ℝ) * ∑ j : Fin k, w (Fin.natAdd k j) ^ 2 := by
      rw [← neg_sq s₁, ← hs₂_eq]
      simpa [s₂] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Fin k ↦ (1 : ℝ)) (fun j ↦ w (Fin.natAdd k j))
    have hw_sq : ∑ j : Fin k, w (Fin.castAdd k j) ^ 2 + ∑ j : Fin k, w (Fin.natAdd k j) ^ 2 =
        ‖w‖ ^ 2 := by
      rw [← Fin.sum_univ_add (fun j ↦ w j ^ 2), EuclideanSpace.real_norm_sq_eq]
    have hsq_le : ‖toEuclid (A *ᵥ w.ofLp)‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖w‖) ^ 2 := by
      rw [hAw, toEuclid_smul, norm_smul, hs_norm, mul_pow, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (Nat.cast_nonneg n), show (n : ℝ) = 2 * (k : ℝ) by
          simp only [n, Nat.cast_add]; ring, div_pow]
      rw [show (s₁ ^ 2 / (2 * (k : ℝ)) ^ 2) * (2 * (k : ℝ)) = s₁ ^ 2 / (2 * (k : ℝ)) by
        field_simp [hk_r.ne'], div_le_iff₀ (by positivity)]
      nlinarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (norm_nonneg w)) hsq_le
  have hβ_eq : spectralBeta A hA = 1 / 2 := le_antisymm
    (spectralBeta_le_of_orthogonal_contraction hA hDS (by norm_num) (by norm_num) hcontr_orth) hβ_ge
  have herr_eq (t : ℕ) : expectedL2Error (Measure.dirac ()) (fun _ ↦ privateMVUE A id s 0 t)
      (fun _ _ ↦ centralizedMVUE id s) =
      Real.sqrt (n : ℝ) * spectralBeta A hA ^ t * maxAbsStat id s := by
    have hstat : statVec id s = s := funext fun i ↦ statVec_apply id s i
    have hp : privateMVUE A id s 0 t = (1 / 2 : ℝ) ^ t • s := by
      rw [privateMVUE_eq_pow_mulVec, hstat, add_zero, hpow_s]
    rw [expectedL2Error_def, integral_dirac, hp, hmvue0, show toEuclid (fun _ : Fin n ↦ (0 : ℝ)) = 0
      from by ext; simp, sub_zero, toEuclid_smul, norm_smul, hs_norm,
      Real.norm_of_nonneg (pow_nonneg (by norm_num) t), hβ_eq, hMax1, mul_one, mul_comm]
  refine ⟨inferInstance, hA, by omega, hcompat, hDS, hβ_eq, hMax1, herr_eq, fun t ↦ ?_⟩
  rw [herr_eq t, hMax1, mul_one, mul_one]
  have hC_lt : C < Real.sqrt (n : ℝ) := by
    have hn_gt : C ^ 2 < (n : ℝ) := by
      have hk_ge : C ^ 2 < (k : ℝ) :=
        lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast lt_add_one _)
      have : (n : ℝ) = (k : ℝ) + (k : ℝ) := by simp [n]
      linarith
    have hlt_sq : Real.sqrt (|C| ^ 2) < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _)
      (by simpa [sq_abs] using hn_gt)
    rw [Real.sqrt_sq (abs_nonneg C)] at hlt_sq
    exact lt_of_le_of_lt (le_abs_self C) hlt_sq
  have hpow_pos : 0 < spectralBeta A hA ^ t := pow_pos (by rw [hβ_eq]; norm_num) t
  exact mul_lt_mul_of_pos_right hC_lt hpow_pos

private lemma inner_unitConsensusVec_pow_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (τ : ℕ) (v : Fin n → ℝ) :
    ⟪unitConsensusVec n, toEuclid ((A ^ τ) *ᵥ v)⟫_ℝ = ⟪unitConsensusVec n, toEuclid v⟫_ℝ := by
  simpa [ofLp_toEuclid, mulVec_unitConsensusVec ((doublyStochastic ℝ (Fin n)).pow_mem hDS τ)]
    using inner_toEuclid_mulVec_symm (hA.pow τ) (unitConsensusVec n) (toEuclid v)

private lemma perpConsensus_pow_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n)) (τ : ℕ) (v : Fin n → ℝ) :
    perpConsensus (toEuclid ((A ^ τ) *ᵥ v)) =
      toEuclid ((A ^ τ) *ᵥ (perpConsensus (toEuclid v)).ofLp) := by
  have hfix : (A ^ τ) *ᵥ (⟪unitConsensusVec n, toEuclid v⟫_ℝ • unitConsensusVec n).ofLp =
      (⟪unitConsensusVec n, toEuclid v⟫_ℝ • unitConsensusVec n).ofLp := by
    rw [WithLp.ofLp_smul, Matrix.mulVec_smul,
      mulVec_unitConsensusVec ((doublyStochastic ℝ (Fin n)).pow_mem hDS τ)]
  ext i
  simp only [perpConsensus_def, PiLp.sub_apply, inner_unitConsensusVec_pow_mulVec hA hDS τ v,
    toEuclid_apply, WithLp.ofLp_sub, Matrix.mulVec_sub, hfix, Pi.sub_apply, ofLp_toEuclid]

private lemma memLp_online_sum_coord {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) {u : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r (j : Fin n), MemLp (u r j) 2 P) (t : ℕ) (i : Fin n) :
    MemLp (fun ω ↦ ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
      (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) i) 2 P := by
  rw [show (fun ω ↦ ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) i)
    = fun ω ↦ (1 / (t : ℝ)) * ∑ τ ∈ Finset.range t, ∑ j : Fin n, (A ^ τ) i j * u (t - τ) j ω
    from by ext ω; simp [Finset.sum_apply, Matrix.mulVec, dotProduct]]
  exact (memLp_finsetSum (Finset.range t) fun τ _ ↦
    memLp_finsetSum Finset.univ fun j _ ↦ (hL2 (t - τ) j).const_mul ((A ^ τ) i j)).const_mul _

private lemma memLp_toEuclid_online_sum {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin n) (Fin n) ℝ) {u : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r (j : Fin n), MemLp (u r j) 2 P) (t : ℕ) :
    AEStronglyMeasurable (fun ω ↦ toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
        (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))) P ∧
      MemLp (fun ω ↦ ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
        (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))‖) 2 P := by
  have hc := memLp_online_sum_coord A hL2 t
  have haesm : AEStronglyMeasurable (fun ω ↦ toEuclid ((1 / (t : ℝ)) •
      ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))) P := by
    simp_rw [toEuclid_def]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_aestronglyMeasurable
      (aemeasurable_pi_iff.mpr fun i ↦
        (hc i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  refine ⟨haesm, (memLp_two_iff_integrable_sq haesm.norm).mpr ?_⟩
  simpa only [Real.norm_eq_abs, sq_abs, (funext fun ω ↦ norm_toEuclid_sq _ :
    (fun ω ↦ ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
      (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))‖ ^ 2) = fun ω ↦ ∑ i : Fin n,
      (((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) i) ^ 2)]
    using integrable_finsetSum Finset.univ fun i _ ↦
      (memLp_two_iff_integrable_sq (hc i).aestronglyMeasurable).mp (hc i)

private lemma covariance_sum_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {a : ι₁ → ℝ} {b : ι₂ → ℝ} {X : ι₁ → Ω → ℝ} {Y : ι₂ → Ω → ℝ}
    (hX : ∀ i : ι₁, MemLp (X i) 2 P) (hY : ∀ j : ι₂, MemLp (Y j) 2 P)
    (hcov : ∀ i : ι₁, ∀ j : ι₂, cov[X i, Y j; P] = 0) :
    cov[fun ω ↦ ∑ i : ι₁, a i * X i ω, fun ω ↦ ∑ j : ι₂, b j * Y j ω; P] = 0 := by
  have hXa : ∀ i : ι₁, MemLp (fun ω ↦ a i * X i ω) 2 P := fun i ↦ (hX i).const_mul (a i)
  have hYb : ∀ j : ι₂, MemLp (fun ω ↦ b j * Y j ω) 2 P := fun j ↦ (hY j).const_mul (b j)
  rw [covariance_fun_sum_left hXa (memLp_finsetSum Finset.univ fun j _ ↦ hYb j)]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [covariance_fun_sum_right hYb (hXa i)]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [covariance_const_mul_left, covariance_const_mul_right, hcov i j, mul_zero, mul_zero]

private lemma integral_sq_norm_perpConsensus_eq {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {v : Fin n → Ω → ℝ}
    (hL2 : ∀ j : Fin n, MemLp (v j) 2 P) (hmean : ∀ j : Fin n, ∫ ω, v j ω ∂P = 0)
    (huncorr : Pairwise fun j k : Fin n ↦ cov[v j, v k; P] = 0) :
    Integrable (fun ω ↦ ‖perpConsensus (toEuclid (fun j ↦ v j ω))‖ ^ 2) P ∧
      ∫ ω, ‖perpConsensus (toEuclid (fun j ↦ v j ω))‖ ^ 2 ∂P =
        ((n : ℝ) - 1) / (n : ℝ) * ∑ j : Fin n, variance (v j) P := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hperp_eq : ∀ ω : Ω, ‖perpConsensus (toEuclid (fun j ↦ v j ω))‖ ^ 2 =
      (∑ j : Fin n, v j ω ^ 2) - (n : ℝ)⁻¹ * (∑ j : Fin n, v j ω) ^ 2 := fun ω ↦ by
    have hpy := norm_sq_eq_inner_unitConsensusVec_sq_add_norm_perpConsensus_sq
      (toEuclid (fun j ↦ v j ω))
    have hu : ⟪unitConsensusVec n, toEuclid (fun j ↦ v j ω)⟫_ℝ ^ 2 =
        (n : ℝ)⁻¹ * (∑ j : Fin n, v j ω) ^ 2 := by
      rw [inner_unitConsensusVec, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le]
      simp [toEuclid_apply]
    rw [hu, norm_toEuclid_sq] at hpy; linarith
  have hint_j : ∀ j : Fin n, Integrable (fun ω ↦ v j ω ^ 2) P := fun j ↦
    (memLp_two_iff_integrable_sq (hL2 j).aestronglyMeasurable).mp (hL2 j)
  have hint_sq : Integrable (fun ω ↦ ∑ j : Fin n, v j ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun j _ ↦ hint_j j
  have hint_sum := integrable_sq_sum_of_memLp hL2
  refine ⟨(funext hperp_eq) ▸ hint_sq.sub (hint_sum.const_mul (n : ℝ)⁻¹), ?_⟩
  simp_rw [hperp_eq]
  rw [integral_sub hint_sq (hint_sum.const_mul (n : ℝ)⁻¹), integral_const_mul,
    integral_finsetSum Finset.univ fun j _ ↦ hint_j j,
    Finset.sum_congr rfl fun j _ ↦ integral_sq_eq_variance (hL2 j) (hmean j),
    integral_sq_sum_eq_sum_variance hL2 hmean huncorr]
  field_simp [hn_pos.ne']

private lemma online_sum_expectedL2Error_le {n : ℕ} [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (hβ : spectralBeta A hA < 1) {u : ℕ → Fin n → Ω → ℝ}
    (hL2 : ∀ r (j : Fin n), MemLp (u r j) 2 P)
    (hmean : ∀ r (j : Fin n), ∫ ω, u r j ω ∂P = 0)
    (huncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[u p.1 p.2, u q.1 q.2; P] = 0)
    {V : Fin n → ℝ} (hV_nn : ∀ j : Fin n, 0 ≤ V j)
    (hvar : ∀ r (j : Fin n), variance (u r j) P ≤ V j) {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
        (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))‖ ∂P ≤
      (1 + 1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
        Real.sqrt (∑ j : Fin n, V j) / Real.sqrt (t : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast NeZero.pos n
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hSV_nn : 0 ≤ ∑ j : Fin n, V j := Finset.sum_nonneg fun j _ ↦ hV_nn j
  have h1β_pos : 0 < 1 - spectralBeta A hA ^ 2 := by nlinarith [spectralBeta_nonneg A hA]
  let X : ℕ → Ω → EuclideanSpace ℝ (Fin n) :=
    fun τ ω ↦ toEuclid ((A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))
  let S : Ω → EuclideanSpace ℝ (Fin n) := fun ω ↦ ∑ τ ∈ Finset.range t, X τ ω
  have hS_eq : ∀ ω : Ω, toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
      (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) = (1 / (t : ℝ)) • S ω := fun ω ↦ by
    rw [toEuclid_smul]; congr 1; ext i; simp [S, X, toEuclid_def, Finset.sum_apply]
  have hU_eq : ∀ ω : Ω, ⟪unitConsensusVec n, S ω⟫_ℝ =
      (1 / Real.sqrt (n : ℝ)) * ∑ p : Fin t × Fin n, u (t - p.1.val) p.2 ω := fun ω ↦ by
    have hterm (τ : ℕ) : ⟪unitConsensusVec n, X τ ω⟫_ℝ =
        (1 / Real.sqrt (n : ℝ)) * ∑ j : Fin n, u (t - τ) j ω := by
      dsimp only [X]
      rw [inner_unitConsensusVec_pow_mulVec hA hDS τ _, inner_unitConsensusVec]; simp
    simp only [S, inner_sum, hterm, ← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1; exact (Fin.sum_univ_eq_sum_range (fun τ ↦ ∑ j : Fin n, u (t - τ) j ω) t).symm
  have hU_L2 : MemLp (fun ω ↦ ⟪unitConsensusVec n, S ω⟫_ℝ) 2 P := by
    simpa only [hU_eq] using (memLp_finsetSum Finset.univ
      fun (p : Fin t × Fin n) _ ↦ hL2 (t - p.1.val) p.2).const_mul _
  have hU_sq_int : ∫ ω, ⟪unitConsensusVec n, S ω⟫_ℝ ^ 2 ∂P ≤ (t : ℝ) * ∑ j : Fin n, V j := by
    rw [show (fun ω ↦ ⟪unitConsensusVec n, S ω⟫_ℝ ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * (∑ p : Fin t × Fin n, u (t - p.1.val) p.2 ω) ^ 2 from
        funext fun ω ↦ by rw [hU_eq, mul_pow, one_div, inv_pow, Real.sq_sqrt hn_pos.le],
      integral_const_mul,
      integral_sq_sum_eq_sum_variance (d := fun p : Fin t × Fin n ↦ u (t - p.1.val) p.2)
        (fun p ↦ hL2 _ _) (fun p ↦ hmean _ _) (fun p q hpq ↦ huncorr
          (show (t - p.1.val, p.2) ≠ (t - q.1.val, q.2) from fun heq ↦ hpq <| by
            rcases Prod.mk.inj heq with ⟨_, h2⟩
            exact Prod.ext (Fin.ext (by have := p.1.isLt; have := q.1.isLt; omega)) h2)),
      Fintype.sum_prod_type]
    exact (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun τ : Fin t ↦ fun _ ↦
        Finset.sum_le_sum fun j _ ↦ hvar (t - τ.val) j).trans_eq
      (by simp : ∑ _τ : Fin t, ∑ j : Fin n, V j = (t : ℝ) * ∑ j : Fin n, V j))
      (by positivity)).trans ((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn_ge1)
        (mul_nonneg (by positivity) hSV_nn)).trans_eq (one_mul _))
  have hP_eq : ∀ ω : Ω, perpConsensus (S ω) = ∑ τ ∈ Finset.range t, perpConsensus (X τ ω) :=
    fun ω ↦ by ext i; simp [perpConsensus_def, S, inner_sum, Finset.sum_apply, Finset.sum_mul]
  have hP_coord (τ : ℕ) (i : Fin n) (ω : Ω) :
      perpConsensus (X τ ω) i = ∑ j : Fin n, ((A ^ τ) i j - (n : ℝ)⁻¹) * u (t - τ) j ω := by
    have hcol : ∑ k : Fin n, ((A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) k =
        ∑ j : Fin n, u (t - τ) j ω := by
      simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic
          ((doublyStochastic ℝ (Fin n)).pow_mem hDS τ) j, one_mul]
    rw [perpConsensus_apply, inner_unitConsensusVec, unitConsensusVec_apply]
    simp_rw [X, toEuclid_apply, hcol]
    rw [mul_right_comm, one_div_mul_one_div, ← Real.sqrt_mul hn_pos.le,
      Real.sqrt_mul_self hn_pos.le, ← one_div, Finset.mul_sum]
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib, one_div]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hP_L2_term (τ : ℕ) (i : Fin n) : MemLp (fun ω ↦ perpConsensus (X τ ω) i) 2 P := by
    simp_rw [hP_coord τ i]
    exact memLp_finsetSum Finset.univ fun j _ ↦ (hL2 (t - τ) j).const_mul _
  have hP_int_term (τ : ℕ) (i : Fin n) :
      Integrable (fun ω ↦ perpConsensus (X τ ω) i ^ 2) P :=
    (memLp_two_iff_integrable_sq (hP_L2_term τ i).aestronglyMeasurable).mp (hP_L2_term τ i)
  have hP_L2 : MemLp (fun ω ↦ ‖perpConsensus (S ω)‖) 2 P := by
    have hcoord : ∀ i : Fin n, MemLp (fun ω ↦ perpConsensus (S ω) i) 2 P := fun i ↦
      (funext fun ω ↦ by rw [hP_eq ω]; simp [Finset.sum_apply] :
        (fun ω ↦ ∑ τ ∈ Finset.range t, perpConsensus (X τ ω) i) =
          fun ω ↦ perpConsensus (S ω) i) ▸
        memLp_finsetSum (Finset.range t) fun τ _ ↦ hP_L2_term τ i
    have haesm : AEStronglyMeasurable (fun ω ↦ perpConsensus (S ω)) P :=
      (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp_aestronglyMeasurable
        (aemeasurable_pi_iff.mpr fun i ↦
          (hcoord i).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq haesm.norm).mpr (by
      simpa only [Real.norm_eq_abs, sq_abs, (funext fun ω ↦ EuclideanSpace.real_norm_sq_eq _ :
        (fun ω ↦ ‖perpConsensus (S ω)‖ ^ 2) = fun ω ↦ ∑ i : Fin n, perpConsensus (S ω) i ^ 2)]
        using integrable_finsetSum Finset.univ fun i _ ↦
          (memLp_two_iff_integrable_sq (hcoord i).aestronglyMeasurable).mp (hcoord i))
  have hP_sq_int : ∫ ω, ‖perpConsensus (S ω)‖ ^ 2 ∂P ≤
      (1 / (1 - spectralBeta A hA ^ 2)) * ∑ j : Fin n, V j := by
    have hcoord_eq (i : Fin n) : ∫ ω, (∑ τ : Fin t, perpConsensus (X τ.val ω) i) ^ 2 ∂P =
        ∑ τ : Fin t, ∫ ω, perpConsensus (X τ.val ω) i ^ 2 ∂P := by
      have hm : ∀ τ : Fin t, ∫ ω, perpConsensus (X τ.val ω) i ∂P = 0 := fun τ ↦ by
        simp_rw [hP_coord τ.val i]
        rw [integral_finsetSum Finset.univ fun j _ ↦
          ((hL2 (t - τ.val) j).const_mul _).integrable one_le_two]
        exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_const_mul, hmean, mul_zero]
      rw [integral_sq_sum_eq_sum_variance (fun τ : Fin t ↦ hP_L2_term τ.val i) hm
        fun τ₁ τ₂ hne ↦ by
          simp_rw [hP_coord τ₁.val i, hP_coord τ₂.val i]
          exact covariance_sum_mul_eq_zero (fun j ↦ hL2 (t - τ₁.val) j)
            (fun k ↦ hL2 (t - τ₂.val) k) fun j k ↦ huncorr
              (show (t - τ₁.val, j) ≠ (t - τ₂.val, k) from fun heq ↦ hne <| by
                rcases Prod.mk.inj heq with ⟨_, _⟩
                have := τ₁.isLt; have := τ₂.isLt; exact Fin.ext (by omega))]
      exact Finset.sum_congr rfl fun τ _ ↦
        (integral_sq_eq_variance (hP_L2_term τ.val i) (hm τ)).symm
    have hswap : ∫ ω, ‖perpConsensus (S ω)‖ ^ 2 ∂P =
        ∑ τ : Fin t, ∫ ω, ‖perpConsensus (X τ.val ω)‖ ^ 2 ∂P := by
      rw [show (fun ω ↦ ‖perpConsensus (S ω)‖ ^ 2) =
          fun ω ↦ ∑ i : Fin n, (∑ τ : Fin t, perpConsensus (X τ.val ω) i) ^ 2 from by
        ext ω; rw [EuclideanSpace.real_norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ congrArg (· ^ 2) ?_
        rw [hP_eq ω, WithLp.ofLp_sum, Finset.sum_apply, ← Fin.sum_univ_eq_sum_range],
        integral_finsetSum Finset.univ fun i _ ↦
          integrable_sq_sum_of_memLp fun τ : Fin t ↦ hP_L2_term τ.val i]
      simp_rw [hcoord_eq]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun τ _ ↦ by
        rw [← integral_finsetSum Finset.univ fun i _ ↦ hP_int_term τ.val i]
        exact integral_congr_ae (ae_of_all P fun ω ↦ (EuclideanSpace.real_norm_sq_eq _).symm)
    have hτ_bound (τ : Fin t) : ∫ ω, ‖perpConsensus (X τ.val ω)‖ ^ 2 ∂P ≤
        (spectralBeta A hA ^ 2) ^ τ.val * ∑ j : Fin n, V j := by
      obtain ⟨hint_perp, hIperp⟩ := integral_sq_norm_perpConsensus_eq
        (fun j ↦ hL2 (t - τ.val) j) (fun j ↦ hmean (t - τ.val) j) fun j k hjk ↦ huncorr
          (show (t - τ.val, j) ≠ (t - τ.val, k) from fun heq ↦ hjk (congrArg Prod.snd heq))
      have hmono := integral_mono ((funext fun ω ↦ EuclideanSpace.real_norm_sq_eq _ :
          (fun ω ↦ ‖perpConsensus (X τ.val ω)‖ ^ 2) =
            fun ω ↦ ∑ i : Fin n, perpConsensus (X τ.val ω) i ^ 2) ▸
          integrable_finsetSum Finset.univ fun i _ ↦ hP_int_term τ.val i)
        (hint_perp.const_mul _) fun ω ↦ by
          dsimp only [X]; rw [perpConsensus_pow_mulVec hA hDS τ.val _]
          exact (pow_le_pow_left₀ (norm_nonneg _) (norm_pow_mulVec_le_spectralBeta hA hDS
            (inner_unitConsensusVec_perpConsensus _) τ.val) 2).trans_eq <| by
              rw [mul_pow, ← pow_mul, mul_comm τ.val 2, pow_mul]
      rw [integral_const_mul, hIperp] at hmono
      have hratio : ((n : ℝ) - 1) / (n : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) hn_pos.le
      exact hmono.trans (mul_le_mul_of_nonneg_left (((mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun j _ ↦ hvar (t - τ.val) j)
        (div_nonneg (sub_nonneg.mpr hn_ge1) hn_pos.le)).trans
        (mul_le_mul_of_nonneg_right hratio hSV_nn)).trans_eq (one_mul _))
        (pow_nonneg (sq_nonneg _) _))
    have hgeom : ∑ τ : Fin t, (spectralBeta A hA ^ 2) ^ τ.val ≤
        1 / (1 - spectralBeta A hA ^ 2) := by
      rw [Fin.sum_univ_eq_sum_range, le_div_iff₀ h1β_pos, geom_sum_mul_neg]
      linarith [pow_nonneg (sq_nonneg (spectralBeta A hA)) t]
    rw [hswap]
    exact ((Finset.sum_le_sum fun τ _ ↦ hτ_bound τ).trans_eq (Finset.sum_mul _ _ _).symm).trans
      (mul_le_mul_of_nonneg_right hgeom hSV_nn)
  have hU_abs : MemLp (fun ω ↦ |⟪unitConsensusVec n, S ω⟫_ℝ|) 2 P := hU_L2.abs
  have hU_int := hU_abs.integrable one_le_two
  have hP_int := hP_L2.integrable one_le_two
  have hmono : ∫ ω, ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
      (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))‖ ∂P ≤ (1 / (t : ℝ)) *
      (∫ ω, |⟪unitConsensusVec n, S ω⟫_ℝ| ∂P + ∫ ω, ‖perpConsensus (S ω)‖ ∂P) := by
    rw [← integral_add hU_int hP_int, ← integral_const_mul]
    refine integral_mono ((memLp_toEuclid_online_sum A hL2 t).2.integrable one_le_two)
      ((hU_int.add hP_int).const_mul (1 / (t : ℝ))) fun ω ↦ ?_
    rw [hS_eq, norm_smul, Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ((congrArg norm (by simp [perpConsensus_def] : S ω =
      ⟪unitConsensusVec n, S ω⟫_ℝ • unitConsensusVec n + perpConsensus (S ω))).trans_le
        ((norm_add_le _ _).trans_eq (by
          rw [norm_smul, norm_unitConsensusVec, mul_one, Real.norm_eq_abs]))) (by positivity)
  have hEU : ∫ ω, |⟪unitConsensusVec n, S ω⟫_ℝ| ∂P ≤ Real.sqrt ((t : ℝ) * ∑ j : Fin n, V j) := by
    have hj := integral_le_sqrt_integral_sq hU_abs
    simp only [sq_abs] at hj; exact hj.trans (Real.sqrt_le_sqrt hU_sq_int)
  have hEP : ∫ ω, ‖perpConsensus (S ω)‖ ∂P ≤
      Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) :=
    (integral_le_sqrt_integral_sq hP_L2).trans ((Real.sqrt_le_sqrt hP_sq_int).trans_eq (by
      rw [Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv, mul_comm, one_div]))
  have hU_term : (1 / (t : ℝ)) * Real.sqrt ((t : ℝ) * ∑ j : Fin n, V j) =
      Real.sqrt (∑ j : Fin n, V j) / Real.sqrt (t : ℝ) := by
    rw [Real.sqrt_mul ht_pos.le]
    field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']; rw [Real.sq_sqrt ht_pos.le]
  have hsqrt_le_t : Real.sqrt (t : ℝ) ≤ (t : ℝ) := by
    rw [Real.sqrt_le_left ht_pos.le]
    nlinarith [(by exact_mod_cast ht : (1 : ℝ) ≤ t)]
  have hinv_t : 1 / (t : ℝ) ≤ 1 / Real.sqrt (t : ℝ) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr ht_pos) hsqrt_le_t
  have hP_term : (1 / (t : ℝ)) *
      (Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2))) ≤
      (1 / Real.sqrt (t : ℝ)) *
        (Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2))) :=
    mul_le_mul_of_nonneg_right hinv_t (by positivity)
  calc _ ≤ (1 / (t : ℝ)) * (Real.sqrt ((t : ℝ) * ∑ j : Fin n, V j) +
        Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2))) :=
        hmono.trans (mul_le_mul_of_nonneg_left (add_le_add hEU hEP) (by positivity))
    _ = (1 / (t : ℝ)) * Real.sqrt ((t : ℝ) * ∑ j : Fin n, V j) +
        (1 / (t : ℝ)) *
          (Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2))) := by ring
    _ ≤ Real.sqrt (∑ j : Fin n, V j) / Real.sqrt (t : ℝ) +
        (1 / Real.sqrt (t : ℝ)) *
          (Real.sqrt (∑ j : Fin n, V j) * (1 / Real.sqrt (1 - spectralBeta A hA ^ 2))) :=
        add_le_add hU_term.le hP_term
    _ = (1 + 1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
        Real.sqrt (∑ j : Fin n, V j) / Real.sqrt (t : ℝ) := by ring

/-- Heterogeneous-budget Table 2 Total Error bounds (both sharp $\ell_2$ and $\ell_1$) for online
Signal DP when $\beta^\star(A) < 1$ and $t \ge 1$, eliminating the spurious $\sqrt{n}$ factor on
CoP to match $\frac{1}{\sqrt{t}} \sum_{i=1}^n \Delta_i / \varepsilon_i$. -/
theorem heterogeneous_onlineSignalDP_totalError_laplace {S : Type*} {n : ℕ} [NeZero n]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hDS : A ∈ doublyStochastic ℝ (Fin n))
    (hβ : spectralBeta A hA < 1) (ξ : S → ℝ) (s : ℕ → Fin n → Ω → S) {m v : ℝ}
    (hs_L2 : ∀ r (j : Fin n), MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r (j : Fin n), ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r (j : Fin n), variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {Δ ε : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 < Δ i) (hε : ∀ i : Fin n, 0 < ε i)
    (d : ℕ → Fin n → Ω → ℝ)
    (hd_law : ∀ r (i : Fin n), HasLaw (d r i) (laplaceMeasure 0 (Δ i / ε i)) P)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (ν₀ : Fin n → ℝ) {t : ℕ} (ht : 1 ≤ t) :
    expectedL2Error P (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
        (fun _ _ ↦ m) ≤
      (1 + 1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
        ((Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2)) /
          Real.sqrt (t : ℝ)) ∧
    expectedL2Error P (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
        (fun _ _ ↦ m) ≤
      (1 + 1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
        ((Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * ∑ i : Fin n, Δ i / ε i) /
          Real.sqrt (t : ℝ)) := by
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : ∀ i : Fin n, 0 < Δ i / ε i := fun i ↦ div_pos (hΔ i) (hε i)
  let u : ℕ → Fin n → Ω → ℝ := fun r j ω ↦ ξ (s r j ω) - m
  have hu_L2 : ∀ r (j : Fin n), MemLp (u r j) 2 P := fun r j ↦ (hs_L2 r j).sub (memLp_const m)
  have hd_L2 : ∀ r (i : Fin n), MemLp (d r i) 2 P :=
    fun r i ↦ (hd_law r i).memLp (memLp_two_id_laplaceMeasure_zero (Δ i / ε i))
  have hv_nn : 0 ≤ v := by rw [← hs_var 0 ⟨0, NeZero.pos n⟩]; exact variance_nonneg _ _
  have hS_bd := online_sum_expectedL2Error_le hA hDS hβ hu_L2
    (fun r j ↦ by dsimp only [u]; rw [integral_sub ((hs_L2 r j).integrable one_le_two)
      (integrable_const m), hs_mean r j, integral_const, probReal_univ, one_smul, sub_self])
    (fun p q hpq ↦ by dsimp only [u]; rw [covariance_sub_const_left
      ((hs_L2 p.1 p.2).integrable one_le_two) m, covariance_sub_const_right
      ((hs_L2 q.1 q.2).integrable one_le_two) m]; exact hs_uncorr hpq)
    (fun _ ↦ hv_nn) (fun r j ↦ by
      dsimp only [u]; rw [variance_sub_const (hs_L2 r j).aestronglyMeasurable m, hs_var]) ht
  have hD_bd := online_sum_expectedL2Error_le hA hDS hβ hd_L2
    (fun r i ↦ by rw [(hd_law r i).integral_eq, integral_id_laplaceMeasure (hb i) 0])
    hd_uncorr (V := fun i ↦ 2 * (Δ i / ε i) ^ 2) (fun i ↦ by positivity)
    (fun r i ↦ by rw [(hd_law r i).variance_eq, variance_id_laplaceMeasure (hb i) 0]) ht
  have hS_int := (memLp_toEuclid_online_sum A hu_L2 t).2.integrable one_le_two
  have hD_int := (memLp_toEuclid_online_sum A hd_L2 t).2.integrable one_le_two
  have hm_eq : (1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun _ : Fin n ↦ m) =
      fun _ : Fin n ↦ m := by
    have hconst (τ : ℕ) : (A ^ τ) *ᵥ (fun _ : Fin n ↦ m) = fun _ : Fin n ↦ m := by
      ext i; rw [Matrix.mulVec, dotProduct]
      simp_rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic
        ((doublyStochastic ℝ (Fin n)).pow_mem hDS τ) i, one_mul]
    simp_rw [hconst, Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      one_div_mul_cancel ht0, one_smul]
  have hsplit (ω : Ω) : toEuclid (onlineSignalDP A ξ (fun r j ↦ s r j ω)
        (fun r j ↦ d r j ω) ν₀ t) - toEuclid (fun _ : Fin n ↦ m) =
      toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω)) +
        toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ d (t - τ) j ω)) := by
    rw [onlineSignalDP_eq_sum A _ _ _ ν₀ ht, ← toEuclid_add, ← toEuclid_sub]
    congr 1; conv_lhs => rw [← hm_eq]
    rw [← smul_add, ← smul_sub, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine congrArg _ (Finset.sum_congr rfl fun τ _ ↦ ?_)
    rw [← Matrix.mulVec_add, ← Matrix.mulVec_sub]; congr 1; ext j; simp [u, statVec_apply]; ring
  have htri (ω : Ω) : ‖toEuclid (onlineSignalDP A ξ (fun r j ↦ s r j ω)
        (fun r j ↦ d r j ω) ν₀ t) - toEuclid (fun _ : Fin n ↦ m)‖ ≤
      ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t, (A ^ τ) *ᵥ (fun j ↦ u (t - τ) j ω))‖ +
        ‖toEuclid ((1 / (t : ℝ)) • ∑ τ ∈ Finset.range t,
          (A ^ τ) *ᵥ (fun j ↦ d (t - τ) j ω))‖ := by rw [hsplit ω]; exact norm_add_le _ _
  have hmono := (integral_mono (Integrable.mono' (hS_int.add hD_int)
      ((((memLp_toEuclid_online_sum A hu_L2 t).1.add
        (memLp_toEuclid_online_sum A hd_L2 t).1).norm).congr
        (ae_of_all P fun ω ↦ by dsimp; rw [hsplit ω]))
      (ae_of_all P fun ω ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact htri ω))
    (hS_int.add hD_int) htri).trans_eq (integral_add hS_int hD_int)
  have hS_simp : ∑ _j : Fin n, v = (n : ℝ) * v := by simp
  have hD_simp : Real.sqrt (∑ i : Fin n, 2 * (Δ i / ε i) ^ 2) =
      Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2) := by
    rw [← Finset.mul_sum, Real.sqrt_mul (by norm_num)]
  rw [hS_simp] at hS_bd; rw [hD_simp] at hD_bd
  have hte1 : expectedL2Error P
      (fun ω ↦ onlineSignalDP A ξ (fun r j ↦ s r j ω) (fun r j ↦ d r j ω) ν₀ t)
      (fun _ _ ↦ m) ≤
      (1 + 1 / Real.sqrt (1 - spectralBeta A hA ^ 2)) *
        ((Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (Δ i / ε i) ^ 2)) /
          Real.sqrt (t : ℝ)) := by
    rw [expectedL2Error_def]
    exact (hmono.trans (add_le_add hS_bd hD_bd)).trans_eq (by ring)
  refine ⟨hte1, hte1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sqrt_sum_sq_le_sum (fun i : Fin n ↦ Δ i / ε i) fun i ↦ (hb i).le)
      (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)) (by positivity))⟩

/-- Heterogeneous-budget Table 2 privacy and Total Error bounds for online Network DP
(Algorithm 5, `onlineNetworkDP`) with per-agent sensitivities
$\Delta_{\mathrm{net},i} = \max\{\max_{j \in \mathcal{N}_i} a_{ij}, \Delta_i\}$ and budgets
$\varepsilon_i > 0$ when $\nu_0 = c_0 \mathbf{1}$ and $t \ge 1$. Holds without assuming
$\beta^\star(A) < 1$ and directly yields the factor-free $\frac{1}{\sqrt{t}} \sum_i
\Delta_{\mathrm{net},i} / \varepsilon_i$ rate alongside the $(1 + \sqrt{(n-1)/(3 - 2\beta^\star)})$
bound. -/
theorem heterogeneous_onlineNetworkDP_totalError_laplace {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm)
    (hDS : A ∈ doublyStochastic ℝ (Fin n)) (ξ : ℝ → ℝ) {s : ℕ → Fin n → Ω → ℝ} {m v : ℝ}
    {Δ ε : Fin n → ℝ} (hξ : ∀ i : Fin n, HasGlobalSensitivity ξ (Δ i))
    (hε : ∀ i : Fin n, 0 < ε i) (hb_pos : ∀ i : Fin n, 0 < max (maxNeighborWeight G A i) (Δ i))
    (hs_L2 : ∀ r j, MemLp (fun ω ↦ ξ (s r j ω)) 2 P)
    (hs_mean : ∀ r j, ∫ ω, ξ (s r j ω) ∂P = m)
    (hs_var : ∀ r j, variance (fun ω ↦ ξ (s r j ω)) P = v)
    (hs_uncorr : Pairwise fun p q : ℕ × Fin n ↦
      cov[fun ω ↦ ξ (s p.1 p.2 ω), fun ω ↦ ξ (s q.1 q.2 ω); P] = 0)
    {d : ℕ → Fin n → Ω → ℝ} (hd_law : ∀ r i, HasLaw (d r i)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) (Δ i) / ε i)) P)
    (hd_uncorr : Pairwise fun p q : ℕ × Fin n ↦ cov[d p.1 p.2, d q.1 q.2; P] = 0)
    (c₀ : ℝ) {t : ℕ} (ht : 1 ≤ t) :
    (∀ i : Fin n, IsMetricNetworkDP ξ
      (fun ν_nbr : G.neighborSet i → ℝ ↦ ∑ j : G.neighborSet i, A i j.1 * ν_nbr j)
      (laplaceMeasure 0 (max (maxNeighborWeight G A i) (Δ i) / ε i)) (ε i)) ∧
    expectedL2Error P (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω)
        (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) (fun _ _ ↦ m) ≤
      (Real.sqrt ((n : ℝ) * v) +
        Real.sqrt 2 * Real.sqrt (∑ i : Fin n, (max (maxNeighborWeight G A i) (Δ i) / ε i) ^ 2)) /
          Real.sqrt (t : ℝ) ∧
    expectedL2Error P (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω)
        (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) (fun _ _ ↦ m) ≤
      (Real.sqrt ((n : ℝ) * v) +
        Real.sqrt 2 * ∑ i : Fin n, max (maxNeighborWeight G A i) (Δ i) / ε i) /
          Real.sqrt (t : ℝ) ∧
    expectedL2Error P (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω)
        (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) (fun _ _ ↦ m) ≤
      ((Real.sqrt ((n : ℝ) * v) +
          Real.sqrt 2 * ∑ i : Fin n, max (maxNeighborWeight G A i) (Δ i) / ε i) /
        Real.sqrt (t : ℝ)) * (1 + Real.sqrt (((n : ℝ) - 1) / (3 - 2 * spectralBeta A hA))) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hA_nn : ∀ i j : Fin n, G.Adj i j → 0 ≤ A i j :=
    fun _ _ _ ↦ nonneg_of_mem_doublyStochastic hDS
  let b : Fin n → ℝ := fun i ↦ max (maxNeighborWeight G A i) (Δ i) / ε i
  have hb : ∀ i : Fin n, 0 < b i := fun i ↦ div_pos (hb_pos i) (hε i)
  have hd_L2 : ∀ r i, MemLp (d r i) 2 P :=
    fun r i ↦ (hd_law r i).memLp (memLp_two_id_laplaceMeasure_zero (b i))
  have hd_mean : ∀ r i, ∫ ω, d r i ω ∂P = 0 :=
    fun r i ↦ by rw [(hd_law r i).integral_eq, integral_id_laplaceMeasure (hb i) 0]
  have hd_var : ∀ r i, variance (d r i) P = 2 * b i ^ 2 :=
    fun r i ↦ by rw [(hd_law r i).variance_eq, variance_id_laplaceMeasure (hb i) 0]
  have hte := (onlineNetworkDP_totalError_bound hA hDS ξ hs_L2 hs_mean hs_var hs_uncorr
    hd_L2 hd_mean hd_uncorr c₀ ht).1
  have hsum_d : ∑ i : Fin n, ∑ τ ∈ Finset.range t, variance (d (t - τ) i) P =
      2 * (t : ℝ) * ∑ i : Fin n, b i ^ 2 := by
    simp only [hd_var, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hte_l2 : expectedL2Error P (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω)
      (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) (fun _ _ ↦ m) ≤
      (Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * Real.sqrt (∑ i : Fin n, b i ^ 2)) /
        Real.sqrt (t : ℝ) := by
    rw [hsum_d] at hte
    refine hte.trans_eq ?_
    rw [show (n : ℝ) * (t : ℝ) * v = (t : ℝ) * ((n : ℝ) * v) by ring,
      show 2 * (t : ℝ) * ∑ i : Fin n, b i ^ 2 = (t : ℝ) * (2 * ∑ i : Fin n, b i ^ 2) by ring,
      Real.sqrt_mul ht_pos.le, Real.sqrt_mul ht_pos.le,
      show Real.sqrt (2 * ∑ i : Fin n, b i ^ 2) = Real.sqrt 2 * Real.sqrt (∑ i : Fin n, b i ^ 2)
        from Real.sqrt_mul (by norm_num) _]
    field_simp [ht_pos.ne', (Real.sqrt_pos.mpr ht_pos).ne']; rw [Real.sq_sqrt ht_pos.le]
  have hte_l1 : expectedL2Error P (fun ω ↦ onlineNetworkDP A ξ (fun r j ↦ s r j ω)
      (fun r j ↦ d r j ω) (fun _ ↦ c₀) t) (fun _ _ ↦ m) ≤
      (Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * ∑ i : Fin n, b i) / Real.sqrt (t : ℝ) :=
    hte_l2.trans (div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sqrt_sum_sq_le_sum b fun i ↦ (hb i).le) (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _))
  have hrhs_nn : 0 ≤ (Real.sqrt ((n : ℝ) * v) + Real.sqrt 2 * ∑ i : Fin n, b i) /
      Real.sqrt (t : ℝ) :=
    div_nonneg (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ (hb i).le))) (Real.sqrt_nonneg _)
  exact ⟨fun i ↦ (onlineNetworkDP_step_isMetricNetworkDP G i (hA_nn i) (hξ i) (hb_pos i) (hε i)
    ht).1, hte_l2, hte_l1, hte_l1.trans (le_mul_of_one_le_right hrhs_nn
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)))⟩

/-! ### 2. Joint Eavesdropper Privacy (`supp:eq:heterogenous-privacy-global-provacy-bound`) -/

/-- Product heterogeneous Laplace mechanism releasing $\xi(s_i) + d_i$ with independent
coordinatewise noise $d_i \sim \mathrm{Lap}(0, \Delta_i / \varepsilon_i)$. -/
noncomputable def heteroProductLaplace {n : ℕ} (ξ : ℝ → ℝ) (Δ ε : Fin n → ℝ) (s : Fin n → ℝ) :
    Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n ↦ laplaceMeasure (ξ (s i)) (Δ i / ε i)

lemma heteroProductLaplace_def {n : ℕ} (ξ : ℝ → ℝ) (Δ ε : Fin n → ℝ) (s : Fin n → ℝ) :
    heteroProductLaplace ξ Δ ε s =
      Measure.pi fun i : Fin n ↦ laplaceMeasure (ξ (s i)) (Δ i / ε i) := by rfl

/-- Joint eavesdropper privacy bound (`supp:eq:heterogenous-privacy-global-provacy-bound`):
if $\xi$ has per-coordinate sensitivity $\Delta_i > 0$ and budgets $\varepsilon_i > 0$, then for
any signal profiles $s, s'$ with $\|s - s'\|_1 \le 1$, `heteroProductLaplace ξ Δ ε s` and
`heteroProductLaplace ξ Δ ε s'` are $(\max_i \varepsilon_i, 0)$-indistinguishable and hence
$(\sum_{i=1}^n \varepsilon_i, 0)$-indistinguishable. -/
theorem heteroProductLaplace_isApproxIndistinguishable {n : ℕ} [NeZero n] (ξ : ℝ → ℝ)
    {Δ ε : Fin n → ℝ} (hξ : ∀ i : Fin n, HasGlobalSensitivity ξ (Δ i))
    (hΔ : ∀ i : Fin n, 0 < Δ i) (hε : ∀ i : Fin n, 0 < ε i)
    {s s' : Fin n → ℝ} (hs : ∑ i : Fin n, |s i - s' i| ≤ 1) :
    InformationTheory.IsApproxIndistinguishable (Finset.univ.sup' Finset.univ_nonempty ε) 0
        (heteroProductLaplace ξ Δ ε s) (heteroProductLaplace ξ Δ ε s') ∧
      InformationTheory.IsApproxIndistinguishable (∑ i : Fin n, ε i) 0
        (heteroProductLaplace ξ Δ ε s) (heteroProductLaplace ξ Δ ε s') := by
  have hpi : InformationTheory.IsApproxIndistinguishable
      (∑ i : Fin n, |ξ (s i) - ξ (s' i)| / (Δ i / ε i)) 0
      (heteroProductLaplace ξ Δ ε s) (heteroProductLaplace ξ Δ ε s') := by
    rw [heteroProductLaplace_def, heteroProductLaplace_def]
    exact InformationTheory.IsApproxIndistinguishable.pi fun i ↦
      InformationTheory.isApproxIndistinguishable_laplaceMeasure (div_pos (hΔ i) (hε i))
        (ξ (s i)) (ξ (s' i))
  have hsup_nn : 0 ≤ Finset.univ.sup' Finset.univ_nonempty ε :=
    (hε ⟨0, NeZero.pos n⟩).le.trans (Finset.le_sup' ε (Finset.mem_univ _))
  have hbound_sup : ∑ i : Fin n, |ξ (s i) - ξ (s' i)| / (Δ i / ε i) ≤
      Finset.univ.sup' Finset.univ_nonempty ε := by
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.le.trans
      ((mul_le_mul_of_nonneg_left hs hsup_nn).trans_eq (mul_one _)))
    rw [show |ξ (s i) - ξ (s' i)| / (Δ i / ε i) = (ε i / Δ i) * |ξ (s i) - ξ (s' i)| by
      field_simp [(hΔ i).ne', (hε i).ne']]
    exact ((mul_le_mul_of_nonneg_left ((hasGlobalSensitivity_iff.mp (hξ i)).2 (s i) (s' i))
      (div_pos (hε i) (hΔ i)).le).trans_eq (by field_simp [(hΔ i).ne'])).trans
      (mul_le_mul_of_nonneg_right (Finset.le_sup' ε (Finset.mem_univ i)) (abs_nonneg _))
  have h1 := hpi.mono hbound_sup le_rfl
  exact ⟨h1, h1.mono (Finset.sup'_le _ _ fun i _ ↦
    Finset.single_le_sum (fun j _ ↦ (hε j).le) (Finset.mem_univ i)) le_rfl⟩

/-! ### 3. Centralized Budget Optimization (`supp:eq:heterogeneous_eps`) & Proposition C.3 -/

/-- Privacy overhead objective $\sum_{i=1}^n \Delta_i / x_i$ in Problems
`\label{supp:eq:heterogeneous_eps}` and `\label{supp:eq:heterogeneous_eps_nbr}`. -/
noncomputable def heteroPrivacyObj {n : ℕ} (Δ x : Fin n → ℝ) : ℝ := ∑ i : Fin n, Δ i / x i

lemma heteroPrivacyObj_def {n : ℕ} (Δ x : Fin n → ℝ) :
    heteroPrivacyObj Δ x = ∑ i : Fin n, Δ i / x i := by rfl

/-- Feasibility predicate for the centralized heterogeneous budget allocation problem
`\label{supp:eq:heterogeneous_eps}`: $0 < x_i \le \varepsilon_{i,\max}$ for all $i$ and
$\sum_{i=1}^n x_i \le n \varepsilon$. -/
def IsHeteroBudgetFeasible {n : ℕ} (ε : ℝ) (ε_max x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∑ i : Fin n, x i ≤ (n : ℝ) * ε

lemma isHeteroBudgetFeasible_def {n : ℕ} (ε : ℝ) (ε_max x : Fin n → ℝ) :
    IsHeteroBudgetFeasible ε ε_max x =
      ((∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∑ i : Fin n, x i ≤ (n : ℝ) * ε) := by rfl

@[simp] lemma isHeteroBudgetFeasible_iff {n : ℕ} {ε : ℝ} {ε_max x : Fin n → ℝ} :
    IsHeteroBudgetFeasible ε ε_max x ↔
      (∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∑ i : Fin n, x i ≤ (n : ℝ) * ε := by rfl

/-- Exact KKT water-filling budget allocation
$x_i(\lambda) = \min\{\varepsilon_{i,\max}, \sqrt{\Delta_i / \lambda}\}$. -/
noncomputable def waterfillingBudget {n : ℕ} (Δ ε_max : Fin n → ℝ) (lam : ℝ) (i : Fin n) : ℝ :=
  min (ε_max i) (Real.sqrt (Δ i / lam))

lemma waterfillingBudget_def {n : ℕ} (Δ ε_max : Fin n → ℝ) (lam : ℝ) :
    waterfillingBudget Δ ε_max lam = fun i ↦ min (ε_max i) (Real.sqrt (Δ i / lam)) := by rfl

@[simp] lemma waterfillingBudget_apply {n : ℕ} (Δ ε_max : Fin n → ℝ) (lam : ℝ) (i : Fin n) :
    waterfillingBudget Δ ε_max lam i = min (ε_max i) (Real.sqrt (Δ i / lam)) := by rfl

/-- The closed-form allocation formula $\min\{\varepsilon_{i,\max},
n\varepsilon \sqrt{\Delta_i} / \sum_{j=1}^n \sqrt{\Delta_j}\}$ stated in Proposition C.3(1). -/
noncomputable def paperClosedFormBudget {n : ℕ} (Δ ε_max : Fin n → ℝ) (ε : ℝ) (i : Fin n) : ℝ :=
  min (ε_max i) ((n : ℝ) * ε * Real.sqrt (Δ i) / ∑ j : Fin n, Real.sqrt (Δ j))

lemma paperClosedFormBudget_def {n : ℕ} (Δ ε_max : Fin n → ℝ) (ε : ℝ) :
    paperClosedFormBudget Δ ε_max ε = fun i ↦
      min (ε_max i) ((n : ℝ) * ε * Real.sqrt (Δ i) / ∑ j : Fin n, Real.sqrt (Δ j)) := by rfl

@[simp] lemma paperClosedFormBudget_apply {n : ℕ} (Δ ε_max : Fin n → ℝ) (ε : ℝ) (i : Fin n) :
    paperClosedFormBudget Δ ε_max ε i =
      min (ε_max i) ((n : ℝ) * ε * Real.sqrt (Δ i) / ∑ j : Fin n, Real.sqrt (Δ j)) := by rfl

/-- Erratum 1 to Proposition `\label{proposition:benefit-of-heterogenity}`(1): the closed-form
expression `paperClosedFormBudget` can be strictly suboptimal when a coordinate is capped by
$\varepsilon_{i,\max}$. On $n = 2$, $\varepsilon = 1$, $\Delta = (1, 1)$, $\varepsilon_{\max} =
(1/2, 2)$, `paperClosedFormBudget` gives $(1/2, 1)$ with objective $3$, whereas $(1/2, 3/2)$ is
feasible with objective $8/3 < 3$. -/
theorem erratum_propC3_closed_form_suboptimal :
    let Δ : Fin 2 → ℝ := ![1, 1]
    let ε_max : Fin 2 → ℝ := ![1 / 2, 2]
    let x_paper : Fin 2 → ℝ := paperClosedFormBudget Δ ε_max 1
    let x_better : Fin 2 → ℝ := ![1 / 2, 3 / 2]
    (2 : ℝ) * 1 ≤ ∑ i : Fin 2, ε_max i ∧
      IsHeteroBudgetFeasible 1 ε_max x_paper ∧
      IsHeteroBudgetFeasible 1 ε_max x_better ∧
      heteroPrivacyObj Δ x_paper = 3 ∧
      heteroPrivacyObj Δ x_better = 8 / 3 ∧
      heteroPrivacyObj Δ x_better < heteroPrivacyObj Δ x_paper := by
  intro Δ ε_max x_paper x_better
  have hx0 : x_paper 0 = 1 / 2 := by
    simp [x_paper, paperClosedFormBudget_apply, Δ, ε_max, Fin.sum_univ_two]; norm_num
  have hx1 : x_paper 1 = 1 := by
    simp [x_paper, paperClosedFormBudget_apply, Δ, ε_max, Fin.sum_univ_two]; norm_num
  have hobj_p : heteroPrivacyObj Δ x_paper = 3 := by
    rw [heteroPrivacyObj_def, Fin.sum_univ_two, hx0, hx1]; simp [Δ]; norm_num
  have hobj_b : heteroPrivacyObj Δ x_better = 8 / 3 := by
    rw [heteroPrivacyObj_def, Fin.sum_univ_two]; simp [Δ, x_better]; norm_num
  exact ⟨by simp [ε_max, Fin.sum_univ_two],
    ⟨fun i ↦ by fin_cases i <;> dsimp <;> simp [hx0, hx1, ε_max],
      by rw [Fin.sum_univ_two, hx0, hx1]; norm_num⟩,
    ⟨fun i ↦ by fin_cases i <;> simp [x_better, ε_max]; norm_num,
      by simp [x_better, Fin.sum_univ_two]; norm_num⟩, hobj_p, hobj_b, by linarith⟩

/-- Erratum 2 to Proposition `\label{proposition:benefit-of-heterogenity}`(1): the inequality
$\frac{\sum_i \Delta_i / x_i}{\sum_i \Delta_i / \varepsilon} \le 1$ fails without the missing
assumption $\varepsilon \le \varepsilon_{i,\max}$ for all $i$. On $n = 2$, $\varepsilon = 1$,
$\Delta = (100, 1)$, $\varepsilon_{\max} = (1/10, 10)$, we have $\sum_i \varepsilon_{i,\max} \ge
2\varepsilon$, the feasible set is nonempty, yet every feasible $x$ satisfies
$\frac{\sum_i \Delta_i / x_i}{\sum_i \Delta_i / 1} > 1$. -/
theorem erratum_propC3_ratio_le_one_fails :
    let Δ : Fin 2 → ℝ := ![100, 1]
    let ε_max : Fin 2 → ℝ := ![1 / 10, 10]
    (2 : ℝ) * 1 ≤ ∑ i : Fin 2, ε_max i ∧
      (∃ x : Fin 2 → ℝ, IsHeteroBudgetFeasible 1 ε_max x) ∧
      ∀ x : Fin 2 → ℝ, IsHeteroBudgetFeasible 1 ε_max x →
        1 < heteroPrivacyObj Δ x / heteroPrivacyObj Δ (fun _ ↦ 1) := by
  intro Δ ε_max
  refine ⟨by simp [ε_max, Fin.sum_univ_two]; norm_num,
    ⟨![1 / 10, 1], fun i ↦ by fin_cases i <;> simp [ε_max],
      by simp [Fin.sum_univ_two]; norm_num⟩, fun x hx ↦ ?_⟩
  have hx0_le : x 0 ≤ 1 / 10 := by simpa [ε_max] using (hx.1 0).2
  have h10 : 10 ≤ 1 / x 0 := (le_div_iff₀ (hx.1 0).1).mpr (by linarith)
  rw [show heteroPrivacyObj Δ (fun _ ↦ 1) = 101 by
      rw [heteroPrivacyObj_def, Fin.sum_univ_two]; simp [Δ]; norm_num,
    one_lt_div (by norm_num), heteroPrivacyObj_def, Fin.sum_univ_two]
  simp [Δ]; linarith [inv_pos.mpr (hx.1 1).1, show 100 / x 0 = 100 * (1 / x 0) by ring]

/-- Repaired Proposition C.3(2): when $\sum_{i=1}^n \varepsilon_{i,\max} \le n \varepsilon$ and
$\Delta_i, \varepsilon_{i,\max} > 0$, $\varepsilon_{\max}$ is the unique global minimizer of
`heteroPrivacyObj Δ` over the feasible set. -/
theorem heteroBudget_isMinOn_of_sum_le {n : ℕ} {ε : ℝ} {Δ ε_max : Fin n → ℝ}
    (hΔ : ∀ i : Fin n, 0 < Δ i) (hmax : ∀ i : Fin n, 0 < ε_max i)
    (hsum : ∑ i : Fin n, ε_max i ≤ (n : ℝ) * ε) :
    IsHeteroBudgetFeasible ε ε_max ε_max ∧
      IsMinOn (heteroPrivacyObj Δ) {x | IsHeteroBudgetFeasible ε ε_max x} ε_max ∧
      ∀ x : Fin n → ℝ, IsHeteroBudgetFeasible ε ε_max x → x ≠ ε_max →
        heteroPrivacyObj Δ ε_max < heteroPrivacyObj Δ x := by
  have hterm_le : ∀ {x : Fin n → ℝ}, IsHeteroBudgetFeasible ε ε_max x → ∀ i : Fin n,
      Δ i / ε_max i ≤ Δ i / x i := fun hx i ↦
    div_le_div_of_nonneg_left (hΔ i).le (hx.1 i).1 (hx.1 i).2
  refine ⟨⟨fun i ↦ ⟨hmax i, le_rfl⟩, hsum⟩,
    fun x hx ↦ Finset.sum_le_sum fun i _ ↦ hterm_le hx i, fun x hx hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ < ε_max i₀ := by
    by_contra hall; push Not at hall; exact hne (funext fun i ↦ le_antisymm (hx.1 i).2 (hall i))
  exact Finset.sum_lt_sum (fun i _ ↦ hterm_le hx i)
    ⟨i₀, Finset.mem_univ i₀, div_lt_div_of_pos_left (hΔ i₀) (hx.1 i₀).1 hi₀⟩

private lemma waterfillingBudget_antitone {n : ℕ} (Δ ε_max : Fin n → ℝ)
    (hΔ : ∀ i : Fin n, 0 < Δ i) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂)
    (i : Fin n) :
    waterfillingBudget Δ ε_max lam₂ i ≤ waterfillingBudget Δ ε_max lam₁ i := by
  simp only [waterfillingBudget_apply]
  exact min_le_min le_rfl (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left (hΔ i).le hlam₁ hle))

/-- Existence of a positive water-filling multiplier $\lambda > 0$ whenever
$n \varepsilon \le \sum_{i=1}^n \varepsilon_{i,\max}$. -/
theorem heteroBudget_waterfilling_exists {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {Δ ε_max : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 < Δ i) (hmax : ∀ i : Fin n, 0 < ε_max i)
    (hsum : (n : ℝ) * ε ≤ ∑ i : Fin n, ε_max i) :
    ∃ lam : ℝ, 0 < lam ∧ ∑ i : Fin n, waterfillingBudget Δ ε_max lam i = (n : ℝ) * ε := by
  let lam_lo := Finset.univ.inf' Finset.univ_nonempty (fun i : Fin n ↦ Δ i / ε_max i ^ 2)
  have hlam_lo_pos : 0 < lam_lo :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ div_pos (hΔ i) (sq_pos_of_pos (hmax i))
  have hS_lo : ∑ i : Fin n, waterfillingBudget Δ ε_max lam_lo i = ∑ i : Fin n, ε_max i :=
    Finset.sum_congr rfl fun i _ ↦ (waterfillingBudget_apply _ _ _ _).trans <| min_eq_left <|
      Real.le_sqrt_of_sq_le <| (le_div_iff₀ hlam_lo_pos).mpr <| by
        nlinarith [(le_div_iff₀ (sq_pos_of_pos (hmax i))).mp
          (Finset.inf'_le (fun i : Fin n ↦ Δ i / ε_max i ^ 2) (Finset.mem_univ i))]
  let S_sqrt := ∑ i : Fin n, Real.sqrt (Δ i)
  have hS_sqrt_pos : 0 < S_sqrt :=
    Finset.sum_pos (fun i _ ↦ Real.sqrt_pos.mpr (hΔ i)) Finset.univ_nonempty
  have hnε_pos : 0 < (n : ℝ) * ε := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hε
  let lam_hi0 := S_sqrt ^ 2 / ((n : ℝ) * ε) ^ 2
  have hS_hi0 : ∑ i : Fin n, waterfillingBudget Δ ε_max lam_hi0 i ≤ (n : ℝ) * ε := by
    have hsq : Real.sqrt lam_hi0 = S_sqrt / ((n : ℝ) * ε) := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hS_sqrt_pos.le, Real.sqrt_sq hnε_pos.le]
    have hterm (i : Fin n) : waterfillingBudget Δ ε_max lam_hi0 i ≤
        Real.sqrt (Δ i) * ((n : ℝ) * ε) / S_sqrt := (min_le_right _ _).trans_eq <| by
      rw [Real.sqrt_div (hΔ i).le, hsq]; field_simp [hS_sqrt_pos.ne', hnε_pos.ne']
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq <| by
      rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hS_sqrt_pos.ne']
  have hS_hi : ∑ i : Fin n, waterfillingBudget Δ ε_max (max lam_lo lam_hi0) i ≤ (n : ℝ) * ε :=
    (Finset.sum_le_sum fun i _ ↦ waterfillingBudget_antitone Δ ε_max hΔ
      (div_pos (sq_pos_of_pos hS_sqrt_pos) (sq_pos_of_pos hnε_pos))
      (le_max_right _ _) i).trans hS_hi0
  have hf_cont : ContinuousOn (fun lam ↦ ∑ i : Fin n, waterfillingBudget Δ ε_max lam i)
      (Set.Icc lam_lo (max lam_lo lam_hi0)) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ ContinuousOn.inf continuousOn_const
      ((continuousOn_const.div continuousOn_id fun (lam : ℝ) (hlam : lam ∈ Set.Icc lam_lo _) ↦
        ne_of_gt (lt_of_lt_of_le hlam_lo_pos hlam.1)).sqrt)
  obtain ⟨lam, hlam_mem, hlam_eq⟩ := intermediate_value_Icc'
    (le_max_left lam_lo lam_hi0) hf_cont ⟨hS_hi, hS_lo.symm ▸ hsum⟩
  exact ⟨lam, lt_of_lt_of_le hlam_lo_pos hlam_mem.1, hlam_eq⟩

/-- Uniqueness and existence of the positive water-filling multiplier $\lambda > 0$ under the
strict slack condition $n \varepsilon < \sum_{i=1}^n \varepsilon_{i,\max}$. -/
theorem heteroBudget_waterfilling_existsUnique {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε)
    {Δ ε_max : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 < Δ i) (hmax : ∀ i : Fin n, 0 < ε_max i)
    (hsum : (n : ℝ) * ε < ∑ i : Fin n, ε_max i) :
    ∃! lam : ℝ, 0 < lam ∧ ∑ i : Fin n, waterfillingBudget Δ ε_max lam i = (n : ℝ) * ε := by
  obtain ⟨lam, hlam_pos, hlam_eq⟩ := heteroBudget_waterfilling_exists hε hΔ hmax hsum.le
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, fun lam' ⟨hlam'_pos, hlam'_eq⟩ ↦ ?_⟩
  have hstrict {a b : ℝ} (ha : 0 < a) (hab : a < b)
      (ha_eq : ∑ i : Fin n, waterfillingBudget Δ ε_max a i = (n : ℝ) * ε) :
      ∑ i : Fin n, waterfillingBudget Δ ε_max b i < (n : ℝ) * ε := by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, waterfillingBudget Δ ε_max a i₀ < ε_max i₀ := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hall i]
    have hmin_eq : waterfillingBudget Δ ε_max a i₀ = Real.sqrt (Δ i₀ / a) := by
      rw [waterfillingBudget_apply]
      exact min_eq_right (le_of_not_gt fun hlt ↦ by simp [min_eq_left hlt.le] at hi₀)
    have hi₀_wf : waterfillingBudget Δ ε_max b i₀ < waterfillingBudget Δ ε_max a i₀ := by
      rw [hmin_eq, waterfillingBudget_apply]
      exact (min_le_right _ _).trans_lt (Real.sqrt_lt_sqrt (div_nonneg (hΔ i₀).le
        (ha.trans hab).le) (div_lt_div_of_pos_left (hΔ i₀) ha hab))
    linarith [Finset.sum_lt_sum (fun i _ ↦ waterfillingBudget_antitone Δ ε_max hΔ ha hab.le i)
      ⟨i₀, Finset.mem_univ i₀, hi₀_wf⟩]
  rcases lt_trichotomy lam' lam with hlt | rfl | hgt
  · exact False.elim ((hstrict hlam'_pos hlt hlam'_eq).ne hlam_eq)
  · rfl
  · exact False.elim ((hstrict hlam_pos hgt hlam_eq).ne hlam'_eq)

/-- Repaired Proposition C.3(1) optimality: any positive $\lambda > 0$ whose water-filling
allocation satisfies $\sum_{i=1}^n x_i^\star(\lambda) = n \varepsilon$ yields the unique global
minimizer of `heteroPrivacyObj Δ` over the feasible set. -/
theorem heteroBudget_isMinOn_of_waterfilling {n : ℕ} {ε lam : ℝ} (hlam : 0 < lam)
    {Δ ε_max : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 < Δ i) (hmax : ∀ i : Fin n, 0 < ε_max i)
    (hsum : ∑ i : Fin n, waterfillingBudget Δ ε_max lam i = (n : ℝ) * ε) :
    let xstar := waterfillingBudget Δ ε_max lam
    IsHeteroBudgetFeasible ε ε_max xstar ∧
      IsMinOn (heteroPrivacyObj Δ) {x | IsHeteroBudgetFeasible ε ε_max x} xstar ∧
      ∀ x : Fin n → ℝ, IsHeteroBudgetFeasible ε ε_max x → x ≠ xstar →
        heteroPrivacyObj Δ xstar < heteroPrivacyObj Δ x := by
  intro xstar
  have hx_pos : ∀ i : Fin n, 0 < xstar i :=
    fun i ↦ lt_min (hmax i) (Real.sqrt_pos.mpr (div_pos (hΔ i) hlam))
  have hpt : ∀ {x : Fin n → ℝ}, IsHeteroBudgetFeasible ε ε_max x → ∀ i : Fin n,
      Δ i / xstar i - lam * (x i - xstar i) +
          Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2) ≤ Δ i / x i := fun {x} hx i ↦ by
    have hid : Δ i / x i = Δ i / xstar i - (Δ i / xstar i ^ 2) * (x i - xstar i) +
        Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2) := by
      field_simp [(hx.1 i).1.ne', (hx_pos i).ne']; ring
    have hgrad : -lam * (x i - xstar i) ≤ -(Δ i / xstar i ^ 2) * (x i - xstar i) := by
      by_cases hcap : ε_max i ≤ Real.sqrt (Δ i / lam)
      · have hxs_eq : xstar i = ε_max i := min_eq_left hcap
        have hsq_le := hxs_eq ▸ (Real.le_sqrt (hmax i).le (div_pos (hΔ i) hlam).le).mp hcap
        have hlam_le : lam ≤ Δ i / xstar i ^ 2 := (le_div_iff₀ (sq_pos_of_pos (hx_pos i))).mpr
          (by linarith [(le_div_iff₀ hlam).mp hsq_le])
        have hdx : x i - xstar i ≤ 0 := by linarith [(hx.1 i).2, hxs_eq]
        nlinarith
      · push Not at hcap
        have hlam_eq : Δ i / xstar i ^ 2 = lam := by
          rw [show xstar i = Real.sqrt (Δ i / lam) from min_eq_right hcap.le,
            Real.sq_sqrt (div_pos (hΔ i) hlam).le]; field_simp [hlam.ne', (hΔ i).ne']
        rw [hlam_eq]
    linarith
  have hsum_ineq : ∀ {x : Fin n → ℝ}, IsHeteroBudgetFeasible ε ε_max x →
      heteroPrivacyObj Δ xstar + ∑ i : Fin n, Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2) ≤
        heteroPrivacyObj Δ x := fun {x} hx ↦ by
    rw [heteroPrivacyObj_def Δ xstar, heteroPrivacyObj_def Δ x]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt hx i
    have hxsum : ∑ i : Fin n, xstar i = (n : ℝ) * ε := hsum
    have h2 : ∑ i : Fin n, (Δ i / xstar i - lam * (x i - xstar i) +
          Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2)) =
        (∑ i : Fin n, Δ i / xstar i) + lam * ((n : ℝ) * ε - ∑ i : Fin n, x i) +
          ∑ i : Fin n, Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hxsum]; ring
    linarith [h1, mul_nonneg hlam.le (sub_nonneg.mpr hx.2)]
  have hquad_nn {x : Fin n → ℝ} (hx : IsHeteroBudgetFeasible ε ε_max x) (i : Fin n) :
      0 ≤ Δ i * (x i - xstar i) ^ 2 / (x i * xstar i ^ 2) :=
    div_nonneg (mul_nonneg (hΔ i).le (sq_nonneg _)) (mul_nonneg (hx.1 i).1.le (sq_nonneg _))
  refine ⟨⟨fun i ↦ ⟨hx_pos i, min_le_left _ _⟩, hsum.le⟩,
    fun x hx ↦ (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hquad_nn hx i)).trans
      (hsum_ineq hx), fun x hx hne ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin n, x i₀ ≠ xstar i₀ := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  exact (lt_add_of_pos_right _ (Finset.sum_pos' (fun i _ ↦ hquad_nn hx i)
    ⟨i₀, Finset.mem_univ i₀, div_pos (mul_pos (hΔ i₀) (sq_pos_of_ne_zero (sub_ne_zero.mpr hi₀)))
      (mul_pos (hx.1 i₀).1 (sq_pos_of_pos (hx_pos i₀)))⟩)).trans_le (hsum_ineq hx)

/-- Proposition C.3(1) lower bound: for every positive allocation $x$ satisfying
$\sum_{i=1}^n x_i \le n \varepsilon$, the relative overhead satisfies
$\frac{\min_i \Delta_i}{\max_i \Delta_i} \le
\frac{\sum_{i=1}^n \Delta_i / x_i}{\sum_{i=1}^n \Delta_i / \varepsilon}$. -/
theorem heteroBudget_lower_bound {n : ℕ} [NeZero n] {ε : ℝ} (hε : 0 < ε) {Δ x : Fin n → ℝ}
    (hΔ : ∀ i : Fin n, 0 < Δ i) (hx_pos : ∀ i : Fin n, 0 < x i)
    (hx_sum : ∑ i : Fin n, x i ≤ (n : ℝ) * ε) :
    Finset.univ.inf' Finset.univ_nonempty Δ / Finset.univ.sup' Finset.univ_nonempty Δ ≤
      heteroPrivacyObj Δ x / heteroPrivacyObj Δ (fun _ ↦ ε) := by
  let Δ_min := Finset.univ.inf' Finset.univ_nonempty Δ
  let Δ_max := Finset.univ.sup' Finset.univ_nonempty Δ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : Fin n ↦ Real.sqrt (Δ i / x i)) (fun i : Fin n ↦ Real.sqrt (x i))
  rw [Finset.sum_congr rfl fun i _ ↦ by
      rw [← Real.sqrt_mul (div_pos (hΔ i) (hx_pos i)).le, div_mul_cancel₀ _ (hx_pos i).ne'],
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (div_pos (hΔ i) (hx_pos i)).le,
    Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (hx_pos i).le] at hcs
  have hsqrt_min : (n : ℝ) * Real.sqrt Δ_min ≤ ∑ i : Fin n, Real.sqrt (Δ i) :=
    (show (n : ℝ) * Real.sqrt Δ_min = ∑ _i : Fin n, Real.sqrt Δ_min by simp).trans_le
      (Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt (Finset.inf'_le _ (Finset.mem_univ i)))
  have hsq_min : (n : ℝ) ^ 2 * Δ_min ≤ (∑ i : Fin n, Real.sqrt (Δ i)) ^ 2 := by
    simpa [mul_pow, Real.sq_sqrt (show 0 ≤ Δ_min from
      ((Finset.lt_inf'_iff _).mpr fun i _ ↦ hΔ i).le)] using
      pow_le_pow_left₀ (mul_nonneg hn_pos.le (Real.sqrt_nonneg _)) hsqrt_min 2
  have hobj_x_nn : 0 ≤ heteroPrivacyObj Δ x :=
    Finset.sum_nonneg fun i _ ↦ (div_pos (hΔ i) (hx_pos i)).le
  have hobj_x_ge : (n : ℝ) * Δ_min / ε ≤ heteroPrivacyObj Δ x := (div_le_iff₀ hε).mpr (by
    rw [heteroPrivacyObj_def] at hobj_x_nn ⊢
    nlinarith [hsq_min.trans (hcs.trans (mul_le_mul_of_nonneg_left hx_sum hobj_x_nn))])
  have hobj_u_le : heteroPrivacyObj Δ (fun _ ↦ ε) ≤ (n : ℝ) * Δ_max / ε := by
    rw [heteroPrivacyObj_def]
    exact (Finset.sum_le_sum fun i _ ↦ show Δ i / ε ≤ Δ_max / ε from
      div_le_div_of_nonneg_right (Finset.le_sup' Δ (Finset.mem_univ i)) hε.le).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc])
  exact (show Δ_min / Δ_max = ((n : ℝ) * Δ_min / ε) / ((n : ℝ) * Δ_max / ε) by
      field_simp [hn_pos.ne', hε.ne']).trans_le (div_le_div₀ (by positivity) hobj_x_ge
    (Finset.sum_pos (fun i _ ↦ div_pos (hΔ i) hε) Finset.univ_nonempty) hobj_u_le)

/-- Repaired Proposition C.3(1) upper bound: whenever the uniform allocation is feasible
($\varepsilon \le \varepsilon_{i,\max}$ for all $i$), any global minimizer $x^\star$ satisfies
$\frac{\sum_i \Delta_i / x_i^\star}{\sum_i \Delta_i / \varepsilon} \le 1$. -/
theorem heteroBudget_upper_bound_of_le_max {n : ℕ} {ε : ℝ} (hε : 0 < ε)
    {Δ ε_max xstar : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 ≤ Δ i)
    (hle : ∀ i : Fin n, ε ≤ ε_max i)
    (hmin : IsMinOn (heteroPrivacyObj Δ) {x | IsHeteroBudgetFeasible ε ε_max x} xstar) :
    heteroPrivacyObj Δ xstar / heteroPrivacyObj Δ (fun _ ↦ ε) ≤ 1 :=
  div_le_one_of_le₀ (hmin ⟨fun i ↦ ⟨hε, hle i⟩, by simp⟩)
    (Finset.sum_nonneg fun i _ ↦ div_nonneg (hΔ i) hε.le)

/-! ### 4. Local Neighborhood Budget Problem (`supp:eq:heterogeneous_eps_nbr`) & Witness -/

/-- Feasibility predicate for the decentralized local-neighborhood heterogeneous budget problem
`\label{supp:eq:heterogeneous_eps_nbr}`: $0 < x_i \le \varepsilon_{i,\max}$ and $(Ax)_i \le
\varepsilon$ for every $i \in [n]$. -/
def IsLocalHeteroBudgetFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (ε_max x : Fin n → ℝ) : Prop :=
  (∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∀ i : Fin n, (A *ᵥ x) i ≤ ε

lemma isLocalHeteroBudgetFeasible_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (ε_max x : Fin n → ℝ) :
    IsLocalHeteroBudgetFeasible A ε ε_max x =
      ((∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∀ i : Fin n, (A *ᵥ x) i ≤ ε) := by rfl

@[simp] lemma isLocalHeteroBudgetFeasible_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {ε : ℝ}
    {ε_max x : Fin n → ℝ} :
    IsLocalHeteroBudgetFeasible A ε ε_max x ↔
      (∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧ ∀ i : Fin n, (A *ᵥ x) i ≤ ε := by rfl

/-- Graph-neighborhood formulation of `IsLocalHeteroBudgetFeasible` matching
$a_{ii} x_i + \sum_{j \in \mathcal{N}_i} a_{ij} x_j \le \varepsilon$ when $A$ is compatible with
$G$. -/
theorem isLocalHeteroBudgetFeasible_iff_neighbor {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {A : Matrix (Fin n) (Fin n) ℝ} (hcompat : IsGraphCompatible G A)
    {ε : ℝ} {ε_max x : Fin n → ℝ} :
    IsLocalHeteroBudgetFeasible A ε ε_max x ↔
      (∀ i : Fin n, 0 < x i ∧ x i ≤ ε_max i) ∧
        ∀ i : Fin n, A i i * x i + ∑ j ∈ G.neighborFinset i, A i j * x j ≤ ε := by
  simp_rw [isLocalHeteroBudgetFeasible_iff, mulVec_eq_diag_add_sum_neighborFinset hcompat]

/-- Any locally feasible allocation for a column-stochastic matrix ($1^\top A = 1$) satisfies the
global budget constraint $\sum_{i=1}^n x_i \le n \varepsilon$. -/
theorem isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hcol : (1 : Fin n → ℝ) ᵥ* A = 1) {ε : ℝ}
    {ε_max x : Fin n → ℝ} (hx : IsLocalHeteroBudgetFeasible A ε ε_max x) :
    IsHeteroBudgetFeasible ε ε_max x := by
  refine ⟨hx.1, ?_⟩
  have hsum_eq : ∑ i : Fin n, (A *ᵥ x) i = ∑ j : Fin n, x j := by
    simp only [Matrix.mulVec, dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [← Finset.sum_mul, show ∑ i : Fin n, A i j = 1 by
        simpa [Matrix.vecMul, dotProduct] using congr_fun hcol j, one_mul]
  exact hsum_eq ▸ (Finset.sum_le_sum fun i _ ↦ hx.2 i).trans_eq (by simp)

/-- Corollary of `isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible` for doubly stochastic
matrices. -/
theorem isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible_doublyStochastic {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hDS : A ∈ doublyStochastic ℝ (Fin n)) {ε : ℝ}
    {ε_max x : Fin n → ℝ} (hx : IsLocalHeteroBudgetFeasible A ε ε_max x) :
    IsHeteroBudgetFeasible ε ε_max x :=
  isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible
    (funext fun j ↦ by
      simpa [Matrix.vecMul, dotProduct] using sum_col_of_mem_doublyStochastic hDS j) hx

private lemma convex_pos_comb {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hu : 0 < u) (hv : 0 < v) : 0 < a * u + b * v := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simpa [show b = 1 by linarith] using hv
  · exact add_pos_of_pos_of_nonneg (mul_pos ha_pos hu) (mul_nonneg hb hv.le)

/-- Convexity of `heteroPrivacyObj Δ` on the positive orthant $\{x : \forall i, 0 < x_i\}$ when
$\Delta_i \ge 0$ for all $i$. -/
theorem convexOn_heteroPrivacyObj {n : ℕ} {Δ : Fin n → ℝ} (hΔ : ∀ i : Fin n, 0 ≤ Δ i) :
    ConvexOn ℝ {x : Fin n → ℝ | ∀ i : Fin n, 0 < x i} (heteroPrivacyObj Δ) := by
  refine ⟨fun _ hx _ hy _ _ ha hb hab i ↦ convex_pos_comb ha hb hab (hx i) (hy i),
    fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, heteroPrivacyObj_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hu := hx i; have hv := hy i
  have huv : 0 < a * x i + b * y i := convex_pos_comb ha hb hab hu hv
  have hid : a / x i + b / y i - 1 / (a * x i + b * y i) =
      a * b * (x i - y i) ^ 2 / (x i * y i * (a * x i + b * y i)) := by
    field_simp [hu.ne', hv.ne', huv.ne']
    rw [show x i * y i = x i * y i * (a + b) ^ 2 by rw [hab, one_pow, mul_one]]; ring
  have hinv : 1 / (a * x i + b * y i) ≤ a / x i + b / y i := by
    linarith [show 0 ≤ a * b * (x i - y i) ^ 2 / (x i * y i * (a * x i + b * y i)) by positivity]
  simpa [div_eq_mul_inv, mul_add] using
    (mul_le_mul_of_nonneg_left hinv (hΔ i)).trans_eq (by ring)

/-- Convexity of the local-neighborhood feasible set
`{x | IsLocalHeteroBudgetFeasible A ε ε_max x}`. -/
theorem convex_isLocalHeteroBudgetFeasible {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (ε : ℝ)
    (ε_max : Fin n → ℝ) :
    Convex ℝ {x : Fin n → ℝ | IsLocalHeteroBudgetFeasible A ε ε_max x} := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i ↦ ⟨convex_pos_comb ha hb hab (hx.1 i).1 (hy.1 i).1, by
    simpa [← add_mul, hab] using add_le_add (mul_le_mul_of_nonneg_left (hx.1 i).2 ha)
      (mul_le_mul_of_nonneg_left (hy.1 i).2 hb)⟩, fun i ↦ by
    simpa [Matrix.mulVec_add, Matrix.mulVec_smul, ← add_mul, hab] using add_le_add
      (mul_le_mul_of_nonneg_left (hx.2 i) ha) (mul_le_mul_of_nonneg_left (hy.2 i) hb)⟩

/-- Joint intended-domain witness uniting water-filling optimality, improvement over the uniform
allocation, global eavesdropper $2$-DP, heterogeneous Table 2 MVUE Total Error, and local
neighborhood feasibility on $G = K_2$ with Metropolis--Hastings weights. -/
theorem heteroBudget_joint_witness (t : ℕ) :
    let G : SimpleGraph (Fin 2) := ⊤
    let A : Matrix (Fin 2) (Fin 2) ℝ := metropolisHastingsMatrix G
    let Δ : Fin 2 → ℝ := ![1, 4]
    let ε_max : Fin 2 → ℝ := ![10, 10]
    let xstar : Fin 2 → ℝ := ![2 / 3, 4 / 3]
    let xloc : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let P : Measure (Fin 2 → ℝ) := heteroProductLaplace id Δ xstar 0
    let s₀ : Fin 2 → ℝ := ![0, 1]
    ∃ hA : A.IsSymm,
      A ∈ doublyStochastic ℝ (Fin 2) ∧
      xstar = waterfillingBudget Δ ε_max (9 / 4) ∧
      IsHeteroBudgetFeasible 1 ε_max xstar ∧
      IsMinOn (heteroPrivacyObj Δ) {x | IsHeteroBudgetFeasible 1 ε_max x} xstar ∧
      heteroPrivacyObj Δ xstar = 9 / 2 ∧
      heteroPrivacyObj Δ (fun _ ↦ 1) = 5 ∧
      heteroPrivacyObj Δ xstar < heteroPrivacyObj Δ (fun _ ↦ 1) ∧
      (∀ s s' : Fin 2 → ℝ, ∑ i : Fin 2, |s i - s' i| ≤ 1 →
        InformationTheory.IsApproxIndistinguishable 2 0
          (heteroProductLaplace id Δ xstar s) (heteroProductLaplace id Δ xstar s')) ∧
      IsLocalHeteroBudgetFeasible A 1 ε_max xloc ∧
      IsHeteroBudgetFeasible 1 ε_max xloc ∧
      IsProbabilityMeasure P ∧
      expectedL2Error P (fun ω ↦ privateMVUE A id s₀ (fun j ↦ ω j) t)
          (fun _ _ ↦ centralizedMVUE id s₀) ≤
        Real.sqrt 2 * spectralBeta A hA ^ t * maxAbsStat id s₀ +
          Real.sqrt 2 * (1 + spectralBeta A hA ^ t) * (9 / 2) := by
  intro G A Δ ε_max xstar xloc P s₀
  have hA : A.IsSymm := isSymm_metropolisHastingsMatrix G
  have hDS : A ∈ doublyStochastic ℝ (Fin 2) := metropolisHastingsMatrix_mem_doublyStochastic G
  have hΔ_pos : ∀ i : Fin 2, 0 < Δ i := fun i ↦ by fin_cases i <;> norm_num [Δ]
  have hmax_pos : ∀ i : Fin 2, 0 < ε_max i := fun i ↦ by fin_cases i <;> norm_num [ε_max]
  have hx_pos : ∀ i : Fin 2, 0 < xstar i := fun i ↦ by fin_cases i <;> norm_num [xstar]
  have hwf_eq : xstar = waterfillingBudget Δ ε_max (9 / 4) := by
    have h0 : Real.sqrt (1 / (9 / 4 : ℝ)) = 2 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2 / 3)]; congr 1; norm_num
    have h1 : Real.sqrt (4 / (9 / 4 : ℝ)) = 4 / 3 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]; congr 1; norm_num
    ext i; fin_cases i
    · rw [waterfillingBudget_apply]; dsimp only [xstar, Δ, ε_max]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, h0]; norm_num
    · rw [waterfillingBudget_apply]; dsimp only [xstar, Δ, ε_max]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one, h1]
      norm_num
  have hopt := heteroBudget_isMinOn_of_waterfilling (ε := 1) (by norm_num : (0 : ℝ) < 9 / 4)
    hΔ_pos hmax_pos (by rw [← hwf_eq, Fin.sum_univ_two]; simp [xstar]; norm_num)
  rw [← hwf_eq] at hopt
  have hobj_star : heteroPrivacyObj Δ xstar = 9 / 2 := by
    rw [heteroPrivacyObj_def, Fin.sum_univ_two]; simp [Δ, xstar]; norm_num
  have hobj_u : heteroPrivacyObj Δ (fun _ ↦ 1) = 5 := by
    rw [heteroPrivacyObj_def, Fin.sum_univ_two]; simp [Δ]; norm_num
  have hid : ∀ i : Fin 2, HasGlobalSensitivity (id : ℝ → ℝ) (Δ i) := fun i ↦
    hasGlobalSensitivity_iff.mpr ⟨(hΔ_pos i).le, fun a b ↦ by
      fin_cases i <;> simp [Δ]; linarith [abs_nonneg (a - b)]⟩
  have hloc : IsLocalHeteroBudgetFeasible A 1 ε_max xloc := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [xloc, ε_max], fun i ↦ ?_⟩
    have hrow := sum_row_of_mem_doublyStochastic hDS i
    rw [Fin.sum_univ_two] at hrow
    change ∑ j : Fin 2, A i j * xloc j ≤ 1
    rw [Fin.sum_univ_two]; dsimp only [xloc, Fin.isValue]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linarith
  have hP_eq : P = Measure.pi fun i : Fin 2 ↦ laplaceMeasure (0 : ℝ) (Δ i / xstar i) :=
    heteroProductLaplace_def id Δ xstar 0
  have : ∀ i : Fin 2, IsProbabilityMeasure (laplaceMeasure (0 : ℝ) (Δ i / xstar i)) := fun i ↦
    isProbabilityMeasure_laplaceMeasure (div_pos (hΔ_pos i) (hx_pos i)) 0
  have hP : IsProbabilityMeasure P := hP_eq ▸ inferInstance
  have hindep : iIndepFun (fun j (ω : Fin 2 → ℝ) ↦ ω j) P := hP_eq ▸
    ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hd_law (i : Fin 2) : HasLaw (fun ω : Fin 2 → ℝ ↦ ω i)
      (laplaceMeasure 0 (Δ i / xstar i)) P :=
    ⟨(measurable_pi_apply i).aemeasurable, hP_eq ▸ (measurePreserving_eval _ i).map_eq⟩
  have hte := (heterogeneous_mvue_totalError_laplace hA hDS id s₀ hΔ_pos hx_pos hd_law
    (fun i j hij ↦ (hindep.indepFun hij).covariance_eq_zero
      ((hd_law i).memLp (memLp_two_id_laplaceMeasure_zero (Δ i / xstar i)))
      ((hd_law j).memLp (memLp_two_id_laplaceMeasure_zero (Δ j / xstar j)))) t).2
  exact ⟨hA, hDS, hwf_eq, hopt.1, hopt.2.1, hobj_star, hobj_u, by linarith, fun s s' hs ↦ by
      simpa [xstar, Fin.sum_univ_two, show (2 : ℝ) / 3 + 4 / 3 = 2 by norm_num] using
        (heteroProductLaplace_isApproxIndistinguishable id hid hΔ_pos hx_pos hs).2,
    hloc, isHeteroBudgetFeasible_of_isLocalHeteroBudgetFeasible_doublyStochastic hDS hloc, hP, by
      simpa [show ∑ i : Fin 2, Δ i / xstar i = 9 / 2 by
        simpa [heteroPrivacyObj_def] using hobj_star] using hte⟩

end Papers.arxiv_2306_15865
